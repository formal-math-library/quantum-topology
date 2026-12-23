/-
The value of a family of bands in the front boundary after 1-handles are attached.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Plugs
import Canon.Lemmas.FurtherNotions.KirbyValue.FaceStraight
import Canon.Lemmas.FurtherNotions.KirbyValue.OffCut
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal

/-!
# The value of a framed link that runs over 1-handles

The picture of a framed link that runs over 1-handles (`KirbyValue.Drawn`) is a ribbon graph with
two coupons for every 1-handle.  Its colours are taken from the category of Kirby tangles with the
feet of these handles (`KirbyPlug.Plugs`): all strands run through the handles.  In the value of the
graph the handles are put in, and the result is a linear combination of Kirby tangles.

## Main definitions

* `FurtherNotions.RelativeHandlebody.closedVal`: the value of a graph with the handles put in.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.HasValue`: the value of a family of bands, computed
  at a cut.
-/

open Set Function Metric Topology CategoryTheory MonoidalCategory RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

open Kirby KirbyPlug

attribute [local instance] KirbyValue.rightRigidCategory

/-- The points over `n` handles contribute `2 n` equal objects. -/
theorem map_ptObj_footBoundary {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    (X : C) (n : ℕ) :
    (footBoundary X n).pointList.map Boundary.ptObj = List.replicate (2 * n) X := by
  classical
  have hl : (footBoundary X n).pointList.length = 2 * n := by
    have h1 : (footBoundary X n).pointList.Nodup :=
      (footBoundary X n).pairwise_pointList.imp fun {a b} h =>
        show a ≠ b from fun e => Boundary.Before.irrefl a (e ▸ h)
    have h2 : {a | a ∈ (footBoundary X n).pointList} = (fun x : ℕ × Bool =>
        (((1 / 2 : ℝ), toUnitInterval (standardFoot x.1 0 x.2 0 0)),
          ((1 : ℝ), (0 : ℝ)), X, true)) ''
          (Finset.range n ×ˢ (Finset.univ : Finset Bool) : Finset (ℕ × Bool)) := by
      ext a
      rw [mem_ofPred_eq, Boundary.mem_pointList]
      constructor
      · rintro ⟨i, hi, e, rfl⟩
        exact ⟨(i, e), by simpa using hi, rfl⟩
      · rintro ⟨⟨i, e⟩, hi, rfl⟩
        exact ⟨i, by simpa using hi, e, rfl⟩
    have h3 := congrArg Set.ncard h2
    rw [ncard_image_of_injective, ncard_coe_finset, Finset.card_product, Finset.card_range,
      Finset.card_univ, Fintype.card_bool] at h3
    · rw [← List.toFinset_card_of_nodup h1, ← ncard_coe_finset, List.coe_toFinset, h3, mul_comm]
    · rintro ⟨i, e⟩ ⟨j, e'⟩ h
      have h4 := toUnitInterval_injective (Prod.mk.inj (Prod.mk.inj h).1).2
      obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero (by simp) (by simp) h4
      rfl
  rw [← hl, List.eq_replicate_iff]
  refine ⟨by simp, fun b hb => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  obtain ⟨i, -, e, rfl⟩ := (Boundary.mem_pointList _).1 ha
  rfl

variable {N s t n : ℕ}

/-- The value of the boundary with the feet of `n` handles consists of `2 * n` strands. -/
theorem evalObj_footBoundary (n : ℕ) :
    (footBoundary (KirbyPlug.strands 1 : KirbyFeet N) n).evalObj = KirbyPlug.strands (2 * n) := by
  rw [Boundary.evalObj, map_ptObj_footBoundary, tensorList_replicate]

/-- Ribbon graphs in the cube whose colours are Kirby tangles with the feet of `N` handles, and
whose ribbons have the colour of one strand. -/
abbrev FeetDiagram (N s t : ℕ) : Type 1 :=
  Diagram (footBoundary (KirbyPlug.strands 1 : KirbyFeet N) s)
    (footBoundary (KirbyPlug.strands 1) t)

/-- Linear combinations of Kirby tangles between the feet of `s` and of `t` handles. -/
abbrev Combination (s t : ℕ) : Type 1 :=
  (Enlargement.linear kirbyRings (ULift.{1} ℤ)).Hom (KirbyTangleCat.mk (2 * s)) ⟨2 * t⟩

/-- **The value of a ribbon graph with the handles put in.** -/
def closedVal (D : FeetDiagram N s t) : Combination s t :=
  contract (eqToHom (evalObj_footBoundary s).symm ≫
    D.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist)
      (isCentred_footBoundary _ s) (isCentred_footBoundary _ t) ≫
    eqToHom (evalObj_footBoundary t))

/-- Diagrams that can be deformed into each other have the same value with the handles put in. -/
theorem closedVal_eq_of_isDeformableTo {D D' : FeetDiagram N s t} (h : D.IsDeformableTo D') :
    closedVal D = closedVal D' := by
  rw [closedVal, closedVal, h.presentedVal_eq]

namespace OneHandlebody

section

variable (V : OneHandlebody s t) (ρ : AttachingMap → Bool → ℝ) (g : Fin n → ℝ × ℝ → V.region.Front)

/-- The handles of `V` are numbered by `ι`, and `u` are the colours of the coupons in their feet:
all strands run through the handles. -/
structure IsPlugged (ι : Fin N → AttachingMap) (u : AttachingMap → Bool → Arrow (KirbyFeet N)) :
    Prop where
  injective : Injective ι
  range_eq : range ι = V.region.feet
  colour_eq : ∀ j e, u (ι j) e =
    Arrow.mk (plug j e (V.legCount ρ g (ι j) e false) (V.legCount ρ g (ι j) e true))

/-- The linear combination `a` of Kirby tangles is **the value of the family of bands** `g`,
computed at the cut `ρ`: it is the value of a ribbon graph that is the picture of `g`. -/
def HasValue (a : Combination s t) : Prop :=
  ∃ (N : ℕ) (ι : Fin N → AttachingMap) (u : AttachingMap → Bool → Arrow (KirbyFeet N))
    (D : FeetDiagram N s t),
    V.IsPlugged ρ g ι u ∧ V.IsDrawn ρ g (KirbyPlug.strands 1) u D ∧ closedVal D = a

end

variable {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ} {g : Fin n → ℝ × ℝ → V.region.Front}

variable (ρ g) in
/-- For every numbering of the handles there are colours of the coupons. -/
theorem exists_plugColours {ι : Fin N → AttachingMap} (hi : Injective ι)
    (hr : range ι = V.region.feet) : ∃ u, V.IsPlugged ρ g ι u :=
  ⟨fun φ e => extend ι (fun j => Arrow.mk (plug j e (V.legCount ρ g (ι j) e false)
    (V.legCount ρ g (ι j) e true))) (fun _ => Arrow.mk (𝟙 (KirbyPlug.strands 0))) φ, hi, hr,
    fun j _ => hi.extend_apply _ _ j⟩

variable (V) in
/-- The handles can be numbered. -/
theorem exists_numbering : ∃ (N : ℕ) (ι : Fin N → AttachingMap), Injective ι ∧
    range ι = V.region.feet := by
  have : Finite V.region.feet := V.isFeet.finite.to_subtype
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin V.region.feet
  exact ⟨N, fun j => e.symm j, Subtype.val_injective.comp e.symm.injective, by
    rw [show (fun j => (e.symm j : AttachingMap)) = Subtype.val ∘ e.symm from rfl, range_comp,
      e.symm.surjective.range_eq, image_univ, Subtype.range_coe]⟩

/-- The colours of coupons whose strands run through the handles form a colouring of the picture. -/
theorem IsPlugged.isColouring {ι : Fin N → AttachingMap}
    {u : AttachingMap → Bool → Arrow (KirbyFeet N)} (h : V.IsPlugged ρ g ι u) :
    V.IsColouring ρ g (KirbyPlug.strands 1) u := by
  constructor
  all_goals
    intro φ hφ e
    obtain ⟨j, rfl⟩ := h.range_eq.ge hφ
    rw [h.colour_eq, tensorList_replicate]
    rfl

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
