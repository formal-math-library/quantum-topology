/-
A cancelling pair does not change the value of a relative 2-handlebody.
-/
import Canon.Lemmas.FurtherNotions.KirbyPair.CircleValue
import Canon.Lemmas.FurtherNotions.KirbyPair.PairLegs
import Canon.Lemmas.FurtherNotions.KirbyPlug.LoneStrand
import Canon.Lemmas.FurtherNotions.KirbyRoute.CrossingSide
import Canon.Lemmas.FurtherNotions.KirbyRoute.TrivialRibbons
import Canon.Lemmas.FurtherNotions.KirbyRoute.Walk
import Canon.Lemmas.FurtherNotions.KirbyValue.Invariance

/-!
# The value of a cancelling pair

A cancelling pair is a 1-handle and a 2-handle that runs over it once.  In the picture the core of
the 2-handle is a curve from one foot of the 1-handle to the other one, which may run over further
handles.  The strand is taken back along this curve.  When it has gone, a 1-handle with a small
circle through it is left, and its core has the trivial colour, so that it can be erased.

## Main results

* `FurtherNotions.RelativeHandlebody.IsPairPosition.closedVal_eq`: the pictures with and without the
  pair have the same value.
* `FurtherNotions.RelativeHandlebody.Handlebody.IsCancellingPair.hasVal`: the relative 2-handlebodies
  with and without the pair have the same value.
-/

open CategoryTheory MonoidalCategory Set Skein FurtherNotions.KirbyPlug FurtherNotions.KirbyRoute
open RibbonGraphB hiding strands

noncomputable section

namespace FurtherNotions.RelativeHandlebody

attribute [local instance] KirbyValue.rightRigidCategory

variable {N s t n : ℕ} {V V' : OneHandlebody s t} {φ : AttachingMap} {c : ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {g' : Fin n → ℝ × ℝ → V'.region.Front}
  {k : ℝ × ℝ → V'.region.Front}

section Coupon

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {D : Diagram A B} {ρ : AttachingMap → Bool → ℝ} {X : C} {u : AttachingMap → Bool → Arrow C}
  {d : Fin D.graph.coupons} {e : Bool}

/-- The colour of the coupon of a foot in a picture. -/
theorem OneHandlebody.arrow_mk_coupon (hD : D.figure.2 = (V.picture ρ g X u).2)
    (hφ : φ ∈ V.region.feet) (hd : EqOn (D.plaque d) (V.footSquare ρ φ e) unitSquare) :
    Arrow.mk (D.colouring.coupon d) = u φ e := by
  obtain ⟨d', h⟩ := hD.ge ⟨φ, hφ, e, rfl⟩
  have h1 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by constructor <;> constructor <;> norm_num
  obtain ⟨rfl, -⟩ := D.plaque_injective _ _ _ _ h1 h1
    ((hd h1).trans (congrFun (congrArg Prod.fst h) ⟨_, h1⟩).symm)
  exact congrArg Prod.snd h

/-- Every coupon of a picture lies in a foot. -/
theorem OneHandlebody.exists_footSquare (hD : D.figure.2 = (V.picture ρ g X u).2) (d) :
    ∃ φ ∈ V.region.feet, ∃ e, EqOn (D.plaque d) (V.footSquare ρ φ e) unitSquare := by
  obtain ⟨φ, hφ, e, h⟩ := hD.le ⟨d, rfl⟩
  exact ⟨φ, hφ, e, fun q hq => congrFun (congrArg Prod.fst h) ⟨q, hq⟩⟩

/-- A coupon is determined by its square. -/
theorem eq_of_eqOn_plaque {d' : Fin D.graph.coupons} {w : ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : EqOn (D.plaque d) w unitSquare) (h' : EqOn (D.plaque d') w unitSquare) : d = d' := by
  have h1 : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∈ unitSquare := by constructor <;> constructor <;> norm_num
  exact (D.plaque_injective _ _ _ _ h1 h1 ((h h1).trans (h' h1).symm)).1

end Coupon

namespace IsPairPosition

variable (h : IsPairPosition V V' φ c g g' k)
include h

/-- **The value of a cancelling pair**: the pictures with and without it have the same value. -/
theorem closedVal_eq {ι : Fin N → AttachingMap} {u : AttachingMap → Bool → Arrow (KirbyFeet N)}
    (hu : V.IsPlugged (cutRadius fun _ => c) g ι u) {D : FeetDiagram N s t}
    (hD : V.IsDrawn (cutRadius fun _ => c) g (strands 1) u D)
    {u' : AttachingMap → Bool → Arrow (KirbyFeet (N + 1))}
    (hu' : V'.IsPlugged (cutRadius fun _ => c) (Fin.append g' fun _ : Fin 1 => k)
      (Fin.snoc ι φ : Fin (N + 1) → AttachingMap) u') {D' : FeetDiagram (N + 1) s t}
    (hD' : V'.IsDrawn (cutRadius fun _ => c) (Fin.append g' fun _ : Fin 1 => k) (strands 1) u' D') :
    closedVal D' = closedVal D := by
  have hs := OneHandlebody.shows_of_figure_eq hD'
  have hg := h.isStraightUp.1
  have hup := V'.isUpright_of_mem_feet h.isUpright
  have hφ := h.isAttached.mem_feet
  -- the two coupons of the new handle
  choose d z hd hz₀ hz₁ v hv hvk hzv using h.exists_legs hu' hD'
  have hk : k (0, 0) = Fin.append g' (fun _ : Fin 1 => k) (Fin.natAdd n 0) (0, 0) := by
    rw [Fin.append_right]
  have hdir : ((z true).2 == D'.graph.dir (z true).1) =
      !((z false).2 == D'.graph.dir (z false).1) :=
    hs.beq_dir_eq_not hg hφ (hv false) (hv true) (hk ▸ hvk false) (hk ▸ hvk true) (hzv false)
      (hzv true)
  obtain ⟨b, hb, hb'⟩ : ∃ b, z b = ((z b).1, !D'.graph.dir (z b).1) ∧
      z (!b) = ((z !b).1, D'.graph.dir (z !b).1) := by
    cases h1 : (z false).2 == D'.graph.dir (z false).1
    · refine ⟨false, Prod.ext rfl (Bool.eq_not_of_ne (by simpa using h1)), Prod.ext rfl ?_⟩
      simpa [h1] using hdir
    · refine ⟨true, Prod.ext rfl (Bool.eq_not_of_ne ?_), Prod.ext rfl (by simpa using h1)⟩
      simpa [h1] using hdir
  have hz : ∀ e, D'.strand (z e).1 '' Icc 0 1 ⊆
      V'.coreSet (Fin.append g' fun _ : Fin 1 => k) (Fin.natAdd n 0) := fun e =>
    (hs.subset_or_disjoint hg hup _ _).resolve_right fun h1 => disjoint_left.1 h1
      ⟨_, Diagram.level_mem _, rfl⟩ (hzv e ▸ OneHandlebody.toCube_mem_coreSet_iff.2
        ⟨0, hk ▸ hvk e⟩)
  -- the picture with the circle
  obtain ⟨E, hE, hEv⟩ := h.exists_isDrawn_circle hu hD b
  rw [← hEv]
  have hcol : ∀ r, D'.colouring.ribbon r = strands 1 := fun r => by
    obtain ⟨p, τ, ν, -, a, -, b, -, k, h1⟩ := (congrArg Prod.fst hD').le
      ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    exact congrArg (fun z => z.2.2.2) h1
  obtain ⟨κ, hκ, hκr, hκ₂, hκe⟩ := exists_recoloured_of_part (D := D') (E := E) (X := strands 1)
    (Z := V'.coreSet (Fin.append g' fun _ : Fin 1 => k) (Fin.natAdd n 0)) rfl
    (hs.subset_or_disjoint hg hup _) hcol (by
      rw [show E.figure = _ from hE, show D'.figure = _ from hD']
      ext z
      constructor
      · rintro ⟨p, τ, ν, hp, a, ha, b, hb, c, rfl⟩
        have h1 := h.isPicturePoint_right_iff.1 hp
        exact ⟨⟨p, τ, ν, h1.1, a, ha, b, hb, c, rfl⟩, h1.2⟩
      · rintro ⟨⟨p, τ, ν, hp, a, ha, b, hb, c, rfl⟩, h1⟩
        exact ⟨p, τ, ν, h.isPicturePoint_right_iff.2 ⟨hp, h1⟩, a, ha, b, hb, c, rfl⟩) (by
      rw [show E.figure = _ from hE, show D'.figure = _ from hD']
      ext w
      constructor
      all_goals
        rintro ⟨_, ⟨ψ, hψ, e, rfl⟩, rfl⟩
        exact ⟨_, ⟨ψ, hψ, e, rfl⟩, rfl⟩)
  -- the curve from the new handle to itself
  have hι : ∀ j, ι j ∈ V'.region.feet := fun j =>
    h.isAttached.feet_eq ▸ mem_insert_of_mem _ (hu.range_eq.le ⟨j, rfl⟩)
  have hιφ : ∀ j, ι j ≠ φ := fun j hj => h.isAttached.notMem_feet (hu.range_eq.le ⟨j, hj⟩)
  obtain ⟨R, hR, hRf⟩ := hs.exists_route_of_crossing hg hup hφ (hv b) (i := Fin.natAdd n 0)
    (x₀ := 0) (hk ▸ hvk b) hu.injective hι hιφ
  have key := R.presentedVal_eq (isCentred_footBoundary _ s) (isCentred_footBoundary _ t)
    (turned (plug (Fin.last N) (!b) 0 1)) Fin.castSucc hκ (fun r _ => hcol r) (fun r hr => ?_)
    (fun r hr => ⟨hcol r, ?_⟩) (fun i => ⟨?_, ?_⟩) (fun d' hd' => ?_)
  · rw [closedVal, closedVal, key, KirbyValue.presentedVal_eq_of_erasedFigure_eq _ _ _ hκe]
  · exact (hκr r).trans (if_pos (hR.le hr))
  · exact (hκr r).trans (if_neg fun h1 => hr (hR.ge h1))
  · have h1 := OneHandlebody.arrow_mk_coupon (congrArg Prod.snd hD') (hι i.1) (hRf i.1 i.2)
    have h2 := hu'.colour_eq i.1.castSucc i.2
    rw [Fin.snoc_castSucc] at h2
    exact ⟨_, _, h1.trans h2⟩
  · have h1 := OneHandlebody.arrow_mk_coupon (D := recoloured D' κ hκ)
      (hκ₂.trans (congrArg Prod.snd hE)) (hι i.1) (hRf i.1 i.2)
    have h2 : CarriesHandle (Enlargement.toFooted KirbyValue.isRibbon_twist
        (KirbyPlug.handles KirbyValue.isRibbon_twist kirbyRings N)) i.1 i.1.castSucc :=
      ⟨fun P => (firstFoot_castSucc P i.1).symm, fun P => (secondFoot_castSucc P i.1).symm⟩
    exact ⟨_, _, h1.trans ((if_neg (hιφ i.1)).trans ((congrArg (addHandle N).mapArrow.obj
      (hu.colour_eq i.1 i.2)).trans (congrArg Arrow.mk (h2.plug i.2 _ _))))⟩
  · obtain ⟨ψ, hψ, e, hψe⟩ := OneHandlebody.exists_footSquare (congrArg Prod.snd hD') d'
    obtain rfl | hψ := h.isAttached.feet_eq.le hψ
    · have h1 := OneHandlebody.arrow_mk_coupon (congrArg Prod.snd hD') hφ hψe
      have h2 := OneHandlebody.arrow_mk_coupon (D := recoloured D' κ hκ)
        (hκ₂.trans (congrArg Prod.snd hE)) hφ hψe
      obtain rfl := eq_of_eqOn_plaque hψe (hd e)
      have h3 := hu'.colour_eq (Fin.last N) e
      rw [Fin.snoc_last, h.legCount_append, h.legCount_append] at h3
      rw [h1, show u' ψ e = Arrow.mk (plug (Fin.last N) e 0 1) from h3,
        show Arrow.mk (κ.coupon (d e)) = _ from h2.trans (if_pos rfl)]
      by_cases hbe : e = b
      · subst hbe
        rw [if_pos rfl, ← plug_comp_turned (Fin.last N) e]
        exact Route.isMoved_start (hR.ge (hz e)) (hz₀ e) ((hz₁ e).trans (congrArg ([·]) hb)) _
      · obtain rfl := Bool.eq_not_of_ne hbe
        rw [if_neg hbe]
        have h4 := Route.isMoved_end (c := turned (plug (Fin.last N) (!b) 0 1)) (hR.ge (hz _))
          (hz₀ (!b)) ((hz₁ (!b)).trans (congrArg ([·]) hb')) (𝟙 (strands 0))
        rwa [turned_turned, Category.id_comp] at h4
    · obtain ⟨j, rfl⟩ := hu.range_eq.ge hψ
      exact absurd (eq_of_eqOn_plaque (hRf j e) hψe) (hd' _)

end IsPairPosition

/-- **The value of a relative 2-handlebody does not change when a cancelling pair is added.** -/
theorem Handlebody.IsCancellingPair.hasVal {W W' : Handlebody s t} (h : W.IsCancellingPair W')
    {a : Combination s t} (ha : W.HasVal a) : W'.HasVal a := by
  obtain ⟨n, V, V', φ, c, g, g', k, hP, hV, hV'⟩ := h.exists_isPairPosition
  obtain ⟨N, ι, hι, hr⟩ := V.exists_numbering
  have hrφ : range (Fin.snoc ι φ : Fin (N + 1) → AttachingMap) = V'.region.feet := by
    rw [Fin.range_snoc, hr, hP.isAttached.feet_eq]
  have hιφ : Function.Injective (Fin.snoc ι φ : Fin (N + 1) → AttachingMap) :=
    Fin.snoc_injective_iff.2 ⟨hι, hr ▸ hP.isAttached.notMem_feet⟩
  obtain ⟨u, hu⟩ := OneHandlebody.exists_plugColours (cutRadius fun _ => c) g hι hr
  obtain ⟨u', hu'⟩ := OneHandlebody.exists_plugColours (cutRadius fun _ => c)
    (Fin.append g' fun _ : Fin 1 => k) hιφ hrφ
  obtain ⟨D, hD⟩ := hP.isStraightUp_left.1.exists_isDrawn
    (fun ψ hψ => hP.isUpright ψ (hP.isAttached.handles_eq ▸ mem_insert_of_mem _ hψ)) rfl
    hu.isColouring
  obtain ⟨D', hD'⟩ := hP.isStraightUp.1.exists_isDrawn hP.isUpright rfl hu'.isColouring
  rw [W.existsUnique_hasVal.unique ha (hV _ ⟨N, ι, u, D, hu, hD, rfl⟩),
    ← hP.closedVal_eq hu hD hu' hD']
  exact hV' _ ⟨_, _, _, D', hu', hD', rfl⟩

end FurtherNotions.RelativeHandlebody

end
