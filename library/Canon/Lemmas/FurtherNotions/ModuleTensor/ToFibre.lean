import Canon.Lemmas.InfinityCat.CoCartesianEndsEquivalent
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.SSet.HomotopyEdge
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleOrbits

/-!
# Transport to the fibre at the end of a homotopy

Let `p : T ⟶ S` be a coCartesian fibration.  A map `f : X ⟶ T` over the start of a homotopy of
maps `X ⟶ S` whose end is constant at `s` is transported along it to a map to the fibre over `s`.
It inverts the edges that `f` sends to coCartesian edges, and it is determined by `f` up to natural
equivalence.

See more: Lurie, *Higher algebra*, Sections 4.5.1 and 4.8.4.

## Main definitions

* `FurtherNotions.IsTransportToFibre p H f Q`: `Q` is a transport of `f` along the homotopy `H`.

## Main results

* `FurtherNotions.exists_isTransportToFibre`
* `FurtherNotions.IsTransportToFibre.isInvertibleEdge_app`
* `FurtherNotions.IsTransportToFibre.areNaturallyEquivalent`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherNotions

section General

variable {X Y S T T' : SSet.{u}} {p : T ⟶ S} {p' : T' ⟶ S} {s : S _⦋0⦌} {H : X ⊗ Δ[1] ⟶ S}

/-- A map `Q` to the fibre over `s` is a *transport* of `f : X ⟶ T` along a homotopy `H` of maps
to the base if it is the end of a homotopy over `H` from `f` with coCartesian components. -/
def IsTransportToFibre (p : T ⟶ S) (H : X ⊗ Δ[1] ⟶ S) (f : X ⟶ T)
    (Q : X ⟶ (fibre p s : SSet.{u})) : Prop :=
  ∃ G : X ⊗ Δ[1] ⟶ T, G ≫ p = H ∧ ι₀ ≫ G = f ∧ ι₁ ≫ G = Q ≫ (fibre p s).ι ∧
    ∀ x : X _⦋0⦌, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G))

/-- A map over the start of a homotopy with constant end has a transport. -/
theorem exists_isTransportToFibre (hp : IsCoCartesianFibration p)
    (f : X ⟶ T) (h₀ : ι₀ ≫ H = f ≫ p) (h₁ : ι₁ ≫ H = SSet.const s) :
    ∃ Q : X ⟶ (fibre p s : SSet.{u}), IsTransportToFibre p H f Q := by
  obtain ⟨G, hG, hG₀, hGc⟩ := hp.exists_coCartesian_homotopy f H h₀
  exact ⟨Subcomplex.lift (ι₁ ≫ G) (range_le_fibre p s _ (by rw [Category.assoc, hG, h₁])), G, hG,
    hG₀, (Subcomplex.lift_ι _ _).symm, hGc⟩

namespace IsTransportToFibre

variable {f f' : X ⟶ T} {Q Q' : X ⟶ (fibre p s : SSet.{u})}

/-- **Transports invert the edges with coCartesian image.** -/
theorem isInvertibleEdge_app [Quasicategory S] (hp : InnerFibration p)
    (h : IsTransportToFibre p H f Q) {e : X _⦋1⦌} (he : IsCoCartesianEdge p (f.app _ e)) :
    IsInvertibleEdge (Edge.mk' (Q.app _ e)) := by
  obtain ⟨G, -, hG₀, hG₁, hGc⟩ := h
  have : Quasicategory T := quasicategory_of_innerFibration p
  have hs : p.app _ ((Q ≫ (fibre p s).ι).app _ e) = S.σ 0 s := by
    rw [← NatTrans.comp_app_apply, Category.assoc, fibre_ι_comp, comp_const]
    exact congrArg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => S.map g.op s)
      (Subsingleton.elim _ _)
  have hc := isCoCartesianEdge_app_end hp G e (hG₀ ▸ he) hGc
  rw [hG₁] at hc
  have hi : IsInvertibleEdge (Edge.mk' ((Q ≫ (fibre p s).ι).app _ e)) :=
    (isInvertibleEdge_iff_edge _).2 (hc.isInvertibleEdge_of_base hp (Edge.mk' _) (by
      change S.IsInvertibleEdge (p.app _ ((Q ≫ (fibre p s).ι).app _ e))
      rw [hs]
      exact ⟨(Edge.InvStruct.invStructId s).ofEq rfl⟩))
  obtain ⟨d, hd, hdi⟩ := exists_invertible_fibre_edge (q := p) hi hs
  obtain rfl : d = Q.app _ e := Subtype.ext hd
  exact hdi

/-- **Transports of equivalent maps are equivalent.** -/
theorem areNaturallyEquivalent [Quasicategory S] (hp : IsCoCartesianFibration p)
    (h : IsTransportToFibre p H f Q) (h' : IsTransportToFibre p H f' Q')
    (hf : AreNaturallyEquivalentOver p f f') : AreNaturallyEquivalent Q Q' := by
  obtain ⟨G, hG, hG₀, hG₁, hGc⟩ := h
  obtain ⟨G', hG', hG₀', hG₁', hGc'⟩ := h'
  have := hp.areNaturallyEquivalentOver_ends G G' (hG.trans hG'.symm) hGc hGc'
    (by rwa [hG₀, hG₀'])
  rw [hG₁, hG₁'] at this
  exact SatakeTheory.areNaturallyEquivalent_of_fibre this

/-- Along a constant homotopy nothing moves: a map to the fibre is equivalent to its transport. -/
theorem areNaturallyEquivalent_of_const [Quasicategory S] (hp : InnerFibration p)
    {f₀ : X ⟶ (fibre p s : SSet.{u})}
    (h : IsTransportToFibre p (SSet.const s) (f₀ ≫ (fibre p s).ι) Q) :
    AreNaturallyEquivalent f₀ Q := by
  obtain ⟨G, hG, hG₀, hG₁, hGc⟩ := h
  have : Quasicategory T := quasicategory_of_innerFibration p
  refine SatakeTheory.areNaturallyEquivalent_of_fibre
    (areNaturallyEquivalentOver_of_transformation G hG₀ hG₁ ?_ fun x => ?_)
  · rw [hG, Category.assoc, fibre_ι_comp, comp_const, comp_const]
  · refine (isInvertibleEdge_iff_edge _).2 ((hGc x).isInvertibleEdge_of_base hp (Edge.mk' _) ?_)
    change S.IsInvertibleEdge (p.app _ (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ G)))
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hG, comp_const, SSet.yonedaEquiv_const_one]
    exact ⟨(Edge.InvStruct.invStructId s).ofEq rfl⟩

/-- Transports restrict. -/
theorem comp_left (h : IsTransportToFibre p H f Q) (g : Y ⟶ X) :
    IsTransportToFibre p (g ▷ Δ[1] ≫ H) (g ≫ f) (g ≫ Q) := by
  obtain ⟨G, hG, hG₀, hG₁, hGc⟩ := h
  refine ⟨g ▷ Δ[1] ≫ G, by rw [Category.assoc, hG], by rw [ι₀_comp_assoc, hG₀],
    by rw [ι₁_comp_assoc, hG₁, Category.assoc], fun y => ?_⟩
  rw [lift_whiskerRight_assoc, const_comp]
  exact hGc _

/-- Maps over the base that preserve coCartesian edges preserve transports. -/
theorem comp_right (h : IsTransportToFibre p H f Q) (F : T ⟶ T') (hF : F ≫ p' = p)
    (hFc : ∀ e : T _⦋1⦌, IsCoCartesianEdge p e → IsCoCartesianEdge p' (F.app _ e)) :
    IsTransportToFibre p' H (f ≫ F) (Q ≫ fibreMap F hF s) := by
  obtain ⟨G, hG, hG₀, hG₁, hGc⟩ := h
  refine ⟨G ≫ F, by rw [Category.assoc, hF, hG], by rw [← Category.assoc, hG₀], ?_, fun x => ?_⟩
  · rw [← Category.assoc, hG₁, Category.assoc, Category.assoc, Straightening.fibreMap_ι]
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hFc _ (hGc x)

end IsTransportToFibre

end General

end FurtherNotions
