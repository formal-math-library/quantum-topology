/-
Linear maps out of the relative skein module, from the choices of directions of the framed points.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Classes
import Canon.Lemmas.Skein.Relative.EitherWayModule

/-!
# The relative skein module and the choices of directions

The rectangles of a relative framed link run through the framed points in either direction.  A link
respects some choice of directions, and so do the links of an isotopy and those of each skein
relation together.  Hence linear maps on the skein modules of the directed bands, one for each
choice of directions, which agree on the links that respect two choices, glue to a linear map on the
relative skein module.

## Main results

* `Skein.RelBandIsotopic.exists_sign`, `Skein.IsRelSkeinTriple.exists_sign`,
  `Skein.IsRelTrivialUnion.exists_sign`: common directions.
* `Skein.RelSkeinModule.exists_linearMap_of_signs`: the glued linear map.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- A relative framed link respects some directions of the framed points. -/
theorem IsRelLink.exists_sign {L : Set W} (h : IsRelLink I N ξ L) :
    ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧ Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) L := by
  obtain ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, -⟩, hL⟩ := h
  exact ⟨δ, hδ, n, m, b, a, hp, hL⟩

/-- **Common directions for an isotopy.**  The links of an isotopy respect the same directions of
the framed points. -/
theorem RelBandIsotopic.exists_sign (hξ : IsFramedPoints I N ξ) {L L' : Set W}
    (h : RelBandIsotopic I N ξ L L') :
    ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      Directed.RelBandIsotopic I N (fun i t => ξ i (δ i * t)) L L' := by
  obtain ⟨n, m, b, a, hb, ha, hp, hL, hL'⟩ := h
  obtain ⟨δ, hδ, h⟩ := exists_sign_forall_isRelLinkParam hξ (fun j p hp =>
    (ha j).continuousOn.comp (f := fun u : ℝ => ((u, p) : ℝ × ℝ × ℝ)) (by fun_prop)
      fun u _ => ⟨mem_univ _, hp⟩) fun u hu => (hp u hu).1
  exact ⟨δ, hδ, n, m, b, a, hb, ha, h, hL, hL'⟩

/-- **Common directions for a skein triple.** -/
theorem IsRelSkeinTriple.exists_sign {o : Manifold.Orientation I W} {Lp L0 Li : Set W}
    (h : IsRelSkeinTriple o N ξ Lp L0 Li) :
    ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      Directed.IsRelSkeinTriple o N (fun i t => ξ i (δ i * t)) Lp L0 Li := by
  obtain ⟨h0, hi, φ, hφ, hφN, ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, -⟩, hL, hs1, hs2⟩, e1, e2, e3, e4, e5⟩ := h
  obtain ⟨δ₀, -, h0⟩ := h0.exists_sign
  obtain ⟨δ₁, -, hi⟩ := hi.exists_sign
  exact exists_isRelSkeinTriple hδ h0 hi hφ hφN hp hL hs1 hs2 e1 e2 e3 e4 e5

/-- **Common directions for a trivial component.** -/
theorem IsRelTrivialUnion.exists_sign {o : Manifold.Orientation I W} {L L' : Set W}
    (h : IsRelTrivialUnion o N ξ L L') :
    ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      Directed.IsRelTrivialUnion o N (fun i t => ξ i (δ i * t)) L L' := by
  obtain ⟨hL, -, φ, hφ, hN, hd, rfl⟩ := h
  obtain ⟨δ, hδ, hL⟩ := hL.exists_sign
  exact ⟨δ, hδ, hL, hL.union_standardAnnulus hφ hN hd, φ, hφ, hN, hd, rfl⟩

/-- **Linear maps out of the relative skein module.**  Let there be, for every choice of directions
of the framed points, a linear map on the skein module of the bands which respect these directions,
and let any two of the maps agree on the class of every relative framed link that respects both
choices.  Then there is a linear map on the relative skein module which has on the class of each
link the value of these maps. -/
theorem RelSkeinModule.exists_linearMap_of_signs {o : Manifold.Orientation I W} {R : Type*}
    [CommRing R] {A : Rˣ} {M : Type*} [AddCommGroup M] [Module R M] (hξ : IsFramedPoints I N ξ)
    (f : ∀ δ : Fin k → ℝ, Directed.RelSkeinModule o N (fun i t => ξ i (δ i * t)) R A →ₗ[R] M)
    (hf : ∀ δ δ' : Fin k → ℝ, (∀ i, |δ i| = 1) → (∀ i, |δ' i| = 1) → ∀ L, IsRelLink I N ξ L →
      Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) L →
      Directed.IsRelLink I N (fun i t => ξ i (δ' i * t)) L →
      f δ (Directed.RelSkeinModule.mk o N _ R A L) =
        f δ' (Directed.RelSkeinModule.mk o N _ R A L)) :
    ∃ F : RelSkeinModule o N ξ R A →ₗ[R] M, ∀ δ : Fin k → ℝ, (∀ i, |δ i| = 1) → ∀ L,
      IsRelLink I N ξ L → Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) L →
      F (RelSkeinModule.mk o N ξ R A L) = f δ (Directed.RelSkeinModule.mk o N _ R A L) := by
  classical
  -- the value on a link, for some directions which it respects
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : Set W → M, ∀ δ : Fin k → ℝ, (∀ i, |δ i| = 1) → ∀ L, IsRelLink I N ξ L →
      Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) L →
      Φ L = f δ (Directed.RelSkeinModule.mk o N _ R A L) := by
    refine ⟨fun L => if h : ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
        Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) L then
      f h.choose (Directed.RelSkeinModule.mk o N _ R A L) else 0, fun δ hδ L hL h => ?_⟩
    have h' : ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
        Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) L := ⟨δ, hδ, h⟩
    simp only [dif_pos h']
    exact hf _ _ h'.choose_spec.1 hδ L hL h'.choose_spec.2 h
  refine ⟨RelSkeinModule.lift Φ (fun L L' h => ?_) (fun Lp L0 Li h => ?_) (fun L L' h => ?_),
    fun δ hδ L hL h => by rw [RelSkeinModule.lift_mk _ _ _ _ hL, hΦ δ hδ L hL h]⟩
  · obtain ⟨δ, hδ, h'⟩ := h.exists_sign hξ
    rw [hΦ δ hδ L h.isRelLink_fst h'.isRelLink_fst, hΦ δ hδ L' h.isRelLink_snd h'.isRelLink_snd,
      Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ h']
  · obtain ⟨δ, hδ, h'⟩ := h.exists_sign
    rw [hΦ δ hδ Lp h.isRelLink_pos h'.isRelLink_pos, hΦ δ hδ L0 h.1 h'.1, hΦ δ hδ Li h.2.1 h'.2.1,
      Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple _ _ _ _ _ h', map_add, map_smul, map_smul]
  · obtain ⟨δ, hδ, h'⟩ := h.exists_sign
    rw [hΦ δ hδ L h.1 h'.1, hΦ δ hδ L' h.2.1 h'.2.1,
      Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion _ _ _ _ _ h', map_neg, map_smul]

end Skein
