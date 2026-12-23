/-
Theorem 3.10 (b) for relative framed links which respect the directions of the framed points.
-/
import Canon.Lemmas.FurtherNotions.DirectedBracket.Equiv
import Canon.Lemmas.FurtherNotions.TransverseEnds.DentQuotient

/-!
# A 2-handle adds the slides to the relative skein module of directed framed points

Let a 2-handle `h` be attached to the region `N`.  If the skein module of all links of directed
bands in `N ∪ h` is the quotient of that of `N` by the slides over the handle, then the same holds
for the relative skein modules of the directed framed points.  By
`Skein.Dent.exists_linearEquiv_slideQuotient` this applies to the thickened surface with a dent.

## Main results

* `FurtherNotions.DirectedBracket.exists_linearEquiv_slideQuotient`: the isomorphism.
* `FurtherNotions.DirectedBracket.exists_isTwoHandleAttachment_linearEquiv`: Theorem 3.10 (b) for a disc
  in a surface, in the words of its statement.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.DirectedBracket

open Skein TransverseEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N K h γ : Set W} {P : ℝ × W → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {o : Manifold.Orientation I W} {R : Type*} [CommRing R] {A : Rˣ}

/-- **A 2-handle adds the slides only.**  Let the regions `N` and `N ∪ h` be pushed inwards near the
framed points by the same maps, and let the skein module of all links of directed bands in `N ∪ h`
be the quotient of that of `N` by the slides over `h`.  Then the relative skein module of the
directed framed points in `N ∪ h` is the quotient of that of `N` by the slides over `h`. -/
theorem exists_linearEquiv_slideQuotient [FiniteDimensional ℝ E]
    (hP : IsInwardPush I N K P) (hP' : IsInwardPush I (N ∪ h) K P) (hN : IsPushable I N K)
    (hN' : IsPushable I (N ∪ h) K) (hξ : IsFramedPoints I N ξ) (hM : IsEnlargement I N (N ∪ h) ξ)
    (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K)
    (f : (Directed.RelSkeinModule o N ξ R A ⧸ Directed.arcSlideIdeal o N h γ ξ R A) ≃ₗ[R]
      Directed.RelSkeinModule o (N ∪ h) ξ R A)
    (hf : ∀ L, Directed.IsRelLink I N ξ L →
      f (Submodule.Quotient.mk (Directed.RelSkeinModule.mk o N ξ R A L)) =
        Directed.RelSkeinModule.mk o (N ∪ h) ξ R A L) :
    let 𝓛 : Set (Set W) := {K | IsDirectedRelLink I N ξ K}
    let 𝓛' : Set (Set W) := {K | IsDirectedRelLink I (N ∪ h) ξ K}
    ∃ e : (FamilySkeinModule o N ξ R A 𝓛 ⧸
          Submodule.span R {x | ∃ L ∈ 𝓛, ∃ L' ∈ 𝓛, IsArcSlide o N h γ ξ L L' ∧
            x = FamilySkeinModule.mk o N ξ R A 𝓛 L - FamilySkeinModule.mk o N ξ R A 𝓛 L'}) ≃ₗ[R]
        FamilySkeinModule o (N ∪ h) ξ R A 𝓛',
      ∀ L ∈ 𝓛, e (Submodule.Quotient.mk (FamilySkeinModule.mk o N ξ R A 𝓛 L)) =
        FamilySkeinModule.mk o (N ∪ h) ξ R A 𝓛' L := by
  intro 𝓛 𝓛'
  set S : Submodule R (FamilySkeinModule o N ξ R A 𝓛) :=
    Submodule.span R {x | ∃ L ∈ 𝓛, ∃ L' ∈ 𝓛, IsArcSlide o N h γ ξ L L' ∧
      x = FamilySkeinModule.mk o N ξ R A 𝓛 L - FamilySkeinModule.mk o N ξ R A 𝓛 L'}
  obtain ⟨e, he⟩ := hN.exists_linearEquiv hξ hK o R A
  obtain ⟨e', he'⟩ := hN'.exists_linearEquiv hM.isFramedPoints hK o R A
  have hlink : ∀ {L}, L ∈ 𝓛 → L ∈ 𝓛' := by
    rintro L ⟨hL, n, m, b, a, hp, heq⟩
    exact ⟨hL.of_isEnlargement hM, n, m, b, a, hp.of_subset hM.subset hM.isFramedPoints, heq⟩
  -- the map of the modules
  let G : FamilySkeinModule o N ξ R A 𝓛 →ₗ[R] FamilySkeinModule o (N ∪ h) ξ R A 𝓛' :=
    e'.symm.toLinearMap ∘ₗ f.toLinearMap ∘ₗ Submodule.mkQ _ ∘ₗ e.toLinearMap
  have hG : ∀ L ∈ 𝓛, G (FamilySkeinModule.mk o N ξ R A 𝓛 L) =
      FamilySkeinModule.mk o (N ∪ h) ξ R A 𝓛' L := fun L hL => by
    show e'.symm (f (Submodule.Quotient.mk (e _))) = _
    rw [he L hL, hf L hL.2, ← he' L (hlink hL), LinearEquiv.symm_apply_apply]
  have hsurj : Function.Surjective G :=
    e'.symm.surjective.comp (f.surjective.comp ((Submodule.mkQ_surjective _).comp e.surjective))
  have hker : LinearMap.ker G = S := by
    apply le_antisymm
    · intro x hx
      have h1 : e x ∈ Directed.arcSlideIdeal o N h γ ξ R A := by
        rw [← Submodule.Quotient.mk_eq_zero, ← f.map_eq_zero_iff, ← e'.symm.map_eq_zero_iff]
        exact hx
      have h2 : Directed.arcSlideIdeal o N h γ ξ R A ≤ S.map e.toLinearMap := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨L, L', hs, rfl⟩
        have h3 := exists_isArcSlide (γ := γ) (L := L) (L' := L') (o := o)
          (δ := (fun _ => 1 : Fin k → ℝ)) hP hP' hN hN' hξ hM.isFramedPoints hK fun _ => abs_one
        simp only [one_mul] at h3
        obtain ⟨Q, hQ, h4, h5⟩ := h3 hs
        have h6 : Q '' L ∈ 𝓛 := ⟨hQ.2.1, h4.isRelLink_snd⟩
        have h7 : Q '' L' ∈ 𝓛 := ⟨hQ.2.2.1, h5.isRelLink_snd⟩
        refine ⟨_, Submodule.subset_span ⟨_, h6, _, h7, hQ, rfl⟩, ?_⟩
        rw [LinearEquiv.coe_coe, map_sub, he _ h6, he _ h7,
          Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ h4,
          Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ h5]
      obtain ⟨y, hy, hyx⟩ := h2 h1
      rwa [← e.injective hyx]
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨L, hL, L', hL', ⟨-, -, -, -, -, n, m, b, a, hb, ha, hp, h1, h2, -⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hG L hL, hG L' hL', sub_eq_zero]
      exact FamilySkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ _
        ⟨n, m, b, a, hb, ha, hp, h1, h2⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (G.quotKerEquivOfSurjective hsurj), hG⟩

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {D : EuclideanSpace ℝ (Fin 2) → F}

/-- **Theorem 3.10 (b) of Przytycki, for a disc in a surface.**  Let `D` be a smooth embedding
of the plane in a surface `F`, and orient `F × [0, 1]`.  The dented thickened surface is
obtained from the complement `N₁` of the open disc times `[0, 1]` by attaching the handle
`D (closed unit disc) × [3/4, 1]` along the circle `D (unit circle) × {7/8}`, and it is
homeomorphic to `F × [0, 1]`.  Framed points of `N₁` in `D (unit circle) × [0, 5/8)`
are framed points of the dented thickened surface, and the quotient of the relative skein
module of `N₁` by the submodule generated by the differences of the classes of two links which
differ by the slide of an arc over the handle is isomorphic to the relative skein module of the
dented thickened surface, by the map which sends the class of every relative framed link of
`N₁` to its class in the dented thickened surface. -/
theorem exists_isTwoHandleAttachment_linearEquiv [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    (o : Manifold.Orientation (J.prod (𝓡∂ 1)) (F × unitInterval)) (R : Type*) [CommRing R]
    (A : Rˣ) :
    let N₁ : Set (F × unitInterval) := (D '' Metric.ball 0 1)ᶜ ×ˢ univ
    let h := (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)}
    let γ := (D '' Metric.sphere 0 1) ×ˢ {t : unitInterval | (t : ℝ) = 7 / 8}
    ∃ M' : Set (F × unitInterval), IsTwoHandleAttachment (J.prod (𝓡∂ 1)) N₁ h γ M' ∧
      Nonempty (M' ≃ₜ F × unitInterval) ∧
      ∀ (k : ℕ) (ξ : Fin k → ℝ → F × unitInterval), IsFramedPoints (J.prod (𝓡∂ 1)) N₁ ξ →
        (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
          (ξ i t).1 ∈ D '' Metric.sphere 0 1 ∧ ((ξ i t).2 : ℝ) < 5 / 8) →
        IsFramedPoints (J.prod (𝓡∂ 1)) M' ξ ∧
        let 𝓛 : Set (Set (F × unitInterval)) := {K | IsDirectedRelLink (J.prod (𝓡∂ 1)) N₁ ξ K}
        let 𝓛' : Set (Set (F × unitInterval)) := {K | IsDirectedRelLink (J.prod (𝓡∂ 1)) M' ξ K}
        ∃ e : (FamilySkeinModule o N₁ ξ R A 𝓛 ⧸
              Submodule.span R {x | ∃ L ∈ 𝓛, ∃ L' ∈ 𝓛, IsArcSlide o N₁ h γ ξ L L' ∧
                x = FamilySkeinModule.mk o N₁ ξ R A 𝓛 L - FamilySkeinModule.mk o N₁ ξ R A 𝓛 L'})
            ≃ₗ[R] FamilySkeinModule o M' ξ R A 𝓛',
          ∀ L ∈ 𝓛, e (Submodule.Quotient.mk (FamilySkeinModule.mk o N₁ ξ R A 𝓛 L)) =
            FamilySkeinModule.mk o M' ξ R A 𝓛' L := by
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  have hout : ∀ x : F × unitInterval, (x.2 : ℝ) < 3 / 4 → (x ∈ Dent.dented D ↔ x ∈ Dent.outer D) :=
    fun x hx => by simpa using mem_dented_diff_iff (D := D) (C := ∅) (by simp) hx
  refine ⟨_, isTwoHandleAttachment_dent hJ hD, nonempty_homeomorph_dent hJ hD, fun k ξ hξ hc => ?_⟩
  have hM := isEnlargement_dented hJ hD hξ hc
  obtain ⟨f, hf⟩ := Dent.exists_linearEquiv_slideQuotient hJ hD o hξ hc R A
  exact ⟨hM.isFramedPoints, exists_linearEquiv_slideQuotient
    (isInwardPush_dentPush hJ hD fun _ _ => Iff.rfl) (isInwardPush_dentPush hJ hD hout)
    (isPushable_dent hJ hD fun _ _ => Iff.rfl) (isPushable_dent hJ hD hout) hξ hM
    (fun i t ht => ⟨(hc i t ht).1, (hc i t ht).2.le⟩) f hf⟩

end FurtherNotions.DirectedBracket
