/-
Graph-like vectors of surfaces without points are the vectors of graph-like elements.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ClosedVector

/-!
# Graph-like vectors without points

For a surface without coloured points the graph-like vector of a small colouring is the vector of
the graph-like element of the skein module: expanding the powers of `(1 - A²)⁻¹ (2 + z_i)` gives the
sum over the sets of the circles that are kept.

## Main results

* `FurtherTheorems.GraphLikeBasis.isFlatGraphVector_iff_eq_skeinVector`.
-/

open scoped Manifold ContDiff IsMulCommutative
open BordismB WRT WRT.PointStateSpace Set Function Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The product of the powers of `k (z_i + 2)` is the sum over the sets of the factors from which
`z_i` is taken. -/
theorem prod_pow_eq_sum_levels {R S : Type*} [CommRing R] [Algebra ℂ R] [Ring S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) {g : ℕ} (z : Fin g → R) (b : Fin g → ℕ) (k : ℂ) :
    (List.ofFn fun i => (k • (φ (z i) + 2)) ^ b i).prod =
      ∑ s : Finset (Σ i, Fin (b i)), (k ^ (∑ i, b i) * 2 ^ sᶜ.card) • φ (∏ q ∈ s, z q.1) := by
  have h1 : (List.ofFn fun i => (k • (φ (z i) + 2)) ^ b i).prod =
      φ (∏ i, (k • (z i + 2)) ^ b i) := by
    rw [← List.prod_ofFn, map_list_prod, List.map_ofFn]
    refine congrArg (fun f => (List.ofFn f).prod) (funext fun i => ?_)
    rw [Function.comp_apply, map_pow, map_smul, map_add, map_ofNat]
  have h2 : ∏ i, (k • (z i + 2)) ^ b i = k ^ (∑ i, b i) • ∏ q : Σ i, Fin (b i), (z q.1 + 2) := by
    rw [Fintype.prod_sigma]
    simp only [smul_pow, Finset.prod_smul, Finset.prod_pow_eq_pow_sum, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  rw [h1, h2, Finset.prod_add, map_smul, map_sum, Finset.smul_sum, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_const, mul_smul, mul_comm, ← Finset.compl_eq_univ_sdiff]
  refine congrArg (k ^ (∑ i, b i) • ·) ?_
  rw [show (2 : R) ^ sᶜ.card = algebraMap ℂ R (2 ^ sᶜ.card) by
    rw [map_pow, map_ofNat], ← Algebra.smul_def, map_smul]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {p : ℕ} {A : ℂˣ}
  {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ}
  {Φ : SkeinModule (thickenedOrientation o) ℂ A →ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S)}
  {nV nE g : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {σ : Fin nE → ℕ}

/-- **Graph-like vectors without points are the vectors of graph-like elements.** -/
theorem isFlatGraphVector_iff_eq_skeinVector (hv : ∀ v, (G.halfEdges v).card ≠ 1)
    (hκs : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ) (hκi : Injective κ)
    (hκd : ∀ y, Injective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y))
    (hΦ : ∀ (T : Set H.toBordismB.carrier)
      (hT : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar T) (n : ℕ)
      (b : Fin n → ℝ × ℝ → H.toBordismB.carrier), IsBandFamily (𝓡∂ (2 + 1)) b → T = bandSet b →
      ∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = κ '' T →
        PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ =
          Φ (SkeinModule.mk (thickenedOrientation o) ℂ A L))
    (hex : ∀ D s, ∃ w : PointStateSpace p A (BandedPoints.empty S),
      IsFlatVector G loop H κ (halfStickColouring G loop σ) (n := loopExponent G loop σ) D s w)
    {x : SkeinModule (thickenedOrientation o) ℂ A} (hx : IsGraphLikeElement G loop o A σ x)
    (v : PointStateSpace p A (BandedPoints.empty S)) :
    IsFlatGraphVector G loop H κ σ v ↔ v = Φ x := by
  obtain ⟨hlol, z, y, hz, ⟨L, hL, rfl⟩, rfl⟩ := hx
  choose C hC hLC using hL
  have hcomm : ∀ i j, Commute (z i) (z j) := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · exact Commute.refl _
    · exact commute_of_isColouredSkein_single (hlol.2.2.1.ne h) ((hlol.2.2.2.1 _).2 ⟨i, rfl⟩)
        ((hlol.2.2.2.1 _).2 ⟨j, rfl⟩) (hz i) (hz j)
  let R : Subalgebra ℂ (SkeinAlgebra o ℂ A) := Algebra.adjoin ℂ (range z)
  have : IsMulCommutative R := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hcomm i j)
  let z' : Fin g → R := fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have key : ∀ w : (∀ e, TemperleyLiebB.Diagram (halfStickColouring G loop σ e)
        (halfStickColouring G loop σ e)) → Finset (Σ i, Fin (loopExponent G loop σ i)) →
        PointStateSpace p A (BandedPoints.empty S),
      (∀ D s, IsFlatVector G loop H κ (halfStickColouring G loop σ) D s (w D s)) →
      relLollipopFactor G loop A σ • ∑ D, ∑ s, ((1 - (A : ℂ) ^ 2)⁻¹ ^
        (∑ i, loopExponent G loop σ i) * 2 ^ sᶜ.card *
          ∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
            (halfStickColouring G loop σ e)).repr
              (TemperleyLiebB.jonesWenzl ℂ _ (halfStickColouring G loop σ e)) (D e)) • w D s =
        Φ (lollipopFactor G loop A σ • ((List.ofFn fun i => ((1 - (A : ℂ) ^ 2)⁻¹ • (z i + 2)) ^
          (σ (loop i) - stickColour G loop σ i / 2)).prod *
          (∑ D, (∏ e, (TemperleyLiebB.TL.basis ℂ (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)
            (halfStickColouring G loop σ e)).repr
              (TemperleyLiebB.jonesWenzl ℂ _ (halfStickColouring G loop σ e)) (D e)) •
            SkeinModule.mk (thickenedOrientation o) ℂ A (L D) : SkeinAlgebra o ℂ A))) := by
    intro w hw
    have hsum := prod_pow_eq_sum_levels R.val z' (loopExponent G loop σ) (1 - (A : ℂ) ^ 2)⁻¹
    rw [map_smul, lollipopFactor, relLollipopFactor, trunkHalf, if_neg (fun ⟨v, h⟩ => hv v h),
      Nat.sub_zero]
    refine congrArg _ ?_
    have hw' : ∀ D s, w D s = Φ (R.val (∏ q ∈ s, z' q.1) *
        (SkeinModule.mk (thickenedOrientation o) ℂ A (L D) : SkeinAlgebra o ℂ A)) := fun D s =>
      eq_of_isFlatVector hv hκs hκi hκd hΦ R.val.toRingHom (z := z') hz (hC D) (hLC D) (hw D s)
    have hprod : ∀ y : SkeinAlgebra o ℂ A,
        (List.ofFn fun i => ((1 - (A : ℂ) ^ 2)⁻¹ • (z i + 2)) ^
          (σ (loop i) - stickColour G loop σ i / 2)).prod * y =
        ∑ s : Finset (Σ i, Fin (loopExponent G loop σ i)),
          ((1 - (A : ℂ) ^ 2)⁻¹ ^ (∑ i, loopExponent G loop σ i) * 2 ^ sᶜ.card) •
            (R.val (∏ q ∈ s, z' q.1) * y) := fun y => by
      refine (congrArg (· * y) hsum).trans ?_
      simp only [Finset.sum_mul, smul_mul_assoc]
    rw [hprod]
    refine ((map_sum Φ _ _).trans ?_).symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine (map_smul Φ _ _).trans ?_
    rw [Finset.mul_sum]
    refine (congrArg _ (map_sum Φ _ _)).trans ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [hw', mul_smul_comm]
    exact (congrArg _ (map_smul Φ _ _)).trans (smul_smul _ _ _)
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact key w hw
  · rintro rfl
    choose w hw using hex
    exact ⟨w, hw, (key w hw).symm⟩

end FurtherTheorems.GraphLikeBasis
