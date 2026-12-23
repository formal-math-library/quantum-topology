/-
Two strands across a thickened torus turning the other way round.
-/
import Canon.Lemmas.Manifold.ChartLinearChange
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherProofs.SkeinFloer.TwoStrands.Twist
import Canon.Lemmas.Skein.Mirror

/-!
# Two strands turning the other way round

The reflection of the second coordinate turns a thickened torus in an oriented three-manifold into
one in the manifold with the reversed orientation, where the skein module at `A` is the skein module
of the manifold at `A⁻¹`.  So a statement on two strands that turn around each other holds with
`A⁻¹` for two strands that turn the other way.

## Main results

* `FurtherProofs.SkeinFloer.isLatticeCover_flip`: the reflected thickened torus.
* `FurtherProofs.SkeinFloer.IsStrandPair.flip`: two strands in it.
* `FurtherProofs.SkeinFloer.exists_sub_smul_mem_splitSpan_neg`: the strands turning the other way.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SkeinFloer

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {π : EuclideanSpace ℝ (Fin 3) → M} {S : Set M} {f g f' g' : ℝ → ℝ × ℝ}

/-- The reflection of the second coordinate reverses the orientation of space. -/
theorem reverses_flipOne : (Manifold.Orientation.euclidean 3).Reverses
    (Manifold.Orientation.euclidean 3) Manifold.flipOne := by
  refine (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff _).2 ?_
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply]

/-- The reflection at a point over the plane. -/
theorem flipOne_aloft (x : ℝ × ℝ) (z : ℝ) :
    Manifold.flipOne (aloft x z) = aloft (x.1, -x.2) z := by
  ext k
  fin_cases k <;> simp [aloft]

/-- A thickened torus, reflected. -/
theorem isLatticeCover_flip (hπ : IsLatticeCover I π gridLattice) :
    IsLatticeCover I (fun p => π (Manifold.flipOne p)) gridLattice := by
  refine ⟨hπ.1.comp Manifold.flipOne.contDiff.contMDiff, fun x => ?_, fun x => hπ.2.2.1 _,
    fun x y => ?_⟩
  · have h : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I (fun p => π (Manifold.flipOne p)) x =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I π (Manifold.flipOne x)).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            Manifold.flipOne x) :=
      mfderiv_comp x (hπ.1.mdifferentiableAt (by simp))
        (Manifold.flipOne.differentiableAt.mdifferentiableAt)
    rw [h, mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    exact (hπ.2.1 _).comp Manifold.flipOne.injective
  · rw [hπ.2.2.2, mem_gridLattice, mem_gridLattice]
    simp only [PiLp.sub_apply, Manifold.flipOne_apply_zero, Manifold.flipOne_apply_one,
      Manifold.flipOne_apply_two]
    refine and_congr_right fun _ => and_congr_left fun _ => ?_
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨-a, by push_cast; linarith⟩
    · rintro ⟨a, ha⟩
      exact ⟨-a, by push_cast; linarith⟩

/-- Two strands in the reflected thickened torus. -/
theorem IsStrandPair.flip {n : ℕ} {c : Fin n → ℝ → M} {i₁ i₂ : Fin n} {t₁ v₁ t₂ v₂ : ℝ}
    (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ f g) (hπ : IsLatticeCover I π gridLattice)
    (hf : ∀ z, IntegerApart (f z) ((f' z).1, -(f' z).2))
    (hg : ∀ z, IntegerApart (g z) ((g' z).1, -(g' z).2)) :
    IsStrandPair I (fun p => π (Manifold.flipOne p)) S c i₁ i₂ t₁ v₁ t₂ v₂ f' g' where
  core := h.core
  speed₁ := h.speed₁
  speed₂ := h.speed₂
  strand₁ z hz := by
    rw [h.strand₁ z hz, flipOne_aloft, apply_aloft_eq_iff hπ]
    exact ⟨hf z, rfl⟩
  strand₂ z hz := by
    rw [h.strand₂ z hz, flipOne_aloft, apply_aloft_eq_iff hπ]
    exact ⟨hg z, rfl⟩
  apart z hz := by
    rintro ⟨a, b, hab⟩
    refine h.apart z hz ((hf z).trans (IntegerApart.trans ⟨a, -b, ?_⟩ (hg z).symm))
    rw [hab]
    ext <;> simp; ring
  box j s x z hz hx := h.box j s (x.1, -x.2) z hz (by rw [hx, flipOne_aloft])
  outside y hy := h.outside y fun x z hz => by
    have h1 := hy (x.1, -x.2) z hz
    rwa [flipOne_aloft, neg_neg] at h1

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The core points in the reflected thickened torus. -/
theorem pairSet_flip (π : EuclideanSpace ℝ (Fin 3) → M) (S : Set M) (f g : ℝ → ℝ × ℝ) :
    pairSet (fun p => π (Manifold.flipOne p)) S f g =
      pairSet π S (fun z => ((f z).1, -(f z).2)) fun z => ((g z).1, -(g z).2) := by
  ext y
  simp only [pairSet, mem_ofPred_eq, flipOne_aloft]
  refine or_congr_left (and_congr_right fun _ => ⟨fun h x z hz => ?_, fun h x z hz => h _ z hz⟩)
  simpa using h (x.1, -x.2) z hz

variable [IsManifold I ∞ M]

/-- A reflected thickened torus is oriented by the reversed orientation of the manifold. -/
theorem preserves_neg_flip (hπ : IsLatticeCover I π gridLattice) {o : Manifold.Orientation I M}
    (ho : (Manifold.Orientation.euclidean 3).Preserves o π) :
    (Manifold.Orientation.euclidean 3).Preserves (-o) fun p => π (Manifold.flipOne p) := fun x => by
  have h1 := Manifold.Orientation.preserves_neg_neg_iff.2 ho
  exact (h1 _).comp (reverses_flipOne x) (hπ.1.mdifferentiableAt (by simp))
    Manifold.flipOne.differentiableAt.mdifferentiableAt

/-- The identity on framed links carries the span of the framed links which miss a torus of the
reflected thickened torus to that of the thickened torus. -/
theorem negEquiv_mem_splitSpan {o : Manifold.Orientation I M} {R : Type*} [CommRing R] {A : Rˣ}
    {x : SkeinModule (-o) R A}
    (hx : x ∈ splitSpan (-o) R A fun p => π (Manifold.flipOne p)) :
    SkeinModule.negEquiv o R A x ∈ splitSpan o R A⁻¹ π := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, h, hL, rfl⟩ := hx
    refine Submodule.subset_span ⟨L, h, fun p hp => ?_, rfl⟩
    simpa using hL (Manifold.flipOne p) hp
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

/-- **Two strands turning the other way round.**  As `exists_sub_smul_mem_splitSpan`, with `A⁻¹` for
`A`, for two strands which turn around each other in the other direction. -/
theorem exists_sub_smul_mem_splitSpan_neg [T2Space M] {o : Manifold.Orientation I M}
    (hE : Module.finrank ℝ E = 3) (R : Type*) [CommRing R] (A : Rˣ)
    (hπ : IsLatticeCover I π gridLattice) (ho : (Manifold.Orientation.euclidean 3).Preserves o π)
    {n : ℕ} {c : Fin n → ℝ → M} {i₁ i₂ : Fin n} {t₁ v₁ t₂ v₂ : ℝ}
    (h : IsStrandPair I π S c i₁ i₂ t₁ v₁ t₂ v₂ (fun _ => (0, 0)) fun _ => (1 / 2, 1 / 2))
    {L T : FramedLink I M}
    (hL : HasCoreSet L (pairSet π S (fun _ => (0, 0)) fun _ => (1 / 2, 1 / 2)))
    (hT : HasCoreSet T (pairSet π S (fun z => (turn z, -dent z))
      fun z => (1 / 2 - turn z, 1 / 2 + dent z))) :
    ∃ k : ℤ, SkeinModule.mk o R A T -
      (((A⁻¹) ^ 2 * (-(A ^ 3)) ^ k : Rˣ) : R) • SkeinModule.mk o R A L ∈ splitSpan o R A π := by
  obtain ⟨B, rfl⟩ : ∃ B, A = B⁻¹ := ⟨A⁻¹, (inv_inv A).symm⟩
  have hπ' := isLatticeCover_flip hπ
  have hhalf : IntegerApart (1 / 2, 1 / 2) (1 / 2, -(1 / 2)) := ⟨0, 1, by ext <;> norm_num⟩
  have h' : IsStrandPair I (fun p => π (Manifold.flipOne p)) S c i₁ i₂ t₁ v₁ t₂ v₂
      (fun _ => (0, 0)) fun _ => (1 / 2, 1 / 2) :=
    h.flip hπ (fun _ => ⟨0, 0, by simp⟩) fun _ => hhalf
  obtain ⟨k, hk⟩ := exists_sub_smul_mem_splitSpan hE R B hπ' (preserves_neg_flip hπ ho) h'
    (L := L) (T := T) (by
      rw [pairSet_flip, pairSet_congr hπ (f' := fun _ => (0, 0)) (g' := fun _ => (1 / 2, 1 / 2))
        (fun _ _ => ⟨0, 0, by simp⟩) fun _ _ => hhalf.symm]
      exact hL) (by
      rw [pairSet_flip, pairSet_congr hπ (f' := fun z => (turn z, -dent z))
        (g' := fun z => (1 / 2 - turn z, 1 / 2 + dent z)) (fun _ _ => ⟨0, 0, by simp⟩)
        fun _ _ => ⟨0, -1, by ext <;> simp; ring⟩]
      exact hT)
  refine ⟨-k, ?_⟩
  have h1 := negEquiv_mem_splitSpan hk
  rw [map_sub, map_smul, SkeinModule.negEquiv_mk, SkeinModule.negEquiv_mk] at h1
  have h2 : (-(B⁻¹ ^ 3)) ^ (-k) = (-(B ^ 3)) ^ k := by
    rw [inv_pow, zpow_neg, ← inv_zpow, inv_neg, inv_inv]
  rwa [inv_inv, h2]

/-- The factors of the two turns differ if `A` is no root of unity. -/
theorem mul_zpow_ne_mul_zpow {F : Type*} [Field F] {A : Fˣ} (hA : ∀ n : ℕ, 0 < n → A ^ n ≠ 1)
    (k l : ℤ) : A ^ 2 * (-(A ^ 3)) ^ k ≠ A⁻¹ ^ 2 * (-(A ^ 3)) ^ l := by
  intro h
  have h1 : A ^ (8 + 6 * (k - l)) = 1 := by
    have h2 : ((-(A ^ 3)) ^ (k - l)) ^ 2 = A ^ (6 * (k - l)) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, neg_sq, ← pow_mul,
        ← zpow_natCast, ← zpow_mul]
      norm_num
    have h3 : A ^ 4 * (-(A ^ 3)) ^ (k - l) = 1 := by
      rw [zpow_sub, ← mul_assoc, mul_inv_eq_one, ← mul_right_inj (A⁻¹ ^ 2), ← h, ← mul_assoc]
      congr 1
      rw [inv_pow, inv_mul_eq_iff_eq_mul, ← pow_add]
    have h4 := congrArg (· ^ 2) h3
    simp only [mul_pow, one_pow, h2, ← pow_mul] at h4
    rw [zpow_add]
    exact_mod_cast h4
  have h2 : (8 + 6 * (k - l)).natAbs ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    omega
  refine hA _ (Nat.pos_of_ne_zero h2) ?_
  rcases Int.natAbs_eq (8 + 6 * (k - l)) with h3 | h3
  · rw [h3, zpow_natCast] at h1
    exact h1
  · rw [h3, zpow_neg, zpow_natCast, inv_eq_one] at h1
    exact h1

end FurtherProofs.SkeinFloer
