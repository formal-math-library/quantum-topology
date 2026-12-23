import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.Invariance
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.PairMotions
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.Comparison
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterCore
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ClusterExact

/-!
# Floer cohomology of sphere bundles over three close points

The bundles of spheres over two segments with one common end have the Floer cohomology of the
submanifolds beneath them.

## Main results

* `SeidelSmith.exists_isRegularCore_cluster`: the submanifolds beneath are a core.
* `SeidelSmith.exists_cohomology_equiv_cluster`
-/

open EmbeddedKahler Filter Function Matrix FurtherProofs.SeidelSmith Set SymplecticKhovanov
  Topology
open FurtherTheory.SymplecticKhovanov HeegaardFloer SeidelSmith.Transport
open scoped ContDiff Manifold Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

variable {n : ℕ} {i : Fin n} {A B : Set (Slice n)} {O : Set (Slice (n + 1))}
  {G : Slice (n + 1) → Slice n × Matrix (Fin 2) (Fin 2) ℂ}

/-- The start of an exact path with a grading is a graded Lagrangian submanifold. -/
theorem isGradedLagrangian_of_isExactPath {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {d : ℕ} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {Y L : Set E} {a : E → ℝ}
    (h : IsExactPath d (fun _ => Y) L fun _ => id) (ha : IsGrading η L a) :
    IsGradedLagrangian Y η L a := by
  obtain ⟨k, hk, hkL⟩ := h.exists_primitive
  exact ⟨h.mapsTo 0 ⟨le_rfl, zero_le_one⟩, h.isSubmanifold,
    fun y hy v hv w hw => h.symplecticForm_eq_zero hy hv hw,
    ⟨univ, k, isOpen_univ, subset_univ _, hk.contDiffOn, hkL⟩, ha⟩

/-- The points of the core in the sphere bundles. -/
theorem clusterCore_mem_clusterSphere_iff (hi : Injective (withPoint i 0)) {ε η : ℝ} (hη : 0 < η)
    (hη' : ∀ k, withPoint i 0 k ≠ η ∧ withPoint i 0 k ≠ -η) (hA : A ⊆ fibre n (withPoint i 0))
    {Q : Slice n} (hQ : Q ∈ fibre n (withPoint i 0)) :
    clusterCore i η Q ∈ clusterSphere i ε η A ↔ Q ∈ A := by
  refine ⟨?_, clusterCore_mem ε hη.le⟩
  rintro ⟨Q', hQ', a, b, -, -, -, h⟩
  rwa [← (eq_of_clusterCore_eq hi hη.ne' hη' hQ (hA hQ') h).1]

section Cluster

variable (i : Fin n) (hi : i.val + 1 = n) {A B : Set (Slice n)} {a b : Slice n → ℝ}
  (hA : IsExactPath (2 * n) (fun _ => fibre n (withPoint i 0)) A fun _ => id)
  (ha : IsGrading (fibreVolume n) A a)
  (hB : IsExactPath (2 * n) (fun _ => fibre n (withPoint i 0)) B fun _ => id)
  (hb : IsGrading (fibreVolume n) B b) (ht : ∀ y ∈ A ∩ B, tangent A y ⊓ tangent B y = ⊥)
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z] {j : Z → Slice n}
  (hj : IsKahlerEmbedding (d := 2 * n) j) (hjr : range j = fibre n (withPoint i 0))

include hi hA ha hB hb ht hj hjr

/-- Over the points `-η`, `0`, `η` the pair beneath the two sphere bundles is their core. -/
theorem exists_isRegularCore_cluster : ∃ (O : Set (Slice (n + 1)))
    (G : Slice (n + 1) → Slice n × Matrix (Fin 2) (Fin 2) ℂ), IsClusterRegion i O G ∧
    ∀ᶠ η : ℝ in 𝓝[>] 0, LiesInRegion i O G 1 η A ∧ LiesInRegion i O G (-1) η B ∧
      (0 < η ∧ (∀ k, withPoint i 0 k ≠ η ∧ withPoint i 0 k ≠ -η) ∧
        Injective (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ))) ∧
      (HigherBord.IsSubmanifold (2 * (n + 1)) (clusterSphere i 1 η A) ∧
        clusterSphere i 1 η A ⊆ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ))) ∧
      (HigherBord.IsSubmanifold (2 * (n + 1)) (clusterSphere i (-1) η B) ∧
        clusterSphere i (-1) η B ⊆ fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ))) ∧
      ∃ Ψ : Slice (n + 1) → ℝ, IsPotentialFamily (fibreEquation (n + 1))
        (fun _ : ℝ => insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) univ 1 (fun _ => Ψ) ∧
      IsExactFor Ψ (clusterSphere i 1 η A) ∧ IsExactFor Ψ (clusterSphere i (-1) η B) ∧
      ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (Fin (2 * (n + 1)) → ℂ) X]
        [IsManifold 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) ∞ X] (ι : X → Slice (n + 1))
        (b₀ b₁ : Slice (n + 1) → ℝ) (α₀ α₁ : ℝ) (c : ℤ), IsKahlerEmbedding (d := 2 * (n + 1)) ι →
        range ι = fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) →
        IsGrading (fibreVolume (n + 1)) (clusterSphere i 1 η A) b₀ →
        IsGrading (fibreVolume (n + 1)) (clusterSphere i (-1) η B) b₁ →
        (∀ Q ∈ A, |b₀ (clusterCore i η Q) - (a Q + α₀)| < 1 / 4) →
        (∀ Q ∈ B, |b₁ (clusterCore i η Q) - (b Q + α₁)| < 1 / 4) → (c : ℝ) = α₁ - α₀ + 1 →
        ∃ (j' : C(Z, X)) (π : X → Z) (J' : EndomorphismPath 𝓘(ℝ, Fin (2 * n) → ℂ) Z) (deg' : Z → ℤ)
          (J : EndomorphismPath 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) X) (deg : X → ℤ),
          (∀ ζ, ι (j' ζ) = clusterCore i η (j ζ)) ∧ (∀ x, ι x ∈ O → j (π x) = (G (ι x)).1) ∧
          IsCore (2 * n) (2 * (n + 1)) j' π (fun x => blockValue i (G (ι x))) (ι ⁻¹' O)
            (ι ⁻¹' clusterSphere i 1 η A) (ι ⁻¹' clusterSphere i (-1) η B) ∧
          IsRegularCore j A B a b ι (clusterSphere i 1 η A) (clusterSphere i (-1) η B) b₀ b₁ Ψ J'
            deg' J deg j' π (fun x => blockValue i (G (ι x))) (ι ⁻¹' O) c ∧
          ∀ k : ℤ, Nonempty (DiscCohomology J (ι ⁻¹' clusterSphere i 1 η A)
            (ι ⁻¹' clusterSphere i (-1) η B) deg (k + c) ≃ₗ[ZMod 2]
              DiscCohomology J' (j ⁻¹' A) (j ⁻¹' B) deg' k) := by
  have hn : 1 ≤ n := by omega
  have hinj : Injective (withPoint i 0) := injective_withPoint hi (by simp)
  have hA0 : A ⊆ fibre n (withPoint i 0) := hA.mapsTo 0 ⟨le_rfl, zero_le_one⟩
  have hB0 : B ⊆ fibre n (withPoint i 0) := hB.mapsTo 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨O, G, Θ, R, hG, hΘ, -, hev⟩ :=
    exists_isCoreRegion hinj (hA.isCompact.union hB.isCompact) (union_subset hA0 hB0)
  refine ⟨O, G, hG, ?_⟩
  filter_upwards [hev, eventually_isExactFor_clusterSphere hinj hA hB, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with η hreg ⟨⟨hK₀, hr₀⟩, ⟨hK₁, hr₁⟩, Ψ, hΨ, he₀, he₁⟩
      hη hη1
  have hη0 : 0 < η := hη
  have hη1' : η < 1 := hη1
  have hη2 : (η : ℂ) ≠ 0 := by exact_mod_cast hη0.ne'
  have hre : (η : ℂ).re ∈ Ioo (-2 : ℝ) 1 ∧ (-η : ℂ).re ∈ Ioo (-2 : ℝ) 1 := by
    rw [Complex.neg_re, Complex.ofReal_re]
    constructor <;> constructor <;> linarith
  have hη' : ∀ k, withPoint i 0 k ≠ η ∧ withPoint i 0 k ≠ -η := fun k =>
    ⟨withPoint_ne hi hre.1 hη2.symm k, withPoint_ne hi hre.2 (neg_ne_zero.2 hη2).symm k⟩
  have hinj' : Injective (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) :=
    injective_insertPair_withPoint hi hre.2 (by simp) hre.1 hη2.symm (neg_ne_zero.2 hη2)
      fun h => hη2 (self_eq_neg.1 h.symm)
  obtain ⟨hLA, hΘA⟩ := hreg.2 1 (.inl rfl) A subset_union_left
  obtain ⟨hLB, hΘB⟩ := hreg.2 (-1) (.inr rfl) B subset_union_right
  refine ⟨hLA, hLB, ⟨hη0, hη', hinj'⟩, ⟨hK₀, hr₀⟩, ⟨hK₁, hr₁⟩, Ψ, hΨ, he₀, he₁,
    fun X _ _ _ ι b₀ b₁ α₀ α₁ c hι hr hg₀ hg₁ hb₀ hb₁ hc => ?_⟩
  obtain ⟨j', π, hj', hπ, hcore⟩ := hG.exists_isCore hinj hη0 hη' hA0 hLA hLB hj hjr hι hr
  have hjA : ∀ ζ, j ζ ∈ fibre n (withPoint i 0) := fun ζ => hjr ▸ mem_range_self ζ
  have hpos : ∀ y ∈ range ι, ∀ v ∈ tangent (range ι) y, v ≠ 0 → 0 < levi Ψ y v := by
    rw [hr, ← level_fibreEquation (by omega)]
    exact fun y hy v hv => hΨ.levi_pos 0 trivial y hy v
      (((isTameFamily_fibreEquation (by omega)).mem_tangent_iff hinj' hy v).1 hv)
  -- the derivative of the retraction
  have hfd : ∀ ζ, ι (j' ζ) ∈ O → ∀ v : Fin (2 * (n + 1)) → ℂ,
      fderiv ℝ (fun y => (G y).1) (ι (j' ζ)) (differentialAt (d := 2 * (n + 1)) ι (j' ζ) v) =
        differentialAt (d := 2 * n) j (π (j' ζ)) (mfderiv 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ)
          𝓘(ℝ, Fin (2 * n) → ℂ) π (j' ζ) v : Fin (2 * n) → ℂ) := by
    intro ζ hζ v
    have h2 := hasMFDerivAt_comp_embedding hι (((hG.contDiffOn.fst.contDiffAt
      (hG.isOpen.mem_nhds hζ)).differentiableAt (by simp)).hasFDerivAt)
    have h3 := ((hcore.contMDiffOn.contMDiffAt (hcore.isOpen.mem_nhds hζ)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    have h4 := ((hj.1.contMDiff (π (j' ζ))).mdifferentiableAt (by simp)).hasMFDerivAt
    have h5 := hasMFDerivAt_unique h2 ((h4.comp (j' ζ) h3).congr_of_eventuallyEq
      (by filter_upwards [hcore.isOpen.mem_nhds hζ] with x hx using (hπ x hx).symm))
    exact ContinuousLinearMap.ext_iff.1 h5 v
  obtain ⟨J', deg', J, deg, hJ, hk⟩ := hcore.exists_discCohomology_equiv (η' := fibreVolume n)
    (a₀ := a) (a₁ := b) (η := fibreVolume (n + 1)) (α₀ := α₀) (α₁ := α₁) hj
    (hjr ▸ isVolumeFormOn_fibre hn hinj)
    (hjr ▸ isGradedLagrangian_of_isExactPath hA ha)
    (hjr ▸ isGradedLagrangian_of_isExactPath hB hb) hA.isCompact hB.isCompact ht hι
    (hr ▸ isVolumeFormOn_fibre (by omega) hinj') (hΨ.contDiff.comp (contDiff_prodMk_right 0))
    hpos hK₀ hK₁ (hr ▸ hr₀) (hr ▸ hr₁) he₀ he₁ hg₀ hg₁
    (hG.tangent_inf_tangent hinj hη0 hη' hA0 hB0 hLA hLB ht)
    (fun ζ => by rw [hj', clusterCore_mem_clusterSphere_iff hinj hη0 hη' hA0 (hjA ζ)])
    (fun ζ => by rw [hj', clusterCore_mem_clusterSphere_iff hinj hη0 hη' hB0 (hjA ζ)])
    (fun ζ hζ v hv hv0 => by
      have hζK : ι (j' ζ) ∈ clusterSphere i 1 η A := by
        rw [hj']
        exact clusterCore_mem 1 hη0.le hζ.1
      have h2 := (hfd ζ (hcore.subset_fst hζK) v).trans
        ((congrArg (differentialAt (d := 2 * n) j (π (j' ζ))) hv0).trans (map_zero _))
      rw [hj'] at hv h2 ⊢
      exact hG.I_smul_mem_tangent hinj hη0 hη' hA0 (.inl rfl) hLA hζ hv h2)
    hc (fun ζ hζ => by rw [hj']; exact hb₀ _ hζ) (fun ζ hζ => by rw [hj']; exact hb₁ _ hζ) hΘ
    (fun x hx => hreg.1 _ (hr ▸ mem_range_self x) hx) hΘA hΘB
  exact ⟨j', π, J', deg', J, deg, hj', hπ, hcore, hJ, hk⟩

/-- **The end of the way**: over the points `-η`, `0`, `η` the two sphere bundles have the Floer
cohomology of the pair beneath them. -/
theorem exists_cohomology_equiv_cluster :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ Ψ : Slice (n + 1) → ℝ,
      IsPotentialFamily (fibreEquation (n + 1))
        (fun _ : ℝ => insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) univ 1 (fun _ => Ψ) ∧
      IsExactFor Ψ (clusterSphere i 1 η A) ∧ IsExactFor Ψ (clusterSphere i (-1) η B) ∧
      ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (Fin (2 * (n + 1)) → ℂ) X]
        [IsManifold 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) ∞ X] (ι : X → Slice (n + 1))
        (b₀ b₁ : Slice (n + 1) → ℝ) (α₀ α₁ : ℝ) (c : ℤ), IsKahlerEmbedding (d := 2 * (n + 1)) ι →
        range ι = fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ)) →
        IsGrading (fibreVolume (n + 1)) (clusterSphere i 1 η A) b₀ →
        IsGrading (fibreVolume (n + 1)) (clusterSphere i (-1) η B) b₁ →
        (∀ Q ∈ A, |b₀ (clusterCore i η Q) - (a Q + α₀)| < 1 / 4) →
        (∀ Q ∈ B, |b₁ (clusterCore i η Q) - (b Q + α₁)| < 1 / 4) → (c : ℝ) = α₁ - α₀ + 1 →
        ∃ (J' : EndomorphismPath 𝓘(ℝ, Fin (2 * n) → ℂ) Z) (C' : Set Z) (deg' : Z → ℤ)
          (J : EndomorphismPath 𝓘(ℝ, Fin (2 * (n + 1)) → ℂ) X) (C : Set X) (deg : X → ℤ),
          IsCompact C' ∧ IsTamedStructure j C' J' ∧ IsRegularFor J' (j ⁻¹' A) (j ⁻¹' B) ∧
          (∀ q, j q ∈ A ∩ B → HasMaslovDegree (fibre n (withPoint i 0)) (j q) (tangent A (j q))
            (a (j q)) (tangent B (j q)) (b (j q)) (deg' q)) ∧
          IsCompact C ∧ IsTamedFor ι Ψ C J ∧
          IsRegularFor J (ι ⁻¹' clusterSphere i 1 η A) (ι ⁻¹' clusterSphere i (-1) η B) ∧
          (∀ q, ι q ∈ clusterSphere i 1 η A ∩ clusterSphere i (-1) η B →
            HasAngleDegree (fibre (n + 1) (insertPair (withPoint i (-η : ℂ)) 0 (η : ℂ))) (ι q)
              (tangent (clusterSphere i 1 η A) (ι q)) (b₀ (ι q))
              (tangent (clusterSphere i (-1) η B) (ι q)) (b₁ (ι q)) (deg q)) ∧
          ∀ k : ℤ, Nonempty (DiscCohomology J (ι ⁻¹' clusterSphere i 1 η A)
            (ι ⁻¹' clusterSphere i (-1) η B) deg (k + c) ≃ₗ[ZMod 2]
              DiscCohomology J' (j ⁻¹' A) (j ⁻¹' B) deg' k) := by
  obtain ⟨O, G, -, h⟩ := exists_isRegularCore_cluster i hi hA ha hB hb ht hj hjr
  filter_upwards [h] with η ⟨_, _, _, _, _, Ψ, hΨ, he₀, he₁, h⟩
  refine ⟨Ψ, hΨ, he₀, he₁, fun X _ _ _ ι b₀ b₁ α₀ α₁ c hι hr hg₀ hg₁ hb₀ hb₁ hc => ?_⟩
  obtain ⟨_, _, J', deg', J, deg, -, -, -, hJ, hk⟩ :=
    h X ι b₀ b₁ α₀ α₁ c hι hr hg₀ hg₁ hb₀ hb₁ hc
  obtain ⟨C', hC', hJ'⟩ := hJ.isTamedStructure
  obtain ⟨C, hC, hJC⟩ := hJ.isTamedFor
  exact ⟨J', C', deg', J, C, deg, hC', hJ', hJ.isRegularFor_core, hjr ▸ hJ.hasMaslovDegree, hC, hJC,
    hJ.isRegularFor, hr ▸ hJ.hasAngleDegree, hk⟩

end Cluster

end SeidelSmith
