/-
Solutions of the equation of anti-self-duality on a four-orbifold without finitely many points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilyConstants
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Curvature
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Double
import Canon.Lemmas.FurtherProofs.Orbifold.SlightComplement

/-!
# Solutions without finitely many points

The equation of anti-self-duality is the same for conformal metrics.  So the solutions on a
four-orbifold are solutions without finitely many points, in the places of which there are ends:
near these points there are no perturbations, and connections stay bounded.  Solutions without the
points which are connections on the orbifold are solutions there, as the other points are dense.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.exists_norm_pull_le_iff`: bounded
  connections.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.selfDualCurvature_pull_eq_zero_iff`:
  **the equation** of anti-self-duality.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture.IsPulled.isSolution_iff`: **the solutions
  correspond**.
-/

open scoped Quaternion Matrix
open Set
open FurtherProofs.PropertyP (FormSpace rotated selfDual selfDual_rotated rotated_rotated
  rotated_one selfDualForm)
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq liftForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture

open OrbifoldSpace

/-- Multiples of rotations keep anti-self-dual forms. -/
private theorem selfDual_rotated_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    {R : Matrix (Fin 4) (Fin 4) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) (c : ℝ)
    {F : Fin 4 → Fin 4 → V} (hF : ∀ i j, F i j = -F j i) (h : ∀ i, selfDual F i = 0) (i : Fin 3) :
    selfDual (rotated (c • R) F) i = 0 := by
  have h1 : rotated (c • R) F = c ^ 2 • rotated R F := by
    funext i j
    simp only [rotated, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring_nf
  rw [h1, ← smul_zero (c ^ 2), ← selfDual_rotated hR hF h i]
  exact (smul_add _ _ _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M M' : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [TopologicalSpace M'] [OrbifoldSpace I M'] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {κ ι : Type*}
  {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J} {ε : κ → ℝ} {T : MetricFrame I M 4}
  {T' : MetricFrame I M' 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {W' : F'.Ends (Sum.elim N N₀) (Sum.elim ε fun _ => 1)} {W : F.Ends N ε}
  {j : OpenPartialHomeomorph M' M} {q : ι → M} {K : Set M} (p : Puncture W' W j q K)
include p

/-- In `K` the ends are those over the slices `N₀ i`. -/
theorem exists_map_eq {y : M'} (hy : j y ∈ K) (h : 0 < W'.time y) :
    ∃ i, ∃ z : ℝ × (N₀ i).Slice, z.1 = W'.time y ∧ (W'.endAt (.inr i)).map z = y := by
  obtain ⟨k | i, z, hz, rfl⟩ := W'.isEndSystem.exists_map_eq h
  · have h1 : 0 < ε k * z.1 := ((W'.endAt (.inl k)).mem_source_map z).1 hz
    have h2 : W.time ((W.endAt k).map z) = ε k * z.1 :=
      W.isEndSystem.apply_map k z (((W.endAt k).mem_source_map z).2 h1)
    exact ((h1.trans_eq h2.symm).not_ge
      ((congrArg W.time (p.apply_inl k z h1)).symm.trans_le (p.time_nonpos hy))).elim
  · exact ⟨i, z, ((W'.isEndSystem.apply_map (.inr i) z hz).trans (one_mul z.1)).symm, rfl⟩

variable {A : M → FormSpace}

/-- Off `K` nothing changes. -/
theorem pull_eq {y : M'} (hy : j y ∉ K) : p.pull A y = A (j y) := by
  obtain ⟨h1, h2, h3⟩ := p.eq_of_notMem hy
  rw [pull, h1, h2, h3, add_zero]
  exact PiLp.ext fun i => (formMap_apply_eq 1 _ _ i).trans
    (show ∑ l, (1 : Matrix (Fin 4) (Fin 4) ℝ) i l • A (j y) l = A (j y) i by
      simp [Matrix.one_apply])

/-- On the old ends nothing changes. -/
theorem pull_map_inl {k : κ} {z : ℝ × (N k).Slice} (hz : 0 < ε k * z.1) :
    p.pull A ((W'.endAt (.inl k)).map z) = A ((W.endAt k).map z) := by
  have h1 := p.apply_inl k z hz
  have h2 : W.time ((W.endAt k).map z) = ε k * z.1 :=
    W.isEndSystem.apply_map k z (((W.endAt k).mem_source_map z).2 hz)
  exact (p.pull_eq fun h => (p.time_nonpos (h1 ▸ h)).not_gt (hz.trans_eq h2.symm)).trans
    (congrArg A h1)

variable [I.Boundaryless]

/-- **Connections without the points are bounded** in `K`. -/
theorem exists_norm_pull_le [Finite ι] (hA : F.IsConnection A) :
    ∃ C, ∀ y, j y ∈ K → ‖p.pull A y‖ ≤ C := by
  obtain ⟨A₀, S, hA₀, hβ⟩ := p.exists_static
  choose r hr using p.exists_factor_eq
  obtain ⟨R, hR⟩ := (finite_range r).bddAbove
  obtain ⟨C₀, hC₀⟩ := p.isCompact.exists_bound_of_continuousOn
    (hA.1.sub hA₀.1).continuous_norm.continuousOn
  set s := max S 0 + 1
  have hs : S < s := (le_max_left S 0).trans_lt (lt_add_one _)
  have hs0 : 0 < s := (le_max_right S 0).trans_lt (lt_add_one _)
  have h1 {A : M → FormSpace} (hA : F.IsConnection A) :
      ∃ C, ∀ y, W'.time y ≤ s → ‖p.pull A y‖ ≤ C :=
    ((W'.isEndSystem.isCompact_le s).exists_bound_of_continuousOn
      (p.isConnection_pull hA).1.continuous_norm.continuousOn).imp fun C hC y hy => by
        simpa using hC y hy
  obtain ⟨C₁, hC₁⟩ := h1 hA
  obtain ⟨C₂, hC₂⟩ := h1 hA₀
  refine ⟨max C₁ (R * C₀ + C₂), fun y hy => ?_⟩
  rcases le_or_gt (W'.time y) s with h2 | h2
  · exact (hC₁ y h2).trans (le_max_left _ _)
  refine le_max_of_le_right ?_
  obtain ⟨i, z, hz, rfl⟩ := p.exists_map_eq hy (hs0.trans h2)
  rw [← hz] at h2
  obtain ⟨β, hβ⟩ := hβ i
  set y := (W'.endAt (.inr i)).map z
  have h3 : p.pull A y = formMap (p.matrix y) (p.turn y).symm (A (j y) - A₀ (j y)) +
      p.pull A₀ ((W'.endAt (.inr i)).map (s, z.2)) := by
    rw [pull, pull, hβ (s, z.2) _ hs rfl, ← hβ z _ (hs.trans h2) rfl, map_sub]
    abel
  rw [h3]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hC₂ _ ?_))
  · have h4 : p.factor y ≤ R := by
      have h5 := p.factor_pos y
      rw [hr i z (hs0.trans h2)] at h5 ⊢
      exact (mul_le_of_le_one_right (pos_of_mul_pos_left h5 (Real.exp_pos _).le).le
        (Real.exp_le_one_iff.2 (neg_nonpos.2 (hs0.trans h2).le))).trans (hR (mem_range_self i))
    rw [p.norm_formMap]
    exact mul_le_mul h4 (by simpa using hC₀ _ hy) (norm_nonneg _) ((p.factor_pos y).le.trans h4)
  · exact ((W'.isEndSystem.apply_map (.inr i) (s, z.2)
      (((W'.endAt (.inr i)).mem_source_map _).2 (hs0.trans_eq (one_mul s).symm))).trans
        (one_mul s)).le

/-- **Bounded connections** correspond. -/
theorem exists_norm_pull_le_iff [Finite ι] (hA : F.IsConnection A) :
    (∃ C, ∀ y, ‖p.pull A y‖ ≤ C) ↔ ∃ C, ∀ x, ‖A x‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := p.isCompact.exists_bound_of_continuousOn hA.1.continuous_norm.continuousOn
  refine ⟨fun ⟨C, hC⟩ => ⟨max C C₀, fun x => ?_⟩, fun ⟨C, hC⟩ => ?_⟩
  · by_cases hx : x ∈ K
    · simpa using (hC₀ x hx).trans (le_max_right C C₀)
    · have h1 := j.right_inv (p.mem_target hx)
      have h2 := p.pull_eq (A := A) (y := j.symm x) (h1.symm ▸ hx)
      rw [h1] at h2
      exact h2 ▸ (hC _).trans (le_max_left C C₀)
  · obtain ⟨C₁, hC₁⟩ := p.exists_norm_pull_le hA
    refine ⟨max C C₁, fun y => ?_⟩
    by_cases hy : j y ∈ K
    · exact (hC₁ y hy).trans (le_max_right _ _)
    · rw [p.pull_eq hy]
      exact (hC _).trans (le_max_left _ _)

/-- **The equation of anti-self-duality** is the same without the points. -/
theorem selfDualCurvature_pull_eq_zero_iff (hA : F.IsConnection A) (y : M') :
    (∀ i, F'.selfDualCurvature (p.pull A) i y = 0) ↔ ∀ i, F.selfDualCurvature A i (j y) = 0 := by
  have hR := p.smul_matrix_mem y
  have hc := (p.factor_pos y).ne'
  have h1 := smul_inv_smul₀ hc (p.matrix y)
  set R := (p.factor y)⁻¹ • p.matrix y
  set Φ : Fin 4 → Fin 4 → ℍ[ℝ] := fun k l => F.curvature A k l (j y)
  have h2 (k l) : p.turn y (F'.curvature (p.pull A) k l y) = rotated (p.factor y • R) Φ k l := by
    rw [h1, p.curvature_pull hA]
    exact (p.turn y).apply_symm_apply _
  have h3 (i) : p.turn y (F'.selfDualCurvature (p.pull A) i y) =
      selfDual (rotated (p.factor y • R) Φ) i :=
    (map_add (p.turn y) _ _).trans (congrArg₂ (· + ·) (h2 _ _) (h2 _ _))
  refine ⟨fun h i => ?_, fun h i => (p.turn y).map_eq_zero_iff.1 ((h3 i).trans
    (selfDual_rotated_eq_zero hR _ (fun k l => F.curvature_swap A k l (j y)) h i))⟩
  have hR' : Rᵀ ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
    have h4 := Matrix.mem_specialOrthogonalGroup_iff.1 hR
    rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff, Matrix.det_transpose,
      Matrix.transpose_transpose]
    exact ⟨InstantonKnot.transpose_mul_of_mem hR, h4.2⟩
  have h5 := selfDual_rotated_eq_zero hR' (p.factor y)⁻¹ (F := rotated (p.factor y • R) Φ)
    (fun k l => by rw [← h2, ← h2, F'.curvature_swap, map_neg])
    (fun i => by rw [← h3, h i, map_zero]) i
  rwa [rotated_rotated, Matrix.smul_mul, Matrix.mul_smul, InstantonKnot.transpose_mul_of_mem hR,
    inv_smul_smul₀ hc, rotated_one] at h5

/-- The other points are dense. -/
theorem dense_target [Countable ι] : Dense j.target := by
  have h1 : (proj ⁻¹' j.target : Set (Cover I M))ᶜ = proj ⁻¹' range q := by
    rw [p.target_eq, preimage_compl, compl_compl]
  refine dense_of_isSlight (I := I) ⟨(j.open_target.preimage continuous_proj).isClosed_compl,
    fun x => ?_⟩
  have : Nonempty (Cover I M) := ⟨x⟩
  rw [h1, (((countable_preimage_proj I (countable_range q)).mono
    inter_subset_right).image _).dimH_zero, T.cover.finrank_eq]
  norm_num

/-- **Self-dual curvature** which vanishes in `K` without the points vanishes in `K`. -/
theorem selfDualCurvature_eq_zero [Countable ι] (hA : F.IsConnection A)
    (h : ∀ y, j y ∈ K → ∀ i, F.selfDualCurvature A i (j y) = 0) {x : M} (hx : x ∈ K) (i : Fin 3) :
    F.selfDualCurvature A i x = 0 := by
  by_cases hxj : x ∈ j.target
  · have h1 := h (j.symm x)
    rw [j.right_inv hxj] at h1
    exact h1 hx i
  obtain ⟨m, rfl⟩ : x ∈ range q := by rwa [p.target_eq, notMem_compl_iff] at hxj
  have h1 := p.dense_target.open_subset_closure_inter isOpen_interior
    (mem_interior_iff_mem_nhds.2 (p.mem_nhds m))
  have h2 : IsClosed {x | ‖selfDualForm (F.selfDualCurvature A) x‖ = 0} :=
    isClosed_eq (F.isSmooth_selfDualCurvature hA.1).continuous_norm continuous_const
  have h3 : ‖selfDualForm (F.selfDualCurvature A) (q m)‖ = 0 := by
    refine h2.closure_subset_iff.2 (fun x hx => ?_) h1
    have h3 := h (j.symm x)
    rw [j.right_inv hx.2] at h3
    exact norm_eq_zero.2 (PiLp.ext (Fin.cases rfl (h3 (interior_subset hx.1))))
  exact congrArg (fun a : FormSpace => a i.succ) (norm_eq_zero.1 h3)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace M']
  [BorelSpace M'] {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [Zero Φ] {P : Family F Λ}
  {P' : Family F' Λ}

omit p in
/-- **Solutions without the points** are the solutions. -/
theorem IsPulled.isSolution_iff [Finite ι] {p : Puncture W' W j q K} (hP : p.IsPulled P' P)
    {f : Λ → Φ} {l : Λ} (hA : F.IsConnection A) :
    (P'.problem fun l _ => f l).IsSolution (l, p.pull A) ↔
      (P.problem fun l _ => f l).IsSolution (l, A) := by
  have hA' := p.isConnection_pull hA
  have ht (y : M') : P'.term l (p.pull A) y = P.term l A (j y) :=
    hP.term_eq l hA hA' (fun _ => p.pull_eq) y
  have h0 {Ψ : Fin 3 → ℍ[ℝ]} : (WithLp.toLp 2 (Fin.cons 0 Ψ) : FormSpace) = 0 ↔ ∀ i, Ψ i = 0 :=
    ⟨fun h i => congrArg (fun a : FormSpace => a i.succ) h,
      fun h => PiLp.ext (Fin.cases rfl h)⟩
  -- the equation in `K`
  have h1 {x : M} (hx : x ∈ K) : (P.problem fun l _ => f l).equation (l, A) x = 0 ↔
      ∀ i, F.selfDualCurvature A i x = 0 := by
    refine Eq.congr_left ((add_eq_left.2 (hP.term_eq_zero l A hx))) |>.trans (h0.trans
      (forall_congr' fun i => Eq.congr_left ?_))
    exact QuaternionBundle.selfDualCurvature_components (hA.1.isSmoothAt x) (hP.metric_eq_one l hx)
      i
  have h2 {y : M'} (hy : j y ∈ K) : (P'.problem fun l _ => f l).equation (l, p.pull A) y = 0 ↔
      ∀ i, F'.selfDualCurvature (p.pull A) i y = 0 := by
    refine Eq.congr_left ((add_eq_left.2 ((ht y).trans (hP.term_eq_zero l A hy)))) |>.trans
      (h0.trans (forall_congr' fun i => Eq.congr_left ?_))
    exact QuaternionBundle.selfDualCurvature_components (hA'.1.isSmoothAt y)
      ((hP.metric_eq l y).trans (hP.metric_eq_one l hy)) i
  have h3 (y : M') : (P'.problem fun l _ => f l).equation (l, p.pull A) y = 0 ↔
      (P.problem fun l _ => f l).equation (l, A) (j y) = 0 := by
    by_cases hy : j y ∈ K
    · rw [h1 hy, h2 hy, p.selfDualCurvature_pull_eq_zero_iff hA]
    · have h4 (a b : Fin 4) : F'.curvature (p.pull A) a b y = F.curvature A a b (j y) := by
        obtain ⟨h5, h6, -⟩ := p.eq_of_notMem hy
        rw [p.curvature_pull hA, h5, h6]
        exact congrFun (congrFun (rotated_one fun a b => F.curvature A a b (j y)) a) b
      have h5 (a b : Fin 4) : (F'.stretch (P'.metric l)).curvature
          ((P'.metric l).components (p.pull A)) a b y =
            (F.stretch (P.metric l)).curvature ((P.metric l).components A) a b (j y) := by
        rw [F'.curvature_stretch _ (hA'.1.isSmoothAt y), F.curvature_stretch _ (hA.1.isSmoothAt _),
          hP.metric_eq]
        simp only [h4]
      refine Eq.congr_left (congrArg₂ (· + ·) (congrArg (fun v : Fin 3 → ℍ[ℝ] =>
        (WithLp.toLp 2 (Fin.cons 0 v) : FormSpace)) (funext fun i => ?_)) (ht y))
      exact congrArg₂ (· + ·) (h5 _ _) (h5 _ _)
  refine ⟨fun h => ⟨⟨hA, (p.exists_norm_pull_le_iff hA).1 h.isField.2⟩, funext fun x => ?_,
    h.condition_eq_zero⟩, fun h => ⟨⟨hA', (p.exists_norm_pull_le_iff hA).2 h.isField.2⟩,
      funext fun y => (h3 y).2 (congrFun h.equation_eq_zero (j y)), h.condition_eq_zero⟩⟩
  have h4 (y : M') := (h3 y).1 (congrFun h.equation_eq_zero y)
  by_cases hx : x ∈ K
  · exact (h1 hx).2 (p.selfDualCurvature_eq_zero hA (fun y hy => (h1 hy).1 (h4 y)) hx)
  · have h5 := h4 (j.symm x)
    rwa [j.right_inv (p.mem_target hx)] at h5

end FurtherProofs.Orbifold.QuaternionBundle.Ends.Puncture
