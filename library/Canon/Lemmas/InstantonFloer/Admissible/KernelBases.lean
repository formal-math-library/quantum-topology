/-
Solutions of an elliptic equation over the cylinder orient its determinant line exactly when they
are a basis of the kernel and the operator is onto.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.DeterminantLines

/-!
# Bases of the kernel and orientations of the determinant line

Let `D` be the operator of a connection over the cylinder on a closed 3-manifold.  Smooth solutions
of `D u = 0` give an orientation of its determinant line if and only if, for all small weights, `D`
is onto and they are a basis of its kernel.

## Main results

* `InstantonFloer.Admissible.DetOrientation.IsGivenByKernel.surjOn_and_existsUnique`
* `InstantonFloer.Admissible.DetOrientation.exists_isGivenByKernel_iff`
* `InstantonFloer.Admissible.DetOrientation.exists_coordinates`: equations that are one on the
  vectors of a basis of the kernel.
-/

noncomputable section

set_option maxSynthPendingDepth 3

namespace InstantonFloer.Admissible.DetOrientation

open scoped ContDiff Manifold Topology
open Set Filter InstantonWeb FurtherProofs.InstantonKnot.Official

section Algebra

open SingularInstanton

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {D : U → T} {E : Submodule ℝ U} {F : Submodule ℝ T} {Q0 : Set (U → ℝ)}

omit [AddCommGroup U] [Module ℝ U] in
/-- The equation of a border where the added unknowns are zero. -/
private theorem extend_zero_eq_iff {m n : ℕ} {ψ : Fin m → T} {Q : U → Fin n → ℝ}
    {R : Matrix (Fin n) (Fin m) ℝ} {u : U} {f : T} {y : Fin n → ℝ} :
    Border.extend D ψ Q R (u, 0) = (f, y) ↔ D u = f ∧ Q u = y := by
  simp [Border.extend]

/-- Equations that are coordinates on the vectors `v` of the kernel are a framing if and only if the
map is onto and `v` is a basis of its kernel. -/
theorem isFraming_iff_surjOn (hl : IsLinearMap ℝ fun u : E => D u) {k : ℕ} {v : Fin k → U}
    (hv : ∀ j, v j ∈ E ∧ D (v j) = 0) {b : Border U T} (hm : b.m = 0) (hn : b.n = k)
    (hQ0 : ∀ i, (fun u => b.Q u i) ∈ Q0) (q : E →ₗ[ℝ] Fin b.n → ℝ) (hq : ∀ u : E, q u = b.Q u)
    (hd : (Matrix.of fun i j => b.Q (v j) (Fin.cast hn.symm i)).det ≠ 0) :
    b.IsFraming D E F Q0 ↔ SurjOn D E F ∧
      ∀ u ∈ E, D u = 0 → ∃! c : Fin k → ℝ, ∑ j, c j • v j = u := by
  obtain ⟨m, n, ψ, Q, R⟩ := b
  obtain rfl : m = 0 := hm
  obtain rfl : n = k := hn
  set N : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => Q (v j) i
  have hN : IsUnit N.det := isUnit_iff_ne_zero.2 hd
  let L : E →ₗ[ℝ] T := hl.mk' _
  let v' (j : Fin n) : E := ⟨v j, (hv j).1⟩
  have h1 (c : Fin n → ℝ) : ((∑ j, c j • v' j : E) : U) = ∑ j, c j • v j := by simp [v']
  have h2 (c : Fin n → ℝ) : L (∑ j, c j • v' j) = 0 := by
    simp only [map_sum, map_smul]
    exact Finset.sum_eq_zero fun j _ => (congrArg (c j • ·) (hv j).2).trans (smul_zero _)
  have h3 (c : Fin n → ℝ) : q (∑ j, c j • v' j) = N.mulVec c := by
    simp only [map_sum, map_smul]
    ext i
    simp only [hq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      mul_comm]
    rfl
  have key {u : U} {f : T} {y : Fin n → ℝ} {p : Fin 0 → ℝ} :
      Border.extend D ψ Q R (u, p) = (f, y) ↔ D u = f ∧ Q u = y := by
    simp [Border.extend]
  constructor
  · rintro ⟨-, -, -, -, h⟩
    refine ⟨fun f hf => ?_, fun u hu hu0 => ⟨N⁻¹.mulVec (Q u), ?_, fun c hc => ?_⟩⟩
    · obtain ⟨⟨u, p⟩, hu, hx⟩ := (h f hf 0).exists
      exact ⟨u, hu, (key.1 hx).1⟩
    · have h4 := (h 0 F.zero_mem (Q u)).unique (y₁ := (_, 0)) (y₂ := (u, 0))
        ⟨(∑ j, N⁻¹.mulVec (Q u) j • v' j).2, key.2 ⟨h2 _, (hq _).symm.trans ((h3 _).trans ?_)⟩⟩
          ⟨hu, key.2 ⟨hu0, rfl⟩⟩
      · exact (h1 _).symm.trans (congrArg Prod.fst h4)
      · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hN, Matrix.one_mulVec]
    · have h4 : Q u = N.mulVec c := by
        rw [← h3, hq, h1]
        exact congrArg Q hc.symm
      rw [h4, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN, Matrix.one_mulVec]
  · rintro ⟨h, h'⟩
    refine ⟨fun j => j.elim0, hQ0, fun u hu w hw => ?_, fun c u hu => ?_, fun f hf y => ?_⟩
    · exact (hq ⟨_, E.add_mem hu hw⟩).symm.trans ((map_add q ⟨u, hu⟩ ⟨w, hw⟩).trans
        (congrArg₂ (· + ·) (hq _) (hq _)))
    · exact (hq ⟨_, E.smul_mem c hu⟩).symm.trans ((map_smul q c ⟨u, hu⟩).trans
        (congrArg (c • ·) (hq _)))
    · obtain ⟨u, hu, rfl⟩ := h hf
      let w : E := ⟨u, hu⟩ + ∑ j, N⁻¹.mulVec (y - Q u) j • v' j
      have hw : D w = D u ∧ Q w = y := by
        refine ⟨?_, ?_⟩
        · change L w = L ⟨u, hu⟩
          rw [map_add, h2, add_zero]
        · refine (hq w).symm.trans ?_
          rw [map_add, h3, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hN, Matrix.one_mulVec, hq]
          exact add_sub_cancel _ _
      refine ⟨(w, 0), ⟨w.2, key.2 hw⟩, fun ⟨u', p⟩ ⟨hu', hx⟩ =>
        Prod.ext ?_ (funext fun j => j.elim0)⟩
      obtain ⟨c, hc, -⟩ := h' _ (E.sub_mem hu' w.2) (by
        change L (⟨u', hu'⟩ - w) = 0
        rw [map_sub, sub_eq_zero]
        exact (key.1 hx).1.trans hw.1.symm)
      have h5 : N.mulVec c = 0 := by
        rw [← h3, show ∑ j, c j • v' j = ⟨u', hu'⟩ - w from Subtype.ext ((h1 c).trans hc), map_sub,
          hq, hq, sub_eq_zero]
        exact (key.1 hx).2.trans hw.2.symm
      have h6 : c = 0 := by
        rw [← Matrix.one_mulVec c, ← Matrix.nonsing_inv_mul _ hN, ← Matrix.mulVec_mulVec, h5,
          Matrix.mulVec_zero]
      rw [← sub_eq_zero, ← hc, h6]
      simp

end Algebra

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}

/-- **Solutions that give an orientation** are a basis of the kernel for all small weights, where
the operator is onto. -/
theorem IsGivenByKernel.surjOn_and_existsUnique {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A}
    {D : (ℝ → FramePair A) → ℝ → FramePair A} {o : DetOrientation P D} {k : ℕ}
    {v : Fin k → ℝ → FramePair A}
    (hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SingularInstanton.IsLinearOn (extend P ε D) (sobolevSpace P ε 1)
      (sobolevSpace P ε 0)) (h : o.IsGivenByKernel v) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SurjOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0) ∧
        ∀ u ∈ sobolevSpace P ε 1, extend P ε D u = 0 →
          ∃! c : Fin k → ℝ, ∑ j, c j • Submodule.Quotient.mk (v j) = u := by
  obtain ⟨hv, b, ⟨hb, -⟩, hm, hn, hd⟩ := h
  filter_upwards [hD, eventually_all.2 fun j => (hv j).2.2, hb.2] with ε hD hv' h
  obtain ⟨⟨E, hE, hl⟩, F, hF⟩ := hD
  rw [← hE] at h hv' ⊢
  rw [← hF] at h ⊢
  refine (isFraming_iff_surjOn (b := classBorder b) hl hv' hm hn h.2.1
    { toFun := fun u => (classBorder b).Q u
      map_add' := fun u w => h.2.2.1 u u.2 w w.2
      map_smul' := fun c u => h.2.2.2.1 c u u.2 } (fun _ => rfl) ?_).1 h
  simp only [hb.1.classBorder_mk]
  exact hd.ne'

section Equations

open SingularInstanton (Border IsLinearOn)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {D : (ℝ → FramePair A) → ℝ → FramePair A}
  {b : Border (ℝ → FramePair A) (ℝ → FramePair A)} {k : ℕ} {v : Fin k → ℝ → FramePair A}

/-- **Coordinates on the kernel** that integrate against smooth functions with compact support.  If
the solutions `v` are a basis of the kernel for one weight, then there are such equations with the
values of the dual basis on `v`, and for each weight they are a framing if and only if the operator
is onto and `v` is a basis of its kernel. -/
theorem exists_coordinates {ε : ℝ} (hb : IsTestBorder P b)
    (hD : IsLinearOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0))
    (hf : (classBorder b).IsFraming (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0)
      (classForms A))
    (hv : ∀ j, (Submodule.Quotient.mk (v j) : SectionClass A) ∈ sobolevSpace P ε 1 ∧
      extend P ε D (Submodule.Quotient.mk (v j)) = 0)
    (h : ∀ u ∈ sobolevSpace P ε 1, extend P ε D u = 0 →
      ∃! c : Fin k → ℝ, ∑ j, c j • Submodule.Quotient.mk (v j) = u) :
    ∃ Q : (ℝ → FramePair A) → Fin k → ℝ, IsTestBorder P ⟨0, k, Fin.elim0, Q, 0⟩ ∧
      (Matrix.of fun i j => Q (v j) i) = 1 ∧ ∀ δ : ℝ,
        IsLinearOn (extend P δ D) (sobolevSpace P δ 1) (sobolevSpace P δ 0) →
        (classBorder b).IsFraming (extend P δ D) (sobolevSpace P δ 1) (sobolevSpace P δ 0)
          (classForms A) →
        (∀ j, (Submodule.Quotient.mk (v j) : SectionClass A) ∈ sobolevSpace P δ 1 ∧
          extend P δ D (Submodule.Quotient.mk (v j)) = 0) →
        ((classBorder ⟨0, k, Fin.elim0, Q, 0⟩).IsFraming (extend P δ D) (sobolevSpace P δ 1)
            (sobolevSpace P δ 0) (classForms A) ↔
          SurjOn (extend P δ D) (sobolevSpace P δ 1) (sobolevSpace P δ 0) ∧
            ∀ u ∈ sobolevSpace P δ 1, extend P δ D u = 0 →
              ∃! c : Fin k → ℝ, ∑ j, c j • Submodule.Quotient.mk (v j) = u) := by
  obtain ⟨⟨E, hE, hl⟩, F, hF⟩ := hD
  rw [← hE] at hv hf h
  rw [← hF] at hf
  let W : Matrix (Fin b.n) (Fin k) ℝ := Matrix.of fun i j => b.Q (v j) i
  have hW : W.mulVecLin.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun c hc => ?_
    let L' : E →ₗ[ℝ] SectionClass A := hl.mk' _
    let q : E →ₗ[ℝ] Fin b.n → ℝ :=
      { toFun := fun u => (classBorder b).Q u
        map_add' := fun u w => hf.2.2.1 u u.2 w w.2
        map_smul' := fun c u => hf.2.2.2.1 c u u.2 }
    let x (j : Fin k) : E := ⟨_, (hv j).1⟩
    have h1 : q (∑ j, c j • x j) = 0 := by
      simp only [map_sum, map_smul]
      rw [← hc]
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, mul_comm (c _)]
      exact Finset.sum_congr rfl fun j _ => congrArg (· * c j) (congrFun (hb.classBorder_mk _) i)
    have h2 : L' (∑ j, c j • x j) = 0 := by
      simp only [map_sum, map_smul]
      exact Finset.sum_eq_zero fun j _ => (congrArg (c j • ·) (hv j).2).trans (smul_zero _)
    have h3 : ∑ j, c j • x j = 0 := by
      refine Subtype.ext (congrArg Prod.fst ((hf.2.2.2.2 0 F.zero_mem 0).unique
        (y₁ := (_, 0)) (y₂ := (_, 0)) ⟨Subtype.prop _, ?_⟩ ⟨E.zero_mem, ?_⟩))
      · exact extend_zero_eq_iff.2 ⟨h2, h1⟩
      · exact extend_zero_eq_iff.2 ⟨hl.map_zero, map_zero q⟩
    exact (h 0 E.zero_mem hl.map_zero).unique
      ((map_sum E.subtype _ _).symm.trans (congrArg E.subtype h3)) (by simp)
  obtain ⟨f, hf'⟩ := W.mulVecLin.exists_leftInverse_of_injective hW
  have hQ : (Matrix.of fun i j => f (b.Q (v j)) i) = 1 := by
    refine Matrix.ext fun i j => ?_
    have h1 := congrFun (LinearMap.congr_fun hf' (Pi.single j 1)) i
    rw [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h1
    exact h1.trans (by simp [Matrix.one_apply, Pi.single_apply])
  have htest : IsTestBorder P ⟨0, k, Fin.elim0, fun u => f (b.Q u), 0⟩ := by
    refine ⟨fun j => j.elim0, fun i => ?_⟩
    have h1 : (fun u => f (b.Q u) i) =
        ∑ l, f (fun j => if l = j then 1 else 0) i • fun u => b.Q u l := by
      ext u
      refine (congrFun (f.pi_apply_eq_sum_univ (b.Q u)) i).trans ?_
      simp [mul_comm]
    exact h1 ▸ Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hb.2 l)
  refine ⟨fun u => f (b.Q u), htest, hQ, fun δ ⟨⟨E, hE, hl⟩, F, hF⟩ hf hv => ?_⟩
  rw [← hE] at hv hf ⊢
  rw [← hF] at hf ⊢
  refine isFraming_iff_surjOn hl hv rfl rfl (fun i => ⟨_, htest.2 i, rfl⟩)
    (f ∘ₗ { toFun := fun u => (classBorder b).Q u
            map_add' := fun u w => hf.2.2.1 u u.2 w w.2
            map_smul' := fun c u => hf.2.2.2.1 c u u.2 }) (fun _ => rfl) ?_
  simp only [htest.classBorder_mk]
  exact ((congrArg Matrix.det hQ).trans Matrix.det_one).trans_ne one_ne_zero

/-- **Solutions give an orientation** of an operator that has a framing if and only if, for all
small weights, the operator is onto and they are a basis of its kernel. -/
theorem exists_isGivenByKernel_iff_of_isFraming
    (hD : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsLinearOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0))
    (hb : IsFraming P D b)
    (hv : ∀ j, v j ∈ cylinderSections P ∧ D (v j) = 0 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Submodule.Quotient.mk (v j) : SectionClass A) ∈ sobolevSpace P ε 1 ∧
        extend P ε D (Submodule.Quotient.mk (v j)) = 0) :
    (∃ o : DetOrientation P D, o.IsGivenByKernel v) ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SurjOn (extend P ε D) (sobolevSpace P ε 1) (sobolevSpace P ε 0) ∧
        ∀ u ∈ sobolevSpace P ε 1, extend P ε D u = 0 →
          ∃! c : Fin k → ℝ, ∑ j, c j • Submodule.Quotient.mk (v j) = u := by
  have hv' := eventually_all.2 fun j => (hv j).2.2
  refine ⟨fun ⟨o, h⟩ => h.surjOn_and_existsUnique hD, fun h => ?_⟩
  obtain ⟨ε, h1, h2, h3, h4⟩ := (hD.and (hb.2.and (hv'.and h))).exists
  obtain ⟨Q, hQ, hQ1, hQ2⟩ := exists_coordinates hb.1 h1 h2 h3 h4.2
  have hf : IsFraming P D ⟨0, k, Fin.elim0, Q, 0⟩ := by
    refine ⟨hQ, ?_⟩
    filter_upwards [hD, hb.2, hv', h] with δ h1 h2 h3 h4 using (hQ2 δ h1 h2 h3).2 h4
  exact ⟨Quot.mk _ ⟨_, hf⟩, hv, _, ⟨hf, rfl⟩, rfl, rfl,
    zero_lt_one.trans_eq ((congrArg Matrix.det hQ1).trans Matrix.det_one).symm⟩

end Equations

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {P : BifoldBundle A} {g : BifoldMetric A} [IsManifold I ∞ M] [I.Boundaryless] [CompactSpace M]
  [T2Space M] [Nonempty M] (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) (ξ : UnitField g)
  {w : Set M} (π : Perturbation A univ w) (L : SpinLift P (univ \ (∅ ∪ w))) {α : FrameOneForm A}
  (hα : P.IsConnection α)

include ho hA hα

/-- The operator of a connection is linear on the Sobolev spaces of all small weights. -/
private theorem eventually_isLinearOn : ∀ᶠ ε in 𝓝[>] (0 : ℝ), SingularInstanton.IsLinearOn
    (extend P ε (endOperator ξ π L α)) (sobolevSpace P ε 1) (sobolevSpace P ε 0) := by
  rw [← switchedOperator_zero_zero]
  exact (exists_isSlidingFamily ho hA ξ π L hα).choose_spec.eventually_isLinearOn 0 0

/-- Smooth solutions are solutions on the Sobolev spaces of all small weights. -/
private theorem eventually_endOperator_eq_zero {u : ℝ → FramePair A} (hu : u ∈ cylinderSections P)
    (h0 : endOperator ξ π L α u = 0) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Submodule.Quotient.mk u : SectionClass A) ∈ sobolevSpace P ε 1 ∧
        extend P ε (endOperator ξ π L α) (Submodule.Quotient.mk u) = 0 := by
  rw [← switchedOperator_zero_zero] at h0 ⊢
  exact (exists_isSlidingFamily ho hA ξ π L hα).choose_spec.eventually_extend_eq_zero 0 0
    (mem_weightedSections_of_mem_cylinderSections hu) h0

/-- **Solutions give an orientation** if and only if, for all small weights, the operator is onto
and they are a basis of its kernel. -/
theorem exists_isGivenByKernel_iff {k : ℕ} {v : Fin k → ℝ → FramePair A}
    (hv : ∀ j, v j ∈ cylinderSections P ∧ endOperator ξ π L α (v j) = 0) :
    (∃ o : DetOrientation P (endOperator ξ π L α), o.IsGivenByKernel v) ↔ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      SurjOn (extend P ε (endOperator ξ π L α)) (sobolevSpace P ε 1) (sobolevSpace P ε 0) ∧
        ∀ u ∈ sobolevSpace P ε 1, extend P ε (endOperator ξ π L α) u = 0 →
          ∃! c : Fin k → ℝ, ∑ j, c j • Submodule.Quotient.mk (v j) = u :=
  let ⟨_, hb⟩ := exists_isFraming_endOperator ho hA ξ hα (π := π) (L := L)
  exists_isGivenByKernel_iff_of_isFraming (eventually_isLinearOn ho hA ξ π L hα) hb fun j =>
    ⟨(hv j).1, (hv j).2, eventually_endOperator_eq_zero ho hA ξ π L hα (hv j).1 (hv j).2⟩

end InstantonFloer.Admissible.DetOrientation
