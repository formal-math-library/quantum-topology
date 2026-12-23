/-
Fillings of the bar resolution of SL(n, ℂ) by smooth chains exist.
-/
import Canon.Lemmas.FurtherNotions.ComplexVolume.BarFillings
import Canon.Lemmas.Ptolemy.CosetCycles
import Canon.Lemmas.Ptolemy.GenericTuple

/-!
# Existence of bar fillings

A smooth chain of matrices that bounds a singular chain of `SL(n, ℂ)` bounds a smooth chain of
matrices of determinant one, and one of upper unitriangular matrices if it consists of such. As
`SL(n, ℂ)` is connected and has no homology in degrees one and two, the bar resolution maps to the
smooth chains up to degree three.

## Main results

* `Manifold.exists_chainBoundary_zero_eq_of_retraction`: smooth paths between points.
* `Gauge.exists_chainBoundary_eq`: smooth chains in `SL(n, ℂ)` and in `N`.
* `Gauge.exists_isBarFilling`: bar fillings exist.
-/

open Finsupp SingularSubdivision Matrix Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator Real

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : M → V}
  {U : Set V} {r : V → M}

/-- Points of a smooth retract that bound a singular chain bound a smooth chain. -/
theorem exists_chainBoundary_zero_eq_of_retraction (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U) (hmem : ∀ x, ι x ∈ U) (hrι : ∀ x, r (ι x) = x)
    {c : SmoothSimplex I M 0 →₀ ℤ} {w : SChain M 1} (hw : sbdry M 0 w = toSChain 0 c) :
    ∃ v : SmoothSimplex I M 1 →₀ ℤ, chainBoundary 0 v = c := by
  have h𝒰 := iUnion_interior_hull hι.continuous hU hmem
  let K := straight hι.continuous r hr.continuousOn
  let D := hop {S : Set M | convexHull ℝ (ι '' S) ⊆ U}
  have hD : ∀ z, D 0 z = 0 := fun z => by
    suffices h : D 0 = 0 from LinearMap.congr_fun h z
    refine schain_hom_ext fun σ => hop_single_of_isSmall ⟨{σ (vertices 0 0)}, ?_, ?_⟩
    · show convexHull ℝ (ι '' {σ (vertices 0 0)}) ⊆ U
      rw [image_singleton, convexHull_singleton, singleton_subset_iff]
      exact hmem _
    · rintro _ ⟨t, rfl⟩
      exact congrArg σ (Subsingleton.elim t _)
  obtain ⟨w₁, hw₁, hb⟩ : ∃ w₁ : SChain M 1,
      SmallSupp {S : Set M | convexHull ℝ (ι '' S) ⊆ U} w₁ ∧ sbdry M 0 w₁ = toSChain 0 c := by
    refine ⟨w - sbdry M 1 (D 1 w), ?_, by rw [map_sub, hw, sbdry_sbdry, sub_zero]⟩
    have h := smallSupp_sub_hop h𝒰 w
    rwa [show hop _ 0 (sbdry M 0 w) = 0 from hD _, sub_zero] at h
  have h := congrArg (sbdry M 0)
    (sbdry_prismChain_straight (hι := hι.continuous) (hr := hr.continuousOn) hrι hw₁)
  rw [map_add, sbdry_sbdry, zero_add, map_sub (sbdry M 0), hb] at h
  obtain ⟨v, hv⟩ := exists_toSChain_eq (I := I) (Submodule.sub_mem _
    (moveChain_straight_mem (hι := hι.continuous) (hr := hr.continuousOn) hU hr w₁)
    (map_mem_supported (prismChain K 0) (fun σ hσ => by
      simp only [prismChain, linearCombination_single, one_smul]
      exact real_mem_supported (straight_mem hι hU hr hσ) _) (toSChain_mem c)))
  refine ⟨v, toSChain_injective ?_⟩
  rw [← sbdry_toSChain, hv, map_sub (sbdry M 0), h]
  abel

end Manifold

namespace Gauge

variable {n k : ℕ}

/-- A smooth chain of matrices that bounds in `SL(n, ℂ)` bounds a smooth chain with simplices in
the image of any smooth map that fixes the matrices of the chain. -/
theorem exists_chainBoundary_pushChain_eq {c : MatrixChain n k}
    {w : SChain (SpecialLinearGroup (Fin n) ℂ) (k + 1)}
    (hw : push (matrixOf n) k (sbdry _ k w) = Manifold.toSChain k c)
    {r : detSlit n → Matrix (Fin n) (Fin n) ℂ}
    (hr : ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) ∞ r)
    (hfix : ∀ τ ∈ (sbdry _ k w).support, ∀ t, r (slInclusion n (τ t)) = τ t) :
    ∃ v, Manifold.chainBoundary k (Manifold.pushChain hr (k + 1) v) = c := by
  classical
  obtain ⟨c', hc', hcw⟩ := MatrixChain.exists_pushChain_eq hw
  have hcw' := hcw
  rw [push_sbdry] at hcw
  obtain ⟨v, hv⟩ : ∃ v : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (detSlit n)
      (k + 1) →₀ ℤ, Manifold.chainBoundary k v = c' := by
    cases k with
    | zero =>
      exact Manifold.exists_chainBoundary_zero_eq_of_retraction contMDiff_subtype_val
        (detSlit n).2 (contMDiffOn_intoDetSlit n) (fun x => x.2) (intoDetSlit_coe n) hcw.symm
    | succ k =>
      exact Manifold.exists_chainBoundary_eq_of_retraction contMDiff_subtype_val
        (detSlit n).2 (contMDiffOn_intoDetSlit n) (fun x => x.2) (intoDetSlit_coe n) hcw.symm
  refine ⟨v, ?_⟩
  rw [Manifold.chainBoundary_pushChain, hv, ← hc']
  refine mapDomain_congr fun σ hσ => Subtype.ext (funext fun t => ?_)
  have h := Manifold.mem_support_toSChain hσ
  rw [hcw'] at h
  obtain ⟨τ, hτ, e⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h)
  have et : slInclusion n (τ t) = σ.1 t := DFunLike.congr_fun e t
  show r (σ.1 t) = (σ.1 t).1
  rw [← et]
  exact hfix τ hτ t

/-- The upper unitriangular part of a matrix lies in the group `N`. -/
theorem upperUnitPart_mem (Z : Matrix (Fin n) (Fin n) ℂ) :
    (⟨upperUnitPart Z, det_upperUnitPart Z⟩ : SpecialLinearGroup (Fin n) ℂ) ∈
      Ptolemy.unipotentSubgroup n :=
  (Ptolemy.mem_unipotentSubgroup_iff _).2 fun j hj r hr => by
    refine (if_pos (show (⟨j, hj⟩ : Fin n) ≤ r from hr)).trans ?_
    rw [Matrix.one_apply]
    simp only [Fin.ext_iff]

/-- The upper unitriangular part of an element of `N` is the element. -/
theorem upperUnitPart_of_mem {a : SpecialLinearGroup (Fin n) ℂ}
    (ha : a ∈ Ptolemy.unipotentSubgroup n) : upperUnitPart (a : Matrix (Fin n) (Fin n) ℂ) = a := by
  ext i j
  by_cases h : j ≤ i
  · have h' := (Ptolemy.mem_unipotentSubgroup_iff a).1 ha j j.2 i h
    simpa [upperUnitPart, h, Matrix.one_apply, Fin.ext_iff] using h'.symm
  · simp [upperUnitPart, h]

/-- A smooth chain of matrices that bounds in `SL(n, ℂ)` bounds a smooth chain with simplices in
`SL(n, ℂ)`, and in `N` if the chain lies in `N`. -/
theorem exists_chainBoundary_eq {c : MatrixChain n k}
    {w : SChain (SpecialLinearGroup (Fin n) ℂ) (k + 1)}
    (hw : push (matrixOf n) k (sbdry _ k w) = Manifold.toSChain k c) {P : Prop}
    (hP : P → ∀ τ ∈ (sbdry _ k w).support, ∀ t, τ t ∈ Ptolemy.unipotentSubgroup n) :
    ∃ d : MatrixChain n (k + 1), Manifold.chainBoundary k d = c ∧
      ∀ σ ∈ d.support, ∀ t, ∃ u : SpecialLinearGroup (Fin n) ℂ,
        σ.1 t = u ∧ (P → u ∈ Ptolemy.unipotentSubgroup n) := by
  classical
  by_cases h : P
  · obtain ⟨v, hv⟩ := exists_chainBoundary_pushChain_eq hw
      (r := fun x => upperUnitPart x.1)
      (contDiff_upperUnitPart.contMDiff.comp contMDiff_subtype_val)
      fun τ hτ t => upperUnitPart_of_mem (hP h τ hτ t)
    refine ⟨_, hv, fun σ hσ t => ?_⟩
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    exact ⟨_, rfl, fun _ => upperUnitPart_mem (τ.1 t).1⟩
  · obtain ⟨v, hv⟩ := exists_chainBoundary_pushChain_eq hw (r := unitDet n) (unitDet n).smooth'
      fun τ _ t => unitDet_apply_of_det_eq_one n (τ t).2
    refine ⟨_, hv, fun σ hσ t => ?_⟩
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    exact ⟨⟨unitDet n (τ.1 t), (unitDet n).mem' _⟩, rfl, fun h' => absurd h' h⟩

variable (n) in
/-- The smooth simplices of `SL(n, ℂ)`, and of `N` if `P` holds. -/
def specialSimplices (k : ℕ) (P : Prop) : Set (Manifold.SmoothSimplex
    𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ) (Matrix (Fin n) (Fin n) ℂ) k) :=
  {σ | ∀ t, ∃ u : SpecialLinearGroup (Fin n) ℂ,
    σ.1 t = u ∧ (P → u ∈ Ptolemy.unipotentSubgroup n)}

/-- The terms of the boundary of the bar resolution lie in `SL(n, ℂ)`, and in `N`. -/
theorem boundary_mem_specialSimplices
    {S : ∀ k, (Fin k → SpecialLinearGroup (Fin n) ℂ) → MatrixChain n k}
    (hS : ∀ g, S k g ∈ supported ℤ ℤ
      (specialSimplices n k (∀ i, g i ∈ Ptolemy.unipotentSubgroup n)))
    (g : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) :
    MatrixChain.mulLeft (g 0) k (S k (Fin.tail g)) +
        ∑ j : Fin (k + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • S k (Fin.contractNth j (· * ·) g) ∈
      supported ℤ ℤ (specialSimplices n k (∀ i, g i ∈ Ptolemy.unipotentSubgroup n)) := by
  classical
  refine Submodule.add_mem _ (fun σ hσ t => ?_) (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ fun σ hσ t => ?_)
  · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ)
    obtain ⟨u, hu, hu'⟩ := hS _ hτ t
    exact ⟨g 0 * u, congrArg ((g 0 : Matrix (Fin n) (Fin n) ℂ) * ·) hu,
      fun hg => mul_mem (hg 0) (hu' fun i => hg i.succ)⟩
  · obtain ⟨u, hu, hu'⟩ := hS _ hσ t
    refine ⟨u, hu, fun hg => hu' fun i => ?_⟩
    rw [Fin.contractNth]
    split_ifs
    exacts [hg _, mul_mem (hg _) (hg _), hg _]

/-- The terms of the boundary of the bar resolution bound in `SL(n, ℂ)`. -/
theorem exists_sbdry_eq_boundary
    {S : ∀ k, (Fin k → SpecialLinearGroup (Fin n) ℂ) → MatrixChain n k} (hk : k < 3)
    (h0 : ∃ σ, S 0 ![] = Finsupp.single σ 1 ∧ ∀ t, σ.1 t = 1)
    (h1 : ∀ j < k, ∀ g : Fin (j + 1) → SpecialLinearGroup (Fin n) ℂ,
      Manifold.chainBoundary j (S (j + 1) g) = MatrixChain.mulLeft (g 0) j (S j (Fin.tail g)) +
        ∑ i : Fin (j + 1), (-1 : ℤ) ^ ((i : ℕ) + 1) • S j (Fin.contractNth i (· * ·) g))
    (hS : ∀ g, S k g ∈ supported ℤ ℤ
      (specialSimplices n k (∀ i, g i ∈ Ptolemy.unipotentSubgroup n)))
    (g : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ) :
    ∃ w : SChain (SpecialLinearGroup (Fin n) ℂ) (k + 1),
      push (matrixOf n) k (sbdry _ k w) =
        Manifold.toSChain k (MatrixChain.mulLeft (g 0) k (S k (Fin.tail g)) +
          ∑ j : Fin (k + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • S k (Fin.contractNth j (· * ·) g)) := by
  cases k with
  | zero =>
    obtain ⟨σ, hσ, hσ'⟩ := h0
    obtain ⟨τ, hτ0, hτ1⟩ := Ptolemy.exists_edge 1 (g 0)
    refine ⟨single τ 1, ?_⟩
    have e : ∀ x, S 0 x = single σ 1 := fun x => by rw [← hσ]; congr; exact Subsingleton.elim _ _
    have hf : ∀ (i : Fin 2) (t : Splx 0), face 0 i t = vertices 1 (i.succAbove 0) := fun i t => by
      rw [Subsingleton.elim t (vertices 0 0), face_eq_affine]
      exact affine_vertex _ _
    have hT : ∀ υ : Manifold.SmoothSimplex 𝓘(ℝ, Matrix (Fin n) (Fin n) ℂ)
        (Matrix (Fin n) (Fin n) ℂ) 0, Manifold.toSChain 0 (single υ 1) =
          single (⟨υ.1, υ.continuous⟩ : C(Splx 0, Matrix (Fin n) (Fin n) ℂ)) 1 :=
      fun υ => mapDomain_single
    have e0 : (matrixOf n).comp (τ.comp (face 0 0)) = ⟨fun t => g 0 * σ.1 t, by
        simp only [hσ', continuous_const]⟩ := ContinuousMap.ext fun t => by
      show ((τ (face 0 0 t)).1 : Matrix (Fin n) (Fin n) ℂ) = g 0 * σ.1 t
      rw [hf, hσ', mul_one]
      exact congrArg Subtype.val hτ1
    have e1 : (matrixOf n).comp (τ.comp (face 0 1)) = ⟨σ.1, σ.continuous⟩ :=
      ContinuousMap.ext fun t => by
        show ((τ (face 0 1 t)).1 : Matrix (Fin n) (Fin n) ℂ) = σ.1 t
        rw [hf, hσ']
        exact congrArg Subtype.val hτ0
    rw [sbdry_single, Fin.sum_univ_two, Fin.sum_univ_one, e, e, MatrixChain.mulLeft,
      Manifold.pushChain_single, map_add, map_add, map_smul, map_smul, map_smul, push_single,
      push_single, hT, hT, e0, e1]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, zero_add, one_smul]
    rfl
  | succ k =>
    obtain ⟨z, hz⟩ := MatrixChain.exists_push_eq fun σ hσ t => by
      obtain ⟨u, hu, -⟩ := boundary_mem_specialSimplices hS g hσ t
      rw [hu]
      exact u.2
    obtain ⟨w, hw⟩ := exists_sbdry_eq_of_sbdry_eq_zero (by omega) (z := z) (by
      refine push_matrixOf_injective ?_
      rw [push_sbdry, hz, Manifold.sbdry_toSChain, mulLeft_add_sum_contractNth,
        chainBoundary_sum_tupleChain (h1 k (Nat.lt_succ_self k)), map_zero, map_zero])
    exact ⟨w, hw ▸ hz⟩

/-- **Bar fillings exist.** -/
theorem exists_isBarFilling (n : ℕ) : ∃ S, IsBarFilling (n := n) S := by
  suffices h : ∀ K ≤ 3, ∃ S : ∀ k, (Fin k → SpecialLinearGroup (Fin n) ℂ) → MatrixChain n k,
      (∃ σ, S 0 ![] = Finsupp.single σ 1 ∧ ∀ t, σ.1 t = 1) ∧
      (∀ k < K, ∀ g : Fin (k + 1) → SpecialLinearGroup (Fin n) ℂ,
        Manifold.chainBoundary k (S (k + 1) g) = MatrixChain.mulLeft (g 0) k (S k (Fin.tail g)) +
          ∑ j : Fin (k + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • S k (Fin.contractNth j (· * ·) g)) ∧
      ∀ k g, S k g ∈ supported ℤ ℤ
        (specialSimplices n k (∀ i, g i ∈ Ptolemy.unipotentSubgroup n)) by
    obtain ⟨S, h0, h1, h2⟩ := h 3 le_rfl
    exact ⟨S, h0, h1, fun k g σ hσ => h2 k g hσ⟩
  intro K
  induction K with
  | zero =>
    intro _
    refine ⟨fun k _ => match k with
      | 0 => single ⟨fun _ => 1, univ, fun _ => 1, isOpen_univ, subset_univ _, contMDiffOn_const,
          fun _ => rfl⟩ 1
      | _ + 1 => 0, ⟨_, rfl, fun _ => rfl⟩, fun k hk => absurd hk (Nat.not_lt_zero k),
      fun k g => ?_⟩
    cases k with
    | zero => exact single_mem_supported ℤ 1 fun t => ⟨1, rfl, fun _ => one_mem _⟩
    | succ k => exact Submodule.zero_mem _
  | succ K ih =>
    intro hK
    obtain ⟨S, h0, h1, h2⟩ := ih (by omega)
    choose w hw using exists_sbdry_eq_boundary (by omega) h0 h1 (h2 K)
    choose d hd hd' using fun g => exists_chainBoundary_eq (hw g)
      (P := ∀ i, g i ∈ Ptolemy.unipotentSubgroup n) fun hg τ hτ t => by
        obtain ⟨σ, hσ, e⟩ := MatrixChain.exists_mem_support (hw g) hτ
        obtain ⟨u, hu, hu'⟩ := boundary_mem_specialSimplices (h2 K) g hσ t
        rw [show τ t = u from Subtype.ext ((e t).symm.trans hu)]
        exact hu' hg
    refine ⟨Function.update S (K + 1) d, ?_, fun k hk g => ?_, fun k g => ?_⟩
    · rwa [Function.update_of_ne (by omega)]
    · rw [Function.update_of_ne (by omega : k ≠ K + 1)]
      obtain hk' | rfl := Nat.lt_succ_iff_lt_or_eq.1 hk
      · rw [Function.update_of_ne (by omega), h1 k hk']
      · rw [Function.update_self, hd]
    · obtain rfl | hk := eq_or_ne k (K + 1)
      · rw [Function.update_self]
        exact fun σ hσ => hd' g σ hσ
      · rw [Function.update_of_ne hk]
        exact h2 k g

end Gauge

end
