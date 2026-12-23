/-
The r-matrices of the nondegenerate invariant elements of a semisimple Lie algebra.
-/
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.FiniteType

/-!
# The coefficients of an invariant element at the simple roots

Let `C` be of finite type, `c` a nondegenerate invariant element and `B` the form that it inverts.
Then `c = r + r₂₁` for exactly one `r` with `r₂₁` a standard r-matrix, and `r` differs from
`∑ (B (E i) (F i))⁻¹ • F i ⊗ E i` by brackets in both factors and a symmetric part in the Cartan
span.  For a simple Lie algebra any two of these `r` are therefore multiples of one another.  The
results are in the namespace `FurtherTheory.DualPoissonFiniteType`.

* `exists_rMatrix`, `rMatrix_eq`: the r-matrix of an invariant element exists and is unique.
* `sub_sum_mem`: its coefficients at the simple roots.
* `exists_smul_standard`, `standard_iff_smul`: for a simple Lie algebra the r-matrices, and the
  standard structures, are multiples of one another.
-/

noncomputable section

open TensorProduct CartanMatrix CartanMatrix.DualPoissonUnique QuantumGroup

namespace FurtherTheory.DualPoissonFiniteType

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [Fintype I] in
/-- The nilradicals are spanned by the generators and the brackets. -/
theorem nilradical_le (C : CartanDatum I) :
    (posNilradical C.cartan).toSubmodule ≤ Submodule.span ℂ (Set.range (serreE C.cartan)) ⊔
        Submodule.span ℂ {z | ∃ x ∈ posNilradical C.cartan, ∃ y ∈ posNilradical C.cartan,
          z = ⁅x, y⁆} ∧
      (negNilradical C.cartan).toSubmodule ≤ Submodule.span ℂ (Set.range (serreF C.cartan)) ⊔
        Submodule.span ℂ {z | ∃ x ∈ negNilradical C.cartan, ∃ y ∈ negNilradical C.cartan,
          z = ⁅x, y⁆} := by
  constructor <;> intro x hx <;> induction hx using LieSubalgebra.lieSpan_induction with
  | mem y hy => exact Submodule.mem_sup_left (Submodule.subset_span hy)
  | zero => exact zero_mem _
  | add u v _ _ hu hv => exact add_mem hu hv
  | smul c u _ hu => exact Submodule.smul_mem _ c hu
  | lie u v hu hv _ _ => exact Submodule.mem_sup_right (Submodule.subset_span ⟨u, hu, v, hv, rfl⟩)

omit [Fintype I] in
/-- Pure tensors of sums of brackets are sums of tensors of brackets. -/
theorem tmul_mem_span_lie {x y : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ Submodule.span ℂ {z | ∃ a ∈ posNilradical C.cartan, ∃ b ∈ posNilradical C.cartan,
      z = ⁅a, b⁆})
    (hy : y ∈ Submodule.span ℂ {z | ∃ a ∈ negNilradical C.cartan, ∃ b ∈ negNilradical C.cartan,
      z = ⁅a, b⁆}) :
    y ⊗ₜ x ∈ Submodule.span ℂ {z : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] _ |
      ∃ x ∈ negNilradical C.cartan, ∃ x' ∈ negNilradical C.cartan,
        ∃ y ∈ posNilradical C.cartan, ∃ y' ∈ posNilradical C.cartan, z = ⁅x, x'⁆ ⊗ₜ ⁅y, y'⁆} := by
  have h := Submodule.apply_mem_map₂ (TensorProduct.mk ℂ _ _) hy hx
  rw [Submodule.map₂_span_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, _, ⟨a', ha', b', hb', rfl⟩, rfl⟩
  exact ⟨a, ha, b, hb, a', ha', b', hb', rfl⟩

/-- An element of `𝔫₋ ⊗ 𝔫₊` in terms of the simple root vectors. -/
theorem exists_simple_parts
    {u : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hu : u ∈ Submodule.span ℂ {z : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] _ |
      ∃ y ∈ negNilradical C.cartan, ∃ x ∈ posNilradical C.cartan, z = y ⊗ₜ x}) :
    ∃ a b : I → Matrix.ToLieAlgebra ℂ C.cartan,
      (∀ i, a i ∈ posNilradical C.cartan) ∧
      (∀ i, b i ∈ Submodule.span ℂ {z | ∃ x ∈ negNilradical C.cartan,
        ∃ y ∈ negNilradical C.cartan, z = ⁅x, y⁆}) ∧
      u - (∑ i, serreF C.cartan i ⊗ₜ a i + ∑ i, b i ⊗ₜ serreE C.cartan i) ∈
        Submodule.span ℂ {z | ∃ x ∈ negNilradical C.cartan, ∃ x' ∈ negNilradical C.cartan,
          ∃ y ∈ posNilradical C.cartan, ∃ y' ∈ posNilradical C.cartan,
            z = ⁅x, x'⁆ ⊗ₜ ⁅y, y'⁆} := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨y, hy, x, hx, rfl⟩ := hu
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 ((nilradical_le C).2 hy)
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.1 ((nilradical_le C).1 hx)
    obtain ⟨s, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hy₁
    obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hx₁
    refine ⟨fun i => s i • (∑ j, t j • serreE C.cartan j + x₂), fun j => t j • y₂,
      fun i => SMulMemClass.smul_mem _ hx, fun j => Submodule.smul_mem _ _ hy₂, ?_⟩
    convert tmul_mem_span_lie hx₂ hy₂ using 1
    simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', add_tmul, sum_tmul]
    rw [tmul_add y₂, tmul_sum y₂]
    simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    abel
  | zero => exact ⟨0, 0, fun _ => zero_mem _, fun _ => zero_mem _, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨a, b, ha, hb, h⟩ := hu
    obtain ⟨a', b', ha', hb', h'⟩ := hv
    refine ⟨a + a', b + b', fun i => add_mem (ha i) (ha' i), fun i => add_mem (hb i) (hb' i), ?_⟩
    convert add_mem h h' using 1
    simp only [Pi.add_apply, tmul_add, add_tmul, Finset.sum_add_distrib]
    abel
  | smul c u _ hu =>
    obtain ⟨a, b, ha, hb, h⟩ := hu
    refine ⟨c • a, c • b, fun i => SMulMemClass.smul_mem c (ha i),
      fun i => Submodule.smul_mem _ c (hb i), ?_⟩
    convert Submodule.smul_mem _ c h using 1
    simp only [Pi.smul_apply, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_sub,
      smul_add, Finset.smul_sum]

/-- A linear map that vanishes on a set vanishes on its span. -/
theorem map_eq_zero_of_mem_span {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (L : V →ₗ[ℂ] W) {S : Set V} (h : ∀ z ∈ S, L z = 0) {x : V}
    (hx : x ∈ Submodule.span ℂ S) : L x = 0 :=
  LinearMap.mem_ker.1 ((Submodule.span_le (p := LinearMap.ker L)).2 h hx)

omit [Fintype I] in
/-- If `E i` vanishes then so does `F i`. -/
theorem serreF_eq_zero {i : I} (h : serreE C.cartan i = 0) : serreF C.cartan i = 0 := by
  have hH : serreH C.cartan i = 0 := by
    have e := serre_lie_E_F C.cartan i i
    rwa [h, zero_lie, if_pos rfl, eq_comm] at e
  have e := serre_lie_H_F C.cartan i i
  rw [hH, zero_lie, C.cartan_diag, eq_comm, neg_eq_zero, ofNat_smul_eq_nsmul, two_nsmul,
    ← two_smul ℂ] at e
  exact (smul_eq_zero.1 e).resolve_left two_ne_zero

/-- **The coefficients of an invariant element.**  If `r₂₁` is a standard r-matrix, then the simple
part of `r` is `∑ (B (E i) (F i))⁻¹ • F i ⊗ E i`, with `B` the form that `r + r₂₁` inverts. -/
theorem sub_sum_mem (hC : C.IsFiniteType)
    {r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hr : IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r))
    {B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hs : ∀ x y, B x y = B y x) (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hc : ∀ z, contract (B z) (r + TensorProduct.comm ℂ _ _ r) = z) :
    r - ∑ i, (B (serreE C.cartan i) (serreF C.cartan i))⁻¹ •
        (serreF C.cartan i ⊗ₜ serreE C.cartan i) ∈
      Submodule.span ℂ {z | ∃ x ∈ negNilradical C.cartan, ∃ x' ∈ negNilradical C.cartan,
          ∃ y ∈ posNilradical C.cartan, ∃ y' ∈ posNilradical C.cartan, z = ⁅x, x'⁆ ⊗ₜ ⁅y, y'⁆} ⊔
        Submodule.span ℂ {z | ∃ x ∈ cartanSpan C.cartan, ∃ y ∈ cartanSpan C.cartan,
          z = x ⊗ₜ y + y ⊗ₜ x} := by
  -- the values of the form that vanish for reasons of height
  have h0 : ∀ {x}, x ∈ cartanSpan C.cartan → x ∈ heightSum C ({0} : Set ℤ) := fun hx =>
    Submodule.mem_iSup_of_mem ⟨0, rfl⟩ (cartanSpan_le C hx)
  have hE : ∀ k, serreE C.cartan k ∈ heightSum C ({1} : Set ℤ) := fun k =>
    Submodule.mem_iSup_of_mem ⟨1, rfl⟩ (serreE_mem C k)
  have hF : ∀ k, serreF C.cartan k ∈ heightSum C ({-1} : Set ℤ) := fun k =>
    Submodule.mem_iSup_of_mem ⟨-1, rfl⟩ (serreF_mem C k)
  have hz : ∀ {S T : Set ℤ}, (∀ a ∈ S, ∀ b ∈ T, a + b ≠ 0) → ∀ {x y}, x ∈ heightSum C S →
      y ∈ heightSum C T → B x y = 0 := fun {S T} h {x y} hx hy => form_eq_zero_sums hC hi h hx hy
  have Epos : ∀ k {x}, x ∈ posNilradical C.cartan → B (serreE C.cartan k) x = 0 := fun k x hx =>
    hz (fun a (ha : a = 1) b (hb : 1 ≤ b) => by omega) (hE k) (pos_mem C hx)
  have Fneg : ∀ k {x}, x ∈ negNilradical C.cartan → B (serreF C.cartan k) x = 0 := fun k x hx =>
    hz (fun a (ha : a = -1) b (hb : b ≤ -1) => by omega) (hF k) (neg_mem_heightSum C hx)
  have E0 : ∀ k {x}, x ∈ cartanSpan C.cartan → B (serreE C.cartan k) x = 0 := fun k x hx =>
    hz (fun a (ha : a = 1) b (hb : b = 0) => by omega) (hE k) (h0 hx)
  have F0 : ∀ k {x}, x ∈ cartanSpan C.cartan → B (serreF C.cartan k) x = 0 := fun k x hx =>
    hz (fun a (ha : a = -1) b (hb : b = 0) => by omega) (hF k) (h0 hx)
  have Elie : ∀ k {x y}, x ∈ negNilradical C.cartan → y ∈ negNilradical C.cartan →
      B (serreE C.cartan k) ⁅x, y⁆ = 0 := fun k x y hx hy =>
    hz (T := {b | b ≤ -2}) (fun a (ha : a = 1) b (hb : b ≤ -2) => by omega) (hE k)
      (lie_mem_heightSum C (fun a (ha : a ≤ -1) b (hb : b ≤ -1) => show a + b ≤ -2 by omega)
        (neg_mem_heightSum C hx) (neg_mem_heightSum C hy))
  have Flie : ∀ k {x y}, x ∈ posNilradical C.cartan → y ∈ posNilradical C.cartan →
      B (serreF C.cartan k) ⁅x, y⁆ = 0 := fun k x y hx hy =>
    hz (T := {b | 2 ≤ b}) (fun a (ha : a = -1) b (hb : 2 ≤ b) => by omega) (hF k)
      (lie_mem_heightSum C (fun a (ha : 1 ≤ a) b (hb : 1 ≤ b) => show 2 ≤ a + b by omega)
        (pos_mem C hx) (pos_mem C hy))
  have hEF : ∀ i j, i ≠ j → B (serreE C.cartan i) (serreF C.cartan j) = 0 := fun i j =>
    form_serreE_serreF hC hi
  set β : I → ℂ := fun i => B (serreE C.cartan i) (serreF C.cartan i) with hβ
  -- the two parts of `r`
  obtain ⟨w, hw, s', hs', hws⟩ := Submodule.mem_sup.1 hr.2
  set u := TensorProduct.comm ℂ _ _ w with hu
  set s := TensorProduct.comm ℂ _ _ s' with hsdef
  have hrus : r = u + s := by
    rw [hu, hsdef, ← map_add, hws, comm_comm]
  have huspan : u ∈ Submodule.span ℂ {z : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] _ |
      ∃ y ∈ negNilradical C.cartan, ∃ x ∈ posNilradical C.cartan, z = y ⊗ₜ x} := by
    have h := Submodule.mem_map_of_mem (f := (TensorProduct.comm ℂ
      (Matrix.ToLieAlgebra ℂ C.cartan) (Matrix.ToLieAlgebra ℂ C.cartan)).toLinearMap) hw
    rw [Submodule.map_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, x, hx, by simp⟩
  have hsspan : s ∈ Submodule.span ℂ {z : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] _ |
      ∃ x ∈ cartanSpan C.cartan, ∃ y ∈ cartanSpan C.cartan, z = x ⊗ₜ y + y ⊗ₜ x} := by
    have h := Submodule.mem_map_of_mem (f := (TensorProduct.comm ℂ
      (Matrix.ToLieAlgebra ℂ C.cartan) (Matrix.ToLieAlgebra ℂ C.cartan)).toLinearMap) hs'
    rw [Submodule.map_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, by simp [add_comm]⟩
  obtain ⟨a, b, ha, hb, hV⟩ := exists_simple_parts huspan
  set V := u - (∑ i, serreF C.cartan i ⊗ₜ a i + ∑ i, b i ⊗ₜ serreE C.cartan i) with hVdef
  have huV : u = ∑ i, serreF C.cartan i ⊗ₜ a i + ∑ i, b i ⊗ₜ serreE C.cartan i + V := by
    rw [hVdef]; abel
  let σ := (TensorProduct.comm ℂ
    (Matrix.ToLieAlgebra ℂ C.cartan) (Matrix.ToLieAlgebra ℂ C.cartan)).toLinearMap
  have Eb : ∀ k i, B (serreE C.cartan k) (b i) = 0 := fun k i =>
    map_eq_zero_of_mem_span (B (serreE C.cartan k))
      (by rintro _ ⟨x, hx, y, hy, rfl⟩; exact Elie k hx hy) (hb i)
  -- the raising vectors
  have ha' : ∀ k, β k • a k = serreE C.cartan k := by
    intro k
    have h := hc (serreE C.cartan k)
    have h1 : contract (B (serreE C.cartan k)) s = 0 := map_eq_zero_of_mem_span _
      (by rintro _ ⟨x, hx, y, hy, rfl⟩; simp [contract_tmul, E0 k hx, E0 k hy]) hsspan
    have h2 : contract (B (serreE C.cartan k)) (σ s) = 0 := map_eq_zero_of_mem_span
      (contract (B (serreE C.cartan k)) ∘ₗ σ)
      (by rintro _ ⟨x, hx, y, hy, rfl⟩; simp [σ, contract_tmul, E0 k hx, E0 k hy]) hsspan
    have h3 : contract (B (serreE C.cartan k)) (σ u) = 0 := map_eq_zero_of_mem_span
      (contract (B (serreE C.cartan k)) ∘ₗ σ)
      (by rintro _ ⟨y, hy, x, hx, rfl⟩; simp [σ, contract_tmul, Epos k hx]) huspan
    have h4 : contract (B (serreE C.cartan k)) V = 0 := map_eq_zero_of_mem_span _
      (by rintro _ ⟨x, hx, x', hx', y, hy, y', hy', rfl⟩; simp [contract_tmul, Elie k hx hx']) hV
    change contract (B (serreE C.cartan k)) (r + σ r) = _ at h
    rw [hrus, map_add σ, map_add, map_add, map_add, h1, h2, h3, huV, map_add, map_add, h4] at h
    simp only [map_sum, contract_tmul, Eb, zero_smul, Finset.sum_const_zero, add_zero] at h
    rwa [Finset.sum_eq_single k (fun i _ hik => by rw [hEF k i (Ne.symm hik), zero_smul])
      (fun h => absurd (Finset.mem_univ k) h)] at h
  have haF : ∀ i, serreF C.cartan i ⊗ₜ[ℂ] a i =
      (β i)⁻¹ • (serreF C.cartan i ⊗ₜ serreE C.cartan i) := by
    intro i
    rw [← ha' i]
    rcases eq_or_ne (β i) 0 with h | h
    · rw [serreF_eq_zero (by rw [← ha' i, h, zero_smul]), zero_tmul, zero_tmul, smul_zero]
    · rw [tmul_smul, smul_smul, inv_mul_cancel₀ h, one_smul]
  -- the lowering vectors
  have hb' : ∀ k, β k • b k = 0 := by
    intro k
    have h := hc (serreF C.cartan k)
    have h1 : contract (B (serreF C.cartan k)) s = 0 := map_eq_zero_of_mem_span _
      (by rintro _ ⟨x, hx, y, hy, rfl⟩; simp [contract_tmul, F0 k hx, F0 k hy]) hsspan
    have h2 : contract (B (serreF C.cartan k)) (σ s) = 0 := map_eq_zero_of_mem_span
      (contract (B (serreF C.cartan k)) ∘ₗ σ)
      (by rintro _ ⟨x, hx, y, hy, rfl⟩; simp [σ, contract_tmul, F0 k hx, F0 k hy]) hsspan
    have h3 : contract (B (serreF C.cartan k)) u = 0 := map_eq_zero_of_mem_span _
      (by rintro _ ⟨y, hy, x, hx, rfl⟩; simp [contract_tmul, Fneg k hy]) huspan
    have h4 : contract (B (serreF C.cartan k)) (σ V) = 0 := map_eq_zero_of_mem_span
      (contract (B (serreF C.cartan k)) ∘ₗ σ)
      (by rintro _ ⟨x, hx, x', hx', y, hy, y', hy', rfl⟩; simp [σ, contract_tmul, Flie k hy hy']) hV
    change contract (B (serreF C.cartan k)) (r + σ r) = _ at h
    rw [hrus, map_add σ, map_add, map_add, map_add, h1, h2, h3, huV, map_add σ, map_add σ, map_add,
      map_add, h4, Finset.sum_congr rfl fun i _ => haF i] at h
    have hFE : ∀ i, i ≠ k → B (serreF C.cartan k) (serreE C.cartan i) = 0 := fun i hik => by
      rw [hs, hEF i k hik]
    have hkk : B (serreF C.cartan k) (serreE C.cartan k) = β k := hs _ _
    simp only [map_sum, map_smul, σ, LinearEquiv.coe_toLinearMap, comm_tmul, contract_tmul,
      zero_add, add_zero] at h
    rw [Finset.sum_eq_single k (fun i _ hik => by rw [hFE i hik, zero_smul, smul_zero])
      (fun h => absurd (Finset.mem_univ k) h), Finset.sum_eq_single k
      (fun i _ hik => by rw [hFE i hik, zero_smul]) (fun h => absurd (Finset.mem_univ k) h), hkk,
      smul_smul] at h
    rcases eq_or_ne (β k) 0 with h0 | h0
    · rw [h0, zero_smul]
    · rwa [inv_mul_cancel₀ h0, one_smul, add_eq_left] at h
  have hbE : ∀ i, b i ⊗ₜ[ℂ] serreE C.cartan i = 0 := by
    intro i
    rcases eq_or_ne (β i) 0 with h | h
    · rw [← ha' i, h, zero_smul, tmul_zero]
    · rw [(smul_eq_zero.1 (hb' i)).resolve_left h, zero_tmul]
  have e : r - ∑ i, (β i)⁻¹ • (serreF C.cartan i ⊗ₜ serreE C.cartan i) = V + s := by
    rw [hrus, huV, Finset.sum_congr rfl fun i _ => haF i, Finset.sum_congr rfl fun i _ => hbE i,
      Finset.sum_const_zero]
    abel
  rw [e]
  exact add_mem (Submodule.mem_sup_left hV) (Submodule.mem_sup_right hsspan)

/-- Two invariant forms with the same values `B (E i, F i)` are equal. -/
theorem form_eq (hC : C.IsFiniteType)
    {B B' : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hs : ∀ x y, B x y = B y x) (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hs' : ∀ x y, B' x y = B' y x) (hi' : ∀ x y z, B' ⁅x, y⁆ z = B' x ⁅y, z⁆)
    (h : ∀ i, B (serreE C.cartan i) (serreF C.cartan i) =
      B' (serreE C.cartan i) (serreF C.cartan i)) : B = B' := by
  -- the difference is an invariant form that vanishes on the pairs of simple root vectors
  set D := B - B' with hD
  have hDs : ∀ x y, D x y = D y x := fun x y => by simp [hD, hs x y, hs' x y]
  have hDi : ∀ x y z, D ⁅x, y⁆ z = D x ⁅y, z⁆ := fun x y z => by simp [hD, hi, hi']
  have h0 : ∀ {x}, x ∈ cartanSpan C.cartan → x ∈ heightSum C ({0} : Set ℤ) := fun hx =>
    Submodule.mem_iSup_of_mem ⟨0, rfl⟩ (cartanSpan_le C hx)
  have hz : ∀ {S T : Set ℤ}, (∀ a ∈ S, ∀ b ∈ T, a + b ≠ 0) → ∀ {x y}, x ∈ heightSum C S →
      y ∈ heightSum C T → D x y = 0 := fun {S T} h {x y} hx hy => form_eq_zero_sums hC hDi h hx hy
  have hEF : ∀ i j, D (serreE C.cartan i) (serreF C.cartan j) = 0 := fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · simp [hD, h]
    · exact form_serreE_serreF hC hDi hij
  have hE : ∀ k, D (serreE C.cartan k) = 0 := fun k => LinearMap.ext fun x => by
    obtain ⟨p, hp, t, ht, m, hm, rfl⟩ := exists_decomposition x
    have hk : serreE C.cartan k ∈ heightSum C ({1} : Set ℤ) :=
      Submodule.mem_iSup_of_mem ⟨1, rfl⟩ (serreE_mem C k)
    have hm' : D (serreE C.cartan k) m = 0 := by
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Submodule.mem_sup.1 ((nilradical_le C).2 hm)
      rw [map_add, map_eq_zero_of_mem_span _ (by rintro _ ⟨j, rfl⟩; exact hEF k j) hm₁,
        map_eq_zero_of_mem_span _ ?_ hm₂, add_zero]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hz (T := {b | b ≤ -2}) (fun a (ha : a = 1) b (hb : b ≤ -2) => by omega) hk
        (lie_mem_heightSum C (fun a (ha : a ≤ -1) b (hb : b ≤ -1) => show a + b ≤ -2 by omega)
          (neg_mem_heightSum C ha) (neg_mem_heightSum C hb))
    rw [map_add, map_add, hm', hz (fun a (ha : a = 1) b (hb : 1 ≤ b) => by omega) hk (pos_mem C hp),
      hz (fun a (ha : a = 1) b (hb : b = 0) => by omega) hk (h0 ht)]
    simp
  have hF : ∀ k, D (serreF C.cartan k) = 0 := fun k => LinearMap.ext fun x => by
    obtain ⟨p, hp, t, ht, m, hm, rfl⟩ := exists_decomposition x
    have hk : serreF C.cartan k ∈ heightSum C ({-1} : Set ℤ) :=
      Submodule.mem_iSup_of_mem ⟨-1, rfl⟩ (serreF_mem C k)
    have hp' : D (serreF C.cartan k) p = 0 := by
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Submodule.mem_sup.1 ((nilradical_le C).1 hp)
      rw [map_add, map_eq_zero_of_mem_span _ (by rintro _ ⟨j, rfl⟩; rw [hDs]; exact hEF j k) hm₁,
        map_eq_zero_of_mem_span _ ?_ hm₂, add_zero]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hz (T := {b | 2 ≤ b}) (fun a (ha : a = -1) b (hb : 2 ≤ b) => by omega) hk
        (lie_mem_heightSum C (fun a (ha : 1 ≤ a) b (hb : 1 ≤ b) => show 2 ≤ a + b by omega)
          (pos_mem C ha) (pos_mem C hb))
    rw [map_add, map_add, hp', hz (fun a (ha : a = -1) b (hb : b ≤ -1) => by omega) hk
      (neg_mem_heightSum C hm), hz (fun a (ha : a = -1) b (hb : b = 0) => by omega) hk (h0 ht)]
    simp
  have hlie : ∀ x, ∀ y ∈ LinearMap.ker D, ⁅x, y⁆ ∈ LinearMap.ker D := fun x y hy => by
    rw [LinearMap.mem_ker] at hy ⊢
    refine LinearMap.ext fun z => ?_
    rw [← lie_skew, map_neg, LinearMap.neg_apply, hDi, hy]
    simp
  have htop : LinearMap.ker D = ⊤ := serre_eq_top C.cartan _ (fun i => by
      have h := hlie (serreE C.cartan i) _ (hF i)
      rwa [serre_lie_E_F, if_pos rfl] at h) hE hF fun x _ y hy => hlie x y hy
  exact sub_eq_zero.1 (LinearMap.ker_eq_top.1 htop)

/-- The invariant element `r + r₂₁` of a standard r-matrix determines it. -/
theorem rMatrix_eq (hC : C.IsFiniteType)
    {r r' : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hr : IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r))
    (hr' : IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r'))
    (h : r + TensorProduct.comm ℂ _ _ r = r' + TensorProduct.comm ℂ _ _ r') : r = r' := by
  obtain ⟨B, -, hi, hB, hc⟩ := exists_inverse_form hr
  have hc' := hc
  rw [h] at hc'
  refine (TensorProduct.comm ℂ _ _).injective (sub_eq_zero.1 (eq_zero_of_contract fun ξ => ?_))
  obtain ⟨z, rfl⟩ := hB ξ
  rw [map_sub, sub_eq_zero]
  change halfMap r B z = halfMap r' B z
  obtain ⟨p, hp, t, ht, m, hm, rfl⟩ := exists_decomposition z
  have V := halfMap_values hC hr hi hc
  have V' := halfMap_values hC hr' hi hc'
  simp only [map_add, (V p).1 hp, (V' p).1 hp, (V t).2.1 ht, (V' t).2.1 ht, (V m).2.2 hm,
    (V' m).2.2 hm]

/-- For an indecomposable datum the numbers `d i * B (E i, F i)` of an invariant form are equal. -/
theorem exists_form_scale (hI : C.IsIndecomposable)
    {B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hs : ∀ x y, B x y = B y x) (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) :
    ∃ γ : ℂ, ∀ i, (C.d i : ℂ) * B (serreE C.cartan i) (serreF C.cartan i) = γ := by
  have hH : ∀ i j, B (serreH C.cartan i) (serreH C.cartan j) =
      (C.cartan j i : ℂ) * B (serreE C.cartan i) (serreF C.cartan i) := fun i j => by
    have hE : ⁅serreE C.cartan i, serreF C.cartan i⁆ = serreH C.cartan i := by
      rw [serre_lie_E_F, if_pos rfl]
    rw [← hE, hi, ← lie_skew, serre_lie_H_F, neg_neg, ← Int.cast_smul_eq_zsmul ℂ, map_smul,
      smul_eq_mul]
  have hij : ∀ i j, C.cartan i j ≠ 0 → (C.d i : ℂ) * B (serreE C.cartan i) (serreF C.cartan i) =
      C.d j * B (serreE C.cartan j) (serreF C.cartan j) := fun i j h => by
    have h1 := hs (serreH C.cartan i) (serreH C.cartan j)
    rw [hH, hH] at h1
    have h2 : (C.d i : ℂ) * C.cartan i j = C.d j * C.cartan j i := by exact_mod_cast C.symm i j
    refine mul_left_cancel₀ (Int.cast_ne_zero.2 h : (C.cartan i j : ℂ) ≠ 0) ?_
    linear_combination B (serreE C.cartan i) (serreF C.cartan i) * h2 + (C.d j : ℂ) * h1
  obtain ⟨⟨i₀⟩, hS⟩ := hI
  refine ⟨(C.d i₀ : ℂ) * B (serreE C.cartan i₀) (serreF C.cartan i₀), fun i => ?_⟩
  classical
  have h := hS (Finset.univ.filter fun i =>
      (C.d i : ℂ) * B (serreE C.cartan i) (serreF C.cartan i) =
        (C.d i₀ : ℂ) * B (serreE C.cartan i₀) (serreF C.cartan i₀)) ⟨i₀, by simp⟩
      fun i hi' j hj => by
    by_contra h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi' hj
    exact hj ((hij i j h).symm.trans hi')
  have hmem := Finset.mem_univ i
  rw [← h, Finset.mem_filter] at hmem
  exact hmem.2

/-- For an indecomposable datum of finite type any two standard r-matrices are multiples of one
another. -/
theorem exists_smul_standard (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    {r r' : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hr : IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r))
    (hr' : IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r')) :
    ∃ t : ℂ, t ≠ 0 ∧ r' = t • r := by
  obtain ⟨B, hs, hi, hB, hc⟩ := exists_inverse_form hr
  obtain ⟨B', hs', hi', -, hc'⟩ := exists_inverse_form hr'
  obtain ⟨γ, hγ⟩ := exists_form_scale hI hs hi
  obtain ⟨γ', hγ'⟩ := exists_form_scale hI hs' hi'
  have hd : ∀ i, (C.d i : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.d_pos i).ne'
  -- a form with the scale `0` vanishes, and then so does the Lie algebra
  have hzero : ∀ (D : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ]
      Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) (c : _), (∀ x y, D x y = D y x) →
      (∀ x y z, D ⁅x, y⁆ z = D x ⁅y, z⁆) → (∀ z, contract (D z) c = z) →
      (∀ i, (C.d i : ℂ) * D (serreE C.cartan i) (serreF C.cartan i) = 0) → r' = r := by
    intro D c hDs hDi hDc h0
    have hD : D = 0 := form_eq hC hDs hDi (by simp) (by simp) fun i => by simpa [hd i] using h0 i
    refine sub_eq_zero.1 (eq_zero_of_contract fun ξ => ?_)
    rw [← hDc (contract ξ _), hD]
    simp [contract]
  rcases eq_or_ne γ 0 with rfl | h0
  · exact ⟨1, one_ne_zero, by rw [one_smul]; exact hzero B _ hs hi hc hγ⟩
  rcases eq_or_ne γ' 0 with rfl | h0'
  · exact ⟨1, one_ne_zero, by rw [one_smul]; exact hzero B' _ hs' hi' hc' hγ'⟩
  have hBB : B' = (γ' / γ) • B := by
    refine form_eq hC hs' hi' (fun x y => by simp [hs x y]) (fun x y z => by simp [hi]) fun i => ?_
    refine mul_left_cancel₀ (hd i) ?_
    rw [hγ', LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, mul_left_comm, hγ,
      div_mul_cancel₀ _ h0]
  refine ⟨γ / γ', div_ne_zero h0 h0', rMatrix_eq hC hr'
    (by rw [map_smul]; exact standard_smul hr (div_ne_zero h0 h0')) (sub_eq_zero.1
      (eq_zero_of_contract fun ξ => ?_))⟩
  obtain ⟨z, rfl⟩ := hB ξ
  have e : B z = (γ / γ') • B' z := by
    rw [hBB, LinearMap.smul_apply, smul_smul, div_mul_div_cancel₀ h0', div_self h0, one_smul]
  have h1 : contract (B z) (r' + TensorProduct.comm ℂ _ _ r') = (γ / γ') • z := by
    rw [e]
    simpa [contract, LinearMap.rTensor_smul] using congrArg (fun x => (γ / γ') • x) (hc' z)
  rw [map_sub, h1, map_smul, ← smul_add, map_smul, hc, sub_self]

/-- A multiple of a Poisson bracket is a Poisson bracket. -/
theorem exists_bracket_smul {A : Type*} [CommRing A] [Algebra ℂ A] (P : PoissonAlgebra ℂ A)
    (t : ℂ) : ∃ Q : PoissonAlgebra ℂ A, Q.bracket = t • P.bracket :=
  ⟨{ bracket := t • P.bracket
     bracket_self := fun f => by simp [P.bracket_self]
     leibniz := fun f g h => by simp [P.leibniz]
     jacobi := fun f g h => by
       simp only [LinearMap.smul_apply, map_smul]
       rw [P.jacobi, smul_add, smul_add] }, rfl⟩

/-- The nonzero multiples of a standard structure are standard, and for an indecomposable datum of
finite type every other standard structure is one. -/
theorem standard_iff_smul (hC : C.IsFiniteType)
    {P Q : PoissonAlgebra ℂ (dualGroupFunctions C.cartan)} (hP : HasStandardValues C.cartan P) :
    ((∃ t : ℂ, t ≠ 0 ∧ Q.bracket = t • P.bracket) → HasStandardValues C.cartan Q) ∧
      (C.IsIndecomposable → HasStandardValues C.cartan Q →
        ∃ t : ℂ, t ≠ 0 ∧ Q.bracket = t • P.bracket) := by
  obtain ⟨r, hr, hP⟩ := hP
  have hsmul : ∀ (t : ℂ) s φ x s' ψ y, standardBracketValue C.cartan (t • r) s φ x s' ψ y =
      t • standardBracketValue C.cartan r s φ x s' ψ y := fun t s φ x s' ψ y => by
    funext p
    simp only [standardBracketValue, Pi.smul_apply, map_smul, ← smul_neg, ← smul_ite]
  refine ⟨fun ⟨t, ht, hQ⟩ => ⟨t • r, by rw [map_smul]; exact standard_smul hr ht,
    fun s φ x s' ψ y => ?_⟩, fun hI ⟨r', hr', hQ⟩ => ?_⟩
  · rw [hQ, hsmul, ← hP]
    rfl
  · obtain ⟨t, ht, rfl⟩ := exists_smul_standard hC hI hr hr'
    obtain ⟨P', hP'⟩ := exists_bracket_smul P t
    refine ⟨t, ht, (DualPoissonUnique.bracket_eq fun s φ x s' ψ y => Subtype.ext ?_).trans hP'⟩
    rw [hQ, hsmul, ← hP, hP']
    rfl

/-- The parts of an element in the nilradicals and the Cartan span are unique, where the Lie algebra
has a nondegenerate invariant form. -/
theorem parts_eq_zero (hC : C.IsFiniteType)
    {B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆) (hB : ∀ x, B x = 0 → x = 0)
    {p h m : Matrix.ToLieAlgebra ℂ C.cartan} (hp : p ∈ posNilradical C.cartan)
    (hh : h ∈ cartanSpan C.cartan) (hm : m ∈ negNilradical C.cartan) (h0 : p + h + m = 0) :
    p = 0 ∧ h = 0 ∧ m = 0 := by
  have hH : ∀ {x}, x ∈ cartanSpan C.cartan → x ∈ heightSum C ({0} : Set ℤ) := fun hx =>
    Submodule.mem_iSup_of_mem ⟨0, rfl⟩ (cartanSpan_le C hx)
  have hz : ∀ {S T : Set ℤ}, (∀ a ∈ S, ∀ b ∈ T, a + b ≠ 0) → ∀ {x y}, x ∈ heightSum C S →
      y ∈ heightSum C T → B x y = 0 := fun {S T} h {x y} hx hy => form_eq_zero_sums hC hi h hx hy
  have hp0 : p = 0 := hB p (LinearMap.ext fun y => by
    obtain ⟨p', hp', h', hh', m', hm', rfl⟩ := exists_decomposition y
    have e : p = -(h + m) := by rw [eq_neg_iff_add_eq_zero, ← add_assoc, h0]
    have e' : B p m' = 0 := by
      rw [e, map_neg, LinearMap.neg_apply, map_add, LinearMap.add_apply,
        hz (fun a (ha : a = 0) b (hb : b ≤ -1) => by omega) (hH hh) (neg_mem_heightSum C hm'),
        hz (fun a (ha : a ≤ -1) b (hb : b ≤ -1) => by omega) (neg_mem_heightSum C hm)
          (neg_mem_heightSum C hm'), add_zero, neg_zero]
    rw [map_add, map_add, e', hz (fun a (ha : 1 ≤ a) b (hb : 1 ≤ b) => by omega) (pos_mem C hp)
      (pos_mem C hp'), hz (fun a (ha : 1 ≤ a) b (hb : b = 0) => by omega) (pos_mem C hp) (hH hh')]
    simp)
  have hm0 : m = 0 := hB m (LinearMap.ext fun y => by
    obtain ⟨p', hp', h', hh', m', hm', rfl⟩ := exists_decomposition y
    have e : m = -h := by rw [eq_neg_iff_add_eq_zero, add_comm, ← h0, hp0, zero_add]
    have e' : B m p' = 0 := by
      rw [e, map_neg, LinearMap.neg_apply,
        hz (fun a (ha : a = 0) b (hb : 1 ≤ b) => by omega) (hH hh) (pos_mem C hp'), neg_zero]
    rw [map_add, map_add, e', hz (fun a (ha : a ≤ -1) b (hb : b = 0) => by omega)
      (neg_mem_heightSum C hm) (hH hh'), hz (fun a (ha : a ≤ -1) b (hb : b ≤ -1) => by omega)
      (neg_mem_heightSum C hm) (neg_mem_heightSum C hm')]
    simp)
  exact ⟨hp0, by rwa [hp0, hm0, zero_add, add_zero] at h0, hm0⟩

/-- Every nondegenerate invariant element is `r + r₂₁` for a standard r-matrix `r₂₁`. -/
theorem exists_rMatrix (hC : C.IsFiniteType)
    {c : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hc : LieAlgebra.IsInvariantPairing ℂ c) :
    ∃ r, r + TensorProduct.comm ℂ _ _ r = c ∧
      IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r) := by
  obtain ⟨B, hs, hi, hB, hBc⟩ := exists_form_of_pairing hc
  have hnd : ∀ x, B x = 0 → x = 0 := fun x hx => by
    rw [← hBc x, hx]
    simp [contract]
  have hH : ∀ {x}, x ∈ cartanSpan C.cartan → x ∈ heightSum C ({0} : Set ℤ) := fun hx =>
    Submodule.mem_iSup_of_mem ⟨0, rfl⟩ (cartanSpan_le C hx)
  have hz : ∀ {S T : Set ℤ}, (∀ a ∈ S, ∀ b ∈ T, a + b ≠ 0) → ∀ {x y}, x ∈ heightSum C S →
      y ∈ heightSum C T → B x y = 0 := fun {S T} h {x y} hx hy => form_eq_zero_sums hC hi h hx hy
  -- the projections to the three parts
  have hcp : IsCompl (posNilradical C.cartan).toSubmodule
      (cartanSpan C.cartan ⊔ (negNilradical C.cartan).toSubmodule) := by
    refine ⟨Submodule.disjoint_def.2 fun x hx hx' => ?_,
      codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
    · obtain ⟨h, hh, m, hm, rfl⟩ := Submodule.mem_sup.1 hx'
      have h1 := parts_eq_zero hC hi hnd hx (neg_mem hh) (neg_mem hm) (by abel)
      exact h1.1
    · obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := exists_decomposition x
      rw [add_assoc]
      exact add_mem (Submodule.mem_sup_left hp)
        (Submodule.mem_sup_right (add_mem (Submodule.mem_sup_left hh) (Submodule.mem_sup_right hm)))
  have hcm : IsCompl (negNilradical C.cartan).toSubmodule
      ((posNilradical C.cartan).toSubmodule ⊔ cartanSpan C.cartan) := by
    refine ⟨Submodule.disjoint_def.2 fun x hx hx' => ?_,
      codisjoint_iff.2 (eq_top_iff.2 fun x _ => ?_)⟩
    · obtain ⟨p, hp, h, hh, rfl⟩ := Submodule.mem_sup.1 hx'
      have h1 := parts_eq_zero hC hi hnd hp hh (neg_mem hx) (by abel)
      rw [h1.1, h1.2.1, add_zero]
    · obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := exists_decomposition x
      exact add_mem (Submodule.mem_sup_right (add_mem (Submodule.mem_sup_left hp)
        (Submodule.mem_sup_right hh))) (Submodule.mem_sup_left hm)
  set P := Submodule.projection _ _ hcp with hP
  set M := Submodule.projection _ _ hcm with hM
  set Z := LinearMap.id - P - M with hZ
  have P1 : ∀ {x}, x ∈ posNilradical C.cartan → P x = x := fun hx =>
    Submodule.projection_apply_of_mem_left hcp hx
  have P2 : ∀ {x}, x ∈ cartanSpan C.cartan → P x = 0 := fun hx =>
    Submodule.projection_apply_of_mem_right hcp (Submodule.mem_sup_left hx)
  have P3 : ∀ {x}, x ∈ negNilradical C.cartan → P x = 0 := fun hx =>
    Submodule.projection_apply_of_mem_right hcp (Submodule.mem_sup_right hx)
  have M1 : ∀ {x}, x ∈ posNilradical C.cartan → M x = 0 := fun hx =>
    Submodule.projection_apply_of_mem_right hcm (Submodule.mem_sup_left hx)
  have M2 : ∀ {x}, x ∈ cartanSpan C.cartan → M x = 0 := fun hx =>
    Submodule.projection_apply_of_mem_right hcm (Submodule.mem_sup_right hx)
  have M3 : ∀ {x}, x ∈ negNilradical C.cartan → M x = x := fun hx =>
    Submodule.projection_apply_of_mem_left hcm hx
  have Zapp : ∀ x, Z x = x - P x - M x := fun x => rfl
  have Zmem : ∀ x, Z x ∈ cartanSpan C.cartan := fun x => by
    obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := exists_decomposition x
    have e : Z (p + h + m) = h := by
      simp only [Zapp, map_add, P1 hp, P2 hh, P3 hm, M1 hp, M2 hh, M3 hm]
      abel
    rwa [e]
  -- the form exchanges the two outer projections and keeps the middle one
  have hPM : ∀ x y, B (M x) y = B x (P y) := fun x y => by
    obtain ⟨p, hp, h, hh, m, hm, rfl⟩ := exists_decomposition x
    obtain ⟨p', hp', h', hh', m', hm', rfl⟩ := exists_decomposition y
    simp only [map_add, P1 hp', P2 hh', P3 hm', M1 hp, M2 hh, M3 hm, LinearMap.add_apply, zero_add,
      add_zero]
    rw [hz (fun a (ha : a ≤ -1) b (hb : b = 0) => by omega) (neg_mem_heightSum C hm) (hH hh'),
      hz (fun a (ha : a ≤ -1) b (hb : b ≤ -1) => by omega) (neg_mem_heightSum C hm)
        (neg_mem_heightSum C hm'),
      hz (fun a (ha : 1 ≤ a) b (hb : 1 ≤ b) => by omega) (pos_mem C hp) (pos_mem C hp'),
      hz (fun a (ha : a = 0) b (hb : 1 ≤ b) => by omega) (hH hh) (pos_mem C hp')]
    ring
  have hMP : ∀ x y, B (P x) y = B x (M y) := fun x y => by rw [hs, ← hPM, hs]
  have hZZ : ∀ x y, B (Z x) y = B x (Z y) := fun x y => by
    simp only [Zapp, map_sub, LinearMap.sub_apply, hPM, hMP]
    ring
  -- adjoint maps act alike on the two factors of `c`
  have hadj : ∀ {F G : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan)},
      (∀ x y, B (F x) y = B x (G y)) → F.lTensor _ c = G.rTensor _ c := fun {F G} h => by
    refine sub_eq_zero.1 (eq_zero_of_contract fun ξ => ?_)
    obtain ⟨z, rfl⟩ := hB ξ
    have h1 : ∀ t, contract (B z) (F.lTensor _ t) = F (contract (B z) t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp [contract_tmul]
      | add u v hu hv => simp only [map_add, hu, hv]
    have h2 : ∀ t, contract (B z) (G.rTensor _ t) = contract (B (F z)) t := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp [contract_tmul, h]
      | add u v hu hv => simp only [map_add, hu, hv]
    rw [map_sub, h1, h2, hBc, hBc, sub_self]
  have hcomm : ∀ (F : Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan))
      (t : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan),
      TensorProduct.comm ℂ _ _ (F.lTensor _ t) = F.rTensor _ (TensorProduct.comm ℂ _ _ t) :=
    fun F t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp
      | add u v hu hv => simp only [map_add, hu, hv]
  set w := M.lTensor _ c + (2 : ℂ)⁻¹ • Z.lTensor _ c with hw
  have hsum : w + TensorProduct.comm ℂ _ _ w = c := by
    rw [hw, map_add, map_smul, hcomm, hcomm, hc.1, ← hadj hMP, ← hadj hZZ]
    have e : M.lTensor _ c + P.lTensor _ c + Z.lTensor _ c = c := by
      rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← LinearMap.lTensor_add,
        ← LinearMap.lTensor_add, show M + P + Z = LinearMap.id by rw [hZ]; abel,
        LinearMap.lTensor_id]
      rfl
    linear_combination (norm := module) e
  refine ⟨TensorProduct.comm ℂ _ _ w, by rw [comm_comm, add_comm, hsum], ?_⟩
  rw [comm_comm]
  refine ⟨by rwa [hsum], add_mem (Submodule.mem_sup_left ?_)
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_))⟩
  · have e : M.lTensor _ c = TensorProduct.map P M c := by
      have h : M ∘ₗ M = M := LinearMap.ext fun x => M3 (Submodule.projection_apply_mem hcm x)
      conv_lhs => rw [← h]
      rw [LinearMap.lTensor_comp, LinearMap.comp_apply, hadj hPM, ← LinearMap.comp_apply,
        LinearMap.lTensor_comp_rTensor]
    rw [e]
    generalize c = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v =>
      exact Submodule.subset_span ⟨_, Submodule.projection_apply_mem hcp u, _,
        Submodule.projection_apply_mem hcm v, rfl⟩
    | add u v hu hv => rw [map_add]; exact add_mem hu hv
  · have hZ2 : Z ∘ₗ Z = Z := LinearMap.ext fun x => by
      change Z (Z x) = Z x
      rw [Zapp (Z x), P2 (Zmem x), M2 (Zmem x), sub_zero, sub_zero]
    have e : Z.lTensor _ c = TensorProduct.map Z Z c := by
      conv_lhs => rw [← hZ2]
      rw [LinearMap.lTensor_comp, LinearMap.comp_apply, hadj hZZ, ← LinearMap.comp_apply,
        LinearMap.lTensor_comp_rTensor]
    have e' : Z.lTensor _ c = (2 : ℂ)⁻¹ • (TensorProduct.map Z Z c +
        TensorProduct.comm ℂ _ _ (TensorProduct.map Z Z c)) := by
      rw [← e, hcomm, hc.1, ← hadj hZZ]
      module
    rw [e']
    refine Submodule.smul_mem _ _ ?_
    generalize c = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => exact Submodule.subset_span ⟨_, Zmem u, _, Zmem v, by simp⟩
    | add u v hu hv =>
      rw [map_add, map_add, add_add_add_comm]
      exact add_mem hu hv

end FurtherTheory.DualPoissonFiniteType
