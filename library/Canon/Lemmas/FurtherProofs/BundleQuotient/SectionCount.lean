/-
The number of sections of a self-paired bundle.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GramDet
import Canon.Lemmas.FurtherProofs.SemistableCriterion.BlockFrames
import Canon.Lemmas.FurtherProofs.SemistableCriterion.RowDegree

/-!
# The number of sections of a self-paired bundle

Two copies of a self-paired representation have determinant one together, so the bundle that it
associates with a torsor has degree zero, and a twist of it has at least as many sections as the
same twist of a trivial bundle.

## Main statements

* `BundleQuotient.Setting.m_nonneg`, `BundleQuotient.Setting.a_le_finrank_sections`
-/

noncomputable section

open TensorProduct Module AlgebraicSet CurveField
open HopfAlgebra (AffineTorsor IsSelfPairing)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

section General

/-- An extension of scalars to the same field is a Dedekind domain again. -/
theorem isDedekindDomain_self_tensor (k A : Type*) [Field k] [CommRing A] [Algebra k A]
    [IsDedekindDomain A] : IsDedekindDomain (k ⊗[k] A) := by
  let e := Algebra.TensorProduct.lid k A
  let _ : Algebra A (k ⊗[k] A) := e.symm.toRingEquiv.toRingHom.toAlgebra
  have : IsLocalization (⊥ : Submonoid A) (k ⊗[k] A) :=
    .of_le_isUnit_of_bijective ((Submonoid.map_bot _).trans_le bot_le) e.symm.bijective
  have : IsDomain (k ⊗[k] A) := e.toMulEquiv.isDomain
  exact IsLocalization.isDedekindDomain A bot_le _

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- A space with two maps to `W` that separate its elements has at most twice the dimension. -/
theorem LinearMap.finrank_le_two_mul [Module.Finite k W] {f : Bool → V →ₗ[k] W}
    (hf : ∀ v w, (∀ b, f b v = f b w) → v = w) :
    Module.Finite k V ∧ finrank k V ≤ 2 * finrank k W := by
  have hinj : Function.Injective ((f true).prod (f false)) := fun v w h ↦ hf v w fun b ↦ by
    cases b
    exacts [congrArg Prod.snd h, congrArg Prod.fst h]
  exact ⟨.of_injective _ hinj, (LinearMap.finrank_le_finrank_of_injective hinj).trans_eq
    (finrank_prod.trans (two_mul _).symm)⟩

/-- Independent elements of a subspace. -/
theorem LinearIndependent.le_finrank_of_mem {S : Submodule k V} [Module.Finite k S] {d : ℕ}
    {w : Fin d → V} (hli : LinearIndependent k w) (hw : ∀ i, w i ∈ S) : d ≤ finrank k S := by
  have h : LinearIndependent k fun i ↦ (⟨w i, hw i⟩ : S) := .of_comp S.subtype hli
  simpa using h.fintype_card_le_finrank

end General

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {c : Fin n → Fin n → H}

/-- A self-paired comatrix and a second copy of it have determinant one together. -/
theorem HopfAlgebra.IsSelfPairing.exists_double {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ)
    (hc : FDComod.IsComatrix (k := k) c) :
    ∃ (N : ℕ) (c' : Fin N → Fin N → H) (e : Fin n ⊕ Fin n ≃ Fin N),
      FDComod.IsComatrix (k := k) c' ∧ (Matrix.of c').det = 1 ∧
        ∀ i j, c' (e i) (e j) = Matrix.fromBlocks (Matrix.of c) 0 0 (Matrix.of c) i j := by
  let M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) H :=
    Matrix.fromBlocks (Matrix.of c) 0 0 (Matrix.of c)
  let e : Fin n ⊕ Fin n ≃ Fin (n + n) := finSumFinEquiv
  refine ⟨n + n, fun a b ↦ M (e.symm a) (e.symm b), e, ⟨fun a b ↦ ?_, fun a b ↦ ?_⟩, ?_,
    fun i j ↦ congrArg₂ M (e.symm_apply_apply i) (e.symm_apply_apply j)⟩
  · rw [← e.sum_comp, Fintype.sum_sum_type]
    simp only [Equiv.symm_apply_apply]
    rcases e.symm a with p | p <;> rcases e.symm b with q | q <;> simp [M, hc.1]
  · simp only [← e.symm.injective.eq_iff (a := a) (b := b)]
    rcases e.symm a with p | p <;> rcases e.symm b with q | q <;> simp [M, hc.2]
  · change (M.submatrix e.symm e.symm).det = 1
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, hσ.det_mul_det]

section Select

variable {N : ℕ} {c' : Fin N → Fin N → H} {s : Fin n → Fin N} (hs : Function.Injective s)
  (h : ∀ i j, c' (s i) (s j) = c i j) (h0 : ∀ a ∉ Set.range s, ∀ j, c' a (s j) = 0)

include hs h h0

/-- The coordinates in one block of a row for a comatrix in blocks. -/
theorem HopfAlgebra.AffineTorsor.comp_mem_rows_of_injective {B : Type u} [CommRing B] [Algebra k B]
    (P : AffineTorsor k H B) {v : Fin N → P} (hv : v ∈ P.rows c') : v ∘ s ∈ P.rows c := by
  refine (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).2 fun j ↦ ?_
  have h1 := (RightComodule.IsAlgebraCoaction.mem_equivariantRows _ _).1 hv (s j)
  rw [Function.comp_apply, h1]
  refine (Fintype.sum_of_injective s hs _ _ (fun a ha ↦ ?_) fun i ↦ ?_).symm
  · rw [h0 a ha, tmul_zero]
  · rw [h, Function.comp_apply]

/-- The coordinates in one block of a section for a comatrix in blocks. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.exists_section_comp {C : TwoChartCurve k}
    (T : TwoChartTorsor H C k) (m : ℤ) :
    ∃ f : T.sections c' m →ₗ[k] T.sections c m,
      ∀ v, ((f v).1.1 : Fin n → T.P₀) = (v.1.1 : Fin N → T.P₀) ∘ s ∧
        ((f v).1.2 : Fin n → T.P₁) = (v.1.2 : Fin N → T.P₁) ∘ s := by
  let g (B : Type u) [CommRing B] [Algebra k B] (P : AffineTorsor k H B) :
      P.rows c' →ₗ[B] P.rows c :=
    (LinearMap.funLeft B P s).restrict fun v hv ↦ P.comp_mem_rows_of_injective hs h h0 hv
  let f : T.P₀.rows c' × T.P₁.rows c' →ₗ[k] T.P₀.rows c × T.P₁.rows c :=
    ((g _ T.P₀).restrictScalars k).prodMap ((g _ T.P₁).restrictScalars k)
  have hf (x : T.P₀.rows c' × T.P₁.rows c') : T.cech c m (f x) = g _ T.P (T.cech c' m x) := by
    simp only [TwoChartTorsor.cech, LinearMap.coe_mk, AddHom.coe_mk, f, LinearMap.prodMap_apply,
      LinearMap.coe_restrictScalars, map_sub, map_smul]
    rfl
  refine ⟨f.restrict fun x hx ↦ ?_, fun v ↦ ⟨rfl, rfl⟩⟩
  rw [LinearMap.mem_ker] at hx ⊢
  rw [hf, hx, map_zero]

end Select

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {C : TwoChartCurve k} (T : TwoChartTorsor H C k)

/-- Scaling by the parameters over the ground field. -/
theorem baseSMul_eq_smul (r : k) (x : T.P₀.rows c × T.P₁.rows c) : T.baseSMul c r x = r • x := by
  have h (B : Type u) [CommRing B] [Algebra k B] : r ⊗ₜ[k] (1 : B) = algebraMap k (k ⊗[k] B) r :=
    rfl
  exact Prod.ext ((congrArg (· • x.1) (h _)).trans (algebraMap_smul _ r x.1))
    ((congrArg (· • x.2) (h _)).trans (algebraMap_smul _ r x.2))

/-- The sections of two copies of a bundle. -/
theorem finrank_sections_double_le {N : ℕ} {c' : Fin N → Fin N → H} {e : Fin n ⊕ Fin n ≃ Fin N}
    (h : ∀ i j, c' (e i) (e j) = Matrix.fromBlocks (Matrix.of c) 0 0 (Matrix.of c) i j) (m : ℤ)
    [Module.Finite k (T.sections c m)] : Module.Finite k (T.sections c' m) ∧
      finrank k (T.sections c' m) ≤ 2 * finrank k (T.sections c m) := by
  let s (b : Bool) (i : Fin n) : Fin N := e (if b then .inl i else .inr i)
  have hs (b) : Function.Injective (s b) := fun i j hij ↦ by
    cases b <;> simpa [s] using hij
  have h1 (b i j) : c' (s b i) (s b j) = c i j := by
    cases b <;> simp [s, h]
  have h0 (b) (a) (ha : a ∉ Set.range (s b)) (j) : c' a (s b j) = 0 := by
    obtain ⟨x, rfl⟩ := e.surjective a
    cases b <;> rcases x with i | i <;> simp [s, h] at ha ⊢
  choose f hf using fun b ↦ T.exists_section_comp (hs b) (h1 b) (h0 b) m
  have hsurj (a) : ∃ b i, s b i = a := by
    obtain ⟨i | i, rfl⟩ := e.surjective a
    exacts [⟨true, i, rfl⟩, ⟨false, i, rfl⟩]
  refine @LinearMap.finrank_le_two_mul k (T.sections c' m) (T.sections c m) _ inferInstance
    inferInstance inferInstance inferInstance inferInstance f fun v w hb ↦ Subtype.ext
      (Prod.ext (Subtype.ext (funext fun a ↦ ?_)) (Subtype.ext (funext fun a ↦ ?_)))
  · obtain ⟨b, i, rfl⟩ := hsurj a
    exact (congrFun (hf b v).1 i).symm.trans ((hb b).symm ▸ congrFun (hf b w).1 i)
  · obtain ⟨b, i, rfl⟩ := hsurj a
    exact (congrFun (hf b v).2 i).symm.trans ((hb b).symm ▸ congrFun (hf b w).2 i)

end ClassicalLanglands.BunG.TwoChartTorsor

/-- The field of fractions of the functions on the overlap is the field of functions. -/
theorem ClassicalLanglands.Picard.TwoChartCurve.isFunctionField_fractionRing (C : TwoChartCurve k)
    [IsDomain (k ⊗[k] C.A)] : TwoChartCurve.IsFunctionField
      (IsScalarTower.toAlgHom k (k ⊗[k] C.A) (FractionRing (k ⊗[k] C.A))) where
  injective := IsFractionRing.injective _ _
  exists_eq_div z := by
    obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (k ⊗[k] C.A) z
    exact ⟨a, b, h.symm⟩

namespace BundleQuotient.Setting

variable [IsAlgClosed k] {C : TwoChartCurve k} (D : Setting C H)

/-- The twist is not negative. -/
theorem m_nonneg : 0 ≤ D.m := by
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have := C.isDomain (K := k)
  have hψ := C.isFunctionField_fractionRing
  have := hψ.isCurveField
  obtain ⟨-, -, hP⟩ := poleDivisor_spec (k := k) hψ.transcendental
  have h := D.degree_add_one_sub_genus hψ
  have he := D.finrank_quotient_lt
  rw [degree_zsmul] at h
  by_contra! hm
  nlinarith

/-- **A bundle has enough sections for a frame**, by the theorem of Riemann and Roch. -/
theorem a_le_finrank_sections (T : TwoChartTorsor H C k) [Module.Finite k (T.sections D.c D.m)] :
    D.a ≤ finrank k (T.sections D.c D.m) := by
  obtain ⟨N, c', e, hc', hdet, h⟩ := D.isSelfPairing.exists_double D.isComatrix
  obtain ⟨hfin, hle⟩ := T.finrank_sections_double_le h D.m
  have := isDedekindDomain_self_tensor k C.A₀
  have := isDedekindDomain_self_tensor k C.A₁
  have := C.isDomain (K := k)
  let F := FractionRing (k ⊗[k] C.A)
  let ψ : k ⊗[k] C.A →ₐ[k] F := IsScalarTower.toAlgHom k (k ⊗[k] C.A) F
  have hψ : TwoChartCurve.IsFunctionField ψ := C.isFunctionField_fractionRing
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ hc'
  obtain ⟨hP₀, hP₁, -⟩ := poleDivisor_spec (k := k) hψ.transcendental
  let P : Place k F →₀ ℤ := poleDivisor (ψ (C.coord k))
  have hL := T.isLatticeFamily_lattice hψ hc'
  have := (hL.twist (D.m • P)).isFiniteFamily.1
  let u := finBasis k (H0 (twist (T.lattice ψ c') (D.m • P)))
  choose w hw hwu using fun i ↦ (T.mem_H0_twist_iff hψ hc' hP₀ hP₁ D.m _).1 (u i).2
  have hli : LinearIndependent k w := Fintype.linearIndependent_iff.2 fun r hr ↦ by
    have h1 := T.toFibre₀_sum_baseSMul (ψ := ψ) w r
    simp only [TwoChartTorsor.baseSMul_eq_smul, hr, hwu] at h1
    exact Fintype.linearIndependent_iff.1 u.linearIndependent r
      (Subtype.ext ((Submodule.coe_sum _ _ _).trans (h1.symm.trans (map_zero _))))
  have h0 := hli.le_finrank_of_mem hw
  have h1 := T.chi_lattice hψ hc' hdet
  have h2 := chi_twist_eq hL (D.m • P)
  have h3 : degree (D.m • P) + 1 - genus k F = D.e := D.degree_add_one_sub_genus hψ
  have h4 : D.n + D.n = N := by simpa using Fintype.card_congr e
  have h5 : (N : ℤ) * (1 - genus k F) + N * degree (D.m • P) = N * D.e := by rw [← h3]; ring
  rw [T.finrank_fibre ψ hc', h1, h5, chi] at h2
  have h6 : N * D.e ≤ finrank k (H0 (twist (T.lattice ψ c') (D.m • P))) := by zify; omega
  have h7 : 2 * (D.n * D.e) = N * D.e := by rw [← h4]; ring
  rw [D.a_eq_mul]
  omega

end BundleQuotient.Setting
