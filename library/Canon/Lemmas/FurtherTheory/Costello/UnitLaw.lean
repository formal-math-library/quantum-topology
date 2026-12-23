/-
The unit law of functors that are split up to homology.
-/
import Canon.ChainFactorization.CalabiYau.Extended
import Canon.ChainFactorization.TCFT
import Canon.Lemmas.ChainFactorization.HomologySplit
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The unit law of functors that are split up to homology

Neither the functors on sequences of intervals nor the field theories are asked for a unit law.
Over a field they have it unless all their complexes are acyclic: the comparison map at two empty
sequences is a graded commutative isomorphism `V ⊗ V ≅ V` on homology, which forces `V` to be zero
or the field in degree zero, and the idempotent class of `V` then acts as the identity on the
homology of every value.

* `FurtherTheory.Costello.exists_unit`: the class.
* `FurtherTheory.Costello.intervalFunctor_acyclic_or_unit`: functors on sequences of intervals.
* `FurtherTheory.Costello.module_acyclic_or_unit`: modules over strictly unital dg categories.
* `FurtherTheory.Costello.openTCFT_acyclic_or_hasUnitHomology`,
  `FurtherTheory.Costello.openClosedTCFT_acyclic_or_hasUnitHomology`: conformal field theories.
-/

universe w v v' u

noncomputable section

namespace FurtherTheory.Costello

open CategoryTheory ChainFactorization DGSymmetricMonoidalCategory
open scoped TensorProduct

section Parts

variable {K : Type w} [Field K] {ι : Type u} (M : ComplexFamily.{w, v} K ι) {a : ι}

/-- The part of degree `n` of an element of a complex. -/
def part (a : ι) (n : ℤ) : M.obj a →ₗ[K] M.obj a :=
  letI := M.decomposition a
  (M.deg a n).subtype ∘ₗ DirectSum.component K ℤ _ n ∘ₗ
    (DirectSum.decomposeLinearEquiv (M.deg a)).toLinearMap

theorem part_of_mem {m : ℤ} {x : M.obj a} (hx : x ∈ M.deg a m) (n : ℤ) :
    part M a n x = if m = n then x else 0 := by
  let := M.decomposition a
  change ((DirectSum.decompose (M.deg a) x n : M.deg a n) : M.obj a) = _
  split_ifs with h
  · subst h; exact DirectSum.decompose_of_mem_same _ hx
  · exact DirectSum.decompose_of_mem_ne _ hx h

theorem d_part (n : ℤ) (x : M.obj a) : M.d a (part M a (n + 1) x) = part M a n (M.d a x) := by
  let := M.decomposition a
  induction x using DirectSum.Decomposition.inductionOn (ℳ := M.deg a) with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous m x =>
    rw [part_of_mem M x.2, part_of_mem M (M.d_mem x.2)]
    by_cases h : m = n + 1
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), map_zero]

/-- A sum of two elements of different degrees is a boundary only if both are. -/
theorem mem_range_of_add {m n : ℤ} (h : m ≠ n) {x y : M.obj a} (hx : x ∈ M.deg a m)
    (hy : y ∈ M.deg a n) (hxy : x + y ∈ LinearMap.range (M.d a)) :
    x ∈ LinearMap.range (M.d a) := by
  obtain ⟨w, hw⟩ := hxy
  exact ⟨part M a (m + 1) w, by
    rw [d_part, hw, map_add, part_of_mem M hx, part_of_mem M hy, if_pos rfl, if_neg h.symm,
      add_zero]⟩

/-- A submodule that contains the homogeneous cycles contains the cycles. -/
theorem ker_le_of_homogeneous {S : Submodule K (M.obj a)}
    (hS : ∀ n, ∀ x ∈ M.deg a n, M.d a x = 0 → x ∈ S) : LinearMap.ker (M.d a) ≤ S := by
  intro x hx
  classical
  let := M.decomposition a
  rw [← DirectSum.sum_support_decompose (M.deg a) x]
  refine Submodule.sum_mem _ fun n _ => hS n _ (SetLike.coe_mem _) ?_
  have h := d_part M (n - 1) x
  rw [sub_add_cancel, LinearMap.mem_ker.1 hx, map_zero] at h
  exact h

end Parts

section Unit

variable {K : Type w} [Field K] {ι : Type u} {M : ComplexFamily.{w, v} K ι} {a b : ι}

/-- A functional that vanishes on the boundaries, with value one at an element that is no
boundary. -/
theorem exists_functional {x : M.obj a} (hx : x ∉ LinearMap.range (M.d a)) :
    ∃ φ : M.obj a →ₗ[K] K, φ ∘ₗ M.d a = 0 ∧ φ x = 1 := by
  obtain ⟨φ, hφ, h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  refine ⟨(φ x)⁻¹ • φ, LinearMap.ext fun y => ?_, by simp [hφ]⟩
  have : φ (M.d a y) = 0 := (Submodule.eq_bot_iff _).1 h _ ⟨_, ⟨y, rfl⟩, rfl⟩
  simp [this]

/-- A functional on the first factor that vanishes on boundaries takes boundaries of the tensor
product to boundaries. -/
theorem evalLeft_mem_range {φ : M.obj a →ₗ[K] K} (hφ : φ ∘ₗ M.d a = 0)
    {t : M.obj a ⊗[K] M.obj b} (ht : t ∈ LinearMap.range (tensorD M M a b)) :
    TensorProduct.lid K _ (φ.rTensor _ t) ∈ LinearMap.range (M.d b) := by
  obtain ⟨s, rfl⟩ := ht
  have h : (TensorProduct.lid K (M.obj b)).toLinearMap ∘ₗ φ.rTensor _ ∘ₗ tensorD M M a b =
      M.d b ∘ₗ (TensorProduct.lid K (M.obj b)).toLinearMap ∘ₗ
        (φ ∘ₗ degreeSign M a).rTensor _ :=
    TensorProduct.ext' fun x y => by
      have := LinearMap.congr_fun hφ x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
      simp [tensorD, this]
  exact ⟨_, (LinearMap.congr_fun h s).symm⟩

/-- The same for a functional on the second factor. -/
theorem evalRight_mem_range {φ : M.obj b →ₗ[K] K} (hφ : φ ∘ₗ M.d b = 0)
    {t : M.obj a ⊗[K] M.obj b} (ht : t ∈ LinearMap.range (tensorD M M a b)) :
    TensorProduct.rid K _ (φ.lTensor _ t) ∈ LinearMap.range (M.d a) := by
  obtain ⟨s, rfl⟩ := ht
  have h : (TensorProduct.rid K (M.obj a)).toLinearMap ∘ₗ φ.lTensor _ ∘ₗ tensorD M M a b =
      M.d a ∘ₗ (TensorProduct.rid K (M.obj a)).toLinearMap ∘ₗ φ.lTensor _ :=
    TensorProduct.ext' fun x y => by
      have := LinearMap.congr_fun hφ y
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
      simp [tensorD, this]
  exact ⟨_, (LinearMap.congr_fun h s).symm⟩

theorem tensorD_cycles {x : M.obj a} {y : M.obj b} (hx : M.d a x = 0) (hy : M.d b y = 0) :
    tensorD M M a b (x ⊗ₜ y) = 0 := by
  simp [tensorD, hx, hy]

/-- A graded commutative product that is a quasi-isomorphism has a unit in degree zero that
generates the homology, unless the complex is acyclic. -/
theorem exists_unit {m : M.obj a ⊗[K] M.obj a →ₗ[K] M.obj a}
    (hm : IsHomologyIso (tensorD M M a a) (M.d a) m)
    (hdeg : ∀ {p q x y}, x ∈ M.deg a p → y ∈ M.deg a q → m (x ⊗ₜ y) ∈ M.deg a (p + q))
    (hcomm : ∀ {p q x y}, x ∈ M.deg a p → y ∈ M.deg a q →
      m (x ⊗ₜ y) = (p * q).negOnePow • m (y ⊗ₜ x)) :
    LinearMap.ker (M.d a) ≤ LinearMap.range (M.d a) ∨
      ∃ z ∈ M.deg a 0, IsHomologyIso (0 : K →ₗ[K] K) (M.d a)
        (LinearMap.toSpanSingleton K (M.obj a) z) ∧
        m (z ⊗ₜ z) - z ∈ LinearMap.range (M.d a) := by
  by_cases hall : ∀ n, ∀ x ∈ M.deg a n, M.d a x = 0 → x ∈ LinearMap.range (M.d a)
  · exact .inl (ker_le_of_homogeneous M hall)
  push Not at hall
  obtain ⟨n, y, hyn, hy, hyr⟩ := hall
  obtain ⟨φ, hφ, hφy⟩ := exists_functional hyr
  have hspan : LinearMap.ker (M.d a) ≤ K ∙ y ⊔ LinearMap.range (M.d a) := by
    refine ker_le_of_homogeneous M fun p x hxp hx => ?_
    have ht : tensorD M M a a (x ⊗ₜ y - (p * n).negOnePow • (y ⊗ₜ x)) = 0 := by
      simp [Units.smul_def, tensorD_cycles hx hy, tensorD_cycles hy hx]
    have h := evalRight_mem_range hφ (hm.2.1 _ ht ⟨0, by
      simp only [Units.smul_def, map_zero, map_sub, map_zsmul, hcomm hxp hyn, sub_self]⟩)
    simp only [Units.smul_def, map_sub, map_zsmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
      hφy, one_smul] at h
    rw [← sub_add_cancel x ((((p * n).negOnePow : ℤˣ) : ℤ) • φ x • y), add_comm]
    exact Submodule.add_mem_sup
      (zsmul_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self y)) _) h
  have hr : ∀ x, M.d a x = 0 → ∃ r : K, x - r • y ∈ LinearMap.range (M.d a) := fun x hx => by
    obtain ⟨_, hs, b, hb, h⟩ := Submodule.mem_sup.1 (hspan (LinearMap.mem_ker.2 hx))
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hs
    exact ⟨r, by rwa [← h, add_sub_cancel_left]⟩
  have hcyc : M.d a (m (y ⊗ₜ y)) = 0 := by
    have := LinearMap.congr_fun hm.1 (y ⊗ₜ y)
    simpa [tensorD_cycles hy hy] using this.symm
  obtain ⟨c, hc⟩ := hr _ hcyc
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_zero] at hc
    have h := evalRight_mem_range hφ (hm.2.1 _ (tensorD_cycles hy hy) hc)
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hφy, one_smul] at h
    exact hyr h
  have hn : n = 0 := by
    by_contra hn
    have h := mem_range_of_add M (m := n) (n := n + n) (by omega)
      ((M.deg a n).smul_mem (-c) hyn) (hdeg hyn hyn)
      (by rwa [neg_smul, neg_add_eq_sub])
    have h' := (LinearMap.range (M.d a)).smul_mem (-c)⁻¹ h
    rw [inv_smul_smul₀ (neg_ne_zero.2 hc0)] at h'
    exact hyr h'
  subst hn
  refine .inr ⟨c⁻¹ • y, (M.deg a 0).smul_mem _ hyn, ⟨?_, fun r _ h => ?_, fun x hx => ?_⟩, ?_⟩
  · refine LinearMap.ext fun r => ?_
    simp [hy]
  · refine ⟨0, ?_⟩
    by_contra hr0
    have hr0 : r ≠ 0 := fun h => hr0 (by simp [h])
    have h' := (LinearMap.range (M.d a)).smul_mem (c * r⁻¹) h
    rw [LinearMap.toSpanSingleton_apply, smul_smul, smul_smul,
      show c * r⁻¹ * r * c⁻¹ = 1 by field_simp, one_smul] at h'
    exact hyr h'
  · obtain ⟨r, hr⟩ := hr x hx
    exact ⟨r * c, rfl, by
      rwa [LinearMap.toSpanSingleton_apply, smul_smul, mul_assoc, mul_inv_cancel₀ hc0, mul_one]⟩
  · have h := (LinearMap.range (M.d a)).smul_mem (c⁻¹ * c⁻¹) hc
    rw [smul_sub, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one] at h
    rwa [TensorProduct.smul_tmul_smul, map_smul]

/-- A complex on which an acyclic one acts by a quasi-isomorphism is acyclic. -/
theorem ker_le_range_of_action {l : M.obj a ⊗[K] M.obj b →ₗ[K] M.obj b}
    (hl : IsHomologyIso (tensorD M M a b) (M.d b) l)
    (ha : LinearMap.ker (M.d a) ≤ LinearMap.range (M.d a)) :
    LinearMap.ker (M.d b) ≤ LinearMap.range (M.d b) := by
  obtain ⟨i, i', -, -, -, -, hK⟩ := exists_kunneth M M a b
  intro x hx
  obtain ⟨t, -, ht⟩ := (hK.comp hl).2.2 x hx
  have : Subsingleton (totalHomology (M.d a)) :=
    Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 ha)
  have h0 : t = 0 := Subsingleton.elim _ _
  rwa [h0, map_zero, sub_zero] at ht

/-- An idempotent class that generates the homology acts by the identity on homology. -/
theorem unit_acts {m : M.obj a ⊗[K] M.obj a →ₗ[K] M.obj a}
    {l : M.obj a ⊗[K] M.obj b →ₗ[K] M.obj b}
    (hl : IsHomologyIso (tensorD M M a b) (M.d b) l)
    (hml : ∀ x y w, l (m (x ⊗ₜ y) ⊗ₜ w) = l (x ⊗ₜ l (y ⊗ₜ w))) {z : M.obj a}
    (hz : IsHomologyIso (0 : K →ₗ[K] K) (M.d a) (LinearMap.toSpanSingleton K (M.obj a) z))
    (hzz : m (z ⊗ₜ z) - z ∈ LinearMap.range (M.d a)) {w : M.obj b} (hw : M.d b w = 0) :
    l (z ⊗ₜ w) - w ∈ LinearMap.range (M.d b) := by
  have hz₀ : M.d a z = 0 := by simpa using (LinearMap.congr_fun hz.1 1).symm
  have hzr : z ∉ LinearMap.range (M.d a) := fun h => by
    obtain ⟨r, hr⟩ := hz.2.1 1 rfl (by simpa using h)
    exact one_ne_zero (hr.symm.trans (LinearMap.zero_apply r))
  obtain ⟨φ, hφ, hφz⟩ := exists_functional hzr
  have hd : ∀ t, M.d b (l t) = l (tensorD M M a b t) := fun t =>
    (LinearMap.congr_fun hl.1 t).symm
  have hlz : M.d b (l (z ⊗ₜ w)) = 0 := by rw [hd, tensorD_cycles hz₀ hw, map_zero]
  obtain ⟨s, hs⟩ := hzz
  have h := evalLeft_mem_range hφ (hl.2.1 (z ⊗ₜ (l (z ⊗ₜ w) - w))
    (tensorD_cycles hz₀ (by rw [map_sub, hlz, hw, sub_zero])) ⟨l (s ⊗ₜ w), by
      rw [hd, TensorProduct.tmul_sub, map_sub, ← hml, ← map_sub, ← TensorProduct.sub_tmul, ← hs]
      simp [tensorD, hw]⟩)
  simpa [hφz] using h

end Unit

/-- **The unit law comes for free.**  A functor on sequences of intervals is acyclic, or its value
at the empty sequence has the homology of the field, with a class that acts as the identity. -/
theorem intervalFunctor_acyclic_or_unit {K : Type w} [Field K] {Λ : Type u}
    (F : IntervalFunctor.{w, u, v} K Λ) :
    (∀ α, LinearMap.ker (F.d α) ≤ LinearMap.range (F.d α)) ∨
      ∃ z ∈ F.deg [] 0, IsHomologyIso (0 : K →ₗ[K] K) (F.d [])
        (LinearMap.toSpanSingleton K (F.obj []) z) ∧
        ∀ α, ∀ w, F.d α w = 0 →
          F.perm (.ofEq (List.nil_append α)) (F.comparison [] α (z ⊗ₜ w)) - w ∈
            LinearMap.range (F.d α) := by
  have hperm : ∀ {α} (σ : IntervalPerm α α) (x : F.obj α), σ.equiv = Equiv.refl _ →
      F.perm σ x = x := fun {α} σ x h => by
    rw [show σ = IntervalPerm.refl α from IntervalPerm.ext h, F.perm_refl]
  have hassoc : ∀ α (x y : F.obj []) (w : F.obj α),
      F.comparison [] α (F.comparison [] [] (x ⊗ₜ y) ⊗ₜ w) =
        F.comparison [] α (x ⊗ₜ F.comparison [] α (y ⊗ₜ w)) := fun α x y w =>
    (hperm _ _ (Equiv.ext fun _ => rfl)).symm.trans (F.comparison_assoc [] [] α x y w)
  rcases exists_unit (F.isHomologyIso_comparison [] []) F.comparison_mem fun hx hy =>
      (hperm (α := []) (IntervalPerm.swap [] []) _ (Equiv.ext fun i => i.elim0)).symm.trans
        (F.comparison_symm hx hy) with h | ⟨z, hz, hq, hzz⟩
  · exact .inl fun α => ker_le_range_of_action (F.isHomologyIso_comparison [] α) h
  · refine .inr ⟨z, hz, hq, fun α w hw => ?_⟩
    rw [hperm (α := α) (.ofEq (List.nil_append α)) _ (Equiv.ext fun _ => rfl)]
    exact unit_acts (F.isHomologyIso_comparison [] α) (hassoc α) hq hzz hw

section Module

open ChainDGCategory StrictDGSymmetricMonoidalCategory StrictUnitalDGSymmetricMonoidalCategory

variable {K : Type w} [Field K]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear K C]
  [ChainDGCategory K C] [StrictUnitalDGSymmetricMonoidalCategory K C]

theorem tensorHom_eqToHom_id {X Y : C} (h : X = Y) (Z : C) :
    tensorHom (R := K) (eqToHom h) (𝟙 Z) = eqToHom (congrArg (tensorObj (R := K) · Z) h) := by
  subst h
  exact tensorHom_id (R := K) X Z

theorem tensorHom_id_eqToHom {X Y : C} (h : X = Y) (Z : C) :
    tensorHom (R := K) (𝟙 Z) (eqToHom h) = eqToHom (congrArg (tensorObj (R := K) Z) h) := by
  subst h
  exact tensorHom_id (R := K) Z X

variable (M : LeftModule.{w, v, u, v'} K C)

/-- The value of a module at the unit object acts on every value. -/
def unitAction (X : C) :
    M.obj (StrictUnitalDGSymmetricMonoidalCategory.unit (R := K)) ⊗[K] M.obj X →ₗ[K] M.obj X :=
  M.act (eqToHom (unit_tensor (R := K) X)) ∘ₗ M.μ _ X

theorem isHomologyIso_unitAction (hM : IsHSplit M) (X : C) :
    IsHomologyIso (tensorD M.toComplexFamily M.toComplexFamily _ X) (M.d X) (unitAction M X) := by
  have h (Y : C) (hY : tensorObj (R := K) (unit (R := K)) X = Y) :
      IsHomologyIso (tensorD M.toComplexFamily M.toComplexFamily _ X) (M.d Y)
        (M.act (eqToHom hY) ∘ₗ M.μ _ X) := by
    subst hY
    rw [eqToHom_refl, show M.act (𝟙 (tensorObj (R := K) (unit (R := K)) X)) = LinearMap.id from
      LinearMap.ext fun x => M.act_id x, LinearMap.id_comp]
    exact hM _ _
  exact h X _

theorem μ_act_degreeZero {a b a' b' : C} (φ : a ⟶ b) {ψ : a' ⟶ b'} (hψ : ψ ∈ homDeg a' b' 0)
    (x : M.obj a) (y : M.obj a') :
    M.μ b b' (M.act φ x ⊗ₜ M.act ψ y) = M.act (tensorHom φ ψ) (M.μ a a' (x ⊗ₜ y)) := by
  let := M.decomposition a
  induction x using DirectSum.Decomposition.inductionOn (ℳ := M.deg a) with
  | zero => simp
  | add x x' h h' => simp only [map_add, TensorProduct.add_tmul, h, h']
  | @homogeneous p x => rw [M.μ_act φ y x.2 hψ, mul_zero, Int.negOnePow_zero, one_smul]

omit [StrictUnitalDGSymmetricMonoidalCategory K C] in
theorem eqToHom_mem {X Y : C} (h : X = Y) : eqToHom h ∈ homDeg (R := K) X Y 0 := by
  subst h
  exact id_mem X

theorem unitAction_assoc (X : C) (x y : M.obj (unit (R := K))) (w : M.obj X) :
    unitAction M X (unitAction M _ (x ⊗ₜ y) ⊗ₜ w) =
      unitAction M X (x ⊗ₜ unitAction M X (y ⊗ₜ w)) := by
  have h₁ := μ_act_degreeZero M (eqToHom (unit_tensor (R := K) (unit (R := K))))
    (id_mem (R := K) X) (M.μ _ _ (x ⊗ₜ y)) w
  have h₂ := μ_act_degreeZero M (𝟙 (unit (R := K))) (eqToHom_mem (unit_tensor (R := K) X)) x
    (M.μ _ _ (y ⊗ₜ w))
  rw [M.act_id] at h₁ h₂
  have h₃ := M.μ_assoc x y w
  rw [associator_eq] at h₃
  simp only [unitAction, LinearMap.comp_apply, h₁, h₂, ← h₃, ← M.act_comp, tensorHom_eqToHom_id,
    tensorHom_id_eqToHom, eqToHom_trans]

theorem unitAction_mem {X : C} {p q : ℤ} {x : M.obj (unit (R := K))} {w : M.obj X}
    (hx : x ∈ M.deg _ p) (hw : w ∈ M.deg X q) : unitAction M X (x ⊗ₜ w) ∈ M.deg X (p + q) := by
  have := M.act_mem (eqToHom_mem (unit_tensor (R := K) X)) (M.μ_mem hx hw)
  rwa [add_zero] at this

theorem unitAction_comm {p q : ℤ} {x y : M.obj (unit (R := K))} (hx : x ∈ M.deg _ p)
    (hy : y ∈ M.deg _ q) :
    unitAction M _ (x ⊗ₜ y) = (p * q).negOnePow • unitAction M _ (y ⊗ₜ x) := by
  have h := M.μ_braiding hx hy
  rw [braiding_unit] at h
  have h' := congrArg (M.act (eqToHom (unit_tensor (R := K) (unit (R := K))))) h
  rw [← M.act_comp, eqToHom_trans, Units.smul_def, map_zsmul] at h'
  exact h'

/-- **The unit law comes for free.**  An h-split module over a strictly unital dg category is
acyclic, or its value at the unit object has the homology of the field, with a class that acts as
the identity. -/
theorem module_acyclic_or_unit (hM : IsHSplit M) :
    (∀ X, LinearMap.ker (M.d X) ≤ LinearMap.range (M.d X)) ∨
      ∃ z ∈ M.deg (unit (R := K)) 0, IsHomologyIso (0 : K →ₗ[K] K) (M.d _)
        (LinearMap.toSpanSingleton K (M.obj _) z) ∧
        ∀ X, ∀ w, M.d X w = 0 → unitAction M X (z ⊗ₜ w) - w ∈ LinearMap.range (M.d X) := by
  rcases exists_unit (isHomologyIso_unitAction M hM _) (unitAction_mem M) (unitAction_comm M)
    with h | ⟨z, hz, hq, hzz⟩
  · exact .inl fun X => ker_le_range_of_action (isHomologyIso_unitAction M hM X) h
  · exact .inr ⟨z, hz, hq, fun X w hw =>
      unit_acts (isHomologyIso_unitAction M hM X) (unitAction_assoc M X) hq hzz hw⟩

end Module

/-- An open theory is acyclic, or has the homology of the field at the empty boundary type. -/
theorem openTCFT_acyclic_or_hasUnitHomology {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}
    (Φ : OpenTCFT K d L) :
    (∀ X, LinearMap.ker (Φ.functor.d X) ≤ LinearMap.range (Φ.functor.d X)) ∨
      HasUnitHomology Φ.functor (emptyOpen K d L) :=
  letI : StrictUnitalDGSymmetricMonoidalCategory K (Open K d L) :=
    fullStrictUnital _ OpenClosed.hasNoClosed_tensorObj rfl
  (module_acyclic_or_unit Φ.functor Φ.property).imp id fun ⟨z, hz, h, _⟩ => ⟨z, hz, h⟩

/-- An open–closed theory is acyclic, or has the homology of the field at the empty boundary
type. -/
theorem openClosedTCFT_acyclic_or_hasUnitHomology {K : Type u} [Field K] [CharZero K]
    {d : ℤ} {L : Type u}
    (Φ : OpenClosedTCFT K d L) :
    (∀ X, LinearMap.ker (Φ.functor.d X) ≤ LinearMap.range (Φ.functor.d X)) ∨
      HasUnitHomology Φ.functor (closedCircles K d L 0) :=
  (module_acyclic_or_unit Φ.functor Φ.property).imp id fun ⟨z, hz, h, _⟩ => ⟨z, hz, h⟩

end FurtherTheory.Costello
