import Canon.LanglandsStatement.SatakeFunctor.RelativeDeterminant
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.PicardGroup
import Mathlib.RingTheory.Finiteness.Prod

/-!
# The determinant of a finite projective module

The determinant of a module is the part of its exterior algebra that every vector kills.  For a
finite projective module it is an invertible module, and the determinant of a sum is the tensor
product of the determinants.

## Main results

* `LanglandsStatement.RelativeDet.tmul_comm`: the determinant has rank at most one.
* `LanglandsStatement.RelativeDet.invertible_determinant`: the determinant is invertible.
* `LanglandsStatement.RelativeDet.bijective_determinantMul`: the determinant of a sum.
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra

variable {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem mem_determinant {x : ExteriorAlgebra R M} :
    x ∈ determinant R M ↔ ∀ v : M, ι R v * x = 0 :=
  Iff.rfl

/-- A vector passes an element with the sign of its degree. -/
theorem ι_mul_eq (v : M) (x : ExteriorAlgebra R M) :
    ι R v * x = CliffordAlgebra.involute x * ι R v := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | ι w =>
    rw [CliffordAlgebra.involute_ι, neg_mul]
    exact eq_neg_of_add_eq_zero_left (ι_add_mul_swap v w)
  | mul a b ha hb => rw [← mul_assoc, ha, mul_assoc, hb, map_mul, mul_assoc]
  | add a b ha hb => rw [mul_add, ha, hb, map_add, add_mul]

theorem involute_mem {x : ExteriorAlgebra R M} (hx : x ∈ determinant R M) :
    CliffordAlgebra.involute x ∈ determinant R M := fun v => by
  have := congrArg CliffordAlgebra.involute (hx v)
  rw [map_mul, map_zero, CliffordAlgebra.involute_ι, neg_mul] at this
  exact neg_eq_zero.1 this

/-- Vectors kill the determinant on the right too. -/
theorem mul_ι_eq_zero {x : ExteriorAlgebra R M} (hx : x ∈ determinant R M) (v : M) :
    x * ι R v = 0 := by
  have := ι_mul_eq v (CliffordAlgebra.involute x)
  rw [involute_mem hx v, CliffordAlgebra.involute_involute] at this
  exact this.symm

/-- Adding vectors in the image of the factor on the right does not change a product. -/
theorem map_add_mul {P : Type u} [AddCommGroup P] [Module R P] (f : M →ₗ[R] N) (g : P →ₗ[R] N)
    (a : M →ₗ[R] P) (x : ExteriorAlgebra R M) {y : ExteriorAlgebra R P}
    (hy : y ∈ determinant R P) : map (f + g ∘ₗ a) x * map g y = map f x * map g y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
  | add x x' hx hx' => rw [map_add, map_add, add_mul, add_mul, hx, hx']
  | ι_mul x m hx =>
    have h : ι R ((g ∘ₗ a) m) * (map f x * map g y) = 0 := by
      rw [← mul_assoc, ι_mul_eq, mul_assoc, LinearMap.comp_apply, ← map_apply_ι, ← map_mul, hy,
        map_zero, mul_zero]
    change map _ (ι R m * x) * _ = map _ (ι R m * x) * _
    rw [map_mul, map_mul, map_apply_ι, map_apply_ι, mul_assoc, hx, LinearMap.add_apply, map_add,
      add_mul, h, add_zero, mul_assoc]

/-- Adding vectors in the image of the factor on the left does not change a product. -/
theorem mul_map_add {P : Type u} [AddCommGroup P] [Module R P] (f : P →ₗ[R] N) (g : M →ₗ[R] N)
    (a : M →ₗ[R] P) {x : ExteriorAlgebra R P} (hx : x ∈ determinant R P)
    (y : ExteriorAlgebra R M) : map f x * map (g + f ∘ₗ a) y = map f x * map g y := by
  induction y using CliffordAlgebra.right_induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]
  | add y y' hy hy' => rw [map_add, map_add, mul_add, mul_add, hy, hy']
  | mul_ι m y hy =>
    have h : map f x * map g y * ι R ((f ∘ₗ a) m) = 0 := by
      have := ι_mul_eq ((f ∘ₗ a) m) (CliffordAlgebra.involute (map g y))
      rw [CliffordAlgebra.involute_involute] at this
      rw [mul_assoc, ← this, ← mul_assoc, LinearMap.comp_apply, ← map_apply_ι, ← map_mul,
        mul_ι_eq_zero hx, map_zero, zero_mul]
    change _ * map _ (y * ι R m) = _ * map _ (y * ι R m)
    rw [map_mul, map_mul, map_apply_ι, map_apply_ι, ← mul_assoc, hy, LinearMap.add_apply, map_add,
      mul_add, h, add_zero, mul_assoc]

/-- Two determinants in two summands can change places. -/
theorem map_inl_mul_map_inr {x y : ExteriorAlgebra R M} (hx : x ∈ determinant R M)
    (hy : y ∈ determinant R M) :
    map (LinearMap.inl R M M) x * map (LinearMap.inr R M M) y =
      map (LinearMap.inr R M M) x * map (-LinearMap.inl R M M) y := by
  have h₁ := map_add_mul (LinearMap.inl R M M) (LinearMap.inr R M M) LinearMap.id x hy
  have h₂ := mul_map_add (LinearMap.inl R M M + LinearMap.inr R M M) (-LinearMap.inl R M M)
    LinearMap.id hx y
  have h₃ := map_add_mul (LinearMap.inr R M M) (-LinearMap.inl R M M) (-LinearMap.id) x hy
  rw [LinearMap.comp_id] at h₁ h₂
  rw [LinearMap.comp_neg, LinearMap.comp_id, neg_neg, add_comm (LinearMap.inr R M M)] at h₃
  rw [neg_add_cancel_left] at h₂
  rw [← h₁, h₂, h₃]

variable (R M N) in
/-- Products of elements of the exterior algebras of two summands. -/
def tensorMap : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R (M × N) :=
  LinearMap.mul' R _ ∘ₗ TensorProduct.map (map (LinearMap.inl R M N)).toLinearMap
    (map (LinearMap.inr R M N)).toLinearMap

@[simp]
theorem tensorMap_tmul (x : ExteriorAlgebra R M) (y : ExteriorAlgebra R N) :
    tensorMap R M N (x ⊗ₜ y) = map (LinearMap.inl R M N) x * map (LinearMap.inr R M N) y :=
  rfl

/-- The exterior algebra of a sum is the tensor product of those of the summands. -/
theorem bijective_tensorMap : Function.Bijective (tensorMap R M N) := by
  let e : ((0 : QuadraticForm R M).prod (0 : QuadraticForm R N)).IsometryEquiv 0 :=
    { LinearEquiv.refl R (M × N) with map_app' := fun _ => by simp }
  let E := ((GradedTensorProduct.of R (CliffordAlgebra.evenOdd (0 : QuadraticForm R M))
    (CliffordAlgebra.evenOdd (0 : QuadraticForm R N))).trans
      (CliffordAlgebra.prodEquiv (0 : QuadraticForm R M)
        (0 : QuadraticForm R N)).symm.toLinearEquiv).trans
        (CliffordAlgebra.equivOfIsometry e).toLinearEquiv
  have h : tensorMap R M N = E.toLinearMap := by
    refine TensorProduct.ext' fun x y => ?_
    change _ = CliffordAlgebra.map e.toIsometry (CliffordAlgebra.toProd _ _ (x ᵍ⊗ₜ y))
    rw [CliffordAlgebra.toProd, GradedTensorProduct.lift_tmul, map_mul, tensorMap_tmul]
    refine congrArg₂ (· * ·) ?_ ?_
    · refine AlgHom.congr_fun (ExteriorAlgebra.hom_ext (LinearMap.ext fun m => ?_) :
        map (LinearMap.inl R M N) = (CliffordAlgebra.map e.toIsometry).comp
          (CliffordAlgebra.map (QuadraticMap.Isometry.inl _ _))) x
      change map _ (ι R m) = CliffordAlgebra.map _ (CliffordAlgebra.map _ (CliffordAlgebra.ι _ m))
      rw [map_apply_ι, CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
      rfl
    · refine AlgHom.congr_fun (ExteriorAlgebra.hom_ext (LinearMap.ext fun m => ?_) :
        map (LinearMap.inr R M N) = (CliffordAlgebra.map e.toIsometry).comp
          (CliffordAlgebra.map (QuadraticMap.Isometry.inr _ _))) y
      change map _ (ι R m) = CliffordAlgebra.map _ (CliffordAlgebra.map _ (CliffordAlgebra.ι _ m))
      rw [map_apply_ι, CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
      rfl
  rw [h]
  exact E.bijective

/-- The even and the odd part of an element of the determinant lie in the determinant. -/
theorem exists_add_eq {x : ExteriorAlgebra R M} (hx : x ∈ determinant R M) :
    ∃ a ∈ determinant R M, ∃ b ∈ determinant R M, a ∈ CliffordAlgebra.evenOdd 0 0 ∧
      b ∈ CliffordAlgebra.evenOdd 0 1 ∧ a + b = x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    ((CliffordAlgebra.evenOdd_isCompl (0 : QuadraticForm R M)).sup_eq_top ▸ Submodule.mem_top :
      x ∈ _)
  have h : ∀ v : M, ι R v * a = 0 ∧ ι R v * b = 0 := fun v => by
    have h₁ : ι R v * a ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 1 :=
      CliffordAlgebra.evenOdd_mul_le _ 1 0
        (Submodule.mul_mem_mul (CliffordAlgebra.ι_mem_evenOdd_one _ v) ha)
    have h₀ : ι R v * b ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 :=
      CliffordAlgebra.evenOdd_mul_le _ 1 1
        (Submodule.mul_mem_mul (CliffordAlgebra.ι_mem_evenOdd_one _ v) hb)
    have h : ι R v * a = -(ι R v * b) := eq_neg_of_add_eq_zero_left (by rw [← mul_add, hx v])
    have : ι R v * a = 0 := Submodule.disjoint_def.1
      (CliffordAlgebra.evenOdd_isCompl (0 : QuadraticForm R M)).disjoint _
        (h ▸ neg_mem h₀) h₁
    exact ⟨this, neg_eq_zero.1 (h.symm.trans this)⟩
  exact ⟨a, fun v => (h v).1, b, fun v => (h v).2, ha, hb, rfl⟩

theorem map_neg_apply (f : M →ₗ[R] N) (x : ExteriorAlgebra R M) :
    map (-f) x = map f (CliffordAlgebra.involute x) := by
  refine AlgHom.congr_fun (ExteriorAlgebra.hom_ext (LinearMap.ext fun m => ?_) :
    map (-f) = (map f).comp (CliffordAlgebra.involute (Q := 0))) x
  change map (-f) (ι R m) = map f (CliffordAlgebra.involute (CliffordAlgebra.ι _ m))
  rw [map_apply_ι, CliffordAlgebra.involute_ι, map_neg]
  exact (map_neg (ι R) (f m)).trans (congrArg _ (map_apply_ι f m).symm)

theorem involute_map (f : M →ₗ[R] N) (x : ExteriorAlgebra R M) :
    CliffordAlgebra.involute (map f x) = map f (CliffordAlgebra.involute x) := by
  rw [← map_neg_apply]
  refine AlgHom.congr_fun (ExteriorAlgebra.hom_ext (LinearMap.ext fun m => ?_) :
    (CliffordAlgebra.involute (Q := 0)).comp (map f) = map (-f)) x
  change CliffordAlgebra.involute (map f (ι R m)) = map (-f) (ι R m)
  rw [map_apply_ι, map_apply_ι]
  exact (CliffordAlgebra.involute_ι _).trans (map_neg (ι R) (f m)).symm

/-- An even element commutes with everything. -/
theorem mul_comm_of_involute_eq {a : ExteriorAlgebra R M} (ha : CliffordAlgebra.involute a = a)
    (b : ExteriorAlgebra R M) : a * b = b * a := by
  induction b using CliffordAlgebra.induction with
  | algebraMap r => exact (Algebra.commutes r a).symm
  | ι v => exact ((ι_mul_eq v a).trans (by rw [ha])).symm
  | mul b c hb hc => rw [← mul_assoc, hb, mul_assoc, hc, mul_assoc]
  | add b c hb hc => rw [mul_add, hb, hc, add_mul]

/-- An odd element passes an element with the sign of its degree. -/
theorem mul_eq_of_involute_eq_neg {a : ExteriorAlgebra R M}
    (ha : CliffordAlgebra.involute a = -a) (b : ExteriorAlgebra R M) :
    a * b = CliffordAlgebra.involute b * a := by
  induction b using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact (Algebra.commutes r a).symm
  | ι v =>
    have := ι_mul_eq v a
    rw [ha, neg_mul] at this
    rw [CliffordAlgebra.involute_ι, neg_mul]
    exact (neg_eq_iff_eq_neg.2 this).symm
  | mul b c hb hc => rw [← mul_assoc, hb, mul_assoc, hc, map_mul, mul_assoc]
  | add b c hb hc => rw [mul_add, hb, hc, map_add, add_mul]

/-- The determinant has rank at most one. -/
theorem tmul_comm {x y : ExteriorAlgebra R M} (hx : x ∈ determinant R M)
    (hy : y ∈ determinant R M) : x ⊗ₜ[R] y = y ⊗ₜ[R] x := by
  have key : ∀ x ∈ determinant R M, ∀ y ∈ determinant R M, CliffordAlgebra.involute y = y →
      x ⊗ₜ[R] y = y ⊗ₜ[R] x := fun x hx y hy h => bijective_tensorMap.1 <| by
    rw [tensorMap_tmul, tensorMap_tmul, map_inl_mul_map_inr hx hy, map_neg_apply, h]
    exact (mul_comm_of_involute_eq (by rw [involute_map, h]) _).symm
  have key' : ∀ x ∈ determinant R M, ∀ y ∈ determinant R M, CliffordAlgebra.involute x = -x →
      CliffordAlgebra.involute y = -y → x ⊗ₜ[R] y = y ⊗ₜ[R] x :=
    fun x hx y hy h h' => bijective_tensorMap.1 <| by
      rw [tensorMap_tmul, tensorMap_tmul, map_inl_mul_map_inr hx hy, map_neg_apply, h',
        mul_eq_of_involute_eq_neg (by rw [involute_map, h, map_neg]), involute_map, map_neg, h',
        neg_neg]
  obtain ⟨a, ha, b, hb, ha', hb', rfl⟩ := exists_add_eq hx
  obtain ⟨c, hc, d, hd, hc', hd', rfl⟩ := exists_add_eq hy
  have ha' := CliffordAlgebra.involute_eq_of_mem_even ha'
  have hb' := CliffordAlgebra.involute_eq_of_mem_odd hb'
  have hc' := CliffordAlgebra.involute_eq_of_mem_even hc'
  have hd' := CliffordAlgebra.involute_eq_of_mem_odd hd'
  rw [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add,
    TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add, key a ha c hc hc',
    ← key d hd a ha ha', key b hb c hc hc', key' b hb d hd hb' hd']
  abel

variable (R) in
/-- The top element of the exterior algebra of a free module. -/
theorem exists_top (n : ℕ) : ∃ ω ∈ determinant R (Fin n → R),
    ∃ t : ExteriorAlgebra R (Fin n → R) →ₗ[R] R, t ω = 1 := by
  let e := Pi.basisFun R (Fin n)
  refine ⟨ιMulti R n e, fun v => ?_, liftAlternating (Function.update 0 n e.det), ?_⟩
  · rw [← e.sum_repr v, map_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : ιMulti R (n + 1) (Fin.cons (e i) e : Fin (n + 1) → Fin n → R) = 0 :=
      (ιMulti R (n + 1)).map_eq_zero_of_eq _ (i := 0) (j := i.succ) (by simp)
        (Fin.succ_ne_zero i).symm
    rw [ιMulti_succ_apply] at this
    rw [map_smul, smul_mul_assoc]
    exact (congrArg _ this).trans (smul_zero _)
  · rw [liftAlternating_apply_ιMulti, Function.update_self, e.det_self]

/-- The exterior algebra of a finite projective module is finite projective. -/
theorem exists_dualBasis [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (b : Finset (Fin n) → ExteriorAlgebra R M)
      (h : Finset (Fin n) → ExteriorAlgebra R M →ₗ[R] R), ∀ y, ∑ s, h s y • b s = y := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  let e := (Pi.basisFun R (Fin n)).ExteriorAlgebra
  refine ⟨n, fun s => map f (e s), fun s => e.coord s ∘ₗ (map g).toLinearMap, fun y => ?_⟩
  have := congrArg (map f) (e.sum_repr (map g y))
  rw [map_sum, ← AlgHom.comp_apply, map_comp_map, hfg, map_id] at this
  simpa using this

/-- A functional on the exterior algebra of the second summand, extended. -/
def slice (h : ExteriorAlgebra R N →ₗ[R] R) :
    ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R M :=
  (TensorProduct.rid R _).toLinearMap ∘ₗ h.lTensor _

@[simp]
theorem slice_tmul (h : ExteriorAlgebra R N →ₗ[R] R) (x : ExteriorAlgebra R M)
    (y : ExteriorAlgebra R N) : slice h (x ⊗ₜ y) = h y • x := by
  simp [slice]

theorem ι_mul_tensorMap (v : M) (z : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N) :
    ι R (v, (0 : N)) * tensorMap R M N z =
      tensorMap R M N ((LinearMap.mulLeft R (ι R v)).rTensor _ z) := by
  induction z with
  | zero => simp
  | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, map_add]
  | tmul x y => simp [mul_assoc]

theorem ι_mul_slice (h : ExteriorAlgebra R N →ₗ[R] R) (v : M)
    (z : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N) :
    ι R v * slice h z = slice h ((LinearMap.mulLeft R (ι R v)).rTensor _ z) := by
  induction z with
  | zero => simp
  | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, map_add]
  | tmul x y => simp

theorem slice_mem (h : ExteriorAlgebra R N →ₗ[R] R)
    {z : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N}
    (hz : ∀ v : M, ι R (v, (0 : N)) * tensorMap R M N z = 0) : slice h z ∈ determinant R M := by
  intro v
  rw [ι_mul_slice, bijective_tensorMap.1 ((ι_mul_tensorMap v z).symm.trans
    ((hz v).trans (map_zero _).symm)), map_zero]

/-- The coefficients of a tensor with respect to the second factor. -/
theorem sum_slice_tmul {J : Type*} [Fintype J] {b : J → ExteriorAlgebra R N}
    {h : J → ExteriorAlgebra R N →ₗ[R] R} (hb : ∀ y, ∑ s, h s y • b s = y)
    (z : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N) : ∑ s, slice (h s) z ⊗ₜ b s = z := by
  induction z with
  | zero => simp
  | add x y hx hy =>
    conv_rhs => rw [← hx, ← hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by rw [map_add, TensorProduct.add_tmul]
  | tmul x y =>
    conv_rhs => rw [← hb y, TensorProduct.tmul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [slice_tmul, TensorProduct.smul_tmul]

variable (R M) in
/-- The determinant of a finite projective module has a frame. -/
theorem exists_frame [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (a : Finset (Fin n) → determinant R M)
      (h : Finset (Fin n) → ExteriorAlgebra R M →ₗ[R] R), ∑ s, h s (a s) = 1 := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  obtain ⟨ω, hω, t, ht⟩ := exists_top R n
  let e := (Pi.basisFun R (Fin n)).ExteriorAlgebra
  let d : (Fin n → R) →ₗ[R] M × (Fin n → R) := f.prod (LinearMap.id - g ∘ₗ f)
  obtain ⟨z, hz⟩ := (bijective_tensorMap (R := R)).2 (map d ω)
  have hdg (v : M) : d (g v) = (v, 0) := by
    have := LinearMap.congr_fun hfg v
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    simp [d, this]
  refine ⟨n, fun s => ⟨slice (e.coord s) z, slice_mem _ fun v => ?_⟩,
    fun s => t ∘ₗ LinearMap.mulRight R (e s) ∘ₗ (map g).toLinearMap, ?_⟩
  · rw [hz, ← hdg, ← map_apply_ι, ← map_mul, hω, map_zero]
  · have h₀ := sum_slice_tmul (b := e) (h := e.coord) (fun y => by simp [e.sum_repr]) z
    have h₁ := congrArg (map (g.coprod LinearMap.id)) (hz.symm.trans (congrArg _ h₀.symm))
    have h₂ : (g.coprod LinearMap.id) ∘ₗ d = LinearMap.id := by
      ext; simp [d]
    rw [← AlgHom.comp_apply, map_comp_map, h₂, map_id, map_sum, map_sum] at h₁
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_)
      (((congrArg t h₁).trans (map_sum t _ _)).symm.trans ht)
    rw [tensorMap_tmul, map_mul, ← AlgHom.comp_apply, ← AlgHom.comp_apply, map_comp_map,
      map_comp_map, LinearMap.coprod_inl, LinearMap.coprod_inr, map_id]
    rfl

theorem apply_smul_comm (h : ExteriorAlgebra R M →ₗ[R] R) (x y : determinant R M) :
    h x • y = h y • x := by
  have := congrArg (slice h) (tmul_comm x.2 y.2)
  rw [slice_tmul, slice_tmul] at this
  exact Subtype.ext this.symm

theorem sum_apply_smul {J : Type*} [Fintype J] {a : J → determinant R M}
    {h : J → ExteriorAlgebra R M →ₗ[R] R} (hah : ∑ s, h s (a s) = 1) (x : determinant R M) :
    ∑ s, h s x • a s = x :=
  (Finset.sum_congr rfl fun s _ => apply_smul_comm (h s) x (a s)).trans
    (by rw [← Finset.sum_smul, hah, one_smul])

/-- The determinant of a finite projective module is invertible. -/
instance invertible_determinant [Module.Finite R M] [Module.Projective R M] :
    Module.Invertible R (determinant R M) where
  bijective := by
    obtain ⟨n, a, h, hah⟩ := exists_frame R M
    let h' s : Module.Dual R (determinant R M) := h s ∘ₗ (determinant R M).subtype
    have key (z : Module.Dual R (determinant R M) ⊗[R] determinant R M) :
        contractLeft R (determinant R M) z • ∑ s, h' s ⊗ₜ a s = z := by
      induction z with
      | zero => simp
      | add x y hx hy => rw [map_add, add_smul, hx, hy]
      | tmul g x =>
        have h₁ : ∑ s, h' s x • a s = x := sum_apply_smul hah x
        have h₂ (s) : g x • h' s = h' s x • g := LinearMap.ext fun y => by
          have := congrArg g (apply_smul_comm (h s) y x)
          rw [map_smul, map_smul] at this
          exact (mul_comm _ _).trans this
        conv_rhs => rw [← h₁]
        rw [contractLeft_apply, Finset.smul_sum, TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl fun s _ => by
          rw [TensorProduct.smul_tmul', h₂, TensorProduct.smul_tmul]
    refine ⟨fun x y hxy => by rw [← key x, hxy, key], fun r => ⟨r • ∑ s, h' s ⊗ₜ a s, ?_⟩⟩
    rw [map_smul, map_sum]
    exact (congrArg _ hah).trans (mul_one r)

theorem map_inl_mul_map_inr_mem {x : ExteriorAlgebra R M} {y : ExteriorAlgebra R N}
    (hx : x ∈ determinant R M) (hy : y ∈ determinant R N) :
    map (LinearMap.inl R M N) x * map (LinearMap.inr R M N) y ∈ determinant R (M × N) := by
  rintro ⟨v, w⟩
  have h₁ : ι R (v, (0 : N)) * (map (LinearMap.inl R M N) x * map (LinearMap.inr R M N) y) = 0 := by
    rw [← mul_assoc, ← LinearMap.inl_apply (R := R), ← map_apply_ι, ← map_mul, hx,
      map_zero, zero_mul]
  have h₂ : ι R ((0 : M), w) * (map (LinearMap.inl R M N) x * map (LinearMap.inr R M N) y) = 0 := by
    rw [← mul_assoc, ι_mul_eq, mul_assoc, ← LinearMap.inr_apply (R := R),
      ← map_apply_ι, ← map_mul, hy,
      map_zero, mul_zero]
  have h₃ : (v, w) = (v, (0 : N)) + ((0 : M), w) := by simp
  rw [h₃, map_add, add_mul, h₁, h₂, add_zero]

variable (R M N) in
/-- The product of the determinants of two summands. -/
def determinantMul : determinant R M ⊗[R] determinant R N →ₗ[R] determinant R (M × N) :=
  TensorProduct.lift <| LinearMap.mk₂ R
    (fun x y => ⟨_, map_inl_mul_map_inr_mem x.2 y.2⟩)
    (fun x x' y => Subtype.ext (by simp [add_mul]))
    (fun c x y => Subtype.ext (by simp))
    (fun x y y' => Subtype.ext (by simp [mul_add]))
    (fun c x y => Subtype.ext (by simp))

/-- A functional on the exterior algebra of the first summand, extended. -/
def sliceLeft (h : ExteriorAlgebra R M →ₗ[R] R) :
    ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N →ₗ[R] ExteriorAlgebra R N :=
  (TensorProduct.lid R _).toLinearMap ∘ₗ h.rTensor _

@[simp]
theorem sliceLeft_tmul (h : ExteriorAlgebra R M →ₗ[R] R) (x : ExteriorAlgebra R M)
    (y : ExteriorAlgebra R N) : sliceLeft h (x ⊗ₜ y) = h x • y := by
  simp [sliceLeft]

theorem sliceLeft_mem (h : ExteriorAlgebra R M →ₗ[R] R)
    {z : ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N}
    (hz : ∀ v : N, ι R ((0 : M), v) * tensorMap R M N z = 0) :
    sliceLeft h z ∈ determinant R N := by
  intro v
  let S := TensorProduct.map (CliffordAlgebra.involute (Q := (0 : QuadraticForm R M))).toLinearMap
    (LinearMap.mulLeft R (ι R v))
  have h₁ : tensorMap R M N (S z) = 0 := by
    rw [← hz v]
    clear hz
    induction z with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]
    | tmul x y =>
      rw [tensorMap_tmul, ← mul_assoc, ι_mul_eq, involute_map, mul_assoc,
        ← LinearMap.inr_apply (R := R), ← map_apply_ι, ← map_mul]
      rfl
  have h₂ : ι R v * sliceLeft h z =
      sliceLeft (h ∘ₗ (CliffordAlgebra.involute (Q := (0 : QuadraticForm R M))).toLinearMap)
        (S z) := by
    clear h₁ hz
    induction z with
    | zero => simp
    | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, map_add]
    | tmul x y => simp [S]
  rw [h₂, bijective_tensorMap.1 (h₁.trans (map_zero _).symm), map_zero]

/-- The determinant of a sum is the tensor product of the determinants. -/
theorem bijective_determinantMul [Module.Finite R M] [Module.Projective R M] [Module.Finite R N]
    [Module.Projective R N] : Function.Bijective (determinantMul R M N) := by
  refine Module.Invertible.bijective_of_surjective fun w => ?_
  obtain ⟨z, hz⟩ := bijective_tensorMap.2 w.1
  obtain ⟨n, b, h, hb⟩ := exists_dualBasis (R := R) (M := N)
  obtain ⟨m, a, f, haf⟩ := exists_frame R M
  refine ⟨∑ t, a t ⊗ₜ ⟨sliceLeft (f t) z, sliceLeft_mem _ fun v => by rw [hz, w.2]⟩,
    Subtype.ext ?_⟩
  have h₁ (s) : slice (h s) z ∈ determinant R M := slice_mem _ fun v => by rw [hz, w.2]
  have h₂ : z = ∑ t, (a t).1 ⊗ₜ sliceLeft (f t) z := by
    have h₃ (t) : sliceLeft (f t) z = ∑ s, f t (slice (h s) z) • b s := by
      conv_lhs => rw [← sum_slice_tmul hb z, map_sum]
      exact Finset.sum_congr rfl fun s _ => sliceLeft_tmul _ _ _
    conv_lhs => rw [← sum_slice_tmul hb z]
    simp only [h₃, TensorProduct.tmul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h₄ : slice (h s) z = ∑ t, f t (slice (h s) z) • (a t).1 :=
      (congrArg Subtype.val (sum_apply_smul haf ⟨_, h₁ s⟩)).symm.trans (by simp)
    conv_lhs => rw [h₄, TensorProduct.sum_tmul]
    exact Finset.sum_congr rfl fun t _ => TensorProduct.smul_tmul _ _ _
  refine Eq.trans ?_ ((congrArg (tensorMap R M N) h₂).symm.trans hz)
  rw [map_sum, map_sum, AddSubmonoidClass.coe_finsetSum]
  rfl

end LanglandsStatement.RelativeDet
