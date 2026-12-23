/-
The exterior algebra of the defining representation: a rational representation whose primitive
vectors give the weights of the defining representation as differences.
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Canon.Lemmas.LinearAlgebraicGroup.TorusModule

/-!
# Primitive vectors in the exterior algebra

A subgroup `G` of `GL n ℂ` acts on the exterior algebra of `n → ℂ` by algebra maps, rationally,
and its Lie algebra acts by derivations.  For a set of weights of the defining representation
that contains, with a weight, all those of greater order, the product of the weight vectors is a
primitive vector.  Hence each such weight is a difference of weights of primitive vectors in
integrable modules.

## Main results

* `LinearAlgebraicGroup.isHighestWeight_sum_torusWeight`: the weights of those products.
-/

open scoped Matrix.Norms.L2Operator Topology TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

universe u

namespace LinearAlgebraicGroup

variable {n : Type u} [Fintype n] [DecidableEq n] {G T : Subgroup (GL n ℂ)}

/-- The linear form is the weight of a primitive vector in an integrable module. -/
def IsHighestWeight (H₀ : lieSubalgebra G T) (l : Module.Dual ℂ (lieSubalgebra G T)) : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℂ V) (_ : Module.Finite ℂ V)
    (σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V) (v : V),
    v ≠ 0 ∧ IsIntegrable σ ∧ IsTorusDiag T σ ∧ IsPrimitive σ H₀ l v

omit [DecidableEq n] in
/-- The exterior algebra of a finite-dimensional coordinate space is finite-dimensional. -/
theorem finite_exteriorAlgebra : Module.Finite ℂ (ExteriorAlgebra ℂ (n → ℂ)) :=
  let _ : LinearOrder n := LinearOrder.lift' _ (Fintype.equivFin n).injective
  Module.Finite.of_basis (Pi.basisFun ℂ n).ExteriorAlgebra

variable (G) in
/-- The defining representation. -/
def definingRep : Representation ℂ G (n → ℂ) where
  toFun g := Matrix.toLin' ((g : GL n ℂ) : Matrix n n ℂ)
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := by simp [Matrix.toLin'_mul, Module.End.mul_eq_comp]

variable (G) in
/-- The action on the exterior algebra by algebra maps. -/
def exteriorAction : Representation ℂ G (ExteriorAlgebra ℂ (n → ℂ)) where
  toFun g := (ExteriorAlgebra.map (Matrix.toLin' ((g : GL n ℂ) : Matrix n n ℂ))).toLinearMap
  map_one' := by
    rw [show Matrix.toLin' (((1 : G) : GL n ℂ) : Matrix n n ℂ) = LinearMap.id by simp,
      ExteriorAlgebra.map_id]
    rfl
  map_mul' g h := by
    rw [show Matrix.toLin' (((g * h : G) : GL n ℂ) : Matrix n n ℂ) =
        Matrix.toLin' ((g : GL n ℂ) : Matrix n n ℂ) ∘ₗ Matrix.toLin' ((h : GL n ℂ) : Matrix n n ℂ)
      by simp [Matrix.toLin'_mul], ← ExteriorAlgebra.map_comp_map]
    rfl

theorem exteriorAction_ι (g : G) (v : n → ℂ) :
    exteriorAction G g (ExteriorAlgebra.ι ℂ v) =
      ExteriorAlgebra.ι ℂ (definingRep G g v) :=
  ExteriorAlgebra.map_apply_ι _ _

theorem exteriorAction_mul (g : G) (x y : ExteriorAlgebra ℂ (n → ℂ)) :
    exteriorAction G g (x * y) = exteriorAction G g x * exteriorAction G g y :=
  map_mul (ExteriorAlgebra.map _) x y

/-- The action on the exterior algebra is rational. -/
theorem isRational_exteriorAction : IsRational G (exteriorAction G) := by
  classical
  have := finite_exteriorAlgebra (n := n)
  let b := Module.Free.chooseBasis ℂ (ExteriorAlgebra ℂ (n → ℂ))
  intro z
  induction z using ExteriorAlgebra.induction with
  | algebraMap r =>
    exact fun φ => ⟨fun _ => φ (algebraMap ℂ _ r), const_mem_regularFunctions ℂ _, fun g => by
      congr 1
      exact AlgHom.commutes _ r⟩
  | ι v =>
    intro φ
    refine ⟨∑ i, ∑ j, (v j * φ (ExteriorAlgebra.ι ℂ (Pi.single i (1 : ℂ) : n → ℂ))) •
      fun g : GL n ℂ => (g : Matrix n n ℂ) i j, sum_mem fun i _ => sum_mem fun j _ =>
        Subalgebra.smul_mem _ (entry_mem_regularFunctions ℂ i j) _, fun g => ?_⟩
    rw [exteriorAction_ι]
    conv_lhs => rw [pi_eq_sum_univ' (definingRep G g v)]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [definingRep, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.toLin'_apply, Matrix.mulVec,
      dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  | mul x y hx hy =>
    intro φ
    choose fx hfx hfx' using fun i => hx (b.coord i)
    choose fy hfy hfy' using fun i => hy (b.coord i)
    refine ⟨∑ i, ∑ j, φ (b i * b j) • (fx i * fy j), sum_mem fun i _ => sum_mem fun j _ =>
      Subalgebra.smul_mem _ (mul_mem (hfx i) (hfy j)) _, fun g => ?_⟩
    rw [exteriorAction_mul]
    conv_lhs => rw [← b.sum_repr (exteriorAction G g x), ← b.sum_repr (exteriorAction G g y)]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ← hfx' _ g, ← hfy' _ g,
      Module.Basis.coord_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  | add x y hx hy =>
    intro φ
    obtain ⟨f, hf, hf'⟩ := hx φ
    obtain ⟨f', hf₂, hf₂'⟩ := hy φ
    exact ⟨f + f', add_mem hf hf₂, fun g => by rw [map_add, map_add, hf', hf₂', Pi.add_apply]⟩

/-- The differential of the defining representation is the inclusion. -/
theorem isDifferential_definingRep :
    IsDifferential G (definingRep G) fun A => Matrix.toLin' (A : Matrix n n ℂ) := by
  intro A γ hγ v φ
  let L : Matrix n n ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun M => φ (Matrix.toLin' M v)
      map_add' := fun M N => by simp
      map_smul' := fun c M => by simp }
  have hexp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • (A : Matrix n n ℂ)))
      (A : Matrix n n ℂ) 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (A : Matrix n n ℂ) (0 : ℝ)
  have h := ((LinearMap.toContinuousLinearMap L).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hexp
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change φ (Matrix.toLin' ((γ t : GL n ℂ) : Matrix n n ℂ) v) = _
  rw [hγ t]
  rfl

/-- The Lie algebra acts on the exterior algebra by derivations that extend the defining action,
and the module is integrable. -/
theorem exists_exterior_derivation (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) :
    ∃ σ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ (ExteriorAlgebra ℂ (n → ℂ)),
      IsIntegrable σ ∧ (∀ A, σ A 1 = 0) ∧
      (∀ A v, σ A (ExteriorAlgebra.ι ℂ v) =
        ExteriorAlgebra.ι ℂ ((A : Matrix n n ℂ).mulVec v)) ∧
      ∀ A x y, σ A (x * y) = σ A x * y + x * σ A y := by
  have := finite_exteriorAlgebra (n := n)
  obtain ⟨σ, hσ⟩ := (isRational_exteriorAction (G := G)).exists_lieHom_isDifferential hG
  refine ⟨σ, ⟨_, isRational_exteriorAction, hσ⟩, fun A => ?_, fun A v => ?_, fun A x y => ?_⟩
  · have h := IsDifferential.apply_comp_eq hG (isDifferential_trivial G (V := ℂ)) hσ
      (Algebra.linearMap ℂ _) (fun g c => (AlgHom.commutes _ c).symm) A 1
    simpa using h.symm
  · exact (IsDifferential.apply_comp_eq hG isDifferential_definingRep hσ
      (ExteriorAlgebra.ι ℂ) (fun g w => (exteriorAction_ι g w).symm) A v).symm
  · have h := IsDifferential.apply_comp_eq hG (isDifferential_tprod G hσ hσ) hσ
      (LinearMap.mul' ℂ (ExteriorAlgebra ℂ (n → ℂ))) (fun g z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y => simp [exteriorAction_mul]
        | add z z' hz hz' => simp only [map_add, hz, hz']) A (x ⊗ₜ[ℂ] y)
    change LinearMap.mul' ℂ (ExteriorAlgebra ℂ (n → ℂ)) (σ A x ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] σ A y) =
      σ A (x * y) at h
    rw [map_add, LinearMap.mul'_apply, LinearMap.mul'_apply] at h
    exact h.symm

/-- A weight vector of the defining representation. -/
def torusVector (P : GL n ℂ) (a : n) : n → ℂ :=
  ((P⁻¹ : GL n ℂ) : Matrix n n ℂ).mulVec (Pi.single a 1)

/-- The coordinates in the basis of weight vectors. -/
def torusCoord (P : GL n ℂ) (a : n) : Module.Dual ℂ (n → ℂ) :=
  (LinearMap.proj a).comp (Matrix.toLin' (P : Matrix n n ℂ))

theorem torusCoord_torusVector (P : GL n ℂ) (a b : n) :
    torusCoord P a (torusVector P b) = if a = b then 1 else 0 := by
  change (P : Matrix n n ℂ).mulVec
    (((P⁻¹ : GL n ℂ) : Matrix n n ℂ).mulVec (Pi.single b 1)) a = _
  rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Pi.single_apply]

/-- A vector is the combination of the weight vectors by its coordinates. -/
theorem sum_torusCoord_smul (P : GL n ℂ) (v : n → ℂ) :
    ∑ a, torusCoord P a v • torusVector P a = v := by
  simp only [torusVector, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  rw [show ∑ a, torusCoord P a v • (Pi.single a (1 : ℂ) : n → ℂ) = (P : Matrix n n ℂ).mulVec v from
    (pi_eq_sum_univ' ((P : Matrix n n ℂ).mulVec v)).symm, Matrix.mulVec_mulVec]
  simp

/-- The image of a weight vector in the entries of the conjugate matrix. -/
theorem mulVec_torusVector (P : GL n ℂ) (M : Matrix n n ℂ) (b : n) :
    M.mulVec (torusVector P b) = ∑ d,
      ((P : Matrix n n ℂ) * M * ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) d b • torusVector P d := by
  conv_lhs => rw [← sum_torusCoord_smul P (M.mulVec (torusVector P b))]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  change (P : Matrix n n ℂ).mulVec (M.mulVec
    (((P⁻¹ : GL n ℂ) : Matrix n n ℂ).mulVec (Pi.single b 1))) d = _
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
  rfl

/-- The products of the weight vectors of a set that is closed upwards are primitive. -/
theorem isHighestWeight_sum_torusWeight {P : GL n ℂ}
    (hP : ∀ t ∈ T, ((P * t * P⁻¹ : GL n ℂ) : Matrix n n ℂ).IsDiag)
    (hT : IsClosed[zariskiTopology n ℂ] (T : Set (GL n ℂ)))
    (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) (H₀ : lieSubalgebra G T)
    (s : Finset n) (hs : ∀ b ∈ s, ∀ d, (torusWeight G T P b H₀).re < (torusWeight G T P d H₀).re →
      d ∈ s) :
    IsHighestWeight H₀ (∑ a ∈ s, torusWeight G T P a) := by
  classical
  have := finite_exteriorAlgebra (n := n)
  obtain ⟨σ, hσint, hone, hι, hmul⟩ := exists_exterior_derivation hG
  let c := fun a => ExteriorAlgebra.ι ℂ (torusVector P a)
  have hc : ∀ a, c a ∈ torusEigen T σ (torusWeight G T P a) := fun a => mem_torusEigen.2 fun x => by
    rw [hι, mulVec_torusVector P, conj_coe_eq_diagonal hP hT x, map_sum,
      Finset.sum_eq_single a (fun d _ hd => by simp [Matrix.diagonal_apply_ne _ hd])
        (fun h => absurd (Finset.mem_univ a) h)]
    simp [c]
  have hprod : ∀ {l m : Module.Dual ℂ (lieSubalgebra G T)} {x y},
      x ∈ torusEigen T σ l → y ∈ torusEigen T σ m → x * y ∈ torusEigen T σ (l + m) :=
    fun hx hy => mem_torusEigen.2 fun z => by
      rw [hmul, mem_torusEigen.1 hx z, mem_torusEigen.1 hy z, smul_mul_assoc, mul_smul_comm,
        LinearMap.add_apply, add_smul]
  have hone' : (1 : ExteriorAlgebra ℂ (n → ℂ)) ∈ torusEigen T σ 0 :=
    mem_torusEigen.2 fun x => by simp [hone]
  have hdiag : IsTorusDiag T σ := by
    refine eq_top_iff.2 fun z hz₀ => ?_
    clear hz₀
    induction z using ExteriorAlgebra.induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.mem_iSup_of_mem 0 hone')
    | ι v =>
      rw [← sum_torusCoord_smul P v, map_sum]
      exact sum_mem fun a _ => by
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (hc a))
    | mul x y hx hy =>
      induction hx using Submodule.iSup_induction' with
      | zero => rw [zero_mul]; exact zero_mem _
      | add x x' _ _ h h' => rw [add_mul]; exact add_mem h h'
      | mem l x hx =>
        induction hy using Submodule.iSup_induction' with
        | zero => rw [mul_zero]; exact zero_mem _
        | add y y' _ _ h h' => rw [mul_add]; exact add_mem h h'
        | mem m y hy => exact Submodule.mem_iSup_of_mem _ (hprod hx hy)
    | add x y hx hy => exact add_mem hx hy
  suffices h : ∃ v, v ≠ 0 ∧ v ∈ torusEigen T σ (∑ a ∈ s, torusWeight G T P a) ∧
      (∀ b ∈ s, c b * v = 0) ∧
      (∀ b, b ∉ s → CliffordAlgebra.contractLeft (torusCoord P b) v = 0) ∧
      ∀ A β, A ∈ torusEigen T (adAction G) β → 0 < (β H₀).re → σ A v = 0 by
    obtain ⟨v, h0, hw, -, -, hk⟩ := h
    exact ⟨_, _, _, this, σ, v, h0, hσint, hdiag, hw, hk⟩
  induction s using Finset.induction_on_min_value (fun a => (torusWeight G T P a H₀).re) with
  | empty =>
    exact ⟨1, one_ne_zero, by simpa using hone', by simp,
      fun b _ => CliffordAlgebra.contractLeft_one _ _, fun A _ _ _ => hone A⟩
  | insert a s ha hmin ih =>
    obtain ⟨v, hv0, hvw, hvs, hvn, hvk⟩ := ih fun b hb d hd =>
      Finset.mem_of_mem_insert_of_ne (hs b (Finset.mem_insert_of_mem hb) d hd) fun e =>
        absurd (hmin b hb) (not_le.2 (e ▸ hd))
    have hcon : ∀ b, b ∉ s → CliffordAlgebra.contractLeft (torusCoord P b) (c a * v) =
        (if b = a then 1 else 0 : ℂ) • v := fun b hb => by
      refine (CliffordAlgebra.contractLeft_ι_mul _ _ _).trans ?_
      rw [hvn b hb, mul_zero, sub_zero, torusCoord_torusVector]
    have hanti : ∀ b d, c b * c d = -(c d * c b) := fun b d =>
      eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
    refine ⟨c a * v, fun h => hv0 ?_, ?_, fun b hb => ?_, fun b hb => ?_, fun A β hA hβ => ?_⟩
    · have h' := hcon a ha
      rw [h, map_zero, if_pos rfl, one_smul] at h'
      exact h'.symm
    · rw [Finset.sum_insert ha]
      exact hprod (hc a) hvw
    · rcases Finset.mem_insert.1 hb with rfl | hb
      · rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
      · rw [← mul_assoc, hanti, neg_mul, mul_assoc, hvs b hb, mul_zero, neg_zero]
    · rw [Finset.mem_insert, not_or] at hb
      rw [hcon b hb.2, if_neg hb.1, zero_smul]
    · rw [hmul, hvk A β hA hβ, mul_zero, add_zero, hι, mulVec_torusVector P, map_sum,
        Finset.sum_mul]
      refine Finset.sum_eq_zero fun d _ => ?_
      rw [map_smul, smul_mul_assoc]
      by_cases hd : ((P : Matrix n n ℂ) * (A : Matrix n n ℂ) *
          ((P⁻¹ : GL n ℂ) : Matrix n n ℂ)) d a = 0
      · rw [hd, zero_smul]
      · have e := sub_eq_of_entry_ne_zero hP hT hA hd
        rw [← e, LinearMap.sub_apply, Complex.sub_re, sub_pos] at hβ
        have hds : d ∈ s := Finset.mem_of_mem_insert_of_ne
          (hs a (Finset.mem_insert_self a s) d hβ) fun e => by subst e; exact lt_irrefl _ hβ
        rw [hvs d hds, smul_zero]

end LinearAlgebraicGroup

end
