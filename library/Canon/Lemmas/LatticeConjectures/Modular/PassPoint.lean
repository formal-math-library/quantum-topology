import Canon.Lemmas.LatticeConjectures.Modular.Planar
import Canon.Lemmas.LatticeConjectures.Modular.PointCrossing
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.TowerTransport

/-!
# A passage is the exchange of two points

When the moving end of a curve passes the waiting one, the point of the waiting end and the point
that the moving end leaves on the edge change their places. Read from the side on which the
waiting point is in front, and weighted by the ratios of the gaps at bent junctions, the entry of
the passage is the coefficient of the exchange of the two points between chains of junctions, or
its conjugate where the waiting point is an entry.

## Main definitions

* `LatticeConjectures.Modular.Junction.raw`: a junction of a point as a plain junction.
* `LatticeConjectures.Modular.passStep`: a weighted passage on the waiting junction.

## Main results

* `LatticeConjectures.Modular.passStep_raw`: it is the coefficient of the exchange.
* `LatticeConjectures.Modular.exists_of_passStep_ne_zero`: it needs junctions that fit.
-/

open CategoryTheory MonoidalCategory FusionTheory
open Autonomous (crossMap)

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A junction of a point forgets its direction: the label of the string, then the gaps in the
order of its splitting. -/
def Junction.raw (J : Junction T) : Σ a b c, T.V a b c :=
  ⟨J.1.1, bif J.1.2 then J.2.2.1 else J.2.1, bif J.1.2 then J.2.1 else J.2.2.1, J.2.2.2⟩

/-- The plain junction determines the gaps and the splitting. -/
theorem Junction.raw_injective (p : M × Bool) :
    Function.Injective fun t : Σ g h, Step T p g h => Junction.raw ⟨p, t.1, t.2.1, t.2.2⟩ := by
  obtain ⟨s, o⟩ := p
  rintro ⟨g, h, φ⟩ ⟨g', h', φ'⟩ e
  cases o <;> simp only [Junction.raw, cond_true, cond_false] at e <;> cases e <;> rfl

/-- The ratio of the gaps at a bent junction, one where the point is an exit. -/
noncomputable def bendRatio (p : M × Bool) (j : Σ a b c, T.V a b c) : ℂ :=
  bif p.2 then 1 else (√(T.qdim j.2.1 / T.qdim j.2.2.1) : ℝ)

/-- The conjugation for an entry, the identity for an exit. -/
noncomputable def orientHom (p : M × Bool) : ℂ →+* ℂ :=
  bif p.2 then RingHom.id ℂ else starRingEnd ℂ

/-- The passage of the waiting point `x` by the point `a`, whose junctions are `front` at the end
where `x` comes first and `back` at the other, on the junction of `x` and weighted by the bends. -/
noncomputable def passStep (B : T.Braiding) (x a : M × Bool) (o : Bool)
    (front back : Σ a b c, T.V a b c) : Matrix (Σ a b c, T.V a b c) (Σ a b c, T.V a b c) ℂ :=
  let dep := bif x.2 == a.2 then back else front
  let arr := bif x.2 == a.2 then front else back
  Matrix.of fun w' w => passMatrix T B x.1 (!a.2) o (dep, w') (arr, w) *
    (bendRatio a arr / bendRatio a dep * (bendRatio x w / bendRatio x w'))

variable {B : T.Braiding}

/-- The entry of a passage along the branching. -/
theorem passMatrix_forward (o : Bool) {s U X W X' : M} (ψ : T.V s X U) (ψ₀ : T.V s X W)
    (ψ' : T.V s W X') (ψ₀' : T.V s U X') :
    passMatrix T B s false o (⟨s, W, X', ψ'⟩, ⟨s, U, X', ψ₀'⟩) (⟨s, X, U, ψ⟩, ⟨s, X, W, ψ₀⟩) =
      passCoeff B o ψ ψ₀ ψ' ψ₀' := by
  unfold passMatrix
  rw [Matrix.sum_apply, Fintype.sum_eq_single U, Matrix.sum_apply, Fintype.sum_eq_single X,
    Matrix.sum_apply, Fintype.sum_eq_single W, Matrix.sum_apply, Fintype.sum_eq_single X',
    Matrix.sum_apply, Fintype.sum_eq_single ψ, Matrix.sum_apply, Fintype.sum_eq_single ψ₀,
    Matrix.sum_apply, Fintype.sum_eq_single ψ', Matrix.sum_apply, Fintype.sum_eq_single ψ₀']
  · cases o <;> simp [passCoeff, crossingCoeff]
  all_goals
    intro i hi
    repeat (rw [Matrix.sum_apply]; refine Finset.sum_eq_zero fun _ _ => ?_)
    simp [hi]

/-- The entry of a passage against the branching. -/
theorem passMatrix_backward (o : Bool) {s U X W X' : M} (ψ : T.V s X U) (ψ₀ : T.V s X W)
    (ψ' : T.V s W X') (ψ₀' : T.V s U X') :
    passMatrix T B s true o (⟨s, X, U, ψ⟩, ⟨s, X, W, ψ₀⟩) (⟨s, W, X', ψ'⟩, ⟨s, U, X', ψ₀'⟩) =
      ((T.qdim X * T.qdim X' / (T.qdim U * T.qdim W) : ℝ) : ℂ) *
        star (passCoeff B o ψ ψ₀ ψ' ψ₀') := by
  unfold passMatrix
  rw [Matrix.sum_apply, Fintype.sum_eq_single U, Matrix.sum_apply, Fintype.sum_eq_single X,
    Matrix.sum_apply, Fintype.sum_eq_single W, Matrix.sum_apply, Fintype.sum_eq_single X',
    Matrix.sum_apply, Fintype.sum_eq_single ψ, Matrix.sum_apply, Fintype.sum_eq_single ψ₀,
    Matrix.sum_apply, Fintype.sum_eq_single ψ', Matrix.sum_apply, Fintype.sum_eq_single ψ₀']
  · cases o <;> simp [passCoeff, crossingCoeff]
  all_goals
    intro i hi
    repeat (rw [Matrix.sum_apply]; refine Finset.sum_eq_zero fun _ _ => ?_)
    simp [hi]

/-- A non-zero passage has the junctions of one of its blocks. -/
theorem exists_of_passMatrix_ne_zero {s : M} {down o : Bool}
    {z z' : (Σ a b c, T.V a b c) × (Σ a b c, T.V a b c)}
    (h : passMatrix T B s down o z' z ≠ 0) :
    ∃ (U X W X' : M) (ψ : T.V s X U) (ψ₀ : T.V s X W) (ψ' : T.V s W X') (ψ₀' : T.V s U X'),
      z' = (bif down then (⟨s, X, U, ψ⟩, ⟨s, X, W, ψ₀⟩)
        else (⟨s, W, X', ψ'⟩, ⟨s, U, X', ψ₀'⟩)) ∧
      z = bif down then (⟨s, W, X', ψ'⟩, ⟨s, U, X', ψ₀'⟩)
        else (⟨s, X, U, ψ⟩, ⟨s, X, W, ψ₀⟩) := by
  unfold passMatrix at h
  rw [Matrix.sum_apply] at h
  obtain ⟨U, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨X, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨W, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨X', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨ψ, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨ψ₀, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨ψ', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at h
  obtain ⟨ψ₀', -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨U, X, W, X', ψ, ψ₀, ψ', ψ₀', ?_⟩
  cases down <;> simp only [Bool.false_eq_true, if_false, if_true, Matrix.single_apply] at h <;>
    exact ⟨(ite_ne_right_iff.1 h).1.1.symm, (ite_ne_right_iff.1 h).1.2.symm⟩

variable (B)

/-- The adjoint of an exchange is the exchange back. -/
theorem adjointHom_crossMap (o : Bool) (X Y : T.Obj) :
    letI := B.braidedCategory
    adjointHom (crossMap o X Y) = crossMap (!o) Y X := by
  cases o
  exacts [adjointHom_braiding_inv B Y X, adjointHom_braiding_hom B X Y]

/-- The scalar of a multiple of the identity. -/
theorem scalarOf_smul_id (r : ℂ) (a : M) : scalarOf (r • 𝟙 (simpleObj T a)) = r := by
  rw [scalarOf_smul, scalarOf_eq_apply]
  exact (congrArg (r * ·) (Matrix.one_apply_eq _)).trans (mul_one r)

/-- **A passage is an exchange.** -/
theorem passStep_raw (o : Bool) {x a : M × Bool} (ha : a.1 = x.1) {g k j h : M}
    (φ : Step T x g k) (χ : Step T a k h) (χ' : Step T a g j) (φ' : Step T x j h) :
    letI := B.braidedCategory
    passStep B x a o (Junction.raw ⟨a, k, h, χ⟩) (Junction.raw ⟨a, g, j, χ'⟩)
        (Junction.raw ⟨x, g, k, φ⟩) (Junction.raw ⟨x, j, h, φ'⟩) =
      orientHom x (scalarOf (stepVec φ ≫ pointObj T x ◁ stepVec χ ≫ (α_ _ _ _).inv ≫
        crossMap o (pointObj T x) (pointObj T a) ▷ simpleObj T h ≫ (α_ _ _ _).hom ≫
          adjointHom (stepVec χ' ≫ pointObj T a ◁ stepVec φ'))) := by
  let _ := B.braidedCategory
  obtain ⟨s, ox⟩ := x
  obtain ⟨t, oa⟩ := a
  obtain rfl : t = s := ha
  have hg := T.qdim_pos g
  have hk := T.qdim_pos k
  have hj := T.qdim_pos j
  have hh := T.qdim_pos h
  -- the exchange read from the other end
  have hflip : ∀ {x a : M × Bool} {g k j h : M} (φ : Step T x g k) (χ : Step T a k h)
      (χ' : Step T a g j) (φ' : Step T x j h),
      scalarOf (stepVec φ ≫ pointObj T x ◁ stepVec χ ≫ (α_ _ _ _).inv ≫
        crossMap o (pointObj T x) (pointObj T a) ▷ simpleObj T h ≫ (α_ _ _ _).hom ≫
          adjointHom (stepVec χ' ≫ pointObj T a ◁ stepVec φ')) =
      star (scalarOf (stepVec χ' ≫ pointObj T a ◁ stepVec φ' ≫ (α_ _ _ _).inv ≫
        crossMap (!o) (pointObj T a) (pointObj T x) ▷ simpleObj T h ≫ (α_ _ _ _).hom ≫
          adjointHom (stepVec φ ≫ pointObj T x ◁ stepVec χ))) := fun φ χ χ' φ' => by
    rw [← scalarOf_adjointHom]
    simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
      adjointHom_adjointHom, adjointHom_associator_hom, adjointHom_associator_inv,
      adjointHom_crossMap, Bool.not_not, Category.assoc]
  cases ox <;> cases oa
  · -- two entries
    rw [hflip φ χ χ' φ']
    refine Eq.trans ?_ (congrArg (fun m => orientHom (t, false) (star m))
      ((congrArg scalarOf (crossing_entry_entry B o χ' φ χ φ')).trans (scalarOf_smul_id _ _)).symm)
    simp only [orientHom, cond_false, starRingEnd_apply, star_star]
    change passMatrix T B t true o (⟨t, g, j, χ'⟩, ⟨t, g, k, φ⟩) (⟨t, k, h, χ⟩, ⟨t, j, h, φ'⟩) *
      ((√(T.qdim k / T.qdim h) : ℝ) / (√(T.qdim g / T.qdim j) : ℝ) *
        ((√(T.qdim j / T.qdim h) : ℝ) / (√(T.qdim g / T.qdim k) : ℝ))) = _
    refine (congrArg (· * _) (passMatrix_backward o χ' φ χ φ')).trans ?_
    change ((T.qdim g * T.qdim h / (T.qdim j * T.qdim k) : ℝ) : ℂ) *
      star (passCoeff B o χ' φ χ φ') * _ = _
    have key : T.qdim g * T.qdim h / (T.qdim j * T.qdim k) *
        (√(T.qdim k / T.qdim h) / √(T.qdim g / T.qdim j) *
          (√(T.qdim j / T.qdim h) / √(T.qdim g / T.qdim k))) = 1 := by
      simp only [Real.sqrt_div hg.le, Real.sqrt_div hk.le, Real.sqrt_div hj.le]
      field_simp
      simp only [Real.sq_sqrt hg.le, Real.sq_sqrt hh.le, Real.sq_sqrt hk.le, Real.sq_sqrt hj.le]
      ring
    have key' := congrArg ((↑) : ℝ → ℂ) key
    push_cast at key' ⊢
    linear_combination star (passCoeff B o χ' φ χ φ') * key'
  · -- an entry past an exit
    rw [hflip φ χ χ' φ']
    refine Eq.trans ?_ (congrArg (fun m => orientHom (t, false) (star m))
      ((congrArg scalarOf (crossing_exit_entry B o χ' φ' χ φ)).trans (scalarOf_smul_id _ _)).symm)
    simp only [passStep, orientHom, bendRatio, Junction.raw, Bool.false_beq, Matrix.of_apply,
      cond_true, cond_false, Bool.not_true, starRingEnd_apply, star_star]
    refine (congrArg (· * _) (passMatrix_forward o χ' φ' χ φ)).trans ?_
    have key : √(T.qdim j / T.qdim h) / √(T.qdim g / T.qdim k) =
        √(T.qdim j / T.qdim h) * √(T.qdim k / T.qdim g) := by
      simp only [Real.sqrt_div hg.le, Real.sqrt_div hk.le]
      field_simp
    have key' := congrArg ((↑) : ℝ → ℂ) key
    push_cast at key' ⊢
    linear_combination passCoeff B o χ' φ' χ φ * key'
  · -- an exit past an entry
    have e := crossing_exit_entry B (!o) φ χ φ' χ'
    rw [Bool.not_not] at e
    refine Eq.trans ?_ (congrArg (orientHom (t, true))
      ((congrArg scalarOf e).trans (scalarOf_smul_id _ _)).symm)
    erw [passCoeff_not]
    simp only [orientHom, cond_true, RingHom.id_apply]
    change passMatrix T B t true o (⟨t, k, h, χ⟩, ⟨t, k, g, φ⟩) (⟨t, g, j, χ'⟩, ⟨t, h, j, φ'⟩) *
      ((√(T.qdim g / T.qdim j) : ℝ) / (√(T.qdim k / T.qdim h) : ℝ) * (1 / 1)) = _
    refine (congrArg (· * _) (passMatrix_backward o χ φ χ' φ')).trans ?_
    rw [div_one, mul_one]
    change ((T.qdim k * T.qdim j / (T.qdim h * T.qdim g) : ℝ) : ℂ) *
      star (passCoeff B o χ φ χ' φ') * _ =
        (√(T.qdim k / T.qdim h) : ℝ) * (√(T.qdim j / T.qdim g) : ℝ) *
          star (passCoeff B o χ φ χ' φ')
    have key : T.qdim k * T.qdim j / (T.qdim h * T.qdim g) *
        (√(T.qdim g / T.qdim j) / √(T.qdim k / T.qdim h)) =
          √(T.qdim k / T.qdim h) * √(T.qdim j / T.qdim g) := by
      simp only [Real.sqrt_div hg.le, Real.sqrt_div hk.le, Real.sqrt_div hj.le]
      field_simp
      simp only [Real.sq_sqrt hg.le, Real.sq_sqrt hh.le, Real.sq_sqrt hk.le, Real.sq_sqrt hj.le]
      ring
    have key' := congrArg ((↑) : ℝ → ℂ) key
    push_cast at key' ⊢
    linear_combination star (passCoeff B o χ φ χ' φ') * key'
  · -- two exits
    refine Eq.trans ?_ (congrArg (orientHom (t, true))
      ((congrArg scalarOf (crossing_exit_exit B o χ φ' χ' φ)).trans (scalarOf_smul_id _ _)).symm)
    simp only [passStep, orientHom, bendRatio, Junction.raw, beq_self_eq_true, cond_true,
      Matrix.of_apply, Bool.not_true, RingHom.id_apply, div_self, mul_one, one_ne_zero, ne_eq,
      not_false_eq_true]
    exact passMatrix_forward o χ φ' χ' φ

/-- A non-zero passage has fitting junctions at both ends. -/
theorem exists_of_passStep_ne_zero {x a : M × Bool} (ha : a.1 = x.1) {o : Bool}
    {front back w' w : Σ a b c, T.V a b c} (hne : passStep B x a o front back w' w ≠ 0) :
    ∃ (g k j h : M) (φ : Step T x g k) (χ : Step T a k h) (χ' : Step T a g j)
      (φ' : Step T x j h), front = Junction.raw ⟨a, k, h, χ⟩ ∧
      back = Junction.raw ⟨a, g, j, χ'⟩ ∧ w' = Junction.raw ⟨x, g, k, φ⟩ ∧
      w = Junction.raw ⟨x, j, h, φ'⟩ := by
  obtain ⟨s, ox⟩ := x
  obtain ⟨t, oa⟩ := a
  obtain rfl : t = s := ha
  obtain ⟨U, X, W, X', ψ, ψ₀, ψ', ψ₀', e₁, e₂⟩ :=
    exists_of_passMatrix_ne_zero (left_ne_zero_of_mul hne)
  cases ox <;> cases oa <;>
    simp only [Bool.not_true, Bool.not_false, cond_true, cond_false, Prod.mk.injEq,
      Bool.true_beq, Bool.false_beq, beq_self_eq_true] at e₁ e₂ <;>
    obtain ⟨rfl, rfl⟩ := e₁ <;> obtain ⟨rfl, rfl⟩ := e₂
  exacts [⟨X, W, U, X', ψ₀, ψ', ψ, ψ₀', rfl, rfl, rfl, rfl⟩,
    ⟨U, X', X, W, ψ₀', ψ', ψ, ψ₀, rfl, rfl, rfl, rfl⟩,
    ⟨W, X, X', U, ψ₀, ψ, ψ', ψ₀', rfl, rfl, rfl, rfl⟩,
    ⟨X', U, W, X, ψ₀', ψ, ψ', ψ₀, rfl, rfl, rfl, rfl⟩]

end LatticeConjectures.Modular
