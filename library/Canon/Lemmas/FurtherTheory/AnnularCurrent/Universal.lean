/-
The universal property of the dg exterior current superalgebra of sl2.
-/
import Canon.Khovanov.CurrentAlgebraAction
import Canon.Lemmas.Khovanov.CurrentHomologyAction

/-!
# The presentation of `sl₂(∧)_dg`

Seven elements `e`, `f`, `h`, `v`, `w`, `d`, `D` of a complex Lie superalgebra with the relations
of `FurtherTheory.AnnularCurrent.IsDgGenerators` are the images of the generators of
`FurtherTheory.AnnularCurrent.slTwoWedgeDg`
under one and only one homomorphism (`FurtherTheory.AnnularCurrent.existsUnique_dgHom`). These
generators have the relations themselves (`FurtherTheory.AnnularCurrent.isDgGenerators_dgGen`).
-/

namespace FurtherTheory.AnnularCurrent

open KhovanovB

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The element `a e + b f + c h` of `sl₂(ℂ)`. -/
def slOf (a b c : ℂ) : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
  ⟨!![c, a; b, -c], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩

/-- Seven elements of a Lie superalgebra with the parities and relations of the generators `e`,
`f`, `h`, `v₂`, `v₋₂`, `d`, `D` of `sl₂(∧)_dg`. -/
structure IsDgGenerators (L : LieSuperalgebraB ℂ M) (e f h v w d D : M) : Prop where
  e_mem : e ∈ L.part 0
  f_mem : f ∈ L.part 0
  h_mem : h ∈ L.part 0
  v_mem : v ∈ L.part 1
  w_mem : w ∈ L.part 1
  d_mem : d ∈ L.part 1
  D_mem : D ∈ L.part 1
  e_f : L.bracket e f = h
  h_e : L.bracket h e = (2 : ℂ) • e
  h_f : L.bracket h f = (-2 : ℂ) • f
  e_v : L.bracket e v = 0
  e_w : L.bracket e w = -L.bracket f v
  f_w : L.bracket f w = 0
  h_v : L.bracket h v = (2 : ℂ) • v
  h_w : L.bracket h w = (-2 : ℂ) • w
  d_e : L.bracket d e = 0
  d_f : L.bracket d f = 0
  d_h : L.bracket d h = 0
  d_v : L.bracket d v = 0
  d_w : L.bracket d w = 0
  D_e : L.bracket D e = 0
  D_f : L.bracket D f = 0
  D_h : L.bracket D h = 0
  D_v : L.bracket D v = 0
  D_w : L.bracket D w = 0
  d_d : L.bracket d d = 0
  D_D : L.bracket D D = 0
  v_v : L.bracket v v = 0
  w_w : L.bracket w w = 0
  v_w : L.bracket v w + L.bracket d D = 0

variable (L : LieSuperalgebraB ℂ M)

/-- An even element brackets the other way round with a sign. -/
theorem skew_even {i : ZMod 2} {x y : M} (hx : x ∈ L.part 0) (hy : y ∈ L.part i) :
    L.bracket y x = -L.bracket x y := by
  have := L.bracket_skew i 0 y x hy hx
  simpa using this

/-- Two odd elements bracket symmetrically. -/
theorem symm_odd {x y : M} (hx : x ∈ L.part 1) (hy : y ∈ L.part 1) :
    L.bracket y x = L.bracket x y := by
  have := L.bracket_skew 1 1 y x hy hx
  simpa [show ((1 : ZMod 2).val : ℕ) = 1 from rfl] using this

/-- An even element brackets with itself to zero. -/
theorem self_even {x : M} (hx : x ∈ L.part 0) : L.bracket x x = 0 := by
  have h : (2 : ℂ) • L.bracket x x = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.2 (skew_even L hx hx)
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- The super Jacobi identity as the rule that `[x, -]` is a derivation. -/
theorem leibniz {i j k : ZMod 2} {x y z : M} (hx : x ∈ L.part i) (hy : y ∈ L.part j)
    (hz : z ∈ L.part k) :
    L.bracket x (L.bracket y z) = L.bracket (L.bracket x y) z +
      (-1 : ℂ) ^ (i.val * j.val) • L.bracket y (L.bracket x z) := by
  have h := L.jacobi i j k x y z hx hy hz
  rw [L.bracket_skew k (i + j) z _ hz (L.bracket_mem i j x y hx hy),
    L.bracket_skew k i z x hz hx] at h
  revert h
  rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i with rfl | rfl <;>
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) j with rfl | rfl <;>
    rcases (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) k with rfl | rfl <;>
    simp [show ((1 : ZMod 2).val : ℕ) = 1 from rfl, (by decide : (1 : ZMod 2) + 1 = 0)] <;>
    intro h <;>
    first
    | linear_combination (norm := module) h
    | linear_combination (norm := module) -h

/-- `[x, -]` is a derivation for an even `x`. -/
theorem leibniz_even {j k : ZMod 2} {x y z : M} (hx : x ∈ L.part 0) (hy : y ∈ L.part j)
    (hz : z ∈ L.part k) :
    L.bracket x (L.bracket y z) = L.bracket (L.bracket x y) z + L.bracket y (L.bracket x z) := by
  simpa using leibniz L hx hy hz

/-- `[x, -]` is an odd derivation for an odd `x`, at an odd element. -/
theorem leibniz_odd {k : ZMod 2} {x y z : M} (hx : x ∈ L.part 1) (hy : y ∈ L.part 1)
    (hz : z ∈ L.part k) :
    L.bracket x (L.bracket y z) = L.bracket (L.bracket x y) z - L.bracket y (L.bracket x z) := by
  simpa [show ((1 : ZMod 2).val : ℕ) = 1 from rfl, sub_eq_add_neg] using leibniz L hx hy hz

namespace IsDgGenerators

variable {L} {e f h v w d D : M} (r : IsDgGenerators L e f h v w d D)
include r

/-- `[e, w]` is odd. -/
theorem u_mem : L.bracket e w ∈ L.part 1 := by
  simpa using L.bracket_mem 0 1 e w r.e_mem r.w_mem

/-- `[v, w]` is even. -/
theorem x_mem : L.bracket v w ∈ L.part 0 := by
  simpa [(by decide : (1 : ZMod 2) + 1 = 0)] using L.bracket_mem 1 1 v w r.v_mem r.w_mem

/-- `[e, [e, w]] = -2 v`. -/
theorem e_u : L.bracket e (L.bracket e w) = (-2 : ℂ) • v := by
  have h1 := leibniz_even L r.e_mem r.f_mem r.v_mem
  rw [r.e_f, r.e_v, r.h_v, map_zero] at h1
  conv_lhs => rw [r.e_w, map_neg, h1]
  module

/-- `[f, [e, w]] = 2 w`. -/
theorem f_u : L.bracket f (L.bracket e w) = (2 : ℂ) • w := by
  rw [leibniz_even L r.f_mem r.e_mem r.w_mem, r.f_w, map_zero, add_zero,
    skew_even L r.e_mem r.f_mem, r.e_f, map_neg, LinearMap.neg_apply, r.h_w]
  module

/-- `[h, [e, w]] = 0`. -/
theorem h_u : L.bracket h (L.bracket e w) = 0 := by
  rw [leibniz_even L r.h_mem r.e_mem r.w_mem, r.h_e, r.h_w]
  simp only [map_smul, LinearMap.smul_apply]
  module

/-- `d` and `D` commute with `[e, w]`. -/
theorem dD_u : L.bracket d (L.bracket e w) = 0 ∧ L.bracket D (L.bracket e w) = 0 := by
  constructor
  · rw [leibniz L r.d_mem r.e_mem r.w_mem, r.d_e, r.d_w]
    simp
  · rw [leibniz L r.D_mem r.e_mem r.w_mem, r.D_e, r.D_w]
    simp

/-- An element that commutes with `d` and `D` commutes with `[v, w]`. -/
theorem y_x {i : ZMod 2} {y : M} (hy : y ∈ L.part i) (hd : L.bracket d y = 0)
    (hD : L.bracket D y = 0) : L.bracket y (L.bracket v w) = 0 := by
  have hd' := L.bracket_skew i 1 y d hy r.d_mem
  have hD' := L.bracket_skew i 1 y D hy r.D_mem
  rw [hd, smul_zero, neg_zero] at hd'
  rw [hD, smul_zero, neg_zero] at hD'
  rw [eq_neg_of_add_eq_zero_left r.v_w, map_neg, leibniz L hy r.d_mem r.D_mem, hd', hD']
  simp

/-- `d` and `D` commute with `[v, w]`. -/
theorem dD_x : L.bracket d (L.bracket v w) = 0 ∧ L.bracket D (L.bracket v w) = 0 := by
  constructor
  · rw [leibniz_odd L r.d_mem r.v_mem r.w_mem, r.d_v, r.d_w]
    simp
  · rw [leibniz_odd L r.D_mem r.v_mem r.w_mem, r.D_v, r.D_w]
    simp

/-- `[v, w]` is central among the nine elements. -/
theorem x_central : L.bracket e (L.bracket v w) = 0 ∧ L.bracket f (L.bracket v w) = 0 ∧
    L.bracket h (L.bracket v w) = 0 ∧ L.bracket v (L.bracket v w) = 0 ∧
      L.bracket w (L.bracket v w) = 0 ∧ L.bracket (L.bracket e w) (L.bracket v w) = 0 ∧
        L.bracket (L.bracket v w) (L.bracket v w) = 0 :=
  ⟨r.y_x r.e_mem r.d_e r.D_e, r.y_x r.f_mem r.d_f r.D_f, r.y_x r.h_mem r.d_h r.D_h,
    r.y_x r.v_mem r.d_v r.D_v, r.y_x r.w_mem r.d_w r.D_w, r.y_x r.u_mem r.dD_u.1 r.dD_u.2,
    r.y_x r.x_mem r.dD_x.1 r.dD_x.2⟩

/-- The brackets among the odd elements `v`, `w`, `[e, w]`. -/
theorem odd_u : L.bracket v (L.bracket e w) = 0 ∧ L.bracket w (L.bracket e w) = 0 ∧
    L.bracket (L.bracket e w) (L.bracket e w) = (2 : ℂ) • L.bracket v w := by
  have hwu : L.bracket w (L.bracket e w) = 0 := by
    have h1 := leibniz L r.w_mem r.e_mem r.w_mem
    rw [r.w_w, skew_even L r.e_mem r.w_mem, map_zero, smul_zero, add_zero, map_neg,
      LinearMap.neg_apply, symm_odd L r.w_mem r.u_mem] at h1
    have : (2 : ℂ) • L.bracket w (L.bracket e w) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.2 h1
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  refine ⟨?_, hwu, ?_⟩
  · rw [leibniz L r.v_mem r.e_mem r.w_mem, skew_even L r.e_mem r.v_mem, r.e_v, r.x_central.1]
    simp
  · rw [leibniz L r.u_mem r.e_mem r.w_mem, skew_even L r.e_mem r.u_mem, r.e_u,
      symm_odd L r.w_mem r.u_mem, hwu]
    simp

end IsDgGenerators

/-- The linear map `a ↦ a₀₀ u + a₀₁ v + a₁₀ w` on `sl₂(ℂ)`. -/
def combine (u v w : M) : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) →ₗ[ℂ] M :=
  (slEntry 0 0).smulRight u + (slEntry 0 1).smulRight v + (slEntry 1 0).smulRight w

/-- The value of `FurtherTheory.AnnularCurrent.combine`. -/
theorem combine_apply (u v w : M) (a : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :
    combine u v w a = a.1 0 0 • u + a.1 0 1 • v + a.1 1 0 • w :=
  rfl

/-- The linear map sending the basis of `sl₂(∧)_dg` to `e`, `f`, `h`, `v`, `w`, `[e, w]`, `d`,
`D`, `[v, w]`. -/
def dgHom (e f h v w d D : M) : DgSpace →ₗ[ℂ] M :=
  LinearMap.coprod
    (LinearMap.coprod (combine h e f) (combine (L.bracket e w) v w))
    (LinearMap.coprod (LinearMap.id.smulRight d)
      (LinearMap.coprod (LinearMap.id.smulRight D) (LinearMap.id.smulRight (L.bracket v w))))

/-- The value of `FurtherTheory.AnnularCurrent.dgHom`. -/
theorem dgHom_apply (e f h v w d D : M) (a b : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
    (δ Δ ξ : ℂ) :
    dgHom L e f h v w d D ((a, b), δ, Δ, ξ) =
      combine h e f a + combine (L.bracket e w) v w b +
        (δ • d + (Δ • D + ξ • L.bracket v w)) :=
  rfl

/-- The elements `e`, `f`, `h`, `v₂`, `v₋₂`, `d`, `D` of `sl₂(∧)_dg`. -/
def dgGen : Fin 7 → DgSpace :=
  ![((slOf 1 0 0, 0), 0), ((slOf 0 1 0, 0), 0), ((slOf 0 0 1, 0), 0),
    ((0, slOf 1 0 0), 0), ((0, slOf 0 1 0), 0), (0, 1, 0, 0), (0, 0, 1, 0)]

variable {L}

/-- The homogeneous parts span `sl₂(∧)_dg`. -/
theorem eq_even_add_odd (u : DgSpace) :
    u = ((u.1.1, 0), 0, 0, u.2.2.2) + ((0, u.1.2), u.2.1, u.2.2.1, 0) := by
  simp

/-- `dgHom` respects the parities. -/
theorem IsDgGenerators.dgHom_mem {e f h v w d D : M} (r : IsDgGenerators L e f h v w d D)
    {i : ZMod 2}
    {u : DgSpace} (hu : u ∈ slTwoWedgeDg.part i) : dgHom L e f h v w d D u ∈ L.part i := by
  rcases exists_of_mem_dgPart hu with ⟨rfl, a, ξ, rfl⟩ | ⟨rfl, b, δ, Δ, rfl⟩
  · simp only [dgHom_apply, map_zero, add_zero, zero_smul, zero_add, combine_apply]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ r.h_mem)
      (Submodule.smul_mem _ _ r.e_mem)) (Submodule.smul_mem _ _ r.f_mem))
      (Submodule.smul_mem _ _ r.x_mem)
  · simp only [dgHom_apply, map_zero, add_zero, zero_smul, zero_add, combine_apply]
    exact add_mem (add_mem (add_mem (Submodule.smul_mem _ _ r.u_mem)
      (Submodule.smul_mem _ _ r.v_mem)) (Submodule.smul_mem _ _ r.w_mem))
      (add_mem (Submodule.smul_mem _ _ r.d_mem) (Submodule.smul_mem _ _ r.D_mem))

/-- The entries of the commutator of two elements of `sl₂(ℂ)`. -/
theorem bracket_entries (a c : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)) :
    (⁅a, c⁆ : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)).1 0 0 =
        a.1 0 1 * c.1 1 0 - a.1 1 0 * c.1 0 1 ∧
      (⁅a, c⁆ : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)).1 0 1 =
        2 * (a.1 0 0 * c.1 0 1 - a.1 0 1 * c.1 0 0) ∧
      (⁅a, c⁆ : ↥(LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)).1 1 0 =
        2 * (a.1 1 0 * c.1 0 0 - a.1 0 0 * c.1 1 0) :=
  CurrentRelations.commutator_entries (CurrentRelations.sl_diag a) (CurrentRelations.sl_diag c)

/-- `dgHom` respects the brackets. -/
theorem IsDgGenerators.dgHom_bracket {e f h v w d D : M} (r : IsDgGenerators L e f h v w d D)
    (x y : DgSpace) :
    dgHom L e f h v w d D (slTwoWedgeDg.bracket x y) =
      L.bracket (dgHom L e f h v w d D x) (dgHom L e f h v w d D y) := by
  obtain ⟨xe, xf, xh, xv, xw, xu, xx⟩ := r.x_central
  obtain ⟨uv, uw, uu⟩ := r.odd_u
  obtain ⟨du, Du⟩ := r.dD_u
  obtain ⟨dx, Dx⟩ := r.dD_x
  have hx0 := r.x_mem
  have hu1 := r.u_mem
  have xe' : L.bracket (L.bracket v w) e = 0 := by rw [skew_even L r.e_mem hx0, xe, neg_zero]
  have xf' : L.bracket (L.bracket v w) f = 0 := by rw [skew_even L r.f_mem hx0, xf, neg_zero]
  have xh' : L.bracket (L.bracket v w) h = 0 := by rw [skew_even L r.h_mem hx0, xh, neg_zero]
  have xv' : L.bracket (L.bracket v w) v = 0 :=
    neg_eq_zero.1 ((skew_even L hx0 r.v_mem).symm.trans xv)
  have xw' : L.bracket (L.bracket v w) w = 0 :=
    neg_eq_zero.1 ((skew_even L hx0 r.w_mem).symm.trans xw)
  have xu' : L.bracket (L.bracket v w) (L.bracket e w) = 0 :=
    neg_eq_zero.1 ((skew_even L hx0 hu1).symm.trans xu)
  have xd' : L.bracket (L.bracket v w) d = 0 :=
    neg_eq_zero.1 ((skew_even L hx0 r.d_mem).symm.trans dx)
  have xD' : L.bracket (L.bracket v w) D = 0 :=
    neg_eq_zero.1 ((skew_even L hx0 r.D_mem).symm.trans Dx)
  have ed : L.bracket e d = 0 := neg_eq_zero.1 ((skew_even L r.e_mem r.d_mem).symm.trans r.d_e)
  have fd : L.bracket f d = 0 := neg_eq_zero.1 ((skew_even L r.f_mem r.d_mem).symm.trans r.d_f)
  have hd : L.bracket h d = 0 := neg_eq_zero.1 ((skew_even L r.h_mem r.d_mem).symm.trans r.d_h)
  have eD : L.bracket e D = 0 := neg_eq_zero.1 ((skew_even L r.e_mem r.D_mem).symm.trans r.D_e)
  have fD : L.bracket f D = 0 := neg_eq_zero.1 ((skew_even L r.f_mem r.D_mem).symm.trans r.D_f)
  have hD : L.bracket h D = 0 := neg_eq_zero.1 ((skew_even L r.h_mem r.D_mem).symm.trans r.D_h)
  have fv : L.bracket f v = -L.bracket e w := by rw [r.e_w, neg_neg]
  have dD : L.bracket d D = -L.bracket v w := eq_neg_of_add_eq_zero_right r.v_w
  set φ := dgHom L e f h v w d D with hφ
  have key : ∀ {i j : ZMod 2} (p q : DgSpace), p ∈ dgPart i → q ∈ dgPart j →
      φ (slTwoWedgeDg.bracket p q) = L.bracket (φ p) (φ q) := by
    intro i j p q hp hq
    rcases exists_of_mem_dgPart hp with ⟨rfl, a, ξ, rfl⟩ | ⟨rfl, a, δ, Δ, rfl⟩ <;>
      rcases exists_of_mem_dgPart hq with ⟨rfl, c, η, rfl⟩ | ⟨rfl, c, δ', Δ', rfl⟩ <;>
      obtain ⟨h00, h01, h10⟩ := bracket_entries a c <;>
      simp [hφ, slTwoWedgeDg, dgBracket, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
        LieSuperalgebraB.currentBracket, dgHom_apply, combine_apply, h00, h01, h10,
        self_even L r.e_mem, self_even L r.f_mem, self_even L r.h_mem,
        r.e_f, r.h_e, r.h_f, skew_even L r.e_mem r.f_mem, skew_even L r.h_mem r.e_mem,
        skew_even L r.h_mem r.f_mem,
        r.e_v, fv, r.h_v, r.e_u, r.f_u, r.h_u, r.f_w, r.h_w,
        skew_even L r.e_mem r.v_mem, skew_even L r.e_mem r.w_mem, skew_even L r.e_mem hu1,
        skew_even L r.f_mem r.v_mem, skew_even L r.f_mem r.w_mem, skew_even L r.f_mem hu1,
        skew_even L r.h_mem r.v_mem, skew_even L r.h_mem r.w_mem, skew_even L r.h_mem hu1,
        r.v_v, r.w_w, uv, uw, uu, du, Du, r.d_d, r.D_D, dD, r.d_v, r.d_w, r.D_v, r.D_w,
        symm_odd L r.v_mem r.w_mem, symm_odd L r.v_mem hu1, symm_odd L r.w_mem hu1,
        symm_odd L r.d_mem r.D_mem, symm_odd L r.d_mem r.v_mem, symm_odd L r.d_mem r.w_mem,
        symm_odd L r.d_mem hu1, symm_odd L r.D_mem r.v_mem, symm_odd L r.D_mem r.w_mem,
        symm_odd L r.D_mem hu1, r.d_e, r.d_f, r.d_h, r.D_e, r.D_f, r.D_h,
        ed, fd, hd, eD, fD, hD, xe, xf, xh, xv, xw, xu, xx, dx, Dx,
        xe', xf', xh', xv', xw', xu', xd', xD',
        Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, CurrentRelations.sl_diag] <;>
      module
  have h0 : ∀ p : DgSpace, ((p.1.1, 0), 0, 0, p.2.2.2) ∈ dgPart 0 := fun p => by
    simp [dgPart, slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart]
  have h1 : ∀ p : DgSpace, ((0, p.1.2), p.2.1, p.2.2.1, 0) ∈ dgPart 1 := fun p => by
    simp [dgPart, slTwoWedge, LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentPart]
  rw [eq_even_add_odd x, eq_even_add_odd y]
  simp only [map_add, LinearMap.add_apply, key _ _ (h0 x) (h0 y), key _ _ (h0 x) (h1 y),
    key _ _ (h1 x) (h0 y), key _ _ (h1 x) (h1 y)]

/-- The values of `dgHom` on the generators. -/
theorem IsDgGenerators.dgHom_gen {e f h v w d D : M} (r : IsDgGenerators L e f h v w d D) :
    (fun k => dgHom L e f h v w d D (dgGen k)) = ![e, f, h, v, w, d, D] := by
  have := r.e_mem
  funext k
  fin_cases k <;> simp [dgGen, dgHom, combine, slEntry, slMatrix, slOf]

/-- **The presentation.** There is one and only one homomorphism that sends the generators of
`sl₂(∧)_dg` to seven elements with their relations. -/
theorem existsUnique_dgHom {e f h v w d D : M} (r : IsDgGenerators L e f h v w d D) :
    ∃! φ : DgSpace →ₗ[ℂ] M, (∀ i u, u ∈ slTwoWedgeDg.part i → φ u ∈ L.part i) ∧
      (∀ p q, φ (slTwoWedgeDg.bracket p q) = L.bracket (φ p) (φ q)) ∧
        (fun k => φ (dgGen k)) = ![e, f, h, v, w, d, D] := by
  refine ⟨dgHom L e f h v w d D, ⟨fun i u hu => r.dgHom_mem hu, r.dgHom_bracket, r.dgHom_gen⟩, ?_⟩
  rintro ψ ⟨-, hb, hg⟩
  have he : ψ ((slOf 1 0 0, 0), 0) = e := congrFun hg 0
  have hf : ψ ((slOf 0 1 0, 0), 0) = f := congrFun hg 1
  have hh : ψ ((slOf 0 0 1, 0), 0) = h := congrFun hg 2
  have hv : ψ ((0, slOf 1 0 0), 0) = v := congrFun hg 3
  have hw : ψ ((0, slOf 0 1 0), 0) = w := congrFun hg 4
  have hd : ψ (0, 1, 0, 0) = d := congrFun hg 5
  have hD : ψ (0, 0, 1, 0) = D := congrFun hg 6
  have hu : ψ ((0, slOf 0 0 1), 0) = L.bracket e w := by
    rw [← he, ← hw, ← hb]
    refine congrArg ψ (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
      simp [slTwoWedgeDg, dgBracket, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
        LieSuperalgebraB.currentBracket]
    exact Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [slOf, Ring.lie_def])
  have hx : ψ (0, 0, 0, 1) = L.bracket v w := by
    rw [← hv, ← hw, ← hb]
    simp [slTwoWedgeDg, dgBracket, slTwoWedge, LieSuperalgebraB.exteriorCurrent,
      LieSuperalgebraB.currentBracket, slOf, Matrix.trace_fin_two]
    rfl
  refine LinearMap.ext fun p => ?_
  obtain ⟨⟨a, b⟩, δ, Δ, ξ⟩ := p
  have hp : (((a, b), δ, Δ, ξ) : DgSpace) =
      a.1 0 0 • ((slOf 0 0 1, 0), 0) + a.1 0 1 • ((slOf 1 0 0, 0), 0) +
        a.1 1 0 • ((slOf 0 1 0, 0), 0) + (b.1 0 0 • ((0, slOf 0 0 1), 0) +
        b.1 0 1 • ((0, slOf 1 0 0), 0) + b.1 1 0 • ((0, slOf 0 1 0), 0)) +
        (δ • (0, 1, 0, 0) + (Δ • (0, 0, 1, 0) + ξ • (0, 0, 0, 1))) := by
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
    iterate 2
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      fin_cases i <;> fin_cases j <;> simp [slOf, CurrentRelations.sl_diag]
    all_goals simp
  rw [dgHom_apply, combine_apply, combine_apply, hp]
  simp only [map_add, map_smul, he, hf, hh, hv, hw, hd, hD, hu, hx]

/-- **The generators of `sl₂(∧)_dg` satisfy their relations.** -/
theorem isDgGenerators_dgGen : IsDgGenerators slTwoWedgeDg.toLieSuperalgebraB (dgGen 0) (dgGen 1)
    (dgGen 2) (dgGen 3) (dgGen 4) (dgGen 5) (dgGen 6) := by
  constructor <;> simp [slTwoWedgeDg, dgGen, dgPart, dgBracket, slTwoWedge,
    LieSuperalgebraB.exteriorCurrent, LieSuperalgebraB.currentBracket,
    LieSuperalgebraB.currentPart, slOf, Matrix.trace_fin_two]
  all_goals
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> norm_num [Ring.lie_def]

end FurtherTheory.AnnularCurrent
