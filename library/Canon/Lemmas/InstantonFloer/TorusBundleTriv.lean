/-
Local triviality of the flat `SO(3)`-bundle over the flat three-torus whose holonomy is the
Klein four-group.
-/
import Canon.Lemmas.InstantonFloer.TorusBundleDefs
import Mathlib.Topology.FiberBundle.Trivialization

/-!
# The flat `SO(3)`-bundle over the flat three-torus is locally trivial

The total space consists of the pairs `(q, M)` with `M` in `Θ(x, y) · SO(3)`, for `x` and `y`
representing the first two coordinates of the point `q` of the torus.  Raising `x` or `y` by
one multiplies `Θ(x, y)` on the right by a half-turn, so over any representatives `x` and `y`
the matrix `M` is `Θ(x, y) g` for exactly one rotation `g`, the frame of the pair.  Where the
representatives can be chosen continuously, on the complement of a cut in each of the first
two coordinates, the point and the frame trivialize the projection.

* `InstantonFloer.TorusBundle.phase_add_one_left`, `phase_add_one_right`: raising `x` or `y` by
  one multiplies `Θ(x, y)` on the right by a half-turn.
* `InstantonFloer.TorusBundle.phase_neg_mul_phase`: the matrix `Θ(-x, -y)` is inverse to
  `Θ(x, y)`.
* `InstantonFloer.TorusBundle.existsUnique_eq_phase_mul`: over given representatives of the
  first two coordinates of its point, a pair `(q, M)` of the total space is `(q, Θ(x, y) g)` for
  exactly one rotation `g`.
* `InstantonFloer.TorusBundle.continuousSMul`: the right action of the rotation group on the
  total space is continuous.
* `InstantonFloer.TorusBundle.trivialization a c`: the trivialization of the projection over
  the points whose first two coordinates are not the classes of `a` and `c`, by the frame
  over the representatives in `[a, a + 1)` and `[c, c + 1)`.
* `InstantonFloer.TorusBundle.exists_trivialization`: the projection is locally trivial, by
  trivializations that commute with the action.
-/

open MulOpposite
open Manifold (FlatTorus)

noncomputable section

namespace InstantonFloer.TorusBundle

/-- The complex matrix of a rotation has the entries of the rotation. -/
theorem complexify_apply (g : SO3) (i j : Fin 3) :
    complexify g i j = ((g : Matrix (Fin 3) (Fin 3) ℝ) i j : ℂ) :=
  rfl

/-- The complex matrix of the half-turn about the first axis. -/
theorem complexify_rotationPi : complexify rotationPi = Matrix.diagonal ![1, -1, -1] := by
  ext i j
  rw [complexify_apply, coe_rotationPi]
  fin_cases i <;> fin_cases j <;> simp

/-- The complex matrix of the half-turn about the second axis. -/
theorem complexify_halfTurn : complexify halfTurn = Matrix.diagonal ![-1, 1, -1] := by
  ext i j
  rw [complexify_apply, coe_halfTurn]
  fin_cases i <;> fin_cases j <;> simp

/-- Raising `z` by one changes the sign of `e^{iπz}`. -/
theorem exp_pi_mul_add_one (z : ℂ) :
    Complex.exp (Real.pi * (z + 1) * Complex.I) = -Complex.exp (Real.pi * z * Complex.I) := by
  rw [show (Real.pi : ℂ) * (z + 1) * Complex.I = Real.pi * z * Complex.I + Real.pi * Complex.I by
    ring, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

/-- Raising `x` by one multiplies `Θ(x, y)` on the right by the half-turn about the first
axis. -/
theorem phase_add_one_left (x y : ℝ) : phase (x + 1) y = phase x y * complexify rotationPi := by
  rw [complexify_rotationPi, phase, phase, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · simp
  · simp [exp_pi_mul_add_one]
  · have h : ((x : ℂ) + 1 + y) = (x + y) + 1 := by ring
    simp [h, exp_pi_mul_add_one]

/-- Raising `y` by one multiplies `Θ(x, y)` on the right by the half-turn about the second
axis. -/
theorem phase_add_one_right (x y : ℝ) : phase x (y + 1) = phase x y * complexify halfTurn := by
  rw [complexify_halfTurn, phase, phase, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i
  · simp [exp_pi_mul_add_one]
  · simp
  · have h : ((x : ℂ) + (y + 1)) = (x + y) + 1 := by ring
    simp [h, exp_pi_mul_add_one]

/-- The matrix `Θ(x, y)` is invertible, with the inverse `Θ(-x, -y)`. -/
theorem phase_neg_mul_phase (x y : ℝ) : phase (-x) (-y) * phase x y = 1 := by
  have key (z : ℂ) :
      Complex.exp (Real.pi * (-z) * Complex.I) * Complex.exp (Real.pi * z * Complex.I) = 1 := by
    rw [← Complex.exp_add, show (Real.pi : ℂ) * (-z) * Complex.I + Real.pi * z * Complex.I = 0 by
      ring, Complex.exp_zero]
  rw [phase, phase, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i
  · simpa using key y
  · simpa using key x
  · have h := key (x + y)
    rw [neg_add] at h
    simpa using h

/-- A rotation is determined by its complex matrix. -/
theorem complexify_injective : Function.Injective complexify := by
  intro g h hgh
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  have := congrFun (congrFun hgh i) j
  rw [complexify_apply, complexify_apply] at this
  exact Complex.ofReal_injective this

/-- The complex matrix of the half-turn about the first axis is its own inverse. -/
theorem complexify_rotationPi_mul_self : complexify rotationPi * complexify rotationPi = 1 := by
  rw [complexify_rotationPi, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

/-- The complex matrix of the half-turn about the second axis is its own inverse. -/
theorem complexify_halfTurn_mul_self : complexify halfTurn * complexify halfTurn = 1 := by
  rw [complexify_halfTurn, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Lowering `x` by one multiplies `Θ(x, y)` on the right by the half-turn about the first
axis. -/
theorem phase_sub_one_left (x y : ℝ) : phase (x - 1) y = phase x y * complexify rotationPi := by
  have h := phase_add_one_left (x - 1) y
  rw [sub_add_cancel] at h
  rw [h, Matrix.mul_assoc, complexify_rotationPi_mul_self, Matrix.mul_one]

/-- Lowering `y` by one multiplies `Θ(x, y)` on the right by the half-turn about the second
axis. -/
theorem phase_sub_one_right (x y : ℝ) : phase x (y - 1) = phase x y * complexify halfTurn := by
  have h := phase_add_one_right x (y - 1)
  rw [sub_add_cancel] at h
  rw [h, Matrix.mul_assoc, complexify_halfTurn_mul_self, Matrix.mul_one]

/-- Raising `x` by an integer multiplies `Θ(x, y)` on the right by a rotation that depends on
the integer alone. -/
theorem exists_phase_add_intCast_left (m : ℤ) :
    ∃ k : SO3, ∀ x y : ℝ, phase (x + m) y = phase x y * complexify k := by
  induction m using Int.induction_on with
  | zero => exact ⟨1, fun x y => by rw [Int.cast_zero, add_zero, complexify_one, Matrix.mul_one]⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k * rotationPi, fun x y => ?_⟩
    rw [Int.cast_add, Int.cast_one, ← add_assoc, phase_add_one_left, hk, complexify_mul,
      Matrix.mul_assoc]
  | pred n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k * rotationPi, fun x y => ?_⟩
    rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, phase_sub_one_left, hk, complexify_mul,
      Matrix.mul_assoc]

/-- Raising `y` by an integer multiplies `Θ(x, y)` on the right by a rotation that depends on
the integer alone. -/
theorem exists_phase_add_intCast_right (n : ℤ) :
    ∃ k : SO3, ∀ x y : ℝ, phase x (y + n) = phase x y * complexify k := by
  induction n using Int.induction_on with
  | zero => exact ⟨1, fun x y => by rw [Int.cast_zero, add_zero, complexify_one, Matrix.mul_one]⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k * halfTurn, fun x y => ?_⟩
    rw [Int.cast_add, Int.cast_one, ← add_assoc, phase_add_one_right, hk, complexify_mul,
      Matrix.mul_assoc]
  | pred n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k * halfTurn, fun x y => ?_⟩
    rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, phase_sub_one_right, hk, complexify_mul,
      Matrix.mul_assoc]

/-- Two real numbers with the same class modulo one differ by an integer. -/
theorem exists_eq_add_intCast {x x' : ℝ} (h : (x' : AddCircle (1 : ℝ)) = x) :
    ∃ m : ℤ, x' = x + m := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by rw [zsmul_eq_mul, mul_one] at hm; linarith⟩

/-- **Frames.**  Let `x` and `y` represent the first two coordinates of the point under the
pair `p = (q, M)` of the total space.  Then `M = Θ(x, y) g` for exactly one rotation `g`. -/
theorem existsUnique_eq_phase_mul (p : Total) {x y : ℝ}
    (hx : (x : AddCircle (1 : ℝ)) = proj p 0) (hy : (y : AddCircle (1 : ℝ)) = proj p 1) :
    ∃! g : SO3, (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 = phase x y * complexify g := by
  obtain ⟨x', y', g', hx', hy', hM⟩ := p.2
  obtain ⟨m, rfl⟩ := exists_eq_add_intCast (hx'.trans hx.symm)
  obtain ⟨n, rfl⟩ := exists_eq_add_intCast (hy'.trans hy.symm)
  obtain ⟨k, hk⟩ := exists_phase_add_intCast_left m
  obtain ⟨l, hl⟩ := exists_phase_add_intCast_right n
  refine ⟨l * k * g', ?_, fun g hg => ?_⟩
  · change _ = phase x y * complexify (l * k * g')
    simp only [hM, hk, hl, complexify_mul, Matrix.mul_assoc]
  · have h := congrArg (phase (-x) (-y) * ·) (hM.symm.trans hg)
    simp only [hk, hl, ← Matrix.mul_assoc, phase_neg_mul_phase, Matrix.one_mul] at h
    rw [← complexify_mul, ← complexify_mul] at h
    exact (complexify_injective h).symm

/-- The complex matrix of a rotation depends continuously on the rotation. -/
theorem continuous_complexify : Continuous complexify :=
  Continuous.matrix_map continuous_subtype_val Complex.continuous_ofReal

/-- The right action of the rotation group on the total space is continuous. -/
theorem continuousSMul : ContinuousSMul SO3ᵐᵒᵖ Total :=
  ⟨Continuous.subtype_mk
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).matrix_mul
        (continuous_complexify.comp (MulOpposite.continuous_unop.comp continuous_fst)))) _⟩

/-- The matrix `Θ(x, y)` depends continuously on `x` and `y`. -/
theorem continuous_phase : Continuous fun z : ℝ × ℝ => phase z.1 z.2 := by
  unfold phase
  refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The representative in `[a, a + 1)` of the `i`-th coordinate of a point of the torus. -/
def coordLift (a : ℝ) (i : Fin 3) (q : FlatTorus 3) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) a (q i) : ℝ)

/-- The representative in `[a, a + 1)` of a coordinate of a point represents it. -/
theorem coe_coordLift (a : ℝ) (i : Fin 3) (q : FlatTorus 3) :
    (coordLift a i q : AddCircle (1 : ℝ)) = q i :=
  AddCircle.coe_equivIco

/-- The representative in `[a, a + 1)` of the `i`-th coordinate is continuous at the points
whose `i`-th coordinate is not the class of `a`. -/
theorem continuousAt_coordLift {a : ℝ} {i : Fin 3} {q : FlatTorus 3}
    (h : q i ≠ (a : AddCircle (1 : ℝ))) : ContinuousAt (coordLift a i) q := by
  have h1 : ContinuousAt (fun q : FlatTorus 3 => q i) q :=
    (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) i).continuousAt
  have h2 : ContinuousAt (fun t : AddCircle (1 : ℝ) => (AddCircle.equivIco (1 : ℝ) a t : ℝ))
      (q i) :=
    continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco (1 : ℝ) a h)
  exact ContinuousAt.comp (f := fun q : FlatTorus 3 => q i) (x := q) h2 h1

/-- The frame of a pair `p = (q, M)` of the total space over the representatives in
`[a, a + 1)` and `[c, c + 1)` of the first two coordinates of `q`: the rotation `g` with
`M = Θ(x, y) g`. -/
def frame (a c : ℝ) (p : Total) : SO3 :=
  Classical.choose
    (existsUnique_eq_phase_mul p (coe_coordLift a 0 (proj p)) (coe_coordLift c 1 (proj p))).exists

/-- The matrix of a pair is `Θ(x, y)` times the complex matrix of its frame. -/
theorem snd_eq_phase_mul_frame (a c : ℝ) (p : Total) :
    (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 =
      phase (coordLift a 0 (proj p)) (coordLift c 1 (proj p)) * complexify (frame a c p) :=
  Classical.choose_spec
    (existsUnique_eq_phase_mul p (coe_coordLift a 0 (proj p)) (coe_coordLift c 1 (proj p))).exists

/-- A rotation `g` with `M = Θ(x, y) g` is the frame of the pair `(q, M)`. -/
theorem frame_eq_of_eq (a c : ℝ) (p : Total) (g : SO3)
    (h : (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 =
      phase (coordLift a 0 (proj p)) (coordLift c 1 (proj p)) * complexify g) :
    frame a c p = g :=
  (existsUnique_eq_phase_mul p (coe_coordLift a 0 (proj p)) (coe_coordLift c 1 (proj p))).unique
    (snd_eq_phase_mul_frame a c p) h

/-- The frame of `p · g` is the frame of `p` times `g`. -/
theorem frame_smul (a c : ℝ) (g : SO3) (p : Total) :
    frame a c (op g • p) = frame a c p * g := by
  refine frame_eq_of_eq a c _ _ ?_
  rw [snd_smul, snd_eq_phase_mul_frame a c p, complexify_mul, Matrix.mul_assoc]
  rfl

/-- The real matrix of the frame of a pair `(q, M)` consists of the real parts of the entries
of `Θ(-x, -y) M`. -/
theorem coe_frame (a c : ℝ) (p : Total) :
    (frame a c p : Matrix (Fin 3) (Fin 3) ℝ) =
      (phase (-coordLift a 0 (proj p)) (-coordLift c 1 (proj p)) *
        (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2).map Complex.re := by
  conv_rhs =>
    rw [snd_eq_phase_mul_frame a c p, ← Matrix.mul_assoc, phase_neg_mul_phase, Matrix.one_mul]
  ext i j
  rfl

/-- The pair `(q, Θ(x, y) g)` of the total space with the frame `g` over the representatives
in `[a, a + 1)` and `[c, c + 1)` of the first two coordinates of `q`. -/
def ofFrame (a c : ℝ) (z : FlatTorus 3 × SO3) : Total :=
  ⟨(z.1, phase (coordLift a 0 z.1) (coordLift c 1 z.1) * complexify z.2),
    coordLift a 0 z.1, coordLift c 1 z.1, z.2, coe_coordLift a 0 z.1, coe_coordLift c 1 z.1, rfl⟩

/-- The points of the torus whose first coordinate is not the class of `a` and whose second
coordinate is not the class of `c`. -/
def cutComplement (a c : ℝ) : Set (FlatTorus 3) :=
  {q | q 0 ≠ (a : AddCircle (1 : ℝ)) ∧ q 1 ≠ (c : AddCircle (1 : ℝ))}

/-- The complement of the two cuts is open in the torus. -/
theorem isOpen_cutComplement (a c : ℝ) : IsOpen (cutComplement a c) :=
  (isOpen_ne.preimage (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 0)).inter
    (isOpen_ne.preimage (continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) 1))

/-- The matrix `Θ(x, y) M` depends continuously on `x`, `y` and `M`. -/
theorem continuous_phase_mul :
    Continuous fun z : (ℝ × ℝ) × Matrix (Fin 3) (Fin 3) ℂ => phase z.1.1 z.1.2 * z.2 :=
  (continuous_phase.comp continuous_fst).matrix_mul continuous_snd

/-- The matrix `Θ(x, y) M` is continuous at a point where `x`, `y` and `M` are continuous. -/
theorem continuousAt_phase_mul {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    {M : X → Matrix (Fin 3) (Fin 3) ℂ} {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hM : ContinuousAt M x) : ContinuousAt (fun x => phase (f x) (g x) * M x) x :=
  ContinuousAt.comp (g := fun z : (ℝ × ℝ) × Matrix (Fin 3) (Fin 3) ℂ => phase z.1.1 z.1.2 * z.2)
    (f := fun x => ((f x, g x), M x)) continuous_phase_mul.continuousAt ((hf.prodMk hg).prodMk hM)

/-- The frame is continuous over the complement of the two cuts. -/
theorem continuousOn_frame (a c : ℝ) :
    ContinuousOn (frame a c) (proj ⁻¹' cutComplement a c) := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 fun p hp => ?_
  have hx : ContinuousAt (fun p : Total => coordLift a 0 (proj p)) p :=
    ContinuousAt.comp (f := proj) (continuousAt_coordLift (q := proj p) (i := 0) hp.1)
      continuous_proj.continuousAt
  have hy : ContinuousAt (fun p : Total => coordLift c 1 (proj p)) p :=
    ContinuousAt.comp (f := proj) (continuousAt_coordLift (q := proj p) (i := 1) hp.2)
      continuous_proj.continuousAt
  have h := continuousAt_phase_mul hx.neg hy.neg
    (continuous_snd.comp continuous_subtype_val).continuousAt
  have h2 : ContinuousAt (fun p : Total =>
      (phase (-coordLift a 0 (proj p)) (-coordLift c 1 (proj p)) *
        (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2).map Complex.re) p :=
    ContinuousAt.comp (g := fun M : Matrix (Fin 3) (Fin 3) ℂ => M.map Complex.re)
      (f := fun p : Total => phase (-coordLift a 0 (proj p)) (-coordLift c 1 (proj p)) *
        (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2)
      (continuous_id.matrix_map Complex.continuous_re).continuousAt h
  exact (h2.congr (Filter.Eventually.of_forall fun p => (coe_frame a c p).symm)).continuousWithinAt

/-- The pair with a given frame depends continuously on the point and the frame over the
complement of the two cuts. -/
theorem continuousOn_ofFrame (a c : ℝ) :
    ContinuousOn (ofFrame a c) (cutComplement a c ×ˢ Set.univ) := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 fun z hz => ?_
  have hx : ContinuousAt (fun z : FlatTorus 3 × SO3 => coordLift a 0 z.1) z :=
    ContinuousAt.comp (f := Prod.fst) (continuousAt_coordLift (q := z.1) (i := 0) hz.1.1)
      continuous_fst.continuousAt
  have hy : ContinuousAt (fun z : FlatTorus 3 × SO3 => coordLift c 1 z.1) z :=
    ContinuousAt.comp (f := Prod.fst) (continuousAt_coordLift (q := z.1) (i := 1) hz.1.2)
      continuous_fst.continuousAt
  exact (continuous_fst.continuousAt.prodMk (continuousAt_phase_mul hx hy
    (continuous_complexify.comp continuous_snd).continuousAt)).continuousWithinAt

/-- The trivialization of the projection of the total space over the complement of the cuts
at the classes of `a` and `c` in the first two coordinates: a pair goes to its point and its
frame. -/
def trivialization (a c : ℝ) : Bundle.Trivialization SO3 proj where
  toFun p := (proj p, frame a c p)
  invFun := ofFrame a c
  source := proj ⁻¹' cutComplement a c
  target := cutComplement a c ×ˢ Set.univ
  map_source' _ hp := ⟨hp, Set.mem_univ _⟩
  map_target' _ hz := hz.1
  left_inv' p _ := Subtype.ext (Prod.ext rfl (snd_eq_phase_mul_frame a c p).symm)
  right_inv' z _ := Prod.ext rfl (frame_eq_of_eq a c (ofFrame a c z) z.2 rfl)
  open_source := (isOpen_cutComplement a c).preimage continuous_proj
  open_target := (isOpen_cutComplement a c).prod isOpen_univ
  continuousOn_toFun := continuous_proj.continuousOn.prodMk (continuousOn_frame a c)
  continuousOn_invFun := continuousOn_ofFrame a c
  baseSet := cutComplement a c
  open_baseSet := isOpen_cutComplement a c
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The class of a real number modulo one is not the class of the number lowered by a half. -/
theorem coe_ne_coe_sub_half (x : ℝ) :
    (x : AddCircle (1 : ℝ)) ≠ ((x - 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  intro h
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : ((2 * n : ℤ) : ℝ) = 1 := by push_cast; linarith
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- **Local triviality.**  Every point of the flat three-torus lies in the base set of a
trivialization of the projection of the total space, with fibre the rotation group, that
commutes with the right action: the frame of `p · g` is the frame of `p` times `g`. -/
theorem exists_trivialization (b : FlatTorus 3) :
    ∃ e : Bundle.Trivialization SO3 proj, b ∈ e.baseSet ∧
      ∀ p ∈ e.source, ∀ g : SO3, (e (op g • p)).2 = (e p).2 * g := by
  refine ⟨trivialization (coordLift 0 0 b - 1 / 2) (coordLift 0 1 b - 1 / 2), ⟨?_, ?_⟩,
    fun p _ g => frame_smul _ _ g p⟩
  · rw [← coe_coordLift 0 0 b]
    exact coe_ne_coe_sub_half _
  · rw [← coe_coordLift 0 1 b]
    exact coe_ne_coe_sub_half _

end InstantonFloer.TorusBundle
