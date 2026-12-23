import Canon.Lemmas.FreeFermion.Classes
import Canon.Lemmas.FreeFermion.FlatContinuous
import Canon.Lemmas.KTheory.Collapse

/-!
# Relative phases

A pair of gapped Hamiltonians which agree on `Y` can be doubled and turned into a pair which is
constant on `Y`: with the flattened reference `S`, the Hamiltonians `T = S ⊕ -S` and
`J = [[0, 1], [1, 0]]` anticommute, so a rotation in their plane carries one to the other.  On the
second summand each generator is multiplied by its sign `c`, which makes `J` symmetric for every
symmetry data.  Thus the phases of `(X, Y)` are those of the collapsed
space relative to its base point.  Relative to a retract, for instance a fixed point, the phases are
the kernel of the restriction to it, and split off.

## Main results

* `FreeFermion.Relative.collapseEquiv`: `Phases (X, Y) ≃+ Phases (X/Y, base)`.
* `FreeFermion.Relative.retractSplit`: phases split off those of a retract.
* `FreeFermion.Relative.pointedEquiv`: `Phases (Z, z) ≃+ ker (Phases Z → Phases z)`.
-/

namespace FreeFermion

open Matrix KTheory
open scoped unitInterval

/-- Pairs with the same representation and the same Hamiltonians are equal. -/
theorem Data.ext' {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {Y : Set X}
    {n : Type} [Fintype n] [DecidableEq n] {d e : Data G τ Y n} (h : d.rep = e.rep)
    (hH : ∀ x, d.H x = e.H x) (hH₀ : ∀ x, d.H₀ x = e.H₀ x) : d = e := by
  obtain ⟨R, A, B, _, _, _⟩ := d
  obtain ⟨R', A', B', _, _, _⟩ := e
  simp only at h hH hH₀
  obtain rfl : A = A' := funext hH
  obtain rfl : B = B' := funext hH₀
  subst h
  rfl

/-- The representation with each generator multiplied by its sign `c`. -/
def Rep.twist {G : Symm} {n : Type*} [Fintype n] [DecidableEq n] (R : Rep G n) : Rep G n where
  U i := sgn (G.c i) • R.U i
  unitary i := by simp [conjTranspose_smul, smul_smul, R.unitary]
  sq_mul i := by
    rcases Int.units_eq_one_or (G.c i) with h | h <;> simp [h, cj_neg, R.sq_mul]
  comm i j := by
    rcases Int.units_eq_one_or (G.c i) with h | h <;>
      rcases Int.units_eq_one_or (G.c j) with h' | h' <;> simp [h, h', cj_neg, R.comm i j]

namespace Relative

variable {G : Symm} {X : Type} [TopologicalSpace X] {τ : G.ι → C(X, X)} {Y : Set X}
  {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The constant Hamiltonian on a doubled space. -/
def swapMat (n : Type) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 0 1 1 0

/-- The rotation by the angle `θ` along the involution `S`. -/
noncomputable def rotBy (S : Matrix n n ℂ) (θ : ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks ((Real.cos θ : ℂ) • 1) ((-Real.sin θ : ℂ) • S) ((Real.sin θ : ℂ) • S)
    ((Real.cos θ : ℂ) • 1)

/-- The doubled flattened Hamiltonian, turned along the flattened reference. -/
noncomputable def turn (θ : ℝ) (A B : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  rotBy (flat B) θ * fromBlocks (flat A) 0 0 (-flat B) * rotBy (flat B) (-θ)

omit [Fintype n] in
/-- The rotation by the angle zero. -/
theorem rotBy_zero (S : Matrix n n ℂ) : rotBy S 0 = 1 := by
  simp [rotBy, fromBlocks_one]

omit [Fintype n] in
/-- The adjoint of a rotation. -/
theorem rotBy_conjTranspose {S : Matrix n n ℂ} (hS : S.IsHermitian) (θ : ℝ) :
    (rotBy S θ)ᴴ = rotBy S (-θ) := by
  simp [rotBy, fromBlocks_conjTranspose, conjTranspose_smul, hS.eq, -Complex.ofReal_cos,
    -Complex.ofReal_sin]

/-- A rotation along an involution is invertible. -/
theorem rotBy_mul_neg {S : Matrix n n ℂ} (h : S * S = 1) (θ : ℝ) :
    rotBy S θ * rotBy S (-θ) = 1 := by
  have e : (Real.cos θ : ℂ) * Real.cos θ + (Real.sin θ : ℂ) * Real.sin θ = 1 := by
    exact_mod_cast (by nlinarith [Real.sin_sq_add_cos_sq θ] :
      Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1)
  simp only [rotBy, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_neg, fromBlocks_multiply,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, h, smul_smul,
    ← fromBlocks_one]
  congr 1
  · rw [← add_smul, neg_mul_neg, e, one_smul]
  · rw [← add_smul]; simp [mul_comm]
  · rw [← add_smul]; simp [mul_comm]
  · rw [← add_smul, add_comm, e, one_smul]

/-- Rotations are natural. -/
theorem rotBy_intertwine {S : Matrix n n ℂ} {S' : Matrix m m ℂ} {V : Matrix n m ℂ}
    (h : V * S' = S * V) (θ : ℝ) :
    fromBlocks V 0 0 V * rotBy S' θ = rotBy S θ * fromBlocks V 0 0 V := by
  simp [rotBy, fromBlocks_multiply, h]

omit [Fintype n] in
/-- Conjugation of a rotation. -/
theorem cj_rotBy (b : Bool) (S : Matrix n n ℂ) (θ : ℝ) :
    cj b (rotBy S θ) = rotBy (cj b S) θ := by
  simp only [rotBy, cj_fromBlocks, cj_real_smul, cj_one, ← Complex.ofReal_neg]

/-- At the angle zero nothing is turned. -/
theorem turn_zero (A B : Matrix n n ℂ) : turn 0 A B = fromBlocks (flat A) 0 0 (-flat B) := by
  simp [turn, rotBy_zero]

/-- At the angle `π/4` a pair of equal Hamiltonians becomes constant. -/
theorem turn_quarter {B : Matrix n n ℂ} (hB : B.IsHermitian) (hu : IsUnit B) :
    turn (Real.pi / 4) B B = swapMat n := by
  have h := flat_mul_flat hB hu
  have e : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (Real.sqrt 2 / 2 : ℝ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [turn, rotBy, swapMat, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four, Complex.ofReal_neg, neg_neg, fromBlocks_multiply, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_smul, smul_smul, h, e]
  congr 1 <;> module

/-- A turned Hamiltonian is Hermitian. -/
theorem isHermitian_turn {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (θ : ℝ) :
    (turn θ A B).IsHermitian := by
  rw [turn, ← rotBy_conjTranspose (isHermitian_flat hB)]
  exact isHermitian_mul_mul_conjTranspose _
    ((isHermitian_flat hA).fromBlocks (by simp) (isHermitian_flat hB).neg)

/-- A turned Hamiltonian is invertible. -/
theorem isUnit_turn {A B : Matrix n n ℂ} (hA : A.IsHermitian) (huA : IsUnit A)
    (hB : B.IsHermitian) (huB : IsUnit B) (θ : ℝ) : IsUnit (turn θ A B) := by
  have h := flat_mul_flat hB huB
  have hr : ∀ t, IsUnit (rotBy (flat B) t) := fun t =>
    ⟨⟨_, _, rotBy_mul_neg h t, mul_eq_one_comm.1 (rotBy_mul_neg h t)⟩, rfl⟩
  refine ((hr θ).mul ?_).mul (hr _)
  rw [isUnit_iff_isUnit_det, det_fromBlocks_zero₂₁]
  exact ((isUnit_iff_isUnit_det _).1 (isUnit_flat hA huA)).mul
    ((isUnit_iff_isUnit_det _).1 (isUnit_flat hB huB).neg)

/-- Turning is natural. -/
theorem turn_intertwine {A B : Matrix n n ℂ} {A' B' : Matrix m m ℂ} {V : Matrix n m ℂ}
    (hA : A.IsHermitian) (hA' : A'.IsHermitian) (hB : B.IsHermitian) (hB' : B'.IsHermitian)
    (a : V * A' = A * V) (b : V * B' = B * V) (θ : ℝ) :
    fromBlocks V 0 0 V * turn θ A' B' = turn θ A B * fromBlocks V 0 0 V := by
  have hb := flat_intertwine hB hB' b
  have hm : fromBlocks V 0 0 V * fromBlocks (flat A') 0 0 (-flat B') =
      fromBlocks (flat A) 0 0 (-flat B) * fromBlocks V 0 0 V := by
    simp [fromBlocks_multiply, flat_intertwine hA hA' a, hb]
  rw [turn, turn, ← Matrix.mul_assoc, ← Matrix.mul_assoc, rotBy_intertwine hb,
    Matrix.mul_assoc (rotBy _ _) (fromBlocks V 0 0 V), hm, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (fromBlocks V 0 0 V) (rotBy _ _), rotBy_intertwine hb, ← Matrix.mul_assoc]

/-- Turning respects every symmetry. -/
theorem equivAt_turn {R : Rep G n} {i : G.ι} {A A' B B' : Matrix n n ℂ}
    (hA : A.IsHermitian) (hA' : A'.IsHermitian) (hB : B.IsHermitian) (hB' : B'.IsHermitian)
    (a : EquivAt R i A A') (b : EquivAt R i B B') (θ : ℝ) :
    EquivAt (R.sum R.twist) i (turn θ A B) (turn θ A' B') := by
  have ha := equivAt_flat hA hA' a
  have hb := equivAt_flat hB hB' b
  simp only [EquivAt] at ha hb ⊢
  have hrot : ∀ t, (R.sum R.twist).U i * cj (G.anti i) (rotBy (flat B) t) =
      rotBy (flat B') t * (R.sum R.twist).U i := fun t => by
    rw [cj_rotBy]
    simp [rotBy, Rep.sum, Rep.twist, fromBlocks_multiply, hb, smul_smul, mul_comm]
  have hmid : (R.sum R.twist).U i * cj (G.anti i) (fromBlocks (flat A) 0 0 (-flat B)) =
      sgn (G.c i) • (fromBlocks (flat A') 0 0 (-flat B') * (R.sum R.twist).U i) := by
    simp [Rep.sum, Rep.twist, cj_fromBlocks, cj_neg, fromBlocks_multiply, fromBlocks_smul, ha, hb,
      smul_smul]
  rw [turn, turn, cj_mul, cj_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hrot,
    Matrix.mul_assoc (rotBy _ _) _ (cj _ _), hmid, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_assoc, Matrix.mul_assoc _ ((R.sum R.twist).U i), hrot, ← Matrix.mul_assoc]

/-- Turning a direct sum. -/
theorem turn_fromBlocks {A B : Matrix n n ℂ} {A' B' : Matrix m m ℂ} (hA : A.IsHermitian)
    (hA' : A'.IsHermitian) (hB : B.IsHermitian) (hB' : B'.IsHermitian) (θ : ℝ) :
    (turn θ (fromBlocks A 0 0 A') (fromBlocks B 0 0 B')).submatrix
        (Equiv.sumSumSumComm n n m m) (Equiv.sumSumSumComm n n m m) =
      fromBlocks (turn θ A B) 0 0 (turn θ A' B') := by
  have hr : ∀ t, (rotBy (fromBlocks (flat B) 0 0 (flat B')) t).submatrix
      (Equiv.sumSumSumComm n n m m) (Equiv.sumSumSumComm n n m m) =
        fromBlocks (rotBy (flat B) t) 0 0 (rotBy (flat B') t) := fun t => by
    ext ((a | a) | (a | a)) ((b | b) | (b | b)) <;>
      simp [rotBy, Equiv.sumSumSumComm, Equiv.sumAssoc, Matrix.one_apply]
  have hd : (fromBlocks (fromBlocks (flat A) 0 0 (flat A')) 0 0
      (-fromBlocks (flat B) 0 0 (flat B'))).submatrix
      (Equiv.sumSumSumComm n n m m) (Equiv.sumSumSumComm n n m m) =
        fromBlocks (fromBlocks (flat A) 0 0 (-flat B)) 0 0
          (fromBlocks (flat A') 0 0 (-flat B')) := by
    ext ((a | a) | (a | a)) ((b | b) | (b | b)) <;>
      simp [Equiv.sumSumSumComm, Equiv.sumAssoc]
  rw [turn, flat_fromBlocks hA hA', flat_fromBlocks hB hB',
    ← submatrix_mul_equiv _ _ _ (Equiv.sumSumSumComm n n m m),
    ← submatrix_mul_equiv _ _ _ (Equiv.sumSumSumComm n n m m), hr, hr, hd]
  simp [turn, fromBlocks_multiply]

/-- A constant symmetric doubled Hamiltonian. -/
theorem isHam_swapMat (R : Rep G n) :
    IsHam (R.sum R.twist) τ fun _ => swapMat n where
  continuous := continuous_const
  herm _ := by simp [swapMat, IsHermitian, fromBlocks_conjTranspose]
  unit _ := ⟨⟨swapMat n, swapMat n, by simp [swapMat, fromBlocks_multiply],
    by simp [swapMat, fromBlocks_multiply]⟩, rfl⟩
  equiv i _ := by
    simp [EquivAt, swapMat, Rep.sum, Rep.twist, cj_fromBlocks, fromBlocks_multiply,
      fromBlocks_smul, smul_smul]

/-- A turned family is a Hamiltonian. -/
theorem isHam_turn {R : Rep G n} {H K : X → Matrix n n ℂ}
    (h : IsHam R τ H) (k : IsHam R τ K) {θ : X → ℝ} (hθ : Continuous θ)
    (hθi : ∀ i x, θ (τ i x) = θ x) :
    IsHam (R.sum R.twist) τ fun x => turn (θ x) (H x) (K x) where
  continuous := by
    have a := continuous_flat_comp h.continuous h.herm h.unit
    have b := continuous_flat_comp k.continuous k.herm k.unit
    have r : ∀ {φ : X → ℝ}, Continuous φ → Continuous fun x => rotBy (flat (K x)) (φ x) :=
      fun hφ => by unfold rotBy; fun_prop
    exact ((r hθ).matrix_mul
      (a.matrix_fromBlocks continuous_const continuous_const b.neg)).matrix_mul (r hθ.neg)
  herm x := isHermitian_turn (h.herm x) (k.herm x) _
  unit x := isUnit_turn (h.herm x) (h.unit x) (k.herm x) (k.unit x) _
  equiv i x := by
    rw [hθi]
    exact equivAt_turn (h.herm x) (h.herm _) (k.herm x) (k.herm _) (h.equiv i x)
      (k.equiv i x) _

/-- The flattened family is a Hamiltonian. -/
theorem isHam_flat {R : Rep G n} {H : X → Matrix n n ℂ} (h : IsHam R τ H) :
    IsHam R τ fun x => flat (H x) :=
  ⟨continuous_flat_comp h.continuous h.herm h.unit, fun x => isHermitian_flat (h.herm x),
    fun x => isUnit_flat (h.herm x) (h.unit x),
    fun i x => equivAt_flat (h.herm x) (h.herm _) (h.equiv i x)⟩

/-- The negated family is a Hamiltonian. -/
theorem isHam_neg {R : Rep G n} {H : X → Matrix n n ℂ} (h : IsHam R τ H) :
    IsHam R τ fun x => -H x :=
  ⟨h.continuous.neg, fun x => (h.herm x).neg, fun x => (h.unit x).neg, fun i x => by
    have := h.equiv i x
    simp only [EquivAt, cj_neg] at this ⊢
    rw [Matrix.mul_neg, this, Matrix.neg_mul, smul_neg]⟩

/-- The signs do not change what is symmetric. -/
theorem isHam_twist {R : Rep G n} {H : X → Matrix n n ℂ} (h : IsHam R τ H) :
    IsHam R.twist τ H :=
  ⟨h.continuous, h.herm, h.unit, fun i x => by
    have := h.equiv i x
    simp only [EquivAt, Rep.twist, Matrix.smul_mul, Matrix.mul_smul] at this ⊢
    rw [this]⟩

/-- The doubled pair with constant reference. -/
noncomputable def turnData (d : Data G τ Y n) : Data G τ Y (n ⊕ n) where
  rep := d.rep.sum d.rep.twist
  H x := turn (Real.pi / 4) (d.H x) (d.H₀ x)
  H₀ _ := swapMat n
  ham := isHam_turn d.ham d.ham₀ continuous_const fun _ _ => rfl
  ham₀ := isHam_swapMat d.rep
  eqOn x hx := by
    show turn (Real.pi / 4) (d.H x) (d.H₀ x) = swapMat n
    rw [d.eqOn hx, turn_quarter (d.ham₀.herm x) (d.ham₀.unit x)]

/-- **Doubling and turning does not change the class.** -/
theorem cls_turnData (d : Data G τ Y n) :
    Phases.cls (turnData d) = Phases.cls d := by
  let θ : X × I → ℝ := fun p => Real.pi / 4 * p.2
  have hθ : Continuous θ := by fun_prop
  have h := d.ham.comp (τ' := cylinderAct τ) ⟨Prod.fst, continuous_fst⟩ fun _ _ => rfl
  have h₀ := d.ham₀.comp (τ' := cylinderAct τ) ⟨Prod.fst, continuous_fst⟩ fun _ _ => rfl
  let P : Data G (cylinderAct τ) (Y ×ˢ Set.univ) (n ⊕ n) :=
    { rep := d.rep.sum d.rep.twist
      H := fun p => turn (θ p) (d.H p.1) (d.H₀ p.1)
      H₀ := fun p => turn (θ p) (d.H₀ p.1) (d.H₀ p.1)
      ham := isHam_turn h h₀ hθ fun _ _ => rfl
      ham₀ := isHam_turn h₀ h₀ hθ fun _ _ => rfl
      eqOn := fun p hp => by simp only [d.eqOn hp.1] }
  let a : Data G τ Y n := ⟨d.rep, fun x => flat (d.H x), fun x => flat (d.H₀ x),
    isHam_flat d.ham, isHam_flat d.ham₀, fun x hx => by simp only [d.eqOn hx]⟩
  let b : Data G τ Y n := ⟨d.rep.twist, fun x => -flat (d.H₀ x), fun x => -flat (d.H₀ x),
    isHam_twist (isHam_neg (isHam_flat d.ham₀)), isHam_twist (isHam_neg (isHam_flat d.ham₀)),
    Set.eqOn_refl _ _⟩
  have h1 : turnData d = P.comap (cylinderSection 1) (isMap_cylinderSection 1) :=
    Data.ext' rfl (fun x => by simp [turnData, P, θ, cylinderSection, Data.comap])
      fun x => by simp [turnData, P, θ, cylinderSection, Data.comap,
        turn_quarter (d.ham₀.herm x) (d.ham₀.unit x)]
  have h0 : P.comap (cylinderSection 0) (isMap_cylinderSection 0) = a.sum b :=
    Data.ext' rfl (fun x => by simp [P, θ, a, b, cylinderSection, Data.comap, Data.sum, turn_zero])
      fun x => by simp [P, θ, a, b, cylinderSection, Data.comap, Data.sum, turn_zero]
  have ha : Phases.cls d = Phases.cls a :=
    Phases.cls_eq_of_segment rfl
      (fun x t => isUnit_segment_flat (d.ham.herm x) (d.ham.unit x) t t.2)
      fun x t => isUnit_segment_flat (d.ham₀.herm x) (d.ham₀.unit x) t t.2
  rw [h1, ← Phases.cls_homotopy, h0, Phases.cls_sum, Phases.cls_eq_zero b rfl, add_zero, ha]

section Collapse

variable [CompactSpace X] [T2Space X] {τZ : G.ι → C(Collapse X Y, Collapse X Y)}

/-- The doubled pair on the collapsed space. -/
noncomputable def collapseData
    (hq : ∀ i x, τZ i (collapseIncl Y x) = collapseIncl Y (τ i x))
    (hb : ∀ i, τZ i (collapsePoint Y) = collapsePoint Y) (d : Data G τ Y n) :
    Data G τZ {collapsePoint Y} (n ⊕ n) where
  rep := d.rep.sum d.rep.twist
  H := collapseLift (turnData d).H (swapMat n) fun _ hx => (turnData d).eqOn hx
  H₀ _ := swapMat n
  ham :=
    { continuous := continuous_collapseLift _ _ (turnData d).ham.continuous
      herm := fun z => by
        induction z using collapse_cases with
        | hi x => exact (turnData d).ham.herm x
        | hp => exact (isHam_swapMat (τ := τZ) d.rep).herm (collapsePoint Y)
      unit := fun z => by
        induction z using collapse_cases with
        | hi x => exact (turnData d).ham.unit x
        | hp => exact (isHam_swapMat (τ := τZ) d.rep).unit (collapsePoint Y)
      equiv := fun i z => by
        induction z using collapse_cases with
        | hi x => rw [hq]; exact (turnData d).ham.equiv i x
        | hp => rw [hb]; exact (isHam_swapMat (τ := τZ) d.rep).equiv i (collapsePoint Y) }
  ham₀ := isHam_swapMat d.rep
  eqOn z hz := by cases hz; rfl

variable (hY : IsClosed Y)
  (hq : ∀ i x, τZ i (collapseIncl Y x) = collapseIncl Y (τ i x))
  (hb : ∀ i, τZ i (collapsePoint Y) = collapsePoint Y)

omit [CompactSpace X] [T2Space X] in
/-- The map to the collapsed space is a map of pairs. -/
theorem isMap_collapseIncl (hq : ∀ i x, τZ i (collapseIncl Y x) = collapseIncl Y (τ i x)) :
    Data.IsMap τ Y τZ {collapsePoint Y} (collapseIncl Y) :=
  ⟨fun i x => (hq i x).symm, fun _ hx => collapseIncl_of_mem hx⟩

include hY in
/-- From phases of a pair to phases of the collapsed space. -/
noncomputable def collapseHom : Phases G τ Y →+ Phases G τZ {collapsePoint Y} :=
  Phases.lift (fun d => Phases.cls (collapseData hq hb d))
    (by
      intro k l _ _ _ _ d d' V h
      refine Phases.cls_iso (W := fromBlocks V 0 0 V) ⟨?_, ?_, fun i => ?_, fun z => ?_,
        fun z => by simp [collapseData, swapMat, fromBlocks_multiply]⟩
      · simp [fromBlocks_conjTranspose, fromBlocks_multiply, h.isometry]
      · simp [fromBlocks_conjTranspose, fromBlocks_multiply, h.coisometry]
      · simp [collapseData, Rep.sum, Rep.twist, cj_fromBlocks, fromBlocks_multiply, h.rep i]
      · induction z using collapse_cases with
        | hi x =>
          exact turn_intertwine (d.ham.herm x) (d'.ham.herm x) (d.ham₀.herm x)
            (d'.ham₀.herm x) (h.ham x) (h.ham₀ x) _
        | hp =>
          show fromBlocks V 0 0 V * swapMat l = swapMat k * fromBlocks V 0 0 V
          simp [swapMat, fromBlocks_multiply])
    (by
      intro k _ _ d h
      refine Phases.cls_eq_zero _ (funext fun z => ?_)
      induction z using collapse_cases with
      | hi x =>
        show turn (Real.pi / 4) (d.H x) (d.H₀ x) = swapMat _
        rw [h, turn_quarter (d.ham₀.herm x) (d.ham₀.unit x)]
      | hp => rfl)
    (by
      intro k l _ _ _ _ d d'
      have key : (collapseData hq hb (d.sum d')).reindex (Equiv.sumSumSumComm k k l l) =
          (collapseData hq hb d).sum (collapseData hq hb d') := by
        have hJ : (swapMat (k ⊕ l)).submatrix (Equiv.sumSumSumComm k k l l)
            (Equiv.sumSumSumComm k k l l) = fromBlocks (swapMat k) 0 0 (swapMat l) := by
          ext ((a | a) | (a | a)) ((b | b) | (b | b)) <;>
            simp [swapMat, Equiv.sumSumSumComm, Equiv.sumAssoc, Matrix.one_apply]
        refine Data.ext' ?_ (fun z => ?_) fun _ => hJ
        · refine Rep.ext (funext fun i => ?_)
          ext ((a | a) | (a | a)) ((b | b) | (b | b)) <;>
            simp [collapseData, Rep.sum, Rep.twist, Rep.reindex, Data.reindex, Data.sum,
              Equiv.sumSumSumComm, Equiv.sumAssoc]
        · induction z using collapse_cases with
          | hi x =>
            exact turn_fromBlocks (d.ham.herm x) (d'.ham.herm x) (d.ham₀.herm x)
              (d'.ham₀.herm x) _
          | hp => exact hJ
      rw [← Phases.cls_sum, ← key, Phases.cls_reindex])
    (by
      intro k _ _ P
      have hT := isHam_turn P.ham P.ham₀ (continuous_const (y := Real.pi / 4)) fun _ _ => rfl
      have hP : ∀ t : I, ∀ x ∈ Y, turn (Real.pi / 4) (P.H (x, t)) (P.H₀ (x, t)) = swapMat k :=
        fun t x hx => by
          rw [P.eqOn (x := (x, t)) ⟨hx, trivial⟩, turn_quarter (P.ham₀.herm _) (P.ham₀.unit _)]
      let Q : Data G (cylinderAct τZ) ({collapsePoint Y} ×ˢ Set.univ) (k ⊕ k) :=
        { rep := P.rep.sum P.rep.twist
          H := fun z => collapseLift (fun x => turn (Real.pi / 4) (P.H (x, z.2)) (P.H₀ (x, z.2)))
            (swapMat k) (hP z.2) z.1
          H₀ := fun _ => swapMat k
          ham :=
            { continuous := continuous_collapseLift_prod hY (b := fun _ : I => swapMat k) hP
                hT.continuous continuous_const
              herm := fun ⟨z, t⟩ => by
                induction z using collapse_cases with
                | hi x => exact hT.herm (x, t)
                | hp => exact (isHam_swapMat (τ := τZ) P.rep).herm (collapsePoint Y)
              unit := fun ⟨z, t⟩ => by
                induction z using collapse_cases with
                | hi x => exact hT.unit (x, t)
                | hp => exact (isHam_swapMat (τ := τZ) P.rep).unit (collapsePoint Y)
              equiv := fun i ⟨z, t⟩ => by
                induction z using collapse_cases with
                | hi x =>
                  show EquivAt _ i _ (collapseLift _ _ _ (τZ i (collapseIncl Y x)))
                  simp only [hq, collapseLift_incl]
                  exact hT.equiv i (x, t)
                | hp =>
                  show EquivAt _ i _ (collapseLift _ _ _ (τZ i (collapsePoint Y)))
                  simp only [hb, collapseLift_point]
                  exact (isHam_swapMat (τ := τZ) P.rep).equiv i (collapsePoint Y) }
          ham₀ := isHam_swapMat P.rep
          eqOn := fun ⟨z, t⟩ hz => by obtain rfl : z = collapsePoint Y := hz.1; rfl }
      have key : ∀ t, Q.comap (cylinderSection t) (isMap_cylinderSection t) =
          collapseData hq hb (P.comap (cylinderSection t) (isMap_cylinderSection t)) := fun t =>
        Data.ext' rfl
          (fun z => by induction z using collapse_cases with | hi x => rfl | hp => rfl)
          fun _ => rfl
      rw [← key, ← key]
      exact Phases.cls_homotopy Q)

/-- The map to the collapsed space on a class. -/
theorem collapseHom_cls (d : Data G τ Y n) :
    collapseHom hY hq hb (Phases.cls d) = Phases.cls (collapseData hq hb d) :=
  Phases.lift_cls _ _ _ _ _ d

/-- **Relative phases are the phases of the collapsed space relative to its base point**, by
pulling back along the collapse. -/
noncomputable def collapseEquiv : Phases G τZ {collapsePoint Y} ≃+ Phases G τ Y :=
  AddMonoidHom.toAddEquiv (Phases.map (collapseIncl Y) (isMap_collapseIncl hq))
    (collapseHom hY hq hb)
    (Phases.hom_ext fun {k} e => by
      rw [AddMonoidHom.comp_apply, Phases.map_cls, AddMonoidHom.id_apply, collapseHom_cls,
        ← cls_turnData e]
      refine congrArg Phases.cls (Data.ext' rfl (fun z => ?_) fun _ => rfl)
      induction z using collapse_cases with
      | hi x => rfl
      | hp =>
        show swapMat _ = turn _ (e.H _) (e.H₀ _)
        rw [e.eqOn rfl, turn_quarter (e.ham₀.herm _) (e.ham₀.unit _)])
    (Phases.hom_ext fun {k} d => by
      rw [AddMonoidHom.comp_apply, collapseHom_cls, Phases.map_cls,
        AddMonoidHom.id_apply, ← cls_turnData d]
      rfl)

end Collapse

/-- The collapsed momentum action of a Real space. -/
noncomputable def momCollapseEquiv (X : RealSpace) [CompactSpace X.carrier] [T2Space X.carrier]
    {Y : Set X.carrier} (hY : IsClosed Y) (hYc : Set.MapsTo X.conj Y Y) :
    Phases G (momAct G (X.collapse Y hYc).conj) {collapsePoint Y} ≃+
      Phases G (momAct G X.conj) Y :=
  collapseEquiv (τ := momAct G X.conj) (τZ := momAct G (X.collapse Y hYc).conj) hY
    (fun i _ => by cases h : G.anti i <;> simp only [momAct, h] <;> rfl)
    (fun i => by cases h : G.anti i <;> simp only [momAct, h] <;> rfl)

/-- The symmetries fix the base point of a collapsed Real space. -/
theorem momAct_collapsePoint (X : RealSpace) {Y : Set X.carrier}
    (hYc : Set.MapsTo X.conj Y Y) (i : G.ι) :
    momAct G (X.collapse Y hYc).conj i (collapsePoint Y) = collapsePoint Y := by
  cases h : G.anti i <;> simp only [momAct, h] <;> rfl

section Retract

variable {W : Type} [TopologicalSpace W] {υ : G.ι → C(W, W)} {s : C(W, X)} {r : C(X, W)}
  {A : Set X}

/-- An equivariant retraction `r` of an equivariant section `s`, with `A` the image of `s`. -/
structure IsRetract (τ : G.ι → C(X, X)) (υ : G.ι → C(W, W)) (s : C(W, X)) (r : C(X, W))
    (A : Set X) : Prop where
  /-- The section is equivariant. -/
  section_comm : ∀ i w, s (υ i w) = τ i (s w)
  /-- The retraction is equivariant. -/
  retract_comm : ∀ i x, r (τ i x) = υ i (r x)
  /-- The retraction undoes the section. -/
  retract_section : ∀ w, r (s w) = w
  /-- The points of `A` are fixed by the composite. -/
  fixed : ∀ x ∈ A, s (r x) = x
  /-- The section lands in `A`. -/
  mem : ∀ w, s w ∈ A

/-- Turning the reference of a doubled pair around does not change the class. -/
theorem cls_rotate {R : Rep G n} {H : X → Matrix (n ⊕ n) (n ⊕ n) ℂ} {B D : X → Matrix n n ℂ}
    (hH : IsHam (R.sum R) τ H) (hB : IsHam R τ B) (hD : IsHam R τ D) (hBD : Set.EqOn B D Y)
    (h : Set.EqOn H (fun x => fromBlocks (B x) 0 0 (D x)) Y)
    (h' : Set.EqOn H (fun x => fromBlocks (D x) 0 0 (B x)) Y) :
    Phases.cls (⟨R.sum R, H, _, hH, hB.sum hD, h⟩ : Data G τ Y (n ⊕ n)) =
      Phases.cls (⟨R.sum R, H, _, hH, hD.sum hB, h'⟩ : Data G τ Y (n ⊕ n)) := by
  let W : I → Matrix (n ⊕ n) (n ⊕ n) ℂ := fun t => Phases.rot n (Real.pi / 2 * t)
  have hK := Phases.isHam_conjPath (hB.sum hD) W
    (by unfold W Phases.rot; fun_prop) (fun t => Phases.rot_orth _)
    fun i t => Phases.rot_comm R _ i
  let P : Data G (cylinderAct τ) (Y ×ˢ Set.univ) (n ⊕ n) :=
    { rep := R.sum R
      H := fun p => H p.1
      H₀ := fun p => (W p.2)ᴴ * fromBlocks (B p.1) 0 0 (D p.1) * W p.2
      ham := hH.comp ⟨Prod.fst, continuous_fst⟩ fun _ _ => rfl
      ham₀ := hK
      eqOn := fun p hp => by
        show H p.1 = _
        rw [h hp.1]
        show fromBlocks (B p.1) 0 0 (D p.1) = (W p.2)ᴴ * fromBlocks (B p.1) 0 0 (D p.1) * W p.2
        rw [← hBD hp.1, Matrix.mul_assoc,
          show fromBlocks (B p.1) 0 0 (B p.1) * W p.2 = W p.2 * fromBlocks (B p.1) 0 0 (B p.1) by
            simp [W, Phases.rot, fromBlocks_multiply],
          ← Matrix.mul_assoc, Phases.rot_orth, Matrix.one_mul] }
  refine Eq.trans ?_ ((Phases.cls_homotopy P).trans ?_) <;>
    refine congrArg Phases.cls (Data.ext' rfl (fun _ => rfl) fun x => ?_) <;>
    simp [P, W, Data.comap, cylinderSection, Phases.rot, fromBlocks_conjTranspose,
      fromBlocks_multiply]

/-- The section as a map of spaces. -/
theorem IsRetract.isMap_section (h : IsRetract τ υ s r A) :
    Data.IsMap υ (∅ : Set W) τ (∅ : Set X) s :=
  ⟨h.section_comm, fun _ hx => hx.elim⟩

/-- The retraction as a map of spaces. -/
theorem IsRetract.isMap_retract (h : IsRetract τ υ s r A) :
    Data.IsMap τ (∅ : Set X) υ (∅ : Set W) r :=
  ⟨h.retract_comm, fun _ hx => hx.elim⟩

/-- The composite is equivariant. -/
theorem IsRetract.comp_comm (h : IsRetract τ υ s r A) (i : G.ι) (x : X) :
    (s.comp r) (τ i x) = τ i ((s.comp r) x) := by
  rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, h.retract_comm, h.section_comm]

/-- The composite is idempotent. -/
theorem IsRetract.comp_self (h : IsRetract τ υ s r A) (x : X) :
    (s.comp r) ((s.comp r) x) = (s.comp r) x :=
  congrArg s (h.retract_section _)

/-- The pair made equal on the retract by adding pulled back copies. -/
noncomputable def retractData (h : IsRetract τ υ s r A) (d : Data G τ ∅ n) :
    Data G τ A (n ⊕ n) where
  rep := d.rep.sum d.rep
  H x := fromBlocks (d.H x) 0 0 (d.H₀ (s.comp r x))
  H₀ x := fromBlocks (d.H (s.comp r x)) 0 0 (d.H₀ x)
  ham := d.ham.sum (d.ham₀.comp (s.comp r) h.comp_comm)
  ham₀ := (d.ham.comp (s.comp r) h.comp_comm).sum d.ham₀
  eqOn x hx := by simp only [ContinuousMap.comp_apply, h.fixed x hx]

/-- Adding copies to a pair which agrees on the retract does not change the class. -/
theorem cls_retractData (h : IsRetract τ υ s r A) (e : Data G τ A n) :
    Phases.cls (retractData h (e.comap (τ' := τ) (Y' := ∅) (ContinuousMap.id X)
      ⟨fun _ _ => rfl, fun _ hx => hx.elim⟩)) = Phases.cls e := by
  have hconst := e.ham₀.comp (s.comp r) h.comp_comm
  let c : Data G τ A n := ⟨e.rep, _, _, hconst, hconst, Set.eqOn_refl _ _⟩
  rw [← add_zero (Phases.cls e), ← Phases.cls_eq_zero c rfl, ← Phases.cls_sum]
  have he : ∀ x, e.H (s.comp r x) = e.H₀ (s.comp r x) := fun x => e.eqOn (h.mem _)
  have hfix : ∀ x ∈ A, s.comp r x = x := h.fixed
  refine Eq.trans ?_ ((cls_rotate (R := e.rep) (e.ham.sum hconst) hconst e.ham₀
    (fun x hx => by simp only [hfix x hx])
    (fun x hx => by simp [hfix x hx, e.eqOn hx])
    (fun x hx => by simp [hfix x hx, e.eqOn hx])).trans ?_)
  · exact congrArg Phases.cls (Data.ext' rfl (fun _ => rfl) fun x => by
      simpa [retractData, Data.comap] using he x)
  · exact congrArg Phases.cls (Data.ext' rfl (fun _ => rfl) fun _ => rfl)

/-- From phases to phases relative to the retract. -/
noncomputable def retractHom (h : IsRetract τ υ s r A) : Phases G τ ∅ →+ Phases G τ A :=
  Phases.lift (fun d => Phases.cls (retractData h d))
    (by
      intro k l _ _ _ _ d d' V hV
      refine Phases.cls_iso (W := fromBlocks V 0 0 V) ⟨?_, ?_, fun i => ?_, fun x => ?_,
        fun x => ?_⟩
      · simp [fromBlocks_conjTranspose, fromBlocks_multiply, hV.isometry]
      · simp [fromBlocks_conjTranspose, fromBlocks_multiply, hV.coisometry]
      · simp [retractData, Rep.sum, cj_fromBlocks, fromBlocks_multiply, hV.rep i]
      · simp [retractData, fromBlocks_multiply, hV.ham x, hV.ham₀ (s (r x))]
      · simp [retractData, fromBlocks_multiply, hV.ham (s (r x)), hV.ham₀ x])
    (by
      intro k _ _ d hd
      have hconst := d.ham.comp (s.comp r) h.comp_comm
      have hd' : d.H₀ = d.H := hd.symm
      refine Eq.trans ?_ ((cls_rotate (R := d.rep) (d.ham.sum hconst) hconst d.ham
        (fun x hx => by simp only [ContinuousMap.comp_apply, h.fixed x hx])
        (fun x hx => by simp [h.fixed x hx])
        (fun x hx => by simp [h.fixed x hx])).trans (Phases.cls_eq_zero _ rfl))
      exact congrArg Phases.cls (Data.ext' rfl (fun _ => by simp [retractData, hd'])
        fun _ => by simp [retractData, hd']))
    (by
      intro k l _ _ _ _ d d'
      rw [← Phases.cls_sum, ← Phases.cls_reindex _ (Equiv.sumSumSumComm k k l l)]
      refine congrArg Phases.cls (Data.ext' (Rep.ext (funext fun i => ?_)) (fun x => ?_)
        fun x => ?_) <;>
      · ext ((a | a) | (a | a)) ((b | b) | (b | b)) <;>
          simp [retractData, Rep.sum, Rep.reindex, Data.reindex, Data.sum, Equiv.sumSumSumComm,
            Equiv.sumAssoc])
    (by
      intro k _ _ P
      let f : C(X × I, X × I) := (s.comp r).prodMap (ContinuousMap.id I)
      have hf : ∀ i p, f (cylinderAct τ i p) = cylinderAct τ i (f p) := fun i p =>
        Prod.ext (h.comp_comm i p.1) rfl
      let Q : Data G (cylinderAct τ) (A ×ˢ Set.univ) (k ⊕ k) :=
        { rep := P.rep.sum P.rep
          H := fun p => fromBlocks (P.H p) 0 0 (P.H₀ (f p))
          H₀ := fun p => fromBlocks (P.H (f p)) 0 0 (P.H₀ p)
          ham := P.ham.sum (P.ham₀.comp f hf)
          ham₀ := (P.ham.comp f hf).sum P.ham₀
          eqOn := fun p hp => by
            have : f p = p := Prod.ext (h.fixed p.1 hp.1) rfl
            simp only [this] }
      exact Phases.cls_homotopy Q)

/-- Adding copies, on a class. -/
theorem retractHom_cls (h : IsRetract τ υ s r A) (d : Data G τ ∅ n) :
    retractHom h (Phases.cls d) = Phases.cls (retractData h d) :=
  Phases.lift_cls _ _ _ _ _ d

/-- Forgetting the marked set. -/
noncomputable def forgetHom (A : Set X) : Phases G τ A →+ Phases G τ ∅ :=
  Phases.map (ContinuousMap.id X) ⟨fun _ _ => rfl, fun _ h => h.elim⟩

/-- Phases relative to the retract restrict to zero on it. -/
theorem map_section_forgetHom (h : IsRetract τ υ s r A) (z : Phases G τ A) :
    Phases.map s h.isMap_section (forgetHom A z) = 0 := by
  refine z.induction (motive := fun z => Phases.map s h.isMap_section (forgetHom A z) = 0)
    (by simp) (fun d => ?_) fun a b ha hb => by rw [map_add, map_add, ha, hb, add_zero]
  rw [forgetHom, Phases.map_cls, Phases.map_cls]
  exact Phases.cls_eq_zero _ (funext fun w => d.eqOn (h.mem w))

/-- Forgetting the retract after adding copies subtracts what comes from the retract. -/
theorem forgetHom_retractHom (h : IsRetract τ υ s r A) :
    (forgetHom A).comp (retractHom h) = AddMonoidHom.id _ -
      (Phases.map r h.isMap_retract).comp (Phases.map s h.isMap_section) := by
  refine Phases.hom_ext fun {k} d => ?_
  rw [AddMonoidHom.comp_apply, retractHom_cls, forgetHom, Phases.map_cls,
    AddMonoidHom.sub_apply, AddMonoidHom.id_apply, AddMonoidHom.comp_apply,
    Phases.map_cls, Phases.map_cls, sub_eq_add_neg, ← Phases.cls_swap, ← Phases.cls_sum]
  have hconst := d.ham.comp (s.comp r) h.comp_comm
  refine Eq.trans ?_ ((cls_rotate (Y := (∅ : Set X)) (R := d.rep) (retractData h d).ham hconst
    d.ham₀ (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)).trans ?_)
  · exact congrArg Phases.cls (Data.ext' rfl (fun _ => rfl) fun _ => rfl)
  · exact congrArg Phases.cls (Data.ext' rfl (fun _ => rfl) fun _ => rfl)

/-- Adding copies to phases relative to the retract does nothing. -/
theorem retractHom_forgetHom (h : IsRetract τ υ s r A) :
    (retractHom h).comp (forgetHom A) = AddMonoidHom.id _ :=
  Phases.hom_ext fun {k} e => by
    rw [AddMonoidHom.comp_apply, forgetHom, Phases.map_cls, retractHom_cls]
    exact cls_retractData h e

/-- **The phases relative to a retract are the kernel of the restriction to it.** -/
noncomputable def retractEquiv (h : IsRetract τ υ s r A) :
    Phases G τ A ≃+ (Phases.map s h.isMap_section).ker where
  toFun z := ⟨forgetHom A z, map_section_forgetHom h z⟩
  invFun z := retractHom h z
  left_inv z := DFunLike.congr_fun (retractHom_forgetHom h) z
  right_inv z := by
    refine Subtype.ext ((DFunLike.congr_fun (forgetHom_retractHom h) z.1).trans ?_)
    rw [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
      show Phases.map s h.isMap_section z.1 = 0 from z.2, map_zero, sub_zero,
      AddMonoidHom.id_apply]
  map_add' a b := Subtype.ext (map_add _ a b)

/-- **Phases split off those of a retract.** -/
noncomputable def retractSplit (h : IsRetract τ υ s r A) :
    Phases G τ ∅ ≃+ Phases G υ ∅ × Phases G τ A where
  toFun z := (Phases.map s h.isMap_section z, retractHom h z)
  invFun p := Phases.map r h.isMap_retract p.1 + forgetHom A p.2
  left_inv z := by
    have e := DFunLike.congr_fun (forgetHom_retractHom h) z
    rw [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
      AddMonoidHom.id_apply] at e
    show Phases.map r h.isMap_retract (Phases.map s h.isMap_section z) +
      forgetHom A (retractHom h z) = z
    rw [e, add_sub_cancel]
  right_inv p := by
    have e₁ : (Phases.map s h.isMap_section).comp (Phases.map r h.isMap_retract) =
        AddMonoidHom.id _ :=
      Phases.hom_ext fun {k} d => by
        rw [AddMonoidHom.comp_apply, Phases.map_cls, Phases.map_cls]
        exact congrArg Phases.cls (Data.ext' rfl
          (fun w => congrArg d.H (h.retract_section w))
          fun w => congrArg d.H₀ (h.retract_section w))
    have e₂ : (retractHom h).comp (Phases.map r h.isMap_retract) = 0 :=
      Phases.hom_ext fun {k} d => by
        rw [AddMonoidHom.comp_apply, Phases.map_cls, retractHom_cls, AddMonoidHom.zero_apply]
        refine Phases.cls_eq_zero _ (funext fun x => ?_)
        simp [retractData, Data.comap, h.retract_section]
    refine Prod.ext ?_ ?_
    · show Phases.map s h.isMap_section _ = p.1
      rw [map_add, map_section_forgetHom h, add_zero]
      exact DFunLike.congr_fun e₁ p.1
    · simp only [map_add]
      rw [show retractHom h (Phases.map r h.isMap_retract p.1) = 0 from
        DFunLike.congr_fun e₂ p.1, zero_add]
      exact DFunLike.congr_fun (retractHom_forgetHom h) p.2
  map_add' a b := Prod.ext (map_add _ a b) (map_add _ a b)

end Retract

section Pointed

variable {z₀ : X}

/-- The restriction of phases to a fixed point. -/
noncomputable def restrictHom (hz : ∀ i, τ i z₀ = z₀) :
    Phases G τ ∅ →+ PointPhases G :=
  Phases.map (ContinuousMap.const PUnit z₀) ⟨fun i _ => (hz i).symm, fun _ h => h.elim⟩

/-- A fixed point is a retract. -/
theorem isRetract_point (hz : ∀ i, τ i z₀ = z₀) :
    IsRetract τ (pointAct G) (ContinuousMap.const PUnit z₀)
      (ContinuousMap.const X PUnit.unit) {z₀} :=
  ⟨fun i _ => (hz i).symm, fun _ _ => rfl, fun _ => rfl, fun _ hx => hx.symm, fun _ => rfl⟩

/-- **The phases relative to a fixed point are the kernel of the restriction to it.** -/
noncomputable def pointedEquiv (hz : ∀ i, τ i z₀ = z₀) :
    Phases G τ {z₀} ≃+ (restrictHom hz).ker :=
  retractEquiv (isRetract_point hz)

end Pointed

end Relative

end FreeFermion
