/-
The squares at an antiparallel bigon from its two curls and their matrices.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiBigonEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiSquares

/-!
# The squares from the matrices

Seen from the circle both crossings of the bigon are curls, so the retraction and the section are
sums through circles with dots and commute with the steps elsewhere.  The identities of the square
are those of the matrices, and the three maps that tell the middle apart do so as the middle of
the matrices is the sum of three images.

* `GlFoam.HasColourBlock.eq_matrix`: one map, one matrix, where the colourings split integrally.
* `GlFoam.BigonEntries.eq_zero_of_vecMul`: three matrices tell the middle apart.
* `GlFoam.CurlMaps.bigonSquares`: the squares.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

variable {N : ℕ}

/-- **One map, one matrix**, when the colourings of the source split integrally. -/
theorem HasColourBlock.eq_matrix {Γ Γ' : PlaneWeb}
    {φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
    {M M' : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (h : HasColourBlock φ M) (h' : HasColourBlock φ M') (hΓ : HasIntegralSplitting N Γ)
    (hΓ' : IsDualWeb N Γ') : M = M' := by
  classical
  obtain ⟨n, d, C, X, -, hX, hCX⟩ := hΓ
  suffices e : X * M = X * M' by
    rw [← Matrix.one_mul M, ← Matrix.one_mul M', ← hCX, Matrix.mul_assoc, Matrix.mul_assoc, e]
  refine Matrix.ext fun a γ' => ?_
  obtain ⟨x, hx, hxX⟩ := exists_mem_colourLattice_of_mem_rowPart (hX a)
  have hrow : colourRowOf ⟨x, hx⟩ = X a := hxX
  obtain ⟨y, hy, ey⟩ := h ⟨x, hx⟩
  obtain ⟨y', hy', ey'⟩ := h' ⟨x, hx⟩
  obtain rfl := hΓ'.separate.classOfVector_injective (hy.symm.trans hy')
  exact congrFun ((congrArg (Matrix.vecMul · M) hrow.symm).trans
    (ey.symm.trans (ey'.trans (congrArg (Matrix.vecMul · M') hrow)))) γ'

/-- A row is sent to zero when its class is. -/
theorem HasColourBlock.vecMul_eq_zero {Γ Γ' : PlaneWeb}
    {φ : StateSpace N ℤ Γ →ₗ[SymPoly N ℤ] StateSpace N ℤ Γ'}
    {M : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N}
      (FractionRing (MvPolynomial (Fin N) ℤ))}
    (h : HasColourBlock φ M) (hΓ' : IsDualWeb N Γ') {x : colourLattice N Γ}
    (e : φ (classOfVector N Γ x) = 0) : Matrix.vecMul (colourRowOf x) M = 0 := by
  obtain ⟨y, hy, ey⟩ := h x
  rw [e, eq_comm, map_eq_zero_iff _ hΓ'.separate.classOfVector_injective] at hy
  rw [← ey, hy]
  rfl

/-- The vector with zero row is zero. -/
theorem eq_zero_of_colourRowOf {Γ : PlaneWeb} {x : colourLattice N Γ} (h : colourRowOf x = 0) :
    x = 0 :=
  colourRowOf_injective (h.trans (funext fun _ => rfl))

section Entries

open Matrix LinkPoly.FoamEvaluation

variable {ω o α γ τ δ : Type*} [Fintype ω] [Fintype o] [Fintype α] [Fintype γ] [Fintype τ]
  [Fintype δ] [DecidableEq ω] [DecidableEq o] [DecidableEq α] [DecidableEq γ] [DecidableEq τ]
  [DecidableEq δ] (T : BigonEntries N ω o α γ τ δ)

/-- **Three matrices tell the middle apart**: the retraction, the step out to the straight strands
and the last steps. -/
theorem BigonEntries.eq_zero_of_vecMul {x : o → RatFun (Fin N) ℤ} {w : τ → RatFun (Fin N) ℤ}
    (hx : x ᵥ* T.retraction = 0) (hw : w ᵥ* T.straightOut = 0)
    (hd : x ᵥ* T.right.up + w ᵥ* T.fall = 0) : x = 0 ∧ w = 0 := by
  have hp : x ᵥ* T.outSmooth = 0 := by
    rw [outSmooth, Matrix.vecMul_neg, Matrix.mul_assoc, ← Matrix.vecMul_vecMul, hx,
      Matrix.zero_vecMul, neg_zero]
  have hp' : w ᵥ* T.outThick = 0 := by
    rw [outThick, ← Matrix.vecMul_vecMul, hw, Matrix.zero_vecMul]
  have hr : x ᵥ* T.retSmooth = 0 := by
    rw [retSmooth, Matrix.vecMul_sub, hx, ← Matrix.vecMul_vecMul, hp, Matrix.zero_vecMul, sub_zero]
  have hr' : w ᵥ* T.retThick = 0 := by
    rw [retThick, Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, hp', Matrix.zero_vecMul, neg_zero]
  obtain ⟨h₁, h₂, h₃, h₄⟩ := T.sum_relations
  have a₁ := congrArg (x ᵥ* ·) h₁
  have a₂ := congrArg (x ᵥ* ·) h₂
  have a₃ := congrArg (w ᵥ* ·) h₃
  have a₄ := congrArg (w ᵥ* ·) h₄
  simp only [Matrix.vecMul_add, ← Matrix.vecMul_vecMul, hp, hp', hr, hr', Matrix.zero_vecMul,
    zero_add, Matrix.vecMul_zero, Matrix.vecMul_one] at a₁ a₂ a₃ a₄
  have e₁ := congrArg (· ᵥ* T.secSmooth) hd
  have e₂ := congrArg (· ᵥ* T.secThick) hd
  simp only [Matrix.add_vecMul, a₁, a₂, a₃, a₄, add_zero, zero_add, Matrix.zero_vecMul] at e₁ e₂
  exact ⟨e₁, e₂⟩

end Entries

section Squares

open Matrix

variable {O : Type} {W Y A C Z V : O → PlaneWeb}
  {stepW : ∀ o o', StateSpace N ℤ (W o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (W o')}
  {stepY : ∀ o o', StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o')}
  {stepA : ∀ o o', StateSpace N ℤ (A o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (A o')}
  {stepC : ∀ o o', StateSpace N ℤ (C o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (C o')}
  {stepZ : ∀ o o', StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o')}
  {stepV : ∀ o o', StateSpace N ℤ (V o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (V o')}
  (m : CurlMaps N stepW stepY stepA) (m' : CurlMaps N stepW stepY stepC)
  (T : ∀ o, BigonEntries N {γ // γ ∈ (W o).colourings N} {γ // γ ∈ (Y o).colourings N}
    {γ // γ ∈ (A o).colourings N} {γ // γ ∈ (C o).colourings N} {γ // γ ∈ (Z o).colourings N}
    {γ // γ ∈ (V o).colourings N})
  (hleft : ∀ o, (T o).left = m.entries o) (hright : ∀ o, (T o).right = m'.entries o)
  {rise : ∀ o, StateSpace N ℤ (A o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o)}
  {fall : ∀ o, StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (C o)}
  {into : ∀ o, StateSpace N ℤ (V o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Z o)}
  {out : ∀ o, StateSpace N ℤ (Z o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (V o)}
  (hrise : ∀ o, HasColourBlock (rise o) (T o).rise)
  (hfall : ∀ o, HasColourBlock (fall o) (T o).fall)
  (hinto : ∀ o, HasColourBlock (into o) (T o).straightIn)
  (hout : ∀ o, HasColourBlock (out o) (T o).straightOut)

/-- The retraction at one choice. -/
noncomputable def CurlMaps.backLeft (o : O) :
    StateSpace N ℤ (Y o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (A o) :=
  ∑ i ∈ Finset.range (N - 1), (m.quadCupComb i o).comp ((m.thick o).comp (m.cap i o))

/-- The section at one choice. -/
noncomputable def CurlMaps.backRight (o : O) :
    StateSpace N ℤ (C o) →ₗ[SymPoly N ℤ] StateSpace N ℤ (Y o) :=
  ∑ i ∈ Finset.range (N - 1), (m'.cup i o).comp ((m'.thick o).comp (m'.quadCapComb i o))

open Classical in
/-- The return map of the left curl acts by blocks on colourings. -/
theorem CurlMaps.block_backLeft (o : O) :
    HasColourBlock (m.backLeft o) (∑ i ∈ Finset.range (N - 1),
      (m.entries o).cap i * ((m.entries o).thickOp * (m.entries o).quadCupComb i)) :=
  HasColourBlock.sum _ fun i _ => by
    simpa only [Matrix.mul_assoc] using
      ((m.block_cap i o).comp (m.block_thick o)).comp (m.block_quadCupComb i o)

open Classical in
/-- The return map of the right curl acts by blocks on colourings. -/
theorem CurlMaps.block_backRight (o : O) :
    HasColourBlock (m'.backRight o) (∑ i ∈ Finset.range (N - 1),
      (m'.entries o).quadComb i * (m'.entries o).thickOp * (m'.entries o).cup i) :=
  HasColourBlock.sum _ fun i _ =>
    ((m'.block_quadCapComb i o).comp (m'.block_thick o)).comp (m'.block_cup i o)

include hleft hright hfall hout in
/-- Three maps tell the middle apart. -/
theorem CurlMaps.bigonSquares_separate (hA : ∀ o, IsDualWeb N (A o))
    (hC : ∀ o, IsDualWeb N (C o)) (hV : ∀ o, IsDualWeb N (V o)) (o : O)
    {y : StateSpace N ℤ (Y o)} {z : StateSpace N ℤ (Z o)} (hy : m.backLeft o y = 0)
    (hz : out o z = 0) (hd : m'.up o y + fall o z = 0) : y = 0 ∧ z = 0 := by
  classical
  obtain ⟨x, rfl⟩ := classOfVector_surjective y
  obtain ⟨w, rfl⟩ := classOfVector_surjective z
  have e₁ := (m.block_backLeft o).vecMul_eq_zero (hA o) hy
  have e₂ := (hout o).vecMul_eq_zero (hV o) hz
  obtain ⟨u, hu, eu⟩ := m'.block_up o x
  obtain ⟨u', hu', eu'⟩ := hfall o w
  rw [hu, hu', ← map_add, map_eq_zero_iff _ (hC o).separate.classOfVector_injective] at hd
  have e₃ : colourRowOf u + colourRowOf u' = 0 := congrArg colourRowOf hd
  rw [eu, eu', ← hright o] at e₃
  rw [← hleft o] at e₁
  obtain ⟨hx, hw⟩ := (T o).eq_zero_of_vecMul e₁ e₂ e₃
  exact ⟨by rw [eq_zero_of_colourRowOf hx, map_zero], by rw [eq_zero_of_colourRowOf hw, map_zero]⟩

include hleft hright hfall hinto hrise hout in
/-- The cross term vanishes. -/
theorem CurlMaps.bigonSquares_cross (o : O) (v : StateSpace N ℤ (V o)) :
    out o (rise o (m.backLeft o (m'.backRight o (fall o (into o v))))) = 0 := by
  classical
  have e := ((((hinto o).comp (hfall o)).comp (m'.block_backRight o)).comp
    (m.block_backLeft o)).comp ((hrise o).comp (hout o))
  rw [← hleft o, ← hright o] at e
  have z := (T o).cross_eq_zero
  rw [BigonEntries.sectionMatrix, BigonEntries.retraction] at z
  simp only [Matrix.mul_assoc] at e z
  rw [z] at e
  exact LinearMap.congr_fun (e.unique HasColourBlock.zero) v

/-- **The squares.** -/
noncomputable def CurlMaps.bigonSquares (hA : ∀ o, IsDualWeb N (A o))
    (hC : ∀ o, IsDualWeb N (C o)) (hV : ∀ o, IsDualWeb N (V o))
    (hN : 2 ≤ N) (srise : IsShiftedFamily stepA stepZ 1 rise)
    (sfall : IsShiftedFamily stepZ stepC 1 fall) (sinto : IsShiftedFamily stepV stepZ 0 into)
    (sout : IsShiftedFamily stepZ stepV 0 out) :
    BigonSquares stepA stepY stepZ stepC stepV where
  corners o :=
    { first₁ := m.down o
      first₂ := rise o
      last₁ := m'.up o
      last₂ := fall o
      back₁ := m.backLeft o
      back₂ := m'.backRight o
      into := into o
      out := out o
      square := fun x => by
        classical
        have e := ((m.block_down o).comp (m'.block_up o)).add ((hrise o).comp (hfall o))
        rw [← hleft o, ← hright o, (T o).square_zero] at e
        exact LinearMap.congr_fun (e.unique HasColourBlock.zero) x
      back₁_first := fun x => by
        simpa only [CurlMaps.backLeft, LinearMap.sum_apply, LinearMap.comp_apply] using
          m.sum_quadCupComb_cap_down hN o x
      last_back₂ := fun x => by
        simpa only [CurlMaps.backRight, LinearMap.sum_apply, LinearMap.comp_apply, map_sum] using
          m'.sum_up_cup_quadCapComb hN o x
      round := fun v => by
        classical
        have e := ((hinto o).comp (hout o)).comp ((hinto o).comp (hout o))
        rw [(T o).round_sq] at e
        exact LinearMap.congr_fun (e.unique HasColourBlock.id) v
      cross := m.bigonSquares_cross m' T hleft hright hrise hfall hinto hout o
      separate := fun _ _ => m.bigonSquares_separate m' T hleft hright hfall hout hA hC hV o }
  shift_first₁ := m.shift_down
  shift_first₂ := srise
  shift_last₂ := sfall
  shift_back₁ := IsShiftedFamily.sum _ fun i _ =>
    (((m.shift_cap i).comp (m.shift_thick hN)).comp (m.shift_quadCupComb hN i)).cast (by ring)
  shift_back₂ := IsShiftedFamily.sum _ fun i _ =>
    (((m'.shift_quadCapComb hN i).comp (m'.shift_thick hN)).comp (m'.shift_cup i)).cast (by ring)
  shift_into := sinto
  shift_out := sout

end Squares

end GlFoam
