/-
Graded vector spaces over the cyclic group of order nine, graded modulo three.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.FurtherTheory.SpinRefinable.GradedVec
import Canon.Lemmas.ReshetikhinTuraev.GradedCyclicValue
import Canon.Lemmas.TensorCat.VecG.DimensionSum
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A pointed category of order nine graded modulo three

The simple objects are those of degree `x ∈ ℤ/9`, with the twist `ξ ^ (x²)` for a primitive ninth
root of unity `ξ`.  The objects of degrees divisible by three have twist one and are the monodromy
characters of the residue modulo three, for which the category is refinable.  The evaluation of a
link whose components all have the trivial residue counts the colours, as their twists and
braidings are trivial.

* `FurtherTheory.isGradedEvaluation_vecG_cyclic_iff`: evaluations by parts of the Kirby colour for
  graded vector spaces over a cyclic group.
* `FurtherTheory.Ninth.exists_isSpinRefinable`: the refinable grading.
* `FurtherTheory.Ninth.isGradedEvaluation_one_iff`: the evaluation at trivial residues.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open groupCohomology groupCohomology.mulAbelianCocycles₃
open ReshetikhinTuraev (IsSpinRefinable)
open scoped Manifold

namespace FurtherTheory

open Classical in
/-- The evaluation of a framed link by parts of prescribed degrees of the Kirby colour, for vector
spaces graded by a cyclic group with the twists `u ^ (x²)`: the sum of `u ^ (xᵀ A x)` over the
colours `x` of these degrees, with `A` the linking matrix. -/
theorem isGradedEvaluation_vecG_cyclic_iff {N : ℕ} [NeZero N] {u : ℂˣ} (h₁ : u ^ (2 * N) = 1)
    (h₂ : u ^ (N * N) = 1) {G : Type*} (φ : Multiplicative (ZMod N) → G) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (d : Fin m → G) (F : ℂ) :
    ReshetikhinTuraev.IsGradedEvaluation ℂ (VecG.twist (cyclic u h₁ h₂))
        (fun a => φ ((VecG.simpleClassEquiv ℂ (toCocycle (cyclic u h₁ h₂))).symm a)) L d F ↔
      F = ∑ x : Fin m → ZMod N, if ∀ i, φ (Multiplicative.ofAdd (x i)) = d i then
        (u : ℂ) ^ (∑ i, ∑ j, ((x i).val : ℤ) * L.toLink.linkingMatrix L.framing i j * (x j).val)
        else 0 := by
  let ω := toCocycle (cyclic u h₁ h₂)
  let V : ZMod N → VecG ℂ ω := fun x => VecG.single ℂ ω (Multiplicative.ofAdd x)
  have hcls : ∀ S : VecG ℂ ω, Simple S → ∃! x, Nonempty (S ≅ V x) := fun S hS => by
    obtain ⟨g, hg⟩ := (VecG.simpleClassEquiv ℂ ω).surjective (SimpleClass.mk S)
    rw [VecG.simpleClassEquiv_apply, SimpleClass.mk_eq_mk_iff] at hg
    obtain ⟨e⟩ := hg
    refine ⟨g.toAdd, ⟨e.symm⟩, fun y ⟨e'⟩ => ?_⟩
    exact (congrArg Multiplicative.toAdd (VecG.single_iso_iff.mp ⟨e ≪≫ e'⟩)).symm
  refine ReshetikhinTuraev.isGradedEvaluation_cyclic_iff (V := V) (ξ := (u : ℂ))
    (VecG.isPremodular_twist _) (fun S hS => ?_) (fun x => inferInstance) hcls
    (fun x y => VecG.nonempty_single_tensor_single_iso _ _) (fun x => ?_)
    (by simpa using congrArg Units.val h₁) (by simpa using congrArg Units.val h₂) _
    (fun x => φ (Multiplicative.ofAdd x)) (fun a x hx => congrArg φ ?_) L d F
  · obtain ⟨x, ⟨e⟩, -⟩ := hcls S hS
    rw [ribbonScalarDim, ribbonDim_eq_of_iso (VecG.twist _) e]
    exact VecG.ribbonScalarDim_twist_single _ _
  · rw [VecG.twistScalar_twist_single]
    change ((groupCohomology.cyclicBraid u _ _ : ℂˣ) : ℂ) = _
    simp [groupCohomology.cyclicBraid, sq]
  · rw [Equiv.symm_apply_eq, VecG.simpleClassEquiv_apply, ← SimpleClass.mk_out a,
      SimpleClass.mk_eq_mk_iff]
    exact hx

namespace Ninth

/-- A primitive ninth root of unity. -/
noncomputable def root : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (9 : ℕ))) (Complex.exp_ne_zero _)

theorem isPrimitiveRoot_root : IsPrimitiveRoot root 9 :=
  IsPrimitiveRoot.coe_units_iff.1 (Complex.isPrimitiveRoot_exp 9 (by norm_num))

theorem root_pow_eq_one {n : ℕ} (h : 9 ∣ n) : root ^ n = 1 :=
  (isPrimitiveRoot_root.pow_eq_one_iff_dvd n).2 h

/-- The abelian 3-cocycle on the cyclic group of order nine with the twists `ξ ^ (x²)`. -/
noncomputable abbrev cocycle : mulAbelianCocycles₃ (Multiplicative (ZMod 9)) ℂˣ :=
  cyclic (n := 9) root (root_pow_eq_one (by norm_num)) (root_pow_eq_one (by norm_num))

/-- The residue modulo three. -/
def residue : Multiplicative (ZMod 9) →* Multiplicative (ZMod 3) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (show 3 ∣ 9 by norm_num) (ZMod 3)).toAddMonoidHom

/-- The degrees modulo three of the simple objects. -/
noncomputable def deg (a : SimpleClass (VecG ℂ (toCocycle cocycle))) : Multiplicative (ZMod 3) :=
  residue ((VecG.simpleClassEquiv ℂ (toCocycle cocycle)).symm a)

/-- The category is refinable with trivial spin character for the residues modulo three: the
objects of trivial residue have twist one and realise the characters. -/
theorem exists_isSpinRefinable :
    ∃ γ : FusionGrading ℂ (Multiplicative (ZMod 3)) (VecG ℂ (toCocycle cocycle)),
      γ.deg = deg ∧ IsSpinRefinable ℂ (VecG.twist cocycle) γ 1 := by
  refine (exists_isSpinRefinable_vecG_iff cocycle residue 1).2 ⟨?_, ⟨one_mul 1, fun g hg => ?_⟩,
    fun χ => ?_⟩
  · exact (cyclicBraid_radical_trivial_iff root (root_pow_eq_one (by norm_num))).2
      (isPrimitiveRoot_root.pow_of_coprime 2 (by norm_num)).eq_orderOf.symm
  · by_contra hne
    obtain ⟨χ, hχ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity _ ℂ hne
    exact hχ (hg χ)
  · have h3 : (χ (Multiplicative.ofAdd 1) : ℂ) ^ 3 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow,
        (by decide : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1), map_one, Units.val_one]
    obtain ⟨i, hi, ht⟩ := ((IsPrimitiveRoot.coe_units_iff.2 isPrimitiveRoot_root).pow (by norm_num)
      (show 9 = 3 * 3 from rfl)).eq_pow_of_pow_eq_one h3
    have hχ : ∀ h, χ (residue h) = (root ^ (3 * i)) ^ h.toAdd.val := fun h => by
      rw [(by decide : ∀ h, residue h = Multiplicative.ofAdd 1 ^ h.toAdd.val) h, map_pow, pow_mul]
      exact congrArg (· ^ h.toAdd.val) (Units.ext (by simpa using ht.symm))
    have hg : root ^ (2 * (((6 * i : ℕ) : ZMod 9).val)) = root ^ (3 * i) ∧
        root ^ (((6 * i : ℕ) : ZMod 9).val * ((6 * i : ℕ) : ZMod 9).val) = 1 ∧
          residue (Multiplicative.ofAdd ((6 * i : ℕ) : ZMod 9)) = 1 := by
      have h9 := isPrimitiveRoot_root.eq_orderOf
      rw [pow_eq_pow_iff_modEq, ← h9, ← orderOf_dvd_iff_pow_eq_one, ← h9]
      interval_cases i <;> decide
    refine ⟨Multiplicative.ofAdd ((6 * i : ℕ) : ZMod 9), hg.2.2, fun h => ?_, ?_⟩
    · rw [hχ, ← hg.1, pow_mul]
      exact (cyclicBraid_mul_cyclicBraid root _ _).trans (pow_mul _ _ _)
    · rw [map_one]
      exact hg.2.1

/-- The sum of the squares' powers of a primitive ninth root of unity is three. -/
theorem sum_pow_sq {u : ℂ} (hu : IsPrimitiveRoot u 9) :
    ∑ x : ZMod 9, u ^ (x.val * x.val) = 3 := by
  have h : 1 + u ^ 3 + u ^ 6 = 0 := by
    have := (hu.pow (by norm_num) (show 9 = 3 * 3 from rfl)).geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ, ← pow_mul] using this
  have h9 := fun n => pow_eq_pow_mod (a := u) n hu.pow_eq_one
  calc ∑ x : ZMod 9, u ^ (x.val * x.val)
      = ∑ x : ZMod 9, u ^ (x.val * x.val % 9) := Finset.sum_congr rfl fun x _ => h9 _
    _ = 3 + 2 * u * (1 + u ^ 3 + u ^ 6) := by
      refine (Fin.sum_univ_eq_sum_range (fun n => u ^ (n * n % 9)) 9).trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
      ring
    _ = 3 := by rw [h]; ring

/-- Both Gauss sums of the category are three. -/
theorem gaussSum_eq (ε : ℤˣ) : gaussSum ℂ (VecG.twist cocycle) ε = 3 := by
  rw [VecG.gaussSum_twist]
  have hu := IsPrimitiveRoot.coe_units_iff.2 isPrimitiveRoot_root
  rcases Int.units_eq_one_or ε with rfl | rfl
  · refine Eq.trans (Fintype.sum_equiv Multiplicative.toAdd _
      (fun x => (root : ℂ) ^ (x.val * x.val)) fun g => ?_) (sum_pow_sq hu)
    rw [Units.val_one, zpow_one]
    exact Units.val_pow_eq_pow_val _ _
  · refine Eq.trans (Fintype.sum_equiv Multiplicative.toAdd _
      (fun x => (root : ℂ)⁻¹ ^ (x.val * x.val)) fun g => ?_) (sum_pow_sq hu.inv)
    rw [Units.val_neg, Units.val_one, zpow_neg_one, inv_pow]
    exact congrArg (·⁻¹) (Units.val_pow_eq_pow_val _ _)

/-- The dimension of the category is nine, the square of three. -/
theorem premodularDim_eq : premodularDim ℂ (VecG.twist cocycle) = 3 ^ 2 := by
  rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]
  norm_num

/-- When all components have the trivial residue, the evaluation of a link with `m` components is
`3 ^ m`, whatever its linking matrix. -/
theorem isGradedEvaluation_one_iff {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) (F : ℂ) :
    ReshetikhinTuraev.IsGradedEvaluation ℂ (VecG.twist cocycle) deg L (fun _ => 1) F ↔
      F = 3 ^ m := by
  refine (isGradedEvaluation_vecG_cyclic_iff _ _ residue L (fun _ => 1) F).trans
    (Eq.to_iff (congrArg (F = ·) ?_))
  have hu := IsPrimitiveRoot.coe_units_iff.2 isPrimitiveRoot_root
  have hdvd : ∀ x : ZMod 9, residue (Multiplicative.ofAdd x) = 1 → (3 : ℤ) ∣ x.val := by decide
  calc _ = ∑ x : Fin m → ZMod 9,
        if x ∈ Fintype.piFinset (fun _ : Fin m => ({0, 3, 6} : Finset (ZMod 9))) then (1 : ℂ)
          else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx : (∀ i, residue (Multiplicative.ofAdd (x i)) = 1) ↔
            x ∈ Fintype.piFinset (fun _ : Fin m => ({0, 3, 6} : Finset (ZMod 9))) := by
          rw [Fintype.mem_piFinset]
          exact forall_congr' fun i => (by decide : ∀ y : ZMod 9,
            residue (Multiplicative.ofAdd y) = 1 ↔ y ∈ ({0, 3, 6} : Finset (ZMod 9))) (x i)
        by_cases h : ∀ i, residue (Multiplicative.ofAdd (x i)) = 1
        · rw [if_pos h, if_pos (hx.1 h), hu.zpow_eq_one_iff_dvd]
          refine Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => ?_
          rw [mul_right_comm]
          exact Dvd.dvd.mul_right (mul_dvd_mul (hdvd _ (h i)) (hdvd _ (h j))) _
        · rw [if_neg h, if_neg (fun h' => h (hx.2 h'))]
    _ = 3 ^ m := by
        rw [Finset.sum_boole, Finset.filter_univ_mem, Fintype.card_piFinset_const,
          show ({0, 3, 6} : Finset (ZMod 9)).card = 3 from rfl, Nat.cast_pow, Nat.cast_ofNat]

open Classical in
/-- The evaluation of a knot with framing `n` and degree `d` is the sum of `ξ ^ (n x²)` over the
residues `x` of degree `d`. -/
theorem isGradedEvaluation_knot_iff
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (d : Fin 1 → Multiplicative (ZMod 3)) (F : ℂ) :
    ReshetikhinTuraev.IsGradedEvaluation ℂ (VecG.twist cocycle) deg L d F ↔
      F = ∑ x : ZMod 9, if residue (Multiplicative.ofAdd x) = d 0 then
        (root : ℂ) ^ (L.framing 0 * (x.val * x.val : ℕ)) else 0 := by
  refine (isGradedEvaluation_vecG_cyclic_iff _ _ residue L d F).trans
    (Eq.to_iff (congrArg (F = ·) ?_))
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod 9)) _ _ fun x => ?_
  show _ = if residue (Multiplicative.ofAdd (x 0)) = d 0 then
    (root : ℂ) ^ (L.framing 0 * ((x 0).val * (x 0).val : ℕ)) else 0
  by_cases h : residue (Multiplicative.ofAdd (x 0)) = d 0
  · rw [if_pos (Fin.forall_fin_one.2 h), if_pos h, Fin.sum_univ_one, Fin.sum_univ_one,
      show L.toLink.linkingMatrix L.framing 0 0 = L.framing 0 by simp [Knot.Link.linkingMatrix]]
    congr 1
    push_cast
    ring
  · rw [if_neg (fun h' => h (h' 0)), if_neg h]

/-- At the degree one the unknot with framing one has the evaluation zero, and a knot with framing
three the evaluation `3 ξ³`. -/
theorem isGradedEvaluation_knot_ofAdd_one_iff
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (F : ℂ) :
    (L.framing 0 = 1 → (ReshetikhinTuraev.IsGradedEvaluation ℂ (VecG.twist cocycle) deg L
      (fun _ => Multiplicative.ofAdd 1) F ↔ F = 0)) ∧
    (L.framing 0 = 3 → (ReshetikhinTuraev.IsGradedEvaluation ℂ (VecG.twist cocycle) deg L
      (fun _ => Multiplicative.ofAdd 1) F ↔ F = 3 * (root : ℂ) ^ 3)) := by
  classical
  have hu := IsPrimitiveRoot.coe_units_iff.2 isPrimitiveRoot_root
  have h9 := fun n => pow_eq_pow_mod (a := (root : ℂ)) n hu.pow_eq_one
  have key : ∀ f : ZMod 9 → ℂ, (∑ x : ZMod 9,
      if residue (Multiplicative.ofAdd x) = Multiplicative.ofAdd 1 then f x else 0) =
        f 1 + f 4 + f 7 := fun f => by
    rw [← Finset.sum_filter, show Finset.univ.filter (fun x : ZMod 9 =>
      residue (Multiplicative.ofAdd x) = Multiplicative.ofAdd 1) = {1, 4, 7} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      add_assoc]
  constructor <;> intro hL <;> rw [isGradedEvaluation_knot_iff, key, hL] <;>
    refine Eq.to_iff (congrArg (F = ·) ?_)
  · have h := (hu.pow (by norm_num) (show 9 = 3 * 3 from rfl)).geom_sum_eq_zero (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← pow_mul] at h
    rw [one_mul, one_mul, one_mul, zpow_natCast, zpow_natCast, zpow_natCast, h9, h9 (_ * _),
      h9 (_ * _)]
    show (root : ℂ) ^ 1 + (root : ℂ) ^ 7 + (root : ℂ) ^ 4 = 0
    linear_combination (root : ℂ) * h
  · have e : ∀ n : ℕ, (root : ℂ) ^ (3 * (n : ℤ)) = (root : ℂ) ^ (3 * n % 9) := fun n => by
      rw [← h9, ← zpow_natCast]
      push_cast
      rfl
    rw [e, e, e]
    show (root : ℂ) ^ 3 + (root : ℂ) ^ 3 + (root : ℂ) ^ 3 = 3 * (root : ℂ) ^ 3
    ring

end Ninth

end FurtherTheory
