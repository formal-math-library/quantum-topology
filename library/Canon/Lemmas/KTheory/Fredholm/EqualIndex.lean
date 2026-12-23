import Canon.Lemmas.FreeFermion.FieldIsomorphisms
import Canon.Lemmas.KTheory.Fredholm.FamilyIndex
import Canon.Lemmas.KTheory.Fredholm.Kuiper
import Canon.Lemmas.FurtherNotions.FredholmPaths.PathClasses

/-!
# Families of Fredholm operators with the same index

Over a compact Hausdorff space two families of Fredholm operators of `ℓ²` that are invertible at a
point have the same index if and only if they are homotopic through such families.

## Main results

* `KTheory.KernelFrame.exists_invertible_mul_eq`: surjective families with isomorphic kernels
  differ by a family of invertible operators.
* `KTheory.fredholmIndex_eq_iff`: equal indices.
-/

open Topology Set Filter ContinuousLinearMap Matrix FreeFermion
open FurtherTheory.KPair
open FurtherNotions (seqTail consZero)
open scoped unitInterval

noncomputable section

namespace KTheory

variable {X : RealSpace} {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

omit [DecidableEq m] in
/-- A family of matrices equal to their conjugates comes from real maps. -/
theorem exists_complexifiedMatrix_eq {Y : Type*} [TopologicalSpace Y] {a : Y → Matrix m n ℂ}
    (ha : Continuous a) (h : ∀ y, cj true (a y) = a y) :
    ∃ α : C(Y, (n → ℝ) →L[ℝ] (m → ℝ)), ∀ y, complexifiedMatrix (α y) = a y := by
  let φ : Matrix m n ℝ →ₗ[ℝ] ((n → ℝ) →L[ℝ] (m → ℝ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Matrix.toLin'.toLinearMap
  have hφ : Continuous φ := φ.continuous_of_finiteDimensional
  refine ⟨⟨fun y => φ ((a y).map Complex.re), hφ.comp ?_⟩, fun y => ?_⟩
  · exact continuous_pi fun i => continuous_pi fun j => by
      exact Complex.continuous_re.comp ((continuous_apply j).comp ((continuous_apply i).comp ha))
  · ext i j
    rw [complexifiedMatrix_apply]
    have h1 : (starRingEnd ℂ) (a y i j) = a y i j := congr($(h y) i j)
    refine Eq.trans ?_ (Complex.conj_eq_iff_re.1 h1)
    simp [φ]

/-- Maps between the kernels of two operators with right inverses extend. -/
theorem extend_kernelMap_mul {B B' R R' p q : RealHilbert →L[ℝ] RealHilbert} (h : B * R = 1)
    (h' : B' * R' = 1) (hp : ∀ v, B' (p v) = 0) (hqp : ∀ v, B v = 0 → q (p v) = v) :
    (q * (1 - R' * B') + R * B') * (p * (1 - R * B) + R' * B) = 1 := by
  ext1 v
  have h1 v : B (R v) = v := congr($h v)
  have h1' v : B' (R' v) = v := congr($h' v)
  have h2 : B' (p (v - R (B v)) + R' (B v)) = B v := by rw [map_add, hp, h1', zero_add]
  show q (p (v - R (B v)) + R' (B v) - R' (B' (p (v - R (B v)) + R' (B v)))) +
    R (B' (p (v - R (B v)) + R' (B v))) = v
  rw [h2, add_sub_cancel_right, hqp _ (by rw [map_sub, h1, sub_self]), sub_add_cancel]

/-- **Surjective families with isomorphic kernels differ by invertible operators.** -/
theorem KernelFrame.exists_invertible_mul_eq (hX : ∀ x, X.conj x = x)
    {B B' : X.carrier → RealHilbert →L[ℝ] RealHilbert} (hB : Continuous B) (hB' : Continuous B')
    (hs : ∀ x, Function.Surjective (B x)) (hs' : ∀ x, Function.Surjective (B' x))
    (F : KernelFrame B n) (F' : KernelFrame B' m) (h : (F.bundle hX).Isomorphic (F'.bundle hX)) :
    ∃ g : C(X.carrier, RealHilbert →L[ℝ] RealHilbert), (∀ x, IsUnit (g x)) ∧
      ∀ x, B' x * g x = B x := by
  obtain ⟨a, b, hi⟩ := RealPhases.exists_iso_of_isomorphic (F.projField hX) (F'.projField hX) h
  have ha x : cj true (a x) = a x := by
    have h1 := hi.equiv () x
    have hx : RealPhases.act X () x = x := hX x
    rw [hx] at h1
    simpa [stdRep] using h1
  have hb x : cj true (b x) = b x := by
    have h1 := hi.equiv_inv () x
    have hx : RealPhases.act X () x = x := hX x
    rw [hx] at h1
    simpa [stdRep] using h1
  obtain ⟨α, hα⟩ := exists_complexifiedMatrix_eq hi.continuous ha
  obtain ⟨β, hβ⟩ := exists_complexifiedMatrix_eq hi.continuous_inv hb
  have hβα x : ∀ v, β x (α x v) = (F.b x ∘L F.a x) v :=
    complexifiedMatrix_mul_eq_iff.1 (by rw [hα, hβ, hi.left])
  have hαβ x : ∀ v, α x (β x v) = (F'.b x ∘L F'.a x) v :=
    complexifiedMatrix_mul_eq_iff.1 (by rw [hα, hβ, hi.right])
  have hα' x : ∀ v, (F'.b x ∘L F'.a x) (α x v) = α x v :=
    complexifiedMatrix_mul_eq_iff.1 (by rw [hα, (hi.range x).1])
  have hβ' x : ∀ v, (F.b x ∘L F.a x) (β x v) = β x v :=
    complexifiedMatrix_mul_eq_iff.1 (by rw [hβ, (hi.range_inv x).1])
  let p x := F'.a x ∘L α x ∘L F.b x
  let q x := F.a x ∘L β x ∘L F'.b x
  have hqp x v (hv : B x v = 0) : q x (p x v) = v := by
    show F.a x (β x ((F'.b x ∘L F'.a x) (α x (F.b x v)))) = v
    rw [hα', hβα, ContinuousLinearMap.comp_apply, F.a_b x v hv, F.a_b x v hv]
  have hpq x v (hv : B' x v = 0) : p x (q x v) = v := by
    show F'.a x (α x ((F.b x ∘L F.a x) (β x (F'.b x v)))) = v
    rw [hβ', hαβ, ContinuousLinearMap.comp_apply, F'.a_b x v hv, F'.a_b x v hv]
  obtain ⟨R, hR, hBR, -⟩ := exists_continuous_rightInverse hB hs
  obtain ⟨R', hR', hBR', -⟩ := exists_continuous_rightInverse hB' hs'
  refine ⟨⟨fun x => p x * (1 - R x * B x) + R' x * B x, by fun_prop⟩, fun x =>
    ⟨⟨_, q x * (1 - R' x * B' x) + R x * B' x, ?_, ?_⟩, rfl⟩, fun x => ?_⟩
  · exact extend_kernelMap_mul (hBR' x) (hBR x) (fun v => F.map_a x _) (hpq x)
  · exact extend_kernelMap_mul (hBR x) (hBR' x) (fun v => F'.map_a x _) (hqp x)
  · ext1 v
    refine (map_add (B' x) _ _).trans ?_
    exact (congrArg₂ (· + ·) (F'.map_a x _) congr($(hBR' x) (B x v))).trans (zero_add _)

variable [CompactSpace X.carrier]

/-- Families with the same index differ by invertible operators after enough shifts to the left. -/
theorem exists_shift_mul_eq [T2Space X.carrier] (hX : ∀ x, X.conj x = x)
    {T T' : C(X.carrier, RealHilbert →L[ℝ] RealHilbert)} (hT : ∀ x, IsFredholm (T x))
    (hT' : ∀ x, IsFredholm (T' x)) (h : fredholmIndex hX T = fredholmIndex hX T') :
    ∃ (k : ℕ) (g : C(X.carrier, RealHilbert →L[ℝ] RealHilbert)), (∀ x, IsUnit (g x)) ∧
      ∀ x, seqTail ^ k * (T' x * g x) = seqTail ^ k * T x := by
  obtain ⟨N₁, hN₁⟩ := exists_forall_surjective_shift T.continuous hT
  obtain ⟨N₂, hN₂⟩ := exists_forall_surjective_shift T'.continuous hT'
  set N := max N₁ N₂
  have hs := hN₁ N (le_max_left _ _)
  have hs' := hN₂ N (le_max_right _ _)
  have hF {T : C(X.carrier, RealHilbert →L[ℝ] RealHilbert)} (hT : ∀ x, IsFredholm (T x)) (N : ℕ)
      (hs : ∀ x, Function.Surjective (seqTail ^ N * T x : RealHilbert →L[ℝ] RealHilbert)) :
      ∃ n : ℕ, Nonempty (KernelFrame (fun x => seqTail ^ N * T x) (Fin n)) :=
    exists_kernelFrame_of_surjective (by fun_prop) hs fun x => isFredholm_shift_iff.2 (hT x)
  obtain ⟨n, ⟨F⟩⟩ := hF hT N hs
  obtain ⟨n', ⟨F'⟩⟩ := hF hT' N hs'
  rw [fredholmIndex_eq hX T hs F, fredholmIndex_eq hX T' hs' F', sub_left_inj] at h
  obtain ⟨γ, hγ⟩ := KR_of_eq_iff.1 h
  obtain ⟨η, k, _, _, hη⟩ := exists_real_complement γ
  set i := Fintype.card k
  have h1 : RealVect.mk (F.bundle hX) + i • RealVect.mk (oneReal X Unit) =
      RealVect.mk (F'.bundle hX) + i • RealVect.mk (oneReal X Unit) := by
    rw [← mk_oneReal_eq, ← hη, ← add_assoc, ← add_assoc]
    exact congrArg (· + RealVect.mk η) (Quotient.sound hγ)
  have ht x := surjective_shift_of_le (Nat.le_add_right N i) (hs x)
  have ht' x := surjective_shift_of_le (Nat.le_add_right N i) (hs' x)
  obtain ⟨m, ⟨G⟩⟩ := hF hT _ ht
  obtain ⟨m', ⟨G'⟩⟩ := hF hT' _ ht'
  rw [← mk_bundle_shift hX T hs F i G, ← mk_bundle_shift hX T' hs' F' i G'] at h1
  obtain ⟨g, hg, hgB⟩ := G.exists_invertible_mul_eq hX (by fun_prop) (by fun_prop) ht ht' G'
    (Quotient.exact h1)
  exact ⟨N + i, g, hg, fun x => (mul_assoc _ _ _).symm.trans (hgB x)⟩

/-- Multiplication by invertible operators does not change the homotopy class of a family. -/
theorem homotopicWith_mul_mul {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] (y₀ : Y)
    {T a b : C(Y, RealHilbert →L[ℝ] RealHilbert)} (hT : ∀ y, IsFredholm (T y)) (h₀ : IsUnit (T y₀))
    (ha : ∀ y, IsUnit (a y)) (hb : ∀ y, IsUnit (b y)) :
    (a * T * b).HomotopicWith T fun f => (∀ y, IsFredholm (f y)) ∧ IsUnit (f y₀) := by
  obtain ⟨H⟩ := homotopicWith_one_of_isUnit a ha
  obtain ⟨K⟩ := homotopicWith_one_of_isUnit b hb
  have hH : Continuous fun z => H z := H.continuous
  have hK : Continuous fun z => K z := K.continuous
  refine ⟨{ toFun := fun z => H z * T z.2 * K z, continuous_toFun := by fun_prop,
            map_zero_left := fun y => by simp, map_one_left := fun y => by simp,
            prop' := fun t => ⟨fun y => ?_, ?_⟩ }⟩
  · exact FurtherNotions.isFredholm_mul (FurtherNotions.isFredholm_mul
      (FurtherNotions.isFredholm_of_isUnit (H.prop t y)) (hT y))
      (FurtherNotions.isFredholm_of_isUnit (K.prop t y))
  · exact ((H.prop t y₀).mul h₀).mul (K.prop t y₀)

/-- Families that agree after shifts to the left and at a point are homotopic. -/
theorem homotopicWith_of_shift_eq {Y : Type*} [TopologicalSpace Y] (y₀ : Y) {k : ℕ}
    {T T' : C(Y, RealHilbert →L[ℝ] RealHilbert)} (hT : ∀ y, IsFredholm (T y)) (h₀ : IsUnit (T y₀))
    (h : ∀ y, seqTail ^ k * T' y = seqTail ^ k * T y) (h' : T' y₀ = T y₀) :
    T.HomotopicWith T' fun f => (∀ y, IsFredholm (f y)) ∧ IsUnit (f y₀) := by
  refine ⟨⟨.affine T T', fun t => ⟨fun y => ?_, ?_⟩⟩⟩
  · refine (isFredholm_shift_iff (n := k)).1 ?_
    have e : seqTail ^ k * AffineMap.lineMap (T y) (T' y) (t : ℝ) = seqTail ^ k * T y := by
      rw [AffineMap.lineMap_apply_module', mul_add, mul_smul_comm, mul_sub, h, sub_self, smul_zero,
        zero_add]
    exact e ▸ isFredholm_shift_iff.2 (hT y)
  · show IsUnit (AffineMap.lineMap (T y₀) (T' y₀) (t : ℝ))
    rwa [h', AffineMap.lineMap_same_apply]

/-- **Two families of Fredholm operators that are invertible at a point have the same index if and
only if they are homotopic.** -/
theorem fredholmIndex_eq_iff [T2Space X.carrier] (hX : ∀ x, X.conj x = x) (x₀ : X.carrier)
    {T T' : C(X.carrier, RealHilbert →L[ℝ] RealHilbert)} (hT : ∀ x, IsFredholm (T x))
    (hT' : ∀ x, IsFredholm (T' x)) (h : IsUnit (T x₀)) (h' : IsUnit (T' x₀)) :
    fredholmIndex hX T = fredholmIndex hX T' ↔
      T.HomotopicWith T' fun f => (∀ x, IsFredholm (f x)) ∧ IsUnit (f x₀) := by
  refine ⟨fun hi => ?_, fun ⟨H⟩ => fredholmIndex_eq_of_homotopicWith hX
    ⟨⟨H.toHomotopy, fun t => (H.prop t).1⟩⟩⟩
  obtain ⟨k, g, hg, hgT⟩ := exists_shift_mul_eq hX hT hT' hi
  let c := T' x₀ * g x₀ * Ring.inverse (T x₀)
  have hc : IsUnit c := (h'.mul (hg x₀)).mul h.ringInverse
  have hcT : c * T x₀ = T' x₀ * g x₀ := by
    rw [mul_assoc, Ring.inverse_mul_cancel _ h, mul_one]
  have hck : seqTail ^ k * c = seqTail ^ k := by
    rw [← mul_assoc, hgT, mul_assoc, Ring.mul_inverse_cancel _ h, mul_one]
  have h1 := homotopicWith_mul_mul x₀ (a := .const _ c) (b := 1) hT h (fun _ => hc)
    fun _ => isUnit_one
  have h2 := homotopicWith_mul_mul x₀ (a := 1) (b := g) hT' h' (fun _ => isUnit_one) hg
  refine h1.symm.trans (.trans ?_ h2)
  refine homotopicWith_of_shift_eq x₀ (k := k) (fun x => ?_) ?_ (fun x => ?_) ?_
  · exact FurtherNotions.isFredholm_mul (FurtherNotions.isFredholm_mul (FurtherNotions.isFredholm_of_isUnit hc)
      (hT x)) (FurtherNotions.isFredholm_of_isUnit isUnit_one)
  · exact (hc.mul h).mul isUnit_one
  · show seqTail ^ k * (1 * T' x * g x) = seqTail ^ k * (c * T x * 1)
    rw [one_mul, mul_one, hgT, ← mul_assoc, hck]
  · show 1 * T' x₀ * g x₀ = c * T x₀ * 1
    rw [one_mul, mul_one, hcT]

end KTheory
