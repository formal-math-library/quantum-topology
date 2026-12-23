/-
Vanishing of first cohomology with coefficients in a division ring, by approximation.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Acyclicity over a division ring by approximation

Let `C₃ → C₂ → C₁ → C₀` be finitely based free left modules over `ℚ[G]`, given by matrices acting
on rows, and `ι : ℚ[G] → D` a homomorphism to a division ring.

Suppose that the coordinates of a `2`-cycle `x` over `D` are limits, for a separated filtration
`F` of `D` in which multiplication by a fixed element on the right is continuous, of elements of
`ℚ[G]`, that cycles of `C₁` deep in the filtration bound chains deep in it, and that the complex
is exact at `C₂`.  Then `x` is a limit of boundaries; these form a subspace of a
finite-dimensional space, which is closed, so `x` is a boundary.

If moreover the complex has non-negative Euler characteristic and starts with the vertices of a
connected space with fundamental group `G`, then it is exact at `C₁` over `D` by counting
dimensions, and so every crossed homomorphism of `G` into a `D`-module is principal.  Neither
exactness at `C₁`, nor anything in degree three, nor duality is used.

## Main results

* `VirtualFibring.exists_vecMul_eq_of_dense`: exactness in degree two over `D`.
* `VirtualFibring.exists_vecMul_eq_of_card_le`: exactness in degree one over `D`.
* `VirtualFibring.exists_eq_smul_sub_of_complex`: crossed homomorphisms are principal.
-/

open MonoidAlgebra
open scoped Matrix

universe u

namespace VirtualFibring

variable {G : Type*} [Group G] {D : Type*} [DivisionRing D] (ι : MonoidAlgebra ℚ G →+* D)
  {I₀ I₁ I₂ I₃ : Type*} [Fintype I₀] [Fintype I₁] [Fintype I₂] [Fintype I₃]

/-- A linear functional that separates a point from a subspace. -/
theorem exists_functional_ne_zero {V : Type*} [AddCommGroup V] [Module D V] {W : Submodule D V}
    {x : V} (hx : x ∉ W) : ∃ f : V →ₗ[D] D, (∀ w ∈ W, f w = 0) ∧ f x ≠ 0 := by
  let b := Module.Basis.ofVectorSpace D (V ⧸ W)
  have hne : b.repr (Submodule.Quotient.mk x) ≠ 0 := fun h =>
    hx ((Submodule.Quotient.mk_eq_zero W).1 (b.repr.map_eq_zero_iff.1 h))
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hne
  refine ⟨(b.coord i).comp W.mkQ, fun w hw => ?_, hi⟩
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).2 hw, map_zero]

omit [Fintype I₀] in
/-- **Exactness in degree two by approximation.**  Boundaries are dense among the approximable
cycles, and a subspace of a finite-dimensional space is closed. -/
theorem exists_vecMul_eq_of_dense (M₂ : Matrix I₂ I₁ (MonoidAlgebra ℚ G))
    (M₁ : Matrix I₁ I₀ (MonoidAlgebra ℚ G)) (M₃ : Matrix I₃ I₂ (MonoidAlgebra ℚ G))
    (h₂₁ : M₂ * M₁ = 0) (hexact : ∀ z, z ᵥ* M₂ = 0 → ∃ u, u ᵥ* M₃ = z)
    (F : ℕ → AddSubgroup D) (hF : Antitone F) (hsep : ∀ x, (∀ r, x ∈ F r) → x = 0)
    (hmul : ∀ y r, ∃ r', ∀ x ∈ F r', x * y ∈ F r)
    (hfill : ∀ r, ∃ r', ∀ z, z ᵥ* M₁ = 0 → (∀ p, ι (z p) ∈ F r') →
      ∃ w, w ᵥ* M₂ = z ∧ ∀ q, ι (w q) ∈ F r)
    {x : I₂ → D} (hx : x ᵥ* M₂.map ι = 0) (happ : ∀ q r, ∃ a, x q - ι a ∈ F r) :
    ∃ u, u ᵥ* M₃.map ι = x := by
  classical
  suffices x ∈ LinearMap.range (M₃.map ι).vecMulLinear by simpa using this
  by_contra hxW
  obtain ⟨f, hf, hfx⟩ := exists_functional_ne_zero hxW
  refine hfx (hsep _ fun r => ?_)
  -- the functional and the matrix are continuous
  have hcont : ∀ {κ : Type _} [Fintype κ] (c : κ → D) (s : ℕ), ∃ s', ∀ y : κ → D,
      (∀ q, y q ∈ F s') → ∑ q, y q * c q ∈ F s := by
    intro κ _ c s
    choose e he using fun q => hmul (c q) s
    exact ⟨Finset.univ.sup e, fun y hy => AddSubgroup.sum_mem _ fun q _ =>
      he q _ (hF (Finset.le_sup (Finset.mem_univ q)) (hy q))⟩
  have hfsum : ∀ y : I₂ → D, f y = ∑ q, y q * f (Pi.single q 1) := fun y => by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  obtain ⟨r₁, hr₁⟩ := hcont (fun q => f (Pi.single q 1)) r
  obtain ⟨r₂, hr₂⟩ := hfill r₁
  choose e he using fun p => hcont (fun q => ι (M₂ q p)) r₂
  choose a ha using fun q => happ q (max r₁ (Finset.univ.sup e))
  -- the boundary of the truncation is deep, so bounds a deep chain
  obtain ⟨w, hw, hwF⟩ := hr₂ (a ᵥ* M₂) (by rw [Matrix.vecMul_vecMul, h₂₁, Matrix.vecMul_zero]) fun p => by
    have h1 : ∑ q, (x q - ι (a q)) * ι (M₂ q p) ∈ F r₂ :=
      he p _ fun q => hF (le_max_of_le_right (Finset.le_sup (Finset.mem_univ p))) (ha q)
    have h2 : ∑ q, x q * ι (M₂ q p) = 0 := congrFun hx p
    simp only [sub_mul, Finset.sum_sub_distrib, h2, zero_sub, ← map_mul, ← map_sum] at h1
    simpa [Matrix.vecMul, dotProduct] using neg_mem h1
  obtain ⟨u, hu⟩ := hexact (a - w) (by rw [Matrix.sub_vecMul, hw, sub_self])
  have hdec : x = (fun q => x q - ι (a q)) + (fun q => ι (w q)) + (ι ∘ (u ᵥ* M₃)) := by
    funext q
    simp [hu]
  have hzero : f (ι ∘ (u ᵥ* M₃)) = 0 := hf _ ⟨ι ∘ u, funext fun q => by
    simp [Matrix.vecMul, dotProduct, map_sum, map_mul]⟩
  rw [hdec, map_add, map_add, hzero, add_zero, hfsum, hfsum]
  exact add_mem (hr₁ _ fun q => hF (le_max_left _ _) (ha q)) (hr₁ _ hwF)

/-- **Exactness in degree one by counting.**  Over a division ring a complex with surjective last
map, exact in degree two and with non-negative Euler characteristic is exact in degree one. -/
theorem exists_vecMul_eq_of_card_le (A₁ : Matrix I₁ I₀ D) (A₂ : Matrix I₂ I₁ D)
    (A₃ : Matrix I₃ I₂ D) (h₂₁ : A₂ * A₁ = 0)
    (hsurj : Function.Surjective A₁.vecMulLinear)
    (hexact : ∀ x, x ᵥ* A₂ = 0 → ∃ u, u ᵥ* A₃ = x)
    (hcard : Fintype.card I₁ + Fintype.card I₃ ≤ Fintype.card I₀ + Fintype.card I₂)
    {y : I₁ → D} (hy : y ᵥ* A₁ = 0) : ∃ w, w ᵥ* A₂ = y := by
  have hle : LinearMap.range A₂.vecMulLinear ≤ LinearMap.ker A₁.vecMulLinear := by
    rintro _ ⟨w, rfl⟩
    simp [Matrix.vecMul_vecMul, h₂₁]
  have hker : LinearMap.ker A₂.vecMulLinear ≤ LinearMap.range A₃.vecMulLinear := fun x hx => by
    simpa using hexact x (by simpa using hx)
  have e₁ := A₁.vecMulLinear.finrank_range_add_finrank_ker
  have e₂ := A₂.vecMulLinear.finrank_range_add_finrank_ker
  have e₃ : Module.finrank D (LinearMap.range A₁.vecMulLinear) = Fintype.card I₀ := by
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card]
  have e₄ := (Submodule.finrank_mono hker).trans A₃.vecMulLinear.finrank_range_le
  rw [Module.finrank_fintype_fun_eq_card] at e₁ e₂ e₄
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have hmem : y ∈ LinearMap.range A₂.vecMulLinear := heq ▸ (by simpa using hy)
  simpa using hmem

/-- The extension of a function on `G` to `ℚ[G]`, with values in a `D`-module. -/
noncomputable def fromGroup {V : Type u} [AddCommGroup V] [Module D V] (d : G → V) :
    MonoidAlgebra ℚ G →+ V :=
  (Finsupp.liftAddHom fun g =>
      (AddMonoidHom.mk' (fun q : ℚ => ι (single (1 : G) q) • d g)
        fun a b => by rw [single_add, map_add, add_smul])).comp coeffAddEquiv.toAddMonoidHom

theorem fromGroup_single {V : Type u} [AddCommGroup V] [Module D V] (d : G → V) (g : G) (q : ℚ) :
    fromGroup ι d (single g q) = ι (single (1 : G) q) • d g := by
  simp [fromGroup]

/-- On the augmentation ideal the extension of a crossed homomorphism is linear. -/
theorem fromGroup_mul {V : Type u} [AddCommGroup V] [Module D V] {d : G → V}
    (hd : ∀ g h, d (g * h) = d g + ι (MonoidAlgebra.of ℚ G g) • d h) (a b : MonoidAlgebra ℚ G)
    (hb : MonoidAlgebra.lift ℚ ℚ G 1 b = 0) :
    fromGroup ι d (a * b) = ι a • fromGroup ι d b := by
  suffices key : ∀ a b, fromGroup ι d (a * b) = ι a • fromGroup ι d b +
      ι (single (1 : G) (MonoidAlgebra.lift ℚ ℚ G 1 b)) • fromGroup ι d a by
    rw [key, hb, single_zero, map_zero, zero_smul, add_zero]
  intro a b
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a a' ha ha' =>
    rw [add_mul, map_add, ha, ha', map_add, map_add, smul_add, add_smul]
    abel
  | single g p =>
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add b b' hb hb' =>
      rw [mul_add, map_add, hb, hb', map_add, map_add, single_add, map_add, smul_add, add_smul]
      abel
    | single h q =>
      rw [single_mul_single, fromGroup_single, fromGroup_single, fromGroup_single, hd, smul_add,
        lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one, smul_smul, smul_smul, smul_smul,
        ← map_mul, ← map_mul, ← map_mul, MonoidAlgebra.of_apply]
      simp only [single_mul_single, one_mul, mul_one]
      rw [mul_comm q p, add_comm]

/-- **Crossed homomorphisms are principal.**  `M₁, M₂, M₃` are the boundary matrices of the
chains of a universal cover: `M₁` has augmentation zero along rows and every `g - 1` at a vertex
is a boundary.  If the complex is exact in degree two over `D` and has non-negative Euler
characteristic, then first cohomology with coefficients in `D`-modules vanishes. -/
theorem exists_eq_smul_sub_of_complex [Nonempty I₀] [DecidableEq I₀]
    (M₁ : Matrix I₁ I₀ (MonoidAlgebra ℚ G)) (M₂ : Matrix I₂ I₁ (MonoidAlgebra ℚ G))
    (M₃ : Matrix I₃ I₂ (MonoidAlgebra ℚ G)) (h₂₁ : M₂ * M₁ = 0)
    (haug : ∀ p, MonoidAlgebra.lift ℚ ℚ G 1 (∑ v, M₁ p v) = 0)
    (hconn : ∀ g v, ∃ a, a ᵥ* M₁ = Pi.single v (MonoidAlgebra.of ℚ G g - 1))
    (hne : ∃ g, ι (MonoidAlgebra.of ℚ G g) ≠ 1)
    (hexact : ∀ x, x ᵥ* M₂.map ι = 0 → ∃ u, u ᵥ* M₃.map ι = x)
    (hcard : Fintype.card I₁ + Fintype.card I₃ ≤ Fintype.card I₀ + Fintype.card I₂)
    {V : Type u} [AddCommGroup V] [Module D V] (d : G → V)
    (hd : ∀ g h, d (g * h) = d g + ι (MonoidAlgebra.of ℚ G g) • d h) :
    ∃ v : V, ∀ g, d g = ι (MonoidAlgebra.of ℚ G g) • v - v := by
  classical
  have hmap : ∀ {κ : Type _} [Fintype κ] (a : I₁ → MonoidAlgebra ℚ G)
      (M : Matrix I₁ κ (MonoidAlgebra ℚ G)), (ι ∘ a) ᵥ* M.map ι = ι ∘ (a ᵥ* M) :=
    fun a M => funext fun q => by simp [Matrix.vecMul, dotProduct, map_sum, map_mul]
  set L₁ := (M₁.map ι).vecMulLinear
  have hsurj : Function.Surjective L₁ := by
    obtain ⟨g, hg⟩ := hne
    have hs : ∀ v : I₀, Pi.single v (1 : D) ∈ LinearMap.range L₁ := fun v => by
      obtain ⟨a, ha⟩ := hconn g v
      refine ⟨(ι (MonoidAlgebra.of ℚ G g) - 1)⁻¹ • (ι ∘ a), ?_⟩
      rw [map_smul, show L₁ (ι ∘ a) = _ from hmap a M₁, ha]
      funext w
      rcases eq_or_ne w v with rfl | hw
      · simp only [Pi.smul_apply, Function.comp_apply, Pi.single_eq_same, map_sub, map_one, smul_eq_mul]
        exact inv_mul_cancel₀ (sub_ne_zero.2 hg)
      · simp [hw]
    intro y
    rw [← LinearMap.mem_range, show y = ∑ v, y v • Pi.single v (1 : D) by
      conv_lhs => rw [← Finset.univ_sum_single y]
      simp [← Pi.single_smul]]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (hs v)
  -- the cochain of the crossed homomorphism
  let row : I₁ → MonoidAlgebra ℚ G := fun p => ∑ v, M₁ p v
  let f : (I₁ → D) →ₗ[D] V :=
    { toFun := fun y => ∑ p, y p • fromGroup ι d (row p)
      map_add' := fun y y' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y => by simp [Finset.smul_sum, smul_smul] }
  have hf : ∀ a : I₁ → MonoidAlgebra ℚ G,
      f (ι ∘ a) = fromGroup ι d (∑ v, (a ᵥ* M₁) v) := fun a => by
    have e : ∑ v, (a ᵥ* M₁) v = ∑ p, a p * row p := by
      simp only [Matrix.vecMul, dotProduct, row, Finset.mul_sum]
      exact Finset.sum_comm
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun p _ => (fromGroup_mul ι hd _ _ (haug p)).symm
  have hkill : ∀ y, y ᵥ* M₁.map ι = 0 → f y = 0 := fun y hy => by
    obtain ⟨w, rfl⟩ := exists_vecMul_eq_of_card_le (M₁.map ι) (M₂.map ι) (M₃.map ι)
      (by rw [← Matrix.map_mul, h₂₁, Matrix.map_zero _ (map_zero ι)]) hsurj hexact hcard hy
    have e : w ᵥ* M₂.map ι = ∑ q, w q • (ι ∘ fun p => M₂ q p) := by
      funext p
      simp [Matrix.vecMul, dotProduct]
    rw [e, map_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [map_smul, hf, show (fun p => M₂ q p) ᵥ* M₁ = (M₂ * M₁) q from rfl, h₂₁]
    simp
  obtain ⟨s, hs⟩ := L₁.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hs' : ∀ y, L₁ (s y) = y := fun y => LinearMap.congr_fun hs y
  have hphi : ∀ y, f y = f (s (L₁ y)) := fun y => by
    refine sub_eq_zero.1 ?_
    rw [← map_sub]
    exact hkill _ (show L₁ (y - s (L₁ y)) = 0 by rw [map_sub, hs', sub_self])
  obtain ⟨v₀⟩ := ‹Nonempty I₀›
  refine ⟨f (s (Pi.single v₀ 1)), fun g => ?_⟩
  obtain ⟨a, ha⟩ := hconn g v₀
  have hd1 : d 1 = 0 := by simpa [← one_def] using hd 1 1
  have h1 : f (ι ∘ a) = d g := by
    rw [hf, ha, Finset.sum_pi_single', if_pos (Finset.mem_univ _), map_sub, one_def, MonoidAlgebra.of_apply,
      fromGroup_single, fromGroup_single, hd1, smul_zero, sub_zero, ← one_def, map_one, one_smul]
  rw [← h1, hphi, show L₁ (ι ∘ a) = _ from hmap a M₁, ha,
    show ι ∘ Pi.single v₀ (MonoidAlgebra.of ℚ G g - 1) = (ι (MonoidAlgebra.of ℚ G g) - 1) • Pi.single v₀ (1 : D) by
      funext w
      rcases eq_or_ne w v₀ with rfl | hw
      · simp
      · simp [hw],
    map_smul, map_smul, sub_smul, one_smul]

end VirtualFibring
