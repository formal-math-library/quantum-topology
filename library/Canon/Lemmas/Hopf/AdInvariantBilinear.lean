/-
Ad-invariant bilinear forms on a Hopf algebra: trace forms, products of semi-invariant forms,
group algebras, Sweedler's algebra.
-/
import Canon.Hopf.Clasp
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.AdjointModuleAlgebra
import Canon.Lemmas.Hopf.Clasp
import Canon.Lemmas.Hopf.Sweedler
import Canon.Lemmas.Hopf.TwistForm

/-!
# Ad-invariant bilinear forms

Writing `x ▷ y` for the left adjoint action `Hopf.adjoint k x y = ∑ x₁ * y * S x₂`:

* `Hopf.mul'_map_adjoint_comul`: the adjoint action respects products, in tensor form,
  `∑ (x₁ ▷ a) * (x₂ ▷ b) = x ▷ (a * b)`;
* `Hopf.isAdInvariant₂_compr₂_mul_iff`: the form `(a, b) ↦ T (a * b)` is ad-invariant exactly
  when the linear form `T` is;
* `Hopf.isAdInvariant₂_mul_of_apply_adjoint`: a product `(a, b) ↦ f a * f' b` of linear forms
  that the adjoint action multiplies by linear forms `χ`, `χ'` with `∑ χ x₁ * χ' x₂ = ε x` is
  ad-invariant;
* `Hopf.IsAdInvariant₂.of_adjoin_eq_top`: ad-invariance may be checked on algebra generators;
* `Hopf.isAdInvariant₂_monoidAlgebra_iff`: on a group algebra the ad-invariant bilinear forms are
  those invariant under simultaneous conjugation;
* `Hopf.Sweedler.isAdInvariant₂_iff`: the ad-invariant bilinear forms on Sweedler's algebra;
* `Hopf.IsFactorizable.exists_isClaspForm`: a finite-dimensional factorizable Hopf algebra has an
  ad-invariant clasp form, with or without a ribbon element.
-/

open TensorProduct Coalgebra HopfAlgebra

namespace Hopf

section Semiring

variable {R : Type*} {A : Type*} [CommSemiring R] [Semiring A] [HopfAlgebra R A]

/-- The adjoint action respects products, in tensor form: `∑ (x₁ ▷ a) * (x₂ ▷ b) = x ▷ (a * b)`
(`Hopf.adjoint_mul_right`, evaluated on the coproduct of `x`). -/
theorem mul'_map_adjoint_comul (x a b : A) :
    LinearMap.mul' R A
        (TensorProduct.map ((adjoint R).flip a) ((adjoint R).flip b) (comul (R := R) x)) =
      adjoint R x (a * b) := by
  rw [adjoint_mul_right]
  conv_lhs => rw [← (ℛ R x).eq]
  simp [map_sum]

end Semiring

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The bilinear form `(a, b) ↦ T (a * b)` is ad-invariant exactly when the linear form `T`
is. -/
theorem isAdInvariant₂_compr₂_mul_iff (T : A →ₗ[k] k) :
    IsAdInvariant₂ k ((LinearMap.mul k A).compr₂ T) ↔ IsAdInvariant k T := by
  constructor
  · intro h x a
    have h1 := h.isAdInvariant_flip_one x a
    simpa using h1
  · intro h x a b
    have key : ∀ Q : A ⊗[k] A,
        TensorProduct.lift ((LinearMap.mul k A).compr₂ T) Q = T (LinearMap.mul' k A Q) := by
      intro Q
      induction Q using TensorProduct.induction_on with
      | zero => simp
      | tmul p q => simp
      | add s t hs ht => simp only [map_add, hs, ht]
    rw [key, mul'_map_adjoint_comul, h x (a * b)]
    simp

/-- A product of two semi-invariant linear forms is an ad-invariant bilinear form: if
`f (x ▷ a) = χ x * f a` and `f' (x ▷ b) = χ' x * f' b` for linear forms `χ`, `χ'` with
`∑ χ x₁ * χ' x₂ = ε x`, then `(a, b) ↦ f a * f' b` is ad-invariant. -/
theorem isAdInvariant₂_mul_of_apply_adjoint {f f' χ χ' : A →ₗ[k] k}
    (hf : ∀ x a : A, f (adjoint k x a) = χ x * f a)
    (hf' : ∀ x b : A, f' (adjoint k x b) = χ' x * f' b)
    (hχ : ∀ x : A, LinearMap.mul' k k (TensorProduct.map χ χ' (comul (R := k) x)) =
      counit (R := k) x) :
    IsAdInvariant₂ k ((LinearMap.mul k k).compl₁₂ f f') := by
  intro x a b
  have key : ∀ Q : A ⊗[k] A,
      TensorProduct.lift ((LinearMap.mul k k).compl₁₂ f f')
          (TensorProduct.map ((adjoint k).flip a) ((adjoint k).flip b) Q) =
        LinearMap.mul' k k (TensorProduct.map χ χ' Q) * (f a * f' b) := by
    intro Q
    induction Q using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      simp only [TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.flip_apply,
        LinearMap.compl₁₂_apply, LinearMap.mul_apply', hf, hf', LinearMap.mul'_apply]
      ring
    | add s t hs ht => simp only [map_add, hs, ht, add_mul]
  rw [key, hχ]
  simp

/-- The product `(a, b) ↦ f a * f' b` of two ad-invariant linear forms is an ad-invariant
bilinear form. -/
theorem IsAdInvariant.isAdInvariant₂_mul {f f' : A →ₗ[k] k} (hf : IsAdInvariant k f)
    (hf' : IsAdInvariant k f') : IsAdInvariant₂ k ((LinearMap.mul k k).compl₁₂ f f') := by
  refine isAdInvariant₂_mul_of_apply_adjoint hf hf' fun x => ?_
  have h : LinearMap.mul' k k ∘ₗ
        TensorProduct.map (counit (R := k) (A := A)) (counit (R := k) (A := A)) =
      counit (R := k) (A := A) ∘ₗ (TensorProduct.lid k A).toLinearMap ∘ₗ
        (counit (R := k) (A := A)).rTensor A := by
    ext p q
    simp
  have h1 := LinearMap.congr_fun h (comul (R := k) x)
  simpa using h1

/-- The diagonal adjoint action of a product of two-tensors: acting with `P * (p ⊗ q)` on
`a ⊗ b` is acting with `P` on `(p ▷ a) ⊗ (q ▷ b)`. -/
theorem map_adjoint_mul_tmul (a b p q : A) (P : A ⊗[k] A) :
    TensorProduct.map ((adjoint k).flip a) ((adjoint k).flip b) (P * p ⊗ₜ[k] q) =
      TensorProduct.map ((adjoint k).flip (adjoint k p a)) ((adjoint k).flip (adjoint k q b))
        P := by
  induction P using TensorProduct.induction_on with
  | zero => simp
  | tmul p' q' =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, LinearMap.flip_apply,
      adjoint_mul_left]
  | add s t hs ht => simp only [add_mul, map_add, hs, ht]

/-- Ad-invariance of a bilinear form may be checked on algebra generators: the elements `x` with
`∑ L (x₁ ▷ a, x₂ ▷ b) = ε x * L (a, b)` for all `a` and `b` form a subalgebra. -/
theorem IsAdInvariant₂.of_adjoin_eq_top {L : A →ₗ[k] A →ₗ[k] k} {s : Set A}
    (hs : Algebra.adjoin k s = ⊤)
    (h : ∀ x ∈ s, ∀ a b : A,
      TensorProduct.lift L (TensorProduct.map ((adjoint k).flip a) ((adjoint k).flip b)
        (comul (R := k) x)) = counit (R := k) x * L a b) :
    IsAdInvariant₂ k L := by
  intro x
  have hx : x ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r =>
    intro a b
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.comul_one, map_smul, map_smul,
      map_smul, Bialgebra.counit_one, Algebra.TensorProduct.one_def, TensorProduct.map_tmul,
      TensorProduct.lift.tmul, LinearMap.flip_apply, LinearMap.flip_apply, adjoint_one_left,
      adjoint_one_left, smul_eq_mul, smul_eq_mul, mul_one]
  | add x y _ _ hx hy =>
    intro a b
    rw [map_add, map_add, map_add, hx, hy, map_add, add_mul]
  | mul x y _ _ hx hy =>
    intro a b
    have key : ∀ Q : A ⊗[k] A,
        TensorProduct.lift L (TensorProduct.map ((adjoint k).flip a) ((adjoint k).flip b)
          (comul (R := k) x * Q)) =
        counit (R := k) x *
          TensorProduct.lift L (TensorProduct.map ((adjoint k).flip a) ((adjoint k).flip b) Q) := by
      intro Q
      induction Q using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        rw [map_adjoint_mul_tmul, hx, TensorProduct.map_tmul, TensorProduct.lift.tmul,
          LinearMap.flip_apply, LinearMap.flip_apply]
      | add s t hs ht => simp only [mul_add, map_add, hs, ht]
    rw [Bialgebra.comul_mul, key, hy, Bialgebra.counit_mul, mul_assoc]

section GroupAlgebra

variable {G : Type*} [Group G]

/-- On a group algebra the ad-invariant bilinear forms are those invariant under simultaneous
conjugation: `L (g h g⁻¹, g h' g⁻¹) = L (h, h')` for all group elements. -/
theorem isAdInvariant₂_monoidAlgebra_iff
    (L : MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G →ₗ[k] k) :
    IsAdInvariant₂ k L ↔ ∀ g h h' : G,
      L (MonoidAlgebra.of k G (g * h * g⁻¹)) (MonoidAlgebra.of k G (g * h' * g⁻¹)) =
        L (MonoidAlgebra.of k G h) (MonoidAlgebra.of k G h') := by
  have hcomul : ∀ g : G, comul (R := k) (MonoidAlgebra.of k G g) =
      MonoidAlgebra.of k G g ⊗ₜ[k] MonoidAlgebra.of k G g := fun g =>
    (MonoidAlgebra.isGroupLikeElem_of g).comul_eq_tmul_self
  have hcounit : ∀ g : G, counit (R := k) (MonoidAlgebra.of k G g) = 1 := fun g =>
    (MonoidAlgebra.isGroupLikeElem_of g).counit_eq_one
  constructor
  · intro hL g h h'
    have h1 := hL (MonoidAlgebra.of k G g) (MonoidAlgebra.of k G h) (MonoidAlgebra.of k G h')
    rwa [hcomul, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.flip_apply,
      LinearMap.flip_apply, adjoint_of_of, adjoint_of_of, hcounit, one_mul] at h1
  · intro H x a b
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      rw [hcomul, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.flip_apply,
        LinearMap.flip_apply, hcounit, one_mul]
      induction a using MonoidAlgebra.induction_on with
      | of h =>
        induction b using MonoidAlgebra.induction_on with
        | of h' => rw [adjoint_of_of, adjoint_of_of, H]
        | add b b' hb hb' => rw [map_add, map_add, map_add, hb, hb']
        | smul r b hb => rw [map_smul, map_smul, map_smul, hb]
      | add a a' ha ha' =>
        rw [map_add, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ha, ha']
      | smul r a ha =>
        rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, ha]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add, add_mul]
    | smul r x hx =>
      rw [map_smul, map_smul, map_smul, hx, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]

end GroupAlgebra

namespace Sweedler

variable {R : Type*} [CommRing R]

/-- In Sweedler's algebra `g` acts by conjugation, which changes the sign of the coordinates
along `x` and `g * x`. -/
theorem adjoint_g (a : Sweedler R) :
    adjoint R (g : Sweedler R) a = ⟨a.coeffOne, a.coeffG, -a.coeffX, -a.coeffGX⟩ := by
  rw [adjoint_of_isGroupLikeElem isGroupLikeElem_g, antipode_g]
  ext <;> simp

/-- In Sweedler's algebra `x ▷ a = 2 a_g x`, where `a_g` is the coordinate of `a` along `g`. -/
theorem adjoint_x (a : Sweedler R) :
    adjoint R (x : Sweedler R) a = (2 * a.coeffG) • (x : Sweedler R) := by
  rw [adjoint_apply, comul_x, map_add, adjointAux_tmul, adjointAux_tmul, antipode_g, antipode_x]
  ext <;> simp
  ring

/-- Sweedler's algebra is generated by `g` and `x`. -/
theorem adjoin_g_x : Algebra.adjoin R {(g : Sweedler R), x} = ⊤ := by
  refine eq_top_iff.mpr fun a _ => ?_
  have hg : (g : Sweedler R) ∈ Algebra.adjoin R {(g : Sweedler R), x} :=
    Algebra.subset_adjoin (by simp)
  have hx : (x : Sweedler R) ∈ Algebra.adjoin R {(g : Sweedler R), x} :=
    Algebra.subset_adjoin (by simp)
  rw [eq_sum a, ← g_mul_x]
  exact add_mem (add_mem (add_mem (Subalgebra.smul_mem _ (one_mem _) _)
    (Subalgebra.smul_mem _ hg _)) (Subalgebra.smul_mem _ hx _))
    (Subalgebra.smul_mem _ (mul_mem hg hx) _)

/-- A bilinear form on Sweedler's algebra in coordinates. -/
theorem apply_eq_sum (L : Sweedler R →ₗ[R] Sweedler R →ₗ[R] R) (a b : Sweedler R) :
    L a b =
      a.coeffOne * b.coeffOne * L 1 1 + a.coeffOne * b.coeffG * L 1 g +
        a.coeffOne * b.coeffX * L 1 x + a.coeffOne * b.coeffGX * L 1 gx +
        (a.coeffG * b.coeffOne * L g 1 + a.coeffG * b.coeffG * L g g +
          a.coeffG * b.coeffX * L g x + a.coeffG * b.coeffGX * L g gx) +
        (a.coeffX * b.coeffOne * L x 1 + a.coeffX * b.coeffG * L x g +
          a.coeffX * b.coeffX * L x x + a.coeffX * b.coeffGX * L x gx) +
        (a.coeffGX * b.coeffOne * L gx 1 + a.coeffGX * b.coeffG * L gx g +
          a.coeffGX * b.coeffX * L gx x + a.coeffGX * b.coeffGX * L gx gx) := by
  conv_lhs => rw [eq_sum a, eq_sum b]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The ad-invariant bilinear forms on Sweedler's algebra, over a domain in which `2 ≠ 0`: a
bilinear form `L` is ad-invariant exactly when `x` lies in both of its kernels and
`L (g x, 1) = L (g x, g) = L (1, g x) = L (g, g x) = 0`.  They form the span of the five forms
`(a, b) ↦ a_i b_j` with `i, j ∈ {1, g}` and `(a, b) ↦ a_gx b_gx`. -/
theorem isAdInvariant₂_iff [NoZeroDivisors R] (h2 : (2 : R) ≠ 0)
    (L : Sweedler R →ₗ[R] Sweedler R →ₗ[R] R) :
    IsAdInvariant₂ R L ↔
      (∀ a : Sweedler R, L x a = 0 ∧ L a x = 0) ∧
        L gx 1 = 0 ∧ L gx g = 0 ∧ L 1 gx = 0 ∧ L g gx = 0 := by
  have two : ∀ r : R, r = -r → r = 0 := fun r hr => by
    have h : 2 * r = 0 := by linear_combination hr
    exact (mul_eq_zero.mp h).resolve_left h2
  constructor
  · intro hL
    have hg : ∀ a b : Sweedler R, L (adjoint R g a) (adjoint R g b) = L a b := by
      intro a b
      have h := hL g a b
      rwa [comul_g, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.flip_apply,
        LinearMap.flip_apply, isGroupLikeElem_g.counit_eq_one, one_mul] at h
    have hx : ∀ a b : Sweedler R,
        L (adjoint R x a) (adjoint R g b) + L a (adjoint R x b) = 0 := by
      intro a b
      have h := hL x a b
      rw [comul_x, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.lift.tmul, TensorProduct.lift.tmul, LinearMap.flip_apply,
        LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.flip_apply, adjoint_one_left] at h
      rw [h]
      simp
    have e1 : adjoint R (g : Sweedler R) 1 = 1 := by rw [adjoint_g]; ext <;> simp
    have eg : adjoint R (g : Sweedler R) g = g := by rw [adjoint_g]; ext <;> simp
    have ex : adjoint R (g : Sweedler R) x = -x := by rw [adjoint_g]; ext <;> simp
    have egx : adjoint R (g : Sweedler R) gx = -gx := by rw [adjoint_g]; ext <;> simp
    have hgx0 : L g x = 0 := two _ (by have h := hg g x; rw [eg, ex, map_neg] at h; exact h.symm)
    have hxg0 : L x g = 0 := two _ (by
      have h := hg x g; rw [eg, ex, map_neg, LinearMap.neg_apply] at h; exact h.symm)
    have hxa : ∀ a : Sweedler R, L x a = 0 := by
      intro a
      have h := hx g (adjoint R g a)
      rw [adjoint_x, adjoint_x, ← adjoint_mul_left, g_mul_g, adjoint_one_left, map_smul,
        LinearMap.smul_apply, map_smul, hgx0, smul_zero, add_zero, g_coeffG, mul_one,
        smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left h2
    have hax : ∀ a : Sweedler R, L a x = 0 := by
      intro a
      have h := hx a g
      rw [adjoint_x, adjoint_x, eg, map_smul, LinearMap.smul_apply, hxg0, smul_zero, zero_add,
        map_smul, g_coeffG, mul_one, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left h2
    refine ⟨fun a => ⟨hxa a, hax a⟩, two _ ?_, two _ ?_, two _ ?_, two _ ?_⟩
    · have h := hg gx 1; rw [e1, egx, map_neg, LinearMap.neg_apply] at h; exact h.symm
    · have h := hg gx g; rw [eg, egx, map_neg, LinearMap.neg_apply] at h; exact h.symm
    · have h := hg 1 gx; rw [e1, egx, map_neg] at h; exact h.symm
    · have h := hg g gx; rw [eg, egx, map_neg] at h; exact h.symm
  · rintro ⟨hx, h1, h2', h3, h4⟩
    refine IsAdInvariant₂.of_adjoin_eq_top adjoin_g_x ?_
    intro y hy a b
    rcases hy with rfl | rfl
    · rw [comul_g, TensorProduct.map_tmul, TensorProduct.lift.tmul, LinearMap.flip_apply,
        LinearMap.flip_apply, isGroupLikeElem_g.counit_eq_one, one_mul, adjoint_g, adjoint_g,
        apply_eq_sum L a b, apply_eq_sum L ⟨_, _, _, _⟩ ⟨_, _, _, _⟩]
      simp only [(hx _).1, (hx _).2, h1, h2', h3, h4]
      ring
    · rw [comul_x, map_add, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.lift.tmul, TensorProduct.lift.tmul, LinearMap.flip_apply,
        LinearMap.flip_apply, LinearMap.flip_apply, LinearMap.flip_apply, adjoint_x, adjoint_x,
        map_smul, LinearMap.smul_apply, map_smul, (hx _).1, (hx _).2]
      simp

end Sweedler

section Field

variable {k : Type*} {A : Type*} [Field k] [Ring A] [HopfAlgebra k A] [Module.Finite k A]

/-- A finite-dimensional Hopf algebra over a field with a factorizable universal R-matrix has a
clasp form, the inverse of the contraction with the clasp element, and it is ad-invariant.  No
ribbon element is needed. -/
theorem IsFactorizable.exists_isClaspForm {R : A ⊗[k] A} (hF : IsFactorizable k R) :
    ∃ L : A →ₗ[k] A →ₗ[k] k, IsClaspForm k R L ∧ IsAdInvariant₂ k L := by
  have hR := hF.toIsUniversalRMatrix
  have hbij : Function.Bijective
      (contractSnd k (TensorProduct.comm k A A (claspElement k R))) := by
    have h3 : (fun f : Module.Dual k A =>
        TensorProduct.lid k A (f.rTensor A (claspElement k R))) =
        contractSnd k (TensorProduct.comm k A A (claspElement k R)) :=
      funext fun f => (contractSnd_comm _ f).symm
    rw [← h3]
    exact hF.bijective_lid_rTensor_claspElement hR
  let e : Module.Dual k A ≃ₗ[k] A :=
    LinearEquiv.ofBijective (contractSnd k (TensorProduct.comm k A A (claspElement k R))) hbij
  have he : ∀ f, e f = TensorProduct.lid k A (f.rTensor A (claspElement k R)) :=
    fun f => contractSnd_comm _ f
  exact ⟨(e.symm.toLinearMap : A →ₗ[k] A →ₗ[k] k), isClaspForm_symm e he,
    hR.isAdInvariant₂_symm e he⟩

end Field

end Hopf
