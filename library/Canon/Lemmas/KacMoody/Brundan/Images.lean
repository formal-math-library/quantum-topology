/-
The images of the generating 2-morphisms under the two 2-functors between the 2-Kac–Moody
algebra of Rouquier and the 2-category of Khovanov and Lauda.
-/
import Canon.KacMoody.TwoCategory

/-!
# Brundan's isomorphism: the images of the generators

The 2-categories `KacMoody.A` (Rouquier) and `KacMoody.U` (Khovanov–Lauda, in Brundan's
normalisation) have the same objects and the same 1-morphisms, and they share the dots, the
crossings and the unit and counit of the duality in which `F_i` is right dual to `E_i`. The
isomorphism between them and its inverse are therefore determined by the images of the other
generating 2-morphisms. With `d = ⟨h_i, λ⟩`:

* `KacMoody.imgAU` sends the generators of `A` to spans of diagrams of `U`: `ψ_{ij,λ}` goes to
  the sideways crossing `σ'_{ij,λ}` when `i ≠ j` and to `-σ'_{ii,λ}` when `i = j`; `φ_{i,λ,n}`
  goes to the sum over `f < d - n` of a counterclockwise bubble of degree `f`, the cup `η'` and
  `d - 1 - n - f` dots; `χ_{i,λ,n}` goes to the sum over `g < -d - n` of `-d - 1 - n - g` dots,
  the cap `ε'` and a clockwise bubble of degree `g`.
* `KacMoody.imgUA` sends the generators of `U` to spans of diagrams of `A`: the cup `η'_{i,λ}`
  goes to `c φ_{i,λ,d-1}` when `d > 0` and to `-c (η ; x^{-d} ; ψ_{ii,λ})` when `d ≤ 0`; the
  cap `ε'_{i,λ}` goes to `c⁻¹ χ_{i,λ,-d-1}` when `d < 0` and to `c⁻¹ (ψ_{ii,λ} ; x^d ; ε)`
  when `d ≥ 0`, where `c = c lam i`.

Both assignments respect the regions, sources and targets of the generators
(`KacMoody.imgAU_mem_cells`, `KacMoody.imgUA_mem_cells`).
-/

universe u v w

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (c : X → I → kˣ)

open Classical in
/-- The image in the 2-category of Khovanov and Lauda of a generating 2-morphism of Rouquier's
2-category, as a span of diagrams over the region of the generator: dots, crossings, units and
counits go to themselves, `ψ_{ij,λ}` to `σ'_{ij,λ}` (`i ≠ j`) or `-σ'_{ii,λ}`, and, with
`d = ⟨h_i, λ⟩`, `φ_{i,λ,n}` to `∑_{f < d - n} [f]⁻ ; η' ; x^{d-1-n-f}` and `χ_{i,λ,n}` to
`∑_{g < -d - n} x^{-d-1-n-g} ; ε' ; [g]⁺`, where `[f]⁻` and `[g]⁺` are the bubbles
`KacMoody.ccwBubble` and `KacMoody.cwBubble` in the region `λ`. -/
noncomputable def imgAU : Gen I X (InvGen h) → PreCell k (Letter I) (Gen I X (LeftGen I X))
  | Sum.inl (i, lam) => gen k α lam [] (Gen.dot i) []
  | Sum.inr (Sum.inl (i, j, lam)) => gen k α lam [] (Gen.cross i j) []
  | Sum.inr (Sum.inr (Sum.inl (i, lam))) => gen k α lam [] (Gen.unit i) []
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))) => gen k α lam [] (Gen.counit i) []
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, lam))))) =>
      if i = j then -sigma' k α lam i j else sigma' k α lam i j
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(i, lam), n⟩))))) =>
      ∑ f ∈ Finset.range ((h i lam).toNat - n),
        ccwBubble k α h c lam i f * gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - n - f)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(i, lam), n⟩))))) =>
      ∑ g ∈ Finset.range ((-h i lam).toNat - n),
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - n - g) *
          gen k α lam [] (Gen.lcounit i) [] * cwBubble k α h c lam i g

/-- The image in Rouquier's 2-category of a generating 2-morphism of the 2-category of
Khovanov and Lauda, as a span of diagrams over the region of the generator: dots, crossings,
units and counits go to themselves and, with `d = ⟨h_i, λ⟩` and `c = c lam i`, the cup
`η'_{i,λ}` goes to `c φ_{i,λ,d-1}` if `d > 0` and to `-c (η ; x^{-d} ; ψ_{ii,λ})` otherwise,
and the cap `ε'_{i,λ}` goes to `c⁻¹ χ_{i,λ,-d-1}` if `d < 0` and to
`c⁻¹ (ψ_{ii,λ} ; x^d ; ε)` otherwise. -/
noncomputable def imgUA : Gen I X (LeftGen I X) → PreCell k (Letter I) (Gen I X (InvGen h))
  | Sum.inl (i, lam) => gen k α lam [] (Gen.dot i) []
  | Sum.inr (Sum.inl (i, j, lam)) => gen k α lam [] (Gen.cross i j) []
  | Sum.inr (Sum.inr (Sum.inl (i, lam))) => gen k α lam [] (Gen.unit i) []
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))) => gen k α lam [] (Gen.counit i) []
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam))))) =>
      if hd : 0 < h i lam then
        (c lam i : k) • phi k h lam i ⟨(h i lam).toNat - 1, by omega⟩
      else
        -((c lam i : k) • (gen k α lam [] (Gen.unit i) [] *
          gen k α lam [(-1, i)] (Gen.dot i) [] ^ (-h i lam).toNat * psi k h lam i i))
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, lam))))) =>
      if hd : h i lam < 0 then
        (((c lam i)⁻¹ : kˣ) : k) • chi k h lam i ⟨(-h i lam).toNat - 1, by omega⟩
      else
        (((c lam i)⁻¹ : kˣ) : k) • (psi k h lam i i *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ (h i lam).toNat *
          gen k α lam [] (Gen.counit i) [])

section Values

variable {k α h c}

/-- For `i ≠ j`, the generator `ψ_{ij,λ}` goes to the sideways crossing `σ'_{ij,λ}`. -/
theorem imgAU_psi_of_ne {i j : I} (hij : i ≠ j) (lam : X) :
    imgAU k α h c (Gen.extra (Sum.inl (i, j, lam))) = sigma' k α lam i j :=
  if_neg hij

/-- The generator `ψ_{ii,λ}` goes to `-σ'_{ii,λ}`. -/
theorem imgAU_psi_self (i : I) (lam : X) :
    imgAU k α h c (Gen.extra (Sum.inl (i, i, lam))) = -sigma' k α lam i i :=
  if_pos rfl

/-- The generator `φ_{i,λ,n}` goes to `∑_{f < d - n} [f]⁻ ; η' ; x^{d-1-n-f}`. -/
theorem imgAU_phi (i : I) (lam : X) (n : Fin (h i lam).toNat) :
    imgAU k α h c (Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), n⟩))) =
      ∑ f ∈ Finset.range ((h i lam).toNat - n),
        ccwBubble k α h c lam i f * gen k α lam [] (Gen.lunit i) [] *
          gen k α lam [] (Gen.dot i) [(-1, i)] ^ ((h i lam).toNat - 1 - n - f) := rfl

/-- The generator `χ_{i,λ,n}` goes to `∑_{g < -d - n} x^{-d-1-n-g} ; ε' ; [g]⁺`. -/
theorem imgAU_chi (i : I) (lam : X) (n : Fin (-h i lam).toNat) :
    imgAU k α h c (Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), n⟩))) =
      ∑ g ∈ Finset.range ((-h i lam).toNat - n),
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ ((-h i lam).toNat - 1 - n - g) *
          gen k α lam [] (Gen.lcounit i) [] * cwBubble k α h c lam i g := rfl

/-- In a region with `⟨h_i, λ⟩ > 0` the cup `η'_{i,λ}` goes to `c φ_{i,λ,d-1}`. -/
theorem imgUA_lunit_of_pos (i : I) (lam : X) (hd : 0 < h i lam) :
    imgUA k α h c (Gen.lunit i lam) =
      (c lam i : k) • phi k h lam i ⟨(h i lam).toNat - 1, by omega⟩ :=
  dif_pos hd

/-- In a region with `⟨h_i, λ⟩ ≤ 0` the cup `η'_{i,λ}` goes to `-c (η ; x^{-d} ; ψ_{ii,λ})`. -/
theorem imgUA_lunit_of_nonpos (i : I) (lam : X) (hd : h i lam ≤ 0) :
    imgUA k α h c (Gen.lunit i lam) =
      -((c lam i : k) • (gen k α lam [] (Gen.unit i) [] *
        gen k α lam [(-1, i)] (Gen.dot i) [] ^ (-h i lam).toNat * psi k h lam i i)) :=
  dif_neg (not_lt.2 hd)

/-- In a region with `⟨h_i, λ⟩ < 0` the cap `ε'_{i,λ}` goes to `c⁻¹ χ_{i,λ,-d-1}`. -/
theorem imgUA_lcounit_of_neg (i : I) (lam : X) (hd : h i lam < 0) :
    imgUA k α h c (Gen.lcounit i lam) =
      (((c lam i)⁻¹ : kˣ) : k) • chi k h lam i ⟨(-h i lam).toNat - 1, by omega⟩ :=
  dif_pos hd

/-- In a region with `⟨h_i, λ⟩ ≥ 0` the cap `ε'_{i,λ}` goes to `c⁻¹ (ψ_{ii,λ} ; x^d ; ε)`. -/
theorem imgUA_lcounit_of_nonneg (i : I) (lam : X) (hd : 0 ≤ h i lam) :
    imgUA k α h c (Gen.lcounit i lam) =
      (((c lam i)⁻¹ : kˣ) : k) • (psi k h lam i i *
        gen k α lam [] (Gen.dot i) [(-1, i)] ^ (h i lam).toNat *
        gen k α lam [] (Gen.counit i) []) :=
  dif_neg (not_lt.2 hd)

end Values

/-- The image of a generator of Rouquier's 2-category is a span of diagrams of the 2-category
of Khovanov and Lauda, over the region of the generator, from its source to its target. -/
theorem imgAU_mem_cells (g : Gen I X (InvGen h)) :
    imgAU k α h c g ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (Gen.reg (invReg h) g) (Gen.dom (invDom h) g) (Gen.cod (invCod h) g) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ |
    ⟨⟨i, lam⟩, n⟩
  · exact gen_dot_mem_cells lam [] i []
  · exact gen_cross_mem_cells lam [] i j []
  · exact gen_unit_mem_cells lam [] i []
  · exact gen_counit_mem_cells lam [] i []
  · by_cases hij : i = j
    · subst hij
      have e := imgAU_psi_self (k := k) (α := α) (h := h) (c := c) i lam
      rw [Gen.extra] at e
      rw [e]
      exact neg_mem (sigma'_mem_cells lam i i)
    · have e := imgAU_psi_of_ne (k := k) (α := α) (h := h) (c := c) hij lam
      rw [Gen.extra] at e
      rw [e]
      exact sigma'_mem_cells lam i j
  · exact Submodule.sum_mem _ fun f _ => mul_mem_cells
      (mul_mem_cells (ccwBubble_mem_cells h c lam i f) (gen_lunit_mem_cells lam [] i []))
      (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _)
  · exact Submodule.sum_mem _ fun g _ => mul_mem_cells
      (mul_mem_cells (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _)
        (gen_lcounit_mem_cells lam [] i [])) (cwBubble_mem_cells h c lam i g)

/-- The image of a generator of the 2-category of Khovanov and Lauda is a span of diagrams of
Rouquier's 2-category, over the region of the generator, from its source to its target. -/
theorem imgUA_mem_cells (g : Gen I X (LeftGen I X)) :
    imgUA k α h c g ∈ cells k (act α) (Gen.reg (invReg h)) (Gen.dom (invDom h))
      (Gen.cod (invCod h)) (Gen.reg leftReg g) (Gen.dom leftDom g) (Gen.cod leftCod g) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · exact gen_dot_mem_cells lam [] i []
  · exact gen_cross_mem_cells lam [] i j []
  · exact gen_unit_mem_cells lam [] i []
  · exact gen_counit_mem_cells lam [] i []
  · by_cases hd : 0 < h i lam
    · have e := imgUA_lunit_of_pos (k := k) (α := α) (c := c) i lam hd
      rw [Gen.lunit, Gen.extra] at e
      rw [e]
      exact Submodule.smul_mem _ _ (phi_mem_cells h lam i _)
    · have e := imgUA_lunit_of_nonpos (k := k) (α := α) (c := c) i lam (not_lt.1 hd)
      rw [Gen.lunit, Gen.extra] at e
      rw [e]
      exact neg_mem (Submodule.smul_mem _ _ (mul_mem_cells (mul_mem_cells
        (gen_unit_mem_cells lam [] i []) (pow_mem_cells (gen_dot_mem_cells lam [(-1, i)] i []) _))
        (psi_mem_cells h lam i i)))
  · by_cases hd : h i lam < 0
    · have e := imgUA_lcounit_of_neg (k := k) (α := α) (c := c) i lam hd
      rw [Gen.lcounit, Gen.extra] at e
      rw [e]
      exact Submodule.smul_mem _ _ (chi_mem_cells h lam i _)
    · have e := imgUA_lcounit_of_nonneg (k := k) (α := α) (c := c) i lam (not_lt.1 hd)
      rw [Gen.lcounit, Gen.extra] at e
      rw [e]
      exact Submodule.smul_mem _ _ (mul_mem_cells (mul_mem_cells (psi_mem_cells h lam i i)
        (pow_mem_cells (gen_dot_mem_cells lam [] i [(-1, i)]) _))
        (gen_counit_mem_cells lam [] i []))

end KacMoody
