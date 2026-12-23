/-
The substitutions of generators between Rouquier's 2-Kac–Moody algebra and the 2-category of
Khovanov and Lauda.
-/
import Canon.KacMoody.TwoCategory
import Canon.KacMoody.Grading
import Canon.Lemmas.Bicategory.PresentedSubst
import Canon.Lemmas.KLR.Basic
import Canon.Lemmas.KacMoody.Brundan.Images

/-!
# The two substitutions behind Brundan's isomorphism

The 2-categories `KacMoody.A` and `KacMoody.U` have the same objects, the same 1-morphisms and
the same generators `dot`, `cross`, `unit`, `counit`; they differ in their further generators.
The assignments `KacMoody.imgAU` and `KacMoody.imgUA` of spans of diagrams to the generators
keep the common generators: they are of the form `KacMoody.Gen.substEx θ`. This file shows
that the substitution `PresentedBicategory.subst` along such an assignment fixes the diagrams
of common generators, hence sends the common relations `KacMoody.coreRel` to themselves, and
that `imgAU` and `imgUA` are homogeneous of the degrees of the generators.
-/

universe u v w w' w''

open PresentedBicategory

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X]

section SubstEx

variable {k : Type w} [CommRing k] {α : I → X} {Ex : Type w'} {Ex' : Type w''}

/-- The assignment on generators that keeps the dots, crossings, units and counits and
replaces the further generator `e` by the span of diagrams `θ e`. -/
def Gen.substEx (θ : Ex → PreCell k (Letter I) (Gen I X Ex')) :
    Gen I X Ex → PreCell k (Letter I) (Gen I X Ex')
  | Sum.inl p => FreeAlgebra.ι k ([], Sum.inl p, [])
  | Sum.inr (Sum.inl p) => FreeAlgebra.ι k ([], Sum.inr (Sum.inl p), [])
  | Sum.inr (Sum.inr (Sum.inl p)) => FreeAlgebra.ι k ([], Sum.inr (Sum.inr (Sum.inl p)), [])
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) =>
      FreeAlgebra.ι k ([], Sum.inr (Sum.inr (Sum.inr (Sum.inl p))), [])
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr e))) => θ e

variable (θ : Ex → PreCell k (Letter I) (Gen I X Ex'))

/-- The substitution keeps dots. -/
@[simp]
theorem subst_substEx_gen_dot (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    subst (Gen.substEx θ) (gen k α lam u (Gen.dot i) v) = gen k α lam u (Gen.dot i) v := by
  simp [gen, Gen.dot, Gen.substEx]

/-- The substitution keeps crossings. -/
@[simp]
theorem subst_substEx_gen_cross (lam : X) (u : List (Letter I)) (i j : I)
    (v : List (Letter I)) :
    subst (Gen.substEx θ) (gen k α lam u (Gen.cross i j) v) = gen k α lam u (Gen.cross i j) v := by
  simp [gen, Gen.cross, Gen.substEx]

/-- The substitution keeps units. -/
@[simp]
theorem subst_substEx_gen_unit (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    subst (Gen.substEx θ) (gen k α lam u (Gen.unit i) v) = gen k α lam u (Gen.unit i) v := by
  simp [gen, Gen.unit, Gen.substEx]

/-- The substitution keeps counits. -/
@[simp]
theorem subst_substEx_gen_counit (lam : X) (u : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    subst (Gen.substEx θ) (gen k α lam u (Gen.counit i) v) = gen k α lam u (Gen.counit i) v := by
  simp [gen, Gen.counit, Gen.substEx]

/-- The substitution keeps the sideways crossing `σ_ij`. -/
@[simp]
theorem subst_substEx_sigma (lam : X) (i j : I) :
    subst (Gen.substEx θ) (sigma k α lam i j) = sigma k α lam i j := by
  simp [sigma]

/-- The substitution sends every common relation to the common relation of the same shape. -/
theorem subst_substEx_mem_coreRel (Q : I → I → MvPolynomial (Fin 2) k) {lam : X}
    {x y : List (Letter I)} {ρ : PreCell k (Letter I) (Gen I X Ex)}
    (hρ : ρ ∈ coreRel k α Q lam x y) :
    subst (Gen.substEx θ) ρ ∈ coreRel k α Q lam x y := by
  rcases hρ with ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, j, l, hil, rfl, rfl, rfl⟩ |
    ⟨i, j, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩
  · exact Or.inl ⟨i, j, rfl, rfl, by simp [KLRAlgebra.map_evalTwo]⟩
  · exact Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, by simp⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, j, hij, rfl, rfl, by simp⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by simp⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl, rfl, by simp⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, l, hil, rfl, rfl, by simp⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, rfl, rfl, by simp [KLRAlgebra.map_divDiff]⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, rfl, rfl, by simp⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, rfl, rfl, by simp⟩)))))))

variable {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {regEx' : Ex' → X} {domEx' codEx' : Ex' → List (Letter I)}

/-- The assignment `Gen.substEx θ` gives spans of diagrams between the words of the generators,
when `θ` does so for the further generators. -/
theorem substEx_mem_cells
    (hθ : ∀ e, θ e ∈ cells k (act α) (Gen.reg regEx') (Gen.dom domEx') (Gen.cod codEx')
      (regEx e) (domEx e) (codEx e)) (g : Gen I X Ex) :
    Gen.substEx θ g ∈ cells k (act α) (Gen.reg regEx') (Gen.dom domEx') (Gen.cod codEx')
      (Gen.reg regEx g) (Gen.dom domEx g) (Gen.cod codEx g) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | e
  · exact gen_dot_mem_cells lam [] i []
  · exact gen_cross_mem_cells lam [] i j []
  · exact gen_unit_mem_cells lam [] i []
  · exact gen_counit_mem_cells lam [] i []
  · exact hθ e

/-- The assignment `Gen.substEx θ` is homogeneous of the degrees of the generators, when `θ`
is so for the further generators. -/
theorem substEx_mem_homogeneousPart (C : QuantumGroup.CartanDatum I) (h : I → X →+ ℤ)
    {exDeg : Ex → ℤ} {exDeg' : Ex' → ℤ}
    (hθ : ∀ e, θ e ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg') (exDeg e))
    (g : Gen I X Ex) :
    Gen.substEx θ g ∈ PreCell.homogeneousPart k (Gen.deg C h exDeg') (Gen.deg C h exDeg g) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | e
  · exact ι_mem_homogeneousPart (([], Sum.inl (i, lam), []) : Layer (Letter I) (Gen I X Ex'))
  · exact ι_mem_homogeneousPart
      (([], Sum.inr (Sum.inl (i, j, lam)), []) : Layer (Letter I) (Gen I X Ex'))
  · exact ι_mem_homogeneousPart
      (([], Sum.inr (Sum.inr (Sum.inl (i, lam))), []) : Layer (Letter I) (Gen I X Ex'))
  · exact ι_mem_homogeneousPart
      (([], Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))), []) :
        Layer (Letter I) (Gen I X Ex'))
  · exact hθ e

end SubstEx

section Brundan

variable {k : Type w} [CommRing k] {α : I → X} {h : I → X →+ ℤ} {c : X → I → kˣ}

/-- The assignment `imgAU` keeps the common generators. -/
theorem imgAU_eq_substEx :
    imgAU k α h c = Gen.substEx fun e => imgAU k α h c (Gen.extra e) := by
  funext g
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | e <;> rfl

/-- The assignment `imgUA` keeps the common generators. -/
theorem imgUA_eq_substEx :
    imgUA k α h c = Gen.substEx fun e => imgUA k α h c (Gen.extra e) := by
  funext g
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | e <;> rfl

/-- The substitution along `imgAU` sends every common relation to the common relation of the
same shape. -/
theorem subst_imgAU_mem_coreRel (Q : I → I → MvPolynomial (Fin 2) k) {lam : X}
    {x y : List (Letter I)} {ρ : PreCell k (Letter I) (Gen I X (InvGen h))}
    (hρ : ρ ∈ coreRel k α Q lam x y) :
    subst (imgAU k α h c) ρ ∈ coreRel k α Q lam x y := by
  rw [imgAU_eq_substEx]
  exact subst_substEx_mem_coreRel _ Q hρ

/-- The substitution along `imgUA` sends every common relation to the common relation of the
same shape. -/
theorem subst_imgUA_mem_coreRel (Q : I → I → MvPolynomial (Fin 2) k) {lam : X}
    {x y : List (Letter I)} {ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))}
    (hρ : ρ ∈ coreRel k α Q lam x y) :
    subst (imgUA k α h c) ρ ∈ coreRel k α Q lam x y := by
  rw [imgUA_eq_substEx]
  exact subst_substEx_mem_coreRel _ Q hρ

/-- The substitution along `imgAU` keeps dots. -/
@[simp]
theorem subst_imgAU_gen_dot (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    subst (imgAU k α h c) (gen k α lam u (Gen.dot i) v) = gen k α lam u (Gen.dot i) v := by
  rw [imgAU_eq_substEx, subst_substEx_gen_dot]

/-- The substitution along `imgAU` keeps crossings. -/
@[simp]
theorem subst_imgAU_gen_cross (lam : X) (u : List (Letter I)) (i j : I)
    (v : List (Letter I)) :
    subst (imgAU k α h c) (gen k α lam u (Gen.cross i j) v) = gen k α lam u (Gen.cross i j) v := by
  rw [imgAU_eq_substEx, subst_substEx_gen_cross]

/-- The substitution along `imgAU` keeps units. -/
@[simp]
theorem subst_imgAU_gen_unit (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    subst (imgAU k α h c) (gen k α lam u (Gen.unit i) v) = gen k α lam u (Gen.unit i) v := by
  rw [imgAU_eq_substEx, subst_substEx_gen_unit]

/-- The substitution along `imgAU` keeps counits. -/
@[simp]
theorem subst_imgAU_gen_counit (lam : X) (u : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    subst (imgAU k α h c) (gen k α lam u (Gen.counit i) v) = gen k α lam u (Gen.counit i) v := by
  rw [imgAU_eq_substEx, subst_substEx_gen_counit]

/-- The substitution along `imgAU` keeps the sideways crossing `σ_ij`. -/
@[simp]
theorem subst_imgAU_sigma (lam : X) (i j : I) :
    subst (imgAU k α h c) (sigma k α lam i j) = sigma k α lam i j := by
  rw [imgAU_eq_substEx, subst_substEx_sigma]

/-- The substitution along `imgAU` replaces a further generator of `A` by its image, with the
words on its two sides. -/
theorem subst_imgAU_extra (u : List (Letter I)) (e : InvGen h) (v : List (Letter I)) :
    subst (imgAU k α h c) (FreeAlgebra.ι k (u, Gen.extra e, v)) =
      whisk k u v (imgAU k α h c (Gen.extra e)) := by
  rw [subst_ι]

/-- The substitution along `imgUA` keeps dots. -/
@[simp]
theorem subst_imgUA_gen_dot (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    subst (imgUA k α h c) (gen k α lam u (Gen.dot i) v) = gen k α lam u (Gen.dot i) v := by
  rw [imgUA_eq_substEx, subst_substEx_gen_dot]

/-- The substitution along `imgUA` keeps crossings. -/
@[simp]
theorem subst_imgUA_gen_cross (lam : X) (u : List (Letter I)) (i j : I)
    (v : List (Letter I)) :
    subst (imgUA k α h c) (gen k α lam u (Gen.cross i j) v) = gen k α lam u (Gen.cross i j) v := by
  rw [imgUA_eq_substEx, subst_substEx_gen_cross]

/-- The substitution along `imgUA` keeps units. -/
@[simp]
theorem subst_imgUA_gen_unit (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    subst (imgUA k α h c) (gen k α lam u (Gen.unit i) v) = gen k α lam u (Gen.unit i) v := by
  rw [imgUA_eq_substEx, subst_substEx_gen_unit]

/-- The substitution along `imgUA` keeps counits. -/
@[simp]
theorem subst_imgUA_gen_counit (lam : X) (u : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    subst (imgUA k α h c) (gen k α lam u (Gen.counit i) v) = gen k α lam u (Gen.counit i) v := by
  rw [imgUA_eq_substEx, subst_substEx_gen_counit]

/-- The substitution along `imgUA` replaces a cup `η'` by its image, with the words on its two
sides. -/
theorem subst_imgUA_gen_lunit (lam : X) (u : List (Letter I)) (i : I) (v : List (Letter I)) :
    subst (imgUA k α h c) (gen k α lam u (Gen.lunit i) v) =
      whisk k u v (imgUA k α h c (Gen.lunit i (wordAct (act α) v lam))) := by
  rw [gen, subst_ι]

/-- The substitution along `imgUA` replaces a cap `ε'` by its image, with the words on its two
sides. -/
theorem subst_imgUA_gen_lcounit (lam : X) (u : List (Letter I)) (i : I)
    (v : List (Letter I)) :
    subst (imgUA k α h c) (gen k α lam u (Gen.lcounit i) v) =
      whisk k u v (imgUA k α h c (Gen.lcounit i (wordAct (act α) v lam))) := by
  rw [gen, subst_ι]

variable {C : QuantumGroup.CartanDatum I}

/-- The images of the further generators of `A` are homogeneous of the degrees of these
generators. -/
theorem imgAU_extra_mem_homogeneousPart (hα : ∀ i j, h i (α j) = C.cartan i j) (e : InvGen h) :
    imgAU k α h c (Gen.extra e) ∈
      PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) (invDeg C h e) := by
  rcases e with ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, n⟩ | ⟨⟨i, lam⟩, n⟩
  · by_cases hij : i = j
    · subst hij
      rw [imgAU_psi_self]
      exact neg_mem (sigma'_mem_homogeneousPart hα lam i i)
    · rw [imgAU_psi_of_ne hij]
      exact sigma'_mem_homogeneousPart hα lam i j
  · rw [imgAU_phi]
    refine Submodule.sum_mem _ fun f hf => ?_
    have hf' : f < (h i lam).toNat - n := Finset.mem_range.1 hf
    have hn := n.2
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (ccwBubble_mem_homogeneousPart c lam i f) (gen_lunit_mem_homogeneousPart lam [] i []))
      (pow_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [] i [(-1, i)]) _)) ?_
    have h1 : (((h i lam).toNat - 1 - (n : ℕ) - f : ℕ) : ℤ) = h i lam - 1 - (n : ℕ) - f := by
      omega
    simp only [wordAct_nil, invDeg, h1]
    ring
  · rw [imgAU_chi]
    refine Submodule.sum_mem _ fun g hg => ?_
    have hg' : g < (-h i lam).toNat - n := Finset.mem_range.1 hg
    have hn := n.2
    refine mem_homogeneousPart_of_eq (mul_mem_homogeneousPart (mul_mem_homogeneousPart
      (pow_mem_homogeneousPart
        (gen_dot_mem_homogeneousPart C h (leftDeg C h) lam [(-1, i)] i []) _)
      (gen_lcounit_mem_homogeneousPart lam [] i [])) (cwBubble_mem_homogeneousPart c lam i g)) ?_
    have h1 : (((-h i lam).toNat - 1 - (n : ℕ) - g : ℕ) : ℤ) = -h i lam - 1 - (n : ℕ) - g := by
      omega
    simp only [wordAct_nil, invDeg, h1]
    ring

/-- The images of the cups and caps of the second duality of `U` are homogeneous of the
degrees of these generators. -/
theorem imgUA_extra_mem_homogeneousPart (e : LeftGen I X) :
    imgUA k α h c (Gen.extra e) ∈
      PreCell.homogeneousPart k (Gen.deg C h (invDeg C h)) (leftDeg C h e) := by
  rcases e with ⟨i, lam⟩ | ⟨i, lam⟩
  · by_cases hd : 0 < h i lam
    · have e1 := imgUA_lunit_of_pos (k := k) (α := α) (c := c) i lam hd
      rw [Gen.lunit] at e1
      rw [e1]
      refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq
        (phi_mem_homogeneousPart lam i _) ?_)
      have h1 : (((h i lam).toNat - 1 : ℕ) : ℤ) = h i lam - 1 := by omega
      simp only [leftDeg, h1]
      ring
    · have e1 := imgUA_lunit_of_nonpos (k := k) (α := α) (c := c) i lam (not_lt.1 hd)
      rw [Gen.lunit] at e1
      rw [e1]
      refine neg_mem (Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq
        (mul_mem_homogeneousPart (mul_mem_homogeneousPart
          (gen_unit_mem_homogeneousPart C h (invDeg C h) lam [] i [])
          (pow_mem_homogeneousPart
            (gen_dot_mem_homogeneousPart C h (invDeg C h) lam [(-1, i)] i []) _))
          (psi_mem_homogeneousPart lam i i)) ?_))
      have h1 : (((-h i lam).toNat : ℕ) : ℤ) = -h i lam := by omega
      simp only [wordAct_nil, leftDeg, h1]
      ring
  · by_cases hd : h i lam < 0
    · have e1 := imgUA_lcounit_of_neg (k := k) (α := α) (c := c) i lam hd
      rw [Gen.lcounit] at e1
      rw [e1]
      refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq
        (chi_mem_homogeneousPart lam i _) ?_)
      have h1 : (((-h i lam).toNat - 1 : ℕ) : ℤ) = -h i lam - 1 := by omega
      simp only [leftDeg, h1]
      ring
    · have e1 := imgUA_lcounit_of_nonneg (k := k) (α := α) (c := c) i lam (not_lt.1 hd)
      rw [Gen.lcounit] at e1
      rw [e1]
      refine Submodule.smul_mem _ _ (mem_homogeneousPart_of_eq
        (mul_mem_homogeneousPart (mul_mem_homogeneousPart (psi_mem_homogeneousPart lam i i)
          (pow_mem_homogeneousPart
            (gen_dot_mem_homogeneousPart C h (invDeg C h) lam [] i [(-1, i)]) _))
          (gen_counit_mem_homogeneousPart C h (invDeg C h) lam [] i [])) ?_)
      have h1 : (((h i lam).toNat : ℕ) : ℤ) = h i lam := by omega
      simp only [wordAct_nil, leftDeg, h1]
      ring

/-- Every generator of `A` goes to a homogeneous span of diagrams of `U` of its degree. -/
theorem imgAU_mem_homogeneousPart (hα : ∀ i j, h i (α j) = C.cartan i j)
    (g : Gen I X (InvGen h)) :
    imgAU k α h c g ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h))
      (Gen.deg C h (invDeg C h) g) := by
  rw [imgAU_eq_substEx]
  exact substEx_mem_homogeneousPart _ C h (imgAU_extra_mem_homogeneousPart hα) g

/-- Every generator of `U` goes to a homogeneous span of diagrams of `A` of its degree. -/
theorem imgUA_mem_homogeneousPart (g : Gen I X (LeftGen I X)) :
    imgUA k α h c g ∈ PreCell.homogeneousPart k (Gen.deg C h (invDeg C h))
      (Gen.deg C h (leftDeg C h) g) := by
  rw [imgUA_eq_substEx]
  exact substEx_mem_homogeneousPart _ C h imgUA_extra_mem_homogeneousPart g

end Brundan

end KacMoody
