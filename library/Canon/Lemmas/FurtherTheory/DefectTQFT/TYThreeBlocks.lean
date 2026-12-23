import Canon.Lemmas.DefectTQFT.TuraevViro.SphericalFusion
import Canon.Lemmas.FurtherTheory.DefectTQFT.AssociatorBlocks
import Canon.Lemmas.FurtherTheory.DefectTQFT.TYThree

/-!
# Closed diagrams in a category without multiplicities

Where the spaces of triangles are lines and the inner edges are determined the associator is an
F-symbol, and its closed diagram an F-symbol divided by a dimension.  In a Tambara–Yamagami category
this gives a value that tells the associator from its inverse.

## Main results

* `FurtherTheory.AssociatorBlocks.hom_tree_eq`, `FurtherTheory.AssociatorBlocks.inv_tree_eq`: the
  associator and its inverse on trees.
* `FurtherTheory.AssociatorBlocks.trace_hom_pairs`,
  `FurtherTheory.AssociatorBlocks.trace_inv_pairs`: their closed diagrams.
* `FurtherTheory.TYThree.repr_neg_eq_exp`, `FurtherTheory.TYThree.repr_pos_eq_exp`: the values of
  the two tetrahedra of Barrett and Westbury's model.
-/

open CategoryTheory MonoidalCategory TensorNetwork StateSum FSymbol
open scoped TensorProduct

universe w v u uS

noncomputable section

namespace FurtherTheory.AssociatorBlocks

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsAdditiveSpherical k C] {S : Type uS} [Fintype S] {N : S → S → S → Prop}
  (R : Realization k C N)

/-- A channel has a basis vector. -/
theorem nonempty_index {s t u : S} (h : N s t u) :
    Nonempty (Fin (Module.finrank k (R.X u ⟶ R.X s ⊗ R.X t))) := by
  have := IsAdditiveSpherical.finite_hom (k := k) (R.X u) (R.X s ⊗ R.X t)
  refine Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero fun h0 => ?_)
  have := Module.finrank_zero_iff.1 h0
  have hv : R.v s t u = 0 := Subsingleton.elim _ _
  have h1 := R.v_w s t u h
  rw [hv, Limits.zero_comp] at h1
  exact one_ne_zero (α := k) ((R.coeff_id u).symm.trans (h1 ▸ R.coeff_zero u))

omit [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] in
/-- A channel has at most one basis vector. -/
theorem subsingleton_index (s t u : S) :
    Subsingleton (Fin (Module.finrank k (R.X u ⟶ R.X s ⊗ R.X t))) :=
  Fin.subsingleton_iff_le_one.2
    (finrank_le_one (R.v s t u) fun f => ⟨_, (R.eq_coeff_smul_v f).symm⟩)

section Trees

variable {a d m : S} (y : R.X d ⊗ R.X m ⟶ R.X m) (y' : R.X m ⊗ R.X a ⟶ R.X m)

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

/-- Where the object `m` is the only channel of `d ⊗ m` the associator is an F-symbol. -/
theorem hom_tree_eq (h : ∀ x, N d m x → x = m) :
    (α_ (R.X d) (R.X m) (R.X a)).hom ≫ R.X d ◁ y' ≫ y =
      R.fSymbol d m a m m m • (y ▷ R.X a ≫ y') := by
  have h1 (g : (R.X d ⊗ R.X m) ⊗ R.X a ⟶ R.X m) :
      g = R.coeff m (R.v m a m ≫ R.v d m m ▷ R.X a ≫ g) • (R.w d m m ▷ R.X a ≫ R.w m a m) := by
    conv_lhs => rw [← Category.id_comp g, ← id_whiskerRight, ← R.sum_w_v, sum_whiskerRight,
      Preadditive.sum_comp]
    rw [Finset.sum_eq_single m, comp_whiskerRight, Category.assoc]
    · conv_lhs => rw [R.eq_coeff_smul_w (R.v d m m ▷ R.X a ≫ g)]
      rw [Linear.comp_smul]
    · intro x _ hx
      rw [R.w_eq_zero _ _ _ fun hN => hx (h x hN)]
      simp
    · exact fun h => absurd (Finset.mem_univ _) h
  conv_lhs => rw [R.eq_coeff_smul_w y, R.eq_coeff_smul_w y']
  conv_rhs => rw [R.eq_coeff_smul_w y, R.eq_coeff_smul_w y']
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul]
  conv_lhs => rw [h1 ((α_ (R.X d) (R.X m) (R.X a)).hom ≫ R.X d ◁ R.w m a m ≫ R.w d m m)]
  rw [← Realization.fSymbol]
  simp only [smul_smul]
  congr 1
  ring

/-- The same for the inverse associator. -/
theorem inv_tree_eq (h : ∀ x, N m a x → x = m) :
    (α_ (R.X d) (R.X m) (R.X a)).inv ≫ y ▷ R.X a ≫ y' =
      R.fSymbolInv d m a m m m • (R.X d ◁ y' ≫ y) := by
  have h1 (g : R.X d ⊗ R.X m ⊗ R.X a ⟶ R.X m) :
      g = R.coeff m (R.v d m m ≫ R.X d ◁ R.v m a m ≫ g) • (R.X d ◁ R.w m a m ≫ R.w d m m) := by
    conv_lhs => rw [← Category.id_comp g, ← whiskerLeft_id, ← R.sum_w_v, whiskerLeft_sum,
      Preadditive.sum_comp]
    rw [Finset.sum_eq_single m, whiskerLeft_comp, Category.assoc]
    · conv_lhs => rw [R.eq_coeff_smul_w (R.X d ◁ R.v m a m ≫ g)]
      rw [Linear.comp_smul]
    · intro x _ hx
      rw [R.w_eq_zero _ _ _ fun hN => hx (h x hN)]
      simp
    · exact fun h => absurd (Finset.mem_univ _) h
  conv_lhs => rw [R.eq_coeff_smul_w y, R.eq_coeff_smul_w y']
  conv_rhs => rw [R.eq_coeff_smul_w y, R.eq_coeff_smul_w y']
  simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp,
    Linear.comp_smul]
  conv_lhs => rw [h1 ((α_ (R.X d) (R.X m) (R.X a)).inv ≫ R.w d m m ▷ R.X a ≫ R.w m a m)]
  rw [← Realization.fSymbolInv]
  simp only [smul_smul]
  congr 1
  ring

end Trees

section Pairs

variable {a d m : S} {x : R.X m ⟶ R.X d ⊗ R.X m} {y : R.X d ⊗ R.X m ⟶ R.X m}
  {x' : R.X m ⟶ R.X m ⊗ R.X a} {y' : R.X m ⊗ R.X a ⟶ R.X m}
  (h : sphericalTrace k (R.X m) (x ≫ y) = 1) (h' : sphericalTrace k (R.X m) (x' ≫ y') = 1)

include h h'

/-- Where the four vertices are dual in pairs the diagram is the F-symbol, divided by the dimension
of the inner edge. -/
theorem trace_hom_pairs (hN : ∀ x, N d m x → x = m) :
    sphericalTrace k (R.X m) (x' ≫ x ▷ R.X a ≫ (α_ (R.X d) (R.X m) (R.X a)).hom ≫
        R.X d ◁ y' ≫ y) =
      R.fSymbol d m a m m m / PivotalCategoryB.scalarDim k (R.X m) := by
  rw [R.eq_coeff_smul m (x ≫ y), map_smul, sphericalTrace_id, smul_eq_mul] at h
  rw [hom_tree_eq R y y' hN, eq_div_iff (right_ne_zero_of_mul_eq_one h)]
  simp only [Linear.comp_smul, map_smul, smul_eq_mul]
  rw [← comp_whiskerRight_assoc, R.eq_coeff_smul m (x ≫ y), MonoidalLinear.smul_whiskerRight,
    id_whiskerRight, Linear.smul_comp, Category.id_comp, Linear.comp_smul, map_smul, h',
    smul_eq_mul]
  linear_combination R.fSymbol d m a m m m * h

/-- The same for the inverse associator. -/
theorem trace_inv_pairs (hN : ∀ x, N m a x → x = m) :
    sphericalTrace k (R.X m) (x ≫ R.X d ◁ x' ≫ (α_ (R.X d) (R.X m) (R.X a)).inv ≫
        y ▷ R.X a ≫ y') =
      R.fSymbolInv d m a m m m / PivotalCategoryB.scalarDim k (R.X m) := by
  rw [R.eq_coeff_smul m (x' ≫ y'), map_smul, sphericalTrace_id, smul_eq_mul] at h'
  rw [inv_tree_eq R y y' hN, eq_div_iff (right_ne_zero_of_mul_eq_one h')]
  simp only [Linear.comp_smul, map_smul, smul_eq_mul]
  rw [← whiskerLeft_comp_assoc, R.eq_coeff_smul m (x' ≫ y'), MonoidalLinear.whiskerLeft_smul,
    whiskerLeft_id, Linear.smul_comp, Category.id_comp, Linear.comp_smul, map_smul, h, smul_eq_mul]
  linear_combination R.fSymbolInv d m a m m m * h'

end Pairs

end FurtherTheory.AssociatorBlocks

namespace FurtherTheory.TYThree

open AssociatorBlocks _root_.TambaraYamagami

theorem fSymbol_eq_exp :
    channels.fSymbol (label 1) (label 3) (label 1) (label 3) (label 3) (label 3) =
      Complex.exp (2 * Real.pi * Complex.I / 3) := by
  have hF : channels.fSymbol (label 1) (label 3) (label 1) (label 3) (label 3) (label 3) =
      ZMod.stdAddChar (N := 3) ((1 : ℤ) : ZMod 3) :=
    congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (realization_fSymbol datum) _) _) _)
      _) _) _
  rw [hF, ZMod.stdAddChar_coe]
  simp

theorem fSymbolInv_eq_exp :
    channels.fSymbolInv (label 1) (label 3) (label 1) (label 3) (label 3) (label 3) =
      Complex.exp (-(2 * Real.pi * Complex.I / 3)) := by
  have hF : channels.fSymbolInv (label 1) (label 3) (label 1) (label 3) (label 3) (label 3) =
      (ZMod.stdAddChar (N := 3) ((1 : ℤ) : ZMod 3))⁻¹ :=
    (congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (fSymbolInv_eq_of_fSymbol_eq
      datum.χ datum.τ datum.symm datum.injective datum.card_mul_tau_sq (realization datum)
      (realization_fSymbol datum)) _) _) _) _) _) _).trans
        (Units.val_inv_eq_inv_val (character (Multiplicative.ofAdd 1)))
  rw [hF, ZMod.stdAddChar_coe, Complex.exp_neg]
  simp

/-- **A value.**  The associator of `g`, `m` and `g` is `χ(g, g)`. -/
theorem hom_tree_eq_exp (y : simple 1 ⊗ simple 3 ⟶ simple 3) (y' : simple 3 ⊗ simple 1 ⟶ simple 3) :
    (α_ (simple 1) (simple 3) (simple 1)).hom ≫ simple 1 ◁ y' ≫ y =
      Complex.exp (2 * Real.pi * Complex.I / 3) • (y ▷ simple 1 ≫ y') := by
  rw [← fSymbol_eq_exp]
  exact hom_tree_eq channels y y' (by decide)

/-- **A value.**  The inverse associator is the inverse. -/
theorem inv_tree_eq_exp (y : simple 1 ⊗ simple 3 ⟶ simple 3) (y' : simple 3 ⊗ simple 1 ⟶ simple 3) :
    (α_ (simple 1) (simple 3) (simple 1)).inv ≫ y ▷ simple 1 ≫ y' =
      Complex.exp (-(2 * Real.pi * Complex.I / 3)) • (simple 1 ◁ y' ≫ y) := by
  rw [← fSymbolInv_eq_exp]
  exact inv_tree_eq channels y y' (by decide)

attribute [local instance] IsAdditiveSpherical.finite_hom

/-- The category is non-degenerate. -/
theorem isNonDegenerate : IsNonDegenerate TYThree :=
  (TensorCat.IsSphericalFusion.isFiniteSemisimpleSpherical ℂ (C := TYThree)).1.2.1

/-- The faces of a tetrahedron with two opposite edges `g`. -/
theorem exists_eq_faces {s : Fin 4 → Σ x : Fin 4 × Fin 4 × Fin 4,
      Fin (Module.finrank ℂ (simple x.2.1 ⟶ simple x.1 ⊗ simple x.2.2))}
    (h : (fun i => (s i).1) = ![(1, 3, 3), (1, 3, 3), (3, 3, 1), (3, 3, 1)]) :
    ∃ p q, s = ![⟨(1, 3, 3), p⟩, ⟨(1, 3, 3), p⟩, ⟨(3, 3, 1), q⟩, ⟨(3, 3, 1), q⟩] := by
  have key {i x} (hi : (s i).1 = x) : ∃ p, s i = ⟨x, p⟩ := by
    subst hi
    exact ⟨(s i).2, rfl⟩
  obtain ⟨p, h0⟩ := key (x := (1, 3, 3)) (congrFun h 0)
  obtain ⟨p', h1⟩ := key (x := (1, 3, 3)) (congrFun h 1)
  obtain ⟨q, h2⟩ := key (x := (3, 3, 1)) (congrFun h 2)
  obtain ⟨q', h3⟩ := key (x := (3, 3, 1)) (congrFun h 3)
  rw [(subsingleton_index channels (label 1) (label 3) (label 3)).elim p' p] at h1
  rw [(subsingleton_index channels (label 3) (label 1) (label 3)).elim q' q] at h3
  exact ⟨p, q, funext fun i => by fin_cases i <;> assumption⟩

/-- The simple objects as colours. -/
abbrev colour (i : Fin 4) : {X : TYThree // IsSimpleObject ℂ X} :=
  ⟨simple i, isSimpleObject_simple i⟩

/-- The bases of the spaces of triangles. -/
abbrev basis (a b c : Fin 4) :=
  Module.finBasis ℂ ((categoryModel ℂ TYThree).H (colour a) (colour b) (colour c))

section Entries

variable (p : Fin (Module.finrank ℂ (simple 3 ⟶ simple 1 ⊗ simple 3)))
  (q : Fin (Module.finrank ℂ (simple 3 ⟶ simple 3 ⊗ simple 1)))

/-- **A value.**  The entry of the negative tetrahedron with two opposite edges `g`. -/
theorem repr_neg_eq_exp :
    ((basis 1 3 3).tensorProduct (basis 3 3 1)).repr ((categoryModel ℂ TYThree).neg (colour 1)
        (colour 3) (colour 3) (colour 1) (colour 3) (colour 3)
        (basis 1 3 3 p ⊗ₜ[ℂ] basis 3 3 1 q)) (p, q) =
      Complex.exp (2 * Real.pi * Complex.I / 3) / (√3 : ℝ) := by
  obtain ⟨δ, hδ⟩ := exists_isTraceDual isNonDegenerate (basis 1 3 3)
  obtain ⟨δ', hδ'⟩ := exists_isTraceDual isNonDegenerate (basis 3 3 1)
  refine (repr_neg isNonDegenerate _ _ _ _ _ _ hδ hδ' _ _ p q).trans ?_
  exact (trace_hom_pairs channels ((hδ p p).trans (if_pos rfl)) ((hδ' q q).trans (if_pos rfl))
    (by decide)).trans (congrArg₂ (· / ·) fSymbol_eq_exp (scalarDim_simple 3))

/-- **A value.**  The entry of the positive tetrahedron. -/
theorem repr_pos_eq_exp :
    ((basis 1 3 3).tensorProduct (basis 3 3 1)).repr ((categoryModel ℂ TYThree).pos (colour 1)
        (colour 3) (colour 3) (colour 1) (colour 3) (colour 3)
        (basis 1 3 3 p ⊗ₜ[ℂ] basis 3 3 1 q)) (p, q) =
      Complex.exp (-(2 * Real.pi * Complex.I / 3)) / (√3 : ℝ) := by
  obtain ⟨δ, hδ⟩ := exists_isTraceDual isNonDegenerate (basis 1 3 3)
  obtain ⟨δ', hδ'⟩ := exists_isTraceDual isNonDegenerate (basis 3 3 1)
  refine (repr_pos isNonDegenerate _ _ _ _ _ _ hδ hδ' _ _ p q).trans ?_
  exact (trace_inv_pairs channels ((hδ p p).trans (if_pos rfl)) ((hδ' q q).trans (if_pos rfl))
    (by decide)).trans (congrArg₂ (· / ·) fSymbolInv_eq_exp (scalarDim_simple 3))

end Entries

/-- The two values differ. -/
theorem exp_neg_div_ne : Complex.exp (-(2 * Real.pi * Complex.I / 3)) / (√3 : ℝ) ≠
    Complex.exp (2 * Real.pi * Complex.I / 3) / (√3 : ℝ) := by
  intro h
  have h3 : ((√3 : ℝ) : ℂ) ≠ 0 := by simp
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((div_left_inj' h3).1 h)
  have h2 : (2 * Real.pi * Complex.I : ℂ) * (3 * n + 2) = 0 := by linear_combination -3 * hn
  have h4 : ((3 * n + 2 : ℤ) : ℂ) = 0 := by
    push_cast
    exact (mul_eq_zero.1 h2).resolve_left Complex.two_pi_I_ne_zero
  have := Int.cast_eq_zero.1 h4
  omega

/-- The first value is not that of the F-matrix itself. -/
theorem sqrt_mul_ne : ((√3 : ℝ) : ℂ) * (Complex.exp (2 * Real.pi * Complex.I / 3) / (√3 : ℝ)) ≠
    Complex.exp (2 * Real.pi * Complex.I / 3) / (√3 : ℝ) := by
  intro h
  have h0 : Complex.exp (2 * Real.pi * Complex.I / 3) / ((√3 : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (Complex.exp_ne_zero _) (by simp)
  have h1 := mul_right_cancel₀ h0 (h.trans (one_mul _).symm)
  have h2 := sqrt_three_sq
  rw [h1] at h2
  norm_num at h2

end FurtherTheory.TYThree

end
