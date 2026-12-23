/-
A visit run backwards along its walk as a natural family.
-/
import Canon.Lemmas.LatticeConjectures.Modular.VisitBend

/-!
# A visit that undoes a walk

The mirror of a visit at a fusion vertex is a walk round a splitting vertex from the exit to the
entry. The string enters across the leg of the entry, undoes the walk and leaves across the leg of
the exit. Between morphisms on its edges the walk is undone on the tree of the entry, which is the
conjugate transposed matrix of the walk on trees (`vec_comp_inv`).

## Main definitions

* `LatticeConjectures.Modular.backVisitFamily`: the family.

## Main results

* `LatticeConjectures.Modular.backVisitFamily_comp`: the family between morphisms on its edges.
* `LatticeConjectures.Modular.vec_comp_inv`: a tree taken backwards along a walk.
-/

open CategoryTheory MonoidalCategory BraidSlide FusionTheory FusionTheory.SplittingVertex

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (B : T.Braiding)

/-- A string taken backwards along a walk is natural in the objects on the legs. -/
theorem walkHom_inv_naturality (S : T.Obj) {A A' X X' : T.Obj} (f : A ⟶ A') (g : X ⟶ X')
    {P Q : Pos} (w : Walk P Q) :
    insMap S f g (gap Q) ≫ (walkHom B S A' X' w).inv =
      (walkHom B S A X w).inv ≫ insMap S f g (gap P) := by
  rw [Iso.comp_inv_eq, Category.assoc, walkHom_naturality, Iso.inv_hom_id_assoc]

/-- The family of a visit that enters across the leg `i`, undoes the walk and leaves across the
leg `o`. -/
noncomputable def backVisitFamily (s : M) {i o : Leg} (w : Walk (o, true) (i, true)) :
    SplitFamily (exitObj T s o .root ⊗ entryObj T s i .root)
      (exitObj T s o .fst ⊗ entryObj T s i .fst) (exitObj T s o .snd ⊗ entryObj T s i .snd) where
  app A X := (α_ _ _ _).hom ≫
    exitObj T s o .root ◁ (enter s i A X ≫ (walkHom B (simpleObj T s) _ _ w).inv) ≫
      leave s o _ _ ≫ ((α_ _ _ A).inv ⊗ₘ (α_ _ _ X).inv)
  naturality {A A' X X'} f g := by
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
      ← Category.assoc (_ ◁ (f ⊗ₘ g)), enter_naturality, Category.assoc, walkHom_inv_naturality]
    simp only [whiskerLeft_comp, Category.assoc]
    rw [reassoc_of% leave_naturality]
    simp only [tensorHom_comp_tensorHom, associator_inv_naturality_right]

/-- A tree taken backwards along a walk, in the trees at the start. -/
theorem vec_comp_inv {s u a b : M} {P Q : Pos} (w : Walk P Q) (t : Tree T s Q u a b) :
    vec t ≫ (w.hom B (simpleObj T s) a b).inv =
      w.phase B s • ∑ t' : Tree T s P u a b, star (w.coeff B s u a b t' t) • vec t' := by
  rw [Iso.comp_inv_eq, Linear.smul_comp, Preadditive.sum_comp, Finset.smul_sum]
  simp only [Linear.smul_comp, smul_comm (w.phase B s)]
  simp only [w.phase_smul_vec_comp B, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have hc : ∀ t₂, ∑ t₁, star (w.coeff B s u a b t₁ t) * w.coeff B s u a b t₁ t₂ =
      if t = t₂ then 1 else 0 := fun t₂ => by
    have := congrFun (congrFun
      (w.conjTranspose_mul_coeff B (s := s) (u := u) (a := a) (b := b)) t) t₂
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [hc, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The family of a visit that undoes a walk, between morphisms on its edges. -/
theorem backVisitFamily_comp (s : M) {i o : Leg} (w : Walk (o, true) (i, true))
    {U₂ U₁ U₀ A₀ X₀ A₁ X₁ A₂ X₂ W : T.Obj} (eo : U₂ ⟶ exitObj T s o .root ⊗ U₁)
    (ei : U₁ ⟶ entryObj T s i .root ⊗ U₀) (p : U₀ ⟶ A₀ ⊗ X₀)
    (f : entryObj T s i .fst ⊗ A₀ ⟶ A₁) (g : entryObj T s i .snd ⊗ X₀ ⟶ X₁)
    (f' : exitObj T s o .fst ⊗ A₁ ⟶ A₂) (g' : exitObj T s o .snd ⊗ X₁ ⟶ X₂) (q : A₂ ⊗ X₂ ⟶ W) :
    (eo ≫ exitObj T s o .root ◁ ei ≫ (α_ _ _ _).inv) ≫
        (exitObj T s o .root ⊗ entryObj T s i .root) ◁ p ≫ (backVisitFamily B s w).app A₀ X₀ ≫
        (((α_ _ _ _).hom ≫ exitObj T s o .fst ◁ f ≫ f') ⊗ₘ
          ((α_ _ _ _).hom ≫ exitObj T s o .snd ◁ g ≫ g')) ≫ q =
      eo ≫ exitObj T s o .root ◁
          ((ei ≫ entryObj T s i .root ◁ p ≫ enter s i A₀ X₀ ≫
            insMap (simpleObj T s) f g (gap (i, true))) ≫
            (walkHom B (simpleObj T s) A₁ X₁ w).inv) ≫
        leave s o A₁ X₁ ≫ (f' ⊗ₘ g') ≫ q := by
  simp only [backVisitFamily, Category.assoc, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id_assoc]
  rw [associator_naturality_right_assoc, Iso.inv_hom_id_assoc, ← tensorHom_comp_tensorHom_assoc,
    ← reassoc_of% leave_naturality]
  simp only [← whiskerLeft_comp_assoc, Category.assoc]
  rw [walkHom_inv_naturality]

end LatticeConjectures.Modular
