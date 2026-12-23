import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridGaps
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridSplitting
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.RibbonOfPairs

/-!
# Ribbon structures from morphisms of grids

Along a morphism from a grid of one category to a grid of another, both carried to a third, two
automorphisms of identities can be compared by their squares at one square and by their failures
to be multiplicative at two.  When a natural automorphism compares in this way with the twist of
the ribbon pairs of the enlargement, it is a ribbon structure.

## Main results

* `HigherFusion.map_comp_map_of_grids`, `HigherFusion.map_inv_comp_tensor_of_grids`: what the
  comparison says of single morphisms.
* `HigherFusion.isRibbon_of_grids`: the criterion.
-/

open CategoryTheory MonoidalCategory Simplicial Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

universe v u u₁ u₂ u₃

namespace HigherFusion

variable {A : Type u₁} {B : Type u₂} {E : Type u₃} [Category.{v} A] [MonoidalCategory A]
    [BraidedCategory A] [Category.{v} B]
  [MonoidalCategory B] [BraidedCategory B] [Category.{v} E] [MonoidalCategory E]
  [BraidedCategory E] (F : A ⥤ E) [F.Braided] (G : B ⥤ E) [G.Braided] (θ : 𝟭 A ≅ 𝟭 A)
  (ψ : 𝟭 B ≅ 𝟭 B)

omit [BraidedCategory A] [MonoidalCategory A] in
/-- The squares of the components of an automorphism of the identity are natural. -/
theorem app_comp_app_comm {a b : A} (u : a ⟶ b) :
    (θ.hom.app a ≫ θ.hom.app a) ≫ u = u ≫ θ.hom.app b ≫ θ.hom.app b :=
  ((θ ≪≫ θ).hom.naturality u).symm

omit [BraidedCategory A] in
/-- The failure to be multiplicative is natural in the factors and in the product. -/
theorem inv_comp_tensor_comm {a b o x x' : A} (m : a ⊗ b ≅ o) (u : a ≅ x) (v : b ≅ x') :
    (θ.inv.app o ≫ m.inv ≫ (θ.hom.app a ⊗ₘ θ.hom.app b) ≫ m.hom) ≫ m.inv ≫ (u.hom ⊗ₘ v.hom) =
      (m.inv ≫ (u.hom ⊗ₘ v.hom)) ≫ θ.inv.app (x ⊗ x') ≫ (θ.hom.app x ⊗ₘ θ.hom.app x') := by
  have hn := θ.inv.naturality (m.inv ≫ (u.hom ⊗ₘ v.hom))
  simp only [Functor.id_obj, Functor.id_map, Category.assoc] at hn
  have hu := θ.hom.naturality u.hom
  have hv := θ.hom.naturality v.hom
  simp only [Functor.id_obj, Functor.id_map] at hu hv
  simp only [Category.assoc, Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]
  rw [reassoc_of% hn, tensorHom_comp_tensorHom, hu, hv]

/-- Commutation passes along isomorphisms at both ends. -/
theorem comm_of_conj {D : Type*} [Category D] {a a' b b' : D} (P : a ≅ a') (Q : b ≅ b')
    {f : a' ⟶ b'} {s : a ⟶ a} {t : b ⟶ b} {s' : a' ⟶ a'} {t' : b' ⟶ b'}
    (h : s ≫ P.hom ≫ f ≫ Q.inv = (P.hom ≫ f ≫ Q.inv) ≫ t)
    (hs : s ≫ P.hom = P.hom ≫ s') (ht : t ≫ Q.hom = Q.hom ≫ t') : s' ≫ f = f ≫ t' := by
  rw [← cancel_epi P.hom, ← reassoc_of% hs]
  have h' := congrArg (· ≫ Q.hom) h
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ht,
    Iso.inv_hom_id_assoc] at h'
  exact h'

/-- A morphism between values, when the squares agree along morphisms of grids of one square. -/
theorem map_comp_map_of_grids
    (h : ∀ (Y : Grid A ⦋1⦌ ⦋1⦌) (Z : Grid B ⦋1⦌ ⦋1⦌) (g : (Grid.map F).obj Y ⟶ (Grid.map G).obj Z),
      F.map (θ.hom.app ((Grid.gap 0 0).obj Y) ≫ θ.hom.app ((Grid.gap 0 0).obj Y)) ≫
          (Grid.gap 0 0).map g =
        (Grid.gap 0 0).map g ≫
          G.map (ψ.hom.app ((Grid.gap 0 0).obj Z) ≫ ψ.hom.app ((Grid.gap 0 0).obj Z)))
    {x : A} {y : B} (f : F.obj x ⟶ G.obj y) :
    F.map (θ.hom.app x ≫ θ.hom.app x) ≫ f = f ≫ G.map (ψ.hom.app y ≫ ψ.hom.app y) := by
  obtain ⟨Y, hY⟩ := Grid.exists_obj_gap (a := ⦋1⦌) (b := ⦋1⦌) fun (_ : Fin 1) (_ : Fin 1) => x
  obtain ⟨Z, hZ⟩ := Grid.exists_obj_gap (a := ⦋1⦌) (b := ⦋1⦌) fun (_ : Fin 1) (_ : Fin 1) => y
  let e := (hY 0 0).some
  let e' := (hZ 0 0).some
  obtain ⟨g, hg⟩ := Grid.exists_hom_gap (X := (Grid.map F).obj Y) (Y := (Grid.map G).obj Z)
    fun r s => match r, s with | 0, 0 => F.map e.hom ≫ f ≫ G.map e'.inv
  have key := h Y Z g
  rw [hg 0 0] at key
  exact comm_of_conj (F.mapIso e) (G.mapIso e') key
    ((F.map_comp _ _).symm.trans
      ((congrArg F.map (app_comp_app_comm θ e.hom)).trans (F.map_comp _ _)))
    ((G.map_comp _ _).symm.trans
      ((congrArg G.map (app_comp_app_comm ψ e'.hom)).trans (G.map_comp _ _)))

/-- A morphism between products is the product of the morphisms of the factors. -/
theorem eq_product_of_mul {a b o x x' : A} {c d o' y y' : B} (m : a ⊗ b ≅ o) (n : c ⊗ d ≅ o')
    (u : a ≅ x) (v : b ≅ x') (u' : c ≅ y) (v' : d ≅ y') {f : F.obj x ⟶ G.obj y}
    {f' : F.obj x' ⟶ G.obj y'} {og : F.obj o ⟶ G.obj o'}
    (h : (μ F a b ≫ F.map m.hom) ≫ og =
      ((F.map u.hom ≫ f ≫ G.map u'.inv) ⊗ₘ (F.map v.hom ≫ f' ≫ G.map v'.inv)) ≫
        μ G c d ≫ G.map n.hom) :
    og = (F.mapIso (m.symm ≪≫ (u ⊗ᵢ v))).hom ≫ (δ F x x' ≫ (f ⊗ₘ f') ≫ μ G y y') ≫
      (G.mapIso (n.symm ≪≫ (u' ⊗ᵢ v'))).inv := by
  refine (cancel_epi (μ F a b ≫ F.map m.hom)).1 (h.trans ?_)
  simp only [Functor.mapIso_hom, Functor.mapIso_inv, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, tensorIso_hom, tensorIso_inv, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc F m.hom, m.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, ← μ_natural_assoc F, Functor.Monoidal.μ_δ_assoc, ← μ_natural_assoc G,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc]

/-- A product of morphisms between values, when the failures to be multiplicative agree along
morphisms of grids of two squares. -/
theorem map_inv_comp_tensor_of_grids
    (h : ∀ (Y : Grid A ⦋2⦌ ⦋1⦌) (Z : Grid B ⦋2⦌ ⦋1⦌) (g : (Grid.map F).obj Y ⟶ (Grid.map G).obj Z),
      let h₁ : (0 : Fin 3) ≤ 1 := Fin.zero_le _
      let h₂ : (1 : Fin 3) ≤ 2 := by decide
      let h' : (0 : Fin 2) ≤ 1 := Fin.zero_le _
      F.map (θ.inv.app _ ≫ (((Grid.row h').obj Y).mul h₁ h₂).inv ≫
          (θ.hom.app ((Grid.value h₁ h').obj Y) ⊗ₘ θ.hom.app ((Grid.value h₂ h').obj Y)) ≫
            (((Grid.row h').obj Y).mul h₁ h₂).hom) ≫ (Grid.value (h₁.trans h₂) h').map g =
        (Grid.value (h₁.trans h₂) h').map g ≫
          G.map (ψ.inv.app _ ≫ (((Grid.row h').obj Z).mul h₁ h₂).inv ≫
            (ψ.hom.app ((Grid.value h₁ h').obj Z) ⊗ₘ ψ.hom.app ((Grid.value h₂ h').obj Z)) ≫
              (((Grid.row h').obj Z).mul h₁ h₂).hom))
    {x x' : A} {y y' : B} (f : F.obj x ⟶ G.obj y) (f' : F.obj x' ⟶ G.obj y') :
    F.map (θ.inv.app (x ⊗ x') ≫ (θ.hom.app x ⊗ₘ θ.hom.app x')) ≫
        δ F x x' ≫ (f ⊗ₘ f') ≫ μ G y y' =
      δ F x x' ≫ (f ⊗ₘ f') ≫ μ G y y' ≫
        G.map (ψ.inv.app (y ⊗ y') ≫ (ψ.hom.app y ⊗ₘ ψ.hom.app y')) := by
  obtain ⟨Y, hY⟩ := Grid.exists_obj_gap (a := ⦋2⦌) (b := ⦋1⦌)
    fun (r : Fin 2) (_ : Fin 1) => ![x, x'] r
  obtain ⟨Z, hZ⟩ := Grid.exists_obj_gap (a := ⦋2⦌) (b := ⦋1⦌)
    fun (r : Fin 2) (_ : Fin 1) => ![y, y'] r
  let h₁ : (0 : Fin 3) ≤ 1 := Fin.zero_le _
  let h₂ : (1 : Fin 3) ≤ 2 := by decide
  let h' : (0 : Fin 2) ≤ 1 := Fin.zero_le _
  let e : (Grid.value h₁ h').obj Y ≅ x := (hY 0 0).some
  let e₂ : (Grid.value h₂ h').obj Y ≅ x' := (hY 1 0).some
  let d : (Grid.value h₁ h').obj Z ≅ y := (hZ 0 0).some
  let d₂ : (Grid.value h₂ h').obj Z ≅ y' := (hZ 1 0).some
  obtain ⟨g, hg⟩ := Grid.exists_hom_gap (X := (Grid.map F).obj Y) (Y := (Grid.map G).obj Z)
    fun r s => match r, s with
      | 0, 0 => F.map e.hom ≫ f ≫ G.map d.inv
      | 1, 0 => F.map e₂.hom ≫ f' ≫ G.map d₂.inv
  let m := ((Grid.row h').obj Y).mul h₁ h₂
  let n := ((Grid.row h').obj Z).mul h₁ h₂
  have hmul : (μ F _ _ ≫ F.map m.hom) ≫ (Grid.value (h₁.trans h₂) h').map g =
      ((F.map e.hom ≫ f ≫ G.map d.inv) ⊗ₘ (F.map e₂.hom ≫ f' ≫ G.map d₂.inv)) ≫
        μ G _ _ ≫ G.map n.hom := by
    have k := ((Grid.row h').map g).mul_app h₁ h₂
    rw [show ((Grid.row h').map g).app h₁ = _ from hg 0 0,
      show ((Grid.row h').map g).app h₂ = _ from hg 1 0] at k
    exact k
  have key := h Y Z g
  let P := F.mapIso (m.symm ≪≫ (e ⊗ᵢ e₂))
  let Q := G.mapIso (n.symm ≪≫ (d ⊗ᵢ d₂))
  have ho : (Grid.value (h₁.trans h₂) h').map g =
      P.hom ≫ (δ F x x' ≫ (f ⊗ₘ f') ≫ μ G y y') ≫ Q.inv := by
    exact eq_product_of_mul F G m n e e₂ d d₂ hmul
  have e' := comm_of_conj P Q (s' := F.map (θ.inv.app (x ⊗ x') ≫ (θ.hom.app x ⊗ₘ θ.hom.app x')))
    (t' := G.map (ψ.inv.app (y ⊗ y') ≫ (ψ.hom.app y ⊗ₘ ψ.hom.app y')))
    ((congrArg (_ ≫ ·) ho).symm.trans (key.trans (congrArg (· ≫ _) ho)))
    ((F.map_comp _ _).symm.trans
      ((congrArg F.map (inv_comp_tensor_comm θ m e e₂)).trans (F.map_comp _ _)))
    ((G.map_comp _ _).symm.trans
      ((congrArg G.map (inv_comp_tensor_comm ψ n d d₂)).trans (G.map_comp _ _)))
  simpa only [Category.assoc] using e'

/-- **The criterion by grids.** -/
theorem isRibbon_of_grids {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (φ : 𝟭 C ≅ 𝟭 C)
    (h₁ : ∀ (Y : Grid C ⦋1⦌ ⦋1⦌) (Z : Grid (RibbonPair (Enlargement C)) ⦋1⦌ ⦋1⦌)
      (g : (Grid.map (Enlargement.incl C)).obj Y ⟶ (Grid.map (RibbonPair.forget _)).obj Z),
      let ψ := RibbonPair.twistAll (Enlargement C)
      (Enlargement.incl C).map
          (φ.hom.app ((Grid.gap 0 0).obj Y) ≫ φ.hom.app ((Grid.gap 0 0).obj Y)) ≫
          (Grid.gap 0 0).map g =
        (Grid.gap 0 0).map g ≫ (RibbonPair.forget _).map
          (ψ.hom.app ((Grid.gap 0 0).obj Z) ≫ ψ.hom.app ((Grid.gap 0 0).obj Z)))
    (h₂ : ∀ (Y : Grid C ⦋2⦌ ⦋1⦌) (Z : Grid (RibbonPair (Enlargement C)) ⦋2⦌ ⦋1⦌)
      (g : (Grid.map (Enlargement.incl C)).obj Y ⟶ (Grid.map (RibbonPair.forget _)).obj Z),
      let ψ := RibbonPair.twistAll (Enlargement C)
      let h₁ : (0 : Fin 3) ≤ 1 := Fin.zero_le _
      let h₂ : (1 : Fin 3) ≤ 2 := by decide
      let h' : (0 : Fin 2) ≤ 1 := Fin.zero_le _
      (Enlargement.incl C).map (φ.inv.app _ ≫ (((Grid.row h').obj Y).mul h₁ h₂).inv ≫
          (φ.hom.app ((Grid.value h₁ h').obj Y) ⊗ₘ φ.hom.app ((Grid.value h₂ h').obj Y)) ≫
            (((Grid.row h').obj Y).mul h₁ h₂).hom) ≫ (Grid.value (h₁.trans h₂) h').map g =
        (Grid.value (h₁.trans h₂) h').map g ≫ (RibbonPair.forget _).map
          (ψ.inv.app _ ≫ (((Grid.row h').obj Z).mul h₁ h₂).inv ≫
            (ψ.hom.app ((Grid.value h₁ h').obj Z) ⊗ₘ ψ.hom.app ((Grid.value h₂ h').obj Z)) ≫
              (((Grid.row h').obj Z).mul h₁ h₂).hom)) :
    TensorCat.IsRibbon φ := by
  refine isRibbon_of_pairs φ (fun x a i => ?_) fun x y a b i j => ?_
  · exact map_comp_map_of_grids (Enlargement.incl C) (RibbonPair.forget _) φ
      (RibbonPair.twistAll _) h₁ (y := a) i
  · have h := map_inv_comp_tensor_of_grids (Enlargement.incl C) (RibbonPair.forget _) φ
      (RibbonPair.twistAll _) h₂ (y := a) (y' := b) i j
    exact (congrArg (fun u => (Enlargement.incl C).map (φ.inv.app (x ⊗ y) ≫
        (φ.hom.app x ⊗ₘ φ.hom.app y)) ≫ δ (Enlargement.incl C) x y ≫ u)
      (Category.comp_id (i ⊗ₘ j)).symm).trans (h.trans
        (congrArg (fun u => δ (Enlargement.incl C) x y ≫ (i ⊗ₘ j) ≫ u) (Category.id_comp _)))

end HigherFusion

end
