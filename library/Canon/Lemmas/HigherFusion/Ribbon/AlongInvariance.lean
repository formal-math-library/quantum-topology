import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherFusion.Ribbon.AlongComparisons

/-!
# The equations of comparisons along a functor are invariant under isomorphism

Both sides of each equation are natural, so it holds at an object as soon as it holds at an
isomorphic one, and so everywhere when it holds at objects that meet every isomorphism class.

## Main results

* `HigherFusion.ProductAlong.isAssociator_of_iso`, `isLeftUnitor_of_iso`, `isRightUnitor_of_iso`
* `HigherFusion.isInterchangeAlong_of_iso`
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type w} [Category.{v} E] [MonoidalCategory E]

section Squares

variable {a b c ab bc x a' b' c' ab' bc' x' : E}

/-- An associativity law moved along squares. -/
theorem associativity_of_squares {u : b ⊗ c ⟶ bc} {z : a ⊗ bc ⟶ x} {v : a ⊗ b ⟶ ab}
    {y : ab ⊗ c ⟶ x} {u' : b' ⊗ c' ⟶ bc'} {z' : a' ⊗ bc' ⟶ x'} {v' : a' ⊗ b' ⟶ ab'}
    {y' : ab' ⊗ c' ⟶ x'} {ga : a ⟶ a'} {gb : b ⟶ b'} {gc : c ⟶ c'} {gab : ab ⟶ ab'}
    {gbc : bc ⟶ bc'} {gx : x ⟶ x'} [IsIso gx]
    (hu : (gb ⊗ₘ gc) ≫ u' = u ≫ gbc) (hz : (ga ⊗ₘ gbc) ≫ z' = z ≫ gx)
    (hv : (ga ⊗ₘ gb) ≫ v' = v ≫ gab) (hy : (gab ⊗ₘ gc) ≫ y' = y ≫ gx)
    (h : (α_ a' b' c').hom ≫ (a' ◁ u') ≫ z' = (v' ▷ c') ≫ y') :
    (α_ a b c).hom ≫ (a ◁ u) ≫ z = (v ▷ c) ≫ y := by
  rw [← cancel_mono gx]
  simp only [Category.assoc]
  rw [← hz, ← hy, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, ← hu,
    ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, ← hv]
  calc (α_ a b c).hom ≫ (ga ⊗ₘ ((gb ⊗ₘ gc) ≫ u')) ≫ z'
      = ((ga ⊗ₘ gb) ⊗ₘ gc) ≫ (α_ a' b' c').hom ≫ (a' ◁ u') ≫ z' := by
        rw [reassoc_of% (associator_naturality ga gb gc), ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (((ga ⊗ₘ gb) ≫ v') ⊗ₘ gc) ≫ y' := by
        rw [h, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- A left unit law moved along squares. -/
theorem left_unit_of_squares {d d' w w' : E} {e : 𝟙_ E ⟶ d} {e' : 𝟙_ E ⟶ d'} {t : d ⊗ w ⟶ w}
    {t' : d' ⊗ w' ⟶ w'} {gd : d ⟶ d'} {gw : w ⟶ w'} [IsIso gw] (he : e' = e ≫ gd)
    (ht : (gd ⊗ₘ gw) ≫ t' = t ≫ gw) (h : (λ_ w').hom = (e' ⊗ₘ 𝟙 w') ≫ t') :
    (λ_ w).hom = (e ⊗ₘ 𝟙 w) ≫ t := by
  rw [← cancel_mono gw, ← leftUnitor_naturality, h, ← id_tensorHom, Category.assoc, ← ht,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, he]
  simp

/-- A right unit law moved along squares. -/
theorem right_unit_of_squares {d d' w w' : E} {e : 𝟙_ E ⟶ d} {e' : 𝟙_ E ⟶ d'} {t : w ⊗ d ⟶ w}
    {t' : w' ⊗ d' ⟶ w'} {gd : d ⟶ d'} {gw : w ⟶ w'} [IsIso gw] (he : e' = e ≫ gd)
    (ht : (gw ⊗ₘ gd) ≫ t' = t ≫ gw) (h : (ρ_ w').hom = (𝟙 w' ⊗ₘ e') ≫ t') :
    (ρ_ w).hom = (𝟙 w ⊗ₘ e) ≫ t := by
  rw [← cancel_mono gw, ← rightUnitor_naturality, h, ← tensorHom_id, Category.assoc, ← ht,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, he]
  simp

/-- An interchange moved along squares. -/
theorem interchange_of_squares [BraidedCategory E] {d cd ac bd d' cd' ac' bd' : E}
    {t₁ : a ⊗ b ⟶ ab} {t₂ : c ⊗ d ⟶ cd} {u : ab ⊗ cd ⟶ x} {u₁ : a ⊗ c ⟶ ac} {u₂ : b ⊗ d ⟶ bd}
    {t : ac ⊗ bd ⟶ x} {t₁' : a' ⊗ b' ⟶ ab'} {t₂' : c' ⊗ d' ⟶ cd'} {u' : ab' ⊗ cd' ⟶ x'}
    {u₁' : a' ⊗ c' ⟶ ac'} {u₂' : b' ⊗ d' ⟶ bd'} {t' : ac' ⊗ bd' ⟶ x'} {ga : a ⟶ a'}
    {gb : b ⟶ b'} {gc : c ⟶ c'} {gd : d ⟶ d'} {gab : ab ⟶ ab'} {gcd : cd ⟶ cd'}
    {gac : ac ⟶ ac'} {gbd : bd ⟶ bd'} {gx : x ⟶ x'} [IsIso gx]
    (h₁ : (ga ⊗ₘ gb) ≫ t₁' = t₁ ≫ gab) (h₂ : (gc ⊗ₘ gd) ≫ t₂' = t₂ ≫ gcd)
    (hu : (gab ⊗ₘ gcd) ≫ u' = u ≫ gx) (k₁ : (ga ⊗ₘ gc) ≫ u₁' = u₁ ≫ gac)
    (k₂ : (gb ⊗ₘ gd) ≫ u₂' = u₂ ≫ gbd) (ht : (gac ⊗ₘ gbd) ≫ t' = t ≫ gx)
    (h : (t₁' ⊗ₘ t₂') ≫ u' = tensorμ a' b' c' d' ≫ (u₁' ⊗ₘ u₂') ≫ t') :
    (t₁ ⊗ₘ t₂) ≫ u = tensorμ a b c d ≫ (u₁ ⊗ₘ u₂) ≫ t := by
  rw [← cancel_mono gx]
  simp only [Category.assoc]
  rw [← hu, ← ht, tensorHom_comp_tensorHom_assoc, ← h₁, ← h₂, tensorHom_comp_tensorHom_assoc,
    ← k₁, ← k₂, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc,
    Category.assoc, h, reassoc_of% (tensorμ_natural ga gb gc gd)]

end Squares

section OneDirection

variable {X : SimplicialObject (NUpleSimplicialSpace.{u} 1)} {G : hoCat (X _⦋1⦌) ⥤ E}
  (τ : ProductAlong G)

/-- The components of a comparison are natural. -/
theorem ProductAlong.at_naturality {t t' : hoCat (X _⦋2⦌)} (f : t ⟶ t')
    {a b c a' b' c' : hoCat (X _⦋1⦌)}
    {ha : a = (hoCat.map (X.δ 2)).obj t} {hb : b = (hoCat.map (X.δ 0)).obj t}
    {hc : (hoCat.map (X.δ 1)).obj t = c} {ha' : a' = (hoCat.map (X.δ 2)).obj t'}
    {hb' : b' = (hoCat.map (X.δ 0)).obj t'} {hc' : (hoCat.map (X.δ 1)).obj t' = c'}
    (ga : a ⟶ a') (gb : b ⟶ b') (gc : c ⟶ c')
    (ea : ga ≫ eqToHom ha' = eqToHom ha ≫ (hoCat.map (X.δ 2)).map f)
    (eb : gb ≫ eqToHom hb' = eqToHom hb ≫ (hoCat.map (X.δ 0)).map f)
    (ec : eqToHom hc ≫ gc = (hoCat.map (X.δ 1)).map f ≫ eqToHom hc') :
    (G.map ga ⊗ₘ G.map gb) ≫ τ.at t' ha' hb' hc' = τ.at t ha hb hc ≫ G.map gc := by
  subst ha hb hc ha' hb' hc'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at ea eb ec
  subst ea eb ec
  simpa [ProductAlong.at] using τ.hom.naturality f

/-- Two equal composites of operators act alike on morphisms. -/
theorem map_map_comm {a b b' c : SimplexCategory} {f : b ⟶ a} {g : c ⟶ b} {f' : b' ⟶ a}
    {g' : c ⟶ b'} (h : g ≫ f = g' ≫ f') {t t' : hoCat (X.obj (op a))} (φ : t ⟶ t') :
    (hoCat.map (X.map g.op)).map ((hoCat.map (X.map f.op)).map φ) ≫
        eqToHom (hoCatObj_map_map h t') =
      eqToHom (hoCatObj_map_map h t) ≫
        (hoCat.map (X.map g'.op)).map ((hoCat.map (X.map f'.op)).map φ) := by
  have e : hoCat.map (X.map f.op) ⋙ hoCat.map (X.map g.op) =
      hoCat.map (X.map f'.op) ⋙ hoCat.map (X.map g'.op) := by
    rw [← hoCat.map_comp, ← hoCat.map_comp, ← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, h]
  have hφ := Functor.congr_hom e φ
  simp only [Functor.comp_map] at hφ
  rw [hφ, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A composite of operators that is the identity acts as it on morphisms. -/
theorem map_id_comm {a b : SimplexCategory} {f : b ⟶ a} {g : a ⟶ b} (h : g ≫ f = 𝟙 a)
    {t t' : hoCat (X.obj (op a))} (φ : t ⟶ t') :
    (hoCat.map (X.map g.op)).map ((hoCat.map (X.map f.op)).map φ) ≫
        eqToHom (hoCatObj_map_id h t') =
      eqToHom (hoCatObj_map_id h t) ≫ φ := by
  have e : hoCat.map (X.map f.op) ⋙ hoCat.map (X.map g.op) = 𝟭 _ := by
    rw [← hoCat.map_comp, ← X.map_comp, ← op_comp, h, op_id, X.map_id, hoCat.map_id]
  have hφ := Functor.congr_hom e φ
  simp only [Functor.comp_map, Functor.id_map] at hφ
  rw [hφ, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A morphism commutes with identities. -/
theorem refl_comm {C : Type*} [Category C] {p q : C} (g : p ⟶ q) :
    g ≫ eqToHom (rfl : q = q) = eqToHom (rfl : p = p) ≫ g :=
  (Category.comp_id g).trans (Category.id_comp g).symm

/-- An equality turned round. -/
theorem symm_comm {C : Type*} [Category C] {p q p' q' : C} {g : p ⟶ p'} {g' : q ⟶ q'}
    {h : p = q} {h' : p' = q'} (e : g ≫ eqToHom h' = eqToHom h ≫ g') :
    g' ≫ eqToHom h'.symm = eqToHom h.symm ≫ g := by
  subst h h'
  simp_all

/-- **Associativity at an isomorphic point.** -/
theorem ProductAlong.AssociatorAt.of_iso {t t' : hoCat (X _⦋3⦌)} (φ : t ≅ t')
    (h : τ.AssociatorAt t') : τ.AssociatorAt t :=
  associativity_of_squares
    (gx := (G.mapIso ((hoCat.map (X.δ 1)).mapIso ((hoCat.map (X.δ 2)).mapIso φ))).hom)
    (τ.at_naturality ((hoCat.map (X.δ 0)).map φ.hom) _ _ _
      (map_map_comm (by decide) _) (map_map_comm (by decide) _)
      (map_map_comm (by decide) _).symm)
    (τ.at_naturality ((hoCat.map (X.δ 2)).map φ.hom) _ _ _
      (map_map_comm (by decide) _) (refl_comm _) (refl_comm _).symm)
    (τ.at_naturality ((hoCat.map (X.δ 3)).map φ.hom) _ _ _
      (refl_comm _) (refl_comm _) (refl_comm _).symm)
    (τ.at_naturality ((hoCat.map (X.δ 1)).map φ.hom) _ _ _
      (map_map_comm (by decide) _) (refl_comm _) (map_map_comm (by decide) _).symm)
    h

/-- The associator holds when it does on objects that meet all isomorphism classes. -/
theorem ProductAlong.isAssociator_of_iso
    (h : ∀ t, ∃ t', Nonempty (t ≅ t') ∧ τ.AssociatorAt t') : τ.IsAssociator := fun t => by
  obtain ⟨t', ⟨φ⟩, ht⟩ := h t
  exact ht.of_iso τ φ

/-- **A left unit law at an isomorphic edge.** -/
theorem ProductAlong.LeftUnitorAt.of_iso {ε : UnitAlong G} {w w' : hoCat (X _⦋1⦌)} (φ : w ≅ w')
    (h : τ.LeftUnitorAt ε w') : τ.LeftUnitorAt ε w :=
  left_unit_of_squares (gw := G.map φ.hom)
    ((Category.id_comp _).symm.trans (ε.hom.naturality ((hoCat.map (X.δ 1)).map φ.hom)))
    (τ.at_naturality ((hoCat.map (X.σ (0 : Fin 2))).map φ.hom) _ _ _ (map_map_comm (by decide) _)
      (symm_comm (map_id_comm (by decide) _)) (map_id_comm (by decide) _).symm)
    h

/-- The left unitor holds when it does on objects that meet all isomorphism classes. -/
theorem ProductAlong.isLeftUnitor_of_iso {ε : UnitAlong G}
    (h : ∀ w, ∃ w', Nonempty (w ≅ w') ∧ τ.LeftUnitorAt ε w') : τ.IsLeftUnitor ε := fun w => by
  obtain ⟨w', ⟨φ⟩, hw⟩ := h w
  exact hw.of_iso τ φ

/-- **A right unit law at an isomorphic edge.** -/
theorem ProductAlong.RightUnitorAt.of_iso {ε : UnitAlong G} {w w' : hoCat (X _⦋1⦌)} (φ : w ≅ w')
    (h : τ.RightUnitorAt ε w') : τ.RightUnitorAt ε w :=
  right_unit_of_squares (gw := G.map φ.hom)
    ((Category.id_comp _).symm.trans (ε.hom.naturality ((hoCat.map (X.δ 0)).map φ.hom)))
    (τ.at_naturality ((hoCat.map (X.σ (1 : Fin 2))).map φ.hom) _ _ _
      (symm_comm (map_id_comm (by decide) _)) (map_map_comm (by decide) _)
      (map_id_comm (by decide) _).symm)
    h

/-- The right unitor holds when it does on objects that meet all isomorphism classes. -/
theorem ProductAlong.isRightUnitor_of_iso {ε : UnitAlong G}
    (h : ∀ w, ∃ w', Nonempty (w ≅ w') ∧ τ.RightUnitorAt ε w') : τ.IsRightUnitor ε := fun w => by
  obtain ⟨w', ⟨φ⟩, hw⟩ := h w
  exact hw.of_iso τ φ

end OneDirection

/-- The two orders of operators of the two indices act alike on morphisms. -/
theorem map_comm_comm (Y : NUpleSimplicialSpace.{u} (2 + 1)) {a a' b b' : SimplexCategory}
    (f : a' ⟶ a) (g : b' ⟶ b) {t t' : hoCat ((firstDirection Y b).obj (op a))} (φ : t ⟶ t') :
    (hoCat.map ((secondDirection Y a').map g.op)).map
          ((hoCat.map ((firstDirection Y b).map f.op)).map φ) ≫
        eqToHom (hoCatObj_map_comm Y f g t') =
      eqToHom (hoCatObj_map_comm Y f g t) ≫
        (hoCat.map ((firstDirection Y b').map f.op)).map
          ((hoCat.map ((secondDirection Y a).map g.op)).map φ) := by
  have e : hoCat.map ((firstDirection Y b).map f.op) ⋙ hoCat.map ((secondDirection Y a').map g.op) =
      hoCat.map ((secondDirection Y a).map g.op) ⋙ hoCat.map ((firstDirection Y b').map f.op) :=
    (hoCat.map_comp _ _).symm.trans
      ((congrArg hoCat.map (firstDirection_map_comm Y f g)).trans (hoCat.map_comp _ _))
  have hφ := Functor.congr_hom e φ
  simp only [Functor.comp_map] at hφ
  erw [hφ, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rfl

variable [BraidedCategory E] {Y : NUpleSimplicialSpace.{u} (2 + 1)}
  {G : BraidedTruncation Y ⥤ E} (τ : ProductAlong (X := firstDirection Y ⦋1⦌) G)
  (υ : ProductAlong (X := secondDirection Y ⦋1⦌) G)

/-- **The interchange at an isomorphic square.** -/
theorem InterchangeAlongAt.of_iso {t t' : hoCat ((firstDirection Y ⦋2⦌).obj (op ⦋2⦌))}
    (φ : t ≅ t') (h : InterchangeAlongAt τ υ t') : InterchangeAlongAt τ υ t :=
  let row := fun i : Fin 3 => (hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ i).op))
  let column := fun i : Fin 3 => (hoCat.map ((firstDirection Y ⦋2⦌).map (SimplexCategory.δ i).op))
  interchange_of_squares
    (gx := (G.mapIso ((hoCat.map ((secondDirection Y ⦋1⦌).δ 1)).mapIso ((column 1).mapIso φ))).hom)
    (τ.at_naturality ((row 2).map φ.hom) _ _ _ (refl_comm _) (refl_comm _) (refl_comm _).symm)
    (τ.at_naturality ((row 0).map φ.hom) _ _ _ (refl_comm _) (refl_comm _) (refl_comm _).symm)
    (υ.at_naturality ((column 1).map φ.hom) _ _ _ (symm_comm (map_comm_comm Y _ _ _))
      (symm_comm (map_comm_comm Y _ _ _)) (refl_comm _).symm)
    (υ.at_naturality ((column 2).map φ.hom) _ _ _ (symm_comm (map_comm_comm Y _ _ _))
      (symm_comm (map_comm_comm Y _ _ _)) (map_comm_comm Y _ _ _).symm)
    (υ.at_naturality ((column 0).map φ.hom) _ _ _ (symm_comm (map_comm_comm Y _ _ _))
      (symm_comm (map_comm_comm Y _ _ _)) (map_comm_comm Y _ _ _).symm)
    (τ.at_naturality ((row 1).map φ.hom) _ _ _ (refl_comm _) (refl_comm _)
      (symm_comm (map_comm_comm Y _ _ _)).symm)
    h

/-- The interchange holds when it does on objects that meet all isomorphism classes. -/
theorem isInterchangeAlong_of_iso
    (h : ∀ t, ∃ t', Nonempty (t ≅ t') ∧ InterchangeAlongAt τ υ t') : IsInterchangeAlong τ υ :=
  fun t => by
  obtain ⟨t', ⟨φ⟩, ht⟩ := h t
  exact ht.of_iso τ υ φ

end HigherFusion

end
