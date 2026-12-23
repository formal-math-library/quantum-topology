import Canon.Lemmas.HigherFusion.Ribbon.AlongInvariance
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.AlongLaws
import Canon.Lemmas.HigherFusion.Ribbon.DirectionLevels

/-!
# The second product is associative

The comparisons of the two products of a connected triple Segal space along a functor do not ask
for an associativity of the second product.  It follows from the other equations.  On a rectangle
of two by three edges the interchange carries associativity from the two columns to their
composite; a column with a unit at an end is associative by the unit laws; and every column is,
up to isomorphism, the composite of two such columns.

## Main results

* `HigherFusion.ProductAlong.associatorAt_σ_zero`, `HigherFusion.ProductAlong.associatorAt_σ_last`:
  the unit laws give associativity at a unit first or last.
* `HigherFusion.AlongComparisons.associatorAt_composite`: it passes to a composite column.
* `HigherFusion.AlongComparisons.isAssociator_stackIso`: the second product is associative.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type w} [Category.{v} E] [MonoidalCategory E]

/-- A right unit law twice is associativity with a unit last. -/
theorem assoc_unit_last {a b c x : E} (e : 𝟙_ E ⟶ c) [IsIso e] (m : a ⊗ b ⟶ x) (r : b ⊗ c ⟶ b)
    (r' : x ⊗ c ⟶ x) (hr : b ◁ e ≫ r = (ρ_ b).hom) (hr' : x ◁ e ≫ r' = (ρ_ x).hom) :
    (α_ a b c).hom ≫ a ◁ r ≫ m = m ▷ c ≫ r' := by
  rw [← cancel_epi ((a ⊗ b) ◁ e), associator_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    hr, whisker_exchange_assoc, hr']
  simp

/-- A left unit law twice is associativity with a unit first. -/
theorem assoc_unit_first {a b c x : E} (e : 𝟙_ E ⟶ a) [IsIso e] (m : b ⊗ c ⟶ x) (r : a ⊗ b ⟶ b)
    (r' : a ⊗ x ⟶ x) (hr : e ▷ b ≫ r = (λ_ b).hom) (hr' : e ▷ x ≫ r' = (λ_ x).hom) :
    (α_ a b c).hom ≫ a ◁ m ≫ r' = r ▷ c ≫ m := by
  rw [← cancel_epi (e ▷ b ▷ c), associator_naturality_left_assoc, ← whisker_exchange_assoc, hr',
    ← comp_whiskerRight_assoc, hr]
  simp

section OneDirection

variable {X : SimplicialObject (NUpleSimplicialSpace.{u} 1)} {G : hoCat (X _⦋1⦌) ⥤ E}
  (τ : ProductAlong G)

/-- The components of a comparison are invertible. -/
theorem ProductAlong.isIso_at (t : hoCat (X _⦋2⦌)) {a b c : hoCat (X _⦋1⦌)}
    (ha : a = (hoCat.map (X.δ 2)).obj t) (hb : b = (hoCat.map (X.δ 0)).obj t)
    (hc : (hoCat.map (X.δ 1)).obj t = c) : IsIso (τ.at t ha hb hc) :=
  (τ.atIso t ha hb hc).isIso_hom

/-- Associativity at a point between objects and faces named by equalities. -/
theorem ProductAlong.associatorAt_of_named (t : hoCat (X _⦋3⦌))
    {f₀ f₁ f₂ f₃ : hoCat (X _⦋2⦌)} (e₀ : (hoCat.map (X.δ 0)).obj t = f₀)
    (e₁ : (hoCat.map (X.δ 1)).obj t = f₁) (e₂ : (hoCat.map (X.δ 2)).obj t = f₂)
    (e₃ : (hoCat.map (X.δ 3)).obj t = f₃) {a b c ab bc abc : hoCat (X _⦋1⦌)}
    (ha : a = (hoCat.map (X.δ 2)).obj f₃) (hb : b = (hoCat.map (X.δ 0)).obj f₃)
    (hab : (hoCat.map (X.δ 1)).obj f₃ = ab) (hab' : ab = (hoCat.map (X.δ 2)).obj f₁)
    (hc : c = (hoCat.map (X.δ 0)).obj f₁) (habc : (hoCat.map (X.δ 1)).obj f₁ = abc)
    (hb' : b = (hoCat.map (X.δ 2)).obj f₀) (hc' : c = (hoCat.map (X.δ 0)).obj f₀)
    (hbc : (hoCat.map (X.δ 1)).obj f₀ = bc) (ha' : a = (hoCat.map (X.δ 2)).obj f₂)
    (hbc' : bc = (hoCat.map (X.δ 0)).obj f₂) (habc' : (hoCat.map (X.δ 1)).obj f₂ = abc) :
    (α_ (G.obj a) (G.obj b) (G.obj c)).hom ≫ (G.obj a ◁ τ.at f₀ hb' hc' hbc) ≫
          τ.at f₂ ha' hbc' habc' =
        (τ.at f₃ ha hb hab ▷ G.obj c) ≫ τ.at f₁ hab' hc habc →
      τ.AssociatorAt t := by
  subst e₀ e₁ e₂ e₃ ha hb hab hc hbc' habc'
  exact id

variable {ε : UnitAlong G}

/-- Associativity holds where the last of three edges is a unit. -/
theorem ProductAlong.associatorAt_σ_last (hε : τ.IsRightUnitor ε) (w : hoCat (X _⦋2⦌)) :
    τ.AssociatorAt ((hoCat.map (X.σ (2 : Fin 3))).obj w) := by
  refine τ.associatorAt_of_named _
    (f₀ := (hoCat.map (X.σ (1 : Fin 2))).obj ((hoCat.map (X.δ 0)).obj w))
    (f₁ := (hoCat.map (X.σ (1 : Fin 2))).obj ((hoCat.map (X.δ 1)).obj w))
    (hoCatObj_map_map (by decide) w) (hoCatObj_map_map (by decide) w)
    (hoCatObj_map_id (by decide) w) (hoCatObj_map_id (by decide) w)
    (a := (hoCat.map (X.δ 2)).obj w) (b := (hoCat.map (X.δ 0)).obj w)
    (c := (hoCat.map (X.σ (0 : Fin 1))).obj
      ((hoCat.map (X.δ 0)).obj ((hoCat.map (X.δ 0)).obj w)))
    (ab := (hoCat.map (X.δ 1)).obj w) (bc := (hoCat.map (X.δ 0)).obj w)
    (abc := (hoCat.map (X.δ 1)).obj w) rfl rfl rfl (hoCatObj_map_id (by decide) _).symm
    ((congrArg _ (hoCatObj_map_map (f' := SimplexCategory.δ (1 : Fin 3))
      (g' := SimplexCategory.δ (0 : Fin 2)) (by decide) w)).trans
        (hoCatObj_map_map (by decide) _).symm)
    (hoCatObj_map_id (by decide) _) (hoCatObj_map_id (by decide) _).symm
    (hoCatObj_map_map (by decide) _).symm (hoCatObj_map_id (by decide) _) rfl rfl rfl ?_
  exact assoc_unit_last
    (ε.atIso ((hoCat.map (X.δ 0)).obj ((hoCat.map (X.δ 0)).obj w)) rfl).hom
    _ _ _ (hε.eq_at rfl rfl rfl _ _ _)
    (hε.eq_at (hoCatObj_map_map (f' := SimplexCategory.δ (0 : Fin 3))
      (g' := SimplexCategory.δ (0 : Fin 2)) (by decide) w) rfl rfl _ _ _)

/-- Associativity holds where the first of three edges is a unit. -/
theorem ProductAlong.associatorAt_σ_zero (hε : τ.IsLeftUnitor ε) (w : hoCat (X _⦋2⦌)) :
    τ.AssociatorAt ((hoCat.map (X.σ (0 : Fin 3))).obj w) := by
  refine τ.associatorAt_of_named _
    (f₂ := (hoCat.map (X.σ (0 : Fin 2))).obj ((hoCat.map (X.δ 1)).obj w))
    (f₃ := (hoCat.map (X.σ (0 : Fin 2))).obj ((hoCat.map (X.δ 2)).obj w))
    (hoCatObj_map_id (by decide) w) (hoCatObj_map_id (by decide) w)
    (hoCatObj_map_map (by decide) w) (hoCatObj_map_map (by decide) w)
    (a := (hoCat.map (X.σ (0 : Fin 1))).obj
      ((hoCat.map (X.δ 1)).obj ((hoCat.map (X.δ 2)).obj w)))
    (b := (hoCat.map (X.δ 2)).obj w) (c := (hoCat.map (X.δ 0)).obj w)
    (ab := (hoCat.map (X.δ 2)).obj w) (bc := (hoCat.map (X.δ 1)).obj w)
    (abc := (hoCat.map (X.δ 1)).obj w) (hoCatObj_map_map (by decide) _).symm
    (hoCatObj_map_id (by decide) _).symm (hoCatObj_map_id (by decide) _) rfl rfl rfl rfl rfl rfl
    ((congrArg _ (hoCatObj_map_map (f' := SimplexCategory.δ (1 : Fin 3))
      (g' := SimplexCategory.δ (1 : Fin 2)) (by decide) w)).trans
        (hoCatObj_map_map (by decide) _).symm)
    (hoCatObj_map_id (by decide) _).symm (hoCatObj_map_id (by decide) _) ?_
  exact assoc_unit_first
    (ε.atIso ((hoCat.map (X.δ 1)).obj ((hoCat.map (X.δ 2)).obj w)) rfl).hom
    _ _ _ (hε.eq_at rfl rfl rfl _ _ _)
    (hε.eq_at (hoCatObj_map_map (f' := SimplexCategory.δ (2 : Fin 3))
      (g' := SimplexCategory.δ (1 : Fin 2)) (by decide) w) rfl rfl _ _ _)

end OneDirection

variable [BraidedCategory E]

/-- Associativity passes from two columns to their composite by the exchange. -/
theorem associativity_of_columns {a b c ab bc abc a' b' c' ab' bc' abc' p q r pq qr pqr : E}
    {u₀ : b ⊗ c ⟶ bc} {u₁ : ab ⊗ c ⟶ abc} {u₂ : a ⊗ bc ⟶ abc} {u₃ : a ⊗ b ⟶ ab}
    {v₀ : b' ⊗ c' ⟶ bc'} {v₁ : ab' ⊗ c' ⟶ abc'} {v₂ : a' ⊗ bc' ⟶ abc'} {v₃ : a' ⊗ b' ⟶ ab'}
    {w₀ : q ⊗ r ⟶ qr} {w₁ : pq ⊗ r ⟶ pqr} {w₂ : p ⊗ qr ⟶ pqr} {w₃ : p ⊗ q ⟶ pq}
    (t₁ : a ⊗ a' ⟶ p) (t₂ : b ⊗ b' ⟶ q) (t₃ : c ⊗ c' ⟶ r) (t₁₂ : ab ⊗ ab' ⟶ pq)
    (t₂₃ : bc ⊗ bc' ⟶ qr) (t : abc ⊗ abc' ⟶ pqr) (i₁ : IsIso t₁) (i₂ : IsIso t₂) (i₃ : IsIso t₃)
    (h₀ : (t₂ ⊗ₘ t₃) ≫ w₀ = tensorμ b b' c c' ≫ (u₀ ⊗ₘ v₀) ≫ t₂₃)
    (h₁ : (t₁₂ ⊗ₘ t₃) ≫ w₁ = tensorμ ab ab' c c' ≫ (u₁ ⊗ₘ v₁) ≫ t)
    (h₂ : (t₁ ⊗ₘ t₂₃) ≫ w₂ = tensorμ a a' bc bc' ≫ (u₂ ⊗ₘ v₂) ≫ t)
    (h₃ : (t₁ ⊗ₘ t₂) ≫ w₃ = tensorμ a a' b b' ≫ (u₃ ⊗ₘ v₃) ≫ t₁₂)
    (hu : (α_ a b c).hom ≫ (a ◁ u₀) ≫ u₂ = (u₃ ▷ c) ≫ u₁)
    (hv : (α_ a' b' c').hom ≫ (a' ◁ v₀) ≫ v₂ = (v₃ ▷ c') ≫ v₁) :
    (α_ p q r).hom ≫ (p ◁ w₀) ≫ w₂ = (w₃ ▷ r) ≫ w₁ := by
  rw [← cancel_epi ((t₁ ⊗ₘ t₂) ⊗ₘ t₃), associator_naturality_assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, h₀, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, h₃]
  have e₁ : ((tensorμ a a' b b' ≫ (u₃ ⊗ₘ v₃) ≫ t₁₂) ⊗ₘ t₃) ≫ w₁ =
      tensorμ a a' b b' ▷ (c ⊗ c') ≫ tensorμ (a ⊗ b) (a' ⊗ b') c c' ≫
        ((u₃ ▷ c ≫ u₁) ⊗ₘ (v₃ ▷ c' ≫ v₁)) ≫ t := by
    calc _ = (tensorμ a a' b b' ≫ (u₃ ⊗ₘ v₃)) ▷ (c ⊗ c') ≫ (t₁₂ ⊗ₘ t₃) ≫ w₁ := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc]
      _ = _ := by
          rw [h₁, comp_whiskerRight, Category.assoc, tensorμ_natural_left_assoc,
            tensorHom_comp_tensorHom_assoc]
  have e₂ : (t₁ ⊗ₘ (tensorμ b b' c c' ≫ (u₀ ⊗ₘ v₀) ≫ t₂₃)) ≫ w₂ =
      (a ⊗ a') ◁ tensorμ b b' c c' ≫ tensorμ a a' (b ⊗ c) (b' ⊗ c') ≫
        ((a ◁ u₀ ≫ u₂) ⊗ₘ (a' ◁ v₀ ≫ v₂)) ≫ t := by
    calc _ = (a ⊗ a') ◁ (tensorμ b b' c c' ≫ (u₀ ⊗ₘ v₀)) ≫ (t₁ ⊗ₘ t₂₃) ≫ w₂ := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.assoc]
      _ = _ := by
          rw [h₂, whiskerLeft_comp, Category.assoc, tensorμ_natural_right_assoc,
            tensorHom_comp_tensorHom_assoc]
  rw [e₁, e₂, ← hu, ← hv]
  simp only [← tensorHom_comp_tensorHom, Category.assoc]
  rw [reassoc_of% (tensor_associativity a a' b b' c c')]

variable {Y : NUpleSimplicialSpace.{u} (2 + 1)} {G : BraidedTruncation Y ⥤ E}
  (A : AlongComparisons G)


/-- The edge of a column of a rectangle is that of the row. -/
theorem column_edge_eq {a : SimplexCategory} (f : (⦋1⦌ : SimplexCategory) ⟶ a)
    {b c d : SimplexCategory} (g : c ⟶ b) (h : d ⟶ c)
    (T : hoCat ((firstDirection Y b).obj (op a))) :
    (hoCat.map ((secondDirection Y ⦋1⦌).map h.op)).obj
        ((hoCat.map ((secondDirection Y ⦋1⦌).map g.op)).obj
          ((hoCat.map ((firstDirection Y b).map f.op)).obj T)) =
      (hoCat.map ((firstDirection Y d).map f.op)).obj
        ((hoCat.map ((secondDirection Y a).map h.op)).obj
          ((hoCat.map ((secondDirection Y a).map g.op)).obj T)) :=
  (congrArg (hoCat.map ((secondDirection Y ⦋1⦌).map h.op)).obj
    (hoCatObj_map_comm Y f g T)).trans (hoCatObj_map_comm Y f h _)

/-- **Associativity passes to the composite of two columns.** -/
theorem AlongComparisons.associatorAt_composite
    (T : hoCat ((firstDirection Y ⦋3⦌).obj (op ⦋2⦌)))
    (hL : ProductAlong.AssociatorAt (X := secondDirection Y ⦋1⦌) A.stackIso
      ((hoCat.map ((firstDirection Y ⦋3⦌).δ 2)).obj T))
    (hR : ProductAlong.AssociatorAt (X := secondDirection Y ⦋1⦌) A.stackIso
      ((hoCat.map ((firstDirection Y ⦋3⦌).δ 0)).obj T)) :
    ProductAlong.AssociatorAt (X := secondDirection Y ⦋1⦌) A.stackIso
      ((hoCat.map ((firstDirection Y ⦋3⦌).δ 1)).obj T) := by
  let row : Fin 3 → Fin 4 → hoCat ((firstDirection Y ⦋1⦌).obj (op ⦋2⦌)) := fun k i =>
    (hoCat.map ((secondDirection Y ⦋2⦌).δ k)).obj
      ((hoCat.map ((secondDirection Y ⦋2⦌).δ i)).obj T)
  let tr : ∀ k i, _ := fun k i => A.tensorIso.at (row k i)
    (column_edge_eq (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ i) (SimplexCategory.δ k) T)
    (column_edge_eq (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.δ i) (SimplexCategory.δ k) T)
    (column_edge_eq (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ i)
      (SimplexCategory.δ k) T).symm
  have : ∀ k i, IsIso (tr k i) := fun k i => A.tensorIso.isIso_at _ _ _ _
  refine associativity_of_columns (tr 2 3) (tr 0 3) (tr 0 1) (tr 1 3) (tr 0 2) (tr 1 2)
    (this 2 3) (this 0 3) (this 0 1) ?_ ?_ ?_ ?_ hL hR
  · exact IsInterchangeAlong.eq_at A.interchange_eq
      ((hoCat.map ((secondDirection Y ⦋2⦌).δ 0)).obj T)
      (hoCatObj_map_map (X := secondDirection Y ⦋2⦌) (by decide) T)
      (hoCatObj_map_map (X := secondDirection Y ⦋2⦌) (by decide) T)
      (hoCatObj_map_map (X := secondDirection Y ⦋2⦌) (by decide) T)
      (hoCatObj_map_comm Y _ _ T).symm
      (hoCatObj_map_comm Y _ _ T).symm (hoCatObj_map_comm Y _ _ T).symm _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _
  · exact IsInterchangeAlong.eq_at A.interchange_eq
      ((hoCat.map ((secondDirection Y ⦋2⦌).δ 1)).obj T)
      rfl (hoCatObj_map_map (X := secondDirection Y ⦋2⦌) (by decide) T)
      (hoCatObj_map_map (X := secondDirection Y ⦋2⦌) (by decide) T)
      (hoCatObj_map_comm Y _ _ T).symm
      (hoCatObj_map_comm Y _ _ T).symm (hoCatObj_map_comm Y _ _ T).symm _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _
  · exact IsInterchangeAlong.eq_at A.interchange_eq
      ((hoCat.map ((secondDirection Y ⦋2⦌).δ 2)).obj T)
      rfl rfl (hoCatObj_map_map (X := secondDirection Y ⦋2⦌) (by decide) T)
      (hoCatObj_map_comm Y _ _ T).symm
      (hoCatObj_map_comm Y _ _ T).symm (hoCatObj_map_comm Y _ _ T).symm _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _
  · exact IsInterchangeAlong.eq_at A.interchange_eq
      ((hoCat.map ((secondDirection Y ⦋2⦌).δ 3)).obj T)
      rfl rfl rfl (hoCatObj_map_comm Y _ _ T).symm
      (hoCatObj_map_comm Y _ _ T).symm (hoCatObj_map_comm Y _ _ T).symm _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ _

section Units

variable {X : SimplicialObject (NUpleSimplicialSpace.{u} (0 + 1))} (hX : IsSegalObject X)

include hX

/-- A chain of two with a unit last has the first edge as its composite. -/
theorem IsSegalObject.nonempty_iso_of_last {W : hoCat (X.obj (op ⦋2⦌))}
    {p : hoCat (X.obj (op ⦋0⦌))}
    (e : (hoCat.map (X.δ 0)).obj W ≅ (hoCat.map (X.σ (0 : Fin 1))).obj p) :
    Nonempty ((hoCat.map (X.δ 1)).obj W ≅ (hoCat.map (X.δ 2)).obj W) := by
  let v := (hoCat.map (X.δ 2)).obj W
  have := hX.isEquivalence_split_of_eq (m := 1) (n := 1) rfl
    (f := SimplexCategory.δ (2 : Fin 3)) (g := SimplexCategory.δ (0 : Fin 3))
    (by decide) (by decide)
  obtain ⟨u⟩ := hX.nonempty_unique_hom_zero p ((hoCat.map (X.δ 0)).obj v)
  obtain ⟨u'⟩ := hX.nonempty_unique_hom_zero ((hoCat.map (X.δ 0)).obj v) p
  obtain ⟨u''⟩ := hX.nonempty_unique_hom_zero p p
  obtain ⟨u'''⟩ := hX.nonempty_unique_hom_zero ((hoCat.map (X.δ 0)).obj v)
    ((hoCat.map (X.δ 0)).obj v)
  let i : p ≅ (hoCat.map (X.δ 0)).obj v :=
    ⟨u.default, u'.default, (u''.uniq _).trans (u''.uniq _).symm,
      (u'''.uniq _).trans (u'''.uniq _).symm⟩
  let f : W ≅ (hoCat.map (X.σ (1 : Fin 2))).obj v :=
    ((hoCat.map (X.map (SimplexCategory.δ (2 : Fin 3)).op)).prod'
      (hoCat.map (X.map (SimplexCategory.δ (0 : Fin 3)).op))).preimageIso
      (Iso.prod (eqToIso (hoCatObj_map_id (by decide) v).symm)
        (e ≪≫ (hoCat.map (X.σ (0 : Fin 1))).mapIso i ≪≫
          eqToIso (hoCatObj_map_map (by decide) v)))
  exact ⟨(hoCat.map (X.δ 1)).mapIso f ≪≫ eqToIso (hoCatObj_map_id (by decide) v)⟩

/-- A chain of two with a unit first has the last edge as its composite. -/
theorem IsSegalObject.nonempty_iso_of_first {W : hoCat (X.obj (op ⦋2⦌))}
    {p : hoCat (X.obj (op ⦋0⦌))}
    (e : (hoCat.map (X.δ 2)).obj W ≅ (hoCat.map (X.σ (0 : Fin 1))).obj p) :
    Nonempty ((hoCat.map (X.δ 1)).obj W ≅ (hoCat.map (X.δ 0)).obj W) := by
  let v := (hoCat.map (X.δ 0)).obj W
  have := hX.isEquivalence_split_of_eq (m := 1) (n := 1) rfl
    (f := SimplexCategory.δ (2 : Fin 3)) (g := SimplexCategory.δ (0 : Fin 3))
    (by decide) (by decide)
  obtain ⟨u⟩ := hX.nonempty_unique_hom_zero p ((hoCat.map (X.δ 1)).obj v)
  obtain ⟨u'⟩ := hX.nonempty_unique_hom_zero ((hoCat.map (X.δ 1)).obj v) p
  obtain ⟨u''⟩ := hX.nonempty_unique_hom_zero p p
  obtain ⟨u'''⟩ := hX.nonempty_unique_hom_zero ((hoCat.map (X.δ 1)).obj v)
    ((hoCat.map (X.δ 1)).obj v)
  let i : p ≅ (hoCat.map (X.δ 1)).obj v :=
    ⟨u.default, u'.default, (u''.uniq _).trans (u''.uniq _).symm,
      (u'''.uniq _).trans (u'''.uniq _).symm⟩
  let f : W ≅ (hoCat.map (X.σ (0 : Fin 2))).obj v :=
    ((hoCat.map (X.map (SimplexCategory.δ (2 : Fin 3)).op)).prod'
      (hoCat.map (X.map (SimplexCategory.δ (0 : Fin 3)).op))).preimageIso
      (Iso.prod (e ≪≫ (hoCat.map (X.σ (0 : Fin 1))).mapIso i ≪≫
          eqToIso (hoCatObj_map_map (by decide) v))
        (eqToIso (hoCatObj_map_id (by decide) v).symm))
  exact ⟨(hoCat.map (X.δ 1)).mapIso f ≪≫ eqToIso (hoCatObj_map_id (by decide) v)⟩

end Units

variable (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)

include hY hc in
/-- The units of the two products are isomorphic. -/
theorem nonempty_iso_units (p : hoCat ((secondDirection Y ⦋1⦌).obj (op ⦋0⦌))) :
    ∃ q : hoCat ((firstDirection Y ⦋1⦌).obj (op ⦋0⦌)),
      Nonempty ((hoCat.map ((secondDirection Y ⦋1⦌).σ (0 : Fin 1))).obj p ≅
        (hoCat.map ((firstDirection Y ⦋1⦌).σ (0 : Fin 1))).obj q) := by
  obtain ⟨z⟩ := (isSegalObject_firstDirection hY hc ⦋0⦌).nonempty_zero
  have h₂ := isSegalObject_secondDirection hY hc
  let z' := (hoCat.map ((firstDirection Y ⦋0⦌).σ (0 : Fin 1))).obj z
  obtain ⟨u⟩ := h₂.nonempty_unique_hom_zero p z'
  obtain ⟨u'⟩ := h₂.nonempty_unique_hom_zero z' p
  obtain ⟨u''⟩ := h₂.nonempty_unique_hom_zero p p
  obtain ⟨u'''⟩ := h₂.nonempty_unique_hom_zero z' z'
  let i : p ≅ z' := ⟨u.default, u'.default, (u''.uniq _).trans (u''.uniq _).symm,
    (u'''.uniq _).trans (u'''.uniq _).symm⟩
  exact ⟨(hoCat.map ((secondDirection Y ⦋0⦌).σ (0 : Fin 1))).obj z,
    ⟨(hoCat.map ((secondDirection Y ⦋1⦌).σ (0 : Fin 1))).mapIso i ≪≫
      eqToIso (hoCatObj_map_comm Y _ _ z)⟩⟩

include hY hc in
/-- **The second product is associative.** -/
theorem AlongComparisons.isAssociator_stackIso :
    ProductAlong.IsAssociator (X := secondDirection Y ⦋1⦌) A.stackIso := by
  refine ProductAlong.isAssociator_of_iso (X := secondDirection Y ⦋1⦌) _ fun t => ?_
  let X₁ := secondDirection Y ⦋1⦌
  let h₁ := isSegalObject_firstDirection hY hc
  let h₂ := isSegalObject_secondDirection hY hc
  let L := (hoCat.map (X₁.σ (2 : Fin 3))).obj ((hoCat.map (X₁.δ 3)).obj t)
  let R := (hoCat.map (X₁.σ (0 : Fin 3))).obj ((hoCat.map (X₁.σ (0 : Fin 2))).obj
    ((hoCat.map (X₁.δ 0)).obj ((hoCat.map (X₁.δ 1)).obj t)))
  have := (h₁ ⦋3⦌).isEquivalence_split_of_eq (m := 1) (n := 1) rfl
    (f := SimplexCategory.δ (2 : Fin 3)) (g := SimplexCategory.δ (0 : Fin 3))
    (by decide) (by decide)
  let D := (hoCat.map ((firstDirection Y ⦋3⦌).map (SimplexCategory.δ (2 : Fin 3)).op)).prod'
    (hoCat.map ((firstDirection Y ⦋3⦌).map (SimplexCategory.δ (0 : Fin 3)).op))
  let T := D.objPreimage (L, R)
  let eL := (CategoryTheory.Prod.fst _ _).mapIso (D.objObjPreimageIso (L, R))
  let eR := (CategoryTheory.Prod.snd _ _).mapIso (D.objObjPreimageIso (L, R))
  let M := (hoCat.map ((firstDirection Y ⦋3⦌).δ 1)).obj T
  -- the edges of the composite column
  have edge : ∀ e : (⦋1⦌ : SimplexCategory) ⟶ ⦋3⦌,
      (∀ p, (hoCat.map (X₁.map e.op)).obj R = (hoCat.map (X₁.σ (0 : Fin 1))).obj p →
        Nonempty ((hoCat.map (X₁.map e.op)).obj M ≅ (hoCat.map (X₁.map e.op)).obj L)) ∧
      ∀ p, (hoCat.map (X₁.map e.op)).obj L = (hoCat.map (X₁.σ (0 : Fin 1))).obj p →
        Nonempty ((hoCat.map (X₁.map e.op)).obj M ≅ (hoCat.map (X₁.map e.op)).obj R) := by
    intro e
    let W := (hoCat.map ((secondDirection Y ⦋2⦌).map e.op)).obj T
    let x₀ := eqToIso (hoCatObj_map_comm Y (SimplexCategory.δ (0 : Fin 3)) e T).symm ≪≫
      (hoCat.map (X₁.map e.op)).mapIso eR
    let x₂ := eqToIso (hoCatObj_map_comm Y (SimplexCategory.δ (2 : Fin 3)) e T).symm ≪≫
      (hoCat.map (X₁.map e.op)).mapIso eL
    let x₁ := eqToIso (hoCatObj_map_comm Y (SimplexCategory.δ (1 : Fin 3)) e T)
    constructor <;> intro p hp <;> obtain ⟨q, ⟨j⟩⟩ := nonempty_iso_units hY hc p
    · obtain ⟨k⟩ := (h₁ ⦋1⦌).nonempty_iso_of_last (W := W) (x₀ ≪≫ eqToIso hp ≪≫ j)
      exact ⟨x₁ ≪≫ k ≪≫ x₂⟩
    · obtain ⟨k⟩ := (h₁ ⦋1⦌).nonempty_iso_of_first (W := W) (x₂ ≪≫ eqToIso hp ≪≫ j)
      exact ⟨x₁ ≪≫ k ≪≫ x₀⟩
  -- operators on the two columns
  have hL : ∀ {d : SimplexCategory} {e : d ⟶ ⦋3⦌} (g : d ⟶ ⦋3⦌),
      e ≫ SimplexCategory.σ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4) = g →
      (hoCat.map (X₁.map e.op)).obj L = (hoCat.map (X₁.map g.op)).obj t := by
    rintro d e _ rfl
    simp only [L, op_comp, Functor.map_comp, hoCat.map_comp]
    rfl
  have hR : ∀ {d : SimplexCategory} {e : d ⟶ ⦋3⦌} (g : d ⟶ ⦋3⦌),
      e ≫ SimplexCategory.σ (0 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) ≫
        SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (1 : Fin 4) = g →
      (hoCat.map (X₁.map e.op)).obj R = (hoCat.map (X₁.map g.op)).obj t := by
    rintro d e _ rfl
    simp only [R, op_comp, Functor.map_comp, hoCat.map_comp]
    rfl
  have hdeg : ∀ {v : (⦋0⦌ : SimplexCategory) ⟶ ⦋3⦌},
      (hoCat.map (X₁.map (SimplexCategory.σ (0 : Fin 1) ≫ v).op)).obj t =
        (hoCat.map (X₁.σ (0 : Fin 1))).obj ((hoCat.map (X₁.map v.op)).obj t) := by
    intro v
    simp only [op_comp, Functor.map_comp, hoCat.map_comp]
    rfl
  have : ((chainOperator X₁ (SimplexCategory.subinterval (n := 3) 0 1 (by omega))).prod'
      ((chainOperator X₁ (SimplexCategory.subinterval (n := 3) 1 1 (by omega))).prod'
        (chainOperator X₁ (SimplexCategory.subinterval (n := 3) 2 1
          (by omega))))).IsEquivalence := h₂.isEquivalence_triple
  obtain ⟨k₀⟩ := (edge (SimplexCategory.subinterval (n := 3) 0 1 (by omega))).1 _
    ((hR (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (by decide)).trans hdeg)
  obtain ⟨k₁⟩ := (edge (SimplexCategory.subinterval (n := 3) 1 1 (by omega))).1 _
    ((hR (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (by decide)).trans hdeg)
  obtain ⟨k₂⟩ := (edge (SimplexCategory.subinterval (n := 3) 2 1 (by omega))).2 _
    ((hL (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋3⦌ 2) (by decide)).trans hdeg)
  let φ : t ≅ M := Iso.symm (Functor.preimageIso
    ((chainOperator X₁ (SimplexCategory.subinterval (n := 3) 0 1 (by omega))).prod'
      ((chainOperator X₁ (SimplexCategory.subinterval (n := 3) 1 1 (by omega))).prod'
        (chainOperator X₁ (SimplexCategory.subinterval (n := 3) 2 1 (by omega)))))
    (Iso.prod (k₀ ≪≫ eqToIso (hL _ (by decide)))
      (Iso.prod (k₁ ≪≫ eqToIso (hL _ (by decide))) (k₂ ≪≫ eqToIso (hR _ (by decide))))))
  exact ⟨M, ⟨φ⟩, A.associatorAt_composite T
    (ProductAlong.AssociatorAt.of_iso (X := X₁) _ eL
      (ProductAlong.associatorAt_σ_last (X := X₁) _ A.stackRightUnitor_eq _))
    (ProductAlong.AssociatorAt.of_iso (X := X₁) _ eR
      (ProductAlong.associatorAt_σ_zero (X := X₁) _ A.stackLeftUnitor_eq _))⟩

end HigherFusion

end
