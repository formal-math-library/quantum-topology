import Canon.Lemmas.HigherFusion.Ribbon.AlongComparisons
import Canon.Lemmas.HigherFusion.UnitLaws

/-!
# The laws of the products read along a functor, between named objects

The comparisons of the two products read along a functor are isomorphisms between the values of
any objects equal to the edges of a triangle, natural in the triangle, and their equations hold
between any such names.

## Main definitions

* `HigherFusion.ProductAlong.atIso`, `HigherFusion.UnitAlong.atIso`: the comparisons.

## Main results

* `HigherFusion.ProductAlong.IsAssociator.eq_at`, `HigherFusion.IsInterchangeAlong.eq_at`.
-/

universe v u w

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

variable {E : Type w} [Category.{v} E] [MonoidalCategory E]

section OneDirection

variable {X : SimplicialObject (NUpleSimplicialSpace.{u} 1)} {G : hoCat (X _⦋1⦌) ⥤ E}

/-- The comparison between objects equal to the three edges, as an isomorphism. -/
def ProductAlong.atIso (τ : ProductAlong G) (t : hoCat (X _⦋2⦌)) {a b c : hoCat (X _⦋1⦌)}
    (ha : a = (hoCat.map (X.δ 2)).obj t) (hb : b = (hoCat.map (X.δ 0)).obj t)
    (hc : (hoCat.map (X.δ 1)).obj t = c) : G.obj a ⊗ G.obj b ≅ G.obj c :=
  (G.mapIso (eqToIso ha) ⊗ᵢ G.mapIso (eqToIso hb)) ≪≫ τ.app t ≪≫ G.mapIso (eqToIso hc)

/-- Its morphism is the comparison. -/
theorem ProductAlong.atIso_hom (τ : ProductAlong G) (t : hoCat (X _⦋2⦌))
    {a b c : hoCat (X _⦋1⦌)} (ha : a = (hoCat.map (X.δ 2)).obj t)
    (hb : b = (hoCat.map (X.δ 0)).obj t) (hc : (hoCat.map (X.δ 1)).obj t = c) :
    (τ.atIso t ha hb hc).hom = τ.at t ha hb hc :=
  rfl

/-- The comparison at equal triangles between equal objects is the same. -/
theorem ProductAlong.atIso_heq (τ : ProductAlong G) {t t' : hoCat (X _⦋2⦌)} (h : t = t')
    {a b c a' b' c' : hoCat (X _⦋1⦌)} (ea : a = a') (eb : b = b') (ec : c = c')
    (ha : a = (hoCat.map (X.δ 2)).obj t) (hb : b = (hoCat.map (X.δ 0)).obj t)
    (hc : (hoCat.map (X.δ 1)).obj t = c) (ha' : a' = (hoCat.map (X.δ 2)).obj t')
    (hb' : b' = (hoCat.map (X.δ 0)).obj t') (hc' : (hoCat.map (X.δ 1)).obj t' = c') :
    HEq (τ.atIso t ha hb hc) (τ.atIso t' ha' hb' hc') := by
  subst h ea eb ec
  rfl

/-- The comparison is natural in the triangle. -/
theorem ProductAlong.at_natural (τ : ProductAlong G) {J : Type*} [Category J]
    {P : J ⥤ hoCat (X _⦋2⦌)} {A B C : J ⥤ hoCat (X _⦋1⦌)}
    (hA : A = P ⋙ hoCat.map (X.δ 2)) (hB : B = P ⋙ hoCat.map (X.δ 0))
    (hC : P ⋙ hoCat.map (X.δ 1) = C) {t t' : J} (f : t ⟶ t') :
    (G.map (A.map f) ⊗ₘ G.map (B.map f)) ≫
        τ.at (P.obj t') (Functor.congr_obj hA t') (Functor.congr_obj hB t')
          (Functor.congr_obj hC t') =
      τ.at (P.obj t) (Functor.congr_obj hA t) (Functor.congr_obj hB t) (Functor.congr_obj hC t) ≫
        G.map (C.map f) := by
  subst hA hB hC
  have h := τ.hom.naturality (P.map f)
  have e : ∀ {x y z : E} (m : x ⊗ y ⟶ z), (𝟙 x ⊗ₘ 𝟙 y) ≫ m ≫ 𝟙 z = m := by simp
  simp only [ProductAlong.at, eqToHom_refl, CategoryTheory.Functor.map_id]
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (fun u => _ ≫ u) (e _)
  · exact congrArg (fun u => u ≫ _) (e _).symm

/-- The unit between equal objects, as an isomorphism. -/
def UnitAlong.atIso (η : UnitAlong G) (t : hoCat (X _⦋0⦌)) {c : hoCat (X _⦋1⦌)}
    (hc : (hoCat.map (X.σ (0 : Fin 1))).obj t = c) : 𝟙_ E ≅ G.obj c :=
  η.app t ≪≫ G.mapIso (eqToIso hc)

/-- Between the named object itself it is the unit. -/
theorem UnitAlong.atIso_rfl (η : UnitAlong G) (t : hoCat (X _⦋0⦌)) :
    (η.atIso t (c := (hoCat.map (X.σ (0 : Fin 1))).obj t) rfl).hom = η.hom.app t :=
  (congrArg (η.hom.app t ≫ ·) (G.map_id _)).trans (Category.comp_id _)

/-- The unit at equal points is the same. -/
theorem UnitAlong.atIso_heq (η : UnitAlong G) {t t' : hoCat (X _⦋0⦌)} (h : t = t')
    {c c' : hoCat (X _⦋1⦌)} (ec : c = c') (hc : (hoCat.map (X.σ (0 : Fin 1))).obj t = c)
    (hc' : (hoCat.map (X.σ (0 : Fin 1))).obj t' = c') :
    HEq (η.atIso t hc) (η.atIso t' hc') := by
  subst h ec
  rfl

/-- The unit is natural in the point. -/
theorem UnitAlong.at_natural (η : UnitAlong G) {J : Type*} [Category J]
    {P : J ⥤ hoCat (X _⦋0⦌)} {C : J ⥤ hoCat (X _⦋1⦌)}
    (hC : P ⋙ hoCat.map (X.σ (0 : Fin 1)) = C) {t t' : J} (f : t ⟶ t') :
    (η.atIso (P.obj t) (Functor.congr_obj hC t)).hom ≫ G.map (C.map f) =
      (η.atIso (P.obj t') (Functor.congr_obj hC t')).hom := by
  subst hC
  refine (congrArg (· ≫ _) (η.atIso_rfl _)).trans (Eq.trans ?_ (η.atIso_rfl _).symm)
  exact (η.hom.naturality (P.map f)).symm.trans (Category.id_comp _)

/-- **The associativity between named objects.** -/
theorem ProductAlong.IsAssociator.eq_at {τ : ProductAlong G} (h : τ.IsAssociator)
    (s : hoCat (X _⦋3⦌)) {t₀ t₁ t₂ t₃ : hoCat (X _⦋2⦌)}
    (e₀ : (hoCat.map (X.δ 0)).obj s = t₀) (e₁ : (hoCat.map (X.δ 1)).obj s = t₁)
    (e₂ : (hoCat.map (X.δ 2)).obj s = t₂) (e₃ : (hoCat.map (X.δ 3)).obj s = t₃)
    {a b c ab bc x : hoCat (X _⦋1⦌)} (a₃ : a = (hoCat.map (X.δ 2)).obj t₃)
    (b₃ : b = (hoCat.map (X.δ 0)).obj t₃) (c₃ : (hoCat.map (X.δ 1)).obj t₃ = ab)
    (a₁ : ab = (hoCat.map (X.δ 2)).obj t₁) (b₁ : c = (hoCat.map (X.δ 0)).obj t₁)
    (c₁ : (hoCat.map (X.δ 1)).obj t₁ = x) (a₀ : b = (hoCat.map (X.δ 2)).obj t₀)
    (b₀ : c = (hoCat.map (X.δ 0)).obj t₀) (c₀ : (hoCat.map (X.δ 1)).obj t₀ = bc)
    (a₂ : a = (hoCat.map (X.δ 2)).obj t₂) (b₂ : bc = (hoCat.map (X.δ 0)).obj t₂)
    (c₂ : (hoCat.map (X.δ 1)).obj t₂ = x) :
    (τ.at t₃ a₃ b₃ c₃ ▷ G.obj c) ≫ τ.at t₁ a₁ b₁ c₁ =
      (α_ (G.obj a) (G.obj b) (G.obj c)).hom ≫ (G.obj a ◁ τ.at t₀ a₀ b₀ c₀) ≫
        τ.at t₂ a₂ b₂ c₂ := by
  subst e₀ e₁ e₂ e₃ a₃ b₃ c₃ b₁ b₂ c₂
  exact (h s).symm

/-- **The left unit law between named objects.** -/
theorem ProductAlong.IsLeftUnitor.eq_at {τ : ProductAlong G} {η : UnitAlong G}
    (h : τ.IsLeftUnitor η) {w d : hoCat (X _⦋1⦌)} {p : hoCat (X _⦋0⦌)} {t : hoCat (X _⦋2⦌)}
    (ep : (hoCat.map (X.δ 1)).obj w = p) (et : (hoCat.map (X.σ (0 : Fin 2))).obj w = t)
    (hd : (hoCat.map (X.σ (0 : Fin 1))).obj p = d) (ha : d = (hoCat.map (X.δ 2)).obj t)
    (hb : w = (hoCat.map (X.δ 0)).obj t) (hc : (hoCat.map (X.δ 1)).obj t = w) :
    (η.atIso p hd).hom ▷ G.obj w ≫ τ.at t ha hb hc = (λ_ (G.obj w)).hom := by
  subst ep et hd
  rw [h w, tensorHom_id, η.atIso_rfl]

/-- **The right unit law between named objects.** -/
theorem ProductAlong.IsRightUnitor.eq_at {τ : ProductAlong G} {η : UnitAlong G}
    (h : τ.IsRightUnitor η) {w d : hoCat (X _⦋1⦌)} {p : hoCat (X _⦋0⦌)} {t : hoCat (X _⦋2⦌)}
    (ep : (hoCat.map (X.δ 0)).obj w = p) (et : (hoCat.map (X.σ (1 : Fin 2))).obj w = t)
    (hd : (hoCat.map (X.σ (0 : Fin 1))).obj p = d) (ha : w = (hoCat.map (X.δ 2)).obj t)
    (hb : d = (hoCat.map (X.δ 0)).obj t) (hc : (hoCat.map (X.δ 1)).obj t = w) :
    G.obj w ◁ (η.atIso p hd).hom ≫ τ.at t ha hb hc = (ρ_ (G.obj w)).hom := by
  subst ep et hd
  rw [h w, id_tensorHom, η.atIso_rfl]

end OneDirection

/-- **The interchange between named objects.** -/
theorem IsInterchangeAlong.eq_at [BraidedCategory E] {Y : NUpleSimplicialSpace.{u} (2 + 1)}
    {G : BraidedTruncation Y ⥤ E} {τ : ProductAlong (X := firstDirection Y ⦋1⦌) G}
    {υ : ProductAlong (X := secondDirection Y ⦋1⦌) G} (h : IsInterchangeAlong τ υ)
    (t : hoCat ((firstDirection Y ⦋2⦌).obj (op ⦋2⦌)))
    {r₀ r₁ r₂ : hoCat ((firstDirection Y ⦋1⦌).obj (op ⦋2⦌))}
    {k₀ k₁ k₂ : hoCat ((secondDirection Y ⦋1⦌).obj (op ⦋2⦌))}
    (e₀ : (hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ 0).op)).obj t = r₀)
    (e₁ : (hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ 1).op)).obj t = r₁)
    (e₂ : (hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ 2).op)).obj t = r₂)
    (f₀ : (hoCat.map ((firstDirection Y ⦋2⦌).map (SimplexCategory.δ 0).op)).obj t = k₀)
    (f₁ : (hoCat.map ((firstDirection Y ⦋2⦌).map (SimplexCategory.δ 1).op)).obj t = k₁)
    (f₂ : (hoCat.map ((firstDirection Y ⦋2⦌).map (SimplexCategory.δ 2).op)).obj t = k₂)
    {A B C D AB CD AC BD Z : BraidedTruncation Y}
    (hA : A = (hoCat.map ((firstDirection Y ⦋1⦌).δ 2)).obj r₂)
    (hB : B = (hoCat.map ((firstDirection Y ⦋1⦌).δ 0)).obj r₂)
    (hAB : (hoCat.map ((firstDirection Y ⦋1⦌).δ 1)).obj r₂ = AB)
    (hC : C = (hoCat.map ((firstDirection Y ⦋1⦌).δ 2)).obj r₀)
    (hD : D = (hoCat.map ((firstDirection Y ⦋1⦌).δ 0)).obj r₀)
    (hCD : (hoCat.map ((firstDirection Y ⦋1⦌).δ 1)).obj r₀ = CD)
    (hAC' : AC = (hoCat.map ((firstDirection Y ⦋1⦌).δ 2)).obj r₁)
    (hBD' : BD = (hoCat.map ((firstDirection Y ⦋1⦌).δ 0)).obj r₁)
    (hZ' : (hoCat.map ((firstDirection Y ⦋1⦌).δ 1)).obj r₁ = Z)
    (hAB' : AB = (hoCat.map ((secondDirection Y ⦋1⦌).δ 2)).obj k₁)
    (hCD' : CD = (hoCat.map ((secondDirection Y ⦋1⦌).δ 0)).obj k₁)
    (hZ : (hoCat.map ((secondDirection Y ⦋1⦌).δ 1)).obj k₁ = Z)
    (hA' : A = (hoCat.map ((secondDirection Y ⦋1⦌).δ 2)).obj k₂)
    (hC' : C = (hoCat.map ((secondDirection Y ⦋1⦌).δ 0)).obj k₂)
    (hAC : (hoCat.map ((secondDirection Y ⦋1⦌).δ 1)).obj k₂ = AC)
    (hB' : B = (hoCat.map ((secondDirection Y ⦋1⦌).δ 2)).obj k₀)
    (hD' : D = (hoCat.map ((secondDirection Y ⦋1⦌).δ 0)).obj k₀)
    (hBD : (hoCat.map ((secondDirection Y ⦋1⦌).δ 1)).obj k₀ = BD) :
    (τ.at r₂ hA hB hAB ⊗ₘ τ.at r₀ hC hD hCD) ≫ υ.at k₁ hAB' hCD' hZ =
      tensorμ (G.obj A) (G.obj B) (G.obj C) (G.obj D) ≫
        (υ.at k₂ hA' hC' hAC ⊗ₘ υ.at k₀ hB' hD' hBD) ≫ τ.at r₁ hAC' hBD' hZ' := by
  subst e₀ e₁ e₂ f₀ f₁ f₂ hA hB hAB hC hD hCD hAC' hBD' hZ
  exact h t

end HigherFusion

end
