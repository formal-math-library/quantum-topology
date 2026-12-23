import Canon.HigherFusion.Ribbon.BraidedTruncation
import Canon.Lemmas.HigherFusion.UnitLaws

/-!
# Laws that follow for comparisons of the two products

For comparisons of the tensor product with the composite edge the right unit law follows from
associativity and the left unit law, and the interchange makes the comparisons of the units of
the two directions agree.

## Main results

* `HigherFusion.EdgeProduct.isRightUnitor_of_associator`: the right unit law.
* `HigherFusion.EdgeUnit.app_eq_of_interchange`: the two comparisons of the unit agree.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

/-- The right unitor of a comparison follows from the associator and the left unitor. -/
theorem EdgeProduct.isRightUnitor_of_associator {X : SimplicialObject (NUpleSimplicialSpace.{u} 1)}
    [MonoidalCategory (hoCat (X _⦋1⦌))] (τ : EdgeProduct X) (ε : EdgeUnit X)
    (hα : τ.IsAssociator) (hl : τ.IsLeftUnitor ε) : τ.IsRightUnitor ε := by
  intro w
  let v := (hoCat.map (X.δ 0)).obj w
  let e := (hoCat.map (X.σ (0 : Fin 1))).obj v
  let r := (hoCat.map (X.σ (1 : Fin 2))).obj w
  let l := (hoCat.map (X.σ (0 : Fin 2))).obj e
  let t := (hoCat.map (X.σ (2 : Fin 3))).obj r
  let R : w ⊗ e ≅ w := τ.at r (hoCatObj_map_id (by decide) w).symm
    (hoCatObj_map_map (by decide) w) (hoCatObj_map_id (by decide) w)
  have hface : ∀ i : Fin 4, (hoCat.map (X.δ i)).obj t = if i = 0 then l else r := by
    intro i
    fin_cases i
    · exact ((hoCatObj_map_map (f' := SimplexCategory.δ (0 : Fin 3))
          (g' := SimplexCategory.σ (1 : Fin 2)) (by decide) r).trans
        (congrArg (hoCat.map (X.σ (1 : Fin 2))).obj
          (hoCatObj_map_map (f' := SimplexCategory.δ (0 : Fin 2))
            (g' := SimplexCategory.σ (0 : Fin 1)) (by decide) w))).trans
        (hoCatObj_map_map (f' := SimplexCategory.σ (0 : Fin 1))
          (g' := SimplexCategory.σ (0 : Fin 2)) (by decide) v)
    · exact (hoCatObj_map_map (f' := SimplexCategory.δ (1 : Fin 3))
          (g' := SimplexCategory.σ (1 : Fin 2)) (by decide) r).trans
        (congrArg (hoCat.map (X.σ (1 : Fin 2))).obj (hoCatObj_map_id (by decide) w))
    · exact hoCatObj_map_id (by decide) r
    · exact hoCatObj_map_id (by decide) r
  have aux : ∀ (t₀ t₁ t₂ t₃ : hoCat (X _⦋2⦌)) (a b c ab bc abc : hoCat (X _⦋1⦌))
      (_ : t₀ = l) (_ : t₁ = r) (_ : t₂ = r) (_ : t₃ = r) (_ : a = w) (_ : b = e) (_ : c = e)
      (_ : ab = w) (_ : bc = e) (_ : abc = w) p₀ q₀ s₀ p₁ q₁ s₁ p₂ q₂ s₂ p₃ q₃ s₃,
      (α_ a b c).hom ≫ (a ◁ (τ.at t₀ (a := b) (b := c) (c := bc) p₀ q₀ s₀).hom) ≫
          (τ.at t₂ (a := a) (b := bc) (c := abc) p₂ q₂ s₂).hom =
        ((τ.at t₃ (a := a) (b := b) (c := ab) p₃ q₃ s₃).hom ▷ c) ≫
          (τ.at t₁ (a := ab) (b := c) (c := abc) p₁ q₁ s₁).hom →
      ∀ p q s, (α_ w e e).hom ≫ (w ◁ (τ.at l (a := e) (b := e) (c := e) p q s).hom) =
        R.hom ▷ e := by
    rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl p₀ q₀ s₀ p₁ q₁ s₁ p₂ q₂ s₂ p₃
        q₃ s₃ h p q s
    rw [← cancel_mono R.hom]
    simpa only [Category.assoc] using h
  have aux' : ∀ (v' : hoCat (X _⦋0⦌)) (_ : v' = v) p q s,
      (λ_ e).hom = (ε.hom.app v' ⊗ₘ 𝟙 e) ≫
        (τ.at l (a := (hoCat.map (X.σ (0 : Fin 1))).obj v') (b := e) (c := e) p q s).hom →
      ∀ p' q' s', (λ_ e).hom =
        (ε.hom.app v ▷ e) ≫ (τ.at l (a := e) (b := e) (c := e) p' q' s').hom := by
    rintro _ rfl p q s h p' q' s'
    rw [← tensorHom_id]
    exact h
  have hv : (hoCat.map (X.δ 1)).obj e = v := hoCatObj_map_id (by decide) v
  have pl := (hoCatObj_map_map (X := X) (f := SimplexCategory.σ (0 : Fin 2))
    (g := SimplexCategory.δ 2) (f' := SimplexCategory.δ (1 : Fin 2))
    (g' := SimplexCategory.σ (0 : Fin 1)) (by decide) e).trans
      (congrArg (hoCat.map (X.σ (0 : Fin 1))).obj hv)
  have hL := aux' _ hv _ _ _ (hl e) pl.symm (hoCatObj_map_id (by decide) e).symm
    (hoCatObj_map_id (by decide) e)
  have h0 := hface 0
  have h1 := hface 1
  have h2 := hface 2
  have h3 := hface 3
  simp only [↓reduceIte, if_neg (by decide : ¬ (1 : Fin 4) = 0),
    if_neg (by decide : ¬ (2 : Fin 4) = 0), if_neg (by decide : ¬ (3 : Fin 4) = 0)] at h0 h1 h2 h3
  have hd2 : (hoCat.map (X.δ 2)).obj r = w := hoCatObj_map_id (by decide) w
  have hd1 : (hoCat.map (X.δ 1)).obj r = w := hoCatObj_map_id (by decide) w
  have hd0 : (hoCat.map (X.δ 0)).obj r = e := hoCatObj_map_map (by decide) w
  have hA := aux _ _ _ _ _ _ _ _ _ _ h0 h1 h2 h3
    ((congrArg (hoCat.map (X.δ 2)).obj h3).trans hd2)
    ((congrArg (hoCat.map (X.δ 0)).obj h3).trans hd0)
    ((congrArg (hoCat.map (X.δ 0)).obj h1).trans hd0)
    ((congrArg (hoCat.map (X.δ 1)).obj h3).trans hd1)
    ((congrArg (hoCat.map (X.δ 0)).obj h2).trans hd0)
    ((congrArg (hoCat.map (X.δ 1)).obj h2).trans hd1)
    _ _ _ _ _ _ _ _ _ _ _ _ (hα t)
    pl.symm (hoCatObj_map_id (by decide) e).symm (hoCatObj_map_id (by decide) e)
  let ev : 𝟙_ (hoCat (X _⦋1⦌)) ≅ e := ε.app v
  change (ρ_ w).hom = (𝟙 w ⊗ₘ ev.hom) ≫ R.hom
  rw [id_tensorHom]
  refine (right_unit_of_left ev hL.symm ?_).symm
  rw [← hA, Category.assoc]

/-- The identity operator fixes objects. -/
theorem hoCatObj_map_identity {X : SimplicialObject (NUpleSimplicialSpace.{u} 1)}
    {a : SimplexCategory}
    (x : hoCat (X.obj (op a))) : (hoCat.map (X.map (𝟙 a).op)).obj x = x := by
  rw [op_id, X.map_id, hoCat.map_id]
  rfl

/-- A composite operator to a point acts as any other. -/
theorem hoCatObj_map_collapse {X : SimplicialObject (NUpleSimplicialSpace.{u} 1)}
    {b c : SimplexCategory} (f : b ⟶ ⦋0⦌) (g : c ⟶ b) (h : c ⟶ ⦋0⦌) (x : hoCat (X _⦋0⦌)) :
    (hoCat.map (X.map g.op)).obj ((hoCat.map (X.map f.op)).obj x) =
      (hoCat.map (X.map h.op)).obj x := by
  exact (hoCatObj_map_map (f' := h) (g' := 𝟙 c) (Subsingleton.elim _ _) x).trans
    (hoCatObj_map_identity _)

/-- The two comparisons of the unit agree at doubly degenerate points, by the interchange
there. -/
theorem EdgeUnit.app_eq_of_interchange {Y : NUpleSimplicialSpace.{u} (2 + 1)}
    [m : MonoidalCategory (BraidedTruncation Y)] [BraidedCategory (BraidedTruncation Y)]
    (τ : EdgeProduct (firstDirection Y ⦋1⦌)) (η : EdgeUnit (firstDirection Y ⦋1⦌))
    (υ : @EdgeProduct (secondDirection Y ⦋1⦌) m) (ζ : @EdgeUnit (secondDirection Y ⦋1⦌) m)
    (hτ : τ.IsLeftUnitor η) (hυ : @EdgeProduct.IsLeftUnitor (secondDirection Y ⦋1⦌) m υ ζ)
    (hi : IsInterchange Y τ υ) (v : hoCat ((firstDirection Y ⦋0⦌).obj (op ⦋0⦌))) :
    η.hom.app ((hoCat.map ((secondDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v) =
      ζ.hom.app ((hoCat.map ((firstDirection Y ⦋0⦌).σ (0 : Fin 1))).obj v) ≫
        eqToHom (hoCatObj_map_comm Y _ _ v) := by
  let s : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ := SimplexCategory.σ 0
  let q : (⦋2⦌ : SimplexCategory) ⟶ ⦋0⦌ := SimplexCategory.σ (0 : Fin 2) ≫ s
  let v₁ := (hoCat.map ((secondDirection Y ⦋0⦌).map s.op)).obj v
  let v₂ := (hoCat.map ((firstDirection Y ⦋0⦌).map s.op)).obj v
  let e : BraidedTruncation Y := (hoCat.map ((firstDirection Y ⦋1⦌).map s.op)).obj v₁
  have h₂ : (hoCat.map ((secondDirection Y ⦋1⦌).map s.op)).obj v₂ = e := hoCatObj_map_comm Y s s v
  let R := (hoCat.map ((firstDirection Y ⦋1⦌).map q.op)).obj v₁
  let Q := (hoCat.map ((secondDirection Y ⦋1⦌).map q.op)).obj v₂
  have hR : ∀ i : Fin 3, (hoCat.map ((firstDirection Y ⦋1⦌).δ i)).obj R = e := fun i =>
    hoCatObj_map_collapse _ _ _ _
  have hQ : ∀ i : Fin 3, (hoCat.map ((secondDirection Y ⦋1⦌).δ i)).obj Q = e := fun i =>
    (hoCatObj_map_collapse _ _ s _).trans h₂
  let T := (τ.at R (hR 2).symm (hR 0).symm (hR 1)).hom
  let U := (@EdgeProduct.at (secondDirection Y ⦋1⦌) m υ Q e e e
    (hQ 2).symm (hQ 0).symm (hQ 1)).hom
  let a : 𝟙_ _ ≅ e := η.app v₁
  let b : 𝟙_ _ ≅ e := ζ.app v₂ ≪≫ eqToIso h₂
  let t := (hoCat.map ((firstDirection Y ⦋2⦌).map q.op)).obj
    ((hoCat.map ((secondDirection Y ⦋0⦌).map q.op)).obj v)
  have hrow : ∀ i : Fin 3,
      (hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ i).op)).obj t = R := fun i =>
    (hoCatObj_map_comm Y q (SimplexCategory.δ i) _).trans
      (congrArg (hoCat.map ((firstDirection Y ⦋1⦌).map q.op)).obj
        (hoCatObj_map_collapse _ _ s _))
  have hcol : ∀ i : Fin 3,
      (hoCat.map ((firstDirection Y ⦋2⦌).map (SimplexCategory.δ i).op)).obj t = Q := fun i =>
    (hoCatObj_map_collapse _ _ s _).trans (hoCatObj_map_comm Y s q v).symm
  have hT : (λ_ e).hom = a.hom ▷ e ≫ T := by
    have aux : ∀ (r : hoCat ((firstDirection Y ⦋1⦌).obj (op ⦋2⦌))) (_ : r = R) (w)
        (_ : w = v₁) p₀ p₁ p₂,
        (λ_ e).hom = (η.hom.app w ⊗ₘ 𝟙 e) ≫
          (τ.at r (a := (hoCat.map ((firstDirection Y ⦋1⦌).σ (0 : Fin 1))).obj w)
            (b := e) (c := e) p₀ p₁ p₂).hom →
        (λ_ e).hom = a.hom ▷ e ≫ T := by
      rintro _ rfl _ rfl p₀ p₁ p₂ h
      rw [← tensorHom_id]
      exact h
    exact aux _ (hoCatObj_map_collapse _ _ q _) _
      ((hoCatObj_map_collapse _ _ (𝟙 _) _).trans (hoCatObj_map_identity _))
      _ _ _ (hτ e)
  have hU : (λ_ e).hom = b.hom ▷ e ≫ U := by
    let : MonoidalCategory (hoCat ((secondDirection Y ⦋1⦌).obj (op ⦋1⦌))) := m
    have aux : ∀ (r : hoCat ((secondDirection Y ⦋1⦌).obj (op ⦋2⦌))) (_ : r = Q) (w)
        (_ : w = v₂) (x : BraidedTruncation Y) (_ : x = e)
        (p₀ : (hoCat.map ((secondDirection Y ⦋1⦌).σ (0 : Fin 1))).obj w =
          (hoCat.map ((secondDirection Y ⦋1⦌).δ 2)).obj r) p₁ p₂,
        (λ_ x).hom = (ζ.hom.app w ⊗ₘ 𝟙 x) ≫
          (@EdgeProduct.at (secondDirection Y ⦋1⦌) m υ r
            ((hoCat.map ((secondDirection Y ⦋1⦌).σ (0 : Fin 1))).obj w) x x p₀ p₁ p₂).hom →
        (λ_ e).hom = b.hom ▷ e ≫ U := by
      rintro _ rfl _ rfl _ rfl p₀ p₁ p₂ h
      have ch : ∀ (x : BraidedTruncation Y) (hx : x = e)
          (f : 𝟙_ (BraidedTruncation Y) ⟶ x) (p₀ : x = (hoCat.map ((secondDirection Y ⦋1⦌).δ 2)).obj
            Q),
          (f ⊗ₘ 𝟙 e) ≫ (@EdgeProduct.at (secondDirection Y ⦋1⦌) m υ Q x e e p₀ p₁ p₂).hom =
            (f ≫ eqToHom hx) ▷ e ≫ U := by
        rintro _ rfl f p₀
        rw [eqToHom_refl, Category.comp_id, ← tensorHom_id]
      exact h.trans (ch _ h₂ _ p₀)
    exact aux _ ((congrArg (hoCat.map ((secondDirection Y ⦋1⦌).σ (0 : Fin 2))).obj h₂.symm).trans
        (hoCatObj_map_collapse _ _ q _)) _
      ((congrArg (hoCat.map ((secondDirection Y ⦋1⦌).δ 1)).obj h₂.symm).trans
        ((hoCatObj_map_collapse _ _ (𝟙 _) _).trans (hoCatObj_map_identity _)))
      e rfl _ _ _ (hυ e)
  have hI : (T ⊗ₘ T) ≫ U = tensorμ e e e e ≫ (U ⊗ₘ U) ≫ T := by
    have aux : ∀ (r₀ r₁ r₂ : hoCat ((firstDirection Y ⦋1⦌).obj (op ⦋2⦌)))
        (c₀ c₁ c₂ : hoCat ((secondDirection Y ⦋1⦌).obj (op ⦋2⦌))) (_ : r₀ = R) (_ : r₁ = R)
        (_ : r₂ = R) (_ : c₀ = Q) (_ : c₁ = Q) (_ : c₂ = Q)
        (A B K D AB KD AK BD M : BraidedTruncation Y) (_ : A = e) (_ : B = e) (_ : K = e)
        (_ : D = e) (_ : AB = e) (_ : KD = e) (_ : AK = e) (_ : BD = e) (_ : M = e)
        a₂ b₂ d₂ a₀ b₀ d₀ x₁ y₁ z₁ x₂ y₂ z₂ x₀ y₀ z₀ a₁ b₁ d₁,
        ((τ.at r₂ (a := A) (b := B) (c := AB) a₂ b₂ d₂).hom ⊗ₘ
            (τ.at r₀ (a := K) (b := D) (c := KD) a₀ b₀ d₀).hom) ≫
          (@EdgeProduct.at (secondDirection Y ⦋1⦌) m υ c₁ AB KD M x₁ y₁ z₁).hom =
        tensorμ A B K D ≫
          ((@EdgeProduct.at (secondDirection Y ⦋1⦌) m υ c₂ A K AK x₂ y₂ z₂).hom ⊗ₘ
            (@EdgeProduct.at (secondDirection Y ⦋1⦌) m υ c₀ B D BD x₀ y₀ z₀).hom) ≫
          (τ.at r₁ (a := AK) (b := BD) (c := M) a₁ b₁ d₁).hom →
        (T ⊗ₘ T) ≫ U = tensorμ e e e e ≫ (U ⊗ₘ U) ≫ T := by
      rintro _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
        rfl a₂ b₂ d₂ a₀ b₀ d₀ x₁ y₁ z₁ x₂ y₂ z₂ x₀ y₀ z₀ a₁ b₁ d₁ h
      exact h
    have hedge : ∀ i j : Fin 3, (hoCat.map ((firstDirection Y ⦋1⦌).δ i)).obj
        ((hoCat.map ((secondDirection Y ⦋2⦌).map (SimplexCategory.δ j).op)).obj t) = e := fun i j =>
      (congrArg (hoCat.map ((firstDirection Y ⦋1⦌).δ i)).obj (hrow j)).trans (hR i)
    exact aux _ _ _ _ _ _ (hrow 0) (hrow 1) (hrow 2) (hcol 0) (hcol 1) (hcol 2) _ _ _ _ _ _ _ _ _
      (hedge 2 2) (hedge 0 2) (hedge 2 0) (hedge 0 0) (hedge 1 2) (hedge 1 0) (hedge 2 1)
      (hedge 0 1) ((congrArg (hoCat.map ((secondDirection Y ⦋1⦌).δ 1)).obj (hcol 1)).trans (hQ 1))
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hi t)
  exact (congrArg Iso.hom (units_eq_of_interchange a b (idem_of_left_unit a hT.symm)
    (idem_of_left_unit b hU.symm) hI)).symm

end HigherFusion

end
