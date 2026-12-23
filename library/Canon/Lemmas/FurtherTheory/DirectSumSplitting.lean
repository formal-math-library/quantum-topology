import Canon.Lemmas.Bicategory.DirectSum.Adjoint
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.MonadSplits

/-!
# Products of monads split through direct sums

In a locally additive bicategory let a monad be the product of finitely many monads on the same
object, each split by an adjunction whose counit has a section. Then the direct sum of the objects
that split the factors splits the product.

## Main results

* `FurtherTheory.splitsThrough_sum`: the splitting.
* `FurtherTheory.familyDirectSum`: a direct sum of two copies of an object, as one of a family.
* `FurtherTheory.mapMul_comp_map₂`: pseudofunctors preserve morphisms of monads.
-/

universe w v u w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherTheory

/-- A morphism of monads goes to a morphism of monads. -/
theorem mapMul_comp_map₂ {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂}
    [Bicategory.{w₂, v₂} C] (F : B ⥤ᵖ C) {a : B} {t s : a ⟶ a} {m : t ≫ t ⟶ t} {n : s ≫ s ⟶ s}
    (q : t ⟶ s) (h : m ≫ q = q ▷ t ≫ s ◁ q ≫ n) :
    mapMul F m ≫ F.map₂ q = F.map₂ q ▷ F.map t ≫ F.map s ◁ F.map₂ q ≫ mapMul F n := by
  have h' := congrArg F.map₂ h
  simp only [PrelaxFunctor.map₂_comp, F.map₂_whisker_right, F.map₂_whisker_left,
    Category.assoc, Iso.inv_hom_id_assoc] at h'
  rw [mapMul, Category.assoc, h', Iso.inv_hom_id_assoc]
  rfl

variable {B : Type u} [Bicategory.{w, v} B]

/-- The monad of an adjunction carried along an isomorphism of the left adjoint. -/
theorem adjunctionMul_ofIsoLeft {a c : B} {l l' : a ⟶ c} {r : c ⟶ a}
    (adj : Bicategory.Adjunction l r) (e : l ≅ l') :
    adjunctionMul (adj.ofIsoLeft e) ≫ e.inv ▷ r =
      e.inv ▷ r ▷ (l' ≫ r) ≫ (l ≫ r) ◁ e.inv ▷ r ≫ adjunctionMul adj := by
  simp only [adjunctionMul, Adjunction.ofIsoLeft]
  calc _ = 𝟙 _ ⊗≫ (l' ◁ (r ◁ e.inv ≫ adj.counit) ≫ e.inv ▷ 𝟙 c) ▷ r ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- The left adjoint of a splitting may be replaced by an isomorphic 1-morphism. -/
theorem exists_splitting_of_iso {a c : B} {t : a ⟶ a} {m : t ≫ t ⟶ t} {l l' : a ⟶ c} {r : c ⟶ a}
    (adj : Bicategory.Adjunction l r) {s : 𝟙 c ⟶ r ≫ l} (hs : s ≫ adj.counit = 𝟙 (𝟙 c))
    (ψ : l ≫ r ≅ t) (hψ : adjunctionMul adj ≫ ψ.hom = ψ.hom ▷ (l ≫ r) ≫ t ◁ ψ.hom ≫ m)
    (e : l ≅ l') :
    ∃ adj' : Bicategory.Adjunction l' r, (∃ s' : 𝟙 c ⟶ r ≫ l', s' ≫ adj'.counit = 𝟙 (𝟙 c)) ∧
      ∃ ψ' : l' ≫ r ≅ t,
        adjunctionMul adj' ≫ ψ'.hom = ψ'.hom ▷ (l' ≫ r) ≫ t ◁ ψ'.hom ≫ m := by
  refine ⟨adj.ofIsoLeft e, ⟨s ≫ r ◁ e.hom, ?_⟩, whiskerRightIso e.symm r ≪≫ ψ, ?_⟩
  · change (s ≫ r ◁ e.hom) ≫ r ◁ e.inv ≫ adj.counit = _
    simp [hs]
  · simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [reassoc_of% adjunctionMul_ofIsoLeft adj e, hψ]
    simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc ψ.hom (e.inv ▷ r)]

variable [∀ a b : B, Preadditive (a ⟶ b)] [IsLocallyAdditive B]

/-- A direct sum of two copies of an object, as one of a family. -/
def familyDirectSum {X : B} (S : BinaryDirectSum X X) : FamilyDirectSum fun _ : Bool => X where
  pt := S.pt
  π j := cond j S.π₁ S.π₂
  incl j := cond j S.ι₁ S.ι₂
  unit
    | true => S.ιπ₁
    | false => S.ιπ₂
  orth {i j} h := by
    cases i <;> cases j
    · exact absurd rfl h
    · exact S.isZero_ι₂_π₁
    · exact S.isZero_ι₁_π₂
    · exact absurd rfl h
  split
    | true => S.biconeIso.inv ≫ S.bicone.fst
    | false => S.biconeIso.inv ≫ S.bicone.snd
  merge
    | true => S.bicone.inl ≫ S.biconeIso.hom
    | false => S.bicone.inr ≫ S.biconeIso.hom
  merge_split
    | true => by simp
    | false => by simp
  total := by
    rw [Fintype.sum_bool]
    simp only [Category.assoc]
    have h := congrArg (fun t => S.biconeIso.inv ≫ t ≫ S.biconeIso.hom)
      (IsBilimit.binary_total S.isBilimit)
    simpa [Preadditive.add_comp, Preadditive.comp_add] using h

variable {J : Type} [Fintype J]

/-- **A product of monads is split through the direct sum** of objects that split the factors. -/
theorem splitsThrough_sum {x : J → B} (T : FamilyDirectSum x) {a : B} {t : a ⟶ a}
    {m : t ≫ t ⟶ t} {s : J → (a ⟶ a)} {n : ∀ j, s j ≫ s j ⟶ s j}
    (h : ∀ j, SplitsThrough (s j) (n j) (x j)) (q : ∀ j, t ⟶ s j) (i : ∀ j, s j ⟶ t)
    (hself : ∀ j, i j ≫ q j = 𝟙 (s j)) (hne : ∀ j j', j ≠ j' → i j ≫ q j' = 0)
    (hsum : ∑ j, q j ≫ i j = 𝟙 t)
    (hq : ∀ j, m ≫ q j = q j ▷ t ≫ s j ◁ q j ≫ n j) :
    SplitsThrough t m T.pt := by
  classical
  choose l r adj hs ψ hψ using h
  obtain ⟨L, hL⟩ := exists_comp_iso_of_orthogonal T.π T.incl (fun j => ⟨T.unit j⟩) T.orth l
  have H := fun j =>
    exists_splitting_of_iso (adj j) (hs j).choose_spec (ψ j) (hψ j) (hL j).some.symm
  choose A hA ψ' hψ' using H
  choose σ hσ using hA
  let R : T.pt ⟶ a := ⨁ fun j => T.π j ≫ r j
  let ρ (j : J) : R ⟶ T.π j ≫ r j := biproduct.π (fun j => T.π j ≫ r j) j
  let κ (j : J) : T.π j ≫ r j ⟶ R := biproduct.ι (fun j => T.π j ≫ r j) j
  let adj' : Bicategory.Adjunction L R := T.rightAdjunctionOfProjections L A
  have hc : ∀ j, adj'.counit ▷ T.π j = (α_ _ _ _).hom ≫ ρ j ▷ (L ≫ T.π j) ≫ (α_ _ _ _).hom ≫
      T.π j ◁ (A j).counit ≫ (ρ_ _).hom ≫ (λ_ _).inv :=
    (T.exists_counit_of_projections L A).choose_spec
  let p (j : J) : L ≫ R ⟶ s j := L ◁ ρ j ≫ (α_ _ _ _).inv ≫ (ψ' j).hom
  let p' (j : J) : s j ⟶ L ≫ R := (ψ' j).inv ≫ (α_ _ _ _).hom ≫ L ◁ κ j
  have hp : ∀ j, p' j ≫ p j = 𝟙 (s j) := by
    intro j
    simp only [p, p', ρ, κ, Category.assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, biproduct.ι_π_self]
    simp
  have hpne : ∀ j j', j ≠ j' → p' j ≫ p j' = 0 := by
    intro j j' hj
    have h0 : L ◁ κ j ≫ L ◁ ρ j' = 0 := by
      rw [← Bicategory.whiskerLeft_comp, biproduct.ι_π_ne _ hj, whiskerLeft_zero']
    simp only [p, p', Category.assoc]
    rw [reassoc_of% h0]
    simp
  have hpsum : ∑ j, p j ≫ p' j = 𝟙 (L ≫ R) := by
    have h₁ : ∀ j, p j ≫ p' j = L ◁ (ρ j ≫ κ j) := fun j => by simp [p, p']
    rw [Finset.sum_congr rfl fun j _ => h₁ j, ← Bicategory.whiskerLeft_sum, biproduct.total,
      Bicategory.whiskerLeft_id]
  obtain ⟨s', hs'⟩ : ∃ s' : 𝟙 T.pt ⟶ R ≫ L, ∀ j, s' ▷ T.π j = (λ_ _).hom ≫ (ρ_ _).inv ≫
      T.π j ◁ σ j ≫ (α_ _ _ _).inv ≫ κ j ▷ (L ≫ T.π j) ≫ (α_ _ _ _).inv := T.exists_whiskerRight _
  let Φ : L ≫ R ⟶ t := ∑ j, p j ≫ i j
  let Ψ : t ⟶ L ≫ R := ∑ j, q j ≫ p' j
  have hΦ : ∀ j, Φ ≫ q j = p j := by
    intro j
    simp only [Φ, Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_eq_single j (fun j' _ hj => by rw [hne j' j hj, comp_zero]) (by simp), hself,
      Category.comp_id]
  have hΨ : ∀ j, Ψ ≫ p j = q j := by
    intro j
    simp only [Ψ, Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_eq_single j (fun j' _ hj => by rw [hpne j' j hj, comp_zero]) (by simp), hp,
      Category.comp_id]
  have hmul : ∀ j, adjunctionMul adj' ≫ p j = p j ▷ (L ≫ R) ≫ s j ◁ p j ≫ n j := by
    intro j
    have h₁ : adjunctionMul adj' ≫ L ◁ ρ j ≫ (α_ _ _ _).inv =
        (L ◁ ρ j ≫ (α_ _ _ _).inv) ▷ (L ≫ R) ≫
          ((L ≫ T.π j) ≫ r j) ◁ (L ◁ ρ j ≫ (α_ _ _ _).inv) ≫ adjunctionMul (A j) := by
      simp only [adjunctionMul]
      calc _ = 𝟙 _ ⊗≫ L ◁ (adj'.counit ▷ R ≫ 𝟙 T.pt ◁ ρ j) ⊗≫ 𝟙 _ := by bicategory
        _ = 𝟙 _ ⊗≫ (L ≫ R ≫ L) ◁ ρ j ⊗≫ L ◁ (adj'.counit ▷ T.π j) ▷ r j ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
        _ = 𝟙 _ ⊗≫ L ◁ (R ◁ (L ◁ ρ j) ≫ ρ j ▷ (L ≫ T.π j ≫ r j)) ⊗≫
            (L ≫ T.π j) ◁ (A j).counit ▷ r j ⊗≫ 𝟙 _ := by rw [hc]; bicategory
        _ = _ := by rw [whisker_exchange]; bicategory
    have h₂ : p j = (L ◁ ρ j ≫ (α_ _ _ _).inv) ≫ (ψ' j).hom := (Category.assoc _ _ _).symm
    have h₃ : adjunctionMul adj' ≫ p j = ((L ◁ ρ j ≫ (α_ _ _ _).inv) ▷ (L ≫ R) ≫
        ((L ≫ T.π j) ≫ r j) ◁ (L ◁ ρ j ≫ (α_ _ _ _).inv)) ≫
          adjunctionMul (A j) ≫ (ψ' j).hom := by
      rw [h₂, ← Category.assoc, h₁]
      simp only [Category.assoc]
    rw [h₃, hψ', h₂]
    generalize L ◁ ρ j ≫ (α_ _ _ _).inv = f
    simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc (ψ' j).hom f]
  refine ⟨L, R, adj', ⟨s', T.eq_of_whiskerRight fun j => ?_⟩, ⟨Φ, Ψ, ?_, ?_⟩, ?_⟩
  · rw [comp_whiskerRight, hs', hc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← comp_whiskerRight_assoc, biproduct.ι_π_self]
    simp only [id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]
    rw [← Bicategory.whiskerLeft_comp_assoc, hσ]
    simp
  · simp only [Ψ, Preadditive.comp_sum, reassoc_of% hΦ, hpsum]
  · simp only [Φ, Preadditive.comp_sum, reassoc_of% hΨ, hsum]
  · have hext : ∀ {f g : (L ≫ R) ≫ L ≫ R ⟶ t}, (∀ j, f ≫ q j = g ≫ q j) → f = g := by
      intro f g hfg
      rw [← Category.comp_id f, ← Category.comp_id g, ← hsum, Preadditive.comp_sum,
        Preadditive.comp_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [reassoc_of% hfg j]
    refine hext fun j => ?_
    change (adjunctionMul adj' ≫ Φ) ≫ q j = (Φ ▷ (L ≫ R) ≫ t ◁ Φ ≫ m) ≫ q j
    rw [Category.assoc, hΦ, hmul]
    simp only [Category.assoc, hq]
    rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← Bicategory.whiskerLeft_comp_assoc, hΦ]

end FurtherTheory
