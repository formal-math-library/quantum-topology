import Canon.Lemmas.FurtherTheory.CrossedRibbon.Neutral
import Canon.Lemmas.TensorCat.GCrossed.OfBraidedTwist
import Canon.Lemmas.TensorCat.PointedSkelGCrossed
import Canon.Lemmas.TensorCat.PointedSkelPivotal

/-!
# Ribbon crossed categories: two families of examples

* `FurtherTheory.CrossedRibbon.isGRibbon_ofBraided_iff`: a braided category with trivial action is
  `G`-ribbon exactly when it is a ribbon category with the twist of its pivotal structure.
* `FurtherTheory.CrossedRibbon.isGRibbon_pointed_iff`: a pointed crossed category is `G`-ribbon
  exactly when the weights of the pivotal structure are signs and invariant under the action.
-/

universe w w' v u

namespace FurtherTheory.CrossedRibbon

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

section Duals

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- In a graded rigid category the dual of an object of degree `g` has degree `g⁻¹`. -/
theorem dual_mem_of_grading (γ : Grading G C) (g : G) (X : C) (hX : γ.component g X) :
    γ.component g⁻¹ (Xᘁ : C) := by
  have := γ.monoidalPreadditive
  have := γ.isClosedUnderIsomorphisms g⁻¹
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition (Xᘁ : C)
  refine (γ.component g⁻¹).prop_of_iso e.symm (γ.biproduct_mem g⁻¹ b hb fun a => ?_)
  by_cases hd : d a = g⁻¹
  · exact hd ▸ hY a
  · have h0 : (b.ι a ≫ e.inv) ▷ X ≫ ε_ X (Xᘁ : C) = 0 :=
      γ.eq_zero_of_ne (fun h => hd (eq_inv_of_mul_eq_one_left h)) (γ.tensor_mem (hY a) hX)
        γ.unit_mem _
    have hι : b.ι a = 0 := by
      have h' := congrArg (tensorRightHomEquiv (Y a) X (Xᘁ : C) (𝟙_ C)) h0
      rw [tensorRightHomEquiv_whiskerRight_comp_evaluation] at h'
      have h'' : (b.ι a ≫ e.inv) ≫ (λ_ (Xᘁ : C)).inv = 0 := by
        rw [h']
        change (ρ_ _).inv ≫ _ ≫ _ ≫ (0 : Y a ⊗ X ⟶ 𝟙_ C) ▷ _ = 0
        simp
      rw [Category.assoc] at h''
      exact zero_of_comp_mono _ h''
    have hz : IsZero (Y a) := (IsZero.iff_id_eq_zero _).2 (by rw [← bicone_ι_π_self b a, hι, zero_comp])
    let b₀ : Bicone (fun i : Fin 0 => (Fin.elim0 i : C)) :=
      { pt := Y a, π := fun i => i.elim0, ι := fun i => i.elim0, ι_π := fun i => i.elim0 }
    exact γ.biproduct_mem g⁻¹ b₀ (isBilimitOfTotal b₀ (hz.eq_of_src _ _)) fun i => i.elim0

end Duals

section Braided

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] (γ : Grading G C)
  (hγ : ∀ (g h : G) (X : C), γ.component h X → γ.component (g * h * g⁻¹) X)

/-- For a braided category with trivial action the crossed twist is the twist of the pivotal
structure. -/
theorem crossedTwist_ofBraided (g : G) (X : C) (hX : γ.component g X) :
    (BraidedGCrossed.ofBraided k γ hγ).crossedTwist g X hX =
      (pivotalTwist C pivotalIso pivotalIso_naturality).hom.app X :=
  BraidedGCrossed.ofBraided_kink γ hγ g X hX

/-- A braided category with any grading and trivial action is `G`-ribbon exactly when it is a ribbon
category with the twist of its pivotal structure. -/
theorem isGRibbon_ofBraided_iff :
    (BraidedGCrossed.ofBraided k γ hγ).IsGRibbon ↔
      IsRibbon (pivotalTwist C pivotalIso pivotalIso_naturality) := by
  have key : ∀ g X (hX : γ.component g X) (hY : γ.component g⁻¹ (Xᘁ : C)),
      (((BraidedGCrossed.ofBraided k γ hγ).crossedTwist g⁻¹ (Xᘁ : C) hY ≫
          ((BraidedGCrossed.ofBraided k γ hγ).action.γ g⁻¹ g).hom.app (Xᘁ : C) ≫
            eqToHom (congrArg (fun m =>
              ((BraidedGCrossed.ofBraided k γ hγ).action.F m).obj (Xᘁ : C)) (inv_mul_cancel g)) ≫
              (BraidedGCrossed.ofBraided k γ hγ).action.unitIso.hom.app (Xᘁ : C)) :
            (Xᘁ : C) ⟶ (Xᘁ : C)) =
        (pivotalTwist C pivotalIso pivotalIso_naturality).hom.app (Xᘁ : C) := by
    exact fun g X _ hY =>
      (BraidedGCrossed.ofBraided_transport γ hγ g _).trans (crossedTwist_ofBraided γ hγ g⁻¹ _ hY)
  constructor
  · refine fun h => isRibbon_of_component γ (isTwist_pivotalTwist C) fun g X hX => ?_
    have h' := h.twist_dual g X hX (h.dual_mem g X hX)
    refine rightAdjointMate_eq_of_whiskerRight_comp_evaluation _ _ ?_
    rw [← key g X hX (h.dual_mem g X hX)]
    refine h'.trans ?_
    rw [crossedTwist_ofBraided]
    change (Xᘁ : C) ◁ _ ≫ 𝟙 _ ≫ ε_ X (Xᘁ : C) ≫ 𝟙 _ = _
    simp
  · intro h
    refine ⟨dual_mem_of_grading γ, fun g X => ⟨𝟙 _, ?_, ?_⟩, fun g X hX hY => ?_⟩
    · change 𝟙 (Xᘁ : C) ▷ X ≫ ε_ X (Xᘁ : C) = 𝟙 _ ≫ ε_ X (Xᘁ : C) ≫ 𝟙 _
      simp
    · change X ◁ 𝟙 (Xᘁ : C) ≫ (pivotalIso X).hom ▷ (Xᘁ : C) ≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) =
        𝟙 _ ≫ ((pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C)) ≫ 𝟙 _
      simp
    · change ((BraidedGCrossed.ofBraided k γ hγ).crossedTwist g⁻¹ (Xᘁ : C) hY ≫ _ :
        (Xᘁ : C) ⟶ (Xᘁ : C)) ▷ X ≫ ε_ X (Xᘁ : C) = _
      refine (congrArg (fun f : (Xᘁ : C) ⟶ (Xᘁ : C) => f ▷ X ≫ ε_ X (Xᘁ : C))
        ((key g X hX hY).trans (h.2 X).symm)).trans ?_
      refine (rightAdjointMate_comp_evaluation _).trans ?_
      refine Eq.trans ?_ (congrArg
        (fun f : X ⟶ X => (Xᘁ : C) ◁ f ≫ 𝟙 _ ≫ ε_ X (Xᘁ : C) ≫ 𝟙 _)
        (crossedTwist_ofBraided γ hγ g X hX)).symm
      simp

end Braided

section Pointed

variable {k : Type w} [Field k] {A : Type u} [Group A] {G : Type w'} [Group G]
  (d : A →* G) (Φ : G →* MulAut A) (c : A → A → kˣ)
  (hd : ∀ (g : G) (a : A), d (Φ g a) = g * d a * g⁻¹)
  (hP : ∀ a b : A, Φ (d a) b * a = a * b)
  (hc₁ : ∀ a b b' : A, c a (b * b') = c a b * c a b')
  (hc₂ : ∀ a a' b : A, c (a * a') b = c a (Φ (d a') b) * c a' b)
  (hc₃ : ∀ (g : G) (a b : A), c (Φ g a) (Φ g b) = c a b) (χ : A →* kˣ)

/-- The crossed twist of the line of label `a` has scalar `c(a,a) χ(a)`. -/
theorem crossedTwist_pointed (g : G) (X : PointedSkel k A)
    (hX : (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃).grading.component g X) :
    (@BraidedGCrossed.crossedTwist _ _ _ _ _ _ _ _ _ _ (PointedSkel.charPivotal χ)
      (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃) g X hX).1 =
        (c X.as X.as : k) * (χ X.as : k) := by
  let := PointedSkel.charPivotal χ
  have hb : ((PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃).braiding g X hX X).hom.1 =
      (c X.as X.as : k) := rfl
  unfold BraidedGCrossed.crossedTwist
  simp only [PointedSkel.comp_val, PointedSkel.whiskerLeft_val, PointedSkel.whiskerRight_val,
    PointedSkel.coevaluation_val, PointedSkel.evaluation_val, PointedSkel.associator_hom_val,
    PointedSkel.associator_inv_val, PointedSkel.rightUnitor_hom_val,
    PointedSkel.rightUnitor_inv_val, hb, PointedSkel.charPivotal_hom_val, one_mul, mul_one]

/-- A pointed crossed category is ribbon exactly when the character of the pivotal structure is
invariant under the action and squares to `1`. -/
theorem isGRibbon_pointed_iff :
    @BraidedGCrossed.IsGRibbon _ _ _ _ _ _ _ _ _ _ (PointedSkel.charPivotal χ)
      (PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃) ↔
        (∀ g a, χ (Φ g a) = χ a) ∧ ∀ a, χ a * χ a = 1 := by
  let := PointedSkel.charPivotal χ
  let S := PointedSkel.crossed d Φ c hd hP hc₁ hc₂ hc₃
  have hfix : ∀ a, Φ (d a) a = a := fun a => mul_right_cancel (hP a a)
  have hfix' : ∀ a, Φ (d a) a⁻¹ = a⁻¹ := fun a => by rw [map_inv, hfix]
  have hone : ∀ a, c a 1 = 1 := fun a => by
    simpa using (hc₁ a 1 1).symm
  have hone' : ∀ b, c 1 b = 1 := fun b => by
    simpa using (hc₂ 1 1 b).symm
  have hcinv : ∀ a, c a⁻¹ a⁻¹ = c a a := fun a => by
    have h1 : c a⁻¹ a * c a⁻¹ a⁻¹ = 1 := by rw [← hc₁, mul_inv_cancel, hone]
    have h2 : c a a * c a⁻¹ a = 1 := by
      have h := (hc₂ a a⁻¹ a).symm
      have hinv : Φ (d a⁻¹) a = a := by
        calc Φ (d a⁻¹) a = Φ (d a⁻¹) (Φ (d a) a) := by rw [hfix]
          _ = a := by rw [← MulAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel]; simp
      rw [hinv, mul_inv_cancel, hone'] at h
      exact h
    calc c a⁻¹ a⁻¹ = c a a * c a⁻¹ a * c a⁻¹ a⁻¹ := by rw [h2, one_mul]
      _ = c a a := by rw [mul_assoc, h1, mul_one]
  have hμ : ∀ g X Y, (Functor.LaxMonoidal.μ (S.action.F g) X Y).1 = 1 := fun _ _ _ => rfl
  have hη : ∀ g, (Functor.OplaxMonoidal.η (S.action.F g)).1 = 1 := fun g =>
    PointedSkel.action_η_val Φ g
  have hγ : ∀ g g' X, ((S.action.γ g g').hom.app X).1 = 1 := fun _ _ _ => rfl
  have hmap : ∀ g {X Y : PointedSkel k A} (f : X ⟶ Y), ((S.action.F g).map f).1 = f.1 :=
    fun _ {_ _} _ => rfl
  have hobj : ∀ g X, ((S.action.F g).obj X).as = Φ g X.as := fun _ _ => rfl
  have hu : ∀ Y, (S.action.unitIso.hom.app Y).1 = 1 := fun Y => by
    have h := congrArg Subtype.val (S.action.map_unitIso_hom_app Y)
    rw [hmap, NatTrans.comp_app, PointedSkel.comp_val, hγ, one_mul, GroupAction.congrIso_hom_app, PointedSkel.eqToHom_val] at h
    exact h
  have hθ : ∀ g (X : PointedSkel k A) (hX : S.grading.component g X),
      (S.crossedTwist g X hX).1 = (c X.as X.as : k) * (χ X.as : k) :=
    fun g X hX => crossedTwist_pointed d Φ c hd hP hc₁ hc₂ hc₃ χ g X hX
  change S.IsGRibbon ↔ _
  constructor
  · intro h
    refine ⟨fun g a => ?_, fun a => ?_⟩
    · obtain ⟨φ, h1, h2⟩ := h.isPivotalFunctor g ⟨a⟩
      have e1 := congrArg Subtype.val h1
      have e2 := congrArg Subtype.val h2
      simp only [PointedSkel.comp_val, PointedSkel.whiskerLeft_val, PointedSkel.whiskerRight_val,
        PointedSkel.evaluation_val, PointedSkel.charPivotal_hom_val, hμ, hη, hmap, hobj,
        one_mul, mul_one] at e1 e2
      rw [e1, one_mul] at e2
      exact Units.ext e2
    · have hY : S.grading.component (d a)⁻¹ ((S.action.F (d a)).obj (⟨a⁻¹⟩ : PointedSkel k A)) := by
        change d (Φ (d a) a⁻¹) = (d a)⁻¹
        rw [hfix', map_inv]
      have e := congrArg Subtype.val (h.twist_dual (d a) ⟨a⟩ rfl hY)
      simp only [PointedSkel.comp_val, PointedSkel.whiskerLeft_val, PointedSkel.whiskerRight_val,
        PointedSkel.evaluation_val, PointedSkel.eqToHom_val, hθ, hμ, hη, hmap, hobj, hγ, hu,
        PointedSkel.rightDual_as, hfix', hcinv, map_inv, mul_one] at e
      have e₀ : (c a a : k) * ((χ a)⁻¹ : kˣ) = (c a a : k) * (χ a : k) :=
        e.trans (hθ (d a) ⟨a⟩ rfl)
      have e' := congrArg (fun x : kˣ => x * χ a) (Units.ext (mul_left_cancel₀ (Units.ne_zero _) e₀))
      simp only [inv_mul_cancel] at e'
      exact e'.symm
  · rintro ⟨hinv, hsq⟩
    refine ⟨fun g X hX => ?_, fun g X => ⟨PointedSkel.ofScalar ?_ 1, ?_, ?_⟩,
      fun g X hX hY => PointedSkel.hom_ext ?_⟩
    · exact (map_inv d X.as).trans (congrArg _ hX)
    · exact map_inv (Φ g) X.as
    · refine PointedSkel.hom_ext ?_
      simp only [PointedSkel.comp_val, PointedSkel.whiskerRight_val,
        PointedSkel.evaluation_val, hμ, hη, hmap, mul_one]
      rfl
    · refine PointedSkel.hom_ext ?_
      simp only [PointedSkel.comp_val, PointedSkel.whiskerLeft_val, PointedSkel.whiskerRight_val,
        PointedSkel.evaluation_val, PointedSkel.charPivotal_hom_val,
        hμ, hη, hmap, hobj, hinv, one_mul, mul_one]
      exact one_mul _
    · obtain ⟨a⟩ := X
      have hg : d a = g := hX
      subst hg
      simp only [PointedSkel.comp_val, PointedSkel.whiskerLeft_val, PointedSkel.whiskerRight_val,
        PointedSkel.evaluation_val, PointedSkel.eqToHom_val, hθ, hμ, hη, hmap, hobj, hγ, hu,
        PointedSkel.rightDual_as, hfix', hcinv, map_inv, mul_one]
      rw [inv_eq_of_mul_eq_one_right (hsq a)]

end Pointed

end FurtherTheory.CrossedRibbon
