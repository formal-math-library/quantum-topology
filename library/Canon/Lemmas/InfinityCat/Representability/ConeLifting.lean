import Canon.Lemmas.InfinityCat.Limits.ConeSpace
import Canon.Lemmas.InfinityCat.Representability.SquareExtension

/-!
# Lifts of limit cones to a left fibration with an initial vertex

Let `π : U ⟶ D` be a left fibration whose total space has a strongly initial vertex `u` and let
`c` be a strongly final cone over `p : K ⟶ D`.  Then the lifts to `U` of the cone `c`, constant in
`K` over the apex, restrict to the lifts of `p` by a map with the right lifting property against
monomorphisms: a family of lifts of `p` is joined to `u` by initiality, the family of cones so
obtained with apex the image of `u` is joined to `c` by finality, and the result is lifted along
`π`.  This is the reason why corepresentable functors preserve limits.

## Main results

* `InfinityCat.exists_lift_cone`: the lifting property.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Opposite

namespace InfinityCat

variable {K D U B W Z : SSet.{u}}

/-- The square of a family of cones over a family of edges: the two intervals exchanged. -/
noncomputable abbrev familyToSquare (K Z : SSet.{u}) :
    (K ⊗ (Z ⊗ Δ[1])) ⊗ Δ[1] ⟶ ((K ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift
      (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ fst _ _))
      (snd _ _))
    (fst _ _ ≫ snd _ _ ≫ snd _ _)

/-- The family of cones over a family of edges of a square: the two intervals exchanged. -/
noncomputable abbrev squareToFamily (K Z : SSet.{u}) :
    ((K ⊗ Z) ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ (Z ⊗ Δ[1])) ⊗ Δ[1] :=
  CartesianMonoidalCategory.lift
    (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _ ≫ fst _ _)
      (CartesianMonoidalCategory.lift (fst _ _ ≫ fst _ _ ≫ snd _ _) (snd _ _)))
    (fst _ _ ≫ snd _ _)

/-- Exchanging the two intervals twice gives back the square. -/
@[reassoc]
theorem squareToFamily_familyToSquare (K Z : SSet.{u}) :
    squareToFamily K Z ≫ familyToSquare K Z = 𝟙 _ := by
  ext d ⟨⟨⟨k, z⟩, s⟩, t⟩ <;> rfl

/-- Exchanging the two intervals is natural. -/
@[reassoc]
theorem whiskerRight_squareToFamily (K : SSet.{u}) {Z' : SSet.{u}} (i : Z' ⟶ Z) :
    ((K ◁ i) ▷ Δ[1]) ▷ Δ[1] ≫ squareToFamily K Z =
      squareToFamily K Z' ≫ (K ◁ (i ▷ Δ[1])) ▷ Δ[1] := by
  ext d ⟨⟨⟨k, z⟩, s⟩, t⟩ <;> rfl

/-- The end `0` of the second interval of a square is the family over the end `0`. -/
@[reassoc]
theorem ι₀_squareToFamily (K Z : SSet.{u}) :
    ι₀ ≫ squareToFamily K Z = (K ◁ ι₀) ▷ Δ[1] := by
  ext d ⟨⟨k, z⟩, s⟩ <;> rfl

/-- The end `1` of the second interval of a square is the family over the end `1`. -/
@[reassoc]
theorem ι₁_squareToFamily (K Z : SSet.{u}) :
    ι₁ ≫ squareToFamily K Z = (K ◁ ι₁) ▷ Δ[1] := by
  ext d ⟨⟨k, z⟩, s⟩ <;> rfl

/-- The end `0` of the first interval of a square is the apex side of the family. -/
@[reassoc]
theorem ι₀_whiskerRight_squareToFamily (K Z : SSet.{u}) :
    ι₀ ▷ Δ[1] ≫ squareToFamily K Z = (α_ K Z Δ[1]).hom ≫ ι₀ := by
  ext d ⟨⟨k, z⟩, t⟩ <;> rfl

/-- The end `1` of the first interval of a square is the diagram side of the family. -/
@[reassoc]
theorem ι₁_whiskerRight_squareToFamily (K Z : SSet.{u}) :
    ι₁ ▷ Δ[1] ≫ squareToFamily K Z = (α_ K Z Δ[1]).hom ≫ ι₁ := by
  ext d ⟨⟨k, z⟩, t⟩ <;> rfl

/-- The end `0` of the family over a family of edges is the end `0` of the square. -/
@[reassoc]
theorem whiskerLeft_ι₀_familyToSquare (K Z : SSet.{u}) :
    (K ◁ ι₀) ▷ Δ[1] ≫ familyToSquare K Z = ι₀ := by
  ext d ⟨⟨k, z⟩, s⟩ <;> rfl

/-- The end `1` of the family over a family of edges is the end `1` of the square. -/
@[reassoc]
theorem whiskerLeft_ι₁_familyToSquare (K Z : SSet.{u}) :
    (K ◁ ι₁) ▷ Δ[1] ≫ familyToSquare K Z = ι₁ := by
  ext d ⟨⟨k, z⟩, s⟩ <;> rfl

/-- The apex side of the family over a family of edges. -/
@[reassoc]
theorem ι₀_familyToSquare (K Z : SSet.{u}) :
    ι₀ ≫ familyToSquare K Z = (α_ K Z Δ[1]).inv ≫ ι₀ ▷ Δ[1] := by
  ext d ⟨k, z, t⟩ <;> rfl

/-- The diagram side of the family over a family of edges. -/
@[reassoc]
theorem ι₁_familyToSquare (K Z : SSet.{u}) :
    ι₁ ≫ familyToSquare K Z = (α_ K Z Δ[1]).inv ≫ ι₁ ▷ Δ[1] := by
  ext d ⟨k, z, t⟩ <;> rfl

/-- The cylinder of the constant family at a cone is the cylinder of the cone. -/
theorem coneSpaceCylinder_const {p : K ⟶ D} (c : (coneSpace p) _⦋0⦌) :
    coneSpaceCylinder (SSet.const c : Z ⟶ coneSpace p) = fst K Z ▷ Δ[1] ≫ coneCylinder c := by
  have e : (SSet.const c : Z ⟶ coneSpace p) =
      stdSimplex.isTerminalObj₀.from Z ≫ SSet.yonedaEquiv.symm c := by
    rw [SSet.yonedaEquiv_symm_zero, comp_const]
  rw [e, coneSpaceCylinder_comp, coneCylinder, ← comp_whiskerRight_assoc]
  congr 2

/-- The apexes of the constant family at a cone. -/
theorem const_comp_apex {p : K ⟶ D} (c : (coneSpace p) _⦋0⦌) :
    (SSet.const c : Z ⟶ coneSpace p) ≫ pullback.snd _ _ = SSet.const (coneApex c) :=
  const_comp _ _

/-- **Lifts of a limit cone to a left fibration with an initial vertex.**  Given are lifts `t` of
the diagram, parametrised by `B`, and over a simplicial subset `A` lifts `L` of the cone that end
at `t` and are constant in `K` at `a` over the apex; they extend to `B`. -/
theorem exists_lift_cone {π : U ⟶ D} (hπ : leftFibrations π) {u : U _⦋0⦌}
    (hu : IsStronglyInitial u) {p : K ⟶ D} {c : (coneSpace p) _⦋0⦌} (hc : IsStronglyFinal c)
    (A : B.Subcomplex) (a : (A : SSet.{u}) ⟶ U) (L : (K ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ U)
    (t : K ⊗ B ⟶ U) (haπ : a ≫ π = SSet.const (coneApex c))
    (hLπ : L ≫ π = fst K _ ▷ Δ[1] ≫ coneCylinder c) (hL₀ : ι₀ ≫ L = snd K _ ≫ a)
    (hL₁ : ι₁ ≫ L = K ◁ A.ι ≫ t) (htπ : t ≫ π = fst K B ≫ p) :
    ∃ (a' : B ⟶ U) (L' : (K ⊗ B) ⊗ Δ[1] ⟶ U), A.ι ≫ a' = a ∧
      a' ≫ π = SSet.const (coneApex c) ∧ (K ◁ A.ι) ▷ Δ[1] ≫ L' = L ∧
      L' ≫ π = fst K B ▷ Δ[1] ≫ coneCylinder c ∧ ι₀ ≫ L' = snd K B ≫ a' ∧ ι₁ ≫ L' = t := by
  let bot : ∀ {W Y V : SSet.{u}}, ((⊥ : W.Subcomplex) : SSet.{u}) ⊗ Y ⟶ V :=
    fun {_ _ _} => fst _ _ ≫ Subcomplex.isInitialBot.to _
  -- the lifts of the diagram are joined to the initial vertex
  obtain ⟨F, hF₀, hF₁, -⟩ := hu.exists_extension_ends (S := (⊥ : (K ⊗ B).Subcomplex)) bot
    (SSet.const u) t (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _) fun n b _ => const_app_zero u _
  let E : (K ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ U := (K ◁ A.ι) ▷ Δ[1] ≫ F
  -- so are the apexes of the given lifts
  obtain ⟨j, hj₀, hj₁, -⟩ := hu.exists_extension_ends (S := (⊥ : (A : SSet.{u}).Subcomplex)) bot
    (SSet.const u) a (Subcomplex.isInitialBot.hom_ext _ _)
    (Subcomplex.isInitialBot.hom_ext _ _) fun n b _ => const_app_zero u _
  -- and the given lifts themselves
  obtain ⟨Q, hQf₀, hQf₁, hQ₀, hQ₁, -⟩ := hu.exists_extension_square
    (S := (⊥ : (K ⊗ (A : SSet.{u})).Subcomplex))
    (fst _ _ ≫ fst _ _ ≫ Subcomplex.isInitialBot.to _) (snd K _ ▷ Δ[1] ≫ j)
    (fst _ _ ≫ K ◁ A.ι ≫ t) E L
    (by rw [← cylinderOf_pathsOf (ι₀ ▷ Δ[1] ≫ _), ← cylinderOf_pathsOf (Subcomplex.ι _ ▷ _ ≫ _)]
        exact congrArg cylinderOf (Subcomplex.isInitialBot.hom_ext _ _))
    (by rw [← cylinderOf_pathsOf (ι₁ ▷ Δ[1] ≫ _), ← cylinderOf_pathsOf (Subcomplex.ι _ ▷ _ ≫ _)]
        exact congrArg cylinderOf (Subcomplex.isInitialBot.hom_ext _ _))
    (by rw [← cylinderOf_pathsOf (ι₀ ≫ _), ← cylinderOf_pathsOf (Subcomplex.ι _ ▷ _ ≫ _)]
        exact congrArg cylinderOf (Subcomplex.isInitialBot.hom_ext _ _))
    (by rw [← cylinderOf_pathsOf (ι₁ ≫ _), ← cylinderOf_pathsOf (Subcomplex.ι _ ▷ _ ≫ _)]
        exact congrArg cylinderOf (Subcomplex.isInitialBot.hom_ext _ _))
    (by rw [ι₀_comp_assoc, hj₀, comp_const, ι₀_comp_assoc, hF₀, comp_const])
    (by rw [ι₀_fst_assoc, ι₁_comp_assoc, hF₁])
    (by rw [ι₁_comp_assoc, hj₁, hL₀])
    (by rw [ι₁_fst_assoc, hL₁])
    (fun n b _ => by
      rw [ι₀_comp_assoc, hF₀, comp_const]
      exact const_app_zero u _)
  -- the cones so obtained, with apex the image of the initial vertex
  obtain ⟨e, he, hev⟩ := exists_coneSpaceCylinder_eq (p := p) (F ≫ π)
    (SSet.const (π.app _ u))
    (by rw [reassoc_of% hF₀, const_comp, comp_const])
    (by rw [reassoc_of% hF₁, htπ])
  obtain ⟨G, hG, hGv⟩ := exists_coneSpaceCylinder_eq (p := p)
    (familyToSquare K (A : SSet.{u}) ≫ Q ≫ π) (j ≫ π)
    (by
      rw [ι₀_familyToSquare_assoc, reassoc_of% hQf₀, ← Category.assoc _ (snd K _ ▷ Δ[1])]
      congr 1)
    (by
      rw [ι₁_familyToSquare_assoc, reassoc_of% hQf₁, htπ, whiskerLeft_fst_assoc]
      simp only [← Category.assoc]
      congr 1)
  -- joined to the limit cone
  obtain ⟨J, hJ₀, hJ₁, hJS⟩ := hc.exists_extension_ends (S := A) G e (SSet.const c)
    (by
      refine coneSpace_hom_ext ?_ ?_
      · rw [coneSpaceCylinder_comp, coneSpaceCylinder_comp, hG, he,
          whiskerLeft_ι₀_familyToSquare_assoc, reassoc_of% hQ₀]
        rfl
      · rw [Category.assoc, hGv, reassoc_of% hj₀, Category.assoc, hev, const_comp, comp_const])
    (by
      refine coneSpace_hom_ext ?_ ?_
      · rw [comp_const, coneSpaceCylinder_comp, hG, coneSpaceCylinder_const,
          whiskerLeft_ι₁_familyToSquare_assoc, reassoc_of% hQ₁, hLπ]
      · rw [comp_const, Category.assoc, hGv, reassoc_of% hj₁, const_comp_apex, haπ])
    fun n b _ => const_app_zero c _
  -- the lift along the left fibration
  obtain ⟨j', hj'π, hj'A, hj'₀⟩ := hπ.exists_homotopy_lift A.ι (J ≫ pullback.snd _ _) j
    (SSet.const u) (by rw [reassoc_of% hJS]; exact hGv.symm)
    (by rw [const_comp, reassoc_of% hJ₀, hev]) (by rw [comp_const, hj₀])
  let S : (K ⊗ B).Subcomplex := A.preimage (snd K B)
  let r : (S : SSet.{u}) ⟶ K ⊗ (A : SSet.{u}) :=
    CartesianMonoidalCategory.lift (S.ι ≫ fst _ _) (Subcomplex.lift (S.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  have hr : r ≫ K ◁ A.ι = S.ι := by ext d q <;> rfl
  let r' : K ⊗ (A : SSet.{u}) ⟶ (S : SSet.{u}) := Subcomplex.lift (K ◁ A.ι) (by
    rintro d _ ⟨q, rfl⟩
    exact q.2.2)
  have hr' : r' ≫ r = 𝟙 _ := by ext d q <;> rfl
  have hr'ι : r' ≫ S.ι = K ◁ A.ι := Subcomplex.lift_ι _ _
  obtain ⟨R, hRπ, hRf₀, hRf₁, hR₀, hRS⟩ := hπ.exists_lift_square S
    (squareToFamily K B ≫ coneSpaceCylinder J) ((r ▷ Δ[1]) ▷ Δ[1] ≫ Q)
    (snd K B ▷ Δ[1] ≫ j') (fst _ _ ≫ t) F
    (by
      rw [← hr, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
        whiskerRight_squareToFamily_assoc, ← coneSpaceCylinder_comp, hJS, hG,
        squareToFamily_familyToSquare_assoc])
    (by
      rw [Category.assoc, hj'π, ι₀_whiskerRight_squareToFamily_assoc, ι₀_coneSpaceCylinder,
        ← Category.assoc _ (snd K (B ⊗ Δ[1]))]
      congr 1)
    (by
      rw [Category.assoc, htπ, ι₁_whiskerRight_squareToFamily_assoc, ι₁_coneSpaceCylinder]
      simp only [← Category.assoc]
      congr 1)
    (by rw [ι₀_squareToFamily_assoc, ← coneSpaceCylinder_comp, hJ₀, he])
    (by
      rw [← comp_whiskerRight_assoc, ι₀_comp, comp_whiskerRight_assoc, hQf₀,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← hr, Category.assoc,
        whiskerLeft_snd, ← Category.assoc r (snd K _) A.ι, comp_whiskerRight (r ≫ snd K _) A.ι,
        Category.assoc, hj'A])
    (by
      rw [← comp_whiskerRight_assoc, ι₁_comp, comp_whiskerRight_assoc, hQf₁,
        whiskerRight_fst_assoc, whiskerRight_fst_assoc, ← hr, Category.assoc])
    (by rw [ι₀_comp_assoc, hQ₀, ← hr, comp_whiskerRight_assoc])
    (by rw [ι₀_comp_assoc, hj'₀, comp_const, hF₀])
    (by rw [ι₀_fst_assoc, hF₁])
  refine ⟨ι₁ ≫ j', ι₁ ≫ R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ι₁_comp_assoc, hj'A, hj₁]
  · rw [Category.assoc, hj'π, reassoc_of% hJ₁, const_comp_apex]
  · rw [← hr'ι, ← ι₁_comp_assoc, comp_whiskerRight, comp_whiskerRight, Category.assoc, hRS,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight, hr', id_whiskerRight, id_whiskerRight,
      Category.id_comp, hQ₁]
  · rw [Category.assoc, hRπ, ι₁_squareToFamily_assoc, ← coneSpaceCylinder_comp, hJ₁,
      coneSpaceCylinder_const]
  · rw [← ι₁_comp_assoc, hRf₀, ι₁_comp_assoc]
  · rw [← ι₁_comp_assoc, hRf₁, ι₁_fst_assoc]

end InfinityCat
