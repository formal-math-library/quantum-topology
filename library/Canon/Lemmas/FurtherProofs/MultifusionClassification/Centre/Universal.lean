import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Families

/-!
# Universal natural families along adjunctions

A universal natural family is also universal among the families of 2-morphisms to its composites
with a 1-morphism that has a right adjoint.

## Main results

* `mapAdjunction`: the image of an adjunction under a strict 2-functor.
* `IsUniversal.eq_of_comp`, `IsUniversal.exists_comp`: universality along a left adjoint.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat ShortProofs.HigherFusion.WittBimodule

namespace FurtherProofs.MultifusionClassification

/-- The transposes of 2-morphisms that commute with squares commute with them. -/
theorem legsComm_transpose {B : Type*} [Bicategory B] {a b c a' b' c' : B} {p : a ⟶ b} {q : b ⟶ a}
    {p' : a' ⟶ b'} {q' : b' ⟶ a'} {F : a ⟶ a'} {f : b ⟶ b'} {g : c ⟶ c'} {I : p ≫ f ≅ F ≫ p'}
    {I' : q ≫ F ≅ f ≫ q'} {ε : q ≫ p ⟶ 𝟙 b} {ε' : q' ≫ p' ⟶ 𝟙 b'}
    (hε : ε ▷ f ≫ (λ_ f).hom ≫ (ρ_ f).inv = (sqVPaste I' I).hom ≫ f ◁ ε')
    {r : a ⟶ c} {r' : a' ⟶ c'} {β : b ⟶ c} {β' : b' ⟶ c'} {T : r ≫ g ≅ F ≫ r'}
    {σ : β ≫ g ≅ f ≫ β'} {R : r ⟶ p ≫ β} {R' : r' ⟶ p' ≫ β'}
    (h : LegsComm T (sqVPaste I σ) R R') :
    LegsComm (sqVPaste I' T) σ (q ◁ R ≫ (α_ _ _ _).inv ≫ ε ▷ β ≫ (λ_ _).hom)
      (q' ◁ R' ≫ (α_ _ _ _).inv ≫ ε' ▷ β' ≫ (λ_ _).hom) := by
  unfold LegsComm at h ⊢
  simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    at h hε ⊢
  symm
  calc
    _ = 𝟙 _ ⊗≫ q ◁ T.hom ⊗≫ (I'.hom ▷ r' ≫ (f ≫ q') ◁ R') ⊗≫ f ◁ ε' ▷ β' ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ q ◁ (T.hom ≫ F ◁ R') ⊗≫ I'.hom ▷ p' ▷ β' ⊗≫ f ◁ ε' ▷ β' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ q ◁ R ▷ g ⊗≫ q ◁ p ◁ σ.hom ⊗≫ (((α_ q p f).hom ≫ q ◁ I.hom ≫ (α_ q F p').inv ≫
          I'.hom ▷ p' ≫ (α_ f q' p').hom) ≫ f ◁ ε') ▷ β' ⊗≫ 𝟙 _ := by
      rw [← h]; bicategory
    _ = 𝟙 _ ⊗≫ q ◁ R ▷ g ⊗≫ ((q ≫ p) ◁ σ.hom ≫ ε ▷ (f ≫ β')) ⊗≫ 𝟙 _ := by
      rw [← hε]; bicategory
    _ = _ := by
      rw [whisker_exchange]; bicategory

variable {k : Type w} [Field k]

/-- The image of an adjunction under a strict 2-functor. -/
def mapAdjunction {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f) {a b : B}
    {p : a ⟶ b} {q : b ⟶ a} (adj : p ⊣ q) : (F.map a b).obj p ⊣ (F.map b a).obj q where
  unit := eqToHom (F.map_id a).symm ≫ (F.map a a).map adj.unit ≫ eqToHom (F.map_comp p q)
  counit := eqToHom (F.map_comp q p).symm ≫ (F.map b b).map adj.counit ≫ eqToHom (F.map_id b)
  left_triangle := by
    have h := congrArg (fun t => cell ((F.map a b).map t)) adj.left_triangle
    apply eq_of_cell
    simpa [leftZigzag, bicategoricalComp, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToHom_map, LinearTwoFun.map_whiskerLeft,
      LinearTwoFun.map_whiskerRight] using h
  right_triangle := by
    have h := congrArg (fun t => cell ((F.map b a).map t)) adj.right_triangle
    apply eq_of_cell
    simpa [rightZigzag, bicategoricalComp, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, eqToHom_map, LinearTwoFun.map_whiskerLeft,
      LinearTwoFun.map_whiskerRight] using h

variable {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι} {b : D.EndUnit l}

/-- The transpose of a 2-morphism composed with a family. -/
theorem map_homEquiv₁_comp {y w : D.hom i j} {J : y ⟶ y} (x : D.hom j l)
    (v : ((D.right x).map y y).obj J ⟶ (D.actLeft (D.tensor y x)).obj b)
    {e : w ⟶ y} {e' : y ⟶ w} (adj : e ⊣ e') {r : w ⟶ y} (θ : r ⟶ e ≫ J) :
    ((D.right x).map y y).map (adj.homEquiv₁ θ) ≫ v = eqToHom ((D.right x).map_comp e' r) ≫
      (mapAdjunction (D.right x) adj).homEquiv₁
        (((D.right x).map w y).map θ ≫ eqToHom ((D.right x).map_comp e J) ≫ _ ◁ v) := by
  rw [Adjunction.homEquiv₁_apply, Adjunction.homEquiv₁_apply]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  apply eq_of_cell
  simp [Strict.leftUnitor_eqToIso, Strict.associator_eqToIso, eqToHom_map,
    LinearTwoFun.map_whiskerLeft, LinearTwoFun.map_whiskerRight, mapAdjunction]

/-- 2-morphisms to the universal endomorphism after a 1-morphism with a right adjoint are
determined by their families. -/
theorem IsUniversal.eq_of_comp {y w : D.hom i j} {J : y ⟶ y} {u : families b J}
    (hu : IsUniversal u) {e : w ⟶ y} {e' : y ⟶ w} (adj : e ⊣ e') {r : w ⟶ y} {θ θ' : r ⟶ e ≫ J}
    (h : ∀ x, ((D.right x).map w y).map θ ≫ eqToHom ((D.right x).map_comp e J) ≫ _ ◁ u.1 x =
      ((D.right x).map w y).map θ' ≫ eqToHom ((D.right x).map_comp e J) ≫ _ ◁ u.1 x) :
    θ = θ' :=
  adj.homEquiv₁.injective ((hu _).1 (Subtype.ext (funext fun x =>
    (map_homEquiv₁_comp x (u.1 x) adj θ).trans ((congrArg _ (congrArg _ (h x))).trans
      (map_homEquiv₁_comp x (u.1 x) adj θ').symm))))

/-- The squares of the interchange with a 1-morphism commute with the counit of an adjunction. -/
theorem counit_interchange {y w : D.hom i j} {e : w ⟶ y} {e' : y ⟶ w} (adj : e ⊣ e')
    {x x' : D.hom j l} (f : x ⟶ x') :
    (mapAdjunction (D.right x) adj).counit ▷ _ ≫ (λ_ _).hom ≫ (ρ_ _).inv =
      (sqVPaste (D.interchange e' f) (D.interchange e f)).hom ≫
        _ ◁ (mapAdjunction (D.right x') adj).counit := by
  have h := D.interchange_natural_left adj.counit f
  rw [D.interchange_comp_left] at h
  apply eq_of_cell
  simpa [mapAdjunction, sqVPaste, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso]
    using congrArg cell h

/-- Natural families along a 1-morphism with a right adjoint factor through the universal one. -/
theorem IsUniversal.exists_comp {y w : D.hom i j} {J : y ⟶ y} {u : families b J}
    (hu : IsUniversal u) {e : w ⟶ y} {e' : y ⟶ w} (adj : e ⊣ e') {r : w ⟶ y}
    (R : ∀ x : D.hom j l, ((D.right x).map w y).obj r ⟶
      ((D.right x).map w y).obj e ≫ (D.actLeft (D.tensor y x)).obj b)
    (hR : ∀ (x x' : D.hom j l) (f : x ⟶ x'), LegsComm (D.interchange r f)
      (sqVPaste (D.interchange e f) (D.swapLeft b (((D.left y).map x x').obj f))) (R x) (R x')) :
    ∃ θ : r ⟶ e ≫ J, ∀ x, ((D.right x).map w y).map θ ≫ eqToHom ((D.right x).map_comp e J) ≫
      _ ◁ u.1 x = R x := by
  have hv : (fun x => eqToHom ((D.right x).map_comp e' r) ≫
      (mapAdjunction (D.right x) adj).homEquiv₁ (R x)) ∈ families b (e' ≫ r) := fun x x' f => by
    refine legsComm_of_cell (legsComm_transpose (counit_interchange adj f) (hR x x' f)) rfl rfl
      ?_ rfl ?_ ?_
    · simp [sqVPaste, cross_comp_left]
    · simp [Adjunction.homEquiv₁_apply]
    · simp [Adjunction.homEquiv₁_apply]
  obtain ⟨t, ht⟩ := (hu _).2 ⟨_, hv⟩
  refine ⟨adj.homEquiv₁.symm t, fun x => (mapAdjunction (D.right x) adj).homEquiv₁.injective
    ((cancel_epi (eqToHom ((D.right x).map_comp e' r))).1
      ((map_homEquiv₁_comp x (u.1 x) adj _).symm.trans ?_))⟩
  rw [Equiv.apply_symm_apply]
  exact congrFun (congrArg Subtype.val ht) x

end FurtherProofs.MultifusionClassification
