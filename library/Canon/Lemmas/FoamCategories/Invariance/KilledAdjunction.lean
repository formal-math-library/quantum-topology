/-
Adjunctions of letters in gl_m without unbounded weights.
-/
import Canon.CategoryTheory.Bicategory.GradedIdempotentCompletion
import Canon.Lemmas.FoamCategories.Invariance.KilledWords
import Canon.Lemmas.FoamCategories.Invariance.TwoSidedAdjoint
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Adjunctions without unbounded weights

An adjunction of 1-morphisms of a graded bicategory with homogeneous unit and counit gives one of
shifted 1-morphisms as formal sums with one summand, hence one in the idempotent completion and in
its quotient by an ideal of 1-morphisms.  So a letter `E_i` of `gl_m` without unbounded weights
has a shift of `F_i` as right adjoint.

## Main results

* `FoamCat.nonempty_adjunction_killedWord`.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Idempotents

noncomputable section

namespace FoamCat

section Matrices

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- An adjunction with homogeneous unit and counit gives one of shifted formal sums with one
summand, for shifts that cancel the degree. -/
theorem nonempty_adjunction_oneSum {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) {d s t : ℤ} (hu : adj.unit ∈ Grading.deg _ _ d)
    (hc : adj.counit ∈ Grading.deg _ _ (-d)) (hst : s + t = -d) :
    Nonempty (Bicategory.Adjunction
      (Shifted.oneSum (a := FormalSums.of (Shifted.mk a)) (b := FormalSums.of (Shifted.mk b))
        (Shifted.Hom.mk f s))
      (Shifted.oneSum (a := FormalSums.of (Shifted.mk b)) (b := FormalSums.of (Shifted.mk a))
        (Shifted.Hom.mk g t))) := by
  let η : (𝟙 (Shifted.mk a : Shifted B)) ⟶
      (Shifted.Hom.mk f s : Shifted.mk a ⟶ Shifted.mk b) ≫ Shifted.Hom.mk g t :=
    ⟨adj.unit, Grading.mem_of_eq (by show d = 0 - (s + t); omega) hu⟩
  let ε : (Shifted.Hom.mk g t : Shifted.mk b ⟶ Shifted.mk a) ≫ Shifted.Hom.mk f s ⟶
      𝟙 (Shifted.mk b : Shifted B) :=
    ⟨adj.counit, Grading.mem_of_eq (by show -d = t + s - 0; omega) hc⟩
  refine ⟨⟨fun _ _ => η, fun _ _ => ε, ?_, ?_⟩⟩
  · refine funext fun x => funext fun y => Subtype.ext ?_
    have := adj.left_triangle
    simp [leftZigzag, bicategoricalComp] at this
    simp only [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      Iso.refl_hom, whiskerRightIso_hom, Category.comp_id, id_whiskerRight]
    show ((matCompMap (fun _ _ => η : matOne (Shifted.mk a : Shifted B) ⟶
          matComp (matOf (Shifted.Hom.mk f s : Shifted.mk a ⟶ Shifted.mk b))
            (matOf (Shifted.Hom.mk g t : Shifted.mk b ⟶ Shifted.mk a))) (𝟙 _) ≫
        matAssocMap (𝟙 _) (𝟙 _) (𝟙 _) ≫ matCompMap (𝟙 _) (fun _ _ => ε)) x y :
          _).1 = ((matLeftUnitMap (𝟙 _) ≫ matRightUnitInvMap (𝟙 _)) x y).1
    obtain ⟨⟨⟩, ⟨⟩⟩ := x
    obtain ⟨⟨⟩, ⟨⟩⟩ := y
    simp [Mat_.comp_apply, Fintype.sum_prod_type, matCompMap, matAssocMap, matLeftUnitMap,
      matRightUnitInvMap, hcomp₂B]
    erw [matOf_id_apply]
    show adj.unit ▷ f ≫ (f ≫ g) ◁ 𝟙 f ≫ 𝟙 (f ≫ g) ▷ f ≫ (f ≫ g) ◁ 𝟙 f ≫
      (α_ f g f).hom ≫ f ◁ adj.counit = (λ_ f).hom ≫ (ρ_ f).inv
    simpa using this
  · refine funext fun x => funext fun y => Subtype.ext ?_
    have := adj.right_triangle
    simp [rightZigzag, bicategoricalComp] at this
    simp only [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso, Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom, Category.id_comp, id_whiskerRight]
    show ((matCompMap (𝟙 (matOf (Shifted.Hom.mk g t : Shifted.mk b ⟶ Shifted.mk a)))
        (fun _ _ => η : matOne (Shifted.mk a : Shifted B) ⟶
          matComp (matOf (Shifted.Hom.mk f s : Shifted.mk a ⟶ Shifted.mk b))
            (matOf (Shifted.Hom.mk g t : Shifted.mk b ⟶ Shifted.mk a))) ≫
        matAssocInvMap (𝟙 _) (𝟙 _) (𝟙 _) ≫ matCompMap (fun _ _ => ε) (𝟙 _)) x y :
          _).1 = ((matRightUnitMap (𝟙 _) ≫ matLeftUnitInvMap (𝟙 _)) x y).1
    obtain ⟨⟨⟩, ⟨⟩⟩ := x
    obtain ⟨⟨⟩, ⟨⟩⟩ := y
    simp [Mat_.comp_apply, matCompMap, matAssocInvMap, matRightUnitMap, matLeftUnitInvMap,
      hcomp₂B]
    show 𝟙 g ▷ 𝟙 a ≫ g ◁ adj.unit ≫ 𝟙 g ▷ (f ≫ g) ≫ g ◁ 𝟙 (f ≫ g) ≫
      (α_ g f g).inv ≫ adj.counit ▷ g = (ρ_ g).hom ≫ (λ_ g).inv
    simpa using this

/-- A shifted 1-morphism in the completion is the image of the formal sum with that summand. -/
theorem shiftObj_eq_inclusion {a b : B} (f : a ⟶ b) (t : ℤ) :
    Shifted.shiftObj f t = (toKaroubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))).obj
      (matOf (Shifted.Hom.mk f t : Shifted.mk a ⟶ Shifted.mk b)) :=
  Karoubi.ext rfl (by
    have h := matOfMap_id (B := Shifted B) (a := Shifted.mk a) (b := Shifted.mk b)
      ((f, t) : Shifted.mk a ⟶ Shifted.mk b)
    exact (Category.comp_id _).trans (h.trans (Category.id_comp _).symm))

end Matrices

section Quotient

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [LocallyPreadditive B] {Z : ∀ a b : B, ObjectProperty (a ⟶ b)} (hZ : IsCompositionIdeal Z)

/-- The functors to a quotient of a bicategory by an ideal of 1-morphisms form a pseudofunctor. -/
def quotientPseudofunctor : Pseudofunctor B (LocalQuotient hZ) where
  obj a := ⟨a⟩
  map f := (LocalQuotient.functor hZ _ _).obj f
  map₂ η := (LocalQuotient.functor hZ _ _).map η
  map₂_id f := CategoryTheory.Functor.map_id _ f
  map₂_comp η θ := Functor.map_comp _ η θ
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left f _ _ η := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right η h := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator f g h := by simp; erw [whiskerLeft_id, Category.comp_id, Category.comp_id]; rfl
  map₂_left_unitor f := by simp; rfl
  map₂_right_unitor f := by simp; rfl

end Quotient

/-- An adjunction with homogeneous unit and counit gives one of shifted 1-morphisms in a quotient
of the completion. -/
theorem nonempty_adjunction_shiftObj {B : Type u} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    {Z : ∀ a b : LocalIdempotentCompletion (FormalSums (Shifted B)), ObjectProperty (a ⟶ b)}
    [LocallyPreadditive (LocalIdempotentCompletion (FormalSums (Shifted B)))]
    (hZ : IsCompositionIdeal Z) {a b : B} {f : a ⟶ b} {g : b ⟶ a}
    (adj : Bicategory.Adjunction f g) {d s t : ℤ} (hu : adj.unit ∈ Grading.deg _ _ d)
    (hc : adj.counit ∈ Grading.deg _ _ (-d)) (hst : s + t = -d) :
    Nonempty (Bicategory.Adjunction
      (a := (⟨LocalIdempotentCompletion.of (FormalSums.of (Shifted.mk a))⟩ : LocalQuotient hZ))
      (b := ⟨LocalIdempotentCompletion.of (FormalSums.of (Shifted.mk b))⟩)
      ((LocalQuotient.functor hZ ⟨LocalIdempotentCompletion.of (FormalSums.of (Shifted.mk a))⟩
        ⟨LocalIdempotentCompletion.of (FormalSums.of (Shifted.mk b))⟩).obj (Shifted.shiftObj f s))
      ((LocalQuotient.functor hZ ⟨LocalIdempotentCompletion.of (FormalSums.of (Shifted.mk b))⟩
        ⟨LocalIdempotentCompletion.of (FormalSums.of (Shifted.mk a))⟩).obj
          (Shifted.shiftObj g t))) := by
  obtain ⟨A⟩ := nonempty_adjunction_oneSum adj hu hc hst
  rw [shiftObj_eq_inclusion, shiftObj_eq_inclusion]
  exact ⟨(quotientPseudofunctor hZ).mapAdjunction
    ((LocalIdempotentCompletion.inclusion (FormalSums (Shifted B))).mapAdjunction A)⟩

variable {k : Type u} [Field k] {n m : ℕ}

/-- **A letter `E_i` arriving at `μ` has `F_i` shifted by `1 - ⟨h_i, μ⟩` as right adjoint.** -/
theorem nonempty_adjunction_killedWord (i : Fin (m - 1)) (lam mu : Fin m → ℤ)
    (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), i)] lam = mu)
    (hl' : wordAct (act (glRoot m)) [((-1 : ℤˣ), i)] mu = lam) :
    Nonempty (Bicategory.Adjunction (killedWord (k := k) n [((1 : ℤˣ), i)] lam mu hl 0)
      (killedWord n [((-1 : ℤˣ), i)] mu lam hl' (1 - (ReductiveDatum.gl m).coroot i mu))) := by
  obtain rfl : lam = mu - glRoot m i := by
    rw [← hl]; simp [wordAct, act]
  obtain ⟨adj, hc, hu⟩ := exists_adjunction_counit k (glRoot m)
    (ReductiveDatum.gl m).coroot (glQ k m) (glBubble k m) (glCartan m)
    (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k) i mu
  refine nonempty_adjunction_shiftObj (B := CategorifiedGl.Diagrams k m)
    (isCompositionIdeal_unbounded k n m) adj hu ?_ (by simp [glCartan, CartanDatum.typeA,
      CartanDatum.ofSymm])
  rw [hc, U.counit_eq_cell]
  show _ ∈ (U.grading k (glRoot m) (ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) (glCartan m)
    (fun i j => (ReductiveDatum.gl m).coroot_root i j) (fun i => glQ_self k i)
    (glQ_isWeightedHomogeneous k)).deg _ _ _
  refine mk_mem_grading_deg _ _ _ (mem_homogeneousPart_of_eq
    (gen_counit_mem_homogeneousPart (glCartan m) (ReductiveDatum.gl m).coroot
      (leftDeg (glCartan m) (ReductiveDatum.gl m).coroot) mu [] i []) ?_)
  simp only [wordAct_nil]
  ring

end FoamCat

end
