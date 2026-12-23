import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.RestrictObjects
import Canon.Lemmas.AdditionalLemmas.SegalCompletion.Completion
import Canon.Lemmas.HigherCat.Witnesses.SegalDescent

/-!
# Completion of simplicial spaces that satisfy the Segal condition

A simplicial space that satisfies the Segal condition up to homotopy presents an `∞`-category.  It
has a completion, a complete Segal space, and a fully faithful map that meets every path component
of objects becomes a levelwise weak homotopy equivalence of the completions: the two `∞`-categories
are equivalent.

## Main results

* `HigherCat.IsFullyFaithfulAt.of_comp_left`
* `HigherCat.exists_functor_completion`
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra CartesianMonoidalCategory
open scoped SSet.modelCategoryQuillen
open AdditionalLemmas.Completion (IsFullyFaithful ends_comp isFullyFaithful_iff_forall_mapSpace
  isIso_lift_vertexPower_π isWeakEquivalence_of_isHomotopyPullback)
open CobordismSingularities.Pullback (isHomotopyPullback_paste_iff
  isHomotopyPullback_of_isPullback_of_fibration_left)

namespace HigherCat

variable {X Y Z : SimplicialObject SSet.{u}} {φ : X ⟶ Y} {ψ : Y ⟶ Z}

variable (φ) in
/-- Full faithfulness in degree one is full faithfulness on the arrows. -/
theorem isFullyFaithfulAt_one_iff : IsFullyFaithfulAt φ (op ⦋1⦌) ↔ IsFullyFaithful φ := by
  have hπ (W : SSet.{u}) := isWeakEquivalence_of_isIso
    (lift (vertexPower.π (op ⦋1⦌) W (0 : Fin 2)) (vertexPower.π (op ⦋1⦌) W (1 : Fin 2)))
  refine isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (hπ _) (hπ _) (by simp) ?_ ?_ ?_ (toVertexObjects_naturality φ _)
      (ends_comp φ).symm
  · ext : 1 <;> rfl
  · ext : 1 <;> rfl
  · ext : 1 <;> rfl

/-- Full faithfulness in degree zero. -/
theorem isFullyFaithfulAt_zero (φ : X ⟶ Y) : IsFullyFaithfulAt φ (op ⦋0⦌) := by
  have h (Z : SimplicialObject SSet.{u}) : IsWeakEquivalence ((toVertexObjects Z).app (op ⦋0⦌)) := by
    refine .of_comp_right (isWeakEquivalence_of_isIso (vertexPowerZeroIso (Z _⦋0⦌)).hom) ?_
    have e : (toVertexObjects Z).app (op ⦋0⦌) ≫ (vertexPowerZeroIso (Z _⦋0⦌)).hom = 𝟙 _ := by
      refine Eq.trans ?_ (Z.map_id _)
      exact congrArg Z.map (congrArg Quiver.Hom.op (Subsingleton.elim _ (𝟙 ⦋0⦌)))
    exact e ▸ isWeakEquivalence_id _
  exact (isHomotopyPullback_iff_of_isWeakEquivalence_left _ _ (h Y) _).2
    ⟨toVertexObjects_naturality φ _, h X⟩

/-- **A fully faithful map of Segal spaces is fully faithful in all degrees.** -/
theorem isFullyFaithfulAt_of_isSegalSpace (hX : IsSegalSpace X) (hY : IsSegalSpace Y)
    (h : IsFullyFaithfulAt φ (op ⦋1⦌)) : ∀ a, IsFullyFaithfulAt φ a := by
  have k₀ := hX.1 0
  have k₀' := hY.1 0
  have hV (W : SSet.{u}) [SSet.KanComplex W] := isSegalSpace_vertexPower_flip_obj W
  suffices H : ∀ m : ℕ, IsFullyFaithfulAt φ (op ⦋m⦌) from fun a => H a.unop.len
  intro m
  induction m with
  | zero => exact isFullyFaithfulAt_zero φ
  | succ m ih =>
    have := hX.1
    have := hY.1
    have := (hV (X _⦋0⦌)).1
    have := (hV (Y _⦋0⦌)).1
    have key := ih.hoPullback_map h (isFullyFaithfulAt_zero φ)
      (f := X.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (f₁ := Y.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (f₂ := (vertexPower.flip.obj (X _⦋0⦌)).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (f₀ := (vertexPower.flip.obj (Y _⦋0⦌)).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op)
      (g := X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (g₁ := Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (g₂ := (vertexPower.flip.obj (X _⦋0⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (g₀ := (vertexPower.flip.obj (Y _⦋0⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (φ.naturality _) ((toVertexObjects X).naturality _) ((toVertexObjects Y).naturality _)
      ((vertexPower.map _).naturality _) (φ.naturality _) ((toVertexObjects X).naturality _)
      ((toVertexObjects Y).naturality _) ((vertexPower.map _).naturality _)
    refine (isHomotopyPullback_iff_of_isWeakEquivalence (hX.2 m 1).isWeakEquivalence_lift
      (hY.2 m 1).isWeakEquivalence_lift ((hV (X _⦋0⦌)).2 m 1).isWeakEquivalence_lift
      ((hV (Y _⦋0⦌)).2 m 1).isWeakEquivalence_lift ?_ ?_ ?_ ?_ (toVertexObjects_naturality φ _)
      key.w).2 key
    · rw [hoPullback.comp_lift, hoPullback.lift_map]
      exact hoPullback.lift_congr _ (φ.naturality _).symm (φ.naturality _).symm
    · rw [hoPullback.comp_lift, hoPullback.lift_map]
      exact hoPullback.lift_congr _ ((toVertexObjects X).naturality _).symm
        ((toVertexObjects X).naturality _).symm
    · rw [hoPullback.comp_lift, hoPullback.lift_map]
      exact hoPullback.lift_congr _ ((toVertexObjects Y).naturality _).symm
        ((toVertexObjects Y).naturality _).symm
    · refine (hoPullback.comp_lift ..).trans (Eq.trans ?_ (hoPullback.lift_map ..).symm)
      exact hoPullback.lift_congr _ ((vertexPower.map _).naturality _).symm
        ((vertexPower.map _).naturality _).symm

/-- A map is fully faithful when its composite with a fully faithful map that meets every path
component of objects is. -/
theorem IsFullyFaithfulAt.of_comp_left (hX : ∀ a, SSet.KanComplex (X.obj a))
    (hY : ∀ a, SSet.KanComplex (Y.obj a)) (hZ : ∀ a, SSet.KanComplex (Z.obj a))
    {a : SimplexCategoryᵒᵖ} (hφ : IsFullyFaithfulAt φ a)
    (hs : Function.Surjective (SSet.mapπ₀ (φ.app (op ⦋0⦌)))) (h : IsFullyFaithfulAt (φ ≫ ψ) a) :
    IsFullyFaithfulAt ψ a := by
  let O (V : SimplicialObject SSet.{u}) : SSet.{u} := (vertexPower.flip.obj (V _⦋0⦌)).obj a
  have hO (V : SimplicialObject SSet.{u}) (hV : ∀ a, SSet.KanComplex (V.obj a)) :
      SSet.KanComplex (O V) :=
    have := hV (op ⦋0⦌)
    kanComplex_vertexPower a _
  have := hX a
  have := hY a
  have := hO X hX
  have := hO Y hY
  have := hO Z hZ
  have hid (K : SSet.{u}) := isWeakEquivalence_id K
  let k : O X ⟶ O Y := (vertexPower.obj a).map (φ.app (op ⦋0⦌))
  let g : O Y ⟶ O Z := (vertexPower.obj a).map (ψ.app (op ⦋0⦌))
  have hkg : k ≫ g = (vertexPower.obj a).map ((φ ≫ ψ).app (op ⦋0⦌)) :=
    ((vertexPower.obj a).map_comp _ _).symm
  -- replace the map to the objects by a Kan fibration
  obtain ⟨A, α, f, hα, hα', _⟩ :=
    CobordismProgram.exists_anodyne_fibration ((toVertexObjects Z).app a)
  have hα' := IsWeakEquivalence.of_anodyneExtensions hα'
  have := CobordismProgram.kanComplex_of_fibration f
  have sq := IsPullback.of_hasPullback f g
  have hP := isHomotopyPullback_of_isPullback_of_fibration_left sq
  have := fibration_of_isPullback sq
  have := CobordismProgram.kanComplex_of_fibration (pullback.snd f g)
  let w : Y.obj a ⟶ pullback f g := pullback.lift (ψ.app a ≫ α) ((toVertexObjects Y).app a) (by
    rw [Category.assoc, hα, toVertexObjects_naturality])
  have hw₁ : w ≫ pullback.fst f g = ψ.app a ≫ α := pullback.lift_fst _ _ _
  have hw₂ : w ≫ pullback.snd f g = (toVertexObjects Y).app a := pullback.lift_snd _ _ _
  have h' : IsHomotopyPullback (φ.app a ≫ w) ((toVertexObjects X).app a) (pullback.snd f g) k := by
    refine (isHomotopyPullback_paste_iff hP ?_).2 ?_
    · rw [Category.assoc, hw₂, toVertexObjects_naturality]
    · have e := toVertexObjects_naturality (φ ≫ ψ) a
      rw [Category.assoc, hw₁, hkg]
      exact (isHomotopyPullback_iff_of_isWeakEquivalence (hid _) hα' (hid _) (hid _) (by simp)
        (by simp) (by simp [hα]) (by simp) e (by simpa [hα] using e)).1 h
  have hw : IsWeakEquivalence w :=
    isWeakEquivalence_of_isHomotopyPullback (g := k) hφ h' (surjective_mapπ₀_vertexPower_map hs a)
      (hid _) (hid _) (hid _) (by simp) (by simp) (by simp [hw₂]) (by simp)
  exact (isHomotopyPullback_iff_of_isWeakEquivalence hw hα' (hid _) (hid _) hw₁.symm (by simp [hw₂])
    (by simp [hα]) (by simp; rfl) (toVertexObjects_naturality ψ a) sq.w).2 hP

/-- **Simplicial spaces that satisfy the Segal condition have functorial completions**, and a fully
faithful map that meets every path component of objects gives a levelwise weak homotopy equivalence
of the completions. -/
theorem exists_functor_completion :
    ∃ (L : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u}) (η : 𝟭 _ ⟶ L),
      (∀ X, HasSegalSquares X → IsCompleteSegalSpace (L.obj X) ∧
        (∀ a, IsFullyFaithfulAt (η.app X) a) ∧
          Function.Surjective (SSet.mapπ₀ ((η.app X).app (op ⦋0⦌)))) ∧
      ∀ {X Y : SimplicialObject SSet.{u}} (φ : X ⟶ Y), HasSegalSquares X →
        (∀ a, IsFullyFaithfulAt φ a) → Function.Surjective (SSet.mapπ₀ (φ.app (op ⦋0⦌))) →
          ∀ a, IsWeakEquivalence ((L.map φ).app a) := by
  obtain ⟨R, ι, hR, hι⟩ := exists_functor_isWeakEquivalence_levels.{u}
  obtain ⟨L, η, hL⟩ := AdditionalLemmas.SegalCompletion.exists_completion.{u}
  have hS X (hX : HasSegalSquares X) : IsSegalSpace (R.obj X) :=
    ⟨fun _ => hR _ _, (hasSegalSquares_iff_of_isWeakEquivalence (hι X)).1 hX⟩
  have kL X (hX : HasSegalSquares X) a : SSet.KanComplex ((L.obj (R.obj X)).obj a) :=
    (hL _ (hS X hX)).1.1.1 a.unop.len
  have hη X (hX : HasSegalSquares X) a : IsFullyFaithfulAt (η.app (R.obj X)) a :=
    isFullyFaithfulAt_of_isSegalSpace (hS X hX) (hL _ (hS X hX)).1.1
      ((isFullyFaithfulAt_one_iff _).2 ((isFullyFaithful_iff_forall_mapSpace (hR _ _) (hR _ _)
        (kL X hX _) (kL X hX _)).2 (hL _ (hS X hX)).2.1)) a
  have hηs X (hX : HasSegalSquares X) := (hL _ (hS X hX)).2.2
  have hs {A B C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} (hf : Function.Surjective (SSet.mapπ₀ f))
      (hg : Function.Surjective (SSet.mapπ₀ g)) : Function.Surjective (SSet.mapπ₀ (f ≫ g)) :=
    fun c => by
      obtain ⟨b, rfl⟩ := hg c
      obtain ⟨a, rfl⟩ := hf b
      exact ⟨a, SSet.mapπ₀_comp_apply f g a⟩
  refine ⟨R ⋙ L, ι ≫ Functor.whiskerLeft R η, fun X hX => ⟨(hL _ (hS X hX)).1, fun a =>
    (hη X hX a).comp_iff.2 (isFullyFaithfulAt_of_isWeakEquivalence (hι X) a),
      hs (hι X _).bijective_mapπ₀.2 (hηs X hX)⟩, fun {X Y} φ hX hφ hφ₀ a => ?_⟩
  have hY := hasSegalSquares_of_isFullyFaithfulAt hφ hφ₀ hX
  have w : R.map φ ≫ η.app (R.obj Y) = η.app (R.obj X) ≫ L.map (R.map φ) := η.naturality _
  have h a : IsFullyFaithfulAt (L.map (R.map φ)) a :=
    .of_comp_left (hR X) (kL X hX) (kL Y hY) (hη X hX a) (hηs X hX) (w ▸ (hη Y hY a).comp_iff.2
      ((isFullyFaithfulAt_iff_of_isWeakEquivalence (ι.naturality φ) (hι X) (hι Y) a).1 (hφ a)))
  exact ((isFullyFaithfulAt_one_iff _).1 (h _)).isWeakEquivalence_app (hL _ (hS X hX)).1
    (hL _ (hS Y hY)).1 (surjective_mapπ₀_of_isWeakEquivalence
      ((Category.comp_id _).trans (NatTrans.congr_app w (op ⦋0⦌))) (isWeakEquivalence_id _)
        (hs (surjective_mapπ₀_of_isWeakEquivalence (NatTrans.congr_app (ι.naturality φ) (op ⦋0⦌))
          (hι Y _) hφ₀) (hηs Y hY))) a.unop.len

end HigherCat
