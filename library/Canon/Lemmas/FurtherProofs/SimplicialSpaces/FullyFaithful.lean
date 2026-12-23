import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Paths

/-!
# Fully faithful maps of simplicial spaces

Let `A` and `B` be functors from finite sets with all maps to simplicial sets whose values at sets
with one common element glue up to homotopy.  A map `A ⟶ B` is fully faithful if the simplices of
`A {0, 1}` are those of `B {0, 1}` between points of `A`.  Such a map is a weak equivalence of the
realisations if these are connected.

## Main results

* `FurtherProofs.FiniteSets.isWeakEquivalence_realisationMap`: the theorem.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra SSet.modelCategoryQuillen Published2.SharpMap AdditionalLemmas.PBordSegal Limits
open CobordismSingularities.Pullback
open CobordismProgram.Bisimplicial (diag)

namespace FurtherProofs.FiniteSets

/-- A homotopy fibre product of composites over the same base is the strict pullback of the
product of the first maps. -/
theorem isPullback_hoPullback_map {X Y X' Y' B : SSet.{u}} (a : X' ⟶ X) (b : Y' ⟶ Y)
    (f : X ⟶ B) (g : Y ⟶ B) :
    IsPullback (hoPullback.map a b (𝟙 B) (Category.comp_id _) (Category.comp_id _))
      (lift (hoPullback.fst (a ≫ f) (b ≫ g)) (hoPullback.snd (a ≫ f) (b ≫ g)))
      (lift (hoPullback.fst f g) (hoPullback.snd f g)) (a ⊗ₘ b) := by
  refine IsPullback.flip ⟨⟨by ext : 1 <;> simp⟩, ⟨?_⟩⟩
  let S := PullbackCone (a ⊗ₘ b) (lift (hoPullback.fst f g) (hoPullback.snd f g))
  have h₀ : ∀ s : S, s.fst ≫ fst _ _ ≫ a = s.snd ≫ hoPullback.fst f g := fun s ↦ by
    simpa using congrArg (· ≫ fst _ _) s.condition
  have h₁ : ∀ s : S, s.fst ≫ snd _ _ ≫ b = s.snd ≫ hoPullback.snd f g := fun s ↦ by
    simpa using congrArg (· ≫ snd _ _) s.condition
  refine PullbackCone.IsLimit.mk _ (fun s ↦ hoPullback.mk (s.fst ≫ fst _ _) (s.fst ≫ snd _ _)
    (s.snd ≫ hoPullback.path f g) ?_ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m e₁ e₂ ↦ ?_)
  · simp only [Category.assoc, reassoc_of% h₀ s, hoPullback.condition₀]
  · simp only [Category.assoc, reassoc_of% h₁ s, hoPullback.condition₁]
  · ext : 1 <;> simp
  · refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [h₀, h₁]
  · refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [← e₁]
    · simp [← e₁]
    · simp [← e₂]

/-- A pullback along a Kan fibration is a homotopy pullback. -/
theorem isHomotopyPullback_of_fibration {P X Y Z : SSet.{u}} {a : P ⟶ X} {b : P ⟶ Y} {p : X ⟶ Z}
    {g : Y ⟶ Z} [Fibration p] (h : IsPullback a b p g) : IsHomotopyPullback a b p g :=
  (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_of_isSharp (isSharp_of_vertex
    fun _ _ _ _ _ _ _ _ _ sq sq' => isWeakEquivalence_vertex_of_fibration sq sq') h.flip)

section

variable {V V' W W' : SSet.{u}} [W.KanComplex] [W'.KanComplex] {f : V ⟶ W} {f' : V' ⟶ W'}
  {v : V ⟶ V'} {w : W ⟶ W'}

/-- Paths between two points of a map, as a homotopy pullback of all paths. -/
theorem isHomotopyPullback_points (a b : Δ[0] ⟶ V) {a' b' : Δ[0] ⟶ W} (ha : a' = a ≫ f)
    (hb : b' = b ≫ f) :
    IsHomotopyPullback (hoPullback.map a b (𝟙 W) (by rw [Category.comp_id, ha])
        (by rw [Category.comp_id, hb]) : hoPullback a' b' ⟶ hoPullback f f)
      (lift (hoPullback.fst a' b') (hoPullback.snd a' b'))
      (lift (hoPullback.fst f f) (hoPullback.snd f f)) (a ⊗ₘ b) := by
  subst ha hb
  have : Fibration (lift (hoPullback.fst f f) (hoPullback.snd f f)) :=
    fibration_hoPullback_fst_snd f f
  exact isHomotopyPullback_of_fibration (isPullback_hoPullback_map a b f f)

/-- A map of Kan complexes is an equivalence on the paths between two points if it is one on all
paths between points. -/
theorem isWeakEquivalence_pathsMap_of_isHomotopyPullback (h : f ≫ w = v ≫ f')
    (sq : IsHomotopyPullback (hoPullback.map v v w h h)
      (lift (hoPullback.fst f f) (hoPullback.snd f f))
      (lift (hoPullback.fst f' f') (hoPullback.snd f' f')) (v ⊗ₘ v)) (a b : Δ[0] ⟶ V) :
    IsWeakEquivalence (pathsMap w (a ≫ f) (b ≫ f)) := by
  have h₁ := (isHomotopyPullback_paste_iff sq
    (isHomotopyPullback_points (f := f) a b rfl rfl).w).1
      (isHomotopyPullback_points (f := f) a b rfl rfl)
  have h₂ := isHomotopyPullback_points (f := f') (a ≫ v) (b ≫ v) (a' := (a ≫ f) ≫ w)
    (b' := (b ≫ f) ≫ w) (by rw [Category.assoc, h, Category.assoc])
    (by rw [Category.assoc, h, Category.assoc])
  refine h₁.isWeakEquivalence_of_map h₂ (isWeakEquivalence_id _) (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) ?_ ?_ ?_ ?_
  · refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [pathsMap, hoPullback.map_path]
  · ext : 1 <;> simp [pathsMap]
  · simp
  · simp

end

variable {A B : FiniteSetsᵒᵖ ⥤ SSet.{u}}

variable (A) in
/-- The values of a simplex of `A {0, 1}` at the two points. -/
abbrev ends : A.obj (op ⟨1⟩) ⟶ A.obj (op ⟨0⟩) ⊗ A.obj (op ⟨0⟩) :=
  lift (A.map (point (S := ⟨1⟩) 0).op) (A.map (point (S := ⟨1⟩) 1).op)

/-- A map of simplicial spaces as a map of their realisations. -/
noncomputable abbrev realisationMap (η : A ⟶ B) : realisation A ⟶ realisation B :=
  diag.map (Functor.whiskerLeft ofSimplex.op η)

variable (η : A ⟶ B)

theorem ofPoint_comp_realisationMap :
    ofPoint A ≫ realisationMap η = η.app (op ⟨0⟩) ≫ ofPoint B := by
  ext m x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (η.naturality (toZero (ofSimplex.obj m.unop)).op) m) x

theorem edgeValue_comp_realisationMap :
    edgeValue A ≫ realisationMap η = Δ[1] ◁ η.app (op ⟨1⟩) ≫ edgeValue B := by
  ext m ⟨t, x⟩
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality _) m) x

/-- **A fully faithful map of connected simplicial spaces** whose values glue is a weak
equivalence. -/
theorem isWeakEquivalence_realisationMap (hA : GluesUpToHomotopy A) (hB : GluesUpToHomotopy B)
    (h : IsHomotopyPullback (η.app (op ⟨1⟩)) (ends A) (ends B) (η.app (op ⟨0⟩) ⊗ₘ η.app (op ⟨0⟩)))
    [Subsingleton (SSet.π₀ (realisation A))] [Subsingleton (SSet.π₀ (realisation B))]
    (x : (A.obj (op ⟨0⟩)) _⦋0⦌) : IsWeakEquivalence (realisationMap η) := by
  obtain ⟨R, ρ, hR, hρ⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  have := hR (realisation A)
  have := hR (realisation B)
  let i : realisation A ⟶ R.obj (realisation A) := ρ.app _
  let j : realisation B ⟶ R.obj (realisation B) := ρ.app _
  let w : R.obj (realisation A) ⟶ R.obj (realisation B) := R.map (realisationMap η)
  have hi : IsWeakEquivalence i := hρ _
  have hj : IsWeakEquivalence j := hρ _
  have hw : realisationMap η ≫ j = i ≫ w := ρ.naturality _
  have : Subsingleton (SSet.π₀ (R.obj (realisation A))) :=
    hi.bijective_mapπ₀.surjective.subsingleton
  have : Subsingleton (SSet.π₀ (R.obj (realisation B))) :=
    hj.bijective_mapπ₀.surjective.subsingleton
  have hf : (ofPoint A ≫ i) ≫ w = η.app (op ⟨0⟩) ≫ ofPoint B ≫ j := by
    rw [Category.assoc, ← hw, ← Category.assoc, ofPoint_comp_realisationMap, Category.assoc]
  have hA' := hA.isWeakEquivalence_toPaths (j := i) rfl hi
  have hB' := hB.isWeakEquivalence_toPaths (j := j) rfl hj
  have sq : IsHomotopyPullback (hoPullback.map _ _ w hf hf)
      (lift (hoPullback.fst (ofPoint A ≫ i) (ofPoint A ≫ i)) (hoPullback.snd _ _))
      (lift (hoPullback.fst (ofPoint B ≫ j) (ofPoint B ≫ j)) (hoPullback.snd _ _))
      (η.app (op ⟨0⟩) ⊗ₘ η.app (op ⟨0⟩)) := by
    refine (isHomotopyPullback_iff_of_isWeakEquivalence hA' hB' (isWeakEquivalence_id _)
      (isWeakEquivalence_id _) ?_ ?_ ?_ ?_ h.w ?_).1 h
    · refine hoPullback.hom_ext ?_ ?_ ?_
      · simp [toPaths]
      · simp [toPaths]
      · rw [Category.assoc, Category.assoc, hoPullback.map_path, toPaths, toPaths,
          hoPullback.mk_path, hoPullback.mk_path_assoc, ← MonoidalClosed.curry_natural_left,
          ← MonoidalClosed.curry_natural_right, Category.assoc, ← hw,
          ← reassoc_of% edgeValue_comp_realisationMap η]
        rfl
    · ext : 1 <;> simp [toPaths]
    · ext : 1 <;> simp [toPaths]
    · simp
    · ext : 1 <;> simp
  have key := isWeakEquivalence_pathsMap_of_isHomotopyPullback hf sq (SSet.const x) (SSet.const x)
  have hw' : IsWeakEquivalence w := isWeakEquivalence_of_connected_of_loops w key
  exact hj.of_comp_right (hw ▸ hi.comp hw')

end FurtherProofs.FiniteSets
