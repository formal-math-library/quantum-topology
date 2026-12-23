import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra

/-!
# Paths in full simplicial subsets of Kan complexes

The paths between points of a full simplicial subset of a Kan complex all lie in it. So loops are
computed in the whole complex, and a map restricted to full simplicial subsets is a weak
equivalence as soon as it is bijective on the components of the chosen vertices and a weak
equivalence on their loops.

## Main definitions and results

* `HigherCat.restrictFull`: a map restricted to full simplicial subsets.
* `HigherCat.isIso_map_fullSubcomplex_ι`: paths between points of a full simplicial subset.
* `HigherCat.isWeakEquivalence_pathsMap_restrictFull_iff`,
  `HigherCat.isWeakEquivalence_restrictFull`: the criterion.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open MonoidalClosed InfinityCat

noncomputable section

namespace HigherCat

variable {A B X Y : SSet.{u}} {S : Set (X _⦋0⦌)} {T : Set (Y _⦋0⦌)}

/-- A map whose vertices lie in a set, as a map into the full simplicial subset on it. -/
abbrev liftFull (g : A ⟶ X) (h : ∀ v, g.app _ v ∈ S) : A ⟶ fullSubcomplex X S :=
  SSet.Subcomplex.lift g (range_le_fullSubcomplex g h)

/-- A map restricted to full simplicial subsets. -/
def restrictFull (f : X ⟶ Y) (h : ∀ x ∈ S, f.app _ x ∈ T) :
    (fullSubcomplex X S : SSet.{u}) ⟶ fullSubcomplex Y T :=
  liftFull ((fullSubcomplex X S).ι ≫ f) fun v ↦ h _ ((vertex_mem_fullSubcomplex_iff _).1 v.2)

/-- The restricted map lies under the map. -/
@[reassoc (attr := simp)]
theorem restrictFull_ι (f : X ⟶ Y) (h : ∀ x ∈ S, f.app _ x ∈ T) :
    restrictFull f h ≫ (fullSubcomplex Y T).ι = (fullSubcomplex X S).ι ≫ f :=
  SSet.Subcomplex.lift_ι _ _

/-- Paths between points of a full simplicial subset lie in it. -/
instance isIso_map_fullSubcomplex_ι (a : A ⟶ fullSubcomplex X S) (b : B ⟶ fullSubcomplex X S) :
    IsIso (hoPullback.map (f := a) (g := b) (f' := a ≫ (fullSubcomplex X S).ι)
      (g' := b ≫ (fullSubcomplex X S).ι) (𝟙 _) (𝟙 _) (fullSubcomplex X S).ι
      (Category.id_comp _).symm (Category.id_comp _).symm) := by
  let H := hoPullback (a ≫ (fullSubcomplex X S).ι) (b ≫ (fullSubcomplex X S).ι)
  let q : Δ[1] ⊗ H ⟶ X := uncurry (hoPullback.path _ _)
  have hq : ∀ v : (Δ[1] ⊗ H) _⦋0⦌, q.app _ v ∈ S := by
    rintro ⟨t, h⟩
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective t
    have e : (pathSpace.incl H i).app _ h = (SSet.stdSimplex.obj₀Equiv.symm i, h) := by
      change ((SSet.const (X := H) (SSet.stdSimplex.obj₀Equiv.symm i)).app (op ⦋0⦌) h, h) = _
      rw [const_app_vertex]
    rw [← e]
    change (pathSpace.incl H i ≫ q).app _ h ∈ S
    rw [← pathSpace.comp_ev]
    match i with
    | 0 =>
      rw [← hoPullback.condition₀]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((hoPullback.fst _ _ ≫ a).app _ h).2
    | 1 =>
      rw [← hoPullback.condition₁]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((hoPullback.snd _ _ ≫ b).app _ h).2
  have hq' : ∀ i, (curry (liftFull q hq) ≫ pathSpace.ev _ i) ≫ (fullSubcomplex X S).ι =
      hoPullback.path _ _ ≫ pathSpace.ev X i := fun i ↦ by
    rw [pathSpace.comp_ev, uncurry_curry, Category.assoc, SSet.Subcomplex.lift_ι,
      pathSpace.comp_ev]
  refine ⟨hoPullback.mk (hoPullback.fst _ _) (hoPullback.snd _ _) (curry (liftFull q hq))
    ?_ ?_, ?_, ?_⟩
  · rw [← cancel_mono (fullSubcomplex X S).ι, hq', Category.assoc, hoPullback.condition₀]
  · rw [← cancel_mono (fullSubcomplex X S).ι, hq', Category.assoc, hoPullback.condition₁]
  · refine hoPullback.hom_ext (by simp) (by simp) (uncurry_injective ?_)
    rw [← cancel_mono (fullSubcomplex X S).ι, Category.assoc, hoPullback.mk_path,
      uncurry_natural_left, uncurry_curry, Category.assoc, SSet.Subcomplex.lift_ι,
      ← uncurry_natural_left, hoPullback.map_path, uncurry_natural_right, Category.id_comp]
  · refine hoPullback.hom_ext (by simp) (by simp) ?_
    simp [hoPullback.map_path, ← curry_natural_right, q]

variable [SSet.KanComplex X] [SSet.KanComplex Y]

omit [SSet.KanComplex X] [SSet.KanComplex Y] in
/-- **Loops of a restricted map** are the loops of the map. -/
theorem isWeakEquivalence_pathsMap_restrictFull_iff (f : X ⟶ Y) (h : ∀ x ∈ S, f.app _ x ∈ T)
    (a b : Δ[0] ⟶ fullSubcomplex X S) :
    IsWeakEquivalence (pathsMap (restrictFull f h) a b) ↔
      IsWeakEquivalence
        (pathsMap f (a ≫ (fullSubcomplex X S).ι) (b ≫ (fullSubcomplex X S).ι)) := by
  let i := hoPullback.map (f := a) (g := b) (f' := a ≫ (fullSubcomplex X S).ι)
    (g' := b ≫ (fullSubcomplex X S).ι) (𝟙 _) (𝟙 _) (fullSubcomplex X S).ι
    (Category.id_comp _).symm (Category.id_comp _).symm
  let j := hoPullback.map (f := a ≫ restrictFull f h) (g := b ≫ restrictFull f h)
    (f' := (a ≫ restrictFull f h) ≫ (fullSubcomplex Y T).ι)
    (g' := (b ≫ restrictFull f h) ≫ (fullSubcomplex Y T).ι) (𝟙 _) (𝟙 _) (fullSubcomplex Y T).ι
    (Category.id_comp _).symm (Category.id_comp _).symm
  let l : hoPullback (a ≫ (fullSubcomplex X S).ι) (b ≫ (fullSubcomplex X S).ι) ⟶
      hoPullback ((a ≫ restrictFull f h) ≫ (fullSubcomplex Y T).ι)
        ((b ≫ restrictFull f h) ≫ (fullSubcomplex Y T).ι) :=
    hoPullback.map (𝟙 _) (𝟙 _) f (by simp) (by simp)
  have hl : ∀ (a' b' : Δ[0] ⟶ Y) (ha : a' = (a ≫ restrictFull f h) ≫ (fullSubcomplex Y T).ι)
      (hb : b' = (b ≫ restrictFull f h) ≫ (fullSubcomplex Y T).ι)
      (m : hoPullback (a ≫ (fullSubcomplex X S).ι) (b ≫ (fullSubcomplex X S).ι) ⟶
        hoPullback a' b'),
      m ≫ hoPullback.fst _ _ = hoPullback.fst _ _ → m ≫ hoPullback.snd _ _ = hoPullback.snd _ _ →
      m ≫ hoPullback.path _ _ = hoPullback.path _ _ ≫ (ihom Δ[1]).map f →
      (IsWeakEquivalence m ↔ IsWeakEquivalence l) := by
    rintro _ _ rfl rfl m h₁ h₂ h₃
    rw [show m = l from hoPullback.hom_ext (by simp [l, h₁]) (by simp [l, h₂])
      (by simp [l, h₃, hoPullback.map_path])]
  rw [hl _ _ (by simp) (by simp) (pathsMap f _ _) (by simp [pathsMap]) (by simp [pathsMap])
    (by simp [pathsMap, hoPullback.map_path])]
  have e : pathsMap (restrictFull f h) a b ≫ j = i ≫ l := by
    refine hoPullback.hom_ext ?_ ?_ ?_ <;>
      simp [pathsMap, i, j, l, hoPullback.map_path, ← Functor.map_comp]
  have hi : IsWeakEquivalence i := isWeakEquivalence_of_isIso _
  have hj : IsWeakEquivalence j := isWeakEquivalence_of_isIso _
  exact ⟨fun hh ↦ hi.of_comp_left (e ▸ hh.comp hj),
    fun hh ↦ hj.of_comp_right (e.symm ▸ hi.comp hh)⟩

/-- Vertices of a full simplicial subset joined in the complex are joined in it. -/
theorem π₀_mk_eq_of_fullSubcomplex {v w : (fullSubcomplex X S : SSet.{u}) _⦋0⦌}
    (h : SSet.π₀.mk v.1 = SSet.π₀.mk w.1) : SSet.π₀.mk v = SSet.π₀.mk w := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq X h
  exact SSet.π₀.sound (exists_map_ι_eq e).choose

/-- **A restricted map is a weak equivalence** as soon as it is bijective on the components of
the chosen vertices and a weak equivalence on their loops. -/
theorem isWeakEquivalence_restrictFull (f : X ⟶ Y) (h : ∀ x ∈ S, f.app _ x ∈ T)
    (hinj : ∀ x ∈ S, ∀ x' ∈ S, SSet.π₀.mk (f.app _ x) = SSet.π₀.mk (f.app _ x') →
      SSet.π₀.mk x = SSet.π₀.mk x')
    (hsurj : ∀ y ∈ T, ∃ x ∈ S, SSet.π₀.mk (f.app _ x) = SSet.π₀.mk y)
    (hloop : ∀ x ∈ S,
      IsWeakEquivalence (pathsMap f (SSet.const (X := Δ[0]) x) (SSet.const (X := Δ[0]) x))) :
    IsWeakEquivalence (restrictFull f h) := by
  have := kanComplex_fullSubcomplex (X := X) S
  have := kanComplex_fullSubcomplex (X := Y) T
  refine isWeakEquivalence_of_bijective_mapπ₀_of_loops _ ⟨?_, ?_⟩ fun x ↦ ?_
  · intro v w e
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective v
    obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e
    refine π₀_mk_eq_of_fullSubcomplex (hinj _ ((vertex_mem_fullSubcomplex_iff _).1 v.2) _
      ((vertex_mem_fullSubcomplex_iff _).1 w.2) ?_)
    exact congrArg (SSet.mapπ₀ (fullSubcomplex Y T).ι) e
  · intro y
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective y
    obtain ⟨x, hx, e⟩ := hsurj _ ((vertex_mem_fullSubcomplex_iff _).1 y.2)
    exact ⟨SSet.π₀.mk ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩, π₀_mk_eq_of_fullSubcomplex e⟩
  · obtain ⟨v, rfl⟩ : ∃ v, SSet.const v = x := ⟨_, const_yonedaEquiv x⟩
    rw [isWeakEquivalence_pathsMap_restrictFull_iff, SSet.const_comp]
    exact hloop _ ((vertex_mem_fullSubcomplex_iff _).1 v.2)

end HigherCat

end
