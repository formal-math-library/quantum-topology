/-
Invertible arrows at the corners of triangles of Segal spaces.
-/
import Canon.HigherCat.CompleteSegalSpace
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.InvertibleComponent

/-!
# Invertible arrows and triangles

The classes of arrows of a Segal space form a category, in which an arrow is invertible exactly
when its class is an isomorphism.  A triangle composes the classes of its sides, so invertibility
obeys two out of three in a triangle, and an arrow is invertible as soon as, up to paths of
arrows, it is the first side of one triangle and the second side of another whose long sides are
invertible.  In a complete Segal space the ends of an invertible arrow are joined by paths.

## Main statements

* `HigherCat.isInvertible_δ_one_of_triangle`, `HigherCat.isInvertible_δ_zero_of_triangle`: two
  out of three.
* `HigherCat.isInvertible_of_triangles`: an arrow with inverses on both sides.
* `HigherCat.π₀_mk_edgeSource_eq_edgeTarget`: the ends of an invertible arrow in a complete
  Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {Y : SimplicialObject SSet.{u}}

/-- The objects of the category of classes of arrows of a Segal space: the points of level
`0`. -/
structure SegalPoint (h : IsSegalSpace Y) where
  /-- The point. -/
  pt : (Y _⦋0⦌) _⦋0⦌

namespace SegalPoint

variable {h : IsSegalSpace Y}

/-- Composition of classes of arrows of a Segal space. -/
noncomputable def comp {x y z : SegalPoint h} (u : SSet.π₀ (mapSpace Y x.pt y.pt))
    (v : SSet.π₀ (mapSpace Y y.pt z.pt)) : SSet.π₀ (mapSpace Y x.pt z.pt) :=
  (SegalComposition.existsUnique h u v).choose

/-- The class `comp u v` is a composite of `u` and `v`. -/
theorem isComposite_comp {x y z : SegalPoint h} (u : SSet.π₀ (mapSpace Y x.pt y.pt))
    (v : SSet.π₀ (mapSpace Y y.pt z.pt)) : IsComposite Y u v (comp u v) :=
  (SegalComposition.existsUnique h u v).choose_spec.1

/-- Any composite of `u` and `v` equals `comp u v`. -/
theorem comp_eq {x y z : SegalPoint h} {u : SSet.π₀ (mapSpace Y x.pt y.pt)}
    {v : SSet.π₀ (mapSpace Y y.pt z.pt)} {w : SSet.π₀ (mapSpace Y x.pt z.pt)}
    (hw : IsComposite Y u v w) : comp u v = w :=
  (SegalComposition.existsUnique h u v).unique (isComposite_comp u v) hw

noncomputable instance : Category.{u} (SegalPoint h) where
  Hom x y := SSet.π₀ (mapSpace Y x.pt y.pt)
  id x := SSet.π₀.mk (mapSpace.idPoint Y x.pt)
  comp u v := comp u v
  id_comp u := comp_eq (SegalComposition.id_left h u)
  comp_id u := comp_eq (SegalComposition.id_right h u)
  assoc u v w := (comp_eq (SegalComposition.assoc h (isComposite_comp u v)
    (isComposite_comp (comp u v) w) (isComposite_comp v w))).symm

/-- The composite of two classes is `w` exactly when `w` is a composite of them. -/
theorem comp_eq_iff {x y z : SegalPoint h} (u : x ⟶ y) (v : y ⟶ z) (w : x ⟶ z) :
    u ≫ v = w ↔ IsComposite Y u v w :=
  ⟨fun e => e ▸ isComposite_comp u v, comp_eq⟩

/-- The class of an arrow between its ends. -/
noncomputable def arrow (h : IsSegalSpace Y) (e : (Y _⦋1⦌) _⦋0⦌) :
    (⟨edgeSource Y e⟩ : SegalPoint h) ⟶ ⟨edgeTarget Y e⟩ :=
  SSet.π₀.mk (mapSpace.ofEdge Y e)

/-- The class of an arrow between two named ends. -/
noncomputable def arrowOf (h : IsSegalSpace Y) {x y : SegalPoint h} (e : (Y _⦋1⦌) _⦋0⦌)
    (hx : edgeSource Y e = x.pt) (hy : edgeTarget Y e = y.pt) : x ⟶ y :=
  SSet.π₀.mk (mapSpace.point Y e hx hy)

/-- An arrow is invertible exactly when its class is an isomorphism. -/
theorem isInvertible_iff_isIso (h : IsSegalSpace Y) (e : (Y _⦋1⦌) _⦋0⦌) :
    IsInvertible Y e ↔ IsIso (arrow h e) := by
  constructor
  · rintro ⟨⟨g, hg⟩, k, hk⟩
    let g' : (⟨edgeTarget Y e⟩ : SegalPoint h) ⟶ ⟨edgeSource Y e⟩ := g
    let k' : (⟨edgeTarget Y e⟩ : SegalPoint h) ⟶ ⟨edgeSource Y e⟩ := k
    have h₁ : arrow h e ≫ g' = 𝟙 _ := comp_eq hg
    have h₂ : k' ≫ arrow h e = 𝟙 _ := comp_eq hk
    have hkg : k' = g' := by rw [← Category.comp_id k', ← h₁, reassoc_of% h₂]
    exact ⟨g', h₁, hkg ▸ h₂⟩
  · rintro ⟨g, hg, hg'⟩
    exact ⟨⟨g, (comp_eq_iff _ _ _).1 hg⟩, g, (comp_eq_iff _ _ _).1 hg'⟩

/-- The class between named ends is an isomorphism exactly when the arrow is invertible. -/
theorem isIso_arrowOf_iff (h : IsSegalSpace Y) {x y : SegalPoint h} (e : (Y _⦋1⦌) _⦋0⦌)
    (hx : edgeSource Y e = x.pt) (hy : edgeTarget Y e = y.pt) :
    IsIso (arrowOf h e hx hy) ↔ IsInvertible Y e := by
  obtain rfl : x = ⟨edgeSource Y e⟩ := congrArg SegalPoint.mk hx.symm
  obtain rfl : y = ⟨edgeTarget Y e⟩ := congrArg SegalPoint.mk hy.symm
  exact (isInvertible_iff_isIso h e).symm

/-- A triangle composes the classes of its sides. -/
theorem arrowOf_comp (h : IsSegalSpace Y) (t : (Y _⦋2⦌) _⦋0⦌) :
    arrowOf h (x := ⟨triangleVertex Y t 0⟩) (y := ⟨triangleVertex Y t 1⟩)
        ((Y.δ 2).app (op ⦋0⦌) t) (edgeSource_δ Y t 2) (edgeTarget_δ Y t 2) ≫
      arrowOf h (x := ⟨triangleVertex Y t 1⟩) (y := ⟨triangleVertex Y t 2⟩)
        ((Y.δ 0).app (op ⦋0⦌) t) (edgeSource_δ Y t 0) (edgeTarget_δ Y t 0) =
      arrowOf h (x := ⟨triangleVertex Y t 0⟩) (y := ⟨triangleVertex Y t 2⟩)
        ((Y.δ 1).app (op ⦋0⦌) t) (edgeSource_δ Y t 1) (edgeTarget_δ Y t 1) :=
  comp_eq ⟨compSpace.point Y t rfl rfl rfl,
    congrArg SSet.π₀.mk (compSpace.first_point Y t rfl rfl rfl),
    congrArg SSet.π₀.mk (compSpace.second_point Y t rfl rfl rfl),
    congrArg SSet.π₀.mk (compSpace.composite_point Y t rfl rfl rfl)⟩

/-- Having a section passes along paths of arrows. -/
theorem isSplitEpi_congr_of_edge (h : IsSegalSpace Y) {a b : (Y _⦋1⦌) _⦋0⦌}
    (ed : SSet.Edge a b) : IsSplitEpi (arrow h a) ↔ IsSplitEpi (arrow h b) := by
  have := h.1 0
  have := h.1 1
  have := h.1 2
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌)
  have := kanComplex_tensor (Y _⦋0⦌) (Y _⦋0⦌ ⊗ Y _⦋0⦌)
  have hσ₀ : intervalVertex 0 ≫ SSet.yonedaEquiv.symm ed.edge = SSet.const a :=
    intervalVertex_zero_comp_edge ed
  have hσ₁ : intervalVertex 1 ≫ SSet.yonedaEquiv.symm ed.edge = SSet.const b :=
    intervalVertex_one_comp_edge ed
  generalize SSet.yonedaEquiv.symm ed.edge = σ at hσ₀ hσ₁
  let p := σ ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
  let q := σ ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op
  have hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource Y a) := by
    rw [reassoc_of% hσ₀, SSet.const_comp]
  have hp₁ : intervalVertex 1 ≫ p = SSet.const (edgeSource Y b) := by
    rw [reassoc_of% hσ₁, SSet.const_comp]
  have hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget Y a) := by
    rw [reassoc_of% hσ₀, SSet.const_comp]
  have hq₁ : intervalVertex 1 ≫ q = SSet.const (edgeTarget Y b) := by
    rw [reassoc_of% hσ₁, SSet.const_comp]
  have key : mapSpace.pathEquiv Y p q hp₀ hp₁ hq₀ hq₁ (SSet.π₀.mk (mapSpace.ofEdge Y a)) =
      SSet.π₀.mk (mapSpace.ofEdge Y b) := by
    have gen : ∀ (γ : Δ[1] ⟶ Y _⦋0⦌ ⊗ Y _⦋0⦌)
        (_ : γ = σ ≫ lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
        (h₀ : lift (SSet.const (edgeSource Y a)) (SSet.const (edgeTarget Y a)) ≫ 𝟙 _ =
          intervalVertex 0 ≫ γ)
        (h₁ : lift (SSet.const (edgeSource Y b)) (SSet.const (edgeTarget Y b)) ≫ 𝟙 _ =
          intervalVertex 1 ≫ γ),
        hoPullback.pathEquiv _ γ h₀ h₁ (SSet.π₀.mk (mapSpace.ofEdge Y a)) =
          SSet.π₀.mk (mapSpace.ofEdge Y b) := by
      rintro γ rfl h₀ h₁
      exact hoPullback.pathEquiv_mk_lift _ σ hσ₀ hσ₁ h₀ h₁ (mapSpace.ofEdge_comm Y a)
        (mapSpace.ofEdge_comm Y b)
    exact gen _ (comp_lift _ _ _).symm _ _
  have iff : ∀ e, IsSplitEpi (arrow h e) ↔ ∃ k, k ≫ arrow h e = 𝟙 _ :=
    fun e => ⟨fun ⟨⟨s⟩⟩ => ⟨s.section_, s.id⟩, fun ⟨k, hk⟩ => ⟨⟨k, hk⟩⟩⟩
  rw [iff, iff]
  refine Equiv.exists_congr (mapSpace.pathEquiv Y q p hq₀ hq₁ hp₀ hp₁) (fun g => ?_)
  have hg := isComposite_pathEquiv_iff Y q p q hq₀ hq₁ hp₀ hp₁ hq₀ hq₁
    g (SSet.π₀.mk (mapSpace.ofEdge Y a)) (SSet.π₀.mk (mapSpace.idPoint Y (edgeTarget Y a)))
  rw [key, mapSpace.pathEquiv_mk_idPoint] at hg
  rw [comp_eq_iff, comp_eq_iff]
  exact hg

/-- Having a section depends only on the path component of the arrow. -/
theorem isSplitEpi_congr (h : IsSegalSpace Y) {a b : (Y _⦋1⦌) _⦋0⦌}
    (hab : SSet.π₀.mk a = SSet.π₀.mk b) : IsSplitEpi (arrow h a) ↔ IsSplitEpi (arrow h b) := by
  rw [SSet.π₀.mk_eq_mk_iff] at hab
  induction hab with
  | rel a b hab => exact isSplitEpi_congr_of_edge h hab.some
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end SegalPoint

open SegalPoint in
/-- If the two short sides of a triangle are invertible, so is the long one. -/
theorem isInvertible_δ_one_of_triangle (h : IsSegalSpace Y) (t : (Y _⦋2⦌) _⦋0⦌)
    (h₂ : IsInvertible Y ((Y.δ 2).app (op ⦋0⦌) t))
    (h₀ : IsInvertible Y ((Y.δ 0).app (op ⦋0⦌) t)) :
    IsInvertible Y ((Y.δ 1).app (op ⦋0⦌) t) := by
  have := (isIso_arrowOf_iff h (x := ⟨triangleVertex Y t 0⟩) (y := ⟨triangleVertex Y t 1⟩) _
    (edgeSource_δ Y t 2) (edgeTarget_δ Y t 2)).2 h₂
  have := (isIso_arrowOf_iff h (x := ⟨triangleVertex Y t 1⟩) (y := ⟨triangleVertex Y t 2⟩) _
    (edgeSource_δ Y t 0) (edgeTarget_δ Y t 0)).2 h₀
  rw [← isIso_arrowOf_iff h (x := ⟨triangleVertex Y t 0⟩) (y := ⟨triangleVertex Y t 2⟩) _
    (edgeSource_δ Y t 1) (edgeTarget_δ Y t 1), ← arrowOf_comp h t]
  infer_instance

open SegalPoint in
/-- If the first short side and the long side of a triangle are invertible, so is the second
short side. -/
theorem isInvertible_δ_zero_of_triangle (h : IsSegalSpace Y) (t : (Y _⦋2⦌) _⦋0⦌)
    (h₂ : IsInvertible Y ((Y.δ 2).app (op ⦋0⦌) t))
    (h₁ : IsInvertible Y ((Y.δ 1).app (op ⦋0⦌) t)) :
    IsInvertible Y ((Y.δ 0).app (op ⦋0⦌) t) := by
  have := (isIso_arrowOf_iff h (x := ⟨triangleVertex Y t 0⟩) (y := ⟨triangleVertex Y t 1⟩) _
    (edgeSource_δ Y t 2) (edgeTarget_δ Y t 2)).2 h₂
  have h₁' := (isIso_arrowOf_iff h (x := ⟨triangleVertex Y t 0⟩) (y := ⟨triangleVertex Y t 2⟩) _
    (edgeSource_δ Y t 1) (edgeTarget_δ Y t 1)).2 h₁
  rw [← arrowOf_comp h t] at h₁'
  exact (isIso_arrowOf_iff h (x := ⟨triangleVertex Y t 1⟩) (y := ⟨triangleVertex Y t 2⟩) _
    (edgeSource_δ Y t 0) (edgeTarget_δ Y t 0)).1 (IsIso.of_isIso_comp_left
      (arrowOf h (x := ⟨triangleVertex Y t 0⟩) (y := ⟨triangleVertex Y t 1⟩)
        ((Y.δ 2).app (op ⦋0⦌) t) (edgeSource_δ Y t 2) (edgeTarget_δ Y t 2)) _)

open SegalPoint in
/-- An arrow is invertible if, up to paths of arrows, it is the first side of a triangle and
the second side of a triangle, both with invertible long sides. -/
theorem isInvertible_of_triangles (h : IsSegalSpace Y) (t t' : (Y _⦋2⦌) _⦋0⦌)
    (h₁ : IsInvertible Y ((Y.δ 1).app (op ⦋0⦌) t))
    (h₁' : IsInvertible Y ((Y.δ 1).app (op ⦋0⦌) t'))
    (he : SSet.π₀.mk ((Y.δ 2).app (op ⦋0⦌) t) = SSet.π₀.mk ((Y.δ 0).app (op ⦋0⦌) t')) :
    IsInvertible Y ((Y.δ 2).app (op ⦋0⦌) t) := by
  set e := (Y.δ 2).app (op ⦋0⦌) t with he'
  have hl : IsSplitEpi (arrow h ((Y.δ 0).app (op ⦋0⦌) t')) := by
    have hiso := (isIso_arrowOf_iff h (x := ⟨triangleVertex Y t' 0⟩)
      (y := ⟨triangleVertex Y t' 2⟩) _ (edgeSource_δ Y t' 1) (edgeTarget_δ Y t' 1)).2 h₁'
    rw [← arrowOf_comp h t'] at hiso
    have gen : ∀ (a : (Y _⦋1⦌) _⦋0⦌) {x y : SegalPoint h} (hx : edgeSource Y a = x.pt)
        (hy : edgeTarget Y a = y.pt) (k : y ⟶ x), k ≫ arrowOf h a hx hy = 𝟙 y →
          IsSplitEpi (arrow h a) := by
      rintro a x y hx hy k hk
      obtain rfl : x = ⟨edgeSource Y a⟩ := congrArg SegalPoint.mk hx.symm
      obtain rfl : y = ⟨edgeTarget Y a⟩ := congrArg SegalPoint.mk hy.symm
      exact ⟨⟨k, hk⟩⟩
    obtain ⟨k₀, -, hk₀⟩ := hiso.out
    exact gen _ (edgeSource_δ Y t' 0) (edgeTarget_δ Y t' 0) _ ((Category.assoc _ _ _).trans hk₀)
  obtain ⟨⟨k, hk⟩⟩ := (isSplitEpi_congr h he).2 hl
  have hiso := (isIso_arrowOf_iff h (x := ⟨triangleVertex Y t 0⟩)
    (y := ⟨triangleVertex Y t 2⟩) _ (edgeSource_δ Y t 1) (edgeTarget_δ Y t 1)).2 h₁
  rw [← arrowOf_comp h t] at hiso
  have gen : ∀ (a : (Y _⦋1⦌) _⦋0⦌) {x y : SegalPoint h} (hx : edgeSource Y a = x.pt)
      (hy : edgeTarget Y a = y.pt) (r : y ⟶ x) (l : (⟨edgeTarget Y a⟩ : SegalPoint h) ⟶
        ⟨edgeSource Y a⟩), arrowOf h a hx hy ≫ r = 𝟙 x → l ≫ arrow h a = 𝟙 _ →
        IsInvertible Y a := by
    rintro a x y hx hy r l hr hl'
    obtain rfl : x = ⟨edgeSource Y a⟩ := congrArg SegalPoint.mk hx.symm
    obtain rfl : y = ⟨edgeTarget Y a⟩ := congrArg SegalPoint.mk hy.symm
    exact ⟨⟨r, (comp_eq_iff _ _ _).1 hr⟩, l, (comp_eq_iff _ _ _).1 hl'⟩
  obtain ⟨r, hr, -⟩ := hiso.out
  exact gen e (edgeSource_δ Y t 2) (edgeTarget_δ Y t 2) _ k
    ((Category.assoc _ _ _).symm.trans hr) hk

/-- In a complete Segal space the source and the target of an invertible arrow lie in one path
component. -/
theorem π₀_mk_edgeSource_eq_edgeTarget (h : IsCompleteSegalSpace Y) {e : (Y _⦋1⦌) _⦋0⦌}
    (he : IsInvertible Y e) :
    SSet.π₀.mk (edgeSource Y e) = SSet.π₀.mk (edgeTarget Y e) := by
  have hmem : e ∈ (invSpace Y).obj (op ⦋0⦌) := fun i => by
    have : SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ := Subsingleton.elim _ _
    simpa [this] using he
  obtain ⟨z, hz⟩ := h.2.bijective_mapπ₀.2 (SSet.π₀.mk ⟨e, hmem⟩)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  have hz' : SSet.π₀.mk ((Y.σ 0).app (op ⦋0⦌) z) = SSet.π₀.mk e := by
    have := congrArg (SSet.mapπ₀ (invSpace Y).ι) hz
    exact this
  have key : ∀ j : Fin 2, SSet.π₀.mk z =
      SSet.π₀.mk ((Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) e) := fun j => by
    have hj := congrArg (SSet.mapπ₀ (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op)) hz'
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hj
    refine Eq.trans ?_ hj
    fin_cases j
    · exact congrArg SSet.π₀.mk (mapSpace.edgeSource_σ Y z).symm
    · exact congrArg SSet.π₀.mk (mapSpace.edgeTarget_σ Y z).symm
  exact (key 0).symm.trans (key 1)

end HigherCat
