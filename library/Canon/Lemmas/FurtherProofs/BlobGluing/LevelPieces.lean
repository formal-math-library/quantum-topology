/-
The parts of cylinders and of manifolds with collars below and above a height.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.StretchedUnion
import Canon.Lemmas.StatementNotions.PLTopology.DecompositionParts

/-!
# The parts below and above a height

Adjacent cylinders, or a manifold with a collar and an adjacent cylinder, are the parts of their
union below and above a level of the height.

## Main results

* `PLBlob.isPiece_cylinder`, `PLBlob.isPiece_collar_right`, `PLBlob.isPiece_collar_left`,
  `PLBlob.isPiece_stretch`: the two parts.
-/

open Set PLTopology

namespace PLBlob

open OneBall

variable {k : ℕ} {M M' W : Manifold (k + 1)} {Y : Manifold k} {a b c : ℝ} (hab : a < b)
  (hbc : b < c)

/-- Two pieces that cover a manifold and meet in a level of a function. -/
theorem isPiece_of_isCover {X X' W : Manifold (k + 1)} {N : Manifold k} {i : X → W} {j : X' → W}
    {e : N → X.boundary} {e' : N → X'.boundary} (h : IsCover i j e e') {f : W → ℝ} {t : ℝ}
    (hi : ∀ x, f (i x) ≤ t) (hj : ∀ y, t ≤ f (j y)) (hi' : ∀ x, f (i x) = t → ∃ p, X.incl (e p) = x)
    (hj' : ∀ y, f (j y) = t → ∃ p, X'.incl (e' p) = y) :
    IsPiece i {w | f w ≤ t} ∧ IsPiece j {w | t ≤ f w} := by
  refine ⟨⟨h.isPL_left, h.injective_left, Subset.antisymm (range_subset_iff.2 hi) fun w hw => ?_⟩,
    ⟨h.isPL_right, h.injective_right, Subset.antisymm (range_subset_iff.2 hj) fun w hw => ?_⟩⟩
  · refine (h.mem_or_mem w).elim id ?_
    rintro ⟨y, rfl⟩
    obtain ⟨p, rfl⟩ := hj' y (hw.antisymm (hj y))
    exact ⟨_, h.apply_eq p⟩
  · refine (h.mem_or_mem w).elim ?_ id
    rintro ⟨x, rfl⟩
    obtain ⟨p, rfl⟩ := hi' x ((hi x).antisymm hw)
    exact ⟨_, (h.apply_eq p).symm⟩

/-- The two parts of a cylinder below and above a height. -/
theorem isPiece_cylinder (Y : Manifold k) :
    IsPiece (Y.cylinderIncl (subset_left hab hbc)) {q | (Y.cylinderHeight _ q).1 ≤ b} ∧
      IsPiece (Y.cylinderIncl (subset_right hab hbc)) {q | b ≤ (Y.cylinderHeight _ q).1} := by
  obtain ⟨e, e', he, he', h⟩ := Y.exists_isCover_cylinder hab hbc
  exact isPiece_of_isCover (f := fun q => (Y.cylinderHeight _ q).1) h
    (fun x => (Y.cylinderHeight _ x).2.2) (fun x => (Y.cylinderHeight _ x).2.1)
    (fun x hx => ⟨Y.cylinderProj _ x, (congrFun he _).trans
      (Manifold.cylinder_ext (Subtype.ext hx.symm) rfl)⟩)
    fun x hx => ⟨Y.cylinderProj _ x, (congrFun he' _).trans
      (Manifold.cylinder_ext (Subtype.ext hx.symm) rfl)⟩

/-- The two parts of a manifold with a collar at the right below and above a height. -/
theorem isPiece_collar_right (p : BoundaryPart M Y) :
    IsPiece (p.collarIncl (subset_left hab hbc) :
          p.collar (.mk hab) a (.inl rfl) → p.collar (.mk (hab.trans hbc)) a (.inl rfl))
        {q | (p.collarHeight q).1 ≤ b} ∧
      IsPiece (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderIncl (subset_right hab hbc))
        {q | b ≤ (p.collarHeight q).1} := by
  obtain ⟨e, e', he, he', h⟩ := p.exists_isCover_collar_right hab hbc
  refine isPiece_of_isCover (f := fun q => (p.collarHeight q).1) h
    (fun x => (p.collarHeight x).2.2) (fun x => (Y.cylinderHeight _ x).2.1) (fun x hx => ?_)
    fun x hx => ⟨Y.cylinderProj _ x, (congrFun he' _).trans
      (Manifold.cylinder_ext (Subtype.ext hx.symm) rfl)⟩
  obtain ⟨r, rfl, hr, -⟩ := p.exists_collarCylinder_eq (q := x)
    (x.2.resolve_left fun h => hab.ne (h.1.symm.trans hx)).2
  exact ⟨Y.cylinderProj _ r, (congrFun he _).trans (congrArg (p.collarCylinder _ _)
    (Manifold.cylinder_ext (Subtype.ext hx.symm) rfl))⟩

/-- The two parts of a manifold with a collar at the left below and above a height. -/
theorem isPiece_collar_left (p : BoundaryPart M Y) :
    IsPiece (p.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (subset_left hab hbc))
        {q | (p.collarHeight q).1 ≤ b} ∧
      IsPiece (p.collarIncl (subset_right hab hbc) :
          p.collar (.mk hbc) c (.inr rfl) → p.collar (.mk (hab.trans hbc)) c (.inr rfl))
        {q | b ≤ (p.collarHeight q).1} := by
  obtain ⟨e, e', he, he', h⟩ := p.exists_isCover_collar_left hab hbc
  refine isPiece_of_isCover (f := fun q => (p.collarHeight q).1) h
    (fun x => (Y.cylinderHeight _ x).2.2) (fun x => (p.collarHeight x).2.1)
    (fun x hx => ⟨Y.cylinderProj _ x, (congrFun he _).trans
      (Manifold.cylinder_ext (Subtype.ext hx.symm) rfl)⟩) fun x hx => ?_
  obtain ⟨r, rfl, hr, -⟩ := p.exists_collarCylinder_eq (q := x)
    (x.2.resolve_left fun h => hbc.ne' (h.1.symm.trans hx)).2
  exact ⟨Y.cylinderProj _ r, (congrFun he' _).trans (congrArg (p.collarCylinder _ _)
    (Manifold.cylinder_ext (Subtype.ext hx.symm) rfl))⟩

variable (G : GluedAlong M M' Y W) {t : ℝ} (h : 0 < t) (h' : t < 1)

/-- The two parts of `M ∪ Y × [0, 1] ∪ M'` below and above a height. -/
theorem isPiece_stretch :
    IsPiece (G.leftIncl (J := .mk h) rfl h'.le) {q | (G.height q).1 ≤ t} ∧
      IsPiece (G.rightIncl (J := .mk h') h.le rfl) {q | t ≤ (G.height q).1} := by
  obtain ⟨e, e', he, he', H⟩ := G.exists_isCover_stretch h h'
  refine isPiece_of_isCover (f := fun q => (G.height q).1) H
    (fun x => (G.left.collarHeight x).2.2) (fun x => (G.right.collarHeight x).2.1) (fun x hx => ?_)
    fun x hx => ?_
  · obtain ⟨r, rfl, hr, -⟩ := G.left.exists_collarCylinder_eq (q := x)
      (x.2.resolve_left fun h'' => h.ne (h''.1.symm.trans hx)).2
    exact ⟨Y.cylinderProj _ r, (congrFun he _).trans (congrArg (G.left.collarCylinder _ _)
      (Manifold.cylinder_ext (Subtype.ext hx.symm) rfl))⟩
  · obtain ⟨r, rfl, hr, -⟩ := G.right.exists_collarCylinder_eq (q := x)
      (x.2.resolve_left fun h'' => h'.ne' (h''.1.symm.trans hx)).2
    exact ⟨Y.cylinderProj _ r, (congrFun he' _).trans (congrArg (G.right.collarCylinder _ _)
      (Manifold.cylinder_ext (Subtype.ext hx.symm) rfl))⟩

end PLBlob
