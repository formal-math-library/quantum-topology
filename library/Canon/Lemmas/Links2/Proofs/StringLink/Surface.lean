import Canon.Bridge.Proofs.Clasper.StringLink.Transfer

/-!
# String links in a thickened surface: the two definitions agree

Let `S` be a surface modelled on the plane and `x` a family of points of its interior. A string link
of the proofs, `Canon.SurfaceStringLink`, has arcs defined on the real line, of which only the part
over `[0, 1]` counts; one of the library, `Clasper.StringLink`, has arcs defined on `[0, 1]`. So
each of the first restricts to exactly one of the second, and each of the second arises. The
isotopies of the proofs are the ambient isotopies `Clasper.Link.Equivalent`, and the composites of
the proofs are the compositions `Clasper.IsComposition` up to isotopy.
-/

noncomputable section

open Function Set
open scoped Manifold ContDiff

namespace Published2.Links.StringLink

open Clasper

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S}

/-- The thickened surface over its two models: a plane times a line, and space. -/
def changeModel : (S × unitInterval) ≃ₘ^∞⟮I.prod (𝓡∂ 1), Canon.surfaceCylinderModel I⟯
    (S × unitInterval) :=
  ContinuousLinearEquiv.toTransContinuousLinearEquiv (I.prod (𝓡∂ 1)) (S × unitInterval)
    Canon.planeLineEquiv

variable [IsManifold I ∞ S] [T2Space S]

/-- The string link of the proofs with the arcs of an official one, constant outside `[0, 1]`. -/
def toSurface (γ : StringLink I x) : Canon.SurfaceStringLink I x :=
  CylinderLink.toSurface (γ.mapDiffeomorph changeModel fun _ ↦ rfl)

theorem toSurface_arc (γ : StringLink I x) (i : Fin n) (t : Icc (0 : ℝ) 1) :
    (toSurface γ).toProperLink.arc i t = γ.arc i t :=
  congrArg (γ.arc i) (projIcc_val _ t)

theorem image_toSurface_arc (γ : StringLink I x) (i : Fin n) :
    (toSurface γ).toProperLink.arc i '' Icc 0 1 = range (γ.arc i) :=
  CylinderLink.image_toSurface_arc _ i

omit [IsManifold I ∞ S] [T2Space S] in
/-- The points of a string link are distinct. -/
theorem injective_of_stringLink (γ : StringLink I x) : Injective x := fun i j h ↦
  (γ.arc_injective ((γ.arc_zero i).trans ((congrArg (·, 0) h).trans (γ.arc_zero j).symm))).1

variable (hx : ∀ i, I.IsInteriorPoint (x i))
include hx

/-- **String links.** Each string link of the proofs has on `[0, 1]` the arcs of exactly one
official string link. -/
theorem existsUnique_arc_eq (L : Canon.SurfaceStringLink I x) :
    ∃! γ : StringLink I x, ∀ i (t : Icc (0 : ℝ) 1), γ.arc i t = L.toProperLink.arc i t := by
  obtain ⟨γ, hγ⟩ := Link.exists_mapDiffeomorph_eq (P := fun e : Fin n × Bool ↦
    (x e.1, (if e.2 then 1 else 0 : unitInterval))) changeModel (fun _ ↦ rfl)
    (CylinderLink.ofSurface hx L)
  refine ⟨γ, fun i t ↦ congrArg (fun δ : CylinderLink I x ↦ δ.arc i t) hγ, fun δ hδ ↦ ?_⟩
  exact Link.ext (fun i t ↦ (hδ i t).trans
    (congrArg (fun δ : CylinderLink I x ↦ δ.arc i t) hγ).symm) fun j ↦ j.elim0

/-- **Isotopies.** Official string links are equivalent by an ambient isotopy exactly when they are
isotopic string links of the proofs. -/
theorem equivalent_iff_isIsotopic (γ γ' : StringLink I x) :
    γ.Equivalent γ' ↔ (toSurface γ).IsIsotopic (toSurface γ') := by
  refine ⟨fun h ↦ CylinderLink.isIsotopic_toSurface (h.mapDiffeomorph changeModel fun _ ↦ rfl),
    fun h ↦ ?_⟩
  have hb (δ : StringLink I x) : (δ.mapDiffeomorph (P' := fun e : Fin n × Bool ↦
      (x e.1, (if e.2 then 1 else 0 : unitInterval))) changeModel fun _ ↦ rfl).mapDiffeomorph
      changeModel.symm (fun _ ↦ rfl) = δ :=
    Link.mapDiffeomorph_symm_mapDiffeomorph _ _ δ _
  rw [← hb γ, ← hb γ']
  exact (CylinderLink.equivalent_of_isIsotopic hx (injective_of_stringLink γ) h).mapDiffeomorph _ _

/-- **Composition.** Official string links form a composite of the proofs exactly when they are
equivalent to string links of which the third is the composition of the first two. -/
theorem isComposite_iff (γ γ' γ'' : StringLink I x) :
    (toSurface γ).IsComposite (toSurface γ') (toSurface γ'') ↔
      ∃ δ δ' δ'' : StringLink I x, γ.Equivalent δ ∧ γ'.Equivalent δ' ∧ γ''.Equivalent δ'' ∧
        IsComposition δ δ' δ'' := by
  constructor
  · rintro ⟨g, g', g'', hg, hg', hg'', -, -, h⟩
    have key : ∀ (β : StringLink I x) (L : Canon.SurfaceStringLink I x),
        (toSurface β).IsIsotopic L → ∃ δ : StringLink I x, β.Equivalent δ ∧
          ∀ i, range (δ.arc i) = L.toProperLink.arc i '' Icc 0 1 := fun β L hL ↦ by
      obtain ⟨δ, hδ, -⟩ := existsUnique_arc_eq hx L
      have hr : ∀ i, range (δ.arc i) = L.toProperLink.arc i '' Icc 0 1 := fun i ↦ by
        rw [image_eq_range]
        exact congrArg range (funext (hδ i))
      refine ⟨δ, (equivalent_iff_isIsotopic hx β δ).2 (hL.trans _ _ _ ?_), hr⟩
      exact Canon.ProperLink.isIsotopic_of_range_eq (fun j ↦ j.elim0) fun i ↦
        ⟨(hr i).symm.trans (image_toSurface_arc δ i).symm,
          (L.arc_zero i).trans ((toSurface δ).arc_zero i).symm,
          (L.arc_one i).trans ((toSurface δ).arc_one i).symm⟩
    obtain ⟨δ, hδ, e⟩ := key γ g hg
    obtain ⟨δ', hδ', e'⟩ := key γ' g' hg'
    obtain ⟨δ'', hδ'', e''⟩ := key γ'' g'' hg''
    refine ⟨δ, δ', δ'', hδ, hδ', hδ'', fun i ↦ ?_⟩
    rw [e, e', e'', h i]
    exact congrArg₂ (· ∪ ·) (image_congr fun q _ ↦ lowerHalf_eq q)
      (image_congr fun q _ ↦ upperHalf_eq q)
  · rintro ⟨δ, δ', δ'', h, h', h'', hc⟩
    obtain ⟨g, g', g'', hg, hg', hg'', hs, hs', hu⟩ := CylinderLink.isComposite_toSurface hx
      (injective_of_stringLink γ) (γ := δ.mapDiffeomorph changeModel fun _ ↦ rfl)
      (γ' := δ'.mapDiffeomorph changeModel fun _ ↦ rfl)
      (γ'' := δ''.mapDiffeomorph changeModel fun _ ↦ rfl) hc
    exact ⟨g, g', g'', ((equivalent_iff_isIsotopic hx _ _).1 h).trans _ _ _ hg,
      ((equivalent_iff_isIsotopic hx _ _).1 h').trans _ _ _ hg',
      ((equivalent_iff_isIsotopic hx _ _).1 h'').trans _ _ _ hg'', hs, hs', hu⟩

end Published2.Links.StringLink

end
