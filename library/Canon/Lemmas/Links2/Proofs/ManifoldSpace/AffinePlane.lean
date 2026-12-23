import Canon.CobordismProgram.ThomZoom.Proofs.Planes
import Canon.Lemmas.Links2.ManifoldSpace.Planes
import Canon.Lemmas.Links2.Proofs.ManifoldSpace.Structure

/-!
# Affine planes with a constant field

Among the submanifolds of a Euclidean space with a field are the affine planes with a constant field
and the empty submanifold.  The proofs and the official notion single out the same submanifolds, and
so the same space of families, for fields of every kind.

## Main results

* `Published2.Links.ManifoldSpace.isPlaneMember_iff`: the submanifolds.
* `Published2.Links.ManifoldSpace.planeClassIso`: the space that they form.
-/

open CobordismProgram.Submanifolds HigherBord Module Set
open Published2.ManifoldSpace

namespace Published2.Links.ManifoldSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type} [TopologicalSpace P] {d : ℕ} {D : FieldKind E} {U : Set E}

/-- The tangent spaces of an affine plane are its direction. -/
theorem tangentSpace_affinePlane {T : Submodule ℝ E} (hT : finrank ℝ T = d) (a : E) {x : E}
    (hx : x - a ∈ T) : tangentSpace {x | x - a ∈ T} x = T := by
  let R : RealGrassmannian d E := ⟨T.starProjection, isStarProjection_starProjection,
    T.range_starProjection.symm ▸ hT⟩
  have hR : R.toSubmodule = T := T.range_starProjection
  have h := (isStructuredFamily_affinePlane (P := Unit) (g := fun _ : Unit => R) (O := univ)
    (y := fun _ => ()) (v := fun _ => a) continuous_const isOpen_univ continuousOn_const
    continuousOn_const (by simp) 0).tangentSpace_eq (p := ()) (x := x) (y := ())
    ⟨trivial, hR.symm ▸ hx, rfl⟩
  rw [hR] at h
  convert h using 2
  ext y
  simp [affinePlane]

/-- **Affine planes with a constant field.**  A member of a family of submanifolds with a field is
for the proofs an affine `d`-plane with a constant field, or empty, exactly when the graph of its
structure belongs to the official set of affine planes. -/
theorem isPlaneMember_iff {v : P → Member D} (hv : IsFamily D d U v) (s : P) :
    IsPlaneMember D d (v s) ↔ graph d (v s) ∈ affinePlanes planeOf := by
  have himage := fst_image_graph hv s
  constructor
  · rintro (h | ⟨T, a, y, hT, hc, hy⟩)
    · exact .inl (image_eq_empty.1 (himage.trans (h ▸ carrier_emptyMember)))
    · have hc' : carrier (v s) = {x | x - a ∈ T} := ext hc
      have ha : a ∈ carrier (v s) := (hc a).2 (by simp)
      obtain ⟨⟨a, z⟩, ⟨hz, hz'⟩, rfl⟩ := himage.ge ha
      have hT' {e : E} (he : e ∈ carrier (v s)) : tangentSpace (carrier (v s)) e = T :=
        hc' ▸ tangentSpace_affinePlane hT a ((hc e).1 he)
      have hzy : y = z.1.2 := Option.some_injective _ ((hy _ ha).symm.trans hz)
      have hzT : planeOf z = T := hz'.trans (hT' ha)
      refine .inr ⟨(z, a), ext fun ⟨e, w⟩ => ⟨?_, fun ⟨hw, hw'⟩ => ?_⟩⟩
      · rintro ⟨he, rfl⟩
        have he' : e ∈ carrier (v s) := (hc e).2 (hzT ▸ he)
        exact ⟨hzy ▸ hy e he', hzT.trans (hT' he').symm⟩
      · have he : e ∈ carrier (v s) := Option.isSome_iff_exists.2 ⟨_, hw⟩
        refine ⟨hzT ▸ (hc e).1 he, Subtype.ext (Prod.ext (RealGrassmannian.eq_of_toSubmodule_eq
          (hw'.trans ((hT' he).trans hzT.symm))) ?_)⟩
        exact Option.some_injective _ (hw.symm.trans ((hy e he).trans (congrArg some hzy)))
  · rintro (h | ⟨⟨y, a⟩, h⟩)
    · refine .inl (funext fun e => eq_none_of_notMem fun he => ?_)
      rw [← himage, h, image_empty] at he
      exact he
    · have hmem (e : E) (z : ValuePlane D d) :
          (e, z) ∈ graph d (v s) ↔ e - a ∈ planeOf y ∧ z = y := by rw [← h]; rfl
      refine .inr ⟨planeOf y, a, y.1.2, y.1.1.2.2, fun e => ?_, fun e he => ?_⟩
      · rw [← himage]
        simp [hmem]
      · obtain ⟨⟨e, z⟩, hz, rfl⟩ := himage.ge he
        exact ((hmem _ _).1 hz).2 ▸ hz.1

/-- **The space of affine planes.**  The class of the families of affine `d`-planes with a constant
field and of empty submanifolds is the official space of affine planes, by the graphs. -/
noncomputable def planeClassIso (D : FieldKind E) (d : ℕ) :
    RepresentingSpace.families (planeClass D d) ≅
      (subspace ⊤ d univ (planeOf : ValuePlane D d → Submodule ℝ E)
        (affinePlanes planeOf)).toFunctor :=
  familiesIso fun _ => and_congr_right fun hv => forall_congr' (isPlaneMember_iff hv)

end Published2.Links.ManifoldSpace
