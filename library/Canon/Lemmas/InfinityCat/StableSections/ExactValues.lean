import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.StableSections.Stable

/-!
# The values of sections are exact

For a coCartesian fibration with stable fibres and exact transports, the values of the sections
that send given edges to coCartesian edges preserve pushouts and zero objects.  So they induce
triangulated, in particular additive, functors on homotopy categories (Lurie, *Higher algebra*,
Proposition 1.1.3.1).

## Main results

* `InfinityCat.preservesPushouts_fullSectionsValue`
* `InfinityCat.exists_isTriangulated_fullSectionsValue`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  MonoidalCategory CartesianMonoidalCategory Opposite InfinityFoundations

noncomputable section

namespace InfinityCat

variable {X S K : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {u : K ⟶ S}
  {P : Set (((ihom K).obj X) _⦋0⦌)} {E : Set (K _⦋1⦌)}
  (hq : IsCoCartesianFibration q) (hst : ∀ s, IsStableCategory (fibre q s : SSet.{u}))
  (hcol : ∀ s, HasColimitsOfShape (Λ[2, 0] : SSet.{u}) (fibre q s : SSet.{u}))
  (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor q f F ∧
    PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) F ∧
    ∀ v, IsZeroVertex (fibre q s : SSet.{u}) v → IsZeroVertex (fibre q t : SSet.{u}) (F.app _ v))
  (hP : ∀ v ∈ (sections q u).obj (op ⦋0⦌), (v ∈ P ↔
    ∀ e ∈ E, IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e)))

include hq hst hcol hF hP

omit hcol in
/-- There is a zero section, with zero values. -/
theorem exists_zeroSection :
    ∃ z : (fullSections q u P : SSet.{u}) _⦋0⦌, IsZeroVertex (fullSections q u P : SSet.{u}) z ∧
      ∀ k : K _⦋0⦌, IsFibreZero q (((homVertexEquiv K X).symm z.1).app _ k) :=
  exists_isZeroVertex_fullSections hq (fun s => (hst s).exists_zero)
    (isFibreZero_of_isCoCartesianEdge hq fun f =>
      let ⟨F, hFa, _, hF₀⟩ := hF f
      ⟨F, hFa, hF₀⟩) u P fun x hxu hx =>
      (hP _ ((vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv K S) hxu))).2 fun e _ => by
        rw [Equiv.symm_apply_apply]
        exact hx e

/-- **The values preserve pushouts and zero objects.** -/
theorem preservesPushouts_fullSectionsValue (k : K _⦋0⦌) :
    PreservesColimitsOfShape (Λ[2, 0] : SSet.{u}) (fullSectionsValue q u P k) ∧
      ∀ v, IsZeroVertex (fullSections q u P : SSet.{u}) v →
        IsZeroVertex (fibre q (u.app _ k) : SSet.{u}) ((fullSectionsValue q u P k).app _ v) := by
  have := hq.1
  refine ⟨preservesColimitsOfShape_fullSectionsValue hq
    (relativeCones.isColimitInFibre_of_isCoCartesianPath hq fun f =>
      let ⟨F, hFa, hFc, _⟩ := hF f
      ⟨F, hFa, hFc⟩)
    (relativeCones.exists_isColimitInFibre hcol) hP k, fun v hv => ?_⟩
  obtain ⟨o, ho, hok⟩ := exists_zeroSection hq hst hF hP
  exact isZeroVertex_fullSectionsValue ho
    (fun j => IsFibreZero.isZeroVertex (by rw [fullSectionsValue_app_val]; exact hok j)) hv k

/-- **The values are exact on homotopy categories**, for shifts identified with suspension and
triangles of cofibre sequences. -/
theorem exists_isTriangulated_fullSectionsValue (k : K _⦋0⦌)
    [Quasicategory (fullSections q u P : SSet.{u})]
    [Quasicategory (fibre q (u.app _ k) : SSet.{u})]
    [HasShift (hoFunctor.obj (fullSections q u P : SSet.{u})) ℤ]
    [HasShift (hoFunctor.obj (fibre q (u.app _ k) : SSet.{u})) ℤ]
    [HasZeroObject (hoFunctor.obj (fullSections q u P : SSet.{u}))]
    [HasZeroObject (hoFunctor.obj (fibre q (u.app _ k) : SSet.{u}))]
    [Preadditive (hoFunctor.obj (fullSections q u P : SSet.{u}))]
    [Preadditive (hoFunctor.obj (fibre q (u.app _ k) : SSet.{u}))]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (fullSections q u P : SSet.{u})) n).Additive]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (fibre q (u.app _ k) : SSet.{u})) n).Additive]
    [Pretriangulated (hoFunctor.obj (fullSections q u P : SSet.{u}))]
    [Pretriangulated (hoFunctor.obj (fibre q (u.app _ k) : SSet.{u}))]
    (φ : SuspensionIso (fullSections q u P : SSet.{u})
      (shiftFunctor (hoFunctor.obj (fullSections q u P : SSet.{u})) (1 : ℤ)))
    (ψ : SuspensionIso (fibre q (u.app _ k) : SSet.{u})
      (shiftFunctor (hoFunctor.obj (fibre q (u.app _ k) : SSet.{u})) (1 : ℤ)))
    (hdC : ∀ T : Triangle (hoFunctor.obj (fullSections q u P : SSet.{u})),
      T ∈ distTriang _ ↔ IsCofiberTriangle φ T)
    (hdD : ∀ T : Triangle (hoFunctor.obj (fibre q (u.app _ k) : SSet.{u})),
      T ∈ distTriang _ ↔ IsCofiberTriangle ψ T) :
    ∃ h : (hoFunctor.map (fullSectionsValue q u P k)).toFunctor.CommShift ℤ,
      @Functor.IsTriangulated _ _ _ _ _ _ (hoFunctor.map (fullSectionsValue q u P k)).toFunctor h
          _ _ _ _ _ _ _ _ ∧
        (hoFunctor.map (fullSectionsValue q u P k)).toFunctor.Additive := by
  have := hq.1
  obtain ⟨hc, h₀⟩ := preservesPushouts_fullSectionsValue hq hst hcol hF hP k
  obtain ⟨o, ho, -⟩ := exists_zeroSection hq hst hF hP
  obtain ⟨h, hh⟩ := exists_isTriangulated_of_preservesPushouts hc h₀ φ ψ ⟨o, ho⟩
    (hasColimitsOfShape_fullSections hq hcol (fun f =>
      let ⟨F, hFa, hFc, _⟩ := hF f
      ⟨F, hFa, hFc⟩) hP) hdC hdD
  exact ⟨h, hh, inferInstance⟩

end InfinityCat
