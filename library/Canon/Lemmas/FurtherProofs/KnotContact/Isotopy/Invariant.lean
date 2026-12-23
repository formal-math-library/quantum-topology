/-
Invariance of the Legendrian algebra and of the enhanced triple of a knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Density
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.ConormalInvariance
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.EnhancedInvariance
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.FoldSteps
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LocalSteps

/-!
# Knot contact homology is invariant

An isotopy of a knot is a chain of small steps, at nondegenerate data and over folds of the chords.
So the algebra of the conormal torus and the enhanced triple do not depend on the knot in its
isotopy class, nor on the other data.

## Main results

* `KnotContact.isStableTameIsomorphic_of_relations`: the algebra is invariant.
* `KnotContact.LinkChoices.IsomorphicFixingTorus.of_isotopicB`: the triple is invariant.
-/

noncomputable section

namespace KnotContact

variable {K K' : SpaceKnot}

/-- **The algebra of the conormal torus is invariant** under isotopy of the knot, and does not
depend on the almost complex structure and the choices. -/
theorem isStableTameIsomorphic_of_relations (h : K.IsotopicB K')
    {J J' : Phase → Phase →L[ℝ] Phase} {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}
    {d' : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')}
    (hd : IsFramedDifferential K J d) (hd' : IsFramedDifferential K' J' d') :
    IsStableTameIsomorphic ReebChord.degree d ReebChord.degree d' := by
  refine isStableTameIsomorphic_of_isotopicB (fun R K p J hp hl hJ hK hR => ?_)
    (fun R K₀ J₀ h₀ hJ₀ K K' J J' d d' hK hK' hJ hJ' hd hd' =>
      h₀.exists_isStableTameIsomorphic hJ₀ hK hK' hJ hJ' hd hd')
    (fun F P t₀ hF hP h _ hl ε hε => h.exists_isStableTameIsomorphic hF hP hl hε) h hd
      hd'
  obtain ⟨J', hJ', h1⟩ := hJ.exists_isRegularStructure (ι := Unit) (fun _ => hp) (fun _ => hl)
    fun _ => ⟨hK, hR⟩
  exact ⟨J', fun n => (h1 n ()).1.exists_isFramedDifferential, hJ'⟩

/-- **The enhanced triple is invariant** under isotopy of the knot, and does not depend on the
data. -/
theorem LinkChoices.IsomorphicFixingTorus.of_isotopicB (h : K.IsotopicB K')
    (D : LinkChoices K) (D' : LinkChoices K') : D.IsomorphicFixingTorus D' := by
  refine isomorphicFixingTorus_of_isotopicB (fun R K p J hp hl hJ hK hR => ?_)
    (fun R K₀ p₀ J₀ h₀ hJ₀ K K' D D' hK hK' hp hp' hJ hJ' =>
      h₀.exists_isomorphicFixingTorus hJ₀ hK hK' hp hp' hJ hJ')
    (fun F P t₀ hF hP h _ hl ε hε => h.exists_isomorphicFixingTorus hF hP hl hε) h D D'
  obtain ⟨J', hJ', h1⟩ := hJ.exists_isRegularStructure (ι := Unit) (fun _ => hp) (fun _ => hl)
    fun _ => ⟨hK, hR⟩
  exact ⟨J', fun n => (h1 n ()).2.1.exists_linkChoices, hJ'⟩

end KnotContact

end
