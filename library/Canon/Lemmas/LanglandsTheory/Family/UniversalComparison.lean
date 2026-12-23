import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.LanglandsTheory.Family.EdgeComparison
import Canon.Lemmas.LanglandsTheory.Family.InvertibleFamilyEdge
import Canon.Lemmas.LanglandsTheory.Family.UniversalEndTriangle

/-!
# Universal values move to locally coCartesian edges with the same start

In a full subfamily of a family on correspondences let an edge with universal values fill the horns
over its image.  A locally coCartesian edge with the same start over the same operator differs from
it by an invertible edge of the fibre over the end, so it has universal values too.

## Main results

* `LanglandsTheory.isUniversalEdge_of_locallyCoCartesian`
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{w}}
  {P : Set ((correspondenceFamily ω β p) _⦋0⦌)}

variable [Quasicategory B] (hp : InnerFibration p)
  (hq : InnerFibration
    ((InfinityCat.fullSubcomplex (correspondenceFamily ω β p) P).ι ≫ correspondenceFamily.proj ω β p))
  {e e' : (InfinityCat.fullSubcomplex (correspondenceFamily ω β p) P : SSet.{w}) _⦋1⦌}

include hp hq in
/-- **Universal values move to a locally coCartesian edge with the same start** over the same
operator from an edge that fills the horns over its image. -/
theorem isUniversalEdge_of_locallyCoCartesian
    (he : IsLocallyCoCartesianEdge
      ((InfinityCat.fullSubcomplex (correspondenceFamily ω β p) P).ι ≫ correspondenceFamily.proj ω β p) e)
    (he' : FillsHornsOverEdge
      ((InfinityCat.fullSubcomplex (correspondenceFamily ω β p) P).ι ≫ correspondenceFamily.proj ω β p) e')
    (hσ : e'.1.1 = e.1.1)
    (hs : (InfinityCat.fullSubcomplex (correspondenceFamily ω β p) P : SSet.{w}).δ 1 e' =
      (InfinityCat.fullSubcomplex (correspondenceFamily ω β p) P : SSet.{w}).δ 1 e)
    (hu : IsUniversalEdge ω β p e'.1) : IsUniversalEdge ω β p e.1 := by
  have := quasicategory_tensor_NFin B
  obtain ⟨t, x, y, g, h₂, h₁, hb, hg, ⟨I⟩⟩ := exists_triangle_of_locallyCoCartesian he he' hσ hs
  obtain ⟨⟨τ, s, hts⟩, ht⟩ := t
  obtain rfl : τ = endChain e'.1.1 := hb.trans (congrArg ((nerve O).σ 1) hσ.symm)
  have hfibre : ∀ {a : (nerve O) _⦋0⦌} {k : SimplexCategoryᵒᵖ}
      (z : ((fibre ((InfinityCat.fullSubcomplex (correspondenceFamily ω β p) P).ι ≫
        correspondenceFamily.proj ω β p) a : SSet.{w})).obj k),
      z.1.1 ∈ (fibre (correspondenceFamily.proj ω β p) a).obj k := fun z =>
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ((Subcomplex.mem_ofSimplex_obj_iff _ _).1 z.2 : _)
  let F : ((fibre ((InfinityCat.fullSubcomplex (correspondenceFamily ω β p) P).ι ≫
        correspondenceFamily.proj ω β p) _ : SSet.{w})) ⟶
      tupleFibre ω β p ((nerve O).δ 0 e.1.1) :=
    Subcomplex.lift (Subfunctor.ι _ ≫ (InfinityCat.fullSubcomplex (correspondenceFamily ω β p) P).ι)
      (by rintro k _ ⟨z, rfl⟩; exact hfibre z)
  have key := isUniversalEdge_of_endTriangle hp e'.1 hts (congrArg Subtype.val h₂)
    (fun z h₀ h₁ hv => isCoCartesianEdge_app_of_invStruct (g.map F) ⟨I.map F⟩
      (x := (correspondenceFamily ω β p).δ 0 ⟨endChain e'.1.1, s, hts⟩)
      (congrArg Subtype.val hg) z h₀ h₁ hv) hu
  exact (congrArg (IsUniversalEdge ω β p) (congrArg Subtype.val h₁)).mp key

end LanglandsTheory

end
