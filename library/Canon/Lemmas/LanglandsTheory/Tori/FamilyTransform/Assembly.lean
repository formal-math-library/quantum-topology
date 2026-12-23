import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.IntoSource
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.Middle
import Canon.Lemmas.LanglandsSpectral.TORI.RelativeRightAdjoint

/-!
# The kernel transform into a part of a family and its sources

Let `A` be a part of the family on the second space.  Pullback from `A` to the middle family has,
when it has on the fibres right adjoints that keep a structure `Kb` such as the scalars, a right
adjoint relative to the operators and to that structure.  After pulling back and tensoring with a
kernel it is the transform into `A`; if this keeps the structure and, after a map of colours, the
colours up to equivalence, it lifts to a strict map into the family over the sources.  The lift
keeps coCartesian edges where the transform does.

See more: Ben-Zvi–Francis–Nadler, *Integral transforms and Drinfeld centers*, Section 4; Lurie,
*Higher algebra*, Proposition 7.3.2.6.

## Main results

* `LanglandsTheory.FamilyTransform.exists_middleAdjoint`: the relative right adjoint.
* `LanglandsTheory.FamilyTransform.exists_transform_into_source`: the map into the sources.
* `LanglandsTheory.FamilyTransform.isCoCartesianEdge_app_of_areNaturallyEquivalentOver`.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsTheory.FamilyTransform

/-- Of two maps that are naturally equivalent over the base, the second keeps a coCartesian edge
if the first does. -/
theorem isCoCartesianEdge_app_of_areNaturallyEquivalentOver {C D S : SSet.{w}} {q : D ⟶ S}
    [Quasicategory S] [InnerFibration q] {F G : C ⟶ D} (h : AreNaturallyEquivalentOver q F G)
    (e : C _⦋1⦌) (he : IsCoCartesianEdge q (F.app _ e)) : IsCoCartesianEdge q (G.app _ e) := by
  obtain ⟨t, t₀, t₁, -, ht⟩ := h.exists_invertibleTransformation
  have : Quasicategory D := quasicategory_of_innerFibration q
  rw [← t₁]
  exact isCoCartesianEdge_app_end ‹InnerFibration q› t e (by rw [t₀]; exact he) fun k =>
    isCoCartesianEdge_of_isInvertibleEdge ‹InnerFibration q› (Edge.mk' _)
      ((isInvertibleEdge_iff_edge _).1 (ht k))

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' Kb : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) (ω' : W' ⟶ nerve (Operation π)) (β' : W' ⟶ B)
  {p : E ⟶ B ⊗ NFin.{w}} (A : (correspondenceFamily ω' β' p).Subcomplex)

/-- Pullback from the part to the middle family. -/
abbrev fromPart : (A : SSet.{w}) ⟶
    correspondenceFamily (middleOperation ω β ω' β') (middleBase ω β ω' β') p :=
  A.ι ≫ fromSecond ω β ω' β' p

/-- **The relative right adjoint of pullback to the middle family**, from those on the fibres. -/
theorem exists_middleAdjoint [Quasicategory Kb] {ρ : Kb ⟶ nerve O}
    {r : correspondenceFamily (middleOperation ω β ω' β') (middleBase ω β ω' β') p ⟶ Kb}
    [InnerFibration r] (hr : r ≫ ρ = correspondenceFamily.proj _ _ p)
    (hm : InfinityCat.IsIsofibration (fromPart ω β ω' β' A ≫ r))
    (hA : IsCoCartesianFibration (A.ι ≫ correspondenceFamily.proj ω' β' p))
    (hmid : IsCoCartesianFibration
      (correspondenceFamily.proj (middleOperation ω β ω' β') (middleBase ω β ω' β') p))
    (hF : ∀ e, IsCoCartesianEdge (A.ι ≫ correspondenceFamily.proj ω' β' p) e →
      IsCoCartesianEdge (correspondenceFamily.proj _ _ p) ((fromPart ω β ω' β' A).app _ e))
    (hFq : fromPart ω β ω' β' A ≫ correspondenceFamily.proj _ _ p =
      A.ι ≫ correspondenceFamily.proj ω' β' p)
    (hfib : ∀ s, ∃ (_ : Quasicategory
        (fibre (A.ι ≫ correspondenceFamily.proj ω' β' p) s : SSet.{w}))
      (_ : Quasicategory (fibre
        (correspondenceFamily.proj (middleOperation ω β ω' β') (middleBase ω β ω' β') p) s :
          SSet.{w}))
      (G : (⟨(fibre (correspondenceFamily.proj (middleOperation ω β ω' β')
          (middleBase ω β ω' β') p) s : SSet.{w}), inferInstance⟩ : SSet.QCat.{w}) ⟶
        ⟨(fibre (A.ι ≫ correspondenceFamily.proj ω' β' p) s : SSet.{w}), inferInstance⟩)
      (adj : InfinityCat.Adjunction
        (ObjectProperty.homMk (fibreMap (fromPart ω β ω' β' A) hFq s)) G),
      ∀ y, IsInvertibleEdge
        (((MapEdge.component adj.counit adj.ι₀_counit adj.ι₁_counit y).map (fibre _ _).ι).map r)) :
    ∃ G : correspondenceFamily (middleOperation ω β ω' β') (middleBase ω β ω' β') p ⟶
        (A : SSet.{w}),
      G ≫ fromPart ω β ω' β' A ≫ r = r ∧
        G ≫ A.ι ≫ correspondenceFamily.proj ω' β' p = correspondenceFamily.proj _ _ p ∧
        ∀ {C : SSet.{w}}
          (T : C ⟶ correspondenceFamily (middleOperation ω β ω' β') (middleBase ω β ω' β') p),
          LanglandsStatement.IsRightAdjointOn (fromPart ω β ω' β' A) T (T ≫ G) := by
  have := hA.1
  have := hmid.1
  have hMq : Quasicategory (A : SSet.{w}) :=
    quasicategory_of_innerFibration (A.ι ≫ correspondenceFamily.proj ω' β' p)
  have hNq : Quasicategory
      (correspondenceFamily (middleOperation ω β ω' β') (middleBase ω β ω' β') p) :=
    quasicategory_of_innerFibration (correspondenceFamily.proj _ _ p)
  let M : SSet.QCat.{w} := ⟨(A : SSet.{w}), hMq⟩
  let N : SSet.QCat.{w} :=
    ⟨correspondenceFamily (middleOperation ω β ω' β') (middleBase ω β ω' β') p, hNq⟩
  let F : M ⟶ N := ObjectProperty.homMk (fromPart ω β ω' β' A)
  obtain ⟨G, -, h₁, h₂, h₃⟩ := LanglandsSpectral.exists_rightAdjointOn_of_fibres
    F hr hFq hm hA hmid hF hfib
  exact ⟨G.hom, h₁, h₂, h₃⟩

variable [Quasicategory B] (τ : PointwiseTensor p) (hp : IsCoCartesianFibration p)
  (K : nerve O ⟶ correspondenceFamily (middleOperation ω β ω' β') (middleBase ω β ω' β') p)
  (hK : K ≫ correspondenceFamily.proj _ _ p = 𝟙 (nerve O))
  (G : correspondenceFamily (middleOperation ω β ω' β') (middleBase ω β ω' β') p ⟶ (A : SSet.{w}))

variable {Q R T : SSet.{w}} {qQ : Q ⟶ T} [InnerFibration qQ] [Quasicategory Q]
  [Quasicategory (A : SSet.{w})] {ρ : Kb ⟶ nerve O}
  {r : correspondenceFamily (middleOperation ω β ω' β') (middleBase ω β ω' β') p ⟶ Kb}
  {m : nerve O ⟶ T} {colours : (A : SSet.{w}) ⟶ Q}

/-- **The transform as a map into the sources of a map of colours**, strict on colours and on the
structure, when the kernel keeps the structure and the transform the colours up to equivalence;
it keeps the coCartesian edges that the transform and the colours keep. -/
theorem exists_transform_into_source [InnerFibration (A.ι ≫ correspondenceFamily.proj ω' β' p)]
    (hρ : (fromPart ω β ω' β' A ≫ r) ≫ ρ = A.ι ≫ correspondenceFamily.proj ω' β' p)
    (hGr : G ≫ fromPart ω β ω' β' A ≫ r = r)
    (hGq : G ≫ A.ι ≫ correspondenceFamily.proj ω' β' p = correspondenceFamily.proj _ _ p)
    (hm : InfinityCat.IsIsofibration (fromPart ω β ω' β' A ≫ r))
    (hcq : (fromPart ω β ω' β' A ≫ r) ≫ ρ ≫ m = colours ≫ qQ)
    (hj : InfinityCat.IsIsofibration
      (pullback.lift (fromPart ω β ω' β' A ≫ r) colours hcq :
        (A : SSet.{w}) ⟶ Limits.pullback (ρ ≫ m) qQ))
    {scalarsB : correspondenceFamily ω β p ⟶ Kb}
    (hscal : AreNaturallyEquivalentOver ρ (fromFirst ω β ω' β' p ≫
      tensorSection (middleOperation ω β ω' β') (middleBase ω β ω' β') τ hp K hK ≫ r) scalarsB)
    {S₀ : R ⟶ Q} {coloursB : correspondenceFamily ω β p ⟶ R}
    (hcol : AreNaturallyEquivalentOver qQ
      ((fromFirst ω β ω' β' p ≫
        tensorSection (middleOperation ω β ω' β') (middleBase ω β ω' β') τ hp K hK ≫ G) ≫ colours)
      (coloursB ≫ S₀)) :
    ∃ Ψ : correspondenceFamily ω β p ⟶ Limits.pullback colours S₀,
      Ψ ≫ pullback.snd colours S₀ = coloursB ∧
      Ψ ≫ pullback.fst colours S₀ ≫ fromPart ω β ω' β' A ≫ r = scalarsB ∧
      Ψ ≫ pullback.fst colours S₀ ≫ A.ι ≫ correspondenceFamily.proj ω' β' p =
        correspondenceFamily.proj ω β p ∧
      AreNaturallyEquivalentOver (A.ι ≫ correspondenceFamily.proj ω' β' p)
        (fromFirst ω β ω' β' p ≫
          tensorSection (middleOperation ω β ω' β') (middleBase ω β ω' β') τ hp K hK ≫ G)
        (Ψ ≫ pullback.fst colours S₀) := by
  have hg : AreNaturallyEquivalentOver ρ
      ((fromFirst ω β ω' β' p ≫
        tensorSection (middleOperation ω β ω' β') (middleBase ω β ω' β') τ hp K hK ≫ G) ≫
          fromPart ω β ω' β' A ≫ r) scalarsB := by
    have hGr' : G ≫ A.ι ≫ fromSecond ω β ω' β' p ≫ r = r := by
      simpa only [Category.assoc] using hGr
    simpa only [Category.assoc, hGr'] using hscal
  obtain ⟨Ψ, h₁, h₂, h₃, h₄⟩ := exists_map_into_source hρ hcq hm hj hg hcol
  refine ⟨Ψ, h₁, h₂, h₃.trans ?_, h₄⟩
  rw [Category.assoc, Category.assoc, hGq, tensorSection_proj, fromFirst_proj]

end LanglandsTheory.FamilyTransform
