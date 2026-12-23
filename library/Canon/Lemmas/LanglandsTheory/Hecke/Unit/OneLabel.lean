import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.SatakeDetection

/-!
# A colour that acts as the projection

In the automorphic family let every family of objects with a fixed colour have transports along
the Hecke map and along the projection with the same ends.  Then the values along the two maps
agree on all objects over the sources with that colour: objects with an equivalent colour move,
along the isofibration of colours, to objects with that very colour.

## Main results

* `LanglandsTheory.areNaturallyEquivalent_of_transports`: transports with the same ends.
* `LanglandsTheory.actsAsProjection_satakeFamily_of_transports`: the colour acts as the projection.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry LanglandsStatement
  LanglandsStatement.HeckeActionOperad ClassicalLanglands LanglandsSpectral

noncomputable section

namespace LanglandsTheory

section Transports

variable {D : Type (u + 1)} [Category.{0} D] {X T : SSet.{u + 1}} {p : X ⟶ nerve D}
  {s t : (nerve D) _⦋0⦌} {f f' : Edge s t}

/-- Transports with the same ends along two edges give equivalent values along them. -/
theorem areNaturallyEquivalent_of_transports (hp : IsCoCartesianFibration p)
    {F F' : (fibre p s : SSet.{u + 1}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F)
    (hF' : IsAssociatedFunctor p f' F') (j : T ⟶ fibre p s) {h g : T ⊗ Δ[1] ⟶ X}
    (hh : IsCoCartesianTransformation p f.edge h) (hg : IsCoCartesianTransformation p f'.edge g)
    (h₀ : ι₀ ≫ h = j ≫ (fibre p s).ι) (g₀ : ι₀ ≫ g = j ≫ (fibre p s).ι)
    (h₁ : ι₁ ≫ g = ι₁ ≫ h) : AreNaturallyEquivalent (j ≫ F) (j ≫ F') := by
  have hend : ι₁ ≫ h ≫ p = SSet.const t := by
    rw [hh.1, ι₁_snd_assoc, SSet.const_comp]
    refine congrArg SSet.const ?_
    exact (yonedaEquiv_symm_app_one _).trans f.tgt_eq
  have := hp.1
  have := InfinityCat.quasicategory_fibre p t
  let e : T ⟶ fibre p t := Subcomplex.lift (ι₁ ≫ h)
    (range_le_fibre p t _ ((Category.assoc _ _ _).trans hend))
  have he : e ≫ (fibre p t).ι = ι₁ ≫ h := Subcomplex.lift_ι _ _
  have hres : ∀ {φ : Edge s t} {G : (fibre p s : SSet.{u + 1}) ⟶ fibre p t}
      (_ : IsAssociatedFunctor p φ G) (m : T ⊗ Δ[1] ⟶ X)
      (_ : IsCoCartesianTransformation p φ.edge m) (_ : ι₀ ≫ m = j ≫ (fibre p s).ι)
      (_ : ι₁ ≫ m = e ≫ (fibre p t).ι), AreNaturallyEquivalent (j ≫ G) e := by
    intro φ G hG m hm m₀ m₁
    obtain ⟨n, ⟨hnp, hnc⟩, n₀, n₁⟩ := hG
    refine hp.areNaturallyEquivalent_transport φ (h := j ▷ Δ[1] ≫ n) (h' := m)
      ⟨by rw [Category.assoc, hnp, whiskerRight_snd_assoc], fun x => ?_⟩ hm ?_ ?_ m₁
    · rw [lift_whiskerRight_assoc, SSet.const_comp]
      exact hnc _
    · rw [ι₀_comp_assoc, n₀, m₀]
    · rw [ι₁_comp_assoc, n₁, Category.assoc]
  exact (hres hF h hh h₀ he.symm).trans (hres hF' g hg g₀ (h₁.trans he.symm)).symm

end Transports

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  (hχ : IsDetRatio χ) {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hG hL hA

/-- **A colour acts as the projection** over the sources when the families of automorphic objects
with its image as colour have transports along the Hecke map and the projection with the same
ends. -/
theorem actsAsProjection_satakeFamily_of_transports {n : ℕ}
    (v : (colourFibre (representationFamily.proj X BG) (heckeObject.{u + 1} n)) _⦋0⦌)
    (htrans : ∀ (T : SSet.{u + 1}) (i : T ⟶ (globalAutomorphicFamily χ hχ : SSet.{u + 1})),
      i ≫ globalAutomorphicFamily.proj χ hχ =
          SSet.const (nerveEquiv.symm (heckeObject.{u + 1} n)) →
        i ≫ globalAutomorphicFamily.keepColours χ hχ = SSet.const (S.app _ v.1) →
        ∃ h g : T ⊗ Δ[1] ⟶ (globalAutomorphicFamily χ hχ : SSet.{u + 1}),
          (h ≫ globalAutomorphicFamily.proj χ hχ =
              snd T Δ[1] ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (heckeMap.{u + 1} n)) ∧
            ι₀ ≫ h = i ∧ ∀ x : T _⦋0⦌, IsLocallyCoCartesianEdge
              (globalAutomorphicFamily.proj χ hχ)
              (h.app (op ⦋1⦌) (T.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)))) ∧
          (g ≫ globalAutomorphicFamily.proj χ hχ =
              snd T Δ[1] ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (projectionMap.{u + 1} n)) ∧
            ι₀ ≫ g = i ∧ ∀ x : T _⦋0⦌, IsLocallyCoCartesianEdge
              (globalAutomorphicFamily.proj χ hχ)
              (g.app (op ⦋1⦌) (T.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)))) ∧
          ι₁ ≫ g = ι₁ ≫ h) :
    ActsAsProjection (satakeFamily_colours_proj hχ hS) n v := by
  intro K g H' P' hH hP hg
  let hK := globalAutomorphicFamily.keepColours_proj χ hχ
  have := hA.1
  have := innerFibration_keepColours_of_leftFibrations χ hχ hG hL
  have hqB := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have hiso := isIsofibration_fibreMap_keepColours_of_leftFibrations χ hχ hG hL
  let s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm (heckeObject.{u + 1} n)
  let t : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} (n + 1))
  let c := fun z => fibreMap (p := satakeFamily.proj hχ S) (q := globalAutomorphicFamily.proj χ hχ)
    (pullback.fst (globalAutomorphicFamily.keepColours χ hχ) S) rfl z
  let Sv := fibreMap (p := representationFamily.proj X BG) (q := automorphicFamily.proj k H X)
    S hS.choose ((nerveMap algebraPart).app _ s)
  have hw : (c s ≫ colourMap hK s) = colourMap (satakeFamily_colours_proj hχ hS) s ≫ Sv :=
    (isPullback_colourMap hK hS.choose s).w
  have hg' : AreNaturallyEquivalent ((g ≫ c s) ≫ colourMap hK s)
      (SSet.const (Sv.app _ v)) := by
    rw [Category.assoc, hw, ← Category.assoc, ← SSet.const_comp]
    exact hg.comp_right Sv
  -- an equivalent family with that very colour
  obtain ⟨M, hM₀, hM₁, hMi⟩ := hg'
  obtain ⟨G, hG₀, hGM, hGi⟩ := (isIsofibration_colourMap hK hqB hiso s).exists_lift_transformation
    (g ≫ c s) M hM₀.symm hMi
  let j := ι₁ ≫ G
  have hj : AreNaturallyEquivalent (g ≫ c s) j := ⟨G, hG₀, rfl, hGi⟩
  have hjc : j ≫ colourMap hK s = SSet.const (Sv.app _ v) := by
    rw [Category.assoc, hGM, hM₁]
  obtain ⟨h, g', ⟨hh, hh₀, hhc⟩, ⟨hg, hg₀, hgc⟩, h₁⟩ := htrans K (j ≫ (fibre _ s).ι)
    (by rw [Category.assoc, fibre_ι_comp, SSet.comp_const])
    (by
      refine (Category.assoc _ _ _).trans ((j ≫= (colourMap_ι hK s).symm).trans ?_)
      rw [← Category.assoc, hjc, SSet.const_comp]
      rfl)
  have hcomp : ∀ (m : K ⊗ Δ[1] ⟶ (globalAutomorphicFamily χ hχ : SSet.{u + 1})) (x : K _⦋0⦌),
      SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ m) =
        m.app (op ⦋1⦌) (K.σ 0 x, stdSimplex.objEquiv.symm (𝟙 _)) := fun m x =>
    (SSet.yonedaEquiv_comp _ _).trans (congrArg (m.app _)
      (Prod.ext (const_app_one x (stdSimplex.objEquiv.symm (𝟙 _))) rfl))
  obtain ⟨HA, hHA⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hA
    (nerve.edgeMk (heckeMap.{u + 1} n))
  obtain ⟨PA, hPA⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hA
    (nerve.edgeMk (projectionMap.{u + 1} n))
  have key := areNaturallyEquivalent_of_transports hA hHA hPA j
    ⟨hh, fun x => (hcomp h x).symm ▸
      (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).2 (hhc x)⟩
    ⟨hg, fun x => (hcomp g' x).symm ▸
      (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).2 (hgc x)⟩ hh₀ hg₀ h₁
  -- back to the sources
  have hfst := isCoCartesianEdge_fst_colourPullback hK hS.choose hA hqB
    (isCoCartesianFibration_representationFamily X BG) (isLocallyCoCartesianEdge_keepColours χ hχ)
    (isLocallyCoCartesianEdge_map_representation hS) hiso
  have nH := (IsAssociatedFunctor.areNaturallyEquivalent_comp_fibreMap hA _
    (p := satakeFamily.proj hχ S) rfl hfst hH hHA).comp_left g
  have nP := (IsAssociatedFunctor.areNaturallyEquivalent_comp_fibreMap hA _
    (p := satakeFamily.proj hχ S) rfl hfst hP hPA).comp_left g
  have := InfinityCat.quasicategory_fibre (globalAutomorphicFamily.proj χ hχ) t
  have hmid : AreNaturallyEquivalent ((g ≫ c s) ≫ HA) ((g ≫ c s) ≫ PA) :=
    ((hj.comp_right HA).trans key).trans (hj.comp_right PA).symm
  have hend : AreNaturallyEquivalent ((g ≫ H') ≫ c t) ((g ≫ P') ≫ c t) := by
    simp only [Category.assoc] at hmid ⊢
    exact (nH.trans hmid).trans nP.symm
  have : IsIso (fibreMap (p := representationFamily.proj X BG)
      (q := automorphicFamily.proj k H X) S hS.choose ((nerveMap algebraPart).app _ t)) := by
    rw [show (nerveMap algebraPart).app _ t =
      nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} (n + 1)).points from
        ComposableArrows.ext₀ rfl]
    exact isIso_fibreMap_of_isEmpty_colours hS.choose rfl
  have : IsIso (c t) := (isPullback_colourMap hK hS.choose t).isIso_fst_of_isIso
  simpa using hend.comp_right (inv (c t))

end LanglandsTheory

end
