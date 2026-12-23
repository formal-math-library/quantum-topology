/-
Along a deformation of the complex structure the groups of selected generators are locally one.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.LocalParameter
import Canon.Lemmas.FloerTheory.SuturedRefined.Diffeo.Proofs.CarriedSystems
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.SamePaths
import Canon.Lemmas.FloerTheory.SuturedRefined.Split.Proofs.SelectedPartners

/-!
# Selected generators near a parameter

Along a deformation of the complex structure of an admissible based diagram the generators keep
their points, so a closed set of them is one at every parameter.  At nearby parameters systems are
carried with the groups of all sets, so the closed sets have selected partners.

## Main definitions

* `FarFloer.Sutured.selectedAt`: a set of generators at a parameter.

## Main results

* `FarFloer.Sutured.eventually_forall_generic_hatGroupOn_eq`: the paths.
* `FarFloer.Sutured.eventually_hasSelectedPartners`: the partners.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis.SymFamily
open FarFloer.Based FarFloer.Based.Beltrami.Deformation

noncomputable section

namespace FarFloer.Sutured

open FloerAnalysis
open FloerAnalysis.Beltrami
open FloerAnalysis.Beltrami.Deformation

/-- A set of generators at a parameter of a deformation: the tuples with the same points. -/
abbrev selectedAt {D₀ : BasedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
    [RiemannSurface S'] (F : Deformation D₀.Surface S') (t : ℝ) (S₀ : Set D₀.Generator) :
    Set (diagramAt F t).Generator :=
  D₀.pushGenerator (F.toBase t).symm (F.isOrientationPreservingOn_fromBase t) '' S₀

/-- The identification of two parameters keeps the selected sets. -/
theorem preimage_selectedAt {D₀ : BasedDiagram} {S' : Type*} [TopologicalSpace S']
    [ChartedSpace ℂ S'] [RiemannSurface S'] (F : Deformation D₀.Surface S') (s t : ℝ)
    (S₀ : Set D₀.Generator) :
    (diagramAt F s).pushGenerator (F.identify s t)
      (Beltrami.Deformation.isOrientationPreservingOn_identify F s t) ⁻¹' selectedAt F t S₀ =
      selectedAt F s S₀ := by
  ext z
  obtain ⟨x, rfl⟩ := (D₀.pushGenerator (F.toBase s).symm
    (F.isOrientationPreservingOn_fromBase s)).surjective z
  have e : (diagramAt F s).pushGenerator (F.identify s t)
      (Beltrami.Deformation.isOrientationPreservingOn_identify F s t)
        (D₀.pushGenerator (F.toBase s).symm (F.isOrientationPreservingOn_fromBase s) x) =
      D₀.pushGenerator (F.toBase t).symm (F.isOrientationPreservingOn_fromBase t) x :=
    Subtype.ext ((SymmetricProductSpace.map_map _ _ x.1).trans
      (SymmetricProductSpace.map_congr fun _ _ => rfl))
  exact ((iff_of_eq (congrArg (· ∈ selectedAt F t S₀) e)).trans
    (Equiv.injective _).mem_set_image).trans (Equiv.injective _).mem_set_image.symm

/-- A carried system with equal signed counts at two paths gives equal groups of selected
generators. -/
private theorem nonempty_hatGroupOn_equiv_of_carried {E E' : BasedDiagram} {B : AnalyticData E}
    {B' : AnalyticData E'} (o : Systems B) (o' : Systems B')
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d))}
    (õ : CoherentOrientation 𝒥 (torus (range ∘ E.lower)) (torus (range ∘ E.upper)))
    {J L : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d)}
    {K : EndomorphismPath 𝓘(ℝ, Fin E'.d → ℂ) (SymmetricProductSpace E'.Surface E'.d)}
    {G : Set E.Generator} {G' : Set E'.Generator}
    (he : Nonempty (hatGroupOn o' K G' ≃+ õ.signedHomology L (IsHatClass E) G))
    (ho : ∀ (x y : E.Generator) φ O,
      õ.diskSign (x := x) (y := y) J φ O = o.diskSign (x := x) (y := y) J φ O)
    (hsum : ∀ (x y : E.Generator) φ, IsHatClass E x y φ →
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin E.d → ℂ) L (Based.TR.lowerTorus E)
        (Based.TR.upperTorus E)
          x.1 y.1 φ, õ.diskSign (x := x) (y := y) L φ O =
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin E.d → ℂ) J (Based.TR.lowerTorus E)
          (Based.TR.upperTorus E)
          x.1 y.1 φ, õ.diskSign (x := x) (y := y) J φ O) :
    Nonempty (hatGroupOn o' K G' ≃+ hatGroupOn o J G) := by
  obtain ⟨e⟩ := he
  obtain ⟨e₀⟩ := nonempty_hatGroupOn_equiv_of_diskSign_eq o õ J G ho
  classical
  have : Finite E.Generator := E.finite_generator
  obtain ⟨e₁⟩ : Nonempty (õ.signedHomology J (IsHatClass E) G ≃+
      õ.signedHomology L (IsHatClass E) G) := by
    refine nonempty_signedHomology_addEquiv_of_counts õ õ (Equiv.refl _) fun x y =>
      finsum_congr fun φ => ?_
    simp only [Equiv.refl_apply]
    by_cases hφ : IsHatClass E x.1 y.1 φ
    · exact (if_pos hφ).trans ((hsum x.1 y.1 φ hφ).trans (if_pos hφ).symm)
    · exact (if_neg hφ).trans (if_neg hφ).symm
  exact ⟨(e.trans e₁.symm).trans e₀.symm⟩

variable {D₀ : BasedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Deformation D₀.Surface S') (A₀ : AnalyticData D₀) (t₀ : ℝ)

/-- **The paths.**  At parameters near `t₀` every system for either data has one of the other,
such that every generic set at the parameter holds a regular path with the group of the matched
system at a given regular path at `t₀`. -/
theorem eventually_forall_generic_hatGroupOn_eq (hD : D₀.IsAdmissible)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}
    (hJ₀ : (dataAt F A₀ t₀).IsPath J₀)
    (hreg : (diagramAt F t₀).IsHatRegular 4 J₀) :
    ∀ᶠ t in 𝓝 t₀,
      let Match := fun (o : Systems (dataAt F A₀ t₀))
          (o' : Systems (dataAt F A₀ t)) =>
        ∀ (S₀ : Set D₀.Generator), ∀ Good, (dataAt F A₀ t).HoldsForGenericPath Good →
          ∃ K, Good K ∧
            Nonempty (hatGroupOn o' K (selectedAt F t S₀) ≃+ hatGroupOn o J₀ (selectedAt F t₀ S₀))
      (∀ o, ∃ o', Match o o') ∧ ∀ o', ∃ o, Match o o' := by
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  obtain ⟨ε, τ, W, Φ, hε, -, hτ, hW, hWV, hid, hcont, hbase, hmk, h₀, hsm⟩ :=
    F.exists_product_family (d := D₀.d) t₀ (dataAt F A₀ t₀).isOpen_nearDiagonal
      (dataAt F A₀ t₀).diagonal_subset
  have hτ₀ : τ t₀ = t₀ := hτ t₀ (Metric.mem_ball_self hε)
  have hF := Beltrami.Deformation.isTrivialisedFamily F A₀ Φ hW hτ₀ hid hbase hmk hsm
  have hoff : ∀ a, EqOn (Φ a) (symmetricHomeomorph (F.identify t₀ (τ a))) Wᶜ :=
    Beltrami.Deformation.eqOn_compl_support F hid
  obtain ⟨B₀, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := (dataAt F A₀ t₀).exists_isNearlySymmetric
  -- the pullbacks are tamed
  have htame : ∀ᶠ a in 𝓝 t₀, ∀ K, (dataAt F A₀ (τ a)).IsPath K →
      Orientation.IsTamedPath (torus (range ∘ (diagramAt F t₀).lower))
        (torus (range ∘ (diagramAt F t₀).upper))
        (pullbackPath (Φ a) K) := by
    filter_upwards [Signs.eventually_isTamedPath_pullbackPath hF hWV hdiag h₀ hg hJ₀
      (diagramAt F t₀).isCurveFamily_lower (diagramAt F t₀).isCurveFamily_upper
      (fun k => contMDiff_circle_angle ((diagramAt F t₀).lower_isSmoothEmbedding k))
      (fun k => contMDiff_circle_angle ((diagramAt F t₀).upper_isSmoothEmbedding k)) hVT]
      with a ha K hK
    refine ha K ?_
    have hV := image_eq_image_of_eqOn_compl (Φ a).bijective (Homeomorph.bijective _) hWV (hoff a)
    exact (hV.trans (nearDiagonal_dataAt_eq F A₀ t₀ (τ a)).symm).symm ▸ hK
  -- the counts near `J₀`
  have := Beltrami.Deformation.isCountablyGenerated_nearbyPullbacks F A₀ (Φ := Φ) hJ₀.1
  have hsigns := eventually_forall_finsum_diskSign_eq (dataAt F A₀ t₀) (J := Prod.snd)
    (l := Beltrami.Deformation.nearbyPullbacks F A₀ Φ J₀)
    (Beltrami.Deformation.isAdmissible_diagramAt F hD t₀) hJ₀ hreg
    (by
      filter_upwards [(Beltrami.Deformation.tendsto_fst_nearbyPullbacks F A₀).eventually htame,
        Beltrami.Deformation.eventually_exists_isPath_nearbyPullbacks F A₀] with q hq ⟨K, hK, hKq⟩
      exact hKq ▸ hq K hK)
    (Beltrami.Deformation.tendsto_snd_nearbyPullbacks F A₀)
    (Beltrami.Deformation.eventually_isSmooth_nearbyPullbacks F A₀ hWV hid)
    (Beltrami.Deformation.eventually_forall_ncard_eq_nearbyPullbacks F A₀ hWV hid hF hJ₀ hp hp' hD
      hreg)
  have hgen := Beltrami.Deformation.eventually_forall_generic_pullback F A₀ hW hWV hτ₀ hid hcont
    hbase h₀ hsm hJ₀ (Q := fun J => ∀ (o : CoherentOrientation
        {L | Orientation.IsTamedPath (Based.TR.lowerTorus (diagramAt F t₀))
          (Based.TR.upperTorus (diagramAt F t₀)) L}
        (Based.TR.lowerTorus (diagramAt F t₀)) (Based.TR.upperTorus (diagramAt F t₀)))
      (x y : (diagramAt F t₀).Generator) φ, IsHatClass (diagramAt F t₀) x y φ →
      (unparametrizedModuli 𝓘(ℝ, Fin (diagramAt F t₀).d → ℂ) J
        (Based.TR.lowerTorus (diagramAt F t₀))
        (Based.TR.upperTorus (diagramAt F t₀))
        x.1 y.1 φ).Finite →
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (diagramAt F t₀).d → ℂ) J
          (Based.TR.lowerTorus (diagramAt F t₀)) (Based.TR.upperTorus (diagramAt F t₀))
          x.1 y.1 φ, o.diskSign (x := x) (y := y) J φ O =
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (diagramAt F t₀).d → ℂ) J₀
          (Based.TR.lowerTorus (diagramAt F t₀)) (Based.TR.upperTorus (diagramAt F t₀))
          x.1 y.1 φ, o.diskSign (x := x) (y := y) J₀ φ O)
    ((Filter.eventually_inf_principal.1 hsigns).mono fun q hq J hJ hJq => hq ⟨J, hJ, hJq⟩)
  filter_upwards [htame, hgen, Metric.ball_mem_nhds t₀ hε] with a ha ⟨hpaths, htori, hhom⟩ hab
  suffices key : let Match := fun (o : Systems (dataAt F A₀ t₀))
        (o' : Systems (dataAt F A₀ (τ a))) =>
      ∀ (S₀ : Set D₀.Generator), ∀ Good, (dataAt F A₀ (τ a)).HoldsForGenericPath Good →
        ∃ K, Good K ∧ Nonempty (hatGroupOn o' K (selectedAt F (τ a) S₀) ≃+
          hatGroupOn o J₀ (selectedAt F t₀ S₀))
      (∀ o, ∃ o', Match o o') ∧ ∀ o', ∃ o, Match o o' by
    rwa [hτ a hab] at key
  set h := F.identify t₀ (τ a)
  set hh := Beltrami.Deformation.isOrientationPreservingOn_identify F t₀ (τ a)
  have hlow : ∀ s ∈ torus (range ∘ (diagramAt F t₀).lower), Φ a s = symmetricHomeomorph h s :=
    fun s hs => htori s (Or.inl hs)
  have hup : ∀ s ∈ torus (range ∘ (diagramAt F t₀).upper), Φ a s = symmetricHomeomorph h s :=
    fun s hs => htori s (Or.inr hs)
  -- equal signed counts at a generic path
  have hequiv : ∀ (õ : CoherentOrientation
        {L | Orientation.IsTamedPath (torus (range ∘ (diagramAt F t₀).lower))
          (torus (range ∘ (diagramAt F t₀).upper)) L}
        (torus (range ∘ (diagramAt F t₀).lower)) (torus (range ∘ (diagramAt F t₀).upper)))
      (o' : Systems (dataAt F A₀ (τ a))),
      (∀ K, (dataAt F A₀ (τ a)).IsPath K →
        ∀ G : Set (diagramAt F (τ a)).Generator, Nonempty (hatGroupOn o' K G ≃+
          õ.signedHomology (pullbackPath (Φ a) K) (IsHatClass (diagramAt F t₀))
            ((diagramAt F t₀).pushGenerator h hh ⁻¹' G))) →
      ∀ o : Systems (dataAt F A₀ t₀), (∀ (x y : (diagramAt F t₀).Generator) φ O,
          õ.diskSign (x := x) (y := y) J₀ φ O = o.diskSign (x := x) (y := y) J₀ φ O) →
        ∀ (S₀ : Set D₀.Generator), ∀ Good, (dataAt F A₀ (τ a)).HoldsForGenericPath Good →
          ∃ K, Good K ∧ Nonempty (hatGroupOn o' K (selectedAt F (τ a) S₀) ≃+
            hatGroupOn o J₀ (selectedAt F t₀ S₀)) := by
    intro õ o' hcarry o ho S₀ Good hGood
    obtain ⟨K, hK, ⟨hKG, hKreg⟩, hKQ⟩ :=
      hpaths (fun K => Good K ∧ (diagramAt F (τ a)).IsHatRegular 4 K)
        (NearlySymmetricData.HoldsForGenericPath.and
          hGood ((dataAt F A₀ (τ a)).holdsForGenericPath_isHatRegular hp hp'))
    have hfin : ∀ (x y : (diagramAt F t₀).Generator) φ, IsHatClass (diagramAt F t₀) x y φ →
        (unparametrizedModuli 𝓘(ℝ, Fin (diagramAt F t₀).d → ℂ) (pullbackPath (Φ a) K)
          (Based.TR.lowerTorus (diagramAt F t₀))
          (Based.TR.upperTorus (diagramAt F t₀)) x.1 y.1 φ).Finite := fun x y φ hφ => by
      have hφ' := isHatClass_iff_avoids.1
        (((diagramAt F t₀).isHatClass_pushClass_iff h hh x y φ).2 hφ)
      exact (diagramAt F t₀).finite_unparametrizedModuli_of_pushClass h hh hlow hup hhom
        (intertwines_pullbackPath (Φ a) K) x y φ
        ((dataAt F A₀ (τ a)).finite_unparametrizedModuli_of_isHatRegular
          hp hp' hK hKreg hφ'.1 hφ'.2)
    have hc : Nonempty (hatGroupOn o' K (selectedAt F (τ a) S₀) ≃+
        õ.signedHomology (pullbackPath (Φ a) K) (IsHatClass (diagramAt F t₀))
          (selectedAt F t₀ S₀)) :=
      (congrArg (fun G => Nonempty (hatGroupOn o' K (selectedAt F (τ a) S₀) ≃+
        õ.signedHomology (pullbackPath (Φ a) K) (IsHatClass (diagramAt F t₀)) G))
          (preimage_selectedAt F t₀ (τ a) S₀)).mp (hcarry K hK (selectedAt F (τ a) S₀))
    exact ⟨K, hKG, nonempty_hatGroupOn_equiv_of_carried o o' õ hc ho
      fun x y φ hφ => hKQ õ x y φ hφ (hfin x y φ hφ)⟩
  refine ⟨fun o => ?_, fun o' => ?_⟩
  · obtain ⟨õ, hõ⟩ := exists_tamed_extension o
    obtain ⟨o', ho'⟩ := exists_pushed_system_on (diagramAt F t₀) h hh hlow hup hhom ha õ
    exact ⟨o', hequiv õ o' ho' o fun x y φ O => hõ J₀ hJ₀ x y φ O⟩
  · obtain ⟨õ, ho'⟩ := exists_pulled_system_on (diagramAt F t₀) h hh hlow hup hhom ha o'
    exact ⟨Signs.restrictPaths õ (paths_subset_tamed (dataAt F A₀ t₀)),
      hequiv õ o' ho' _ fun x y φ O => Signs.diskSign_eq_of_sign_eq
        (o := Signs.restrictPaths õ (paths_subset_tamed (dataAt F A₀ t₀))) hJ₀
        (paths_subset_tamed (dataAt F A₀ t₀) hJ₀) (fun _ _ _ _ => rfl) O⟩

/-- Image sets of closed sets are closed. -/
theorem IsClassClosed.image_pushGenerator {D : BasedDiagram} {T : Type} [TopologicalSpace T]
    [ChartedSpace ℂ T] [RiemannSurface T] [Nonempty T]
    (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T) (hh : IsOrientationPreservingOn h univ)
    {S : Set D.Generator} (hS : IsClassClosed S) :
    IsClassClosed (D.pushGenerator h hh '' S) := fun u v φ hφ => by
  obtain ⟨x, rfl⟩ := (D.pushGenerator h hh).surjective u
  obtain ⟨y, rfl⟩ := (D.pushGenerator h hh).surjective v
  obtain ⟨ψ, rfl⟩ := (D.pushClass h hh x.1 y.1).surjective φ
  simpa only [(Equiv.injective _).mem_set_image] using
    hS x y ψ ((D.isHatClass_pushClass_iff h hh x y ψ).1 hφ)

/-- **Selected partners near a parameter** of a deformation of an admissible diagram. -/
theorem eventually_hasSelectedPartners (hD : D₀.IsAdmissible) {S₀ : Set D₀.Generator}
    (hS : IsClassClosed S₀) :
    ∀ᶠ t in 𝓝 t₀,
      HasSelectedPartners (diagramAt F t₀) (diagramAt F t) (selectedAt F t₀ S₀)
          (selectedAt F t S₀) ∧
        HasSelectedPartners (diagramAt F t) (diagramAt F t₀) (selectedAt F t S₀)
          (selectedAt F t₀ S₀) := by
  obtain ⟨A₀⟩ := nonempty_analyticData D₀
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  have hadm := Beltrami.Deformation.isAdmissible_diagramAt F hD
  set A := Beltrami.Deformation.dataAt F A₀ t₀
  obtain ⟨J₀, -, hJ₀, hreg⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure
    (A.holdsForGenericPath_isHatRegular hp hp') univ_mem
  filter_upwards [eventually_forall_generic_hatGroupOn_eq F A₀ t₀ hD hJ₀ hreg] with t ht
  set A' := Beltrami.Deformation.dataAt F A₀ t
  have hcl : ∀ s, IsClassClosed (selectedAt F s S₀) := fun s =>
    hS.image_pushGenerator _ _
  obtain ⟨K₀, -, hK₀, hK₀r⟩ := A'.toNearlySymmetricData.exists_generic_near_complexStructure
    (A'.holdsForGenericPath_isHatRegular hp hp') univ_mem
  have key : ∀ (o : Systems A) (o' : Systems A'),
      (∀ S : Set D₀.Generator, ∀ Good, A'.HoldsForGenericPath Good →
        ∃ K, Good K ∧
          Nonempty (hatGroupOn o' K (selectedAt F t S) ≃+ hatGroupOn o J₀ (selectedAt F t₀ S))) →
      Nonempty (hatGroupOn o' K₀ (selectedAt F t S₀) ≃+
        hatGroupOn o J₀ (selectedAt F t₀ S₀)) := fun o o' hm => by
    obtain ⟨K, ⟨hKr, hK⟩, ⟨e⟩⟩ := hm S₀ _ (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A'.holdsForGenericPath_isHatRegular hp hp'))
    obtain ⟨õ, hõ⟩ := exists_tamed_extension o'
    obtain ⟨f⟩ := nonempty_hatGroupOn_equiv_of_extension (hadm t) hp hp' o' o' õ hK₀ hK hK₀r hKr
      (hõ K₀ hK₀) (hõ K hK) (hcl t)
    exact ⟨f.trans e⟩
  exact ⟨hasSelectedPartners_of_regular_pair (hadm t₀) (hadm t) hp hp' hJ₀ hK₀ hreg hK₀r (hcl t₀)
      (hcl t) fun o' => let ⟨o, ho⟩ := ht.2 o'; ⟨o, key o o' ho⟩,
    hasSelectedPartners_of_regular_pair (hadm t) (hadm t₀) hp hp' hK₀ hJ₀ hK₀r hreg (hcl t)
      (hcl t₀) fun o => let ⟨o', ho⟩ := ht.1 o; ⟨o', (key o o' ho).map AddEquiv.symm⟩⟩

end FarFloer.Sutured

end
