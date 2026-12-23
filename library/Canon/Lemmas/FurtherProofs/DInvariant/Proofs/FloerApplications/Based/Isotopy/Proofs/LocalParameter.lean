import Canon.Lemmas.FloerApplications.Based.Isotopy.Pairs
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedNearby
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.CONT.Proofs.LocalCounts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.CarriedSystems
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.Dual
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.Isotopy.Proofs.LocalSigns

/-!
# The hat groups near a parameter

Along a deformation of the complex structure of an admissible based diagram take a path `J₀` that
is regular at a parameter.  At nearby parameters every generic set holds a path whose pullback is
tamed, is near `J₀` and so has, for every system, the signed counts of `J₀` in the counted classes.
As systems are carried both ways, the diagrams at nearby parameters have the same hat groups
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Theorem 6.1).

## Main results

*
  `FurtherProofs.DInvariant.FarFloer.Based.Beltrami.Deformation.eventually_forall_generic_hatGroup_eq`:
  the paths.
* `FurtherProofs.DInvariant.FarFloer.Based.Beltrami.Deformation.eventually_hasSameHatGroups`: the
  groups.
-/

open scoped Manifold ContDiff Topology ENNReal

open Set Function Filter HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis.SymFamily

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based.Beltrami.Deformation

open _root_.FarFloer _root_.FarFloer.Based _root_.FarFloer.Based.Beltrami.Deformation

open FurtherProofs.DInvariant

open _root_.FloerAnalysis

open FloerAnalysis.Beltrami

open FloerAnalysis.Beltrami.Deformation

/-- A carried system with equal signed counts at two paths gives equal hat groups. -/
private theorem nonempty_hatGroup_equiv_of_carried {E E' : BasedDiagram} {B : Based.AnalyticData E}
    {B' : Based.AnalyticData E'} (o : Systems B) (o' : Systems B')
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d))}
    (õ : CoherentOrientation 𝒥 (torus (range ∘ E.lower)) (torus (range ∘ E.upper)))
    {J L : EndomorphismPath 𝓘(ℝ, Fin E.d → ℂ) (SymmetricProductSpace E.Surface E.d)}
    {K : EndomorphismPath 𝓘(ℝ, Fin E'.d → ℂ) (SymmetricProductSpace E'.Surface E'.d)}
    (he : Nonempty (hatGroup o' K ≃+ õ.signedHomology L (IsHatClass E) univ))
    (ho : ∀ (x y : E.Generator) φ O,
      õ.diskSign (x := x) (y := y) J φ O = o.diskSign (x := x) (y := y) J φ O)
    (hsum : ∀ (x y : E.Generator) φ, IsHatClass E x y φ →
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin E.d → ℂ) L (Based.TR.lowerTorus E) (Based.TR.upperTorus
          E)
          x.1 y.1 φ, õ.diskSign (x := x) (y := y) L φ O =
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin E.d → ℂ) J (Based.TR.lowerTorus E) (Based.TR.upperTorus
            E)
          x.1 y.1 φ, õ.diskSign (x := x) (y := y) J φ O) :
    Nonempty (hatGroup o' K ≃+ hatGroup o J) := by
  obtain ⟨e⟩ := he
  obtain ⟨e₀⟩ := BasedDiagram.nonempty_hatGroup_equiv_of_diskSign_eq o õ J ho
  classical
  obtain ⟨e₁⟩ : Nonempty (õ.signedHomology J (IsHatClass E) univ ≃+
      õ.signedHomology L (IsHatClass E) univ) := by
    refine Sutured.nonempty_cyclesModBoundaries_equiv (LinearEquiv.refl ℤ _) fun v => ?_
    refine LinearMap.congr_fun (congrArg (Finsupp.linearCombination ℤ) (funext fun x =>
      finsum_congr fun y => congrArg (Finsupp.single y) (finsum_congr fun φ => ?_))) v
    split_ifs with hφ
    · exact hsum x.1 y.1 φ hφ
    · rfl
  exact ⟨(e.trans e₁.symm).trans e₀.symm⟩

variable {D₀ : BasedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Deformation D₀.Surface S') (A₀ : Based.AnalyticData D₀) (t₀ : ℝ)

/-- **The paths.**  At parameters near `t₀` every system for either data has one of the other,
such that every generic set at the parameter holds a regular path with the group of the matched
system at a given regular path at `t₀`. -/
theorem eventually_forall_generic_hatGroup_eq (hD : D₀.IsAdmissible)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}
    (hJ₀ : (dataAt F A₀ t₀).IsPath J₀)
    (hreg : (Based.Beltrami.Deformation.diagramAt F t₀).IsHatRegular 4 J₀) :
    ∀ᶠ t in 𝓝 t₀,
      let Match := fun (o : Systems (dataAt F A₀ t₀))
          (o' : Systems (dataAt F A₀ t)) =>
        ∀ Good, (dataAt F A₀ t).HoldsForGenericPath Good →
          ∃ K, Good K ∧ Nonempty (hatGroup o' K ≃+ hatGroup o J₀)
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
      Orientation.IsTamedPath (torus (range ∘ (Based.Beltrami.Deformation.diagramAt F t₀).lower))
        (torus (range ∘ (Based.Beltrami.Deformation.diagramAt F t₀).upper))
        (pullbackPath (Φ a) K) := by
    filter_upwards [Signs.eventually_isTamedPath_pullbackPath hF hWV hdiag h₀ hg hJ₀
      (Based.Beltrami.Deformation.diagramAt F
          t₀).isCurveFamily_lower (Based.Beltrami.Deformation.diagramAt F t₀).isCurveFamily_upper
      (fun k => contMDiff_circle_angle ((Based.Beltrami.Deformation.diagramAt F
          t₀).lower_isSmoothEmbedding k))
      (fun k => contMDiff_circle_angle ((Based.Beltrami.Deformation.diagramAt F
          t₀).upper_isSmoothEmbedding k)) hVT]
      with a ha K hK
    refine ha K ?_
    have hV := image_eq_image_of_eqOn_compl (Φ a).bijective (Homeomorph.bijective _) hWV (hoff a)
    exact (hV.trans (nearDiagonal_dataAt_eq F A₀ t₀ (τ a)).symm).symm ▸ hK
  -- the counts near `J₀`
  have := Beltrami.Deformation.isCountablyGenerated_nearbyPullbacks F A₀ (Φ := Φ) hJ₀.1
  have hsigns := eventually_forall_finsum_diskSign_eq (dataAt F A₀ t₀) (J := Prod.snd)
    (l := Beltrami.Deformation.nearbyPullbacks F A₀ Φ J₀)
    (Based.Beltrami.Deformation.isAdmissible_diagramAt F hD t₀) hJ₀ hreg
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
        {L | Orientation.IsTamedPath (Based.TR.lowerTorus (Based.Beltrami.Deformation.diagramAt F
            t₀))
          (Based.TR.upperTorus (Based.Beltrami.Deformation.diagramAt F t₀)) L}
        (Based.TR.lowerTorus (Based.Beltrami.Deformation.diagramAt F t₀)) (Based.TR.upperTorus
            (Based.Beltrami.Deformation.diagramAt F t₀)))
      (x y : (Based.Beltrami.Deformation.diagramAt F
          t₀).Generator) φ, IsHatClass (Based.Beltrami.Deformation.diagramAt F t₀) x y φ →
      (unparametrizedModuli 𝓘(ℝ, Fin (Based.Beltrami.Deformation.diagramAt F t₀).d → ℂ) J
          (Based.TR.lowerTorus (Based.Beltrami.Deformation.diagramAt F t₀))
        (Based.TR.upperTorus (Based.Beltrami.Deformation.diagramAt F t₀))
        x.1 y.1 φ).Finite →
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (Based.Beltrami.Deformation.diagramAt F t₀).d → ℂ) J
          (Based.TR.lowerTorus (Based.Beltrami.Deformation.diagramAt F t₀)) (Based.TR.upperTorus
              (Based.Beltrami.Deformation.diagramAt F t₀))
          x.1 y.1 φ, o.diskSign (x := x) (y := y) J φ O =
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (Based.Beltrami.Deformation.diagramAt F t₀).d → ℂ) J₀
          (Based.TR.lowerTorus (Based.Beltrami.Deformation.diagramAt F t₀)) (Based.TR.upperTorus
              (Based.Beltrami.Deformation.diagramAt F t₀))
          x.1 y.1 φ, o.diskSign (x := x) (y := y) J₀ φ O)
    ((Filter.eventually_inf_principal.1 hsigns).mono fun q hq J hJ hJq => hq ⟨J, hJ, hJq⟩)
  filter_upwards [htame, hgen, Metric.ball_mem_nhds t₀ hε] with a ha ⟨hpaths, htori, hhom⟩ hab
  suffices key : let Match := fun (o : Systems (dataAt F A₀ t₀))
        (o' : Systems (dataAt F A₀ (τ a))) =>
      ∀ Good, (dataAt F A₀ (τ a)).HoldsForGenericPath Good →
        ∃ K, Good K ∧ Nonempty (hatGroup o' K ≃+ hatGroup o J₀)
      (∀ o, ∃ o', Match o o') ∧ ∀ o', ∃ o, Match o o' by
    rwa [hτ a hab] at key
  set h := F.identify t₀ (τ a)
  set hh := Beltrami.Deformation.isOrientationPreservingOn_identify F t₀ (τ a)
  have hlow : ∀ s ∈ torus (range ∘ (Based.Beltrami.Deformation.diagramAt F
      t₀).lower), Φ a s = symmetricHomeomorph h s :=
    fun s hs => htori s (Or.inl hs)
  have hup : ∀ s ∈ torus (range ∘ (Based.Beltrami.Deformation.diagramAt F
      t₀).upper), Φ a s = symmetricHomeomorph h s :=
    fun s hs => htori s (Or.inr hs)
  -- equal signed counts at a generic path
  have hequiv : ∀ (õ : CoherentOrientation
        {L | Orientation.IsTamedPath (torus (range ∘ (Based.Beltrami.Deformation.diagramAt F
            t₀).lower))
          (torus (range ∘ (Based.Beltrami.Deformation.diagramAt F t₀).upper)) L}
        (torus (range ∘ (Based.Beltrami.Deformation.diagramAt F t₀).lower)) (torus
            (range ∘ (Based.Beltrami.Deformation.diagramAt F t₀).upper)))
      (o' : Systems (dataAt F A₀ (τ a))),
      (∀ K, (dataAt F A₀ (τ a)).IsPath K →
        Nonempty (hatGroup o' K ≃+
          õ.signedHomology (pullbackPath (Φ a) K) (IsHatClass (Based.Beltrami.Deformation.diagramAt
              F t₀)) univ)) →
      ∀ o : Systems (dataAt F A₀ t₀), (∀ (x y : (Based.Beltrami.Deformation.diagramAt F
          t₀).Generator) φ O,
          õ.diskSign (x := x) (y := y) J₀ φ O = o.diskSign (x := x) (y := y) J₀ φ O) →
        ∀ Good, (dataAt F A₀ (τ a)).HoldsForGenericPath Good →
          ∃ K, Good K ∧ Nonempty (hatGroup o' K ≃+ hatGroup o J₀) := by
    intro õ o' hcarry o ho Good hGood
    obtain ⟨K, hK, ⟨hKG, hKreg⟩, hKQ⟩ :=
      hpaths (fun K => Good K ∧ (Based.Beltrami.Deformation.diagramAt F (τ a)).IsHatRegular 4 K)
        (NearlySymmetricData.HoldsForGenericPath.and
          hGood ((dataAt F A₀ (τ a)).holdsForGenericPath_isHatRegular hp hp'))
    have hfin : ∀ (x y : (Based.Beltrami.Deformation.diagramAt F
        t₀).Generator) φ, IsHatClass (Based.Beltrami.Deformation.diagramAt F t₀) x y φ →
        (unparametrizedModuli 𝓘(ℝ, Fin (Based.Beltrami.Deformation.diagramAt F t₀).d → ℂ)
            (pullbackPath (Φ a) K)
          (Based.TR.lowerTorus (Based.Beltrami.Deformation.diagramAt F t₀))
          (Based.TR.upperTorus (Based.Beltrami.Deformation.diagramAt F
              t₀)) x.1 y.1 φ).Finite := fun x y φ hφ => by
      have hφ' := isHatClass_iff_avoids.1
        (((Based.Beltrami.Deformation.diagramAt F t₀).isHatClass_pushClass_iff h hh x y φ).2 hφ)
      exact (Based.Beltrami.Deformation.diagramAt F
          t₀).finite_unparametrizedModuli_of_pushClass h hh hlow hup hhom
        (intertwines_pullbackPath (Φ a) K) x y φ
        ((dataAt F A₀ (τ a)).finite_unparametrizedModuli_of_isHatRegular
          hp hp' hK hKreg hφ'.1 hφ'.2)
    exact ⟨K, hKG, nonempty_hatGroup_equiv_of_carried o o' õ (hcarry K hK) ho
      fun x y φ hφ => hKQ õ x y φ hφ (hfin x y φ hφ)⟩
  refine ⟨fun o => ?_, fun o' => ?_⟩
  · obtain ⟨õ, hõ⟩ := exists_tamed_extension o
    obtain ⟨o', ho'⟩ := (Based.Beltrami.Deformation.diagramAt F
        t₀).exists_pushed_system h hh hlow hup hhom ha õ
    exact ⟨o', hequiv õ o' ho' o fun x y φ O => hõ J₀ hJ₀ x y φ O⟩
  · obtain ⟨õ, ho'⟩ := (Based.Beltrami.Deformation.diagramAt F
      t₀).exists_pulled_system h hh hlow hup hhom ha o'
    exact ⟨Signs.restrictPaths õ (paths_subset_tamed (dataAt F A₀ t₀)),
      hequiv õ o' ho' _ fun x y φ O => Signs.diskSign_eq_of_sign_eq
        (o := Signs.restrictPaths õ (paths_subset_tamed (dataAt F A₀ t₀))) hJ₀
        (paths_subset_tamed (dataAt F A₀ t₀) hJ₀) (fun _ _ _ _ => rfl) O⟩

/-- **The same hat groups near a parameter** of a deformation of an admissible diagram. -/
theorem eventually_hasSameHatGroups (hD : D₀.IsAdmissible) :
    ∀ᶠ t in 𝓝 t₀, HasSameHatGroups (Based.Beltrami.Deformation.diagramAt F t₀)
      (Based.Beltrami.Deformation.diagramAt F t) := by
  obtain ⟨A₀⟩ := nonempty_analyticData D₀
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  have hadm := Based.Beltrami.Deformation.isAdmissible_diagramAt F hD
  set A := Beltrami.Deformation.dataAt F A₀ t₀
  obtain ⟨J₀, -, hJ₀, hreg⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure
    (A.holdsForGenericPath_isHatRegular hp hp') univ_mem
  filter_upwards [Beltrami.Deformation.eventually_forall_generic_hatGroup_eq F A₀ t₀ hD hJ₀ hreg]
    with t ht
  set A' := Beltrami.Deformation.dataAt F A₀ t
  have key : ∀ (o : Systems A) (o' : Systems A'),
      (∀ Good, A'.HoldsForGenericPath Good →
        ∃ K, Good K ∧ Nonempty (hatGroup o' K ≃+ hatGroup o J₀)) →
      ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
        ∃ J K, Good J ∧ Good' K ∧ Nonempty (hatGroup o' K ≃+ hatGroup o J) := by
    intro o o' hm Good Good' hG hG'
    obtain ⟨J, -, hJ, hJG, hJr⟩ := A.toNearlySymmetricData.exists_generic_near_complexStructure
      (NearlySymmetricData.HoldsForGenericPath.and hG
        (A.holdsForGenericPath_isHatRegular hp hp')) univ_mem
    obtain ⟨K, hK, ⟨e⟩⟩ := hm Good' hG'
    obtain ⟨f⟩ := nonempty_hatGroup_equiv_of_isHatRegular (hadm t₀) hp hp' o hJ₀ hJ hreg hJr
    exact ⟨J, K, hJG, hK, ⟨e.trans f⟩⟩
  have hP := hasSameHatGroups_self (hadm t₀)
  have hQ := hasSameHatGroups_self (hadm t)
  refine ⟨hasHatPartners_of_pairs hP hQ A A' fun o' => ?_,
    hasHatPartners_of_pairs hQ hP A' A fun o => ?_⟩
  · obtain ⟨o, ho⟩ := ht.2 o'
    exact ⟨o, key o o' ho⟩
  · obtain ⟨o', ho⟩ := ht.1 o
    refine ⟨o', fun Good' Good hG' hG => ?_⟩
    obtain ⟨J, K, hJ, hK, ⟨e⟩⟩ := key o o' ho Good Good' hG hG'
    exact ⟨K, J, hK, hJ, ⟨e.symm⟩⟩

end FurtherProofs.DInvariant.FarFloer.Based.Beltrami.Deformation

end
