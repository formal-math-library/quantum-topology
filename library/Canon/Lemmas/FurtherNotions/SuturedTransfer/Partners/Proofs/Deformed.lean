/-
Systems of orientations carried along a deformation of the complex structure of a based diagram.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.Diffeo.Proofs.LocalParameter
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Pushed

/-!
# Systems carried along a deformation

Along a deformation of the complex structure of an admissible based diagram the generators keep
their points.  At nearby parameters the systems are carried in both directions along the
identification of the surfaces, so they are carried between any two parameters.

## Main results

* `FurtherNotions.SuturedTransfer.eventually_carriesSystems`: near a parameter.
* `FurtherNotions.SuturedTransfer.carriesSystems_diagramAt`: between any two parameters.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily
open FarFloer.Based FarFloer.Based.Beltrami.Deformation FarFloer.Sutured

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {D₀ : BasedDiagram} {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : FloerAnalysis.Beltrami.Deformation D₀.Surface S')

/-- **Systems are carried near a parameter** of a deformation, in both directions. -/
theorem eventually_carriesSystems (hD : D₀.IsAdmissible) {S₀ : Set D₀.Generator}
    (hS : IsClassClosed S₀) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀,
      CarriesSystems (P := diagramAt F t₀) (Q := diagramAt F t) (F.identify t₀ t)
          (selectedAt F t₀ S₀) (selectedAt F t S₀) ∧
        CarriesSystems (P := diagramAt F t) (Q := diagramAt F t₀) (F.identify t₀ t).symm
          (selectedAt F t S₀) (selectedAt F t₀ S₀) := by
  obtain ⟨A₀⟩ := nonempty_analyticData D₀
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  obtain ⟨J₀, -, hJ₀, hreg⟩ :=
    (dataAt F A₀ t₀).toNearlySymmetricData.exists_generic_near_complexStructure
      ((dataAt F A₀ t₀).holdsForGenericPath_isHatRegular hp hp') univ_mem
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
    filter_upwards [FarFloer.Signs.eventually_isTamedPath_pullbackPath hF hWV hdiag h₀ hg hJ₀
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
    hbase h₀ hsm hJ₀ (Q := fun J => ∀ (o : TamedSystems (diagramAt F t₀))
      (x y : (diagramAt F t₀).Generator) φ, IsHatClass (diagramAt F t₀) x y φ →
      (unparametrizedModuli 𝓘(ℝ, Fin (diagramAt F t₀).d → ℂ) J
        (TR.lowerTorus (diagramAt F t₀)) (TR.upperTorus (diagramAt F t₀))
        x.1 y.1 φ).Finite →
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (diagramAt F t₀).d → ℂ) J
          (TR.lowerTorus (diagramAt F t₀)) (TR.upperTorus (diagramAt F t₀))
          x.1 y.1 φ, o.diskSign (x := x) (y := y) J φ O =
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin (diagramAt F t₀).d → ℂ) J₀
          (TR.lowerTorus (diagramAt F t₀)) (TR.upperTorus (diagramAt F t₀))
          x.1 y.1 φ, o.diskSign (x := x) (y := y) J₀ φ O)
    ((Filter.eventually_inf_principal.1 hsigns).mono fun q hq J hJ hJq => hq ⟨J, hJ, hJq⟩)
  filter_upwards [htame, hgen, Metric.ball_mem_nhds t₀ hε] with a ha ⟨hpaths, htori, hhom⟩ hab
  have hta := hτ a hab
  rw [← hta]
  set h := F.identify t₀ (τ a)
  set hh := Beltrami.Deformation.isOrientationPreservingOn_identify F t₀ (τ a)
  have hlow : ∀ s ∈ torus (range ∘ (diagramAt F t₀).lower), Φ a s = symmetricHomeomorph h s :=
    fun s hs => htori s (Or.inl hs)
  have hup : ∀ s ∈ torus (range ∘ (diagramAt F t₀).upper), Φ a s = symmetricHomeomorph h s :=
    fun s hs => htori s (Or.inr hs)
  obtain ⟨μ, hμ, hμg⟩ := exists_pushedSystems (D := diagramAt F t₀) (h := h) (hh := hh) hlow hup
    hhom (dataAt F A₀ (τ a)) ha
  obtain ⟨K, hK, hKreg, hKQ⟩ := hpaths (fun K => (diagramAt F (τ a)).IsHatRegular 4 K)
    ((dataAt F A₀ (τ a)).holdsForGenericPath_isHatRegular hp hp')
  refine carriesSystems_of_pushClass (D := diagramAt F t₀) (h := h) (hh := hh) hμ
    (Beltrami.Deformation.isAdmissible_diagramAt F hD t₀) (preimage_selectedAt F t₀ (τ a) S₀)
    (hS.image_pushGenerator _ _) (hS.image_pushGenerator _ _) (dataAt F A₀ t₀)
    (dataAt F A₀ (τ a)) hJ₀ hK hreg hKreg fun p => ?_
  have hfin : ∀ (x y : (diagramAt F t₀).Generator) φ, IsHatClass (diagramAt F t₀) x y φ →
      (unparametrizedModuli 𝓘(ℝ, Fin (diagramAt F t₀).d → ℂ) (pullbackPath (Φ a) K)
        (TR.lowerTorus (diagramAt F t₀))
        (TR.upperTorus (diagramAt F t₀)) x.1 y.1 φ).Finite := fun x y φ hφ => by
    have hφ' := isHatClass_iff_avoids.1
      (((diagramAt F t₀).isHatClass_pushClass_iff h hh x y φ).2 hφ)
    exact (diagramAt F t₀).finite_unparametrizedModuli_of_pushClass h hh hlow hup hhom
      (intertwines_pullbackPath (Φ a) K) x y φ
      ((dataAt F A₀ (τ a)).finite_unparametrizedModuli_of_isHatRegular
        hp hp' hK hKreg hφ'.1 hφ'.2)
  have hc := hμg p K hK (selectedAt F (τ a) S₀)
  rw [preimage_selectedAt F t₀ (τ a) S₀] at hc
  obtain ⟨c⟩ := hc
  have := (diagramAt F t₀).finite_generator
  refine (nonempty_signedHomology_addEquiv_of_counts p p (Equiv.refl ↥(selectedAt F t₀ S₀))
    fun x y => finsum_congr fun φ => ?_).map c.trans
  by_cases hφ : IsHatClass (diagramAt F t₀) x.1 y.1 φ
  · exact (if_pos hφ).trans ((hKQ p x.1 y.1 φ hφ (hfin x.1 y.1 φ hφ)).symm.trans (if_pos hφ).symm)
  · exact (if_neg hφ).trans (if_neg hφ).symm

/-- **Systems are carried between any two parameters** of a deformation. -/
theorem carriesSystems_diagramAt (hD : D₀.IsAdmissible) {S₀ : Set D₀.Generator}
    (hS : IsClassClosed S₀) (s t : ℝ) :
    CarriesSystems (P := diagramAt F s) (Q := diagramAt F t) (F.identify s t) (selectedAt F s S₀)
      (selectedAt F t S₀) := by
  let R : Set ℝ := {t | CarriesSystems (P := diagramAt F s) (Q := diagramAt F t) (F.identify s t)
    (selectedAt F s S₀) (selectedAt F t S₀)}
  have hR : R = univ := IsClopen.eq_univ
    ⟨⟨isOpen_iff_mem_nhds.2 fun a ha => (eventually_carriesSystems F hD hS a).mono fun b hb hR =>
      ha (hR.trans hb.2)⟩, isOpen_iff_mem_nhds.2 fun a ha =>
        (eventually_carriesSystems F hD hS a).mono fun b hb => ha.trans hb.1⟩
    ⟨s, carriesSystems_refl _⟩
  exact hR.ge (mem_univ t)

end FurtherNotions.SuturedTransfer

end
