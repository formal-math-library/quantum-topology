/-
The discs at the image of a point seen beside their partners.
-/
import Canon.Lemmas.Kleinian.Gluing.SetupPlaneCoefficient
import Canon.Lemmas.Kleinian.Gluing.SetupShort

/-!
# The discs at the image seen beside their partners

At a point of the product of the spaces the plane picture of the glued representatives, read at
the chosen representative of the image, is a `StepPlane`: the chart keeps the coordinates of the
disc at the image, the tile is that of the disc, and the loss against the coefficient is at most
the loss of the operator.

## Main results

* `Kleinian.Gluing.isTiling_comp_mulEquiv`: a tiling indexed by an isomorphic group.
* `Kleinian.Gluing.Setup.exists_stepPlane`: the structure, from a bound on the areas of the tiles.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open Kleinian.Deformation Kleinian.PoincareSeries Kleinian.Teichmueller Kleinian.Skinning
  Kleinian.QuadraticDifferential
open scoped ENNReal UpperHalfPlane MatrixGroups OnePoint ComplexConjugate

noncomputable section

namespace Kleinian.Gluing

/-- A tiling indexed by an isomorphic group. -/
theorem isTiling_comp_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G' ≃* G)
    {T : G → ℂ → ℂ} {U F : Set ℂ} (h : IsTiling T U F) : IsTiling (fun a => T (e a)) U F :=
  ⟨h.isOpen, h.measurableSet, h.subset, fun _ => h.differentiableOn _, fun _ => h.mapsTo _,
    fun z hz => by simp [h.map_one z hz], fun a b z hz => by simp [h.map_mul _ _ z hz],
    h.cover.trans (iUnion_subset fun a => subset_iUnion_of_subset (e.symm a)
      (by rw [e.apply_symm_apply])).eventuallyLE,
    fun a b hne => h.aedisjoint (e.injective.ne hne), fun c hc => by
      obtain ⟨V, hV, hfin⟩ := h.exists_finite c hc
      exact ⟨V, hV, (hfin.preimage e.injective.injOn).subset fun _ ha => ha⟩⟩

namespace Setup

variable {I J : Type*} {S : Setup I J} [Fintype I] [Fintype J]
  [∀ i, Countable (S.frame i).group] (hS : S.IsValid)
  (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j)))
  (hdisc : ∀ i, DiscreteTopology (S.frame i).group)

attribute [local instance] Deformation.countable_deformedGroup

/-- **The picture exists.**  Where the tiles of the discs at the image have area at most `A`, each
disc is seen beside its partner with a loss that is at most that of the operator. -/
theorem exists_stepPlane {A : ℝ≥0∞} (w : ∀ i, Space (S.frame i))
    (φ : Differentials hS hQ hdisc (gluingMap hS w)) (j : J) {η : ℝ}
    (hA : volume ((fun τ : ℍ => (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).toFun τ) ⁻¹'
      discTile hS hQ hdisc (gluingMap hS w) j) ≤ A)
    (hφ : ‖φ‖ ≤ 1) (hη : ‖φ‖ - ‖gluingOperator w φ‖ ≤ η) :
    ∃ c V D h T ψ ν, StepPlane hS hQ hdisc w φ j A η c V D h T ψ ν := by
  set x : ∀ i, Deformation (S.frame i) := fun i => (w i).rep
  set z := gluedRep hS w
  have hz : S.IsGlued x z := isGlued_gluedRep hS w
  set z' := (gluingMap hS w (S.piece j)).rep
  set k := S.piece (S.τ j)
  have he : z (S.piece j) ≈ z' :=
    Setoid.symm (Space.mk_eq_mk.1 (Space.mk_rep (gluingMap hS w (S.piece j))))
  have hW : S.discImage j z' = S.discImage j (z (S.piece j)) :=
    (discImage_congr hS rfl he).symm
  obtain ⟨c, hc⟩ := exists_planeMoebius hS j (x k)
  have := countable_planeGroup (S := S) (x := x) j (c := c)
  -- the tile at the image, for the stabiliser at the glued representative
  set E := discTile hS hQ hdisc (gluingMap hS w) j
  have hE' : IsTiling (fun b : S.discGroup j z' => planeMap
      ((b : z'.deformedGroup) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ))
      (S.discImage j z') E :=
    (pointTransfer hS w j).isTiling_source
      (isTiling_fundamentalSet hS hQ hdisc (gluingMap hS w (S.piece j)).rep)
  have hmem : ∀ b : S.discGroup j (z (S.piece j)), ∀ v ∈ S.discImage j z',
      DifferentiableAt ℂ (planeMap ((b : (z (S.piece j)).deformedGroup) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) v := fun b v hv => by
    obtain ⟨b', hb', hbb⟩ := mem_discGroup_congr hS he b.2
    rw [← hbb]
    exact (hE'.differentiableOn ⟨b', hb'⟩).differentiableAt (hE'.isOpen.mem_nhds hv)
  have hE : IsTiling (fun b : S.discGroup j (z (S.piece j)) => planeMap
      ((b : (z (S.piece j)).deformedGroup) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ))
      (S.discImage j (z (S.piece j))) E := by
    have hW₀ := (hz.discTransfer hS (j := j) rfl).isTiling_source
      (isTiling_gluedRep (hQ := hQ) (hdisc := hdisc) w (S.piece j))
    have key := isTiling_univalentImage (T' := fun b : S.discGroup j (z (S.piece j)) =>
      planeMap ((b : (z (S.piece j)).deformedGroup) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) hE' (q := id) differentiableOn_id
      (injOn_id _) (fun b => by
        rw [image_id]
        exact fun v hv => (hmem b v hv).differentiableWithinAt)
      (by rw [image_id, hW]; exact hW₀.map_one)
      (fun a b => by rw [image_id, hW]; exact hW₀.map_mul a b)
      (fun b => by
        obtain ⟨b', hb', hbb⟩ := mem_discGroup_congr hS he b.2
        exact ⟨⟨b', hb'⟩, fun v _ => by simp only [id_eq, hbb]⟩)
      (fun a => by
        obtain ⟨a', ha', haa⟩ := mem_discGroup_congr hS (Setoid.symm he) a.2
        exact ⟨⟨a', ha'⟩, fun v _ => by simp only [id_eq, haa]⟩)
      fun b hb => by
        rw [image_id, hW] at hb
        exact eq_one_of_eqOn hW₀ hW₀.isOpen (nonempty_discImage hS j _) subset_rfl hb
    rwa [image_id, image_id, hW] at key
  obtain ⟨μ, hμm, hμb, hμΓ, hμT, hμl⟩ := hz.exists_planeCoefficient hS
    (fun i => isTiling_fundamentalSet hS hQ hdisc (w i).rep) (isTiling_gluedRep w)
    (φ := fun i => (φ i).val) (glued_mem φ) j hc hE
  have hloss : ∑ i, mass (φ i).val (fundamentalSet hS hQ hdisc (gluingMap hS w i).rep) -
      ∑ i, mass (hz.glueSeries hS (fun i => (φ i).val) i)
        (fundamentalSet hS hQ hdisc (w i).rep) ≤ η := by
    rw [norm_differentials, norm_differentials] at hη
    simp only [gluingOperator_apply_val] at hη
    exact hη
  have hzd : (z (S.piece j)).domain = z'.domain := Deformation.domain_congr he
  have hψd : DifferentiableOn ℂ (φ (S.piece j)).val (z (S.piece j)).domain := by
    rw [hzd]
    exact (φ.mem (S.piece j)).1
  have hinv : ∀ e : (z (S.piece j)).deformedGroup, ∀ v ∈ (z (S.piece j)).domain,
      pullback (planeMap (e : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ))
        (φ (S.piece j)).val v = (φ (S.piece j)).val v := (glued_mem φ (S.piece j)).2.2.1
  set toFun := (discChart hS hQ j z').toFun
  have him : toFun '' {u : ℂ | 0 < u.im} = S.discImage j (z (S.piece j)) := by
    rw [← hW]
    exact (discChart hS hQ j z').image_eq
  obtain ⟨h1, h2, h3, h4⟩ := hz.planeChart hS j hc (discChart hS hQ j z').differentiableOn_toFun
    (discChart hS hQ j z').injOn_toFun him
  set q := S.planeFront j c (x k) (z (S.piece j))
  let e : S.discGroup (S.τ j) (x k) ≃* S.planeGroup j c (x k) :=
    ((S.discGroup (S.τ j) (x k)).equivMapOfInjective (x k).deformedGroup.subtype
      (Subgroup.subtype_injective _)).trans
      (Subgroup.equivMapOfInjective _ (MulAut.conj c).toMonoidHom (MulAut.conj c).injective)
  set C := c.out
  have hmkC : (C : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = c := QuotientGroup.out_eq' c
  have hcm : ∀ m : SL(2, ℂ), ((C * m * C⁻¹ : SL(2, ℂ)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = c * m * c⁻¹ := fun m => by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hmkC]
  have htile := isTiling_comp_mulEquiv e (hz.isTiling_planeDisc hS j hc hE)
  have hEle : ∫⁻ v in E, ‖(φ (S.piece j)).val v‖ₑ ≤ 1 := by
    have hi := integrableOn_discTile hS hQ hdisc (gluingMap hS w) φ j
    rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
    refine (ENNReal.ofReal_le_ofReal (le_trans ?_ hφ)).trans_eq ENNReal.ofReal_one
    rw [← sum_mass_discTile hS hQ hdisc (gluingMap hS w) φ]
    exact Finset.single_le_sum (fun l _ => mass_nonneg (φ (S.piece l)).val _) (Finset.mem_univ j)
  refine ⟨C, S.planeDisc j c (x k) (z (S.piece j)), q '' E, q ∘ toFun, fun a => planeMap (e a),
    pullback (S.planeBack j c (x k) (z (S.piece j))) (φ (S.piece j)).val, μ,
    ⟨fun v hv => ?_, fun v hv τ hτ => ?_, htile, fun a m hm v hv => ?_, h1, h2, h3, ?_,
      hz.differentiableOn_pullback_planeBack hS j hc hψd,
      fun a v hv => hz.pullback_planeBack hS j hc hinv (e a).2 hv, ?_, hμm, hμb,
      fun a => (hμT _ (e a).2).mono fun v hv _ => hv, fun m hm => hμΓ _ ?_,
      hμl.trans (ENNReal.ofReal_le_ofReal hloss), fun B hB => ?_⟩⟩
  · obtain ⟨hp, -, -, hV⟩ := planeFront_backMap (z := z) hS j hc hv
    refine ⟨denom_ne_zero_of_ne_infty ?_, hV⟩
    rw [← sphereMoebius_eq_out, hp]
    exact OnePoint.coe_ne_infty _
  · have hfront := (planeFront_backMap (z := z) hS j hc hv).2.2.1
    show planeMap c v = q (toFun τ)
    rw [← hfront, show toFun τ = S.backMap j (x k) (z (S.piece j)) v from hτ.symm]
  · have hma : ((C * m * C⁻¹ : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
        (e a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
      rw [hcm, hm]
      rfl
    obtain ⟨hd, hpl, -⟩ := moebiusMap_of_mem_planeGroup hS j hc (hma ▸ (e a).2) hv
    exact ⟨hd, by rw [hpl, hma]⟩
  · rw [h4 E hE.subset]
    exact hA
  · rw [hz.setLIntegral_planeBack hS j hc _ hE.measurableSet hE.subset]
    exact hEle
  · exact ⟨_, hm, (hcm m).symm⟩
  · have hcont : Continuous fun τ : ℍ => toFun τ :=
      continuous_chart (discChart hS hQ j z').differentiableOn_toFun
    have hBm : MeasurableSet ((fun τ : ℍ => toFun τ) '' B) :=
      hB.image_of_continuousOn_injOn hcont.continuousOn fun a _ b _ hab => UpperHalfPlane.ext
        ((discChart hS hQ j z').injOn_toFun a.im_pos b.im_pos hab)
    have hBW : (fun τ : ℍ => toFun τ) '' B ⊆ S.discImage j (z (S.piece j)) := by
      rintro _ ⟨τ, -, rfl⟩
      exact him ▸ mem_image_of_mem toFun τ.im_pos
    refine le_of_eq ?_
    rw [show (fun τ : ℍ => (q ∘ toFun) τ) '' B ∩ q '' E = q '' ((fun τ : ℍ => toFun τ) '' B ∩ E) by
      rw [(injOn_planeFront j hS hc).image_inter hBW hE.subset, image_image]
      rfl]
    exact (hz.setLIntegral_planeBack hS j hc _ (hBm.inter hE.measurableSet)
      (inter_subset_right.trans hE.subset)).symm

end Setup

end Kleinian.Gluing
