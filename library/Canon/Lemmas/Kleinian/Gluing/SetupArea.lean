/-
The area of the deformed discs in a setting of the gluing map.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscArea
import Canon.Lemmas.Kleinian.Gluing.SetupLengths

/-!
# The area bound in a setting

In a setting that is a normalisation of valid gluing data the stabiliser of a disc is that of the
data and every deformation moves the disc by a homeomorphism of the sphere, so the surfaces of all
deformed discs have bounded area, and so do those of the liftable subgroups of finite index.

## Main results

* `Kleinian.Gluing.Setup.IsNormalisation.exists_area_bound`: the bound for fundamental sets.
* `Kleinian.Gluing.Setup.IsNormalisation.exists_curveModel_area`: the bound for the curve model.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open MeasurableRiemann Kleinian.Deformation Kleinian.PoincareSeries Kleinian.Skinning
  Kleinian.Teichmueller
open scoped ENNReal MatrixGroups OnePoint UpperHalfPlane

namespace Kleinian.Gluing.Setup.IsNormalisation

variable {I J : Type*} {S : Setup I J} {ℋ : GluingData I J} {n : I → SL(2, ℂ)}
  {Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ}

attribute [local instance] Deformation.countable_deformedGroup

/-- The disc of the data moved into the deformed plane of its group. -/
theorem coe_discImage (hS : S.IsValid) (hN : S.IsNormalisation ℋ n Φ) (y : J)
    (z : Deformation (S.frame (S.piece y))) :
    ((↑) '' S.discImage y z : Set (OnePoint ℂ)) =
      (moebiusHomeomorph (n (ℋ.piece y))).trans z.map.onePointCongr '' ℋ.U y := by
  have e : (moebiusHomeomorph (n (ℋ.piece y))).trans z.map.onePointCongr '' ℋ.U y =
      z.map.onePointCongr '' S.translate y 1 := by
    rw [hN.translate_one, congrArg n (hN.piece_eq y), image_image]
    rfl
  rw [e, discImage, image_preimage_eq_of_subset]
  rintro _ ⟨u, hu, rfl⟩
  induction u using OnePoint.rec with
  | infty =>
    exact absurd (S.frame _).infty_mem (notMem_boundary_of_mem_translate hS (one_mem _) hu)
  | coe v => exact ⟨_, (onePointCongr_coe _ _).symm⟩

/-- An element of the stabiliser in the setting is that of an element of the data. -/
theorem exists_mem_stab (hS : S.IsValid) (hv : ℋ.IsValid) (hN : S.IsNormalisation ℋ n Φ) (y : J)
    {a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} (ha : a ∈ S.discStab y) :
    ∃ g : SL(2, ℂ), moebius g ∈ ℋ.stab y ∧ ∀ u,
      Hyperbolic.sphereMoebius a (moebiusAtInfinity (n (ℋ.piece y)) u) =
        moebiusAtInfinity (n (ℋ.piece y)) (sphereMap (moebius g) u) := by
  set m := n (ℋ.piece y)
  have e : ((m * (m⁻¹ * a.out * m) * m⁻¹ : SL(2, ℂ)) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = a := by
    rw [show m * (m⁻¹ * a.out * m) * m⁻¹ = a.out by group, QuotientGroup.out_eq']
  have hg : moebius (m⁻¹ * a.out * m) ∈ ℋ.G (ℋ.piece y) := by
    rw [← hN.mem_group, e, ← hN.piece_eq]
    exact discStab_le hS y ha
  have hact : ∀ u, Hyperbolic.sphereMoebius a (moebiusAtInfinity m u) =
      moebiusAtInfinity m (sphereMap (moebius (m⁻¹ * a.out * m)) u) := fun u => by
    rw [sphereMoebius_eq_out a, sphereMap_moebius, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
      Uniformisation.moebiusAtInfinity_apply_inv]
  obtain ⟨x, hx⟩ := (hv.isJordanDisc y).isConnected.nonempty
  refine ⟨_, (hv.precise y y rfl _ hg ⟨_, mem_image_of_mem _ hx, ?_⟩).2, hact⟩
  have htr := hN.translate_one y
  rw [hN.piece_eq] at htr
  obtain ⟨p, hp, hpe⟩ := htr.subset (mem_translate_of_mem hS (mem_discStab.1 ha)
    (htr.symm.subset (mem_image_of_mem _ hx)))
  rw [hact] at hpe
  rwa [← (moebiusHomeomorph m).injective hpe]

/-- **The area bound in a setting.**  For a normalisation of valid orientation-preserving data the
fundamental sets of the deformed stabilisers in the deformed discs have, in Riemann maps, areas
at most one bound. -/
theorem exists_area_bound [Finite J] (hS : S.IsValid) (hv : ℋ.IsValid)
    (hop : ∀ i, ℋ.G i ≤ orientationPreserving) (hN : S.IsNormalisation ℋ n Φ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (y : J) (z : Deformation (S.frame (S.piece y))) (h : ℂ → ℂ)
      (D : Set ℂ), DifferentiableOn ℂ h {w | 0 < w.im} → InjOn h {w | 0 < w.im} →
      h '' {w : ℂ | 0 < w.im} = S.discImage y z →
      IsTiling (fun b : S.discGroup y z => planeMap (b : z.deformedGroup)) (S.discImage y z) D →
      volume ((fun τ : ℍ => h τ) ⁻¹' D) ≤ C := by
  classical
  have := Fintype.ofFinite J
  choose C hC hle using fun y => exists_tile_area_bound (hv.discrete (ℋ.piece y))
    (hv.isJordanDisc y) (hv.finiteArea y) 1
  refine ⟨∑ y, C y, (ENNReal.sum_lt_top.2 fun y _ => (hC y).lt_top).ne,
    fun y z h D hd hi him htile => ?_⟩
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_univ y))
  set m := n (ℋ.piece y)
  set Ψ : OnePoint ℂ ≃ₜ OnePoint ℂ := (moebiusHomeomorph m).trans z.map.onePointCongr
  have := hS.countable (S.piece y)
  have helt : ∀ b : S.discGroup y z, ∃ g ∈ ℋ.stab y ⊓ orientationPreserving,
      ∀ u, z.map.onePointCongr (moebiusAtInfinity m (sphereMap g u)) =
        Hyperbolic.sphereMoebius
          ((b : z.deformedGroup) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
          (z.map.onePointCongr (moebiusAtInfinity m u)) := fun b => by
    obtain ⟨a, ha, hab⟩ := b.2
    obtain ⟨g, hg, hga⟩ := hN.exists_mem_stab hS hv y (a := a) ha
    exact ⟨moebius g, ⟨hg, hop _ hg.1⟩, fun u => by rw [← hga, hab]⟩
  choose f hf hfe using helt
  refine hle y Ψ h (S.discImage y z) D hd hi him (hN.coe_discImage hS y z) (S.discGroup y z)
    (fun b => planeMap (b : z.deformedGroup)) f {1} htile hf (fun b w hw => ?_)
    (fun r hr => Finset.mem_singleton.1 hr ▸ one_mem _) (by simp) fun g hg => ?_
  · rw [coe_planeMap_deformedGroup _ (discImage_subset hS rfl hw)]
    show _ = z.map.onePointCongr (moebiusAtInfinity m _)
    rw [hfe]
    exact congrArg _ (Ψ.apply_symm_apply _).symm
  · obtain ⟨c, hc⟩ := z.exists_conjugates _ (discStab_le hS y (stabHom hS hN hop y ⟨g, hg.1⟩).2)
    refine ⟨⟨⟨c, _, discStab_le hS y (stabHom hS hN hop y ⟨g, hg.1⟩).2, hc⟩, _,
      (stabHom hS hN hop y ⟨g, hg.1⟩).2, hc⟩, 1, Finset.mem_singleton_self _,
      fun p _ => (moebiusHomeomorph m).injective (z.map.onePointCongr.injective ?_)⟩
    show z.map.onePointCongr (moebiusAtInfinity m _) =
      z.map.onePointCongr (moebiusAtInfinity m _)
    rw [hfe, sphereMap_one, ← hc]
    exact congrArg z.map.onePointCongr (sphereMoebius_stabMatrix hop ⟨g, hg.1⟩ p).symm

variable {K : I → Subgroup SL(2, ℂ)}

/-- The lifted elements move the deformed disc as the elements move the disc. -/
theorem onePointCongr_deformedHom (hS : S.IsValid) (hN : S.IsNormalisation ℋ n Φ)
    (hop : ∀ i, ℋ.G i ≤ orientationPreserving) (hK : S.IsLiftFamily K) {y : J}
    (z : Deformation (S.frame (S.piece y))) (g : liftable hS hN hop K y) (u : OnePoint ℂ) :
    z.map.onePointCongr (moebiusAtInfinity (n (ℋ.piece y))
        (sphereMap ((g : ℋ.stab y) : UpperHalfSpace ≃ᵢ UpperHalfSpace) u)) =
      moebiusAtInfinity (deformedHom hS hN hop hK z g)
        (z.map.onePointCongr (moebiusAtInfinity (n (ℋ.piece y)) u)) := by
  rw [← sphereMoebius_stabMatrix hop, ← Hyperbolic.sphereMoebius_mk]
  exact conjugates_deformedHom hS hN hop hK z g _

/-- The lifted group has a fundamental domain in the chart. -/
theorem exists_isFundamentalDomain_chartLift (hS : S.IsValid) (hN : S.IsNormalisation ℋ n Φ)
    (hop : ∀ i, ℋ.G i ≤ orientationPreserving) (hdisc : ∀ i, DiscreteTopology (S.frame i).group)
    (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j))) (hK : S.IsLiftFamily K) {y : J}
    (z : Deformation (S.frame (S.piece y))) :
    ∃ F, IsFundamentalDomain (chartLift hS hN hop hQ hK z).range F (volume : Measure ℍ) := by
  set c := discChart hS hQ y z
  set d := deformedHom hS hN hop hK z
  have : DiscreteTopology d.range := by
    refine DiscreteTopology.of_subset
      ((hK.deformedLift_spec _ z).2.2.2 (hK.discrete hdisc (S.piece y))) ?_
    rintro _ ⟨g, rfl⟩
    exact ⟨_, rfl⟩
  set π := QuotientGroup.mk' (Subgroup.center SL(2, ℂ))
  set H := d.range.map π
  have hH := discreteTopology_map_center d.range
  have hHV : ∀ a ∈ H, ∀ v ∈ S.discImage y z,
      ∃ w ∈ S.discImage y z, Hyperbolic.sphereMoebius a (v : OnePoint ℂ) = (w : OnePoint ℂ) := by
    rintro _ ⟨b, hb, rfl⟩ v hv
    exact ⟨_, (deformedHom_mem hS hN hop hK z b hb v hv).2, moebiusAtInfinity_coe_of_ne
      (deformedHom_mem hS hN hop hK z b hb v hv).1⟩
  have := hS.countable (S.piece y)
  have : Countable H := by
    refine Function.Injective.countable (f := fun a : H => (⟨a, ?_⟩ : z.deformedGroup))
      fun a b e => Subtype.ext (congrArg (fun b : z.deformedGroup => b.1) e)
    obtain ⟨_, ⟨g, rfl⟩, he⟩ := a.2
    exact ⟨_, discStab_le hS y (stabHom hS hN hop y g).2,
      he ▸ conjugates_deformedHom hS hN hop hK z g⟩
  have key : ∀ g g', π (d g) = π (d g') → g = g' := fun g g' e => by
    refine Subtype.ext (stabHom_injective hS hN hop y (Subtype.ext (sphereMoebius_injective
      (Equiv.ext fun p => z.map.onePointCongr.injective ?_))))
    rw [conjugates_deformedHom hS hN hop hK z, conjugates_deformedHom hS hN hop hK z]
    exact congrArg (fun q => Hyperbolic.sphereMoebius q (z.map.onePointCongr p)) e
  obtain ⟨D, hD⟩ := exists_isTiling_disc c.differentiableOn_toFun c.injOn_toFun c.image_eq hHV hH
  obtain ⟨act, _, _, -, hsmul, hF⟩ :=
    exists_chartAction c.differentiableOn_toFun c.injOn_toFun c.image_eq hD
  refine ⟨_, hF.preimage_of_equiv (f := id) (Measure.QuasiMeasurePreserving.id _)
    (e := fun a => (⟨chartLift hS hN hop hQ hK z a.2.choose_spec.1.choose, ⟨_, rfl⟩⟩ :
      (chartLift hS hN hop hQ hK z).range)) ⟨fun a b e => ?_, fun a => ?_⟩ fun a w => ?_⟩
  · have h := (chartLift_spec hS hN hop hQ hK z).1 (congrArg Subtype.val e)
    refine Subtype.ext ?_
    rw [← a.2.choose_spec.2, ← b.2.choose_spec.2, ← a.2.choose_spec.1.choose_spec,
      ← b.2.choose_spec.1.choose_spec, h]
  · obtain ⟨_, g, rfl⟩ := a
    set a : H := ⟨π (d g), d g, ⟨g, rfl⟩, rfl⟩
    exact ⟨a, Subtype.ext (congrArg (chartLift hS hN hop hQ hK z) (key _ g
      ((congrArg π a.2.choose_spec.1.choose_spec).trans a.2.choose_spec.2)))⟩
  · show chartLift hS hN hop hQ hK z a.2.choose_spec.1.choose • w = a • w
    refine UpperHalfPlane.ext (c.injOn_toFun (UpperHalfPlane.im_pos _) (UpperHalfPlane.im_pos _) ?_)
    rw [(chartLift_spec hS hN hop hQ hK z).2.1, hsmul]
    refine OnePoint.coe_injective ?_
    rw [(planeMap_mem hHV a.2 (c.mapsTo w.im_pos)).2.2, ← moebiusAtInfinity_coe_of_ne
      (deformedHom_mem hS hN hop hK z _ ⟨_, rfl⟩ _ (c.mapsTo w.im_pos)).1,
      ← Hyperbolic.sphereMoebius_mk]
    exact congrArg (fun q => Hyperbolic.sphereMoebius q (c.toFun w : OnePoint ℂ))
      ((congrArg π a.2.choose_spec.1.choose_spec).trans a.2.choose_spec.2)

/-- **The area field of the curve model.**  The surfaces of the liftable subgroups have, at all
points, areas at most one bound. -/
theorem exists_curveModel_area [Finite J] (hS : S.IsValid) (hv : ℋ.IsValid)
    (hN : S.IsNormalisation ℋ n Φ) (hop : ∀ i, ℋ.G i ≤ orientationPreserving)
    (hdisc : ∀ i, DiscreteTopology (S.frame i).group)
    (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j))) (hK : S.IsLiftFamily K) :
    ∃ A : ℝ≥0∞, A ≠ ⊤ ∧ ∀ x y, ∃ F,
      IsFundamentalDomain ((curveModel hS hN hop hQ hK).lift x y).range F
        (volume : Measure ℍ) ∧ volume F ≤ A := by
  classical
  have := Fintype.ofFinite J
  choose C hC hle using fun y => Gluing.exists_area_bound (hv.discrete (ℋ.piece y))
    (hv.isJordanDisc y) (hv.finiteArea y) (liftable hS hN hop K y).index
  refine ⟨∑ y, C y, (ENNReal.sum_lt_top.2 fun y _ => (hC y).lt_top).ne, fun x y => ?_⟩
  set z := (x (S.piece y)).rep
  set c := discChart hS hQ y z
  set φ := chartLift hS hN hop hQ hK z
  have := finiteIndex_liftable hS hN hop hK y
  set Q := ℋ.stab y ⧸ liftable hS hN hop K y
  have : Fintype Q := Fintype.ofFinite Q
  obtain ⟨F, hF⟩ := exists_isFundamentalDomain_chartLift hS hN hop hdisc hQ hK z
  refine ⟨F, hF, le_trans ?_ (Finset.single_le_sum (fun i _ => zero_le) (Finset.mem_univ y))⟩
  have : SMulInvariantMeasure φ.range ℍ (volume : Measure ℍ) := ⟨fun a _ hs =>
    SMulInvariantMeasure.measure_preimage_smul ((a : SL(2, ℝ)) : GL (Fin 2) ℝ) hs⟩
  have : Countable φ.range := by
    have := (chartLift_spec hS hN hop hQ hK z).2.2 (hK.discrete hdisc (S.piece y))
    exact countable_subgroup_of_discrete _
  refine hle y ((moebiusHomeomorph (n (ℋ.piece y))).trans z.map.onePointCongr) c.toFun
    c.differentiableOn_toFun c.injOn_toFun
    (by rw [image_comp, show c.toFun '' _ = _ from c.image_eq, hN.coe_discImage hS]) φ.range
    (fun a => a) (fun a => ((a.2.choose : ℋ.stab y) : UpperHalfSpace ≃ᵢ UpperHalfSpace))
    ((Finset.univ : Finset Q).image fun q =>
      (((q.out)⁻¹ : ℋ.stab y) : UpperHalfSpace ≃ᵢ UpperHalfSpace))
    F (fun _ _ => rfl) (fun a => ⟨(a.2.choose : ℋ.stab y).2, hop _ (a.2.choose : ℋ.stab y).2.1⟩)
    (fun a w => ?_) (fun r hr => ?_) ?_ (fun g hg => ?_) hF
  · rw [show (a • w : ℍ) = φ a.2.choose • w by rw [a.2.choose_spec]; rfl,
      (chartLift_spec hS hN hop hQ hK z).2.1]
    show _ = z.map.onePointCongr (moebiusAtInfinity _ _)
    rw [onePointCongr_deformedHom hS hN hop hK z]
    exact (moebiusAtInfinity_coe_of_ne
      (deformedHom_mem hS hN hop hK z _ ⟨_, rfl⟩ _ (c.mapsTo w.im_pos)).1).symm.trans
        (congrArg _ (((moebiusHomeomorph (n (ℋ.piece y))).trans
          z.map.onePointCongr).apply_symm_apply _).symm)
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hr
    exact ⟨(q.out⁻¹).2, hop _ (q.out⁻¹).2.1⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    rw [Finset.card_univ, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  · set g' : ℋ.stab y := ⟨g, hg.1⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (liftable hS hN hop K y) g'⁻¹
    set q : Q := ((g'⁻¹ : ℋ.stab y) : Q)
    refine ⟨⟨φ k, k, rfl⟩, _, Finset.mem_image_of_mem _ (Finset.mem_univ q), fun p _ => ?_⟩
    have hk' : (Subtype.mk (φ k) ⟨k, rfl⟩ : φ.range).2.choose = k :=
      (chartLift_spec hS hN hop hQ hK z).1 (Subtype.mk (φ k) ⟨k, rfl⟩ : φ.range).2.choose_spec
    rw [hk', ← sphereMap_mul, ← Subgroup.coe_mul, hk, mul_inv_rev, inv_inv,
      mul_inv_cancel_left]

end Kleinian.Gluing.Setup.IsNormalisation
