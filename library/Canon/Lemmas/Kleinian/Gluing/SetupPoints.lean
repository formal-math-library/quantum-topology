/-
The points of the contraction on a setting of the gluing map.
-/
import Canon.Lemmas.Kleinian.Gluing.DiscImageChart
import Canon.Lemmas.Kleinian.Gluing.GluingOperator
import Canon.Lemmas.Kleinian.Gluing.StepMass

/-!
# The points of the contraction

At a point of the product of the spaces each disc has a half-plane chart of its image in the
deformed sphere and a tile of its stabiliser.  A differential gives a measure on the pairs of a
disc and a point of the half plane, and the gluing map read backwards sends almost every such pair
at the image to one at the point.  This uses the chosen representatives; equivalent deformations
have the same images of the discs, so the transfers between the glued deformations apply.

## Main definitions

* `Kleinian.Gluing.Setup.discTile`: the tiles.
* `Kleinian.Gluing.Setup.pointTransfer`: the transfer from the image of a point to the point.
* `Kleinian.Gluing.Setup.pointMass`, `Kleinian.Gluing.Setup.pointDescent`: the measures and the
  descent.

## Main results

* `Kleinian.Gluing.Setup.ofReal_norm_le_pointMass`: the measures are at least the norms.
* `Kleinian.Gluing.Setup.pointMass_preimage_pointDescent_le`: the measures along one step.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ENNReal UpperHalfPlane
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
  Kleinian.Skinning Kleinian.PoincareSeries Kleinian.QuadraticDifferential

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J}

/-- Equivalent deformations give a disc one stabiliser. -/
theorem mem_discGroup_congr (hS : S.IsValid) {j : J} {x y : Deformation (S.frame (S.piece j))}
    (h : x ≈ y) {b : x.deformedGroup} (hb : b ∈ S.discGroup j x) :
    ∃ b' ∈ S.discGroup j y, (b' : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = b := by
  obtain ⟨a, ha, hab⟩ := hb
  have hag : a ∈ (S.frame (S.piece j)).group :=
    ((hS.carries j).mem_group a).1 (by simpa [mul_assoc] using hS.glued_le j ha)
  obtain ⟨c, hc⟩ := y.exists_conjugates a hag
  refine ⟨⟨c, a, hag, hc⟩, ⟨a, ha, hc⟩, ?_⟩
  have key : ∀ u ∈ (S.frame (S.piece j)).boundary, sphereMoebius c (x.map.onePointCongr u) =
      sphereMoebius (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
        (x.map.onePointCongr u) := fun u hu => by
    rw [← hab, h ((S.frame _).mapsTo a hag u hu), hc, h hu]
  exact eq_of_three_points (x.map.onePointCongr.injective.ne (by simp))
    (x.map.onePointCongr.injective.ne (OnePoint.coe_ne_infty 0))
    (x.map.onePointCongr.injective.ne (OnePoint.coe_ne_infty 1))
    (key _ (S.frame _).zero_mem) (key _ (S.frame _).one_mem) (key _ (S.frame _).infty_mem)

variable [Countable J]

/-- The transfer of a disc with its source at an equivalent deformation. -/
def IsGlued.discTransferAt {x z : ∀ i, Deformation (S.frame i)} (hz : S.IsGlued x z)
    (hS : S.IsValid) (j : J) {z' : Deformation (S.frame (S.piece j))} (he : z (S.piece j) ≈ z') :
    DiscTransfer (fun b : z'.deformedGroup => planeMap b) z'.domain
      (fun b : (x (S.piece (S.τ j))).deformedGroup => planeMap b)
      (x (S.piece (S.τ j))).domain where
  source := S.discImage j z'
  target := (hz.discTransfer hS rfl).target
  map := (hz.discTransfer hS rfl).map
  sourceGroup := S.discGroup j z'
  targetGroup := (hz.discTransfer hS rfl).targetGroup
  sourceReps := S.discReps j z'
  targetReps := (hz.discTransfer hS rfl).targetReps
  isComplement_source := isComplement_discReps _ _ _
  isComplement_target := isComplement_discReps _ _ _
  isOpen_source := isOpen_discImage hS
  source_subset := discImage_subset hS rfl
  mapsTo_source b hb w hw := (mem_discImage_iff hS hb (discImage_subset hS rfl hw)).2 hw
  isOpen_target := (hz.discTransfer hS rfl).isOpen_target
  target_subset := (hz.discTransfer hS rfl).target_subset
  isOpen_diff := (hz.discTransfer hS rfl).isOpen_diff
  mapsTo_target := (hz.discTransfer hS rfl).mapsTo_target
  differentiableOn_map := (hz.discTransfer hS rfl).differentiableOn_map
  injOn_map := (hz.discTransfer hS rfl).injOn_map
  mapsTo_map w hw := by
    rw [← discImage_congr hS rfl he]
    exact (hz.discTransfer hS rfl).mapsTo_map hw
  conull := by
    rw [← discImage_congr hS rfl he]
    exact (hz.discTransfer hS rfl).conull
  equivariant b hb := by
    obtain ⟨a, ha, hab⟩ := (hz.discTransfer hS rfl).equivariant b hb
    obtain ⟨a', ha', e⟩ := mem_discGroup_congr hS he ha
    exact ⟨a', ha', fun w hw => by rw [hab w hw, e]⟩
  surjective a ha := by
    obtain ⟨a', ha', e⟩ := mem_discGroup_congr hS (Setoid.symm he) ha
    obtain ⟨b, hb, hab⟩ := (hz.discTransfer hS rfl).surjective a' ha'
    exact ⟨b, hb, fun w hw => by rw [hab w hw, e]⟩

variable (hS : S.IsValid) (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j)))
  (hdisc : ∀ i, DiscreteTopology (S.frame i).group)

/-- The tile of the stabiliser of a disc at a point. -/
def discTile (w : ∀ i, Space (S.frame i)) (j : J) : Set ℂ :=
  S.discSet j (w (S.piece j)).rep (fundamentalSet hS hQ hdisc (w (S.piece j)).rep)

attribute [local instance] Deformation.countable_deformedGroup

variable [∀ i, Countable (S.frame i).group] [MeasurableSpace J]

/-- The measure of the points given by a differential. -/
def pointMass (w : ∀ i, Space (S.frame i)) (φ : Differentials hS hQ hdisc w) : Measure (J × ℍ) :=
  tileMass (fun j => (discChart hS hQ j (w (S.piece j)).rep).toFun) (discTile hS hQ hdisc w)
    fun j => (φ (S.piece j)).val

omit [∀ i, Countable (S.frame i).group] [MeasurableSpace J] [Countable J] in
/-- The tiles are measurable. -/
theorem measurableSet_discTile (w : ∀ i, Space (S.frame i)) (j : J) :
    MeasurableSet (discTile hS hQ hdisc w j) := by
  have := hS.countable (S.piece j)
  have := (w (S.piece j)).rep.countable_deformedGroup
  exact (isTiling_subgroup (isTiling_fundamentalSet hS hQ hdisc _) (S.discGroup j _)
    (isOpen_discImage hS) (discImage_subset hS rfl)
    (fun b hb v hv => (mem_discImage_iff hS hb (discImage_subset hS rfl hv)).2 hv)
    (isComplement_discReps S j _)).measurableSet

omit [∀ i, Countable (S.frame i).group] [MeasurableSpace J] [Countable J] in
/-- The tiles lie in the images of the charts. -/
theorem discTile_subset_range (w : ∀ i, Space (S.frame i)) (j : J) :
    discTile hS hQ hdisc w j ⊆ range fun τ : ℍ => (discChart hS hQ j (w (S.piece j)).rep).toFun τ := fun v hv =>
  ⟨⟨(discChart hS hQ j (w (S.piece j)).rep).invFun v, (discChart hS hQ j (w (S.piece j)).rep).mapsTo_invFun hv.1⟩,
    (discChart hS hQ j (w (S.piece j)).rep).rightInvOn hv.1⟩

omit [∀ i, Countable (S.frame i).group] [MeasurableSpace J] [Countable J] in
/-- The translates of the tiles cover the domains. -/
theorem ae_exists_mem_discTile [Finite J] (w : ∀ i, Space (S.frame i)) (i : I) :
    ∀ᵐ v, v ∈ (w i).rep.domain → ∃ k, S.piece k = i ∧ ∃ g : (w i).rep.deformedGroup,
      planeMap (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) v ∈
        discTile hS hQ hdisc w k := by
  have := hS.countable i
  have := (w i).rep.countable_deformedGroup
  filter_upwards [(isPartition_discImage hS (w i).rep).ae_exists_mem_tile
    (isTiling_fundamentalSet hS hQ hdisc _)] with v hv hvU
  obtain ⟨⟨k, rfl⟩, g, hg⟩ := hv hvU
  exact ⟨k, rfl, g, hg⟩

variable [MeasurableSingletonClass J] [Fintype I] [Fintype J]

omit [Countable J] [MeasurableSingletonClass J] in
/-- **The measures are at least the norms.** -/
theorem ofReal_norm_le_pointMass (w : ∀ i, Space (S.frame i))
    (φ : Differentials hS hQ hdisc w) :
    ENNReal.ofReal ‖φ‖ ≤ pointMass hS hQ hdisc w φ univ := by
  have := fun i => (w i).rep.countable_deformedGroup
  rw [norm_differentials]
  exact tileMass_univ_ge (pc := S.piece)
    (fun i => isTiling_fundamentalSet hS hQ hdisc (w i).rep)
    (fun j => (discChart hS hQ j (w (S.piece j)).rep).differentiableOn_toFun)
    (fun j => (discChart hS hQ j (w (S.piece j)).rep).injOn_toFun) (measurableSet_discTile hS hQ hdisc w)
    (fun j v hv => discImage_subset hS rfl hv.1) (discTile_subset_range hS hQ hdisc w)
    (ae_exists_mem_discTile hS hQ hdisc w) (fun i => φ.mem i)

/-- The transfer of a disc from the image of a point to the point. -/
def pointTransfer (w : ∀ i, Space (S.frame i)) (j : J) :=
  (isGlued_gluedRep hS w).discTransferAt hS j
    (Setoid.symm (Space.mk_eq_mk.1 (Space.mk_rep (gluingMap hS w (S.piece j)))))

/-- The point of the tiles below a point at the image. -/
def pointDescent (w : ∀ i, Space (S.frame i)) (q : J × ℍ) : J × ℍ :=
  descendDisc (pc := S.piece) (τ := S.τ)
    (T := fun i (b : (w i).rep.deformedGroup) => planeMap b) (U := fun i => (w i).rep.domain)
    (T' := fun i (b : (gluingMap hS w i).rep.deformedGroup) => planeMap b)
    (U' := fun i => (gluingMap hS w i).rep.domain) (pointTransfer hS w)
    (fun j => (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).toFun)
    (fun j => (discChart hS hQ j (w (S.piece j)).rep).toFun) (discTile hS hQ hdisc w) q

omit [Countable J] [∀ i, Countable (S.frame i).group] [MeasurableSpace J]
  [MeasurableSingletonClass J] [Fintype I] in
/-- A differential at the image is integrable on the tiles there. -/
theorem integrableOn_discTile (w : ∀ i, Space (S.frame i)) (φ : Differentials hS hQ hdisc w)
    (j : J) : IntegrableOn (φ (S.piece j)).val (discTile hS hQ hdisc w j) :=
  integrableOn_discSet hS (fun i => isTiling_fundamentalSet hS hQ hdisc (w i).rep)
    (φ := fun i => (φ i).val) (fun i => φ.mem i) j

omit [Countable J] [MeasurableSingletonClass J] [MeasurableSpace J] in
/-- The masses on the tiles sum to the norm. -/
theorem sum_mass_discTile (w : ∀ i, Space (S.frame i)) (φ : Differentials hS hQ hdisc w) :
    ∑ j, mass (φ (S.piece j)).val (discTile hS hQ hdisc w j) = ‖φ‖ := by
  classical
  rw [norm_differentials, ← Fintype.sum_fiberwise S.piece]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfin : ∀ j : {j // S.piece j = i}, ∫⁻ v in S.discSet j (w (S.piece j)).rep
      (fundamentalSet hS hQ hdisc (w (S.piece j)).rep), ‖(φ (S.piece j)).val v‖ₑ ≠ ⊤ := fun j =>
    (integrableOn_discTile hS hQ hdisc w φ j).2.ne
  rw [mass, integral_norm_eq_lintegral_enorm (φ.mem i).2.1.1,
    lintegral_eq_sum_discSet hS (fun i => isTiling_fundamentalSet hS hQ hdisc (w i).rep)
      (φ := fun i => (φ i).val) (fun i => φ.mem i) i,
    ENNReal.toReal_sum fun j _ => hfin j]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mass, integral_norm_eq_lintegral_enorm (integrableOn_discTile hS hQ hdisc w φ j).1]
    rfl

omit [∀ i, Countable (S.frame i).group] [MeasurableSpace J] [MeasurableSingletonClass J]
  [Fintype I] in
/-- The operator is the sum of the series of the transfers. -/
theorem gluingOperator_eq_sum_series [DecidableEq I] (w : ∀ i, Space (S.frame i))
    (φ : Differentials hS hQ hdisc (gluingMap hS w)) (i : I) :
    ∑ j with S.piece (S.τ j) = i, (pointTransfer hS w j).series (φ (S.piece j)).val =
      (isGlued_gluedRep hS w).glueSeries hS (fun i => (φ i).val) i := by
  rw [IsGlued.glueSeries, Finset.sum_subtype (p := fun j => S.piece (S.τ j) = i) _ (by simp)]
  convert Finset.sum_congr rfl ?_ using 2
  rintro ⟨j, rfl⟩ -
  rfl

/-- **The measures along one step.** -/
theorem pointMass_preimage_pointDescent_le (w : ∀ i, Space (S.frame i))
    (φ : Differentials hS hQ hdisc (gluingMap hS w)) (A : Set (J × ℍ)) :
    pointMass hS hQ hdisc (gluingMap hS w) φ (pointDescent hS hQ hdisc w ⁻¹' A) ≤
      pointMass hS hQ hdisc w (gluingOperator w φ) A +
        ENNReal.ofReal (‖φ‖ - ‖gluingOperator w φ‖) := by
  classical
  have := fun i => (w i).rep.countable_deformedGroup
  have := fun i => (gluingMap hS w i).rep.countable_deformedGroup
  have key := tileMass_preimage_descendDisc_le (pc := S.piece) (τ := S.τ)
    (T := fun i (b : (w i).rep.deformedGroup) => planeMap b) (U := fun i => (w i).rep.domain)
    (T' := fun i (b : (gluingMap hS w i).rep.deformedGroup) => planeMap b)
    (U' := fun i => (gluingMap hS w i).rep.domain) (d := pointTransfer hS w)
    (fun i => isTiling_fundamentalSet hS hQ hdisc (w i).rep)
    (fun i => isTiling_fundamentalSet hS hQ hdisc (gluingMap hS w i).rep)
    (fun j => (discChart hS hQ j (w (S.piece j)).rep).differentiableOn_toFun)
    (fun j => (discChart hS hQ j (w (S.piece j)).rep).injOn_toFun) (measurableSet_discTile hS hQ hdisc w)
    (fun j v hv => discImage_subset hS rfl hv.1) (discTile_subset_range hS hQ hdisc w)
    (ae_exists_mem_discTile hS hQ hdisc w)
    (fun j => (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).differentiableOn_toFun)
    (fun j => (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).injOn_toFun)
    (ψ := fun i => (φ i).val) (fun i => φ.mem i)
    (fun j => integrableOn_discTile hS hQ hdisc (gluingMap hS w) φ j) A
  have hD : (fun j => (pointTransfer hS w j).sourceSet
      (fundamentalSet hS hQ hdisc (gluingMap hS w (S.piece j)).rep)) =
      discTile hS hQ hdisc (gluingMap hS w) := rfl
  have hθ : ∀ i, ∑ j with S.piece (S.τ j) = i, (pointTransfer hS w j).series (φ (S.piece j)).val =
      (gluingOperator w φ i).val := fun i => by
    rw [gluingOperator_eq_sum_series hS hQ hdisc w φ i, gluingOperator_apply_val]
  have hmass : ∑ j, mass (φ (S.piece j)).val ((pointTransfer hS w j).sourceSet
      (fundamentalSet hS hQ hdisc (gluingMap hS w (S.piece j)).rep)) = ‖φ‖ :=
    sum_mass_discTile hS hQ hdisc (gluingMap hS w) φ
  simp only [hθ, hmass, ← norm_differentials] at key
  rw [hD] at key
  exact key

end Kleinian.Gluing.Setup
