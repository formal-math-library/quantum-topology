/-
The curves of gluing data in the charts of the deformed discs of their setting.
-/
import Canon.Lemmas.Kleinian.Gluing.ChartHom
import Canon.Lemmas.Kleinian.Gluing.Curves
import Canon.Lemmas.Kleinian.Gluing.DiscAction
import Canon.Lemmas.Kleinian.Gluing.MatrixLift
import Canon.Lemmas.Kleinian.Gluing.NormalisedStab

/-!
# The curve model of a setting

The stabilisers of the discs of orientation-preserving gluing data are, in the normalisation of a
setting, those of the discs of the setting, and so act at each point of the product of the spaces
of deformations in the charts of the deformed discs.  A torsion-free group of matrices of finite
index over each group is carried to matrices along a deformation, and from there into
`SL(2, ℝ)` by the chart.

## Main definitions

* `Kleinian.Gluing.Setup.IsLiftFamily`: torsion-free matrix groups over the groups.
* `Kleinian.Gluing.Setup.IsNormalisation.stabHom`: the stabilisers in the setting.
* `Kleinian.Gluing.Setup.IsNormalisation.curveModel`: the model.

## Main results

* `Kleinian.Gluing.Setup.IsLiftFamily.discrete`: the matrix groups are discrete.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint UpperHalfPlane
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller

namespace Kleinian.Gluing

variable {I J : Type*} {S : Setup I J}

/-- Torsion-free groups of matrices `K i` of finite index over the groups of a setting. -/
structure Setup.IsLiftFamily (S : Setup I J) (K : I → Subgroup SL(2, ℂ)) : Prop where
  /-- They lie over the groups. -/
  mem : ∀ i, ∀ g ∈ K i, (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ (S.frame i).group
  /-- They are torsion-free. -/
  torsionFree : ∀ i, ∀ g ∈ K i, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1
  /-- Their images have finite index. -/
  relIndex_ne_zero : ∀ i,
    ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (K i).subtype).range.relIndex
      (S.frame i).group ≠ 0

namespace Setup.IsLiftFamily

variable {K : I → Subgroup SL(2, ℂ)} (hK : S.IsLiftFamily K)

include hK in
/-- The groups map injectively onto their images. -/
theorem injective_coe (i : I) :
    Injective ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (K i).subtype) := fun g h e => by
  rcases eq_or_eq_neg_of_coe_eq e with he | he
  · exact Subtype.ext he
  · have hm : (g : SL(2, ℂ)) * (h : SL(2, ℂ))⁻¹ = -1 := by
      rw [show (g : SL(2, ℂ)) = -1 * h by rw [Subgroup.coe_subtype] at he; rw [he]; simp,
        mul_inv_cancel_right]
    have hne : (-1 : SL(2, ℂ)) ≠ 1 := fun e => by
      have := congrArg (fun A : SL(2, ℂ) => A 0 0) e
      norm_num at this
    exact absurd (hK.torsionFree i _ (hm ▸ mul_mem g.2 (inv_mem h.2)) 2 two_pos (by simp)) hne

/-- The inverse of the map onto the image. -/
def coeInv (i : I) :
    ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (K i).subtype).range →* K i :=
  (MonoidHom.ofInjective (hK.injective_coe i)).symm.toMonoidHom

/-- Its defining property. -/
theorem coe_coeInv (i : I)
    (a : ((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (K i).subtype).range) :
    ((hK.coeInv i a : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = a :=
  congrArg Subtype.val ((MonoidHom.ofInjective (hK.injective_coe i)).apply_symm_apply a)

include hK in
/-- They are discrete if the groups are. -/
theorem discrete (hdisc : ∀ i, DiscreteTopology (S.frame i).group) (i : I) :
    DiscreteTopology (K i) := by
  have := hdisc i
  exact DiscreteTopology.of_continuous_injective
    (f := fun g : K i => (⟨(g : SL(2, ℂ)), hK.mem i g g.2⟩ : (S.frame i).group))
    ((continuous_quotient_mk'.comp continuous_subtype_val).subtype_mk _)
    fun g h e => hK.injective_coe i (congrArg Subtype.val e)

/-- The lift of a deformation of a group. -/
def deformedLift (i : I) (z : Deformation (S.frame i)) : K i →* SL(2, ℂ) :=
  (exists_lift_deformation (hK.mem i) (hK.torsionFree i) z).choose

/-- Its properties. -/
theorem deformedLift_spec (i : I) (z : Deformation (S.frame i)) :
    Injective (hK.deformedLift i z) ∧
      (∀ g : K i, Conjugates z.map ((g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
        (hK.deformedLift i z g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) ∧
      (∀ g ∈ (hK.deformedLift i z).range, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1) ∧
      (DiscreteTopology (K i) → DiscreteTopology (hK.deformedLift i z).range) :=
  (exists_lift_deformation (hK.mem i) (hK.torsionFree i) z).choose_spec

end Setup.IsLiftFamily

namespace Setup.IsNormalisation

variable {ℋ : GluingData I J} {n : I → SL(2, ℂ)} {Φ : J → OnePoint ℂ ≃ₜ OnePoint ℂ}
  (hS : S.IsValid) (hN : S.IsNormalisation ℋ n Φ) (hop : ∀ i, ℋ.G i ≤ orientationPreserving)
  {y : J}

/-- An element of a stabiliser as a transformation of the group of the setting. -/
def stabMatrix (n : I → SL(2, ℂ)) (hop : ∀ i, ℋ.G i ≤ orientationPreserving) (y : J)
    (g : ℋ.stab y) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ :=
  ((n (ℋ.piece y) * (hop _ g.2.1).choose * (n (ℋ.piece y))⁻¹ : SL(2, ℂ)) :
    Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)

/-- Its value at a moved point. -/
theorem sphereMoebius_stabMatrix (g : ℋ.stab y) (u : OnePoint ℂ) :
    sphereMoebius (stabMatrix n hop y g) (moebiusAtInfinity (n (ℋ.piece y)) u) =
      moebiusAtInfinity (n (ℋ.piece y))
        (sphereMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) u) := by
  conv_rhs => rw [← (hop _ g.2.1).choose_spec, sphereMap_moebius]
  rw [stabMatrix, sphereMoebius_mk, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply,
    moebiusAtInfinity_mul]

include hS hN in
/-- The stabilisers lie in those of the setting. -/
theorem stabMatrix_mem (g : ℋ.stab y) : stabMatrix n hop y g ∈ S.discStab y := by
  have hmem : stabMatrix n hop y g ∈ (S.frame (S.piece y)).group := by
    rw [hN.piece_eq]
    exact (hN.mem_group _ _).2 (by rw [(hop _ g.2.1).choose_spec]; exact g.2.1)
  obtain ⟨z, hz, -⟩ := hS.exists_mem y
  obtain ⟨u, hu⟩ := (sphereMoebius (S.chart y)).surjective (z : OnePoint ℂ)
  have h1 : u ∈ S.translate y 1 := ⟨z, hz, by simp [hu]⟩
  have htr := hN.translate_one y
  rw [hN.piece_eq] at htr
  obtain ⟨v, hv, rfl⟩ := htr.subset h1
  refine (hS.precise y y rfl _ hmem ⟨_, h1, ?_⟩).2
  suffices h : sphereMoebius (stabMatrix n hop y g) (moebiusAtInfinity (n (ℋ.piece y)) v) ∈
      S.translate y 1 by
    simpa only [translate, mem_preimage, mul_one, map_mul, Equiv.Perm.mul_apply] using h
  rw [htr, sphereMoebius_stabMatrix]
  exact mem_image_of_mem _ ((mem_setStabiliser.1 g.2.2).subset (mem_image_of_mem _ hv))

/-- **The stabilisers in the setting.** -/
def stabHom (y : J) : ℋ.stab y →* S.discStab y :=
  MonoidHom.mk' (fun g => ⟨stabMatrix n hop y g, hN.stabMatrix_mem hS hop g⟩) fun g h =>
    Subtype.ext <| sphereMoebius_injective <| Equiv.ext fun p => by
      obtain ⟨u, rfl⟩ := (moebiusHomeomorph (n (ℋ.piece y))).surjective p
      simp only [Subgroup.coe_mul, map_mul, Equiv.Perm.mul_apply, moebiusHomeomorph_apply,
        sphereMoebius_stabMatrix]
      rw [sphereMap_mul]

/-- An element of the stabiliser is determined by its transformation. -/
theorem stabHom_injective (y : J) : Injective (stabHom hS hN hop y) := fun g h e =>
  Subtype.ext <| Deformation.sphereMap_injective <| funext fun u => by
    have e' : stabMatrix n hop y g = stabMatrix n hop y h := congrArg Subtype.val e
    have := congrArg (fun a => sphereMoebius a (moebiusAtInfinity (n (ℋ.piece y)) u)) e'
    simp only [sphereMoebius_stabMatrix] at this
    exact (moebiusHomeomorph (n (ℋ.piece y))).injective this

variable (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j))) {K : I → Subgroup SL(2, ℂ)}
  (hK : S.IsLiftFamily K)

/-- The elements that lift. -/
def liftable (K : I → Subgroup SL(2, ℂ)) (y : J) : Subgroup (ℋ.stab y) :=
  ((((QuotientGroup.mk' (Subgroup.center SL(2, ℂ))).comp (K (S.piece y)).subtype).range).comap
    (S.discStab y).subtype).comap (stabHom hS hN hop y)

/-- The lift of a liftable element to the group of matrices. -/
def liftHom (y : J) : liftable hS hN hop K y →* K (S.piece y) :=
  (hK.coeInv (S.piece y)).comp
    ((((S.discStab y).subtype.comp (stabHom hS hN hop y)).comp
      (liftable hS hN hop K y).subtype).codRestrict _ fun g => g.2)

/-- The lifted elements at a deformation. -/
def deformedHom (z : Deformation (S.frame (S.piece y))) :
    liftable hS hN hop K y →* SL(2, ℂ) :=
  (hK.deformedLift (S.piece y) z).comp (liftHom hS hN hop hK y)

/-- They are the deformed elements. -/
theorem conjugates_deformedHom (z : Deformation (S.frame (S.piece y)))
    (g : liftable hS hN hop K y) :
    Conjugates z.map (stabHom hS hN hop y g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      (deformedHom hS hN hop hK z g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  have h := (hK.deformedLift_spec (S.piece y) z).2.1 (liftHom hS hN hop hK y g)
  rwa [liftHom, MonoidHom.comp_apply, hK.coe_coeInv] at h

/-- They preserve the deformed disc. -/
theorem deformedHom_mem (z : Deformation (S.frame (S.piece y))) :
    ∀ b ∈ (deformedHom hS hN hop hK z).range, ∀ w ∈ S.discImage y z,
      b 1 0 * w + b 1 1 ≠ 0 ∧ moebiusMap b w ∈ S.discImage y z := by
  rintro _ ⟨g, rfl⟩ w hw
  obtain ⟨w', hw', he⟩ := sphereMoebius_mem_discImage hS (stabHom hS hN hop y g).2
    (conjugates_deformedHom hS hN hop hK z g) hw
  rw [sphereMoebius_mk] at he
  have hd := denom_ne_zero_of_ne_infty (he ▸ OnePoint.coe_ne_infty w')
  rw [moebiusAtInfinity_coe_of_ne hd, OnePoint.coe_eq_coe] at he
  exact ⟨hd, he ▸ hw'⟩

/-- The matrices of the lifted elements in the chart. -/
def chartLift (z : Deformation (S.frame (S.piece y))) : liftable hS hN hop K y →* SL(2, ℝ) :=
  (exists_chartHom (discChart hS hQ y z).differentiableOn_toFun (discChart hS hQ y z).injOn_toFun
    (discChart hS hQ y z).image_eq (deformedHom_mem hS hN hop hK z)).choose.comp
      (deformedHom hS hN hop hK z).rangeRestrict

/-- **The curve model**: the stabilisers in the charts of the deformed discs. -/
def curveModel : CurveModel ℋ (∀ i, Space (S.frame i)) where
  act w y g := discAct hS hQ (w (S.piece y)).rep (stabHom hS hN hop y g)
  sub y := liftable hS hN hop K y
  lift w y := chartLift hS hN hop hQ hK (w (S.piece y)).rep

end Setup.IsNormalisation

end Kleinian.Gluing
