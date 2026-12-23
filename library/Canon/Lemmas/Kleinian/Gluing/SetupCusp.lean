/-
The deep cusps of the discs of gluing data have small mass.
-/
import Canon.Lemmas.Kleinian.Gluing.MatrixLift
import Canon.Lemmas.Kleinian.Gluing.SetupShort
import Canon.Lemmas.Kleinian.Gluing.StepCusp

/-!
# Deep cusps of the discs

At each point of the product of the spaces, torsion-free groups of matrices over the deformed
groups cut out subgroups of bounded index in the stabilisers of the discs.  Where a curve model
acts by elements of these subgroups, its deep points are deep cusps of the stabilisers read in the
charts of the discs, so they carry little of the mass of a differential of norm at most one.

## Main results

* `Kleinian.Gluing.Setup.exists_deepPoints_le`: the bound.
-/

open Complex Function Hyperbolic MeasureTheory Metric Set
open Kleinian.Deformation Kleinian.PoincareSeries Kleinian.Teichmueller Kleinian.Skinning
  Kleinian.QuadraticDifferential
open scoped ENNReal UpperHalfPlane MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- A matrix gives the map of the plane of its class. -/
theorem planeMap_mk (m : SL(2, ℂ)) :
    planeMap (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = moebiusMap m := by
  funext z
  rcases eq_or_eq_neg_of_coe_eq
    (QuotientGroup.out_eq' (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) with e | e
  · rw [planeMap, e]
  · rw [planeMap, e]
    show moebiusMap (-m) z = moebiusMap m z
    simp only [moebiusMap, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_mul]
    rw [← neg_div_neg_eq]
    ring_nf

namespace Setup

attribute [local instance] Deformation.countable_deformedGroup

variable {I J : Type*} {S : Setup I J} [Fintype I] [Fintype J]
  [∀ i, Countable (S.frame i).group] {hS : S.IsValid}
  {hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j))}
  {hdisc : ∀ i, DiscreteTopology (S.frame i).group}
  [MeasurableSpace J] [MeasurableSingletonClass J] {𝒢 : GluingData I J}
  {Φ : CurveModel 𝒢 (∀ i, Space (S.frame i))}

/-- **The deep cusps of the discs.**  Let the subgroups of the curve model be lifted by `L` into
torsion-free groups `Γ₀` of matrices over the deformed groups, of index at most `N` in the
stabilisers of the discs, and act in the charts of the discs by their matrices.  Then for every
`κ` the points deep enough in the cusps have mass at most `κ` for all differentials of norm at
most one. -/
theorem exists_deepPoints_le (Γ₀ : (∀ i, Space (S.frame i)) → I → Subgroup SL(2, ℂ))
    (hΓtf : ∀ w i, ∀ g ∈ Γ₀ w i, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1)
    {N : ℕ} (hindex : ∀ w j,
      (((Γ₀ w (S.piece j)).map (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))).comap
        ((w (S.piece j)).rep.deformedGroup.subtype.comp
          (S.discGroup j (w (S.piece j)).rep).subtype)).index ∈ Set.Icc 1 N)
    (L : (∀ i, Space (S.frame i)) → ∀ j, Φ.sub j →* SL(2, ℂ)) (hLinj : ∀ w j, Injective (L w j))
    (hLrange : ∀ w j, (L w j).range = stabiliserLift (w (S.piece j)).rep (Γ₀ w (S.piece j)) j)
    (hLh : ∀ w j (g : Φ.sub j) (v : ℍ),
      moebiusMap (L w j g) ((discChart hS hQ j (w (S.piece j)).rep).toFun v) =
        (discChart hS hQ j (w (S.piece j)).rep).toFun (Φ.act w j g v : ℍ)) :
    ∀ κ > 0, ∃ δ₀ > 0, ∀ w (φ : Differentials hS hQ hdisc w), ‖φ‖ ≤ 1 →
      pointMass hS hQ hdisc w φ (Φ.deepPoints w δ₀) ≤ ENNReal.ofReal κ := by
  intro κ hκ
  obtain ⟨δ₀, hδ₀, hdeep⟩ := exists_deepCusps_discs_le.{_, 0} J N hκ
  refine ⟨δ₀, hδ₀, fun w φ hφ => ?_⟩
  set V : J → Set ℂ := fun j => S.discImage j (w (S.piece j)).rep
  set h : J → ℂ → ℂ := fun j => (discChart hS hQ j (w (S.piece j)).rep).toFun
  set T : ∀ j, S.discGroup j (w (S.piece j)).rep → ℂ → ℂ := fun j b =>
    planeMap ((b : (w (S.piece j)).rep.deformedGroup) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
  have hh : ∀ j, DifferentiableOn ℂ (h j) {z : ℂ | 0 < z.im} := fun j =>
    (discChart hS hQ j _).differentiableOn_toFun
  have hinj : ∀ j, InjOn (h j) {z : ℂ | 0 < z.im} := fun j => (discChart hS hQ j _).injOn_toFun
  have himage : ∀ j, h j '' {z : ℂ | 0 < z.im} = V j := fun j => (discChart hS hQ j _).image_eq
  have htile : ∀ j, IsTiling (T j) (V j) (discTile hS hQ hdisc w j) := fun j =>
    isTiling_subgroup (isTiling_fundamentalSet hS hQ hdisc _) (S.discGroup j _)
      (isOpen_discImage hS) (discImage_subset hS rfl)
      (fun b hb v hv => (mem_discImage_iff hS hb (discImage_subset hS rfl hv)).2 hv)
      (isComplement_discReps S j _)
  choose act _ _ _ hsmul _ using fun j => exists_chartAction (hh j) (hinj j) (himage j) (htile j)
  set K : ∀ j, Subgroup (S.discGroup j (w (S.piece j)).rep) := fun j =>
    ((Γ₀ w (S.piece j)).map (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))).comap
      ((w (S.piece j)).rep.deformedGroup.subtype.comp (S.discGroup j (w (S.piece j)).rep).subtype)
  have : ∀ j, (K j).FiniteIndex := fun j => ⟨Nat.one_le_iff_ne_zero.1 (hindex w j).1⟩
  -- the subgroups are torsion free
  have htf : ∀ j, ∀ a ∈ K j, IsOfFinOrder a → a = 1 := fun j a ha hfin => by
    obtain ⟨g, hg, hga⟩ := ha
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    have h1 : ((g ^ n : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
        ((1 : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
      show QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) (g ^ n) =
        QuotientGroup.mk' (Subgroup.center SL(2, ℂ)) 1
      rw [map_pow, hga, ← map_pow, hpow, map_one, map_one]
    have h2 : g ^ (n * 2) = 1 := by
      rw [pow_mul]
      rcases eq_or_eq_neg_of_coe_eq h1 with e | e <;> simp [e]
    rw [hΓtf w _ g hg _ (Nat.mul_pos hn two_pos) h2, map_one] at hga
    exact Subtype.ext (Subtype.ext hga.symm)
  have hmass : ∀ j, ∫⁻ τ in (fun τ : ℍ => h j τ) ⁻¹' discTile hS hQ hdisc w j,
      chartDensity (h j) (‖(φ (S.piece j)).val ·‖ₑ) τ ≤ 1 := fun j => by
    have := fun i => (w i).rep.countable_deformedGroup
    have hD := measurableSet_discTile hS hQ hdisc w j
    rw [setLIntegral_chartDensity (hh j) (hinj j)
      (measurable_of_mem_invariantDifferentials
        (isTiling_fundamentalSet hS hQ hdisc _).isOpen (φ.mem _)).enorm
      ((continuous_chart (hh j)).measurable hD),
      image_preimage_eq_of_subset (discTile_subset_range hS hQ hdisc w j),
      ← ofReal_integral_norm_eq_lintegral_enorm (integrableOn_discTile hS hQ hdisc w φ j)]
    refine ENNReal.ofReal_le_one.2 (le_trans ?_ ((sum_mass_discTile hS hQ hdisc w φ).le.trans hφ))
    exact Finset.single_le_sum (f := fun j => mass (φ (S.piece j)).val (discTile hS hQ hdisc w j))
      (fun j _ => mass_nonneg _ _) (Finset.mem_univ j)
  obtain ⟨-, hle⟩ := hdeep (fun j => S.discGroup j (w (S.piece j)).rep) T V
    (discTile hS hQ hdisc w) h (fun j => (φ (S.piece j)).val) K (fun j => (hindex w j).2) htf
    htile hh hinj himage hsmul
    (fun j => (φ.mem (S.piece j)).1.mono (discImage_subset hS rfl))
    (fun j a z hz => (φ.mem (S.piece j)).2.2.1 _ z (discImage_subset hS rfl hz)) hmass
  refine (measure_mono ?_).trans hle
  rintro ⟨j, τ⟩ ⟨g, hg, hinf, hd⟩
  have hmem : L w j g ∈ stabiliserLift (w (S.piece j)).rep (Γ₀ w (S.piece j)) j :=
    hLrange w j ▸ ⟨g, rfl⟩
  obtain ⟨hgΓ, b, hb, hbL⟩ := hmem
  let a : K j := ⟨⟨b, hb⟩, L w j g, hgΓ, hbL.symm⟩
  have hact : ∀ v : ℍ, (a • v : ℍ) = Φ.act w j g v := fun v => UpperHalfPlane.ext <| by
    refine hinj j (a • v).im_pos (Φ.act w j g v).im_pos ((hsmul j a v).trans ?_)
    show planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (h j v) = _
    rw [show (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      (L w j g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) from hbL, planeMap_mk]
    exact hLh w j g v
  refine ⟨a, fun e => hg (hLinj w j ?_), fun c hc => ?_, by rwa [hact]⟩
  · rw [map_one]
    have hb1 : b = 1 := congrArg (fun x : K j => ((x : S.discGroup j (w (S.piece j)).rep) :
      (w (S.piece j)).rep.deformedGroup)) e
    rw [hb1, map_one] at hbL
    refine hΓtf w _ _ hgΓ 2 two_pos ?_
    rcases eq_or_eq_neg_of_coe_eq (hbL.symm.trans (QuotientGroup.mk_one _).symm) with e' | e' <;>
      simp [e']
  · obtain ⟨v, hv⟩ := hinf c hc
    exact ⟨v, by rwa [hact]⟩

end Setup

end Kleinian.Gluing

end
