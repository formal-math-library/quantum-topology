/-
The short curves of one step of the gluing map.
-/
import Canon.Lemmas.Kleinian.Gluing.NonElementary
import Canon.Lemmas.Kleinian.Gluing.SetupPoints
import Canon.Lemmas.Kleinian.Gluing.SetupShortBelow
import Canon.Lemmas.Kleinian.Gluing.ShortPlane

/-!
# The short curves of one step

At a point of the product of the spaces the form of each disc at the image is seen in a plane
domain, the exterior of the partner.  Below a typical point there the subgroup of the disc that the
curve model uses has a short element of positive translation length, unless the point below is deep
in a cusp.  So curves as short as one likes pass at bounded distance below almost all points.

## Main definitions

* `Kleinian.Gluing.Setup.StepPlane`: a disc at the image seen beside the partner.

## Main results

* `Kleinian.Gluing.Setup.exists_short_setup`: the short curves.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open Kleinian.Deformation Kleinian.PoincareSeries Kleinian.Teichmueller Kleinian.Skinning
  Kleinian.SubgroupTranslates
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups Pointwise OnePoint ComplexConjugate

noncomputable section

namespace Kleinian.Gluing.Setup

attribute [local instance] Deformation.countable_deformedGroup

variable {I J : Type*} {S : Setup I J} [Fintype I] [Fintype J]
  [∀ i, Countable (S.frame i).group] (hS : S.IsValid)
  (hQ : ∀ j, Nonempty (QuasidiscChart (S.disc j)))
  (hdisc : ∀ i, DiscreteTopology (S.frame i).group)

/-- The part of a group of matrices over a deformed group that lies over the stabiliser of a
disc. -/
def stabiliserLift {i : I} (x : Deformation (S.frame i)) (Γ₀ : Subgroup SL(2, ℂ)) (j : J) :
    Subgroup SL(2, ℂ) :=
  Γ₀ ⊓ ((S.discGroup j x).map x.deformedGroup.subtype).comap
    (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))

/-- The disc `j` at the image of `w`, with the form `φ`, seen in a plane domain `V` beside the
image of the partner at `w`: the Möbius map `c` sends the part of the domain outside the partner
into `V`, where `h` gives each point the coordinate of the disc; `T` is the stabiliser of the
partner, tiling `V` by `D`, and `ψ` and `ν` are the form and a coefficient of small loss. -/
structure StepPlane (w : ∀ i, Space (S.frame i))
    (φ : Differentials hS hQ hdisc (gluingMap hS w)) (j : J) (A : ℝ≥0∞) (η : ℝ) (c : SL(2, ℂ))
    (V D : Set ℂ) (h : ℂ → ℂ)
    (T : S.discGroup (S.τ j) (w (S.piece (S.τ j))).rep → ℂ → ℂ) (ψ ν : ℂ → ℂ) : Prop where
  /-- The part outside the partner goes into `V`. -/
  mapsTo : ∀ v ∈ (w (S.piece (S.τ j))).rep.domain \
    S.discImage (S.τ j) (w (S.piece (S.τ j))).rep, c 1 0 * v + c 1 1 ≠ 0 ∧ moebiusMap c v ∈ V
  /-- A point there has the coordinate of the point of the disc above it. -/
  chart_eq : ∀ v ∈ (w (S.piece (S.τ j))).rep.domain \
    S.discImage (S.τ j) (w (S.piece (S.τ j))).rep, ∀ τ : ℍ,
      (pointTransfer hS w j).map v =
        (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).toFun τ →
      moebiusMap c v = h τ
  /-- The tiling. -/
  isTiling : IsTiling T V D
  /-- Matrices over the stabiliser act on `V` as it does. -/
  apply_eq : ∀ (a : S.discGroup (S.τ j) (w (S.piece (S.τ j))).rep) (m : SL(2, ℂ)),
    (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      (a : (w (S.piece (S.τ j))).rep.deformedGroup) →
    ∀ z ∈ V, (c * m * c⁻¹) 1 0 * z + (c * m * c⁻¹) 1 1 ≠ 0 ∧
      moebiusMap (c * m * c⁻¹) z = T a z
  /-- The chart is holomorphic. -/
  differentiableOn_chart : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}
  /-- The chart is injective. -/
  injOn_chart : InjOn h {z : ℂ | 0 < z.im}
  /-- It is onto. -/
  image_chart : h '' {z : ℂ | 0 < z.im} = V
  /-- The area. -/
  area : volume ((fun τ : ℍ => h τ) ⁻¹' D) ≤ A
  /-- The form is holomorphic. -/
  differentiableOn : DifferentiableOn ℂ ψ V
  /-- It is automorphic. -/
  pullback_eq : ∀ a, ∀ z ∈ V, pullback (T a) ψ z = ψ z
  /-- Its mass on the tile is at most one. -/
  mass_le : ∫⁻ z in D, ‖ψ z‖ₑ ≤ 1
  /-- The coefficient is measurable. -/
  measurable : Measurable ν
  /-- It has modulus at most one. -/
  norm_le : ∀ z, ‖ν z‖ ≤ 1
  /-- It is invariant under the stabiliser. -/
  invariant : ∀ a, ∀ᵐ z, z ∈ V → ν (T a z) * conj (deriv (T a) z) = ν z * deriv (T a) z
  /-- It is invariant under the deformed group. -/
  invariant_group : ∀ m : SL(2, ℂ),
    (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ (w (S.piece (S.τ j))).rep.deformedGroup →
      ν =ᵐ[volume] beltramiPullback (c * m * c⁻¹) ν
  /-- The loss. -/
  loss_le : ∫⁻ z in D, ENNReal.ofReal (‖ψ z‖ - (ν z * ψ z).re) ≤ ENNReal.ofReal η
  /-- The mass of the points of the disc is that in `V`. -/
  mass_image_le : ∀ B : Set ℍ, MeasurableSet B →
    ∫⁻ z in (fun τ : ℍ => (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).toFun τ) '' B ∩
        discTile hS hQ hdisc (gluingMap hS w) j, ‖(φ (S.piece j)).val z‖ₑ ≤
      ∫⁻ z in (fun τ : ℍ => h τ) '' B ∩ D, ‖ψ z‖ₑ

variable {hS hQ hdisc} [MeasurableSpace J] [MeasurableSingletonClass J] {𝒢 : GluingData I J}
  {Φ : CurveModel 𝒢 (∀ i, Space (S.frame i))} {A : ℝ≥0∞}

/-- **The short curves of one step.**  Let the curve model have subgroups of the stabilisers with
area at most `A`, lifted by `L` into normal torsion-free discrete groups `Γ₀` of matrices over the
deformed groups, in which the stabiliser of a disc is never all in that of another translate, and
let its deep cusps carry little mass and each disc be seen beside its partner.  Then, below all
but little of the mass, some curve as short as one likes passes at bounded distance. -/
theorem exists_short_setup (hΦ : Φ.IsValid A) (hA : A ≠ ⊤)
    (hlox : ∀ w j (g : Φ.sub j), (∃ e > 0, ∀ v, e ≤ dist v (Φ.act w j g v)) →
      IsLoxodromic (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace))
    (hcusp : ∀ κ > 0, ∃ δ₀ > 0, ∀ w (φ : Differentials hS hQ hdisc w), ‖φ‖ ≤ 1 →
      pointMass hS hQ hdisc w φ (Φ.deepPoints w δ₀) ≤ ENNReal.ofReal κ)
    (Γ₀ : (∀ i, Space (S.frame i)) → I → Subgroup SL(2, ℂ))
    (hΓdisc : ∀ w i, DiscreteTopology (Γ₀ w i))
    (hΓtf : ∀ w i, ∀ g ∈ Γ₀ w i, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1)
    (hΓmem : ∀ w i, ∀ g ∈ Γ₀ w i,
      (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ (w i).rep.deformedGroup)
    (hnormal : ∀ w i (m : SL(2, ℂ)),
      (m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ (w i).rep.deformedGroup →
        ∀ g ∈ Γ₀ w i, m * g * m⁻¹ ∈ Γ₀ w i)
    {N : ℕ} (hindex : ∀ w j,
      (((Γ₀ w (S.piece j)).map (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))).comap
        ((w (S.piece j)).rep.deformedGroup.subtype.comp
          (S.discGroup j (w (S.piece j)).rep).subtype)).index ∈ Set.Icc 1 N)
    (L : (∀ i, Space (S.frame i)) → ∀ j, Φ.sub j →* SL(2, ℂ)) (hLinj : ∀ w j, Injective (L w j))
    (hLrange : ∀ w j, (L w j).range = stabiliserLift (w (S.piece j)).rep (Γ₀ w (S.piece j)) j)
    (hLh : ∀ w j (g : Φ.sub j) (v : ℍ),
      moebiusMap (L w j g) ((discChart hS hQ j (w (S.piece j)).rep).toFun v) =
        (discChart hS hQ j (w (S.piece j)).rep).toFun (Φ.act w j g v : ℍ))
    (hout : ∀ w j k (b : (w (S.piece j)).rep.deformedGroup), S.piece k = S.piece j →
      (∃ u ∈ (w (S.piece j)).rep.domain \ S.discImage j (w (S.piece j)).rep,
        planeMap (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) u ∈
          S.discImage k (w (S.piece j)).rep) →
      ∃ a ∈ stabiliserLift (w (S.piece j)).rep (Γ₀ w (S.piece j)) j,
        (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out * a *
          (b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ).out⁻¹ ∉
            stabiliserLift (w (S.piece j)).rep (Γ₀ w (S.piece j)) k)
    (hplane : ∀ w (φ : Differentials hS hQ hdisc (gluingMap hS w)) (j : J) (η : ℝ), ‖φ‖ ≤ 1 →
      ‖φ‖ - ‖gluingOperator w φ‖ ≤ η →
      ∃ c V D h T ψ ν, StepPlane hS hQ hdisc w φ j A η c V D h T ψ ν) :
    ∀ D ≥ (0 : ℝ), ∀ κ > 0, ∀ ε > 0, ∃ R : ℝ, ∃ η > 0,
      ∀ w (φ : Differentials hS hQ hdisc (gluingMap hS w)), dist w (gluingMap hS w) ≤ D →
        ‖φ‖ ≤ 1 → ‖φ‖ - ‖gluingOperator w φ‖ < η →
        ∃ B, pointMass hS hQ hdisc (gluingMap hS w) φ B ≤ ENNReal.ofReal κ ∧
          ∀ q ∉ B, ∃ c, Φ.length w c < ε ∧ Φ.Near w R (pointDescent hS hQ hdisc w q) c := by
  intro D _ κ hκ ε hε
  have := fun i => hS.countable i
  refine CurveModel.exists_short_step Φ (T := gluingMap hS)
    (θ := fun w => gluingOperator w) (fun w φ => pointMass hS hQ hdisc w φ)
    (fun w => pointDescent hS hQ hdisc w) (fun w φ => norm_gluingOperator_le φ)
    (fun w φ B => pointMass_preimage_pointDescent_le hS hQ hdisc w φ B) hΦ.isometry hlox hcusp
    (D := D) ?_ hκ hε
  intro κ' hκ' δ hδ δ₀ hδ₀
  set n : ℝ := Fintype.card J + 1 with hn
  have hn0 : 0 < n := by positivity
  obtain ⟨R, η, hη, hshort⟩ := exists_short_plane.{0} (κ := (κ' / n).toNNReal)
    (Real.toNNReal_pos.2 (div_pos hκ' hn0)).ne' hA N hδ hδ₀
  refine ⟨R, η, hη, fun w φ _ hφ hloss => ?_⟩
  choose c V D' h T ψ ν hP using fun j => hplane w φ j η hφ hloss.le
  have key : ∀ j, ∃ B : Set ℍ, MeasurableSet B ∧
      ∫⁻ z in (fun τ : ℍ => h j τ) '' B ∩ D' j, ‖ψ j z‖ₑ ≤ ((κ' / n).toNNReal : ℝ≥0∞) ∧
      ∀ τ ∉ B, ∀ q', Descends (pc := S.piece) (τ := S.τ)
            (T := fun i (b : (w i).rep.deformedGroup) => planeMap b)
            (U := fun i => (w i).rep.domain)
            (T' := fun i (b : (gluingMap hS w i).rep.deformedGroup) => planeMap b)
            (U' := fun i => (gluingMap hS w i).rep.domain) (pointTransfer hS w)
            (fun j => (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).toFun)
            (fun j => (discChart hS hQ j (w (S.piece j)).rep).toFun)
            (discTile hS hQ hdisc w) (j, τ) q' →
          q' ∉ Φ.deepPoints w δ₀ → ∃ g : Φ.sub q'.1,
            (∃ e > 0, ∀ v, e ≤ dist v (Φ.act w q'.1 g v)) ∧
              ∃ v, dist q'.2 v ≤ R ∧ dist v (Φ.act w q'.1 g v) ≤ δ := by
    intro j
    set x := (w (S.piece (S.τ j))).rep
    have hP := hP j
    set K := ((Γ₀ w (S.piece (S.τ j))).map (QuotientGroup.mk' (Subgroup.center SL(2, ℂ)))).comap
      (x.deformedGroup.subtype.comp (S.discGroup (S.τ j) x).subtype)
    set cc := (MulAut.conj (c j)).toMonoidHom
    have hK := hindex w (S.τ j)
    have : K.FiniteIndex := ⟨Nat.one_le_iff_ne_zero.1 hK.1⟩
    have hdiscΓ : DiscreteTopology ((Γ₀ w (S.piece (S.τ j))).map cc) := by
      have := hΓdisc w (S.piece (S.τ j))
      exact Hyperbolic.Jorgensen.discreteTopology_map_conj _ _
    have htfΓ : ∀ g ∈ (Γ₀ w (S.piece (S.τ j))).map cc, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1 := by
      rintro _ ⟨g, hg, rfl⟩ m hm hpow
      rw [← map_pow, ← map_one cc] at hpow
      rw [hΓtf w _ g hg m hm ((MulAut.conj (c j)).injective hpow), map_one]
    obtain ⟨B, hBm, hBκ, hB⟩ := hshort _ hdiscΓ htfΓ (S.discGroup (S.τ j) x) (T j) (V j) (D' j)
      (h j) (ψ j) (ν j) K ((stabiliserLift x (Γ₀ w (S.piece (S.τ j))) (S.τ j)).map cc)
      (Subgroup.map_mono inf_le_left) hK.2 hP.isTiling
      (fun a ha ha1 => by
        obtain ⟨m, hm, hma⟩ := ha
        refine ⟨cc m, ⟨m, ⟨hm, ⟨a, a.2, hma.symm⟩⟩, rfl⟩, fun e => ha1 ?_,
          fun z hz => (hP.apply_eq a m hma z hz).2⟩
        rw [(MulAut.conj (c j)).injective (e.trans (map_one cc).symm)] at hma
        exact Subtype.ext (Subtype.ext hma.symm))
      (by
        rintro _ ⟨m, ⟨-, a, ha, hma⟩, rfl⟩ z hz
        obtain ⟨hd, he⟩ := hP.apply_eq ⟨a, ha⟩ m hma.symm z hz
        exact ⟨hd, by rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, he]; exact
          hP.isTiling.mapsTo ⟨a, ha⟩ hz⟩)
      hP.differentiableOn_chart hP.injOn_chart hP.image_chart hP.area hP.differentiableOn
      hP.pullback_eq hP.mass_le hP.measurable hP.norm_le hP.invariant
      (by rintro _ ⟨m, hm, rfl⟩; exact hP.invariant_group m (hΓmem w _ m hm)) hP.loss_le
    refine ⟨B, hBm, hBκ, fun τ hτ q' hq hdeep => ?_⟩
    obtain ⟨k, σ⟩ := q'
    obtain ⟨hk, g, u, hu, hmap, hgu, -⟩ := hq
    -- the action and the domain of the subgroup of the disc below
    let act : MulAction (Φ.sub k) ℍ :=
      { smul := fun a v => Φ.act w k a v
        one_smul := fun v => hΦ.act_one w k v
        mul_smul := fun a b v => hΦ.act_mul w k a b v }
    obtain ⟨F, hF, hFA⟩ := hΦ.area w k
    let e := MonoidHom.ofInjective (hΦ.lift_injective w k)
    have hF' := hF.preimage_of_equiv (f := id) (Measure.QuasiMeasurePreserving.id _)
      (e := e.symm) e.symm.bijective fun a v => by
        obtain ⟨a, rfl⟩ := e.surjective a
        rw [e.symm_apply_apply]
        exact (hΦ.lift_smul w k a v).symm
    have := hΦ.discrete w k
    have hnc : ∃ a b : Φ.sub k, ¬Commute a b := by
      obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := exists_not_commute (Γ := (Φ.lift w k).range) (by
        rintro _ ⟨a, rfl⟩ m hm hpow
        rw [← map_pow, ← map_one (Φ.lift w k)] at hpow
        have := isOfFinOrder_iff_pow_eq_one.2
          ⟨m, hm, congrArg Subtype.val (hΦ.lift_injective w k hpow)⟩
        rw [show a = 1 from Subtype.ext ((hΦ.good k a a.2).2 this), map_one]) hF
        (ne_top_of_le_ne_top hA hFA)
      exact ⟨a, b, fun hc => hab (hc.map _)⟩
    dsimp only at hk g hgu hmap hu
    have hkim : (discChart hS hQ k (w (S.piece k)).rep).toFun '' {z : ℂ | 0 < z.im} =
        S.discImage k (w (S.piece k)).rep := (discChart hS hQ k _).image_eq
    have himage : (discChart hS hQ k (w (S.piece k)).rep).toFun '' {z : ℂ | 0 < z.im} =
        S.discImage k x := by
      rw [hkim]
      show S.discImage k (w (S.piece k)).rep = S.discImage k (w (S.piece (S.τ j))).rep
      rw [hk]
    have hrange : (L w k).range = stabiliserLift x (Γ₀ w (S.piece (S.τ j))) k := by
      rw [hLrange w k]
      show stabiliserLift (w (S.piece k)).rep (Γ₀ w (S.piece k)) k =
        stabiliserLift (w (S.piece (S.τ j))).rep (Γ₀ w (S.piece (S.τ j))) k
      rw [hk]
    obtain ⟨a, ha, ha'⟩ := hout w (S.τ j) k g hk
      ⟨u, hu, himage ▸ hgu ▸ mem_image_of_mem _ σ.im_pos⟩
    exact exists_short_below hS rfl hk (Γ₀ := Γ₀ w (S.piece (S.τ j))) (c j)
      (hB τ hτ) (hnormal w _) (hΓmem w _) hP.mapsTo hu (hP.chart_eq u hu τ hmap)
      (discChart hS hQ k _).differentiableOn_toFun (discChart hS hQ k _).injOn_toFun himage hgu
      (L w k) (hLinj w k) (fun a => by
        have := hrange ▸ (show L w k a ∈ (L w k).range from ⟨a, rfl⟩)
        exact this.1)
      (fun a ha hm => hrange ▸ ⟨ha, hm⟩)
      (fun a v => by
        obtain ⟨-, b, -, hb⟩ := hrange ▸ (show L w k a ∈ (L w k).range from ⟨a, rfl⟩)
        have hne := x.sphereMoebius_ne_infty b.2 (discImage_subset hS hk
          (himage.subset (mem_image_of_mem _ v.im_pos)))
        refine denom_ne_zero_of_ne_infty ?_
        rw [← sphereMoebius_mk]
        exact (congrArg (fun e => sphereMoebius e _) hb) ▸ hne)
      (hLh w k)
      (fun a => ⟨Φ.lift w k a, fun v => (hΦ.lift_smul w k a v).symm⟩)
      ⟨a, ha.1, ⟨a, ha, rfl⟩, fun h' => ha' (hrange ▸ h')⟩ hnc hF' hFA hdeep
  choose B hBm hBκ hB using key
  refine ⟨{q | q.2 ∈ B q.1} ∪ {q | ¬ Descends (pc := S.piece) (τ := S.τ)
      (T := fun i (b : (w i).rep.deformedGroup) => planeMap b) (U := fun i => (w i).rep.domain)
      (T' := fun i (b : (gluingMap hS w i).rep.deformedGroup) => planeMap b)
      (U' := fun i => (gluingMap hS w i).rep.domain) (pointTransfer hS w)
      (fun j => (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).toFun)
      (fun j => (discChart hS hQ j (w (S.piece j)).rep).toFun)
      (discTile hS hQ hdisc w) q (pointDescent hS hQ hdisc w q)}, ?_, fun q hq hdeep => ?_⟩
  · refine (measure_union_le _ _).trans ((add_le_add ((tileMass_setOf_mem_le
      (fun j => (discChart hS hQ j _).differentiableOn_toFun)
      (fun j => (discChart hS hQ j _).injOn_toFun) (measurableSet_discTile hS hQ hdisc _)
      (fun j => measurable_of_mem_invariantDifferentials
        (isTiling_fundamentalSet hS hQ hdisc _).isOpen (φ.mem _)) hBm).trans
      (ENNReal.tsum_le_tsum fun j => ((hP j).mass_image_le _ (hBm j)).trans (hBκ j)))
      (le_of_eq (b := 0) ?_)).trans ?_)
    · have := fun i => (w i).rep.countable_deformedGroup
      exact tileMass_not_descends (pc := S.piece) (τ := S.τ)
        (T := fun i (b : (w i).rep.deformedGroup) => planeMap b) (U := fun i => (w i).rep.domain)
        (T' := fun i (b : (gluingMap hS w i).rep.deformedGroup) => planeMap b)
        (U' := fun i => (gluingMap hS w i).rep.domain) (d := pointTransfer hS w)
        (fun i => isTiling_fundamentalSet hS hQ hdisc (gluingMap hS w i).rep)
        (h := fun j => (discChart hS hQ j (w (S.piece j)).rep).toFun)
        (discTile_subset_range hS hQ hdisc w) (ae_exists_mem_discTile hS hQ hdisc w)
        (fun j => (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).differentiableOn_toFun)
        (fun j => (discChart hS hQ j (gluingMap hS w (S.piece j)).rep).injOn_toFun)
        (ψ := fun i => (φ i).val) (fun i => φ.mem i)
    rw [add_zero, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ENNReal.ofNNReal_toNNReal, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_div_assoc', div_le_iff₀ hn0, hn]
    nlinarith
  · simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hq
    exact hB q.1 q.2 hq.1 _ hq.2 hdeep

end Kleinian.Gluing.Setup
