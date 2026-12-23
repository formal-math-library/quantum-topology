/-
Automorphisms of bifold bundles as symmetries of slices.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Symmetry
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TrajectoryOperator
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Bordism

/-!
# Automorphisms as symmetries

A group of automorphisms of a marked bundle which acts freely on the critical connections acts on
their classes.  The automorphisms are free symmetries of the slice over the orbifold, and they are
closed under composites up to gauge transformations.

## Main results

* `isTurn_turn`: an automorphism of the bundle over the orbifold.
* `IsSymmetryGroup.exists_symmetries`: **the symmetries of the slice**.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.BifoldConnection
open FarTopology.Excision.FrameHolonomy (isBundleIso_star mul_star_of_isRotation)
open FarTopology.Excision.ParallelFrame (unit_mul_star)
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)
open FurtherProofs.InstantonKnot.Official (quaternionTurn_mul_apply quaternionTurn_of_lifts
  quaternionTurn_one)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Turn

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {K : Set M} [CompactSpace M] [T2Space M] {A : BifoldAtlas n I M K}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A} (hB : P.IsConnection B) {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ)

include hτ

omit [CompactSpace M] [T2Space M] in
/-- The connection which an automorphism carries to a given one. -/
private theorem carries_carriedForm_star :
    Carries τ (carriedForm (fun i x => star (τ i x)) B) B := by
  have hσ := isBundleIso_star hτ
  have h := carries_symm hσ.1 hσ.2.1 (carries_carriedForm hσ (B := B))
  simpa only [star_star] using h

/-- **An automorphism** of the bundle over the orbifold. -/
theorem isTurn_turn : (quaternionBundle g ho hA hB).IsTurn (quaternionBundle g ho hA hB) (turn τ)
    (toForm g hA (carriedForm (fun i x => star (τ i x)) B - B)) :=
  (isBundleMap_turn g ho hA hB hB hτ (isConnection_carriedForm (isBundleIso_star hτ) hB)
    (carries_carriedForm_star hτ)).isTurn

/-- The connections which correspond. -/
theorem carry_toForm {D D' : FrameOneForm A} (hD : P.IsConnection D) (hD' : P.IsConnection D')
    (h : Carries τ D D') :
    (isTurn_turn g ho hA hB hτ).carry (toForm g hA (D' - B)) = toForm g hA (D - B) :=
  ((toForm_sub_eq g hA hτ (isConnection_carriedForm (isBundleIso_star hτ) hB) hB hD'
    (carries_carriedForm_star hτ) hD).1 h).symm

end Turn

variable {N : BifoldSlice} {S : SliceTerm N.quaternions} {U w : Set N.Space}
  {π : InstantonWeb.Perturbation N.atlas U w} {L : SpinLift N.bundle (U \ (N.singular ∪ w))}
  {𝔗 : Set (FrameZeroForm N.atlas)} (h : IsSymmetryGroup N.metric π L 𝔗)
  (hS : IsTermOf N.metric N.isOriented N.convex_domain π L N.isConnection S)
include h

/-- Automorphisms which carry a critical connection to equivalent ones agree up to a gauge
transformation. -/
private theorem exists_gauge {τ σ : FrameZeroForm N.atlas} (hτ : τ ∈ 𝔗) (hσ : σ ∈ 𝔗)
    {C D D' : FrameOneForm N.atlas} (hC : C ∈ criticalForms N.metric π L) (h1 : Carries τ C D)
    (h2 : Carries σ C D') (hD : N.bundle.IsConnection D) (hD' : N.bundle.IsConnection D')
    (hg : N.quaternions.IsGaugeEquivalent (toForm N.metric N.convex_domain (D - N.form))
      (toForm N.metric N.convex_domain (D' - N.form))) :
    ∃ v ∈ N.quaternions.gaugeGroup, ∀ x q, turn τ x q = v x * turn σ x q * (v x)⁻¹ := by
  obtain ⟨q, hq, h3⟩ := exists_isUnitSection_of_isGaugeEquivalent N.metric N.isOriented
    N.convex_domain N.isConnection hD' hD hg.symm
  have h4 := h.mem_of_isCompatible hq.isBundleIso fun _ T L => hq.isCompatible L T
  have h5 := h.mul_mem h4 hσ
  have h6 := h.star_mem hτ
  have h0 := h.isBundleIso hτ
  have h7 := h.eq_one (h.mul_mem h6 h5) hC (carries_trans (h.isBundleIso h5).1
    (h.isBundleIso h6).1 (carries_trans (h.isBundleIso hσ).1 hq.isBundleIso.1 h2 h3)
      (carries_symm h0.1 h0.2.1 h1))
  refine ⟨_, hq.toGauge_mem_gaugeGroup N.metric N.isOriented N.convex_domain N.isConnection,
    fun x p => ?_⟩
  have hx := Over.coord_mem (OrbifoldSpace.lift x : Over N.atlas)
  have h8 := hq.liftsRotation hx
  have h9 := congrArg (τ (Over.index (OrbifoldSpace.lift x : Over N.atlas))
    (Over.coord (OrbifoldSpace.lift x : Over N.atlas)) * ·) (h7 _ _ hx)
  beta_reduce at h9
  rw [← mul_assoc, mul_star_of_isRotation (h0.2.1 _ _ hx), one_mul, mul_one] at h9
  rw [turn, ← h9, quaternionTurn_mul_apply (hq.isBundleIso.2.1 _ _ hx)
    ((h.isBundleIso hσ).2.1 _ _ hx), quaternionTurn_of_lifts (hq.isBundleIso.2.1 _ _ hx) h8,
    eq_inv_of_mul_eq_one_left (unit_mul_star h8.1).2]
  rfl

include hS

/-- **The automorphisms** are free symmetries of the slice. -/
theorem IsSymmetryGroup.isFreeSymmetry {τ : FrameZeroForm N.atlas} (hτ : τ ∈ 𝔗) :
    (N.datum S).IsFreeSymmetry (isTurn_turn N.metric N.isOriented N.convex_domain N.isConnection
      (h.isBundleIso hτ)) := by
  have h0 := h.isBundleIso hτ
  have key {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hA : N.quaternions.IsConnection A) :
      ∃ D D' : FrameOneForm N.atlas, N.bundle.IsConnection D ∧ N.bundle.IsConnection D' ∧
        Carries τ D D' ∧ A = toForm N.metric N.convex_domain (D' - N.form) ∧
          (isTurn_turn N.metric N.isOriented N.convex_domain N.isConnection h0).carry A =
            toForm N.metric N.convex_domain (D - N.form) := by
    have h1 := isConnection_add_ofForm N.metric N.isOriented N.convex_domain N.isConnection hA
    have h2 := toForm_add_ofForm_sub N.metric N.isOriented N.convex_domain N.isConnection hA
    have h3 := isConnection_carriedForm (isBundleIso_star h0) h1
    have h4 := carry_toForm N.metric N.isOriented N.convex_domain N.isConnection h0 h3 h1
      (carries_carriedForm_star h0)
    rw [h2] at h4
    exact ⟨_, _, h3, h1, carries_carriedForm_star h0, h2.symm, h4⟩
  constructor
  · intro A hA x
    obtain ⟨D, D', hD, hD', hc, h1, h2⟩ := key hA
    refine (congrFun ((congrArg S.toFun h2).trans (hS D hD)) x).trans (Eq.trans
      (PiLp.ext fun i => ?_) (congrArg (formMap 1 _) (congrFun ((congrArg S.toFun h1).trans
        (hS D' hD')) x)).symm)
    rw [formMap_one_apply]
    refine (LinearIsometryEquiv.eq_symm_apply _).2 (turn_toForm N.metric N.convex_domain h0
      (isOneForm_gradient π N.metric L hD) (fun i x hx μ => ?_) x i)
    rw [(h.keeps hτ).gradient_eq_of_carries h0 hD hD' hc, conjForm, mul_assoc, (h0.2.1 i x hx).1,
      mul_one]
  · intro A hA hg
    obtain ⟨D, D', hD, hD', hc, h1, h2⟩ := key hA.1
    have h3 := h.mem_of_isCompatible (isBundleIso_refl _) fun _ _ L => isCompatible_refl L
    have h4 := (isCritical_toForm_iff N.metric N.isOriented N.convex_domain N.isConnection hS hD').1
      (h1 ▸ hA)
    have h5 := (h.keeps (h.star_mem hτ)).mem_criticalSet (isBundleIso_star h0) hD
      (carries_symm h0.1 h0.2.1 hc) h4
    obtain ⟨v, hv, h6⟩ := exists_gauge h hτ h3 h5 hc (carries_refl D) hD' hD (h1 ▸ h2 ▸ hg.symm)
    refine ⟨v, hv, fun x q => (LinearIsometryEquiv.symm_apply_eq _).2 ((h6 x _).trans ?_).symm⟩
    have h7 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hv x
    refine (congrArg (v x * · * (v x)⁻¹) (quaternionTurn_one _)).trans ?_
    simp [mul_assoc, h7]

/-- **The symmetries of the slice** which belong to a group of permutations of the critical classes
that comes from the automorphisms. -/
theorem IsSymmetryGroup.exists_symmetries [Nonempty {a // S.IsCritical a}]
    {Γ : Subgroup (Equiv.Perm S.CriticalClass)} (h1 : ∀ γ ∈ Γ, γ * γ = 1)
    (h2 : ∀ γ ∈ Γ, ∃ τ ∈ 𝔗, ∀ X Y : {a // S.IsCritical a},
      Carries τ (N.form + ofForm N.metric N.convex_domain N.bundle X.1)
        (N.form + ofForm N.metric N.convex_domain N.bundle Y.1) → γ ⟦X⟧ = ⟦Y⟧) :
    ∃ u : (N.datum S).Symmetries Γ, (∀ γ : Γ, u.perm γ = γ.1) ∧
      (N.datum S).bundle.AreClosed u.turn := by
  have hc (X : {a // S.IsCritical a}) := isConnection_add_ofForm N.metric N.isOriented
    N.convex_domain N.isConnection X.2.1
  have hX (X : {a // S.IsCritical a}) := toForm_add_ofForm_sub N.metric N.isOriented
    N.convex_domain N.isConnection X.2.1
  have hX' (X : {a // S.IsCritical a}) := (isCritical_toForm_iff N.metric N.isOriented
    N.convex_domain N.isConnection hS (hc X)).1 ((hX X).symm ▸ X.2)
  have hY {τ : FrameZeroForm N.atlas} (hτ : τ ∈ 𝔗) (X : {a // S.IsCritical a}) :
      ∃ Y : {a // S.IsCritical a}, Carries τ
        (N.form + ofForm N.metric N.convex_domain N.bundle X.1)
          (N.form + ofForm N.metric N.convex_domain N.bundle Y.1) := by
    have h3 := h.isBundleIso hτ
    have h4 := isConnection_carriedForm h3 (hc X)
    refine ⟨⟨_, (isCritical_toForm_iff N.metric N.isOriented N.convex_domain N.isConnection hS
      h4).2 ((h.keeps hτ).mem_criticalSet h3 h4 (carries_carriedForm h3) (hX' X))⟩, ?_⟩
    rw [ofForm_toForm N.metric N.convex_domain (isOneForm_sub h4 N.isConnection), add_sub_cancel]
    exact carries_carriedForm h3
  choose τ hτ hτΓ using fun γ : Γ => h2 γ γ.2
  have hτ' (γ : Γ) := h.isBundleIso (hτ γ)
  refine ⟨⟨_, _, fun γ => isTurn_turn N.metric N.isOriented N.convex_domain N.isConnection (hτ' γ),
    fun γ => h.isFreeSymmetry hS (hτ γ)⟩, fun γ => ?_, fun γ γ' => ?_⟩
  · refine Equiv.ext fun s : S.CriticalClass => Quotient.inductionOn s fun X => ?_
    obtain ⟨Z, hXZ⟩ := hY (h.star_mem (hτ γ)) X
    have hσ := isBundleIso_star (hτ' γ)
    have h3 := carries_symm hσ.1 hσ.2.1 hXZ
    simp only [star_star] at h3
    have h4 := carry_toForm N.metric N.isOriented N.convex_domain N.isConnection (hτ' γ) (hc Z)
      (hc X) h3
    rw [hX, hX] at h4
    have h5 : γ.1 ⟦X⟧ = ⟦Z⟧ := by
      rw [← hτΓ γ _ _ h3]
      exact congrArg (fun γ : Equiv.Perm S.CriticalClass => γ ⟦Z⟧) (h1 γ γ.2)
    exact Eq.trans (congrArg (Quotient.mk S.criticalSetoid) (Subtype.ext h4)) h5.symm
  · obtain ⟨X⟩ := ‹Nonempty {a // S.IsCritical a}›
    obtain ⟨Y, hXY⟩ := hY (hτ γ') X
    obtain ⟨Z, hYZ⟩ := hY (hτ γ) Y
    obtain ⟨W, hXW⟩ := hY (hτ (γ * γ')) X
    have h3 : (⟦Z⟧ : S.CriticalClass) = ⟦W⟧ := by
      rw [← hτΓ _ _ _ hYZ, ← hτΓ _ _ _ hXY, ← hτΓ _ _ _ hXW]
      rfl
    obtain ⟨v, hv, h4⟩ := exists_gauge h (h.mul_mem (hτ γ) (hτ γ')) (hτ (γ * γ')) (hX' X)
      (carries_trans (hτ' γ').1 (hτ' γ).1 hXY hYZ) hXW (hc Z) (hc W) (by
        rw [hX, hX]
        exact Quotient.exact h3)
    refine ⟨v, hv, .inr ⟨γ * γ', fun x q => (Eq.symm ?_).trans (h4 x q)⟩⟩
    exact quaternionTurn_mul_apply ((hτ' γ).2.1 _ _ (Over.coord_mem _))
      ((hτ' γ').2.1 _ _ (Over.coord_mem _)) q

end FurtherProofs.Orbifold.Official
