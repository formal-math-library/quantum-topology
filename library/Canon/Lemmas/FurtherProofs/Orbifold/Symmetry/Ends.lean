/-
Automorphisms of bundles on the ends of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SymmetricTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Field
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Basic

/-!
# Symmetries on the ends

Automorphisms of a bundle which do not depend on the time on the ends carry the slices of
connections along.  So weighted slice terms on the ends commute with them if the slice terms do.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.shift_map`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetry.shift_map`: the reference connection.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetry.slice_carry`: slices of connections.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsSymmetry.keeps_of_isWeightedTerm`: weighted
  terms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (formMap formMap_one_apply norm_formMap_one)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] [J.Boundaryless] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ Γ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {U : Γ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : Γ → M → FormSpace}
  {u : Γ → ∀ k, (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : Γ → ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {hu : ∀ g k, (N k).bundle.IsTurn (N k).bundle (u g k) (c g k)} {R : ℝ}

namespace QuaternionBundle

section Static

variable {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {a : M → FormSpace} (h : F.IsTurn F V a) {k : κ}
  {v : (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {d : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hv : (N k).bundle.IsTurn (N k).bundle v d) (hR : 0 ≤ R)
  (hV : ∀ p : ℝ × (N k).Slice, R < ε k * p.1 → V ((W.endAt k).map p) = v p.2) {t : ℝ}
include h hv hR hV

/-- Regular points of the ends. -/
private theorem IsTurn.shift_map_of_regular (ht : R < ε k * t) {y : (N k).Slice}
    (hy : OrbifoldSpace.lift y ∈
      (OrbifoldSpace.regular : Set (OrbifoldSpace.Cover J (N k).Slice))) :
    a ((W.endAt k).map (t, y)) = liftForm (d y) := by
  have hp : (t, y) ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map _).2 (hR.trans_lt ht)
  have hid := (W.endAt k).isIdentification
  refine PiLp.ext fun i => sub_eq_zero.1
    (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun w => ?_)
  · rw [Quaternion.re_sub, h.isBundleMap.re_eq_zero, zero_sub, neg_eq_zero]
    exact Fin.cases rfl (fun i => hv.isBundleMap.re_eq_zero y i) i
  -- a section of the slice with the value `w` after the isomorphism
  obtain ⟨φ, hφ, h1⟩ := (N k).bundle.exists_read_eventuallyEq hy
    ((N k).frame.cover.mem_source_index _)
    ((N k).bundle.cover.turn ((N k).frame.cover.index (OrbifoldSpace.lift y)) (OrbifoldSpace.lift y)
      (v y w))
  have h2 : φ y = v y w := by
    have h3 := ((N k).bundle.cover.turn _ _).injective h1.self_of_nhds
    rwa [Function.comp_apply, OrbifoldSpace.proj_lift] at h3
  let f : M → ℍ[ℝ] := fun z => φ ((W.endAt k).map.symm z).2
  have h3 : f ∘ (W.endAt k).map =ᶠ[𝓝 (t, y)] fun p => φ p.2 := by
    filter_upwards [(W.endAt k).map.open_source.mem_nhds hp] with q hq
    exact congrArg (fun p => φ p.2) ((W.endAt k).map.left_inv hq)
  have h4 {φ : (N k).Slice → ℍ[ℝ]} (hφ : (N k).bundle.IsSmooth φ) :
      (N k).bundle.toMetricBundle.cylinder.IsSmooth fun p => φ p.2 :=
    fun l => (hφ l).comp contMDiff_snd.contMDiffOn fun _ hp => hp
  have hf : F.IsSmoothAt f ((W.endAt k).map (t, y)) :=
    (hid.isSmoothAt_comp_iff hp).1 (((h4 hφ).isSmoothAt _).congr_of_eventuallyEq h3)
  have hφ' : (N k).bundle.IsSmooth fun z => (v z).symm (φ z) := MetricBundle.isSmooth_iff.2
    fun z => hv.isBundleMap.isSmoothAt_comp trivial (hφ.isSmoothAt _)
  have h5 : F.deriv i (fun z => (V z).symm (f z)) ((W.endAt k).map (t, y)) =
      (v y).symm (F.deriv i f ((W.endAt k).map (t, y))) - ⁅a ((W.endAt k).map (t, y)) i, w⁆ := by
    have h6 : f ((W.endAt k).map (t, y)) = v y w := h3.self_of_nhds.trans h2
    refine (h.isBundleMap.deriv_comp (x := (W.endAt k).map (t, y)) i trivial hf.isDiffAt).trans ?_
    rw [hV _ ht]
    simp [Matrix.one_apply, h6]
  have h6 : (fun z => (V z).symm (f z)) ∘ (W.endAt k).map =ᶠ[𝓝 (t, y)]
      fun p => (v p.2).symm (φ p.2) := by
    filter_upwards [h3, (isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
      ht] with q hq hq'
    show (V ((W.endAt k).map q)).symm ((f ∘ (W.endAt k).map) q) = _
    rw [hq, hV _ hq']
  have h7 : F.IsSmoothAt (fun z => (V z).symm (f z)) ((W.endAt k).map (t, y)) :=
    h.isBundleMap.isSmoothAt_comp (x := (W.endAt k).map (t, y)) trivial hf
  rw [← hid.deriv_comp hp h7.isDiffAt, MetricBundle.deriv_congr_of_eventuallyEq h6,
    ← hid.deriv_comp hp hf.isDiffAt, MetricBundle.deriv_congr_of_eventuallyEq h3] at h5
  clear h7 h6 h3
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, ← Ring.lie_def, ← Ring.lie_def]
  induction i using Fin.cases with
  | zero =>
    rw [MetricBundle.cylinder_deriv_zero ((h4 hφ').isDiffAt _),
      MetricBundle.cylinder_deriv_zero ((h4 hφ).isDiffAt _)] at h5
    simp only [deriv_const, map_zero, zero_sub, zero_eq_neg] at h5
    rw [h5, zero_sub, neg_eq_zero]
    show ⁅(0 : ℍ[ℝ]), w⁆ = 0
    simp [Ring.lie_def]
  | succ j =>
    rw [MetricBundle.cylinder_deriv_succ ((h4 hφ').isDiffAt _),
      MetricBundle.cylinder_deriv_succ ((h4 hφ).isDiffAt _)] at h5
    have h6 : (N k).bundle.deriv j (fun z => (v z).symm (φ z)) y =
        (v y).symm ((N k).bundle.deriv j φ y) - ⁅d y j, w⁆ :=
      (hv.isBundleMap.deriv_comp (x := y) j trivial (hφ.isDiffAt y)).trans
        (by simp [Matrix.one_apply, h2])
    exact sub_eq_zero.2 (sub_right_inj.1 (h5.symm.trans h6))

/-- **Where an automorphism does not depend on the time** the reference connection is moved as on
the slice. -/
theorem IsTurn.shift_map (ht : R < ε k * t) (y : (N k).Slice) :
    a ((W.endAt k).map (t, y)) = liftForm (d y) := by
  have hp : (t, y) ∈ (W.endAt k).map.source :=
    ((W.endAt k).mem_source_map _).2 (hR.trans_lt ht)
  have h1 : (N k).bundle.toMetricBundle.cylinder.forms.IsSmoothAt (a ∘ (W.endAt k).map) (t, y) :=
    ((W.endAt k).isIdentification.forms.isSmoothAt_comp_iff hp).2
      (h.isBundleMap.isSmoothAt_shift trivial)
  have h2 : (N k).bundle.toMetricBundle.cylinder.forms.IsSmooth fun p => liftForm (d p.2) := by
    have h3 : (N k).bundle.IsConnection d := ⟨MetricBundle.isSmooth_iff.2 fun z =>
      hv.isBundleMap.isSmoothAt_shift trivial, hv.isBundleMap.re_eq_zero⟩
    exact MetricBundle.isSmooth_forms_cylinder_iff.2 ⟨MetricBundle.isSmooth_zero, h3.path.isSmooth⟩
  have h3 := OrbifoldSpace.eq_of_eventually_regular h1.continuousAt
    (h2.isSmoothAt (t, y)).continuousAt ?_
  · simpa only [Function.comp_apply, OrbifoldSpace.proj_lift] using
      ((N k).bundle.toMetricBundle.cylinder.forms.cover.turn _ _).injective h3
  · filter_upwards [(isOpen_lt continuous_const (continuous_const.mul continuous_fst)).mem_nhds
      ht] with w hw hr
    exact congrArg _ (h.shift_map_of_regular hv hR hV hw
      (OrbifoldSpace.lift_mem_regular_iff.2 hr.2))

/-- There the slices of connections are moved as by the automorphism of the slice. -/
theorem IsTurn.slice_carry (ht : R < ε k * t) (A : M → FormSpace) :
    (W.toEnd k).slice (h.carry A) t = hv.carry ((W.toEnd k).slice A t) := by
  have h1 (y : (N k).Slice) : h.carry A ((W.endAt k).map (t, y)) =
      formMap 1 ((v y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A ((W.endAt k).map (t, y))) + liftForm (d y) := by
    rw [IsTurn.carry_apply, h.shift_map hv hR hV ht, hV _ ht]
  refine funext fun y => PiLp.ext fun i => (congrArg (fun a => a.ofLp i.succ) (h1 y)).trans ?_
  exact congrArg (· + d y i) ((formMap_one_apply _ _ _).trans
    (formMap_one_apply (v y).symm ((W.toEnd k).slice A t y) i).symm)

/-- Connections which are static at a time correspond. -/
theorem IsTurn.carry_map_eq_iff (ht : R < ε k * t) {y : (N k).Slice} {A : M → FormSpace}
    {B : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    h.carry A ((W.endAt k).map (t, y)) = liftForm (hv.carry B y) ↔
      A ((W.endAt k).map (t, y)) = liftForm (B y) := by
  have h2 : liftForm (hv.carry B y) = (formMap 1 ((v y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (liftForm (B y)) : FormSpace) + liftForm (d y) := by
    refine PiLp.ext fun i => ?_
    rw [PiLp.add_apply, formMap_one_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · show (0 : ℍ[ℝ]) = (v y).symm 0 + 0
      simp
    · exact congrArg (· + d y i) (formMap_one_apply (v y).symm (B y) i)
  rw [IsTurn.carry_apply, h.shift_map hv hR hV ht, hV _ ht, h2, add_left_inj]
  refine ⟨fun h3 => ?_, fun h3 => congrArg _ h3⟩
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_formMap_one (v y).symm, map_sub, h3, sub_self,
    norm_zero]

end Static

namespace Ends.IsSymmetry

variable (hW : W.IsSymmetry U hu R)
include hW

/-- **On the ends** the reference connection is moved as on the slices. -/
theorem shift_map (h : ∀ g, F.IsTurn F (U g) (b g)) (g : Γ) (k : κ) {t : ℝ} (ht : R < ε k * t)
    (y : (N k).Slice) : b g ((W.endAt k).map (t, y)) = liftForm (c g k y) :=
  (h g).shift_map (hu g k) hW.nonneg (fun _ => hW.apply_map g k) ht y

/-- **The slices** of the connections which correspond. -/
theorem slice_carry (h : ∀ g, F.IsTurn F (U g) (b g)) (g : Γ) (k : κ) {t : ℝ} (ht : R < ε k * t)
    (A : M → FormSpace) : (W.toEnd k).slice ((h g).carry A) t =
      (hu g k).carry ((W.toEnd k).slice A t) :=
  (h g).slice_carry (hu g k) hW.nonneg (fun _ => hW.apply_map g k) ht A

/-- **Weighted slice terms on the ends** commute with the automorphisms if the slice terms do. -/
theorem keeps_of_isWeightedTerm (h : ∀ g, F.IsTurn F (U g) (b g)) {g : Γ}
    {q : (M → FormSpace) → M → FormSpace} (h0 : ∀ A x, W.time x ≤ R → q A x = 0)
    (hq : ∀ k, ∃ (S : SliceTerm (N k).bundle) (φ : ℝ → ℝ), (φ = 0 ∨ (hu g k).Keeps S.toFun) ∧
      (W.toEnd k).IsWeightedTerm S φ {t | 0 < ε k * t} q) : (h g).Keeps q := by
  intro A hA x
  rcases le_or_gt (W.time x) R with hx | hx
  · rw [h0 _ x hx, h0 _ x hx, map_zero]
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hW.nonneg.trans_lt hx)
  have ht : R < ε k * p.1 := hx.trans_eq (W.isEndSystem.apply_map k p hp)
  have ht0 : 0 < ε k * p.1 := hW.nonneg.trans_lt ht
  obtain ⟨S, φ, hS, hS'⟩ := hq k
  refine (hS' _ ((h g).isConnection_carry.2 hA) p.1 ht0 p.2).trans
    (.trans ?_ (congrArg (formMap 1 _) (hS' A hA p.1 ht0 p.2)).symm)
  rcases hS with rfl | h2
  · simp
  have h3 : U g ((W.endAt k).map p) = u g k p.2 := hW.apply_map g k ht
  have h4 : S.toFun ((W.toEnd k).slice ((h g).carry A) p.1) p.2 = _ :=
    (congrFun (congrArg S.toFun (hW.slice_carry h g k ht A)) p.2).trans
      (h2 _ ((W.toEnd k).isConnection_slice hA ht0) p.2)
  rw [h4, map_smul]
  refine congrArg _ (PiLp.ext fun i => ?_)
  refine .trans ?_ (formMap_one_apply (U g ((W.endAt k).map p)).symm _ i).symm
  rw [h3]
  exact Fin.cases (map_zero (u g k p.2).symm).symm
    (fun i => formMap_one_apply (u g k p.2).symm _ i) i

/-- **Perturbations whose terms are weighted slice terms** commute with the automorphisms if the
slice terms do. -/
theorem keeps_perturbation [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : PerturbationSpace F X} (h : ∀ g, F.IsTurn F (U g) (b g)) {R' : ℝ} (hR : R ≤ R')
    (hD0 : ∀ x ∈ D.domain, R' < W.time x)
    (hD : ∀ k, ∃ (S : ℕ → SliceTerm (N k).bundle) (φ : ℕ → ℝ → ℝ),
      (∀ i, φ i = 0 ∨ ∀ g, (hu g k).Keeps (S i).toFun) ∧
        ∀ i, (W.toEnd k).IsWeightedTerm (S i) (φ i) {t | 0 < ε k * t} (D.term i).toFun)
    (w : X) (g : Γ) : (h g).Keeps (D.perturbation w).toFun := by
  intro A hA x
  have h1 (a : FormSpace) : formMap 1 ((U g x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a =
      LinearIsometryEquiv.piLpCongrRight 2 (fun _ => (U g x).symm) a :=
    PiLp.ext fun i => formMap_one_apply _ _ i
  rw [D.perturbation_toFun, D.perturbation_toFun, h1]
  refine .trans ?_ ((LinearIsometryEquiv.piLpCongrRight 2
    fun _ => (U g x).symm).toContinuousLinearEquiv.map_tsum).symm
  refine tsum_congr fun i => ?_
  have h2 : (h g).Keeps (D.term i).toFun := hW.keeps_of_isWeightedTerm h
    (fun A x hx => (D.term i).eq_zero fun h3 =>
      (hD0 x (D.isSummable.support_subset i h3)).not_ge (hx.trans hR)) fun k => by
        obtain ⟨S, φ, hS, hS'⟩ := hD k
        exact ⟨S i, φ i, (hS i).imp_right fun h => h g, hS' i⟩
  rw [h2 A hA x, h1]
  simp

end Ends.IsSymmetry

end QuaternionBundle

end FurtherProofs.Orbifold
