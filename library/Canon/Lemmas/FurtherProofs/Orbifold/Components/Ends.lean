/-
The slices at the ends of a four-orbifold in parts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Ends

/-!
# Ends in parts

The slices at the ends of a four-orbifold are disjoint unions of closed and open parts, for instance
of their components.  Then the parts are the slices of more ends of the same orbifold.

## Main definitions

* `FurtherProofs.Orbifold.SliceDatum.AreParts N' N f j`: the slices `N` are the disjoint unions of
  the slices `N'`.
* `FurtherProofs.Orbifold.SliceDatum.AreLocalParts`: the same for the perturbations.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.divide W h`: the ends with the parts as slices.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.components W`: the ends with the components as
  slices.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.withLimits_divide`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.withLimits_components`: the connections with given
  limits.
-/

open scoped Manifold Quaternion
open Set Function Manifold

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ κ' : Type*} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {f : κ' → κ} {j : ∀ e, OpenPartialHomeomorph (N' e).Slice (N (f e)).Slice}

/-- The slices `N` are the disjoint unions of the slices `N'`, with the same bundles.  The slice
`N' e` is a part of `N (f e)`. -/
structure SliceDatum.AreParts (N' : κ' → SliceDatum J) (N : κ → SliceDatum J) (f : κ' → κ)
    (j : ∀ e, OpenPartialHomeomorph (N' e).Slice (N (f e)).Slice) : Prop where
  isClopenPart (e : κ') :
    (N (f e)).bundle.toMetricBundle.IsClopenPart (N' e).bundle.toMetricBundle (j e)
  bijective : Bijective fun p : Σ e, (N' e).Slice => (⟨f p.1, j p.1 p.2⟩ : Σ k, (N k).Slice)

/-- Gauge transformations which are given on the parts. -/
private theorem SliceDatum.AreParts.exists_mem_gaugeGroup [J.Boundaryless] (h : AreParts N' N f j)
    {u : ∀ e, (N' e).Slice → ℍ[ℝ]} (hu : ∀ e, u e ∈ (N' e).bundle.gaugeGroup) :
    ∃ v : ∀ k, (N k).Slice → ℍ[ℝ], (∀ k, v k ∈ (N k).bundle.gaugeGroup) ∧
      ∀ e, v (f e) ∘ j e = u e := by
  let i := (Equiv.ofBijective _ h.bijective).symm
  have h1 (e : κ') (z : (N' e).Slice) : i ⟨f e, j e z⟩ = ⟨e, z⟩ :=
    (Equiv.ofBijective _ h.bijective).symm_apply_apply ⟨e, z⟩
  have h2 (e : κ') : (fun y => u (i ⟨f e, y⟩).1 (i ⟨f e, y⟩).2) ∘ j e = u e := funext fun z => by
    rw [comp_apply, h1]
  refine ⟨fun k y => u (i ⟨k, y⟩).1 (i ⟨k, y⟩).2, fun k => ⟨MetricBundle.isSmooth_iff.2 fun y => ?_,
    fun y => (hu _).2 _⟩, h2⟩
  obtain ⟨⟨e, z⟩, h3⟩ := h.bijective.2 ⟨k, y⟩
  obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 h3
  obtain rfl := eq_of_heq h3
  refine (MetricBundle.IsIdentification.isSmoothAt_comp_iff (h.isClopenPart e).isIdentification
    ((h.isClopenPart e).mem_source z)).1 ?_
  rw [h2]
  exact (hu e).1.isSmoothAt z

/-- The same with the perturbations, which do not mix the parts. -/
structure SliceDatum.AreLocalParts (N' : κ' → SliceDatum J) (N : κ → SliceDatum J) (f : κ' → κ)
    (j : ∀ e, OpenPartialHomeomorph (N' e).Slice (N (f e)).Slice) : Prop extends
      AreParts N' N f j where
  toFun_comp (e : κ') {A : (N (f e)).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} :
    (N (f e)).bundle.IsConnection A → (N' e).term.toFun (A ∘ j e) = (N (f e)).term.toFun A ∘ j e

namespace SliceDatum.AreLocalParts

variable [J.Boundaryless] (h : AreLocalParts N' N f j) (e : κ')

/-- The restriction of a critical connection to the part `e`. -/
def restrict (B : {B // (N (f e)).term.IsCritical B}) : {B // (N' e).term.IsCritical B} :=
  ⟨B.1 ∘ j e, (h.isClopenPart e).isConnection_comp B.2.1, fun i y => by
    have h1 := QuaternionBundle.curvature_comp (h.isClopenPart e).isIdentification
      ((h.isClopenPart e).mem_source y) (B.2.1.1.isDiffAt _) (i + 1) (i + 2)
    rw [h.toFun_comp e B.2.1, h1]
    exact B.2.2 i (j e y)⟩

/-- The class of the restriction. -/
def restrictClass : (N (f e)).CriticalClass → (N' e).CriticalClass :=
  Quotient.map (h.restrict e) fun B _ ⟨u, hu, hC⟩ => ⟨u ∘ j e,
    (h.isClopenPart e).comp_mem_gaugeGroup hu,
    ((h.isClopenPart e).gaugeTransform_comp hu B.1).symm.trans (congrArg (· ∘ j e) hC)⟩

end SliceDatum.AreLocalParts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- A closed and open part of an end. -/
def QuaternionBundle.EndAt.part {N N' : SliceDatum J} {ε ε' : ℝ} (e : F.EndAt N ε)
    {j : OpenPartialHomeomorph N'.Slice N.Slice}
    (h : N.bundle.toMetricBundle.IsClopenPart N'.bundle.toMetricBundle j) (hε : ε' = ε) :
    F.EndAt N' ε' where
  map := ((OpenPartialHomeomorph.refl ℝ).prod j).trans e.map
  mem_source_map p := by
    have h1 : p ∈ (((OpenPartialHomeomorph.refl ℝ).prod j).trans e.map).source ↔
        (p.1, j p.2) ∈ e.map.source := by
      simp [h.source_eq]
    rw [h1, e.mem_source_map, hε]
  isIdentification :=
    MetricBundle.IsIdentification.trans h.cylinder.isIdentification e.isIdentification

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε) (h : SliceDatum.AreParts N' N f j) (hε : ∀ e, ε' e = ε (f e))

/-- The points of the ends have one time and one place. -/
private theorem sigma_eq {k l : κ} {p : ℝ × (N k).Slice} {q : ℝ × (N l).Slice} (hp : 0 < ε k * p.1)
    (hq : 0 < ε l * q.1) (h : (W.endAt k).map p = (W.endAt l).map q) :
    (⟨k, p⟩ : Σ k, ℝ × (N k).Slice) = ⟨l, q⟩ := by
  replace hp := ((W.endAt k).mem_source_map p).2 hp
  replace hq := ((W.endAt l).mem_source_map q).2 hq
  obtain rfl : k = l := by
    by_contra hkl
    exact (W.isEndSystem.disjoint hkl).ne_of_mem ((W.endAt k).map.map_source hp)
      ((W.endAt l).map.map_source hq) h
  rw [(W.endAt k).map.injOn hp hq h]

/-- **The ends with the parts `N'` of the slices.** -/
def divide : F.Ends N' ε' where
  endAt e := (W.endAt (f e)).part (h.isClopenPart e) (hε e)
  sign_mul_self e := hε e ▸ W.sign_mul_self (f e)
  time := W.time
  isEndSystem := by
    let m (e : κ') : F.EndAt (N' e) (ε' e) := (W.endAt (f e)).part (h.isClopenPart e) (hε e)
    have hm {e : κ'} {p : ℝ × (N' e).Slice} : p ∈ (m e).map.source ↔ 0 < ε (f e) * p.1 :=
      hε e ▸ (m e).mem_source_map p
    refine ⟨W.isEndSystem.contMDiff, W.isEndSystem.isCompact_le, fun e p h1 => ?_, ?_,
      fun e e' he => disjoint_left.2 fun x hx hx' => he ?_⟩
    · exact (W.isEndSystem.apply_map (f e) (p.1, j e p.2) (((W.endAt (f e)).mem_source_map _).2
        (hm.1 h1))).trans (congrArg (· * p.1) (hε e).symm)
    · rw [← W.isEndSystem.iUnion_target]
      refine Subset.antisymm (iUnion_subset fun e x hx => mem_iUnion.2 ⟨f e, hx.1⟩)
        (iUnion_subset fun k x hx => ?_)
      obtain ⟨⟨t, y⟩, h1, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset hx
      obtain ⟨⟨e, z⟩, h2⟩ := h.bijective.2 ⟨k, y⟩
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h2
      obtain rfl := eq_of_heq h2
      exact mem_iUnion.2 ⟨e, (m e).map.map_source (x := (t, z))
        (hm.2 (((W.endAt (f e)).mem_source_map _).1 h1))⟩
    · obtain ⟨⟨t, y⟩, h1, rfl⟩ := (m e).map.image_source_eq_target.superset hx
      obtain ⟨⟨t', y'⟩, h1', h2⟩ := (m e').map.image_source_eq_target.superset hx'
      have h3 := W.sigma_eq (p := (t', j e' y')) (q := (t, j e y)) (hm.1 h1') (hm.1 h1) h2
      exact congrArg Sigma.fst (h.bijective.1 (a₁ := ⟨e, y⟩) (a₂ := ⟨e', y'⟩)
        (congrArg (fun p : Σ k, ℝ × (N k).Slice => (⟨p.1, p.2.2⟩ : Σ k, (N k).Slice)) h3.symm))

theorem divide_map (e : κ') (p : ℝ × (N' e).Slice) :
    ((W.divide h hε).endAt e).map p = (W.endAt (f e)).map (p.1, j e p.2) := rfl

variable [J.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {W} (hS : SliceDatum.AreLocalParts N' N f j)

/-- The connections which tend to given critical connections. -/
theorem near_divide (B : ∀ k, {B // (N k).term.IsCritical B}) :
    (W.divide hS.toAreParts hε).near (fun e => hS.restrict e (B (f e))) = W.near B := by
  refine Subset.antisymm (fun A ⟨A₀, R, hA₀, hA, h⟩ => ⟨A₀, R, hA₀, hA, fun k t y ht => ?_⟩)
    fun A ⟨A₀, R, hA₀, hA, h⟩ => ⟨A₀, R, hA₀, hA, fun e t y ht => h (f e) t (j e y) (hε e ▸ ht)⟩
  obtain ⟨⟨e, z⟩, h1⟩ := hS.bijective.2 ⟨k, y⟩
  obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
  obtain rfl := eq_of_heq h1
  exact h e t z (hε e ▸ ht)

/-- **The connections with given limits** at the ends and at their parts. -/
theorem withLimits_divide (x : ∀ k, (N k).CriticalClass) :
    (W.divide hS.toAreParts hε).withLimits (fun e => hS.restrictClass e (x (f e))) =
      W.withLimits x := by
  refine Subset.antisymm (fun A ⟨A₀, R, hA₀, hA, h⟩ => ?_) fun A ⟨A₀, R, hA₀, hA, h⟩ =>
    ⟨A₀, R, hA₀, hA, fun e => (h (f e)).elim fun B hB => ⟨hS.restrict e B,
      congrArg (hS.restrictClass e) hB.1, fun t y ht => hB.2 t (j e y)
        (show R < ε (f e) * t from hε e ▸ ht)⟩⟩
  choose B hB h using h
  choose C hC using fun k => (x k).exists_rep
  have h1 (e : κ') : (N' e).bundle.IsGaugeEquivalent ((C (f e)).1 ∘ j e) (B e).1 := by
    have h2 := hB e
    dsimp only at h2
    rw [← hC] at h2
    exact (Quotient.exact h2).symm
  choose u hu h1 using h1
  obtain ⟨v, hv, h2⟩ := hS.exists_mem_gaugeGroup hu
  have h3 (k : κ) : (N k).term.IsCritical ((N k).bundle.gaugeTransform (v k) (C k).1) :=
    SliceTerm.IsCritical.gaugeTransform (C k).2 (hv k)
  refine ⟨A₀, R, hA₀, hA, fun k => ⟨⟨_, h3 k⟩, ?_, fun t y ht => ?_⟩⟩
  · rw [← hC]
    exact Quotient.sound (QuaternionBundle.IsGaugeEquivalent.symm ⟨v k, hv k, rfl⟩)
  · obtain ⟨⟨e, z⟩, h4⟩ := hS.bijective.2 ⟨k, y⟩
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 h4
    obtain rfl := eq_of_heq h4
    refine (h e t z (show R < ε' e * t from hε e ▸ ht)).trans (congrArg liftForm ?_)
    have h5 := (hS.isClopenPart e).gaugeTransform_comp (hv (f e)) (C (f e)).1
    rw [h2, h1] at h5
    exact (congrFun h5 z).symm

/-- Cylindrical families. -/
theorem _root_.FurtherProofs.Orbifold.Family.IsCylindrical.divide [I.Boundaryless] {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} (hP : P.IsCylindrical W) :
    P.IsCylindrical (W.divide hS.toAreParts hε) := by
  obtain ⟨R, hR⟩ := hP.isAdapted
  refine ⟨hP.isStraight, ⟨max R 0, fun e A hA t y ht => ?_⟩, hP.exists_isLocalOver⟩
  replace ht : max R 0 < ε (f e) * t := hε e ▸ ht
  refine (hR (f e) A hA t (j e y) ((le_max_left _ _).trans_lt ht)).trans (congrArg liftForm ?_)
  exact (congrFun (hS.toFun_comp e ((W.toEnd (f e)).isConnection_slice hA
    ((le_max_right _ _).trans_lt ht))) y).symm

end QuaternionBundle.Ends

/-! ### Components -/

open SliceDatum

variable [J.Boundaryless]

/-- The components are parts. -/
theorem SliceDatum.areParts_component (N : κ → SliceDatum J) :
    AreParts (fun e : Σ k, ConnectedComponents (N k).Slice => (N e.1).component e.2) N Sigma.fst
      fun e => (N e.1).inclusion e.2 where
  isClopenPart e := (N e.1).isClopenPart_component e.2
  bijective := by
    refine ⟨?_, fun ⟨k, x⟩ => ?_⟩
    · rintro ⟨⟨k, c⟩, x, hx⟩ ⟨⟨l, d⟩, y, hy⟩ h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      obtain rfl : x = y := eq_of_heq h
      obtain rfl : c = d := Eq.trans (Eq.symm hx) hy
      rfl
    · obtain ⟨c, y, rfl⟩ := (N k).exists_inclusion_eq x
      exact ⟨⟨⟨k, c⟩, y⟩, rfl⟩

/-- The components are parts, if the perturbations do not mix them. -/
theorem SliceDatum.areLocalParts_component (hN : ∀ k, (N k).term.IsLocal) :
    AreLocalParts (fun e : Σ k, ConnectedComponents (N k).Slice => (N e.1).component e.2) N
      Sigma.fst fun e => (N e.1).inclusion e.2 where
  toAreParts := areParts_component N
  toFun_comp e _ hA := ((N e.1).isClopenPart_component e.2).restrictTerm_toFun (hN e.1) hA

theorem SliceDatum.restrictClass_component (hN : ∀ k, (N k).term.IsLocal)
    (e : Σ k, ConnectedComponents (N k).Slice) (s : (N e.1).CriticalClass) :
    (areLocalParts_component hN).restrictClass e s = componentClass (hN e.1) s e.2 := by
  induction s using Quotient.inductionOn with | _ B
  rfl

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε)

/-- **The ends with the components of the slices.** -/
def components : F.Ends (fun e : Σ k, ConnectedComponents (N k).Slice => (N e.1).component e.2)
    fun e => ε e.1 :=
  W.divide (areParts_component N) fun _ => rfl

theorem components_map (e : Σ k, ConnectedComponents (N k).Slice)
    (p : ℝ × ((N e.1).component e.2).Slice) :
    (W.components.endAt e).map p = (W.endAt e.1).map (p.1, (N e.1).inclusion e.2 p.2) := rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **The connections with given limits** at the ends and at their components. -/
theorem withLimits_components (hN : ∀ k, (N k).term.IsLocal) (x : ∀ k, (N k).CriticalClass) :
    W.components.withLimits (fun e => componentClass (hN e.1) (x e.1) e.2) = W.withLimits x := by
  have h := W.withLimits_divide (ε' := fun e : Σ k, ConnectedComponents (N k).Slice => ε e.1)
    (fun _ => rfl) (areLocalParts_component hN) x
  simp only [restrictClass_component hN] at h
  exact h

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
