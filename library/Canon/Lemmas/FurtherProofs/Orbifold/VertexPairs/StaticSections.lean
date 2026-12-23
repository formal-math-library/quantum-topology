/-
Connections over parts of orbifolds which do not depend on the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.SameForms

/-!
# Connections which do not depend on the time over a part

An orbifold contains a product of times with an open part of `Y`.  Over this part a connection has
the same parallel sections as a given one over `Y`, at all times.  This also determines the
connection on the ends of the orbifold which lie over `Y` off a thin set.

## Main definitions

* `FurtherProofs.Orbifold.Join.IsStaticOn`: connections which do not depend on the time.
* `FurtherProofs.Orbifold.Join.IsEndOver`: the ends.

## Main results

* `FurtherProofs.Orbifold.Join.IsStaticOn.apply_zero`,
  `FurtherProofs.Orbifold.Join.IsStaticOn.apply_eq_headForm`: the connection on an end.
* `FurtherProofs.Orbifold.Join.IsStaticOn.eq_of_ends`: ends of two orbifolds.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.InstantonKnot (headForm)

noncomputable section

namespace FurtherProofs.Orbifold.Join

open OrbifoldSpace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Y Y' : Type*}
  [TopologicalSpace Y] [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y']
  {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] {H₄ : Type*}
  [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄} [I₄.Boundaryless] {N : Type*}
  [TopologicalSpace N] [OrbifoldSpace I₄ N] {n : ℕ} {T : MetricFrame I Y (n + 1)}
  {T' : MetricFrame I Y' (n + 1)} {T₁ : MetricFrame I₄ N (n + 2)} {F : QuaternionBundle T}
  {F₁ : QuaternionBundle T₁} {j : OpenPartialHomeomorph (ℝ × Y) N}
  {α : Y → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}

/-- The part `j` of the orbifold is a product of times with an open part of `Y`.  The connection `A`
has the parallel sections of `α` there, and it is flat where `α` is flat and off this part. -/
structure IsStaticOn (F : QuaternionBundle T) (F₁ : QuaternionBundle T₁)
    (j : OpenPartialHomeomorph (ℝ × Y) N) (α : Y → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ])
    (A : N → PiLp 2 fun _ : Fin (n + 2) => ℍ[ℝ]) : Prop where
  isPositive : T.cylinder.IsPositive T₁ j
  isConnection : F₁.IsConnection A
  covForm_eq_zero {q : ℝ × Y} {φ : Y → ℍ[ℝ]} : q ∈ j.source → F.IsSmoothAt φ q.2 →
    F.covForm α φ q.2 = 0 → F₁.IsSmoothAt (fun z => φ (j.symm z).2) (j q) ∧
      F₁.covForm A (fun z => φ (j.symm z).2) (j q) = 0
  curvature_apply {q : ℝ × Y} : q ∈ j.source →
    (∀ᶠ y in 𝓝 q.2, ∀ i l, F.curvature α i l y = 0) → ∀ i l, F₁.curvature A i l (j q) = 0
  curvature_of_notMem {x : N} : x ∉ j.target → ∀ i l, F₁.curvature A i l x = 0

/-- A connection on the line times `Y` which does not depend on the time. -/
theorem isStaticOn_refl (hα : F.IsConnection α) :
    IsStaticOn F F.cylinder (.refl (ℝ × Y)) α fun q => headForm (n + 1) ℍ[ℝ] (α q.2) where
  isPositive := (MetricBundle.AgreesAlong.refl F.cylinder.toMetricBundle).isPositive
  isConnection := hα.comp_snd
  covForm_eq_zero {q φ} _ hφ h0 := ⟨MetricBundle.IsSmoothAt.comp_snd (F := F.toMetricBundle) hφ,
    (covForm_comp_snd α (p := q) hφ).trans (by rw [h0, map_zero])⟩
  curvature_apply _ h0 := curvature_comp_snd hα h0.self_of_nhds
  curvature_of_notMem h0 := (h0 trivial).elim

/-- The part `e` of the orbifold is a product of times with `Y'`.  Off a thin set it lies in the
part `j`, over `Y`, by the map `ρ`. -/
structure IsEndOver (Q : QuaternionBundle T') (F₁ : QuaternionBundle T₁)
    (j : OpenPartialHomeomorph (ℝ × Y) N) (e : OpenPartialHomeomorph (ℝ × Y') N) (ρ : Y' → Y)
    (R : Set Y') : Prop where
  isIdentification : Q.toMetricBundle.cylinder.IsIdentification F₁.toMetricBundle e
  isOpen : IsOpen R
  dense : Dense R
  exists_eq {q : ℝ × Y'} : q ∈ e.source → q.2 ∈ R → ∃ s, (s, ρ q.2) ∈ j.source ∧ e q = j (s, ρ q.2)

section Ends

variable {Q : QuaternionBundle T'} {e : OpenPartialHomeomorph (ℝ × Y') N}
  {A : N → PiLp 2 fun _ : Fin (n + 2) => ℍ[ℝ]} {ρ : Y' → Y} {R : Set Y'} {x : Y'} {t : ℝ}

/-- Sections over the line times `Y'` which agree at the regular points of a dense set. -/
private theorem eq_of_dense {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K : MetricBundle T'.cylinder V} {f g : ℝ × Y' → V} {q : ℝ × Y'} (hf : K.IsSmoothAt f q)
    (hg : K.IsSmoothAt g q) (hR : Dense R)
    (h : ∀ᶠ p in 𝓝 q, p.2 ∈ R → lift p.2 ∈ (regular : Set (Cover I Y')) → f p = g p) :
    f q = g q := by
  refine K.eq_of_frequently hf hg ?_
  have h1 : Dense (proj ⁻¹' {q : ℝ × Y' | q.2 ∈ R} : Set (Cover (𝓘(ℝ, ℝ).prod I) (ℝ × Y'))) :=
    (hR.preimage isOpenMap_snd).preimage isOpenMap_proj
  refine (mem_closure_iff_frequently.1 ((h1.inter_of_isOpen_right dense_regular
    isOpen_regular) (lift q))).mp ?_
  filter_upwards [(continuous_proj.tendsto' _ _ (proj_lift q)).eventually h] with z hz ⟨hzu, hzr⟩
  exact hz hzu (lift_mem_regular_iff.2 hzr).2

omit [I.Boundaryless] [OrbifoldSpace I Y] [I₄.Boundaryless] in
/-- Ends as points of the part `j`. -/
private theorem IsEndOver.symm_apply (h : IsEndOver Q F₁ j e ρ R) {q : ℝ × Y'} (hq : q ∈ e.source)
    (hR : q.2 ∈ R) : e q ∈ j.target ∧ (j.symm (e q)).2 = ρ q.2 := by
  obtain ⟨s, hs, he⟩ := h.exists_eq hq hR
  rw [he, j.left_inv hs]
  exact ⟨j.map_source hs, rfl⟩

namespace IsStaticOn

variable (hA : IsStaticOn F F₁ j α A) (h : IsEndOver Q F₁ j e ρ R)
include hA h

omit [I.Boundaryless] [I₄.Boundaryless] in
/-- Parallel sections on an end over a regular point. -/
private theorem exists_section (ht : (t, x) ∈ e.source) (hx : x ∈ R)
    (hr : lift x ∈ (regular : Set (Cover I Y'))) (w : ℍ[ℝ]) : ∃ φ, φ (ρ x) = w ∧
      F.IsSmoothAt φ (ρ x) ∧ F.covForm α φ (ρ x) = 0 := by
  obtain ⟨h1, h2⟩ := h.symm_apply ht hx
  obtain ⟨e₀, he₀⟩ := h.isIdentification _ ht
  have h3 := (he₀.mem_regular_iff he₀.lift_mem_source).2 ⟨mem_univ _, hr⟩
  obtain ⟨e₁, he₁, -⟩ := hA.isPositive _ (j.map_target h1)
  obtain ⟨φ, hφ, hw, h0⟩ := F.exists_covForm_eq_zero α (x := ρ x) (by
    rw [← h2]
    refine ((he₁.mem_regular_iff he₁.lift_mem_source).1 ?_).2
    rwa [he₁.apply_lift, j.right_inv h1, ← he₀.apply_lift]) w
  exact ⟨φ, hw, hφ, h0⟩

/-- The parallel sections of `α` on an end. -/
private theorem comp (ht : (t, x) ∈ e.source) (hx : x ∈ R) {φ : Y → ℍ[ℝ]}
    (hφ : F.IsSmoothAt φ (ρ x)) (h0 : F.covForm α φ (ρ x) = 0) : ⁅A (e (t, x)) 0, φ (ρ x)⁆ = 0 ∧
      ∀ i : Fin (n + 1), Q.deriv i (φ ∘ ρ) x + ⁅A (e (t, x)) i.succ, φ (ρ x)⁆ = 0 := by
  have he := h.isIdentification
  obtain ⟨h1, h2⟩ := h.symm_apply ht hx
  obtain ⟨h3, h4⟩ := hA.covForm_eq_zero (j.map_target h1) (φ := φ) (h2 ▸ hφ) (h2 ▸ h0)
  rw [j.right_inv h1] at h3 h4
  have h5 : (fun z => φ (j.symm z).2) ∘ e =ᶠ[𝓝 (t, x)] fun q => φ (ρ q.2) := by
    filter_upwards [e.open_source.mem_nhds ht, (h.isOpen.preimage continuous_snd).mem_nhds hx]
      with q hq hqR using congrArg φ (h.symm_apply hq hqR).2
  have h6 : Q.cylinder.IsDiffAt (fun q => φ (ρ q.2)) (t, x) :=
    ((he.isDiffAt_comp_iff ht).2 h3.isDiffAt).congr_of_eventuallyEq h5.symm
  have h7 (i : Fin (n + 2)) :
      Q.cylinder.deriv i (fun q => φ (ρ q.2)) (t, x) + ⁅A (e (t, x)) i, φ (ρ x)⁆ = 0 := by
    rw [← MetricBundle.deriv_congr_of_eventuallyEq h5, ← show φ (j.symm (e (t, x))).2 = φ (ρ x)
      from h5.self_of_nhds]
    exact (congrArg (· + _) (he.deriv_comp ht h3.isDiffAt i)).trans
      (congrArg (fun a : PiLp 2 fun _ : Fin (n + 2) => ℍ[ℝ] => a i) h4)
  refine ⟨?_, fun i => ?_⟩
  · have h8 := (MetricBundle.hasDerivAt_cylinder h6).unique (hasDerivAt_const t (φ (ρ x)))
    exact (zero_add _).symm.trans ((congrArg (· + _) h8.symm).trans (h7 0))
  · exact (congrArg (· + _) (MetricBundle.cylinder_deriv_succ h6 i)).symm.trans (h7 i.succ)

/-- **The connection has no component in the direction of the time** on the ends. -/
theorem apply_zero (ht : (t, x) ∈ e.source) : A (e (t, x)) 0 = 0 := by
  have h1 := (h.isIdentification.forms.isSmoothAt_comp_iff ht).2 (hA.isConnection.1.isSmoothAt _)
  have h2 := Q.toMetricBundle.isParallel_headForm.isSmoothAt
    (Q.toMetricBundle.isParallel_tailForm.isSmoothAt h1)
  refine (congrArg (fun a : PiLp 2 fun _ : Fin (n + 2) => ℍ[ℝ] => a 0)
    (eq_of_dense h1 h2 h.dense ?_)).trans rfl
  filter_upwards [e.open_source.mem_nhds ht] with p hp hpR hpr
  refine PiLp.ext fun i => Fin.cases ?_ (fun i => rfl) i
  refine InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie (hA.isConnection.2 _ 0) fun w => ?_
  obtain ⟨φ, rfl, hφ, h0⟩ := hA.exists_section h hp hpR hpr w
  exact (hA.comp h hp hpR hφ h0).1

variable {E₅ : Type*} [NormedAddCommGroup E₅] [NormedSpace ℝ E₅] [FiniteDimensional ℝ E₅]
  {H₅ : Type*} [TopologicalSpace H₅] {I₅ : ModelWithCorners ℝ E₅ H₅} [I₅.Boundaryless] {N' : Type*}
  [TopologicalSpace N'] [OrbifoldSpace I₅ N'] {T₂ : MetricFrame I₅ N' (n + 2)}
  {F₂ : QuaternionBundle T₂} {i : OpenPartialHomeomorph (ℝ × Y) N'}
  {e' : OpenPartialHomeomorph (ℝ × Y') N'} {A' : N' → PiLp 2 fun _ : Fin (n + 2) => ℍ[ℝ]} {t' : ℝ}

/-- Connections over ends with the same slices agree at regular points. -/
private theorem apply_eq (ht : (t, x) ∈ e.source) (hx : x ∈ R) (hA' : IsStaticOn F F₂ i α A')
    (h' : IsEndOver Q F₂ i e' ρ R) (ht' : (t', x) ∈ e'.source)
    (hr : lift x ∈ (regular : Set (Cover I Y'))) : A (e (t, x)) = A' (e' (t', x)) := by
  refine PiLp.ext fun l => sub_eq_zero.1
    (InstantonKnot.QuaternionBundle.eq_zero_of_forall_lie ?_ fun w => ?_)
  · rw [Quaternion.re_sub, hA.isConnection.2, hA'.isConnection.2, sub_zero]
  obtain ⟨φ, rfl, hφ, h0⟩ := hA.exists_section h ht hx hr w
  obtain ⟨h1, h2⟩ := hA.comp h ht hx hφ h0
  obtain ⟨h3, h4⟩ := hA'.comp h' ht' hx hφ h0
  have h5 : ⁅A (e (t, x)) l, φ (ρ x)⁆ = ⁅A' (e' (t', x)) l, φ (ρ x)⁆ :=
    Fin.cases (h1.trans h3.symm) (fun l => add_left_cancel ((h2 l).trans (h4 l).symm)) l
  rw [Ring.lie_def, Ring.lie_def] at h5
  rw [Ring.lie_def, sub_mul, mul_sub, sub_sub_sub_comm, h5, sub_self]

/-- **The slices of two orbifolds** with the same static part have the same connections. -/
theorem eq_of_ends (ht : ∀ x, (t, x) ∈ e.source) (hA' : IsStaticOn F F₂ i α A')
    (h' : IsEndOver Q F₂ i e' ρ R) (ht' : ∀ x, (t', x) ∈ e'.source)
    {B B' : Y' → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]} (hB : Q.IsConnection B)
    (hB' : Q.IsConnection B') (hAB : ∀ x, A (e (t, x)) = headForm (n + 1) ℍ[ℝ] (B x))
    (hAB' : ∀ x, A' (e' (t', x)) = headForm (n + 1) ℍ[ℝ] (B' x)) : B = B' := funext fun x => by
  have h1 := eq_of_dense (hB.comp_snd.1.isSmoothAt (0, x)) (hB'.comp_snd.1.isSmoothAt (0, x))
    h.dense (.of_forall fun p hp hpr => ?_)
  · exact PiLp.ext fun l => congrArg (fun a : PiLp 2 fun _ : Fin (n + 2) => ℍ[ℝ] => a l.succ) h1
  · rw [← hAB, ← hAB', hA.apply_eq h (ht _) hp hA' h' (ht' _) hpr]

end IsStaticOn

/-- **The static part**, where the connection is the given one. -/
theorem IsStaticOn.apply_eq_headForm (hA : IsStaticOn F F₁ j α A) (hα : F.IsConnection α)
    {e : OpenPartialHomeomorph (ℝ × Y) N} {R : Set Y} (h : IsEndOver F F₁ j e id R) {q : ℝ × Y}
    (hq : q ∈ e.source) : A (e q) = headForm (n + 1) ℍ[ℝ] (α q.2) := by
  refine eq_of_dense ((h.isIdentification.forms.isSmoothAt_comp_iff hq).2
    (hA.isConnection.1.isSmoothAt _)) (hα.comp_snd.1.isSmoothAt q) h.dense ?_
  filter_upwards [e.open_source.mem_nhds hq] with p hp hpR hpr
  exact hA.apply_eq h hp hpR (isStaticOn_refl hα) (e' := .refl (ℝ × Y))
    ⟨F.cylinder.toMetricBundle.isIdentification_refl, h.isOpen, h.dense,
      fun {q} _ _ => ⟨q.1, trivial, rfl⟩⟩ (mem_univ p) hpr

end Ends

end FurtherProofs.Orbifold.Join
