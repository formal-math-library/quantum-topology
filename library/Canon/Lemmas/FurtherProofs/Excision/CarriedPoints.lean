/-
Framed critical points and trajectories of a twisted instanton complex under isomorphisms.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderSections
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.TransportOne
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.TransportTrans
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.TwistedIsoOne
import Canon.Lemmas.FurtherProofs.Excision.ExtendedRotations
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CarriedOperators

/-!
# Framed critical points and isomorphisms

The perturbation of a twisted instanton complex is invariant under the isomorphisms of the enlarged
gauge group.  So these carry framed critical points to such, and trajectories to trajectories with
the same sign.

## Main definitions

* `FarTopology.Excision.TwistedFloerData.conjugateEquiv`: the orienting sections.
* `FarTopology.Excision.TwistedFloerData.OrientedPoint.IsCarried`: a framed critical point is
  carried to another one.

## Main results

* `FarTopology.Excision.TwistedFloerData.IsIncidence.exists_isCarried`: trajectories.
* `FarTopology.Excision.TwistedFloerData.samePoint_iff_of_isCarried`: the relation of framed
  critical points.
-/

open scoped ContDiff
open Set InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.TwistedOrientation
open FarTopology.InstantonClosed (BorderEquiv)
open FurtherProofs.Orbifold.Official
open FarTopology.Excision.FrameHolonomy (isBundleIso_star)
open SingularInstanton (Border)

noncomputable section

namespace FarTopology.Excision.TwistedFloerData

section Sections

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] {K w : Set Y} {A : BifoldAtlas 3 I Y K}
  {P Q : BifoldBundle A} {τ : FrameZeroForm A}

/-- Isomorphisms of bundles as changes of the orienting sections. -/
def conjugateEquiv (hτ : P.IsBundleIso Q τ) :
    BorderEquiv (orientingSections P) (orientingSections P) (pointEvaluations A)
      (orientingSections Q) (orientingSections Q) (pointEvaluations A) :=
  let E : PairPaths A ≃ₗ[ℝ] PairPaths A :=
    { conjLinear (extendByOne τ) with
      invFun := conjugateBy (extendByOne fun i r => star (τ i r))
      left_inv := fun u => funext fun t => Prod.ext
        (funext fun i => funext fun x => star_extendByOne_conj hτ i x _)
        (funext fun i => funext fun x => funext fun μ => star_extendByOne_conj hτ i x _)
      right_inv := fun u => funext fun t => Prod.ext
        (funext fun i => funext fun x => extendByOne_conj_star hτ i x _)
        (funext fun i => funext fun x => funext fun μ => extendByOne_conj_star hτ i x _) }
  have hm (u) : E u ∈ orientingSections Q ↔ u ∈ orientingSections P :=
    ⟨fun hu => E.symm_apply_apply u ▸
      conjugateBy_mem (isBundleIso_extendByOne (isBundleIso_star hτ)) hu,
      conjugateBy_mem (isBundleIso_extendByOne hτ)⟩
  { unknown := E
    rhs := E
    mem_unknown := hm
    mem_rhs := hm
    mem_form := fun q => ⟨fun hq => by
      have h := pointEvaluation_conjugateBy (extendByOne τ) hq
      rwa [show (fun u => q (E.symm (conjugateBy (extendByOne τ) u))) = q from
        funext fun u => congrArg q (E.symm_apply_apply u)] at h, pointEvaluation_conjugateBy _⟩ }

private theorem conjugateEquiv_apply (hτ : P.IsBundleIso Q τ) (u : PairPaths A) :
    (conjugateEquiv hτ).unknown u = conjugateBy (extendByOne τ) u ∧
      (conjugateEquiv hτ).rhs u = conjugateBy (extendByOne τ) u :=
  ⟨rfl, rfl⟩

/-- A border which frames an operator on the orienting sections is carried as by conjugation. -/
theorem push_conjugateEquiv (hτ : P.IsBundleIso Q τ) {D : PairPaths A → PairPaths A}
    {f : Border (PairPaths A) (PairPaths A)}
    (hf : f.IsFraming D (orientingSections P) (orientingSections P) (pointEvaluations A)) :
    (conjugateEquiv hτ).push f =
      f.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r)) := by
  rw [transport_conjugateBy_congr hf (τ' := extendByOne τ)
    fun i x hx => (extendByOne_of_mem hx).symm, star_extendByOne]
  rfl

/-- The velocity of a carried path of connections is the carried velocity. -/
theorem conjugateEquiv_velocity (hτ : P.IsBundleIso Q τ) {B : ℝ → FrameOneForm A}
    (hB : ∀ t, P.IsConnection (B t))
    (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)) :
    (conjugateEquiv hτ).unknown (velocity B) = velocity fun t => carriedForm τ (B t) := by
  refine funext fun t => Prod.ext (funext fun i => funext fun x => ?_)
    (funext fun i => funext fun x => funext fun μ => ?_)
  · show extendByOne τ i x * 0 * star (extendByOne τ i x) = 0
    simp
  · show extendByOne τ i x * deriv (fun s => B s i x μ) t * star (extendByOne τ i x) =
      deriv (fun s => carriedForm τ (B s) i x μ) t
    by_cases hx : x ∈ A.domain i
    · have h1 : DifferentiableAt ℝ (fun s => B s i x μ) t :=
        (((hs i μ).contDiffAt ((isOpen_univ.prod (A.isOpen_domain i)).mem_nhds
          (mk_mem_prod (mem_univ t) hx))).comp t
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
      simp only [carriedForm, if_pos hx, extendByOne_of_mem hx]
      exact (((h1.hasDerivAt.const_mul _).sub_const _).mul_const _).deriv.symm
    · simp [carriedForm, hx, (hB _).2.1 i x hx]

end Sections

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)} {a : TwistedFloerData X φ}
  {p p' q q' : a.OrientedPoint} {τ σ : FrameZeroForm a.atlas} {ε : ℤ}

/-- Isomorphisms in the enlarged gauge group keep invariant perturbations. -/
theorem keeps_of_isInvariantPerturbation {π : Perturbation a.atlas univ X.curve}
    (hπ : IsInvariantPerturbation φ π) {c c' : MarkedConnection a.atlas univ X.curve}
    (h : IsTwistedIso φ c c' τ) : Keeps π c.spin c'.spin τ := fun B hB =>
  (hπ ⟨c.bundle, B, hB, c.spin, c.isMarking⟩
    ⟨c'.bundle, carriedForm τ B, isConnection_carriedForm h.1 hB, c'.spin, c'.isMarking⟩ τ
    ⟨h.1, carries_carriedForm h.1, h.2.2⟩).symm

/-- Isomorphisms in the enlarged gauge group keep the perturbation. -/
theorem keeps_of_isTwistedIso {c c' : MarkedConnection a.atlas univ X.curve}
    (h : IsTwistedIso φ c c' τ) : Keeps a.perturbation c.spin c'.spin τ :=
  keeps_of_isInvariantPerturbation a.invariantPerturbation.2 h

/-- The operators along corresponding paths of connections correspond. -/
theorem pathOperator_conjugateEquiv {c c' : MarkedConnection a.atlas univ X.curve}
    (h : IsTwistedIso φ c c' τ) {B : ℝ → FrameOneForm a.atlas}
    (hB : ∀ t, c.bundle.IsConnection (B t)) (s : ℝ → ℝ) (u : PairPaths a.atlas)
    (hu : u ∈ orientingSections c.bundle) :
    pathOperator a.field a.perturbation c'.spin (fun t => carriedForm τ (B t)) s
        ((conjugateEquiv h.1).unknown u) =
      (conjugateEquiv h.1).rhs (pathOperator a.field a.perturbation c.spin B s u) := by
  have hτ := isBundleIso_extendByOne h.1
  have hk : Keeps a.perturbation c.spin c'.spin (extendByOne τ) := fun B hB => by
    rw [carriedForm_extendByOne, keeps_of_isTwistedIso h B hB]
  rw [(conjugateEquiv_apply h.1 _).1, (conjugateEquiv_apply h.1 _).2]
  exact hk.pathOperator_conjugateBy a.field hτ a.bifold.isOriented hB
    (fun t => isConnection_carriedForm h.1 (hB t))
    (fun t => carriedForm_extendByOne τ (B t) ▸ carries_carriedForm hτ) s hu

/-- The operators of corresponding critical points correspond. -/
theorem endOperator_conjugateEquiv {c c' : MarkedConnection a.atlas univ X.curve}
    (h : IsTwistedIso φ c c' τ) (u : PairPaths a.atlas) (hu : u ∈ orientingSections c.bundle) :
    endOperator a.field a.perturbation c'.spin c'.form ((conjugateEquiv h.1).unknown u) =
      (conjugateEquiv h.1).rhs (endOperator a.field a.perturbation c.spin c.form u) := by
  have h1 := pathOperator_conjugateEquiv h (fun _ => c.isConnection)
    (fun t => Real.smoothTransition (-t)) u hu
  rw [← eq_carriedForm_of_carries h.1.2.1 c'.isConnection.2.1 h.2.1] at h1
  exact h1

/-- Isomorphisms carry framings of critical points to framings. -/
theorem OrientedPoint.isFraming_transport (p : a.OrientedPoint) {c : a.CriticalPoint}
    (h : IsTwistedIso φ p.connection c.1 τ) :
    (p.framing.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))).IsFraming
      (endOperator a.field a.perturbation c.1.spin c.1.form) (orientingSections c.1.bundle)
      (orientingSections c.1.bundle) (pointEvaluations a.atlas) := by
  rw [← push_conjugateEquiv h.1 p.isFraming]
  exact ((conjugateEquiv h.1).isFraming_push_on (endOperator_conjugateEquiv h) _).2 p.isFraming

/-- The framed critical point `p'` is `p`, carried along the isomorphism `τ`. -/
structure OrientedPoint.IsCarried (p p' : a.OrientedPoint) (τ : FrameZeroForm a.atlas) : Prop where
  isTwistedIso : IsTwistedIso φ p.connection p'.connection τ
  framing_eq : p'.framing =
    p.framing.transport (conjugateBy τ) (conjugateBy fun i r => star (τ i r))

/-- Framed critical points can be carried along isomorphisms. -/
theorem OrientedPoint.exists_isCarried (p : a.OrientedPoint) {c : a.CriticalPoint}
    (h : IsTwistedIso φ p.connection c.1 τ) : ∃ p' : a.OrientedPoint, p'.point = c ∧
      p.IsCarried p' τ :=
  ⟨⟨c, _, p.isFraming_transport h⟩, rfl, h, rfl⟩

/-- **Trajectories** and their signs are carried along isomorphisms. -/
theorem IsIncidence.exists_isCarried {O : Set (ℝ → FrameOneForm a.atlas)} (h : IsIncidence p O q ε)
    (hp : p.IsCarried p' τ) : ∃ q' : a.OrientedPoint, q.IsCarried q' τ ∧
      IsIncidence p' ((fun B t => carriedForm τ (B t)) '' O) q' ε := by
  obtain ⟨B, hβ, hq, rfl, hf, hi, bB, c, ⟨hm, hn, hb, hv⟩, hc, T₀, hT⟩ := h
  obtain ⟨⟨⟨P, β, hβ', L, hL⟩, hcrit⟩, f, hfr⟩ := q
  cases hq
  obtain ⟨h, hp⟩ := hp
  have hk := keeps_of_isTwistedIso h
  have hβ' := isConnection_carriedForm h.1 hβ
  have hc' : carriedForm τ β ∈ criticalForms a.metric a.perturbation p'.connection.spin :=
    hk.mem_criticalSet h.1 hβ' (carries_carriedForm h.1) hcrit
  have hq := OrientedPoint.isFraming_transport (τ := τ)
    ⟨⟨⟨p.connection.bundle, β, hβ, p.connection.spin, p.connection.isMarking⟩, hcrit⟩, f, hfr⟩
    (c := ⟨⟨p'.connection.bundle, carriedForm τ β, hβ', p'.connection.spin,
      p'.connection.isMarking⟩, hc'⟩) ⟨h.1, carries_carriedForm h.1, h.2.2⟩
  obtain ⟨hf', hi'⟩ := hk.isFlowLine h.1 p.connection.isConnection hβ hf
  rw [← eq_carriedForm_of_carries h.1.2.1 p'.connection.isConnection.2.1 h.2.1] at hf'
  set C := conjugateEquiv h.1
  have hop (s : ℝ → ℝ) := pathOperator_conjugateEquiv h hf.1 s
  refine ⟨⟨_, _, hq⟩, ⟨⟨h.1, carries_carriedForm h.1, h.2.2⟩, rfl⟩, fun t => carriedForm τ (B t),
    hβ', rfl, (range_comp _ _).symm, hf', hi' 1 hi, C.push bB, C.push c,
    ⟨hm, hn, (C.isFraming_push_on (hop _) bB).2 hb, fun i => ?_⟩,
    C.isComplexFraming_push (hop _) (fun u => ?_) (fun u => ?_) hc, T₀, fun T hT' => ?_⟩
  · show 0 < bB.Q (C.unknown.symm (velocity fun t => carriedForm τ (B t))) i
    rw [← conjugateEquiv_velocity h.1 hf.1 hf.2.1, LinearEquiv.symm_apply_apply]
    exact hv i
  · exact funext fun t => pairI_conjPair a.field (extendByOne τ) (u t)
  · exact funext fun t => pairI_conjPair a.field (extendByOne τ) (u t)
  · have key (s r : ℝ) (b : Border (PairPaths a.atlas) (PairPaths a.atlas)) :
        (C.push b).transport (translate s) (translate r) =
          C.push (b.transport (translate s) (translate r)) :=
      C.transport_push (k := translate s) (l := translate r) (fun _ => rfl) (fun _ => rfl) b
    obtain ⟨E, hE⟩ := exists_submodule_orientingSections (P := p.connection.bundle)
    have h1 := C.transportSign_push_on
      (hE ▸ fun w hw w' hw' => E.sub_mem hw hw') (hE ▸ E.zero_mem)
      (fun r => pathOperator_conjugateEquiv h (fun t => hf.1 (slideTime T r t)) _) (hT T hT')
    rw [C.push_append, C.push_append, ← key, ← key, ← key, ← key,
      push_conjugateEquiv h.1 p.isFraming, ← hp, push_conjugateEquiv h.1 hfr] at h1
    exact h1

/-- Isomorphisms which can be divided carry framed critical points back. -/
theorem OrientedPoint.IsCarried.symm
    (hφ : ∀ {c c' c'' : MarkedConnection a.atlas univ X.curve} {τ σ : FrameZeroForm a.atlas},
      IsTwistedIso φ c c' τ → IsTwistedIso φ c c'' σ →
        IsTwistedIso φ c' c'' fun i x => σ i x * star (τ i x))
    (hp : p.IsCarried p' τ) : p'.IsCarried p fun i x => star (τ i x) := by
  refine ⟨by simpa only [one_mul] using hφ hp.1 (isTwistedIso_one p.connection), ?_⟩
  rw [hp.2, transport_conjugateBy_trans, transport_conjugateBy_congr p.isFraming
    fun i x hx => (hp.1.1.2.1 i x hx).1]
  exact (transport_conjugateBy_one p.framing).symm

/-- **The relation of framed critical points** is carried along isomorphisms, if these can be
divided. -/
theorem samePoint_iff_of_isCarried
    (hφ : ∀ {c c' c'' : MarkedConnection a.atlas univ X.curve} {τ σ : FrameZeroForm a.atlas},
      IsTwistedIso φ c c' τ → IsTwistedIso φ c c'' σ →
        IsTwistedIso φ c' c'' fun i x => σ i x * star (τ i x))
    (hp : p.IsCarried p' τ) (hq : q.IsCarried q' σ) :
    SamePoint p q ε ↔ SamePoint p' q' ε := by
  have key {p p' q q' : a.OrientedPoint} {τ σ : FrameZeroForm a.atlas} (hp : p.IsCarried p' τ)
      (hq : q.IsCarried q' σ) (h : SamePoint p q ε) : SamePoint p' q' ε := by
    obtain ⟨ρ, hρ, rfl⟩ := h
    refine ⟨fun i x => σ i x * star (τ i x * star (ρ i x)), hφ (hφ hρ hp.1) hq.1, ?_⟩
    have h1 := p.isFraming_transport (c := q.point) hρ
    obtain ⟨E, hE⟩ := exists_submodule_orientingSections (P := q.connection.bundle)
    have h3 := (conjugateEquiv hq.1.1).relSign_push_on
      (hE ▸ fun w hw w' hw' => E.sub_mem hw hw') (hE ▸ E.zero_mem)
      (endOperator_conjugateEquiv hq.1)
      (p.framing.transport (conjugateBy ρ) (conjugateBy fun i r => star (ρ i r))) q.framing
    rw [push_conjugateEquiv hq.1.1 h1, push_conjugateEquiv hq.1.1 q.isFraming, ← hq.2,
      transport_conjugateBy_trans] at h3
    rw [hp.2, transport_conjugateBy_trans, ← h3, transport_conjugateBy_congr p.isFraming
      (τ := fun i x => σ i x * star (τ i x * star (ρ i x)) * τ i x) fun i x hx => by
        rw [star_mul, star_star, mul_assoc, mul_assoc, (hp.1.1.2.1 i x hx).1, mul_one]]
  exact ⟨key hp hq, key (hp.symm hφ) (hq.symm hφ)⟩

end FarTopology.Excision.TwistedFloerData
