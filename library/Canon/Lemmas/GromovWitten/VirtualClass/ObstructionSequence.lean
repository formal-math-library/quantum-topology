/-
The obstruction of maps of curves with attached spheres.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionTheory
import Canon.Lemmas.GromovWitten.VirtualClass.PartVelocity
import Canon.Lemmas.GromovWitten.VirtualClass.PolarJoinTailed
import Canon.Lemmas.GromovWitten.VirtualClass.TailedForms

/-!
# The obstruction of maps of curves with attached spheres

The domain of a map `f` to the sphere with poles of given orders is a stable curve `C` with spheres
attached.  The map is given by its polar parts.  At every pole a number `u` and a polynomial
describe the polar part, and there is a sphere where the number is zero.  The residues of the polar
parts with the regular differentials of `C` are a map to the dual of `H⁰(C, ω)`, and `f` is a zero
of it.  Its derivative at `f` is the obstruction of `f` relative to the nodal curves: on the vectors
that keep the nodes, the kernel are the sections of `f^* O(1)`, up to the infinitesimal
automorphisms of the spheres, and the cokernel is `H¹(f^* O(1))`.

## Main definitions

* `GromovWitten.PolarMap.ObstructionSequence`: the exact sequence.

## Main results

* `GromovWitten.IsPolarJoin.nonempty_obstructionSequence`: the derivative of the residues has such a
  sequence.
-/

open Filter Set Topology Function Module RiemannSurface StableMappingClass.Moduli
  TopologicalRecursion StableMappingClass.Recon Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace StableMappingClass.Moduli.NodalCurve.IsTailed

open GromovWitten GromovWitten.FixedMaps

variable {g n : ℕ} {μ : Fin n → ℕ} {B : NodalCurve n} {C : StableNodalCurve g n}
  {c : C.carrier → B.carrier} {T : Set (Fin n)} {b : Fin n → B.carrier} {z : Fin n → C.carrier → ℂ}

/-- Coordinates at the marked points of the stable curve are part of some on the whole curve. -/
private theorem exists_coordinates (h : B.IsTailed C c T b)
    (hz : ∀ k, RiemannSurface.order (z k) (C.mark k) = 1) : ∃ z' : Fin n → B.carrier → ℂ,
      (∀ k, RiemannSurface.order (z' k) (B.mark k) = 1) ∧ ∀ k ∉ T, z' k ∘ c = z k := by
  classical
  refine ⟨fun k => if k ∈ T then fun y => chartAt ℂ (B.mark k) y - chartAt ℂ (B.mark k) (B.mark k)
    else extend c (z k) 0, fun k => ?_, fun k hk => ?_⟩
  · beta_reduce
    split_ifs with hk
    · refine (meromorphicOrderAt_congr (eventually_of_mem (mem_nhdsWithin_of_mem_nhds
        ((chartAt ℂ (B.mark k)).open_target.mem_nhds (mem_chart_target ℂ _))) fun w hw => ?_)).trans
          meromorphicOrderAt_id_sub_const
      exact congrArg (· - _) ((chartAt ℂ (B.mark k)).right_inv hw)
    · rw [h.mark_eq k hk, ← order_comp_isLocalDiffeomorphAt (isLocalDiffeomorphAt_of_injOn
        isOpen_univ h.mdifferentiable.mdifferentiableOn h.isOpenEmbedding.injective.injOn
        (mem_univ _)), extend_comp h.isOpenEmbedding.injective]
      exact hz k
  · beta_reduce
    rw [if_neg hk, extend_comp h.isOpenEmbedding.injective]

open scoped Classical in
/-- **The residues on the stable curve** are those on the whole curve, without the marked points on
the attached spheres. -/
theorem exists_principalForm_eq (h : B.IsTailed C c T b)
    (hz : ∀ k, RiemannSurface.order (z k) ((toNodalCurve C).mark k) = 1) :
    ∃ (z' : Fin n → B.carrier → ℂ) (hz' : ∀ k, RiemannSurface.order (z' k) (B.mark k) = 1),
      ∀ a θ, principalForm (μ := μ) hz' a θ = principalForm (μ := μ) hz
        (fun k => if k ∈ T then 0 else a k) (h.forms θ) := by
  obtain ⟨z', hz', hc⟩ := h.exists_coordinates hz
  refine ⟨z', hz', fun a θ => ?_⟩
  have hb {k} : B.mark k ∉ B.branchSet := fun ⟨p, hp⟩ => B.mark_ne_branch k p hp.symm
  rw [principalForm_apply, principalForm_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ T
  · refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
    · refine (residue_congr (g := fun _ => 0) ?_).trans
        (residue_eq_zero_of_analyticAt analyticAt_const)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (h.eventually_eq_zero θ hk)] with w hw
      exact mul_eq_zero_of_right _ hw
    · refine (residue_congr (g := fun _ => 0) (.of_forall fun w => ?_)).trans
        (residue_eq_zero_of_analyticAt analyticAt_const)
      simp [principalParts, hk]
  · have h1 := h.residueAt_forms θ (R := principalParts a z' k) (y := C.mark k)
      (by rw [← h.mark_eq k hk]; exact meromorphicAt_principalParts_mark hz' a k)
      (by rw [← h.mark_eq k hk]; exact hb)
    rw [h.mark_eq k hk, ← h1]
    refine residue_congr (.of_forall fun w => ?_)
    have h2 w := congrFun (hc k hk) w
    simp only [principalParts, if_neg hk, ← h2]
    rfl

end StableMappingClass.Moduli.NodalCurve.IsTailed

namespace GromovWitten

open FixedMaps

variable {g m n : ℕ} {μ : Fin n → ℕ}

/-- **The derivative of the residues is the obstruction of the map.**  Here `ρ` sends vectors `E` at
a stable curve `C` to linear forms on the regular differentials of `C`, and `D` is its derivative at
`x`.  The domain of the polar map `P` is the curve `C` with spheres attached, one for every pole `k`
with `u x k = 0`.  The sequence

`H⁰(P^* O(1)) → V → H⁰(C, ω)^* → H¹(P^* O(1)) → 0`

is exact, where `V` are the vectors `v` with `u v k = 0` for these `k`, which keep the nodes of the
domain, and the second map is `D`.  This is the obstruction theory of `P` relative to the nodal
curves: the sections of `O(1)` are the vector fields of the sphere that vanish at `∞`, where the
poles of `P` are given.  The kernel of the first map has one dimension for every sphere: its
infinitesimal automorphisms.  The last space is by `GromovWitten.FixedMaps.serreDuality` the dual of
the differentials with values in `P^* O(-1)`, and the last map is the dual of their restriction to
`C`.  The other vectors smooth the nodes at which the spheres are attached.  There `D` is the
product of the differentials at the node: that of `P` on the sphere, and the regular one on `C`. -/
structure PolarMap.ObstructionSequence (P : PolarMap μ) {C : StableNodalCurve g m} {E : Type}
    [AddCommGroup E] [Module ℂ E] (ρ : E → Dual ℂ (regularOneForms C.node))
    (u : E →ₗ[ℂ] Fin n → ℂ) (x : E) where
  /-- The curve `C` in the domain of `P`. -/
  embedding : C.carrier → P.curve.carrier
  mdifferentiable_embedding : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) embedding
  isOpenEmbedding_embedding : IsOpenEmbedding embedding
  mark_mem_range_iff : ∀ k, P.curve.mark k ∈ range embedding ↔ u x k ≠ 0
  nodes_eq : P.curve.nodes = C.nodes + {k | u x k = 0}.ncard
  /-- The derivative of `ρ` at `x`. -/
  derivative : E →ₗ[ℂ] Dual ℂ (regularOneForms C.node)
  hasLineDerivAt : ∀ v ω, HasLineDerivAt ℂ (fun y => ρ y ω) (derivative v ω) x v
  /-- The vectors of the sections of `P^* O(1)`. -/
  ofSections : lineSections P.curve.node P.toFun 1 →ₗ[ℂ] E
  finrank_ker : finrank ℂ (LinearMap.ker ofSections) = {k | u x k = 0}.ncard
  mem_range_ofSections : ∀ v, v ∈ LinearMap.range ofSections ↔
    (∀ k, u x k = 0 → u v k = 0) ∧ derivative v = 0
  /-- The restriction of the differentials with values in `P^* O(-1)` to the curve `C`. -/
  restrict : lineForms P.curve.node P.toFun (-1) →ₗ[ℂ] regularOneForms C.node
  isPullbackAt_restrict : ∀ θ y, embedding y ∉ P.curve.branchSet →
    IsPullbackAt embedding (restrict θ : atlas ℂ C.carrier → ℂ → ℂ) (θ.1 false) y
  injective_restrict : Injective restrict
  mem_range_restrict : ∀ ω, ω ∈ LinearMap.range restrict ↔
    ∀ v, (∀ k, u x k = 0 → u v k = 0) → derivative v ω = 0
  /-- Vectors that smooth the nodes at which the spheres are attached. -/
  smoothing : Fin n → E
  apply_smoothing : ∀ k, u (smoothing k) = Pi.single k 1
  derivative_smoothing : ∀ k, u x k = 0 → ∃ y b w, s(embedding y, b) ∈ P.curve.nodePairs ∧
    b ∈ connectedComponent (P.curve.mark k) ∧ w ≠ 0 ∧ ∀ ω, derivative (smoothing k) ω =
      curveDeriv P.toFun b w * coefficient (chartAt ℂ y) y (ω : atlas ℂ C.carrier → ℂ → ℂ)

/-- The **numbers of the polar parts** of a vector of the chart at a stable vertex. -/
def polarNumbers (μ : Fin n → ℕ) :
    (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) × (Unit → ℂ) →ₗ[ℂ] Fin n → ℂ :=
  LinearMap.pi fun k => LinearMap.fst ℂ ℂ _ ∘ₗ LinearMap.proj k ∘ₗ LinearMap.fst ℂ _ (Unit → ℂ)

/-- The derivative of a function to the plane, as a map to the sphere. -/
private theorem curveDeriv_coe_onePoint {F : ℂ → ℂ} {F' z : ℂ} (h : HasDerivAt F F' z) :
    curveDeriv (fun w => (F w : OnePoint ℂ)) z 1 = F' := by
  have h1 : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (fun w => (F w : OnePoint ℂ)) z (.toSpanSingleton ℂ F') := by
    refine ⟨OnePoint.continuous_coe.continuousAt.comp h.continuousAt, ?_⟩
    have he : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) z (fun w => (F w : OnePoint ℂ)) = F := by
      funext w
      simp [writtenInExtChartAt, extChartAt, chartAt, ChartedSpace.chartAt, chartZero_coe]
    rw [he]
    exact h.hasFDerivAt.hasFDerivWithinAt
  exact (congrArg (fun L : ℂ →L[ℂ] ℂ => L 1) h1.mfderiv).trans (one_mul F')

/-- **The residues of a simple pole** at one marked point. -/
private theorem exists_principalForm_eq_coefficient {C : NodalCurve n} {z : Fin n → C.carrier → ℂ}
    (hz : ∀ k, RiemannSurface.order (z k) (C.mark k) = 1) {k : Fin n} (hk : 0 < μ k) :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ {a : ∀ k, Fin (μ k) → ℂ} {s : ℂ}, (∀ i, a k i = if i.1 = 0 then s else 0) →
      (∀ l ≠ k, a l = 0) → ∀ ω : regularOneForms C.node, principalForm hz a ω =
        s * r * coefficient (chartAt ℂ (C.mark k)) (C.mark k) (ω : atlas ℂ C.carrier → ℂ → ℂ) := by
  have hz' : meromorphicOrderAt (z k ∘ (chartAt ℂ (C.mark k)).symm)
    (chartAt ℂ (C.mark k) (C.mark k)) = ((1 : ℤ) : WithTop ℤ) := hz k
  obtain ⟨h, hh, h0, he⟩ := (meromorphicOrderAt_eq_int_iff
    (meromorphicAt_of_meromorphicOrderAt_ne_zero ((hz k).trans_ne one_ne_zero))).1 hz'
  refine ⟨(h (chartAt ℂ (C.mark k) (C.mark k)))⁻¹, inv_ne_zero h0, fun {a s} ha ha0 ω => ?_⟩
  have h1 := ((analyticAt_const (v := s)).mul (hh.inv h0)).mul (analyticAt_chartMem_mark ω.2 k)
  rw [principalForm_apply, Finset.sum_eq_single k (fun l _ hl => ?_) (by simp)]
  · refine (residue_congr (he.mono fun w hw => ?_)).trans ((residue_div_sub h1).trans ?_)
    · have h2 : z k ((chartAt ℂ (C.mark k)).symm w) =
          (w - chartAt ℂ (C.mark k) (C.mark k)) * h w := by simpa using hw
      beta_reduce
      rw [principalParts, Finset.sum_eq_single ⟨0, hk⟩ (fun i _ hi => ?_) (by simp), ha, if_pos rfl,
        zero_add, pow_one, h2, mul_inv]
      · simp only [Pi.mul_apply, Pi.inv_apply]
        ring
      · rw [ha, if_neg fun h => hi (Fin.ext h), zero_mul]
    · rw [coefficient_chart ω.2 ⟨_, chart_mem_atlas ℂ _⟩ (mem_chart_source ℂ _)]
      rfl
  · refine (residue_congr (g := fun _ => 0) (.of_forall fun w => ?_)).trans
      (residue_eq_zero_of_analyticAt analyticAt_const)
    simp [principalParts, ha0 l hl]

/-- The derivative of a polar map at the point where a sphere is attached. -/
private theorem IsPolarJoin.exists_curveDeriv_eq {C : StableNodalCurve g n} {P : PolarMap μ}
    {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} {f : C.carrier → ℂ} {t : Fin n → ℂ}
    {c : C.carrier → P.curve.carrier} {j : Fin n → OnePoint ℂ → P.curve.carrier}
    (h : IsPolarJoin C x f P t c j) {k : Fin n} (hk : (x k).1 = 0) : ∃ w : ℂ, w ≠ 0 ∧
      curveDeriv P.toFun (j k ((0 : ℂ) : OnePoint ℂ)) w =
        (polarPolynomial (μ k) (x k).2).coeff 1 := by
  have hj := (h.sphere k hk).1.comp CFT.mdifferentiable_coe_onePoint
  have h1 := ((polarPolynomial (μ k) (x k).2).hasDerivAt 0).add_const (f (C.mark k))
  refine ⟨curveDeriv (fun w : ℂ => j k (w : OnePoint ℂ)) (0 : ℂ) 1, ?_, ?_⟩
  · exact (injective_curveDeriv hj ((h.sphere k hk).2.comp OnePoint.isOpenEmbedding_coe) 0).ne_iff'
      (map_zero _) |>.2 one_ne_zero
  · refine (curveDeriv_comp_at (P.mdifferentiable _) (hj 0) 1).symm.trans ?_
    refine (congrArg (curveDeriv · (0 : ℂ) 1) (funext fun w => h.apply_sphere k hk w)).trans
      ((curveDeriv_coe_onePoint h1).trans ?_)
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp

/-- **The residues of the polar parts have the obstruction of the map as their derivative.**  The
spheres are attached to the curve at the points where the number of the polar part is zero. -/
theorem IsPolarJoin.nonempty_obstructionSequence {C : StableNodalCurve g n} {P : PolarMap μ}
    {x : (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) × (Unit → ℂ)} {f : C.carrier → ℂ} {t : Fin n → ℂ}
    {c : C.carrier → P.curve.carrier} {j : Fin n → OnePoint ℂ → P.curve.carrier}
    (hj : IsPolarJoin C x.1 f P t c j) (hP : P.IsStable g) {z : Fin n → C.carrier → ℂ}
    (hz : ∀ k, RiemannSurface.order (z k) ((toNodalCurve C).mark k) = 1) :
    Nonempty (P.ObstructionSequence (C := C) (fun v => principalForm (μ := μ) hz
      (polarCoordinates (μ := μ) (Prod.fst v))) (polarNumbers μ) x) := by
  classical
  have := hP.connected
  have h := hj.isTailed
  obtain ⟨z', hz', hzz'⟩ := h.exists_principalForm_eq (μ := μ) hz
  have hbij := h.bijective_forms hP.genus_eq
  choose φ hφ hφV using fun k => exists_partVelocity_eq (P.order_pos k) (x.1 k)
  let Φ : (∀ i, Fin (μ i) → ℂ) →ₗ[ℂ] ∀ i, ℂ × (Fin (μ i - 1) → ℂ) :=
    LinearMap.pi fun k => φ k ∘ₗ LinearMap.proj k
  have hΦ a k (hk : (x.1 k).1 = 0) : (Φ a k).1 = 0 := (hφ k (a k)).1 hk
  have hΦV {v : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} (hv : ∀ k, (x.1 k).1 = 0 → (v k).1 = 0) :
      ∃ a, Φ a = v := by
    choose a ha using fun k => hφV k (v k) (hv k)
    exact ⟨a, funext ha⟩
  let D := principalForm (μ := μ) hz ∘ₗ (LinearMap.pi fun k => partVelocity (x.1 k) ∘ₗ
    LinearMap.proj k) ∘ₗ LinearMap.fst ℂ (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (Unit → ℂ)
  have hD a θ w : D (Φ a, w) (h.forms θ) = principalForm hz' a θ := by
    rw [hzz']
    refine congrArg (principalForm (μ := μ) hz · _) (funext fun k => ?_)
    split_ifs with hk
    · refine funext fun i => (partVelocity_of_eq_zero hk _ i).trans ?_
      exact (congrArg (ite _ · 0) (mul_eq_zero_of_right _ (hΦ a k hk))).trans (ite_self 0)
    · exact (hφ k (a k)).2 hk
  obtain ⟨y₀, hy₀⟩ : ∃ y, P.toFun y ≠ ∞ := by
    obtain ⟨⟨y⟩, -⟩ := (connectedSpace_glued_iff _).1 hP.connected
    obtain ⟨y, -, hy⟩ := exists_mem_connectedComponent_notMem (finite_range P.curve.mark) y
    exact ⟨y, (P.toFun_eq_infty_iff y).not.2 hy⟩
  let S := (Φ ∘ₗ PolarMap.sectionPolarParts hz').prod (LinearMap.pi fun _ : Unit =>
    LinearMap.proj (R := ℂ) (φ := fun _ : P.curve.carrier => ℂ) y₀ ∘ₗ
      LinearMap.proj (R := ℂ) (φ := fun _ : Bool => P.curve.carrier → ℂ) false ∘ₗ
        (lineSections P.curve.node P.toFun 1).subtype)
  have hS {a} (ha : principalForm hz' a = 0) (w : ℂ) :
      ∃ s, PolarMap.sectionPolarParts hz' s = a ∧ s.1 false y₀ = w := by
    obtain ⟨s, rfl⟩ := (PolarMap.exact_sectionPolarParts hz' a).1 ha
    have h1 := (PolarMap.exact_constantSections hz' hP.connected _).2
      (mem_range_self (w - s.1 false y₀))
    exact ⟨s + P.constantSections (w - s.1 false y₀), by rw [map_add, h1, add_zero],
      (congrArg (s.1 false y₀ + ·) (P.constantSections_apply _ hy₀)).trans (add_sub_cancel _ _)⟩
  refine ⟨{ embedding := c, mdifferentiable_embedding := h.mdifferentiable,
            isOpenEmbedding_embedding := h.isOpenEmbedding,
            mark_mem_range_iff := fun k => ⟨fun hk h0 => ?_, fun hk => ?_⟩, nodes_eq := h.nodes_eq,
            derivative := D, hasLineDerivAt := fun v ω => ?_,
            ofSections := S, finrank_ker := ?_, mem_range_ofSections := fun v => ⟨?_, ?_⟩,
            restrict := h.forms ∘ₗ P.toRegularForms,
            isPullbackAt_restrict := fun θ _ hy => h.isPullbackAt_forms (P.toRegularForms θ) hy,
            injective_restrict := h.injective_forms.comp P.toRegularForms_injective,
            mem_range_restrict := fun ω => ⟨?_, fun hω => ?_⟩,
            smoothing := fun k => (Pi.single k (1, 0), 0), apply_smoothing := fun k => ?_,
            derivative_smoothing := fun k hk => ?_ }⟩
  · exact h.compl_range_eq.superset (mem_iUnion₂.2 ⟨k, h0, mem_connectedComponent⟩) hk
  · exact h.mark_eq k hk ▸ mem_range_self _
  · exact ((principalForm (μ := μ) hz).flip ω).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => hasDerivAt_polarCoordinates x.1 v.1 i j)
  · let N : LinearMap.ker S →ₗ[ℂ] LinearMap.ker Φ :=
      (PolarMap.sectionPolarParts hz' ∘ₗ (LinearMap.ker S).subtype).codRestrict _ fun s =>
        congrArg Prod.fst s.2
    have hN : Bijective N := by
      refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => ?_, fun a => ?_⟩
      · obtain ⟨w, hw⟩ := (PolarMap.exact_constantSections hz' hP.connected s.1).1
          (congrArg Subtype.val hs)
        have h1 : s.1.1 false y₀ = 0 := congrFun (congrArg Prod.snd s.2) ()
        rw [← hw, P.constantSections_apply _ hy₀] at h1
        rw [h1, map_zero] at hw
        exact Subtype.ext hw.symm
      · obtain ⟨s, hs, hs0⟩ := hS (a := a.1) (LinearMap.ext fun θ => (hD a.1 θ 0).symm.trans
          (by rw [a.2]; exact LinearMap.congr_fun (map_zero D) _)) 0
        exact ⟨⟨s, Prod.ext ((congrArg Φ hs).trans a.2) (funext fun _ => hs0)⟩, Subtype.ext hs⟩
    let q : (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) →ₗ[ℂ] {k | (x.1 k).1 = 0} → ℂ :=
      LinearMap.pi fun k => LinearMap.fst ℂ ℂ _ ∘ₗ LinearMap.proj k.1
    have hq : Surjective q := fun a =>
      ⟨fun k => (if hk : (x.1 k).1 = 0 then a ⟨k, hk⟩ else 0, 0), funext fun k => dif_pos k.2⟩
    have hrange : LinearMap.range Φ = LinearMap.ker q := by
      ext v
      exact ⟨fun ⟨a, ha⟩ => ha ▸ funext fun k => hΦ a k k.2, fun hv =>
        hΦV fun k hk => congrFun hv ⟨k, hk⟩⟩
    have h1 := Φ.finrank_range_add_finrank_ker
    have h2 := q.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hq, finrank_top, Module.finrank_pi, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq] at h2
    have h3 : finrank ℂ (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) = finrank ℂ (∀ i, Fin (μ i) → ℂ) := by
      rw [finrank_pi_fintype, finrank_pi_fintype]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := P.order_pos i
      rw [finrank_prod, finrank_self, finrank_fin_fun, finrank_fin_fun]
      omega
    rw [hrange] at h1
    refine (LinearEquiv.ofBijective N hN).finrank_eq.trans
      (Eq.trans (b := {k | (x.1 k).1 = 0}.ncard) ?_ rfl)
    omega
  · rintro ⟨s, rfl⟩
    refine ⟨hΦ _, LinearMap.ext fun ω => ?_⟩
    obtain ⟨θ, rfl⟩ := hbij.2 ω
    have h1 := (PolarMap.exact_sectionPolarParts hz' _).2 (mem_range_self s)
    exact (hD _ θ _).trans ((LinearMap.congr_fun h1 θ).trans rfl)
  · rintro ⟨h1, h2⟩
    obtain ⟨v, w⟩ := v
    obtain ⟨a, rfl⟩ := hΦV (v := v) h1
    obtain ⟨s, rfl, hs⟩ := hS
      (LinearMap.ext fun θ => (hD a θ w).symm.trans (LinearMap.congr_fun h2 _)) (w ())
    exact ⟨s, Prod.ext rfl (funext fun _ => hs)⟩
  · rintro ⟨θ, rfl⟩ ⟨v, w⟩ hv
    obtain ⟨a, rfl⟩ := hΦV (v := v) hv
    have h1 := (PolarMap.exact_toRegularForms hz' _).2 (mem_range_self θ)
    exact (hD a _ w).trans (LinearMap.congr_fun h1 a)
  · obtain ⟨θ, rfl⟩ := hbij.2 ω
    obtain ⟨θ, rfl⟩ := (PolarMap.exact_toRegularForms hz' θ).1 (LinearMap.ext fun a =>
      (hD a θ 0).symm.trans (hω _ (hΦ a)))
    exact ⟨θ, rfl⟩
  · funext l
    rcases eq_or_ne l k with rfl | hl
    · simp [polarNumbers]
    · simp [polarNumbers, hl]
  · obtain ⟨r, hr, hω⟩ := exists_principalForm_eq_coefficient hz (P.order_pos k)
    obtain ⟨w, hw, hwP⟩ := hj.exists_curveDeriv_eq hk
    refine ⟨C.mark k, j k ((0 : ℂ) : OnePoint ℂ), r * w, (hj.mem_nodePairs _).2 (.inr ⟨k, hk, rfl⟩),
      ((h.special_eq k hk).superset (mem_insert _ _)).2, mul_ne_zero hr hw, fun ω => ?_⟩
    refine (hω (s := (polarPolynomial (μ k) (x.1 k).2).coeff 1) (fun i => ?_) (fun l hl => ?_)
      ω).trans (congrArg (· * _) ?_)
    · refine (partVelocity_of_eq_zero hk _ i).trans ?_
      simp
    · refine (congrArg (partVelocity (x.1 l)) ?_).trans (map_zero _)
      simp [hl]
    · rw [← hwP, ← smul_eq_mul r w, map_smul, smul_eq_mul, mul_comm]

end GromovWitten
