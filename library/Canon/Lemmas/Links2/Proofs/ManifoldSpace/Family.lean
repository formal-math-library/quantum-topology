/-
Continuous families of submanifolds, in the proofs and officially.
-/
import Canon.CobordismProgram.Submanifolds.Proofs.Family
import Canon.Lemmas.Links2.ManifoldSpace.Family
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PreimageSubmanifold

/-!
# Continuous families of submanifolds

In the proofs a family of submanifolds of a vector space `E` over a topological space is a subset of
the product that is straightened, near each of its points, by local diffeomorphisms of `E` which
depend continuously on the parameter.  Officially the members are cut out, near each point, by
regular equations which depend continuously on the parameter, with all their derivatives.  The two
notions agree, for every finite-dimensional `E` and all parameters.

## Main results

* `Published2.Links.ManifoldSpace.isFibrewiseSubmanifold_iff`: charts and equations.
* `Published2.Links.ManifoldSpace.isContinuousFamily_iff`: continuous families of submanifolds.
* `Published2.Links.ManifoldSpace.isFamily_iff`: continuous families of submanifolds with a field.
-/

open Canon.Bordism CobordismProgram.Submanifolds Filter HigherBord Module Set
open Published2.ManifoldSpace
open scoped ContDiff Topology

namespace Published2.Links.ManifoldSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [TopologicalSpace P] {d : ℕ} {M : P → Set E}

/-- A linear subspace is the kernel of a linear map onto a Euclidean space. -/
private theorem exists_ker_eq (L : Submodule ℝ E) : ∃ (c : ℕ) (A : E →L[ℝ] Fin c → ℝ),
    c + finrank ℝ L = finrank ℝ E ∧ Function.Surjective A ∧ ∀ e, A e = 0 ↔ e ∈ L := by
  let e : (E ⧸ L) ≃ₗ[ℝ] (Fin (finrank ℝ (E ⧸ L)) → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp)
  exact ⟨_, (e.toLinearMap ∘ₗ L.mkQ).toContinuousLinearMap, L.finrank_quotient_add_finrank,
    e.surjective.comp L.mkQ_surjective, fun x => by simp⟩

/-- A fibrewise submanifold has local equations which depend continuously on the parameter. -/
private theorem exists_isFamilyEquation
    (h : IsFibrewiseSubmanifold d {q : E × P | q.1 ∈ M q.2}) (p : P) (x : E) (hx : x ∈ M p) :
    ∃ (c : ℕ) (f : P → E → Fin c → ℝ), c + d = finrank ℝ E ∧ IsFamilyEquation ⊤ M p x f := by
  classical
  obtain ⟨Φ, L, hpΦ, rfl, hsnd, hs, hs', hmem⟩ := h (x, p) hx
  obtain ⟨-, hAB⟩ := span_tangentConeAt_eq_map (p := (x, p)) hx hpΦ hsnd hs hs' hmem
  obtain ⟨c, A, hc, hA, hker⟩ := exists_ker_eq L
  have hΦ := hs.comp_left A
  obtain ⟨T, hT, O, hO, hTO⟩ := mem_nhds_prod_iff.1 (Φ.open_source.mem_nhds hpΦ)
  obtain ⟨O', hO', hOo, hpO⟩ := mem_nhds_iff.1 hO
  obtain ⟨r, hr, hrT⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hT
  have hsrc {e : E} (he : e ∈ Metric.closedBall x r) {q : P} (hq : q ∈ O') : (e, q) ∈ Φ.source :=
    hTO ⟨hrT he, hO' hq⟩
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f : P → E → Fin c → ℝ := fun q e => if q ∈ O' then b e • A (Φ (e, q)).1 else 0
  have hf {q : P} (hq : q ∈ O') {e : E} (he : e ∈ Metric.ball x (r / 2)) :
      f q =ᶠ[𝓝 e] fun e => A (Φ (e, q)).1 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds he] with e he
    simp [f, hq, b.one_of_mem_closedBall (Metric.ball_subset_closedBall he)]
  have hx0 : x ∈ Metric.ball x (r / 2) := Metric.mem_ball_self (half_pos hr)
  refine ⟨c, f, hc, fun q => ?_, ?_, O' ×ˢ Metric.ball x (r / 2),
    prod_mem_nhds (hOo.mem_nhds hpO) (Metric.isOpen_ball.mem_nhds hx0), fun z hz => ?_,
    fun k _ => ?_⟩
  · by_cases hq : q ∈ O'
    · refine contDiff_iff_contDiffAt.2 fun e => ?_
      have h1 : f q = fun e => b e • A (Φ (e, q)).1 := by simp [f, hq]
      rw [h1]
      by_cases he : e ∈ Metric.closedBall x r
      · exact b.contDiffAt.smul (hΦ.1 (e, q) (hsrc he hq))
      · refine contDiffAt_const (c := (0 : Fin c → ℝ)) |>.congr_of_eventuallyEq ?_
        filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds he] with e he
        rw [b.zero_of_le_dist (not_le.1 (mt Metric.mem_closedBall.2 he)).le, zero_smul]
    · have h1 : f q = fun _ => 0 := by simp [f, hq]
      exact h1 ▸ contDiff_const
  · have h1 : fderiv ℝ (f p) x = A.comp (fibreDeriv (fun q => (Φ q).1) (x, p)) :=
      (hf hpO hx0).fderiv_eq.trans (A.hasFDerivAt.comp x (hs.hasFDerivAt hpΦ)).fderiv
    rw [h1]
    exact hA.comp fun y => ⟨_, DFunLike.congr_fun hAB y⟩
  · rw [(hf hz.1 hz.2).eq_of_nhds, hker]
    exact hmem (z.2, z.1) (hsrc (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (half_le_self hr.le) hz.2)) hz.1)
  · refine ((hΦ.2 k).comp continuous_swap.continuousOn fun z hz => ?_).congr fun z hz =>
      ((hf hz.1 hz.2).iteratedFDeriv ℝ k).eq_of_nhds
    exact hsrc (Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (half_le_self hr.le) hz.2)) hz.1

omit [FiniteDimensional ℝ E] in
/-- Linear maps near a surjective one are surjective. -/
private theorem eventually_surjective {c : ℕ} {A : E →L[ℝ] Fin c → ℝ} (hA : Function.Surjective A) :
    ∀ᶠ B : E →L[ℝ] Fin c → ℝ in 𝓝 A, Function.Surjective B := by
  obtain ⟨R, hR⟩ := LinearMap.exists_rightInverse_of_surjective A.toLinearMap
    (LinearMap.range_eq_top.2 hA)
  let R' : (Fin c → ℝ) →L[ℝ] E := R.toContinuousLinearMap
  have h1 : Continuous fun B : E →L[ℝ] Fin c → ℝ => B.comp R' := by fun_prop
  have h2 : A.comp R' = 1 := ContinuousLinearMap.coe_injective hR
  filter_upwards [h1.continuousAt.eventually (h2 ▸ Units.isOpen.mem_nhds isUnit_one)] with B hB
  obtain ⟨u, hu⟩ := hB
  intro y
  exact ⟨R' (u⁻¹.1 y), (DFunLike.congr_fun hu _).symm.trans (DFunLike.congr_fun u.mul_inv y)⟩

/-- The zero set of regular equations which depend continuously on the parameter is a fibrewise
submanifold. -/
private theorem isFibrewiseSubmanifold_of_isFamilyEquation
    (h : ∀ p, ∀ x ∈ M p, ∃ (c : ℕ) (f : P → E → Fin c → ℝ),
      c + d = finrank ℝ E ∧ IsFamilyEquation ⊤ M p x f) :
    IsFibrewiseSubmanifold d {q : E × P | q.1 ∈ M q.2} := by
  refine .of_local fun ⟨x, p⟩ hx => ?_
  obtain ⟨c, f, hc, hf⟩ := h p x hx
  obtain ⟨N, hN, hM, hd⟩ := hf.exists_nhds
  have hev : ∀ᶠ q : E × P in 𝓝 (x, p), q.swap ∈ N ∧ Function.Surjective (fderiv ℝ (f q.2) q.1) :=
    (continuous_swap.tendsto (x, p)).eventually
      ((eventually_mem_set.2 hN).and ((hf.continuousAt_fderiv le_top).eventually
        (eventually_surjective hf.surjective)))
  obtain ⟨W, hW, hWo, hpW⟩ := mem_nhds_iff.1 hev
  have hS : IsFibrewiseSubmanifold 0 {q : (Fin c → ℝ) × P | q.1 = 0} := fun q _ =>
    ⟨.refl _, ⊥, mem_univ q, finrank_bot ℝ _, fun _ _ => rfl, .of_contDiff contDiff_id,
      .of_contDiff contDiff_id, fun _ _ => Iff.rfl⟩
  have hf' : IsSmoothAlongFibres (fun q : E × P => f q.2 q.1) W :=
    ⟨fun q _ => (hf.contDiff q.2).contDiffAt, fun k =>
      (hd k le_top).comp continuous_swap.continuousOn fun q hq => (hW hq).1⟩
  refine ⟨_, W, (hS.preimage_transverse (d' := d) continuous_id hWo hf' (by simp [← hc, add_comm])
    fun q hq _ => ?_).1, ⟨hpW, (hM _ (hW hpW).1).1 hx⟩, hWo, hpW, fun q hq => ?_⟩
  · rw [show (fibreDeriv (fun q : E × P => f q.2 q.1) q).range = ⊤ from
      LinearMap.range_eq_top.2 (hW hq).2, top_sup_eq]
  · exact (hM _ (hW hq).1).trans (and_iff_right hq).symm

/-- **Charts and equations.**  Subsets of a finite-dimensional vector space which depend on a
parameter form a fibrewise submanifold in the sense of the proofs exactly when they have the local
equations of the official notion: regular, and continuous in the parameter with all derivatives. -/
theorem isFibrewiseSubmanifold_iff :
    IsFibrewiseSubmanifold d {q : E × P | q.1 ∈ M q.2} ↔
      ∀ p, ∀ x ∈ M p, ∃ (c : ℕ) (f : P → E → Fin c → ℝ),
        c + d = finrank ℝ E ∧ IsFamilyEquation ⊤ M p x f :=
  ⟨exists_isFamilyEquation, isFibrewiseSubmanifold_of_isFamilyEquation⟩

/-- **Continuous families of submanifolds.**  A family of subsets of `U` is officially a continuous
family of closed submanifolds of `U`, in the `C^∞` topology, exactly when it is a fibrewise
submanifold in the sense of the proofs that is closed in `U × P`. -/
theorem isContinuousFamily_iff {U : Set E} :
    IsContinuousFamily ⊤ d U M ↔ (∀ p, M p ⊆ U) ∧
      IsFibrewiseSubmanifold d {q : E × P | q.1 ∈ M q.2} ∧
      ∀ q ∈ closure {q : E × P | q.1 ∈ M q.2}, q.1 ∈ U → q.1 ∈ M q.2 := by
  have hcl (q : E × P) : q.swap ∈ closure {z : P × E | z.2 ∈ M z.1} ↔
      q ∈ closure {q : E × P | q.1 ∈ M q.2} := by
    have h := (Homeomorph.prodComm E P).preimage_closure {z : P × E | z.2 ∈ M z.1}
    exact Set.ext_iff.1 h q
  refine ⟨fun h => ⟨h.subset, isFibrewiseSubmanifold_iff.2 h.exists_isFamilyEquation,
    fun q hq => h.mem_of_mem_closure q.swap ((hcl q).2 hq)⟩, fun ⟨h1, h2, h3⟩ =>
      isContinuousFamily_of_isFamilyEquation h1 (fun z hz => h3 z.swap ((hcl z.swap).1 hz))
        (isFibrewiseSubmanifold_iff.1 h2)⟩

/-- The tangent cone of a submanifold at a point spans the official tangent space. -/
theorem tangentSpan_eq_tangentSpace {S : Set E} (hS : IsSubmanifold d S) {e : E} (he : e ∈ S) :
    tangentSpan S e = tangentSpace S e := by
  obtain ⟨c, F, -, hF⟩ := hS e he
  rw [tangentSpan, ← coe_tangentSpace_eq_tangentConeAt hF he, Submodule.span_eq]

variable {D : FieldKind E} {U : Set E}

/-- **Continuous families of submanifolds with a field.**  For a field of any kind a family of the
proofs is officially a continuous family of submanifolds, whose field is continuous in the point and
the parameter and has values that are admissible for the tangent spaces. -/
theorem isFamily_iff {v : P → Member D} :
    IsFamily D d U v ↔ IsContinuousFamily ⊤ d U (fun s => carrier (v s)) ∧
      Continuous (fieldValue v) ∧ ∀ p : familyGraph v,
        D.IsAdmissible (tangentSpace (carrier (v p.1.2)) p.1.1) (fieldValue v p) := by
  have hT (h : IsContinuousFamily ⊤ d U fun s => carrier (v s)) (p : familyGraph v) :
      tangentSpan (carrier (v p.1.2)) p.1.1 = tangentSpace (carrier (v p.1.2)) p.1.1 :=
    tangentSpan_eq_tangentSpace (h.isSubmanifold _) p.2
  constructor
  · intro h
    have h1 := isContinuousFamily_iff.2 ⟨h.subset, h.isSubmanifold, h.isClosed⟩
    exact ⟨h1, h.continuous_value, fun p => hT h1 p ▸ h.isAdmissible p⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5, h6⟩ := isContinuousFamily_iff.1 h1
    exact ⟨h4, h5, h6, h2, fun p => (hT h1 p).symm ▸ h3 p⟩

end Published2.Links.ManifoldSpace
