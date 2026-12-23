/-
Links and diagrams moved by a shrinking of a disc.
-/
import Canon.Diagram.Projection
import Canon.Lemmas.FloerLinks.MoveStep.MoveArcs
import Canon.Lemmas.FloerLinks.MoveStep.RoundRegion
import Canon.Lemmas.Diagram.EventFreeze

/-!
# Moved links

A shrinking of a disc moves a link parallel to the plane and its diagram along.  If it lengthens
the arcs of a move by pieces without double points, the arcs keep their crossings.

## Main definitions

* `FloerLinks.MoveStep.DiscShrink.diagram`, `FloerLinks.MoveStep.DiscShrink.link`: the
  moved diagram and link.

## Main results

* `FloerLinks.MoveStep.DiscShrink.isProjectionOf_link`: the moved link projects to the moved
  diagram.
* `FloerLinks.MoveStep.IsMoveArcs.exists_transversal`: the arcs of a move made transversal.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff Topology

open Diagram (SameParam PlaneDiagram planeDet vertProj)

namespace FloerLinks.MoveStep

variable {n : ℕ} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

namespace DiscShrink

variable (K : DiscShrink c r)

/-- The moved curve has the moved velocity. -/
theorem deriv_map {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hγ : DifferentiableAt ℝ γ t) :
    deriv (fun u => K.map (γ u)) t = fderiv ℝ K.map (γ t) (deriv γ t) :=
  ((K.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt).deriv

/-- Velocities stay independent. -/
theorem linearIndependent_map {y u v : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![u, v]) :
    LinearIndependent ℝ ![fderiv ℝ K.map y u, fderiv ℝ K.map y v] := by
  refine LinearIndependent.pair_iff.2 fun σ τ hst => ?_
  rw [← map_smul, ← map_smul, ← map_add] at hst
  refine LinearIndependent.pair_iff.1 h σ τ ?_
  set z := σ • u + τ • v
  by_contra hz
  have hpos : 0 < z 0 * z 0 + z 1 * z 1 := by
    by_contra hle
    refine hz (PiLp.ext fun l => ?_)
    fin_cases l <;> simp <;> nlinarith [mul_self_nonneg (z 0), mul_self_nonneg (z 1)]
  have h1 := (K.planeDet_pos y z !₂[-z 1, z 0]).2 (by simp [planeDet]; linarith)
  simp [hst, planeDet] at h1

/-- The diagram moved along. -/
def diagram (D : PlaneDiagram n) : PlaneDiagram n where
  toFun i t := K.map (D i t)
  contDiff' i := K.contDiff.comp (D.contDiff i)
  periodic' i t := congrArg K.map (D.periodic i t)
  deriv_ne_zero' i t := by
    rw [K.deriv_map ((D.contDiff i).differentiable (by simp) t)]
    intro h0
    have h : LinearIndependent ℝ ![deriv (D i) t, !₂[-deriv (D i) t 1, deriv (D i) t 0]] := by
      refine LinearIndependent.pair_iff.2 fun σ τ hst => ?_
      have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hst
      have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hst
      simp at e0 e1
      have hsq : (0 : ℝ) < deriv (D i) t 0 ^ 2 + deriv (D i) t 1 ^ 2 := by
        by_contra hle
        refine D.deriv_ne_zero i t (PiLp.ext fun l => ?_)
        fin_cases l <;> simp <;>
          nlinarith [sq_nonneg (deriv (D i) t 0), sq_nonneg (deriv (D i) t 1)]
      refine ⟨mul_right_cancel₀ hsq.ne' ?_, mul_right_cancel₀ hsq.ne' ?_⟩
      · linear_combination deriv (D i) t 0 * e0 + deriv (D i) t 1 * e1
      · linear_combination deriv (D i) t 0 * e1 - deriv (D i) t 1 * e0
    exact (K.linearIndependent_map (y := D i t) h).ne_zero 0 (by simpa using h0)
  transversal' i j s t h hne := by
    have h' : D i s = D j t := K.map.injective h
    rw [K.deriv_map ((D.contDiff i).differentiable (by simp) s),
      K.deriv_map ((D.contDiff j).differentiable (by simp) t), ← h']
    exact K.linearIndependent_map (D.transversal h' hne)
  no_triple' i j k s t u h h' := D.no_triple (K.map.injective h) (K.map.injective h')
  IsOver := D.IsOver
  isOver_periodic' := D.isOver_periodic
  isOver_crossing' i s h := by
    obtain ⟨j, t, he, hne⟩ := D.isOver_crossing h
    exact ⟨j, t, congrArg K.map he, hne⟩
  isOver_xor' i j s t h hne := D.isOver_xor (K.map.injective h) hne

/-- The velocity of a moved diagram. -/
theorem deriv_diagram (D : PlaneDiagram n) (i : Fin n) (t : ℝ) :
    deriv (K.diagram D i) t = fderiv ℝ K.map (D i t) (deriv (D i) t) :=
  K.deriv_map ((D.contDiff i).differentiable (by simp) t)

/-- A point of space moved parallel to the plane. -/
def moveSpace (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[K.map (vertProj x) 0, K.map (vertProj x) 1, x 2]

/-- The shadow of a moved point is the moved shadow. -/
theorem vertProj_moveSpace (x : EuclideanSpace ℝ (Fin 3)) :
    vertProj (K.moveSpace x) = K.map (vertProj x) := by
  ext l
  fin_cases l <;> simp [vertProj, moveSpace]

/-- A moved point stays at its height. -/
theorem moveSpace_two (x : EuclideanSpace ℝ (Fin 3)) : K.moveSpace x 2 = x 2 := by
  simp [moveSpace]

/-- Moving is smooth. -/
theorem contDiff_moveSpace : ContDiff ℝ ∞ K.moveSpace := by
  have h : ContDiff ℝ ∞ fun x => K.map (vertProj x) :=
    K.contDiff.comp Diagram.vertProjL.contDiff
  refine (contDiff_piLp 2).2 fun l => ?_
  fin_cases l
  · simpa [moveSpace] using (contDiff_piLp 2).1 h 0
  · simpa [moveSpace] using (contDiff_piLp 2).1 h 1
  · simpa [moveSpace] using (contDiff_piLp 2).1 (contDiff_id (E := EuclideanSpace ℝ (Fin 3))) 2

variable {D : PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- The link moved along. -/
def link (hD : D.IsProjectionOf L) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n :=
  Knot.Link.ofContDiff (fun i t => K.moveSpace (L i t))
    (fun i => K.contDiff_moveSpace.comp (L.contDiff i))
    (fun i t => congrArg K.moveSpace (L.periodic i t))
    (fun i t h0 => (K.diagram D).deriv_ne_zero i t <| by
      rw [show (K.diagram D i : ℝ → _) = fun u => vertProj (K.moveSpace (L i u)) from
        funext fun u => by rw [K.vertProj_moveSpace, ← hD.1]; rfl,
        Diagram.deriv_vertProj_comp (γ := fun u => K.moveSpace (L i u))
          ((K.contDiff_moveSpace.comp (L.contDiff i)).differentiable (by simp) t)]
      show Diagram.vertProjL (deriv (fun u => K.moveSpace (L i u)) t) = 0
      rw [h0, map_zero])
    fun i j s t h => L.injective <| by
      have h1 : vertProj (L i s) = vertProj (L j t) := K.map.injective <| by
        rw [← K.vertProj_moveSpace, ← K.vertProj_moveSpace, h]
      have h2 : L i s 2 = L j t 2 := by rw [← K.moveSpace_two (L i s), h, K.moveSpace_two]
      exact Diagram.eq_of_vertProj_eq_of_apply_two_eq h1 h2

/-- The points of the moved link. -/
@[simp]
theorem link_apply (hD : D.IsProjectionOf L) (i : Fin n) (t : ℝ) :
    K.link hD i t = K.moveSpace (L i t) := rfl

/-- The moved link projects to the moved diagram. -/
theorem isProjectionOf_link (hD : D.IsProjectionOf L) :
    (K.diagram D).IsProjectionOf (K.link hD) := by
  refine ⟨fun i t => ?_, fun i j s t h hne => ?_⟩
  · rw [link_apply, K.vertProj_moveSpace, ← hD.1]
    rfl
  · rw [link_apply, link_apply, K.moveSpace_two, K.moveSpace_two]
    exact hD.2 i j s t (K.map.injective h) hne

end DiscShrink

variable {a : ℕ} {D : Fin 2 → PlaneDiagram n} {I : Fin a → Fin n} {lo hi : Fin a → ℝ}

/-- The parameters that are double points of neither diagram form an open set. -/
theorem isOpen_isSimpleAt (D : Fin 2 → PlaneDiagram n) (i : Fin n) :
    IsOpen {u | IsSimpleAt (fun e => ⇑(D e)) i u} := by
  have hset : {u | IsSimpleAt (fun e => ⇑(D e)) i u} = ⋂ e, (D e i ⁻¹' (D e).crossings)ᶜ := by
    ext u
    simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_preimage]
    constructor
    · rintro hu e ⟨j, l, s, t, hs, ht, hne⟩
      exact hne ((hu e j s hs).trans (hu e l t ht).symm)
    · intro hu e j v he
      by_contra hne
      exact hu e ⟨j, i, v, u, he, rfl, hne⟩
  rw [hset]
  exact isOpen_iInter_of_finite fun e =>
    (((D e).finite_crossings.isClosed).preimage ((D e).contDiff i).continuous).isOpen_compl

/-- **The arcs of a move made transversal.**  A shrinking of the disc that keeps what is farther
than `ε` from it gives longer arcs that cross the circle transversally and carry the same
crossings. -/
theorem IsMoveArcs.exists_transversal (h : IsMoveArcs D c r I lo hi) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : DiscShrink c r) (lo' hi' : Fin a → ℝ),
      IsMoveArcs (fun e => K.diagram (D e)) c r I lo' hi' ∧
      (∀ q e, EntersTransversally (K.diagram (D e) (I q)) c (lo' q) ∧
        LeavesTransversally (K.diagram (D e) (I q)) c (hi' q)) ∧
      ∀ y, r + ε < dist y c → K.map y = y := by
  -- room without double points at either end
  obtain ⟨δ, hδ, hδε, hlo, hhi⟩ : ∃ δ > 0, δ ≤ ε ∧
      (∀ q, ∀ u ∈ Ioc (lo q - δ) (lo q), IsSimpleAt (fun e => ⇑(D e)) (I q) u) ∧
      ∀ q, ∀ u ∈ Ico (hi q) (hi q + δ), IsSimpleAt (fun e => ⇑(D e)) (I q) u := by
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ q,
        IsSimpleAt (fun e => ⇑(D e)) (I q) (lo q - δ) ∧
        IsSimpleAt (fun e => ⇑(D e)) (I q) (hi q + δ) := by
      refine Filter.eventually_all.2 fun q => Filter.Eventually.and ?_ ?_
      · exact (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds
          ((isOpen_isSimpleAt D _).mem_nhds (by simpa using h.pair.lo_simple q))
      · exact (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
          ((isOpen_isSimpleAt D _).mem_nhds (by simpa using h.pair.hi_simple q))
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hev
    have hle := min_le_left δ ε
    refine ⟨min δ ε, lt_min hδ hε, min_le_right _ _, fun q u hu => ?_, fun q u hu => ?_⟩
    · have := (hδ' (y := lo q - u) (by
        rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2]) q).1
      simpa using this
    · have := (hδ' (y := u - hi q) (by
        rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.1, hu.2]) q).2
      simpa using this
  obtain ⟨K, lo', hi', hlo', hhi', hpair, htr, hfar⟩ :=
    h.pair.exists_transversal (isOpen_isSimpleAt D) hδ
  have hcr : ∀ e, arcCrossings (K.diagram (D e)) I lo' hi' = arcCrossings (D e) I lo hi := by
    intro e
    ext y
    obtain ⟨⟨q, s⟩, q', t⟩ := y
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      have h3' : D e (I q) s = D e (I q') t := K.map.injective h3
      have key : ∀ q s, s ∈ Icc (lo' q) (hi' q) → ¬ IsSimpleAt (fun e => ⇑(D e)) (I q) s →
          s ∈ Icc (lo q) (hi q) := fun q s hs hns => by
        refine ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩
        · exact hns (hlo q s ⟨by linarith [(hlo' q).1, hs.1], hlt.le⟩)
        · exact hns (hhi q s ⟨hlt.le, by linarith [(hhi' q).2, hs.2]⟩)
      exact ⟨key q s h1 fun hs => h4 (hs e _ _ h3'.symm).symm,
        key q' t h2 fun ht => h4 (ht e _ _ h3'), h3', h4, h5⟩
    · rintro ⟨h1, h2, h3, h4, h5⟩
      exact ⟨⟨(hlo' q).2.trans h1.1, h1.2.trans (hhi' q).1⟩,
        ⟨(hlo' q').2.trans h2.1, h2.2.trans (hhi' q').1⟩, congrArg K.map h3, h4, h5⟩
  refine ⟨K, lo', hi', ⟨hpair, fun j u hu => h.over_agree j u ?_, fun e => ?_, ?_, fun ha e => ?_,
    fun ha e => ?_, fun ha => ?_⟩, htr, fun y hy => hfar y (by linarith)⟩
  · rintro ⟨q, hj, z, hz1, hz2⟩
    exact hu ⟨q, hj, z, (hlo' q).2.trans_lt hz1, hz2.trans_le (hhi' q).1⟩
  · rw [hcr]; exact h.finite e
  · rw [hcr, hcr]; exact h.kind
  · rw [hcr]; exact h.apart ha e
  · rw [hcr]; exact h.second ha e
  · obtain ⟨T, M, B, X, Y, Z, n1, n2, n3, hset, hsign, hord⟩ := h.third ha
    refine ⟨T, M, B, X, Y, Z, n1, n2, n3, fun e => by rw [hcr]; exact hset e, ?_, hord⟩
    have hdet : ∀ q q' s t, D 0 (I q) s = D 0 (I q') t →
        (0 < planeDet (deriv (K.diagram (D 0) (I q)) s) (deriv (K.diagram (D 0) (I q')) t) ↔
          0 < planeDet (deriv (D 0 (I q)) s) (deriv (D 0 (I q')) t)) := fun q q' s t he => by
      rw [K.deriv_diagram, K.deriv_diagram, ← he]
      exact K.planeDet_pos _ _ _
    have hX : ((T, (X 0).1), M, (X 0).2) ∈ arcCrossings (D 0) I lo hi := by simp [hset 0]
    have hY : ((T, (Y 0).1), B, (Y 0).2) ∈ arcCrossings (D 0) I lo hi := by simp [hset 0]
    have hZ : ((M, (Z 0).1), B, (Z 0).2) ∈ arcCrossings (D 0) I lo hi := by simp [hset 0]
    simp only [CyclicThird.IsPositiveSigns] at hsign ⊢
    rw [hdet _ _ _ _ hX.2.2.1, hdet _ _ _ _ hY.2.2.1, hdet _ _ _ _ hZ.2.2.1]
    exact hsign

end FloerLinks.MoveStep

end
