/-
Hidden faces of interactions with at most one field `B` in each monomial.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GaugeChange.SmoothCollapse
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.InteriorModels
import Canon.Lemmas.QuantisationTheory.BVBFV.WeakHypotheses.PairFaces

/-!
# Hidden faces of interactions linear in the fields `B`

If no monomial of an interaction has two fields `B`, each vertex is the end of at most one edge on
this side.  Then the integral over the fibre of every collapse of three or more points vanishes:
some point may be moved alone or reflected.  The coefficients may be forms of any degree.

## Main results

* `FurtherTheorems.BVBFVGluing.markedFace_eq_zero_of_nodup`: the integrals vanish.
* `FurtherTheorems.BVBFVGluing.hiddenFacesVanish_of_single_target`: **the hidden faces vanish.**
-/

open Set Filter Function MeasureTheory Module
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union StatementNotions.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

section Faces

variable {n j d : ℕ}
  {α : EuclideanSpace ℝ (Fin (n + 1)) →
    (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin n]→L[ℝ] ℝ}
  (A : List (HomForm (EuclideanSpace ℝ (Fin (n + 1)))))
  (v : Fin d → EuclideanSpace ℝ (Fin (n + 1)))

/-- Exchanging two neighbouring edges. -/
theorem markedFace_swap (pre post : List (Bool × (Fin (j + 2) × Fin (j + 2))))
    (x y : Fin (j + 2) × Fin (j + 2)) :
    markedFace α α A (pre ++ (false, x) :: (false, y) :: post) v =
      (-1) ^ n * markedFace α α A (pre ++ (false, y) :: (false, x) :: post) v := by
  have hsq : (-1 : ℝ) ^ (n * n) = (-1) ^ n := neg_one_pow_congr (by rw [Nat.even_mul, or_self])
  have hval : ∀ ε (u : ConfigurationVector n j 1),
      markedValue α α A (pre ++ (false, x) :: (false, y) :: post) v ε u =
        (-1) ^ n * markedValue α α A (pre ++ (false, y) :: (false, x) :: post) v ε u := by
    intro ε u
    simp only [markedValue, List.map_append, List.map_cons, ← List.append_assoc]
    rw [wedgeValue_swap_middle, show (-1 : ℝ) ^ ((markedItemForm α α ε u (false, x)).1 *
      (markedItemForm α α ε u (false, y)).1) = (-1) ^ n from hsq]
  simp only [markedFace, hval, integral_const_mul, mul_sub]

/-- Rearranging the edges multiplies the face by a constant. -/
theorem exists_markedFace_perm {es es' : List (Fin (j + 2) × Fin (j + 2))} (h : es.Perm es') :
    ∃ c : ℝ, ∀ pre : List (Bool × (Fin (j + 2) × Fin (j + 2))),
      markedFace α α A (pre ++ es.map (Prod.mk false)) v =
        c * markedFace α α A (pre ++ es'.map (Prod.mk false)) v := by
  induction h with
  | nil => exact ⟨1, fun pre => (one_mul _).symm⟩
  | cons x _ ih =>
    obtain ⟨c, hc⟩ := ih
    exact ⟨c, fun pre => by simpa using hc (pre ++ [(false, x)])⟩
  | swap x y l => exact ⟨_, fun pre => markedFace_swap A v pre _ y x⟩
  | trans _ _ ih ih' =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := ih'
    exact ⟨c * c', fun pre => by rw [hc, hc', mul_assoc]⟩

/-- **Each point the head of at most one edge**: the face of three or more points vanishes. -/
theorem markedFace_eq_zero_of_nodup
    (hα : ∀ w, w ≠ 0 → ∀ (v : Fin n → EuclideanSpace ℝ (Fin (n + 1)) ×
      EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) (c : ℝ), v i = (0, c • w) → α w v = 0)
    (hj : 1 ≤ j) {es : List (Fin (j + 2) × Fin (j + 2))} (hloop : ∀ e ∈ es, e.1 ≠ e.2)
    (hsnd : (es.map Prod.snd).Nodup) :
    markedFace α α A (es.map (Prod.mk false)) v = 0 := by
  have hmem : ∀ {es : List (Fin (j + 2) × Fin (j + 2))} {e}, e ∈ es.map (Prod.mk false) →
      e.2 ∈ es := fun he => by
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
    exact he'
  rcases exists_moving_or_reflecting hj hloop hsnd with
    ⟨v₀, a, ha, h⟩ | ⟨i, a, c, rest, ha, hcb, hrest, hperm⟩
  · exact markedFace_eq_zero_of_moving A v hα hα hj ha (fun e he => hloop _ (hmem he))
      fun e he => h _ (hmem he)
  obtain ⟨σ, hσ⟩ := exists_markedFace_perm (α := α) A v hperm
  have h1 := markedFace_reflection α α A v ha hcb false false
    (R := rest.map (Prod.mk false)) fun e he => hrest _ (hmem he)
  have h2 := markedFace_swap (α := α) A v [] (rest.map (Prod.mk false)) (i.succ.succ, c)
    (a, i.succ.succ)
  have h3 := hσ []
  simp only [List.nil_append, List.map_cons] at h2 h3
  rw [h1, pow_succ] at h2
  have h4 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
  have h5 : markedFace α α A ((false, (a, i.succ.succ)) :: (false, (i.succ.succ, c)) ::
      rest.map (Prod.mk false)) v = 0 := by
    have := mul_left_cancel₀ h4 (show (-1 : ℝ) ^ n * -_ = (-1) ^ n * _ by rw [← h2]; ring)
    linarith
  rw [h3, h5, mul_zero]

end Faces

variable {n : ℕ} {P : PolarisedManifold n} {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Interaction n P.M ι} {G : GaugeData n P.M P.N}

/-- **Hidden faces vanish for at most one field `B` per monomial**, whatever the propagator. -/
theorem hiddenFacesVanish_of_single_target (hn : 1 ≤ n) (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hcme : V.SatisfiesCME) (hU : V.IsUnimodular)
    (hB : ∀ t, ∀ a b : Fin (V.arity t),
      (V.field t a).isRight = true → (V.field t b).isRight = true → a = b) :
    HiddenFacesVanish V G := by
  classical
  intro j w x hx q v
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact hiddenFaceTotal_zero_eq_zero hn hincl heta (fun _ => ⟨hcme, hU⟩) hx w v
  obtain ⟨α, hα, hlim⟩ := exists_clusterEdgeLimit heta hx
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun Q hQ =>
    Finset.sum_eq_zero fun σ _ => ?_
  have hJ := (Finset.mem_filter.1 hQ).2.1
  rw [hiddenFaceIntegral_eq_markedFace hlim hx hJ, markedFace_eq_zero_of_nodup _ _ hα hj
    (joinEdges_loopless hJ) (joinEdges_eq_clusterEdges Q ▸ clusterEdges_nodup_snd hB hJ)]
  simp [hbarMonomial]

end FurtherTheorems.BVBFVGluing

end
