import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.BoundaryLoopExists

/-!
# Discs that go round the end

A loop of a framed point on the surface of a gluing pattern is followed by a small round disc, so
there are discs that go once round the end of a sum of punctured tori.

## Main results

* `FurtherNotions.ModuliAlgebra.exists_discLoop`: a disc that follows a framed point.
* `FurtherNotions.ModuliAlgebra.exists_disc_goesRound`: a disc that goes once round the end.
-/

open CategoryTheory Set Metric Topology Complex
open Canon Canon.GluingPattern
open scoped unitInterval Real

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {n : ℕ} {P : Canon.GluingPattern n}

/-- Whether a point goes round the end depends on its places and the directions of its framing. -/
theorem GoesRound.congr {c c' : P.PointFamily 1} {p : Path c c} {p' : Path c' c'} {m : ℤ}
    (hp : GoesRound p m) (h : ∀ t, (p' t).point 0 = (p t).point 0 ∧
      ∃ k : ℝ, 0 < k ∧ (p' t).framing 0 = k * (p t).framing 0) : GoesRound p' m where
  off_spine t := (h t).1 ▸ hp.off_spine t
  re_zero := by
    have e := (h 0).1
    rw [p.source, p'.source] at e
    exact e ▸ hp.re_zero
  re_ne t := (h t).1 ▸ hp.re_ne t
  leaves := hp.leaves.mono fun t ht => (h t).1 ▸ ht
  returns := hp.returns.mono fun t ht => (h t).1 ▸ ht
  turns := by
    obtain ⟨θ, hθ, hm, hf⟩ := hp.turns
    refine ⟨θ, hθ, hm, fun t => ?_⟩
    obtain ⟨u, hu, e⟩ := hf t
    obtain ⟨-, k, hk, e'⟩ := h t
    exact ⟨k * u, mul_pos hk hu, by rw [e', e, ofReal_mul, mul_assoc]⟩

/-- A loop of a framed point is followed by a round disc. -/
theorem exists_discLoop {c : P.PointFamily 1} (p : Path c c) :
    ∃ (e : DiscEmbeddings P.orientation 1) (l : Path e e), ∀ t,
      (P.shadow 1 (l t)).point 0 = (p t).point 0 ∧
        ∃ k : ℝ, 0 < k ∧ (P.shadow 1 (l t)).framing 0 = k * (p t).framing 0 := by
  have hD : IsDevelopingMap P.orientation P.develop := ⟨P.isLocalHomeomorph_develop,
    eq_univ_of_forall P.mem_manifoldInterior, P.isPlaneOrientationPreservingAt_develop⟩
  obtain ⟨W⟩ := exists_sheets P.isLocalHomeomorph_develop (c := fun t i => (p t).point i)
    (fun i => (PointFamily.continuous_point i).comp p.continuous) fun t => (p t).2.1
  let a : I → ℂ := fun t => W.radius * ((p t).framing 0 / ‖(p t).framing 0‖)
  have hv : Continuous fun t => (p t).framing 0 :=
    (PointFamily.continuous_framing 0).comp p.continuous
  have hn : ∀ t, (‖(p t).framing 0‖ : ℂ) ≠ 0 := fun t =>
    ofReal_ne_zero.2 (norm_ne_zero_iff.2 ((p t).2.2 0))
  have ha : Continuous a := continuous_const.mul (hv.div (by fun_prop) hn)
  have hna : ∀ t, ‖a t‖ = W.radius := fun t => by
    rw [norm_mul, norm_div, norm_real, norm_real, norm_norm,
      div_self (norm_ne_zero_iff.2 ((p t).2.2 0)), mul_one, Real.norm_of_nonneg W.radius_pos.le]
  have ha0 : ∀ t, a t ≠ 0 := fun t => norm_ne_zero_iff.1 ((hna t).symm ▸ W.radius_pos.ne')
  obtain ⟨E, hE⟩ := hD.exists_discFamily W (ContinuousMap.id I) (fun _ q => a q.1 * q.2)
    (fun _ => ((ha.comp continuous_fst).mul continuous_snd).continuousOn)
    (fun _ t => (mul_right_injective₀ (ha0 t)).injOn) (fun _ _ => mul_zero _)
    (fun _ t z hz => by
      rw [mem_ball_zero_iff, norm_mul, hna]
      exact mul_lt_of_lt_one_right W.radius_pos (mem_ball_zero_iff.1 hz))
    fun _ t z _ => (isPlaneOrientationPreservingAt_affine (ha0 t) 0 z).congr
      (.of_forall fun w => by simp)
  have hR : ∀ t, (E t).IsRoundAt P.develop (fun i => (p t).point i) fun _ => a t := hE
  have hp : p 1 = p 0 := p.target.trans p.source.symm
  have hend : E 1 = E 0 := (hR 1).eq P.isLocalHomeomorph_develop (by simpa only [a, hp] using hR 0)
  refine ⟨E 0, ⟨E, rfl, hend⟩, fun t => ⟨(hE t 0).1, ?_⟩⟩
  obtain ⟨k, hk, e⟩ := P.shadow_framing_of_affine (e := E t) (i := 0) (a := a t) fun z => by
    rw [(hE t 0).2, (hE t 0).1]
  refine ⟨k * (W.radius / ‖(p t).framing 0‖), mul_pos hk (div_pos W.radius_pos
    (norm_pos_iff.2 ((p t).2.2 0))), e.trans ?_⟩
  simp only [a]
  push_cast
  ring

open FactorizationHomology.Bridge in
/-- **There is a disc that goes once round the end** of a sum of `g > 0` punctured tori. -/
theorem exists_disc_goesRound {g : ℕ} (hg : 0 < g) (m : ℤ) :
    ∃ (e : DiscEmbeddings (ofPattern (AGS.graphPattern g 0)).orientation 1) (l : Path e e),
      GoesRound (l.map ((ofPattern (AGS.graphPattern g 0)).shadow 1).continuous) m := by
  obtain ⟨c, p, hp⟩ := exists_goesRound hg m
  obtain ⟨e, l, hl⟩ := exists_discLoop p
  exact ⟨e, l, hp.congr hl⟩

end FurtherNotions.ModuliAlgebra

end
