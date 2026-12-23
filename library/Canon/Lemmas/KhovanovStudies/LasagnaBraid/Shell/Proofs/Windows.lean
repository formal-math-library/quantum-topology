/-
Windows round the birth and the death of a twin pair at a tangency.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Loop
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.IsotopyTrans
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.Follow
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.RunsIn
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.ShortPair
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Shell.Proofs.Tangency
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.TwinPaths

/-!
# Windows at tangencies of twins

At a tangency two frozen families first change the pair in a disc and then run with regular
projection.  If after it the twins have a short pair there, this is a twin birth followed by a
twin piece; if before it, a twin death followed by a piece with one map for both.

## Main results

* `KhovanovStudies.LasagnaBraid.isBirthWindow_of_tangency`: **round a birth.**
* `KhovanovStudies.LasagnaBraid.isDeathWindow_of_tangency`: **round a death.**
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawingCode Knot Set Metric
open Diagram (PlaneDiagram vertProj SameParam)
open FloerLinks FurtherProofs.LasagnaBraid
open scoped Manifold ContDiff

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] {n : ℕ}
  {L L' R R' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {M M' : Fin 2 → Fin n × ℝ}
  {hi lo : Fin n} {forth : Bool} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- Isotopic twin births. -/
theorem IsTwinBirth.of_isIsotopic {f f' : Link.Isotopy L L'} {g g' : Link.Isotopy R R'}
    (hf : f.IsIsotopic f') (hg : g.IsIsotopic g') (h : IsTwinBirth N k f g M hi lo forth) :
    IsTwinBirth N k f' g' M hi lo forth := by
  obtain ⟨a, ha, b, x, y, hb, U, F, G, hd, hF, hG⟩ := h
  exact ⟨a, ha, b, x, y, hb, U, F, G, hd, isMovieMap_of_isIsotopic hf hF,
    isMovieMap_of_isIsotopic hg hG⟩

/-- Isotopic twin deaths. -/
theorem IsTwinDeath.of_isIsotopic {f f' : Link.Isotopy L L'} {g g' : Link.Isotopy R R'}
    (hf : f.IsIsotopic f') (hg : g.IsIsotopic g') (h : IsTwinDeath N k f g M hi lo forth) :
    IsTwinDeath N k f' g' M hi lo forth := by
  obtain ⟨a, x, y, ha, b, hb, U, F, G, hd, hF, hG⟩ := h
  exact ⟨a, x, y, ha, b, hb, U, F, G, hd, isMovieMap_of_isIsotopic hf hF,
    isMovieMap_of_isIsotopic hg hG⟩

/-- In a disc where a pair is made twins differ at all crossings. -/
theorem height_lt_of_makesPairOver (hmake : MakesPairOver L L' c r) (ht : IsTwinAt L' R' M)
    (hin : ∀ a, vertProj (L' (M a).1 (M a).2) ∈ closedBall c r) (i : Fin n) (s : ℝ) (j : Fin n)
    (t : ℝ) (hst : planeProj (L' i s) = planeProj (L' j t)) (hne : ¬ SameParam i j s t)
    (hs : vertProj (L' i s) ∈ closedBall c r) (hlt : L' i s 2 < L' j t 2) :
    R' j t 2 < R' i s 2 := by
  obtain ⟨-, p, q, -, -, hall⟩ := hmake
  refine (ht.reversed i s j t hst hlt).2 ?_
  rcases hall i s (isDouble_of_planeProj_eq L' hst hne) hs with e | e <;>
    rcases hall _ _ (ht.double 0) (hin 0) with e₀ | e₀ <;>
    rcases hall _ _ (ht.double 1) (hin 1) with e₁ | e₁ <;>
    first | exact ⟨0, e.trans e₀.symm⟩ | exact ⟨1, e.trans e₁.symm⟩ |
      exact absurd (e₀.trans e₁.symm) ht.ne

variable {K K' : ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A segment without events is a twin piece. -/
theorem isTwinPiece_segment (hN : 2 ≤ N) (hK : Link.IsLinkFamily K) (hK' : Link.IsLinkFamily K')
    {w : ℝ → ℝ × ℝ} (hw : ContDiff ℝ ∞ w) (hx : K (w 0) = L) (hy : K (w 1) = L')
    (hx' : K' (w 0) = R) (hy' : K' (w 1) = R')
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (K (w u)))
    (htwin : ∀ u ∈ Icc (0 : ℝ) 1, IsTwinAt (K (w u)) (K' (w u)) M) :
    IsTwinPiece N k (Link.Isotopy.alongTo hK hx hy) (Link.Isotopy.alongTo hK' hx' hy') M M := by
  subst hx hy hx' hy'
  exact IsTwinPiece.of_isIsotopic (M := M) (M' := M)
    (h := isTwinPiece_of_regular (k := k) hN (hK.comp hw) (hK'.comp hw) zero_le_one hreg
      (A := fun a => (M a).1) (μ := fun a _ => (M a).2) (fun _ => continuousOn_const) htwin)
    (Sweep.isIsotopic_comp_alongTo hK hw rfl rfl) (Sweep.isIsotopic_comp_alongTo hK' hw rfl rfl)

/-- A segment without events on which two families have one order is a common piece. -/
theorem isCommonPiece_segment (hN : 2 ≤ N) (hK : Link.IsLinkFamily K)
    (hK' : Link.IsLinkFamily K') {w : ℝ → ℝ × ℝ} (hw : ContDiff ℝ ∞ w) (hx : K (w 0) = L)
    (hy : K (w 1) = L') (hx' : K' (w 0) = R) (hy' : K' (w 1) = R')
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∃ D : PlaneDiagram n, D.IsProjectionOf (K (w u)))
    (hsh : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i θ, planeProj (K' (w u) i θ) = planeProj (K (w u) i θ))
    (hord : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i θ j θ', planeProj (K (w u) i θ) = planeProj (K (w u) j θ') →
      K (w u) i θ 2 < K (w u) j θ' 2 → K' (w u) i θ 2 < K' (w u) j θ' 2) :
    IsCommonPiece N k (Link.Isotopy.alongTo hK hx hy) (Link.Isotopy.alongTo hK' hx' hy') := by
  subst hx hy hx' hy'
  intro a b ha hb
  obtain ⟨F, -, -, -, hF, hF'⟩ := exists_commonStep (k := k) hN (hK.comp hw) (hK'.comp hw)
    zero_le_one hreg hsh hord a b ha hb
  exact ⟨F.homologyMap k, isMovieMap_of_isIsotopic (Sweep.isIsotopic_comp_alongTo hK hw rfl rfl) hF,
    isMovieMap_of_isIsotopic (Sweep.isIsotopic_comp_alongTo hK' hw rfl rfl) hF'⟩

/-- Two sides of a square are the diagonal up to isotopy. -/
theorem isIsotopic_sides (hK : Link.IsLinkFamily K)
    {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {a b d : ℝ × ℝ} (ha : K a = L) (hb : K b = L₁)
    (hd : K d = L') :
    ((Link.Isotopy.alongTo hK ha hb).trans (Link.Isotopy.alongTo hK hb hd)).IsIsotopic
      (Link.Isotopy.alongTo hK ha hd) := by
  subst ha hb hd
  exact Link.Isotopy.isIsotopic_along_trans hK a b d

variable {Q T : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {e s t ρ : ℝ}

/-- **A window round a birth**: a tangency after which the twins have a short pair. -/
theorem isBirthWindow_of_tangency (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q)
    (hT : Link.IsLinkFamily T) (hρ : 0 < ρ) (hK : Link.IsLinkFamily K)
    (hK' : Link.IsLinkFamily K') (h : IsTwinTangency Q T e s t K K' c ρ r)
    (hiso : (Link.Isotopy.alongTo hK h.start h.finish).IsIsotopic
      (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t)))
    (hiso' : (Link.Isotopy.alongTo hK' h.start' h.finish').IsIsotopic
      (Link.Isotopy.alongTo hT (rfl : T s = T s) (rfl : T t = T t)))
    (hsame : ∀ i u j v, planeProj (Q s i u) = planeProj (Q s j v) →
      Q s i u 2 < Q s j v 2 → T s i u 2 < T s j v 2)
    (hM : IsTwinAt (Q t) (T t) M) (hpair : IsShortPair Q e t c ρ forth M hi lo) :
    IsBirthWindow N k (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t))
      (Link.Isotopy.alongTo hT (rfl : T s = T s) (rfl : T t = T t)) M hi lo forth := by
  obtain ⟨μ, ν, hμν, hlt, hμ, hν⟩ := hpair.exists_arcs
  have hball : closedBall c ρ ⊆ ball c r := closedBall_subset_ball (by linarith [h.radius_le])
  have hmem : ∀ (κ : Fin 2 → ℝ) a, κ a ∈ uIcc (κ 1) (κ 0) := fun κ =>
    Fin.forall_fin_two.2 ⟨right_mem_uIcc, left_mem_uIcc⟩
  have hkeep : ∀ v a, K (1, v) (M a).1 (M a).2 = Q t (M a).1 (M a).2 := fun v a =>
    (h.still _ _ (hpair.near a) v).1
  have hkμ : ∀ v, ∀ w ∈ uIcc (μ 1) (μ 0), K (1, v) hi w = Q t hi w := fun v w hw =>
    (h.still _ _ (hμ.near w hw) v).1
  have hkν : ∀ v, ∀ w ∈ uIcc (ν 1) (ν 0), K (1, v) lo w = Q t lo w := fun v w hw =>
    (h.still _ _ (hν.near w hw) v).1
  have hzμ : ∀ v a, planeProj (K (1, v) hi (μ a)) = planeProj (K (1, v) (M a).1 (M a).2) :=
    fun v a => by rw [hkμ v _ (hmem μ a), hkeep]; exact (hμν a).1
  have hzν : ∀ v a, planeProj (K (1, v) lo (ν a)) = planeProj (K (1, v) (M a).1 (M a).2) :=
    fun v a => by rw [hkν v _ (hmem ν a), hkeep]; exact (hμν a).2
  have hdouble : ∀ v a, IsDouble (K (1, v)) (K (1, v) (M a).1 (M a).2) := fun v a => by
    by_cases hs : SameParam (M a).1 hi (M a).2 (μ a)
    · exact isDouble_of_planeProj_eq _ (hzν v a).symm fun hs' =>
        hpair.ne (hs.1.symm.trans hs'.1)
    · exact isDouble_of_planeProj_eq _ (hzμ v a).symm hs
  have hsh₁ : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i θ,
      planeProj (K' (1, v) i θ) = planeProj (K (1, v) i θ) := fun v _ =>
    h.shadow 1 (right_mem_Icc.2 zero_le_one) v
  have hw₁ : ContDiff ℝ ∞ fun v : ℝ => ((1 : ℝ), v) := contDiff_const.prodMk contDiff_id
  have htwin : ∀ v ∈ Icc (0 : ℝ) 1, IsTwinAt (K (1, v)) (K' (1, v)) M := fun v hv =>
    isTwinAt_of_regular (Q := fun v => K (1, v)) (R := fun v => K' (1, v)) (hK.comp hw₁)
      (hK'.comp hw₁) h.regular hsh₁ (A := fun a => (M a).1) (μ := fun a _ => (M a).2)
      (fun _ => continuousOn_const) (fun v _ => hdouble v) (right_mem_Icc.2 zero_le_one)
      (show IsTwinAt (K (1, 1)) (K' (1, 1)) M by rw [h.finish, h.finish']; exact hM) hv
  have hin : ∀ a, vertProj (K (1, 0) (M a).1 (M a).2) ∈ ball c r := fun a => by
    rw [hkeep, ← (vertProj_eq_iff _ _).2 (hμν a).1]
    exact hball (hμ.near' _ (hmem μ a))
  have hmake : MakesPairOver (Q s) (K (1, 0)) c r := h.makesPair.resolve_right fun hm =>
    hm.1 _ _ (hdouble 0 0) (ball_subset_closedBall (hin 0))
  have hpar : MakesParallelPair (Q s) (K (1, 0)) c r := h.parallel.resolve_right fun hp =>
    let ⟨i, θ, hd, hi'⟩ := exists_double_of_makesParallelPair hp
    hmake.1 i θ hd hi'
  have hwait : IsWaitingEnd (K (1, 0)) c r forth (planeProj (K (1, 0) (M 1).1 (M 1).2)) hi lo :=
    isWaitingEnd_of_arcs (z := fun a => planeProj (K (1, 0) (M a).1 (M a).2)) hpar.isPairMove hmake
      (htwin 0 (left_mem_Icc.2 zero_le_one)).ne hpair.ne (hzμ 0) (hzν 0)
      (by rw [hkμ 0 _ (hmem μ 1), hkν 0 _ (hmem ν 1)]; exact hlt) hμ.order hν.order
      (fun w hw => by rw [hkμ 0 w hw]; exact ball_subset_closedBall (hball (hμ.near' w hw)))
      fun w hw => by rw [hkν 0 w hw]; exact ball_subset_closedBall (hball (hν.near' w hw))
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hRmove : IsPairMove (K' (0, 0)) (K' (1, 0)) c r :=
    isPairMove_of_shadow hpar.isPairMove (fun i θ => by rw [h.shadow 0 h01 0, h.start])
      (h.shadow 1 h11 0) (fun i θ hout => h.rest' 1 h11 i θ hout) hmake.1
      (height_lt_of_makesPairOver hmake (htwin 0 h01) fun a => ball_subset_closedBall (hin a))
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hw₀ : ContDiff ℝ ∞ fun w : ℝ => (w, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  have hbirth := isTwinBirth_of_move (k := k) (Q := fun w => K (w, 0)) (R := fun w => K' (w, 0))
    (s := 0) (t := 1) hN (hK.comp hw₀) (hK'.comp hw₀) h.start rfl h.start' rfl
    (hu.symm ▸ h.generic) (hu.symm ▸ h.generic') (fun u hu' => h.rest u (hu ▸ hu'))
    (fun u hu' => h.rest' u (hu ▸ hu')) (h.shadow 0 h01 0)
    (show ∀ i u j v, planeProj (K (0, 0) i u) = planeProj (K (0, 0) j v) →
      K (0, 0) i u 2 < K (0, 0) j v 2 → K' (0, 0) i u 2 < K' (0, 0) j v 2 by
        rw [h.start, h.start']; exact hsame)
    (show MakesParallelPair (K (0, 0)) (K (1, 0)) c r by rw [h.start]; exact hpar) hRmove
    (htwin 0 h01) hin hwait
  exact ⟨K (1, 0), K' (1, 0), M, Link.Isotopy.alongTo hK h.start rfl,
    Link.Isotopy.alongTo hK' h.start' rfl, Link.Isotopy.alongTo hK rfl h.finish,
    Link.Isotopy.alongTo hK' rfl h.finish',
    hbirth.of_isIsotopic (Sweep.isIsotopic_comp_alongTo hK hw₀ _ _)
      (Sweep.isIsotopic_comp_alongTo hK' hw₀ _ _),
    isTwinPiece_segment (w := fun v : ℝ => ((1 : ℝ), v)) hN hK hK' hw₁ rfl h.finish rfl h.finish'
      h.regular htwin,
    isIsotopic_trans (isIsotopic_sides hK h.start rfl h.finish) hiso,
    isIsotopic_trans (isIsotopic_sides hK' h.start' rfl h.finish') hiso'⟩

/-- **A window round a death**: a tangency before which the twins have a short pair. -/
theorem isDeathWindow_of_tangency (hN : 2 ≤ N) (hQ : Link.IsLinkFamily Q)
    (hT : Link.IsLinkFamily T) (hρ : 0 < ρ) (hK : Link.IsLinkFamily K)
    (hK' : Link.IsLinkFamily K') (h : IsTwinTangency Q T e s t K K' c ρ r)
    (hiso : (Link.Isotopy.alongTo hK h.start h.finish).IsIsotopic
      (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t)))
    (hiso' : (Link.Isotopy.alongTo hK' h.start' h.finish').IsIsotopic
      (Link.Isotopy.alongTo hT (rfl : T s = T s) (rfl : T t = T t)))
    (hsame : ∀ i u j v, planeProj (Q t i u) = planeProj (Q t j v) →
      Q t i u 2 < Q t j v 2 → T t i u 2 < T t j v 2)
    (hM : IsTwinAt (Q s) (T s) M) (hpair : IsShortPair Q e s c ρ forth M hi lo) :
    IsDeathWindow N k (Link.Isotopy.alongTo hQ (rfl : Q s = Q s) (rfl : Q t = Q t))
      (Link.Isotopy.alongTo hT (rfl : T s = T s) (rfl : T t = T t)) M hi lo forth := by
  obtain ⟨μ, ν, hμν, hlt, hμ, hν⟩ := hpair.exists_arcs
  have hball : closedBall c ρ ⊆ ball c r := closedBall_subset_ball (by linarith [h.radius_le])
  have hmem : μ 0 ∈ uIcc (μ 1) (μ 0) ∧ μ 1 ∈ uIcc (μ 1) (μ 0) := ⟨right_mem_uIcc, left_mem_uIcc⟩
  have hin : ∀ a, vertProj (Q s (M a).1 (M a).2) ∈ ball c r := fun a => by
    rw [← (vertProj_eq_iff _ _).2 (hμν a).1]
    fin_cases a
    exacts [hball (hμ.near' _ hmem.1), hball (hμ.near' _ hmem.2)]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hmake : MakesPairOver (K (1, 0)) (Q s) c r := h.makesPair.resolve_left fun hm =>
    hm.1 _ _ (hM.double 0) (ball_subset_closedBall (hin 0))
  have hpar : MakesParallelPair (K (1, 0)) (Q s) c r := h.parallel.resolve_left fun hp =>
    let ⟨i, θ, hd, hi'⟩ := exists_double_of_makesParallelPair hp
    hmake.1 i θ hd hi'
  have hwait : IsWaitingEnd (Q s) c r forth (planeProj (Q s (M 1).1 (M 1).2)) hi lo :=
    isWaitingEnd_of_arcs (z := fun a => planeProj (Q s (M a).1 (M a).2)) hpar.isPairMove hmake
      hM.ne hpair.ne (fun a => (hμν a).1) (fun a => (hμν a).2) hlt hμ.order hν.order
      (fun w hw => ball_subset_closedBall (hball (hμ.near' w hw)))
      fun w hw => ball_subset_closedBall (hball (hν.near' w hw))
  have hRmove : IsPairMove (K' (0, 0)) (K' (1, 0)) c r := by
    refine (isPairMove_of_shadow hpar.isPairMove (h.shadow 1 h11 0)
      (fun i θ => by rw [h.shadow 0 h01 0, h.start]) (fun i θ hout =>
        (h.rest' 1 h11 i θ hout.symm).symm) hmake.1 ?_).symm
    rw [h.start']
    exact height_lt_of_makesPairOver hmake hM fun a => ball_subset_closedBall (hin a)
  have hu : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hw₀ : ContDiff ℝ ∞ fun w : ℝ => (w, (0 : ℝ)) := contDiff_id.prodMk contDiff_const
  have hw₁ : ContDiff ℝ ∞ fun v : ℝ => ((1 : ℝ), v) := contDiff_const.prodMk contDiff_id
  have hord : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i θ j θ',
      planeProj (K (1, v) i θ) = planeProj (K (1, v) j θ') →
      K (1, v) i θ 2 < K (1, v) j θ' 2 → K' (1, v) i θ 2 < K' (1, v) j θ' 2 :=
    fun v hv i θ j θ' => sameOrder_of_regular (Q := fun v => K (1, v)) (R := fun v => K' (1, v))
      (hK.comp hw₁) (hK'.comp hw₁) h.regular (fun v _ => h.shadow 1 h11 v) h11
      (show ∀ i u j v, planeProj (K (1, 1) i u) = planeProj (K (1, 1) j v) →
        K (1, 1) i u 2 < K (1, 1) j v 2 → K' (1, 1) i u 2 < K' (1, 1) j v 2 by
          rw [h.finish, h.finish']; exact hsame) hv i θ j θ'
  have hdeath := isTwinDeath_of_move (k := k) (Q := fun w => K (w, 0)) (R := fun w => K' (w, 0))
    (s := 0) (t := 1) hN (hK.comp hw₀) (hK'.comp hw₀) h.start rfl h.start' rfl
    (hu.symm ▸ h.generic) (hu.symm ▸ h.generic') (fun u hu' => h.rest u (hu ▸ hu'))
    (fun u hu' => h.rest' u (hu ▸ hu')) (h.shadow 1 h11 0) (hord 0 h01)
    (show MakesParallelPair (K (1, 0)) (K (0, 0)) c r by rw [h.start]; exact hpar) hRmove
    (show IsTwinAt (K (0, 0)) (K' (0, 0)) M by rw [h.start, h.start']; exact hM)
    (show ∀ a, vertProj (K (0, 0) (M a).1 (M a).2) ∈ ball c r by rw [h.start]; exact hin)
    (show IsWaitingEnd (K (0, 0)) c r forth (planeProj (K (0, 0) (M 1).1 (M 1).2)) hi lo by
      rw [h.start]; exact hwait)
  exact ⟨K (1, 0), K' (1, 0), Link.Isotopy.alongTo hK h.start rfl,
    Link.Isotopy.alongTo hK' h.start' rfl, Link.Isotopy.alongTo hK rfl h.finish,
    Link.Isotopy.alongTo hK' rfl h.finish',
    hdeath.of_isIsotopic (Sweep.isIsotopic_comp_alongTo hK hw₀ _ _)
      (Sweep.isIsotopic_comp_alongTo hK' hw₀ _ _),
    isCommonPiece_segment (w := fun v : ℝ => ((1 : ℝ), v)) hN hK hK' hw₁ rfl h.finish rfl
      h.finish' h.regular (fun v _ => h.shadow 1 h11 v) hord,
    isIsotopic_trans (isIsotopic_sides hK h.start rfl h.finish) hiso,
    isIsotopic_trans (isIsotopic_sides hK' h.start' rfl h.finish') hiso'⟩

end KhovanovStudies.LasagnaBraid

end
