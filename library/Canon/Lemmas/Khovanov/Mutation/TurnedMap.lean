/-
A deformation of the first link of a turned pair gives one of the pair.
-/
import Canon.Lemmas.Khovanov.Mutation.RadialWall
import Canon.Lemmas.Knot.SegmentIsotopy
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Deforming a turned pair

Let `L'` be `L` turned inside the unit cylinder.  A smooth family of maps of space that keeps `L`
embedded, fixes it near the wall and keeps the two sides of the wall, applied to `L` outside and,
conjugated by the turn, inside, deforms `L'` to a link that again is the deformed `L` turned.

## Main results

* `Knot.TurnedPair.exists_map`: the pair of deformed links and the two isotopies.
* `Knot.TurnedPair.eventually_eq_smul_wallPoint`: near the wall a component runs along one of the
  four rays.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

/-- Different points on the wall span different rays. -/
theorem eq_of_smul_wallPoint_eq {r s : ℝ} {k m : ZMod 4} (hr : 0 < r) (hs : 0 < s)
    (h : r • wallPoint k = s • wallPoint m) : k = m ∧ r = s := by
  have hrs : r = s := by
    have h' := congrArg (fun x => ‖Diagram.vertProj x‖) h
    simpa [Diagram.vertProj_smul, norm_smul, norm_vertProj_wallPoint, abs_of_pos hr,
      abs_of_pos hs] using h'
  subst hrs
  exact ⟨injective_vertProj_wallPoint
    (congrArg Diagram.vertProj (smul_right_injective _ hr.ne' h)), rfl⟩

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- A smooth family of embedded curves that starts at a link is an isotopy of it. -/
theorem exists_isotopicB_of_family (L : Link 𝓘(ℝ, F) F n) (γ : ℝ → Fin n → ℝ → F)
    (hsmooth : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => γ q.1 i q.2)
    (hper : ∀ u i, Function.Periodic (γ u i) (2 * Real.pi))
    (hderiv : ∀ u i t, deriv (γ u i) t ≠ 0)
    (hinj : ∀ u i j s t, γ u i s = γ u j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (h0 : ∀ i t, γ 0 i t = L i t) :
    ∃ M : Link 𝓘(ℝ, F) F n, (∀ i t, M i t = γ 1 i t) ∧ L.IsotopicB M := by
  have hs : ∀ u i, ContDiff ℝ ∞ (γ u i) := fun u i =>
    (hsmooth i).comp (contDiff_const.prodMk contDiff_id)
  let G : ℝ → Link 𝓘(ℝ, F) F n := fun u =>
    ofContDiff (γ u) (hs u) (hper u) (hderiv u) (hinj u)
  exact ⟨G 1, fun _ _ => rfl, G, fun i => contMDiff_prod_of_contDiff (hsmooth i),
    Link.ext h0, rfl⟩

end Link

variable {n n' : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}

namespace TurnedPair

variable (P : TurnedPair L L')

/-- A point of a component is on the link. -/
theorem mem_carrier (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) : K i t ∈ K.carrier :=
  Set.mem_iUnion.2 ⟨i, t, rfl⟩

/-- A point of the link near the wall has height zero. -/
theorem eq_smul_wallPoint {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.carrier)
    (hr : |‖Diagram.vertProj x‖ - 1| ≤ P.width) :
    ∃ k, x = ‖Diagram.vertProj x‖ • wallPoint k :=
  (P.mem_wall x hr).1 hx

/-- Near the wall a component runs along one of the four rays. -/
theorem eventually_eq_smul_wallPoint (i : Fin n) {t : ℝ}
    (hr : |‖Diagram.vertProj (L i t)‖ - 1| < P.width) :
    ∃ k, ∀ᶠ s in 𝓝 t, |‖Diagram.vertProj (L i s)‖ - 1| < P.width ∧
      L i s = ‖Diagram.vertProj (L i s)‖ • wallPoint k := by
  obtain ⟨k, hk⟩ := P.eq_smul_wallPoint (mem_carrier L i t) hr.le
  refine ⟨k, ?_⟩
  have hc : Continuous fun s => ‖Diagram.vertProj (L i s)‖ :=
    (Diagram.vertProjL.continuous.comp (L.contDiff i).continuous).norm
  have hband : ∀ᶠ s in 𝓝 t, |‖Diagram.vertProj (L i s)‖ - 1| < P.width :=
    (isOpen_lt (hc.sub continuous_const).abs continuous_const).mem_nhds hr
  have hne : ∀ m, m ≠ k → ∀ᶠ s in 𝓝 t, L i s ≠ ‖Diagram.vertProj (L i s)‖ • wallPoint m := by
    intro m hm
    refine (isOpen_ne_fun (L.contDiff i).continuous (hc.smul continuous_const)).mem_nhds ?_
    intro he
    have hpos : 0 < ‖Diagram.vertProj (L i t)‖ := by
      linarith [(abs_lt.1 hr).1, P.width_lt]
    exact hm (eq_of_smul_wallPoint_eq hpos hpos (he.symm.trans hk)).1
  filter_upwards [hband, Filter.eventually_all.2 fun m : ZMod 4 =>
    (eq_or_ne m k).elim (fun h => Filter.Eventually.of_forall fun _ h' => absurd h h')
      (fun h => (hne m h).mono fun _ hs _ => hs)] with s hs hs'
  refine ⟨hs, ?_⟩
  obtain ⟨m, hm⟩ := P.eq_smul_wallPoint (mem_carrier L i s) hs.le
  by_cases h : m = k
  · exact h ▸ hm
  · exact absurd hm (hs' m h)

/-- A point of the second link inside is the turn of one of the first. -/
theorem axisTurn_mem_carrier {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ L'.carrier)
    (h : ‖Diagram.vertProj y‖ < 1) : axisTurn P.axis y ∈ L.carrier :=
  (P.mem_inside y h).1 hy

/-- Near the wall the second link lies on the first. -/
theorem mem_carrier_of_near {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ L'.carrier)
    (h : |‖Diagram.vertProj y‖ - 1| ≤ P.width) : y ∈ L.carrier := by
  rcases lt_or_ge ‖Diagram.vertProj y‖ 1 with h1 | h1
  · have hn := norm_vertProj_axisTurn P.axis y
    obtain ⟨k, hk⟩ := P.eq_smul_wallPoint (P.axisTurn_mem_carrier hy h1) (by rwa [hn])
    refine (P.mem_wall y h).2 ⟨axisPerm P.axis k, ?_⟩
    rw [← axisTurn_wallPoint, ← map_smul, ← hn, ← hk, axisTurn_axisTurn]
  · exact (P.mem_outside y h1).1 hy

variable (Φ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))

/-- The deformation of the second link: conjugated by the turn inside the cylinder. -/
def conjMap (c : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if ‖Diagram.vertProj y‖ < 1 then axisTurn P.axis (Φ c (axisTurn P.axis y)) else Φ c y

/-- **A deformed pair.**  Let `Φ c`, `0 ≤ c ≤ 1`, be a smooth family of maps of space, the identity
on `L` for `c = 0`, embedding `L`, fixing its points within `w` of the wall and keeping the other
ones beyond `w` on their side.  Then the first link carried by `Φ 1` is the first of a turned
pair of links isotopic to `L` and `L'`. -/
theorem exists_map {w : ℝ} (hw0 : 0 < w) (hw : w < P.width)
    (hΦ : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Φ q.1 q.2)
    (h0 : ∀ x ∈ L.carrier, Φ 0 x = x)
    (hinj : ∀ c ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (Φ c) L.carrier)
    (hder : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ i t, fderiv ℝ (Φ c) (L i t) (deriv (L i) t) ≠ 0)
    (hfix : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ L.carrier,
      |‖Diagram.vertProj x‖ - 1| ≤ w → Φ c x = x)
    (hin : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ L.carrier,
      ‖Diagram.vertProj x‖ < 1 - w → ‖Diagram.vertProj (Φ c x)‖ < 1 - w)
    (hout : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ L.carrier,
      1 + w < ‖Diagram.vertProj x‖ → 1 + w < ‖Diagram.vertProj (Φ c x)‖) :
    ∃ (M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (M' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n')
      (Q : TurnedPair M M'), Q.axis = P.axis ∧ Q.width = w ∧
        Q.insideReversed = P.insideReversed ∧ (∀ i t, M i t = Φ 1 (L i t)) ∧
          L.IsotopicB M ∧ L'.IsotopicB M' := by
  set T := axisTurn P.axis with hT
  set R : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ‖Diagram.vertProj x‖ with hR
  have hTR : ∀ x, R (T x) = R x := norm_vertProj_axisTurn P.axis
  have hRc : Continuous R := (Diagram.vertProjL.continuous.norm : _)
  -- the sides are kept
  have hlt : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ L.carrier, (R (Φ c x) < 1 ↔ R x < 1) := by
    intro c hc x hx
    rcases lt_or_ge (R x) (1 - w) with h | h
    · exact iff_of_true (by linarith [hin c hc x hx h]) (by linarith)
    rcases le_or_gt (R x) (1 + w) with h' | h'
    · rw [hfix c hc x hx (abs_le.2 ⟨by linarith, by linarith⟩)]
    · exact iff_of_false (by linarith [hout c hc x hx h']) (by linarith)
  have hsrc : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ L.carrier, |R (Φ c x) - 1| ≤ w → Φ c x = x := by
    intro c hc x hx h
    rcases lt_or_ge (R x) (1 - w) with h1 | h1
    · linarith [hin c hc x hx h1, (abs_le.1 h).1]
    rcases le_or_gt (R x) (1 + w) with h2 | h2
    · exact hfix c hc x hx (abs_le.2 ⟨by linarith, by linarith⟩)
    · linarith [hout c hc x hx h2, (abs_le.1 h).2]
  -- the map of the second link near the wall
  have hΨfix : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ L'.carrier, |R y - 1| ≤ w →
      P.conjMap Φ c y = y := by
    intro c hc y hy h
    rw [conjMap]
    split_ifs with h1
    · rw [← hT, hfix c hc (T y) (P.axisTurn_mem_carrier hy h1)
        (by rwa [show ‖Diagram.vertProj (T y)‖ = R y from hTR y]), hT, axisTurn_axisTurn]
    · exact hfix c hc y (P.mem_carrier_of_near hy (h.trans hw.le)) h
  have hΨside : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ L'.carrier,
      (R (P.conjMap Φ c y) < 1 ↔ R y < 1) := by
    intro c hc y hy
    rw [conjMap]
    split_ifs with h1
    · rw [← hT, hTR]
      exact iff_of_true ((hlt c hc _ (P.axisTurn_mem_carrier hy h1)).2 ((hTR y).trans_lt h1)) h1
    · exact hlt c hc y ((P.mem_outside y (not_lt.1 h1)).1 hy)
  have hΨinj : ∀ c ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (P.conjMap Φ c) L'.carrier := by
    intro c hc y hy z hz h
    by_cases h1 : R y < 1
    · have h2 : R z < 1 := (hΨside c hc z hz).1 (h ▸ (hΨside c hc y hy).2 h1)
      rw [conjMap, conjMap, if_pos h1, if_pos h2] at h
      exact T.injective
        (hinj c hc (P.axisTurn_mem_carrier hy h1) (P.axisTurn_mem_carrier hz h2) (T.injective h))
    · have h2 : ¬ R z < 1 := fun h2 => h1 ((hΨside c hc y hy).1 (h ▸ (hΨside c hc z hz).2 h2))
      rw [conjMap, conjMap, if_neg h1, if_neg h2] at h
      exact hinj c hc ((P.mem_outside y (not_lt.1 h1)).1 hy)
        ((P.mem_outside z (not_lt.1 h2)).1 hz) h
  -- the three local forms of the map along a component of the second link
  have hcases : ∀ (j : Fin n') (t : ℝ),
      (∀ᶠ s in 𝓝 t, R (L' j s) < 1) ∨ (∀ᶠ s in 𝓝 t, 1 ≤ R (L' j s)) ∨
        (R (L' j t) = 1 ∧ ∀ᶠ s in 𝓝 t, |R (L' j s) - 1| ≤ w) := by
    intro j t
    have hc : Continuous fun s => R (L' j s) := hRc.comp (L'.contDiff j).continuous
    rcases lt_trichotomy (R (L' j t)) 1 with h | h | h
    · exact Or.inl ((isOpen_lt hc continuous_const).mem_nhds h)
    · exact Or.inr (Or.inr ⟨h, Filter.Eventually.mono
        ((isOpen_lt (hc.sub continuous_const).abs continuous_const).mem_nhds
          (show |R (L' j t) - 1| < w by simpa [h] using hw0)) fun s hs => le_of_lt hs⟩)
    · exact Or.inr (Or.inl (Filter.Eventually.mono ((isOpen_lt continuous_const hc).mem_nhds h)
        fun s hs => le_of_lt hs))
  have hdiff : ∀ c, Differentiable ℝ (Φ c) := fun c =>
    ((hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) : _)
  have hchain : ∀ c i t, HasDerivAt (fun s => Φ c (L i s))
      (fderiv ℝ (Φ c) (L i t) (deriv (L i) t)) t := fun c i t =>
    (hdiff c (L i t)).hasFDerivAt.comp_hasDerivAt t
      ((L.contDiff i).differentiable (by simp) t).hasDerivAt
  have hdin : ∀ c (j : Fin n') t, (∀ᶠ s in 𝓝 t, R (L' j s) < 1) →
      HasDerivAt (fun s => P.conjMap Φ c (L' j s))
        (T (fderiv ℝ (Φ c) (T (L' j t)) (T (deriv (L' j) t)))) t := by
    intro c j t h
    have h1 : HasDerivAt (fun s => T (L' j s)) (T (deriv (L' j) t)) t :=
      T.hasFDerivAt.comp_hasDerivAt t ((L'.contDiff j).differentiable (by simp) t).hasDerivAt
    have h2 := T.hasFDerivAt.comp_hasDerivAt t ((hdiff c _).hasFDerivAt.comp_hasDerivAt t h1)
    refine h2.congr_of_eventuallyEq (h.mono fun s hs => ?_)
    simp only [Function.comp_apply, conjMap]
    rw [if_pos hs]
  have hdout : ∀ c (j : Fin n') t, (∀ᶠ s in 𝓝 t, 1 ≤ R (L' j s)) →
      HasDerivAt (fun s => P.conjMap Φ c (L' j s))
        (fderiv ℝ (Φ c) (L' j t) (deriv (L' j) t)) t := by
    intro c j t h
    have h2 := (hdiff c (L' j t)).hasFDerivAt.comp_hasDerivAt t
      ((L'.contDiff j).differentiable (by simp) t).hasDerivAt
    refine h2.congr_of_eventuallyEq (h.mono fun s hs => ?_)
    simp only [Function.comp_apply, conjMap]
    rw [if_neg (not_lt.2 hs)]
  -- the velocities of corresponding points
  have hdl : ∀ c i t j s, R (L i t) < 1 → L' j s = T (L i t) →
      ∃ r > (0 : ℝ), deriv (fun u => P.conjMap Φ c (L' j u)) s =
        (if P.insideReversed then -r else r) • T (fderiv ℝ (Φ c) (L i t) (deriv (L i) t)) := by
    intro c i t j s h he
    obtain ⟨r, hr, hd⟩ := P.deriv_inside i t j s h he
    refine ⟨r, hr, ?_⟩
    have hev : ∀ᶠ u in 𝓝 s, R (L' j u) < 1 :=
      (isOpen_lt (hRc.comp (L'.contDiff j).continuous) continuous_const).mem_nhds
        (by show R (L' j s) < 1; rw [he, hTR]; exact h)
    rw [(hdin c j s hev).deriv, hd, he, ← hT, map_smul, hT, axisTurn_axisTurn, axisTurn_axisTurn,
      map_smul, map_smul]
  have hθ : ∀ u : ℝ, Real.smoothTransition u ∈ Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hθs : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℝ × ℝ → V},
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun q : ℝ × ℝ => (Real.smoothTransition q.1, f q) :=
    fun hf => (Real.smoothTransition.contDiff.comp contDiff_fst).prodMk hf
  have hΦ0 : ∀ i t, Φ (Real.smoothTransition 0) (L i t) = L i t := fun i t => by
    rw [Real.smoothTransition.zero]
    exact h0 _ (mem_carrier L i t)
  obtain ⟨M, hM, hLM⟩ := L.exists_isotopicB_of_family
    (fun u i t => Φ (Real.smoothTransition u) (L i t))
    (fun i => hΦ.comp (hθs ((L.contDiff i).comp contDiff_snd)))
    (fun u i t => congrArg (Φ _) (L.periodic i t))
    (fun u i t => (hchain _ i t).deriv ▸ hder _ (hθ u) i t)
    (fun u i j s t h => L.injective
      (hinj _ (hθ u) (mem_carrier L i s) (mem_carrier L j t) h)) hΦ0
  obtain ⟨M', hM', hLM'⟩ := L'.exists_isotopicB_of_family
    (fun u j t => P.conjMap Φ (Real.smoothTransition u) (L' j t))
    (fun j => contDiff_iff_contDiffAt.2 fun q => by
      rcases hcases j q.2 with h | h | ⟨-, h⟩
      · refine (T.contDiff.comp (hΦ.comp (hθs (T.contDiff.comp
          ((L'.contDiff j).comp contDiff_snd))))).contDiffAt.congr_of_eventuallyEq
          ((continuous_snd.tendsto q).eventually h |>.mono fun p hp => ?_)
        simp only [Function.comp_apply, conjMap]
        rw [if_pos hp]
      · refine (hΦ.comp (hθs ((L'.contDiff j).comp contDiff_snd))).contDiffAt.congr_of_eventuallyEq
          ((continuous_snd.tendsto q).eventually h |>.mono fun p hp => ?_)
        simp only [Function.comp_apply, conjMap]
        rw [if_neg (not_lt.2 hp)]
      · refine ((L'.contDiff j).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq
          ((continuous_snd.tendsto q).eventually h |>.mono fun p hp => ?_)
        exact hΨfix _ (hθ _) _ (mem_carrier L' j _) hp)
    (fun u j t => congrArg (P.conjMap Φ _) (L'.periodic j t))
    (fun u j t => by
      rcases hcases j t with h | h | ⟨-, h⟩
      · obtain ⟨i, t', ht'⟩ := Set.mem_iUnion.1
          (P.axisTurn_mem_carrier (mem_carrier L' j t) h.self_of_nhds)
        have hlt' : R (L i t') < 1 := by rw [ht', hTR]; exact h.self_of_nhds
        obtain ⟨r, hr, hd⟩ := hdl (Real.smoothTransition u) i t' j t hlt'
          (by rw [ht', hT, axisTurn_axisTurn])
        rw [hd]
        refine smul_ne_zero (by split <;> linarith) fun h' => hder _ (hθ u) i t' ?_
        simpa using h'
      · rcases h.self_of_nhds.lt_or_eq with h1 | h1
        · obtain ⟨i, t', ht'⟩ := Set.mem_iUnion.1
            ((P.mem_outside _ h1.le).1 (mem_carrier L' j t))
          obtain ⟨r, hr, hd⟩ := P.deriv_outside i t' j t
            (by rw [ht']; exact h1) ht'.symm
          rw [(hdout _ j t h).deriv, hd, map_smul, ← ht']
          exact smul_ne_zero hr.ne' (hder _ (hθ u) i t')
        · rw [(hdout _ j t h).deriv]
          obtain ⟨i, t', ht'⟩ := Set.mem_iUnion.1
            ((P.mem_outside _ h1.le).1 (mem_carrier L' j t))
          have hev : (fun s => P.conjMap Φ (Real.smoothTransition u) (L' j s)) =ᶠ[𝓝 t] L' j := by
            have hc : Continuous fun s => R (L' j s) := hRc.comp (L'.contDiff j).continuous
            filter_upwards [(isOpen_lt (hc.sub continuous_const).abs continuous_const).mem_nhds
              (show |R (L' j t) - 1| < w by simpa [← h1] using hw0)] with s hs
            exact hΨfix _ (hθ u) _ (mem_carrier L' j s) (le_of_lt hs)
          rw [← (hdout _ j t h).deriv, hev.deriv_eq]
          exact L'.deriv_ne_zero j t
      · rw [Filter.EventuallyEq.deriv_eq
          (h.mono fun s hs => hΨfix _ (hθ u) _ (mem_carrier L' j s) hs)]
        exact L'.deriv_ne_zero j t)
    (fun u i j s t h => L'.injective
      (hΨinj _ (hθ u) (mem_carrier L' i s) (mem_carrier L' j t) h))
    (fun j t => by
      simp only [Real.smoothTransition.zero, conjMap]
      split_ifs with h1
      · rw [h0 _ (P.axisTurn_mem_carrier (mem_carrier L' j t) h1), axisTurn_axisTurn]
      · exact h0 _ ((P.mem_outside _ (not_lt.1 h1)).1 (mem_carrier L' j t)))
  simp only [Real.smoothTransition.one] at hM hM'
  have hone : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.right_mem_Icc.2 zero_le_one
  have hmem : ∀ x, x ∈ M.carrier ↔ ∃ y ∈ L.carrier, Φ 1 y = x := by
    intro x
    simp [Link.carrier, hM]
  have hmem' : ∀ x, x ∈ M'.carrier ↔ ∃ y ∈ L'.carrier, P.conjMap Φ 1 y = x := by
    intro x
    simp [Link.carrier, hM']
  let Q : TurnedPair M M' :=
    { axis := P.axis
      width := w
      width_pos := hw0
      width_lt := hw.trans P.width_lt
      insideReversed := P.insideReversed
      mem_wall := fun x hx => by
        rw [hmem, ← P.mem_wall x (hx.trans hw.le)]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rwa [hsrc 1 hone y hy hx]
        · exact fun hxL => ⟨x, hxL, hfix 1 hone x hxL hx⟩
      mem_inside := fun x hx => by
        rw [hmem', hmem, ← hT]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have h1 := (hΨside 1 hone y hy).1 hx
          refine ⟨T y, P.axisTurn_mem_carrier hy h1, ?_⟩
          rw [conjMap, if_pos h1, hT, axisTurn_axisTurn]
        · rintro ⟨z, hz, hzx⟩
          have h1 : R z < 1 := (hlt 1 hone z hz).1 (by rw [hzx, hTR]; exact hx)
          have h2 : R (T z) < 1 := (hTR z).trans_lt h1
          refine ⟨T z, (P.mem_inside _ h2).2 ?_, ?_⟩
          · rwa [hT, axisTurn_axisTurn]
          · rw [conjMap, if_pos h2, ← hT, hT, axisTurn_axisTurn, ← hT, hzx, hT, axisTurn_axisTurn]
      mem_outside := fun x hx => by
        rw [hmem', hmem]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have h1 : ¬ R y < 1 := fun h => not_lt.2 hx ((hΨside 1 hone y hy).2 h)
          refine ⟨y, (P.mem_outside y (not_lt.1 h1)).1 hy, ?_⟩
          rw [conjMap, if_neg h1]
        · rintro ⟨z, hz, rfl⟩
          have h1 : ¬ R z < 1 := fun h => not_lt.2 hx ((hlt 1 hone z hz).2 h)
          refine ⟨z, (P.mem_outside z (not_lt.1 h1)).2 hz, ?_⟩
          rw [conjMap, if_neg h1]
      deriv_inside := fun i s i' s' h he => by
        rw [hM] at h he
        rw [hM'] at he
        rw [funext (hM i), funext (hM' i')]
        rw [(hchain 1 i s).deriv]
        have hy := mem_carrier L' i' s'
        have h1 : R (L' i' s') < 1 := (hΨside 1 hone _ hy).1 (by rw [he, ← hT, hTR]; exact h)
        have h2 : R (L i s) < 1 := (hlt 1 hone _ (mem_carrier L i s)).1 h
        rw [conjMap, if_pos h1] at he
        have h3 := hinj 1 hone (P.axisTurn_mem_carrier hy h1) (mem_carrier L i s)
          ((axisTurn P.axis).injective he)
        exact hdl 1 i s i' s' h2 (by rw [← h3, hT, axisTurn_axisTurn])
      deriv_outside := fun i s i' s' h he => by
        rw [hM] at h he
        rw [hM'] at he
        rw [funext (hM i), funext (hM' i')]
        rw [(hchain 1 i s).deriv]
        have hy := mem_carrier L' i' s'
        have h0' : ¬ R (L i s) < 1 := fun h2 =>
          absurd ((hlt 1 hone _ (mem_carrier L i s)).2 h2) (not_lt.2 (le_of_lt h))
        have h1 : ¬ R (L' i' s') < 1 := fun h2 => by
          have h2' := (hΨside 1 hone _ hy).2 h2
          rw [he] at h2'
          exact absurd h2' (not_lt.2 (le_of_lt h))
        rw [conjMap, if_neg h1] at he
        have h3 : L' i' s' = L i s := hinj 1 hone ((P.mem_outside _ (not_lt.1 h1)).1 hy)
          (mem_carrier L i s) he
        have h4 : 1 < R (L i s) := by
          rcases (not_lt.1 h0').lt_or_eq with h5 | h5
          · exact h5
          · exfalso
            rw [hfix 1 hone _ (mem_carrier L i s)
              (show |R (L i s) - 1| ≤ w by simp [← h5, hw0.le])] at h
            exact absurd h (not_lt.2 h5.ge)
        obtain ⟨r, hr, hd⟩ := P.deriv_outside i s i' s' h4 h3
        refine ⟨r, hr, ?_⟩
        have hev : ∀ᶠ u in 𝓝 s', 1 ≤ R (L' i' u) :=
          Filter.Eventually.mono
            ((isOpen_lt continuous_const (hRc.comp (L'.contDiff i').continuous)).mem_nhds
              (show 1 < R (L' i' s') by rw [h3]; exact h4)) fun u hu => le_of_lt hu
        rw [(hdout 1 i' s' hev).deriv, hd, map_smul, h3] }
  exact ⟨M, M', Q, rfl, rfl, rfl, hM, hLM, hLM'⟩

end TurnedPair

end Knot
