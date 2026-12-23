/-
The sheet counts of the common points of chains over walks.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.LabelCount
import Canon.Lemmas.Knot.AlexanderOne.Chain.Pushoff
import Canon.Lemmas.Knot.AlexanderOne.Chain.System

/-!
# Counts of chains by sheets

The signs of the crossings of two branches of chains over walks add up to the entry of the linking
matrix that the order of their shifts selects.  With a label of the sheets that is at the branches
the level of the walk, the common points of a core with a small push-off, and the pairs of common
points of two cores, therefore count on each sheet the coefficient of the intersection form of
the walks.

## Main results

* `Knot.AlexanderOne.Chain.WalkSteps.Movies.sum_branchCrossings_eq`
* `Knot.AlexanderOne.Chain.WalkSteps.Movies.eventually_sheet_count_pushoff`
* `Knot.AlexanderOne.Chain.WalkSteps.Movies.sheet_count_core`
-/

open scoped Manifold Topology LaurentPolynomial
open Set Real Function Filter Metric LaurentPolynomial

noncomputable section

namespace Knot.AlexanderOne.Chain

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace ChainSystem

variable (S : ChainSystem)

/-- A sum over the crossings of two chains, grouped by the branches. -/
theorem sum_crossingIndex {M : Type*} [AddCommMonoid M] (hg : S.IsGeneric) (i j : Fin S.count)
    (F : S.Branch × S.Branch × ℝ × ℝ × ℝ → M) :
    ∑ z ∈ S.crossingIndex hg i j, F z =
      ∑ a : Fin (S.chain i).pieces × Bool, ∑ a' : Fin (S.chain j).pieces × Bool,
        ∑ x ∈ (hg.finite_branchCrossings (⟨i, a.1⟩, a.2) (⟨j, a'.1⟩, a'.2)).toFinset,
          F ((⟨i, a.1⟩, a.2), (⟨j, a'.1⟩, a'.2), x) := by
  classical
  rw [← Fintype.sum_prod_type']
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij
    (fun q _ => ((⟨i, q.1.1.1⟩, q.1.1.2), (⟨j, q.1.2.1⟩, q.1.2.2), q.2)) (fun q hq => ?_)
    (fun q _ q' _ h => ?_) (fun z hz => ?_) (fun q _ => rfl)
  · rw [Finset.mem_sigma, Set.Finite.mem_toFinset] at hq
    exact (S.mem_crossingIndex hg).2 ⟨rfl, rfl, hq.2⟩
  · simp only [Prod.mk.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h
    obtain ⟨⟨⟨a, d⟩, a', d'⟩, x⟩ := q
    obtain ⟨⟨⟨b, e⟩, b', e'⟩, y⟩ := q'
    simp only at h
    obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  · obtain ⟨hi, hj, hx⟩ := (S.mem_crossingIndex hg).1 hz
    obtain ⟨⟨⟨i', p⟩, d⟩, ⟨⟨j', p'⟩, d'⟩, x⟩ := z
    simp only at hi hj
    subst hi hj
    exact ⟨⟨((p, d), (p', d')), x⟩,
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hx⟩, rfl⟩

/-- **The pairs of common points of two cores.** They are the pairs of the crossings, with the
fixed sign times minus the two branch signs times the sign of the crossing. -/
theorem core_pairs (hg : S.IsGeneric) (hb : ∀ i, (S.chain i).slope < (S.chain i).base)
    (i j : Fin S.count) :
    (∀ q, ((i ≠ j ∨ q.1 ≠ q.2) ∧ (S.chain i).depthMap (q.1, 0) = (S.chain j).depthMap (q.2, 0)) ↔
        ∃ z ∈ S.crossingIndex hg i j, S.corePair z = q) ∧
      ∀ z ∈ S.crossingIndex hg i j,
        Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
          (Manifold.Orientation.euclidean 4) (fun u => (S.chain i).depthMap (u, 0))
          (fun u => (S.chain j).depthMap (u, 0)) (S.corePair z).1 (S.corePair z).2 =
        depthSign * -(S.branchSign z.1 * S.branchSign z.2.1 *
          crossingSign (S.movie z.1) (S.movie z.2.1) z.2.2) := by
  refine ⟨fun q => ⟨fun ⟨hne, h⟩ => ?_, ?_⟩, fun z hz => ?_⟩
  · obtain ⟨B, B', x, hx, hi, hj, hu, hu'⟩ := S.exists_crossing_of_point_eq
      (eq_of_depthPoint_eq ((S.chain i).point_zero_snd_pos (hb i) _)
        ((S.chain j).point_zero_snd_pos (hb j) _) h) hne
    exact ⟨(B, B', x), (S.mem_crossingIndex hg).2 ⟨hi, hj, hx⟩, Prod.ext hu hu'⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨rfl, rfl, hx⟩ := (S.mem_crossingIndex hg).1 hz
    refine ⟨?_, congrArg depthPoint (S.point_eq_of_crossing hx)⟩
    by_cases h : z.1.1.1 = z.2.1.1.1
    · exact .inr (S.branchPoint_ne_of_crossing hx h)
    · exact .inl h
  · obtain ⟨B, B', x⟩ := z
    obtain ⟨hi, hj, hx⟩ := (S.mem_crossingIndex hg).1 hz
    simp only at hi hj hx
    subst hi hj
    obtain ⟨ψ, h0, -, hz0, -⟩ := S.exists_section hg hx
    have habs : |x.1| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hx.1.1.1], by linarith [hx.1.1.2]⟩
    obtain ⟨hs, hk⟩ := hz0.self_of_nhds
    rw [h0] at hs hk
    obtain ⟨h1, h2⟩ := (S.eventually_valid B habs x.2.1).self_of_nhds
    obtain ⟨h1', h2'⟩ := (S.eventually_valid B' habs x.2.2).self_of_nhds
    rw [← hk]
    have := S.intersectionSign_depthMap (y := S.crossingCoord B B' x) (hb _) h1 h2 h1' h2' hs
    simp only [crossingCoord, S.spherePoint_branchCoord] at this
    exact this

end ChainSystem

namespace WalkSteps.Movies

variable {k : Type*} {P : WalkSteps k} {b n : k → ℝ → EuclideanSpace ℝ (Fin 3)} {width : ℝ}
  (M : P.Movies b n width) {hinj : ∀ y s t, b y s = b y t → (s : Real.Angle) = t}
  {hoff : ∀ y y' t t' s s', |s| ≤ width → |s'| ≤ width →
    b y t + s • n y t = b y' t' + s' • n y' t' → s = s' ∧ b y t = b y' t'}
  {m A τ : ℝ} {hA : 0 < A} {hT : 0 ≤ τ}

/-- The shift of a branch of a step along the normal at time zero. -/
theorem movie_zero_eq (z : P.Step) (d : Bool) (t : ℝ) :
    (M.system hinj hoff m hA hT).movie (z, d) 0 t = b (P.label z.1 z.2) t +
      branchShift (P.sign z.1) (fun p => M.shift ⟨z.1, p⟩ / 2) (z.2, d) •
        n (P.label z.1 z.2) t := by
  rw [M.movie_zero]
  congr 2
  cases d <;> simp [branchShift, branchSign] <;> ring

/-- The shift of a branch in absolute value. -/
theorem abs_branchShift (z : P.Step) (d : Bool) :
    |branchShift (P.sign z.1) (fun p => M.shift ⟨z.1, p⟩ / 2) (z.2, d)| = M.shift z / 2 := by
  rcases P.sign_eq z.1 z.2 with h | h <;> cases d <;>
    simp [branchShift, branchSign, h, abs_of_pos (half_pos (M.shift_pos z))]

/-- **The signs of the crossings of two branches** add up to the linking number in the order of
their shifts. -/
theorem sum_branchCrossings_eq {W : Matrix k k ℤ}
    (hlink : ∀ y y' s s', |s| ≤ width → |s'| ≤ width → s ≠ s' →
      curveLinkingNumber (fun t => b y t + s • n y t) (fun t => b y' t + s' • n y' t) =
        orderedEntry W s s' y y')
    (hg : (M.system hinj hoff m hA hT).IsGeneric) (z z' : P.Step) (d d' : Bool) :
    ∑ x ∈ (hg.finite_branchCrossings (z, d) (z', d')).toFinset,
        crossingSign ((M.system hinj hoff m hA hT).movie (z, d))
          ((M.system hinj hoff m hA hT).movie (z', d')) x =
      orderedEntry W (branchShift (P.sign z.1) (fun p => M.shift ⟨z.1, p⟩ / 2) (z.2, d))
        (branchShift (P.sign z'.1) (fun p => M.shift ⟨z'.1, p⟩ / 2) (z'.2, d'))
        (P.label z.1 z.2) (P.label z'.1 z'.2) := by
  set S := M.system hinj hoff m hA hT with hS
  set s := branchShift (P.sign z.1) (fun p => M.shift ⟨z.1, p⟩ / 2) (z.2, d) with hs
  have hlt : ∀ (w : P.Step) (e : Bool),
      |branchShift (P.sign w.1) (fun p => M.shift ⟨w.1, p⟩ / 2) (w.2, e)| < width := fun w e => by
    rw [M.abs_branchShift]
    linarith [M.shift_pos w, M.shift_lt w]
  by_cases h : ((z, d) : P.Step × Bool) = (z', d')
  · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
    have hfz : ∀ t, S.movieField (z, d) 0 t =
        ((P.sign z.1 z.2 : ℝ) * M.shift z) • n (P.label z.1 z.2) t := fun t => by
      show M.field z (moveTime 0) t = _
      rw [moveTime_of_ge (by norm_num), M.field_zero]
    have hne : (P.sign z.1 z.2 : ℝ) * M.shift z ≠ 0 := mul_ne_zero (by
      rcases P.sign_eq z.1 z.2 with h | h <;> simp [h]) (M.shift_pos z).ne'
    have hsmall : ∀ᶠ δ in 𝓝[≠] (0 : ℝ), |s + δ * ((P.sign z.1 z.2 : ℝ) * M.shift z)| < width :=
      nhdsWithin_le_nhds ((Continuous.abs (by fun_prop)).continuousAt.eventually_lt
        continuousAt_const (by simpa using hlt z d))
    obtain ⟨δ, hδ, hδw, hδ0⟩ := ((S.eventually_sum_branchCrossings_self hg (z, d)).and
      (hsmall.and self_mem_nhdsWithin)).exists
    rw [hδ, show S.movie (z, d) 0 = fun t => b (P.label z.1 z.2) t + s • n (P.label z.1 z.2) t from
      funext fun t => M.movie_zero_eq z d t,
      show pushed (S.movie (z, d)) (S.movieField (z, d)) δ 0 = fun t => b (P.label z.1 z.2) t +
        (s + δ * ((P.sign z.1 z.2 : ℝ) * M.shift z)) • n (P.label z.1 z.2) t from funext fun t => by
          rw [pushed, hfz, show S.movie (z, d) 0 t = _ from M.movie_zero_eq z d t, smul_smul,
            add_smul, add_assoc],
      hlink _ _ _ _ (hlt z d).le hδw.le fun e => mul_ne_zero hδ0 hne (by linarith)]
    simp [orderedEntry]
  · refine (S.sum_branchCrossings hg (B := (z, d)) (B' := (z', d')) h).trans ?_
    rw [show S.movie (z, d) 0 = _ from
      funext fun t => M.movie_zero_eq z d t, show S.movie (z', d') 0 = _ from
      funext fun t => M.movie_zero_eq z' d' t]
    refine hlink _ _ _ _ (hlt z d).le (hlt z' d').le fun he => h ?_
    have habs := congrArg abs he
    rw [M.abs_branchShift, M.abs_branchShift] at habs
    obtain rfl : z = z' := M.shift_injective (by linarith)
    have h0 := M.shift_pos z
    rcases P.sign_eq z.1 z.2 with hz | hz <;> cases d <;> cases d' <;>
      simp [branchShift, branchSign, hz] at he ⊢ <;> linarith

variable {ι : Type*} {b n : Option ι → ℝ → EuclideanSpace ℝ (Fin 3)}
  {P : WalkSteps (Option ι)} (M : P.Movies b n width)
  {hinj : ∀ y s t, b y s = b y t → (s : Real.Angle) = t}
  {hoff : ∀ y y' t t' s s', |s| ≤ width → |s'| ≤ width →
    b y t + s • n y t = b y' t' + s' • n y' t' → s = s' ∧ b y t = b y' t'}
  (W : Matrix ι ι ℤ) {L : ∀ i, Fin (P.length i + 1) → ℤ}
  {lab : Fin P.count → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℤ}

/-- **The crossings of two chains by sheets** count the intersection form of their walks. -/
theorem sum_crossingIndex_sheet
    (hlink : ∀ y y' s s', |s| ≤ width → |s'| ≤ width → s ≠ s' →
      curveLinkingNumber (fun t => b y t + s • n y t) (fun t => b y' t + s' • n y' t) =
        orderedEntry (dummyExtend W) s s' y y')
    (hL : ∀ i p, L i p.succ = L i p.castSucc + P.sign i p)
    (hg : (M.system hinj hoff m hA hT).IsGeneric)
    (hlab : ∀ i (a : Fin (P.length i) × Bool) (c t : ℝ), |c| ≤ 3 / 4 →
      ∀ᶠ u in 𝓝 ((M.system hinj hoff m hA hT).branchPoint (⟨i, a.1⟩, a.2) c t),
        lab i u = branchLabel (L i) a)
    (i j : Fin P.count) (κ : ℤ) :
    (∑ z ∈ (M.system hinj hoff m hA hT).crossingIndex hg i j,
      if lab i ((M.system hinj hoff m hA hT).corePair z).1 -
          lab j ((M.system hinj hoff m hA hT).corePair z).2 = κ then
        depthSign * -((M.system hinj hoff m hA hT).branchSign z.1 *
          (M.system hinj hoff m hA hT).branchSign z.2.1 *
          crossingSign ((M.system hinj hoff m hA hT).movie z.1)
            ((M.system hinj hoff m hA hT).movie z.2.1) z.2.2)
      else 0) =
      depthSign * (∑ p, ∑ q, C (P.sign i p * P.sign j q) *
        T (min (L i p.castSucc) (L i p.succ) - min (L j q.castSucc) (L j q.succ)) *
          chainForm W (P.label i p) (P.label j q)).coeff κ := by
  set S := M.system hinj hoff m hA hT with hS
  rw [← sum_branch_pairs_sheet W (ε := fun p => M.shift ⟨i, p⟩ / 2)
    (ε' := fun q => M.shift ⟨j, q⟩ / 2) (P.sign_eq i) (hL i) (fun p => half_pos (M.shift_pos _))
    (P.sign_eq j) (hL j) (fun q => half_pos (M.shift_pos _)) fun p q h => by
      cases M.shift_injective (show M.shift ⟨i, p⟩ = M.shift ⟨j, q⟩ by linarith)
      rfl]
  refine (S.sum_crossingIndex hg i j _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  have hsheet : ∀ x ∈ (hg.finite_branchCrossings (⟨i, a.1⟩, a.2) (⟨j, a'.1⟩, a'.2)).toFinset,
      lab i (S.corePair ((⟨i, a.1⟩, a.2), (⟨j, a'.1⟩, a'.2), x)).1 -
        lab j (S.corePair ((⟨i, a.1⟩, a.2), (⟨j, a'.1⟩, a'.2), x)).2 =
      branchLabel (L i) a - branchLabel (L j) a' := fun x hx => by
    rw [Set.Finite.mem_toFinset] at hx
    have habs : |x.1| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hx.1.1.1], by linarith [hx.1.1.2]⟩
    exact congrArg₂ (· - ·) (hlab i a x.1 x.2.1 habs).self_of_nhds
      (hlab j a' x.1 x.2.2 habs).self_of_nhds
  rw [Finset.sum_congr rfl fun x hx => by rw [hsheet x hx]]
  by_cases hκ : branchLabel (L i) a - branchLabel (L j) a' = κ
  · simp only [hκ, if_true]
    have hsum := M.sum_branchCrossings_eq hlink hg ⟨i, a.1⟩ ⟨j, a'.1⟩ a.2 a'.2
    dsimp only at hsum
    rw [show ((a.1, a.2) : Fin (P.length i) × Bool) = a from rfl,
      show ((a'.1, a'.2) : Fin (P.length j) × Bool) = a' from rfl] at hsum
    rw [← hsum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [ChainSystem.branchSign, branchSign]
    ring_nf
    rfl
  · simp [hκ]

/-- **Sheet counts of push-offs.** For small nonzero fibre vectors the common points of a core with
the push-off are finitely many, all with a sign, and count on each sheet the intersection form of
the walks. -/
theorem eventually_sheet_count_pushoff
    (hlink : ∀ y y' s s', |s| ≤ width → |s'| ≤ width → s ≠ s' →
      curveLinkingNumber (fun t => b y t + s • n y t) (fun t => b y' t + s' • n y' t) =
        orderedEntry (dummyExtend W) s s' y y')
    (hL : ∀ i p, L i p.succ = L i p.castSucc + P.sign i p)
    (hg : (M.system hinj hoff m hA hT).IsGeneric) (hAm : A < m)
    (hlab : ∀ i (a : Fin (P.length i) × Bool) (c t : ℝ), |c| ≤ 3 / 4 →
      ∀ᶠ u in 𝓝 ((M.system hinj hoff m hA hT).branchPoint (⟨i, a.1⟩, a.2) c t),
        lab i u = branchLabel (L i) a)
    (i j : Fin P.count) :
    ∀ᶠ v in 𝓝[≠] (0 : EuclideanSpace ℝ (Fin 2)),
      {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ((M.system hinj hoff m hA hT).chain i).depthMap (q.1, 0) =
          ((M.system hinj hoff m hA hT).chain j).depthMap (q.2, v)}.Finite ∧
      (∀ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ((M.system hinj hoff m hA hT).chain i).depthMap (q.1, 0) =
          ((M.system hinj hoff m hA hT).chain j).depthMap (q.2, v) →
        Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
          (Manifold.Orientation.euclidean 4)
          (fun u => ((M.system hinj hoff m hA hT).chain i).depthMap (u, 0))
          (fun u => ((M.system hinj hoff m hA hT).chain j).depthMap (u, v)) q.1 q.2 ≠ 0) ∧
      ∀ κ : ℤ, (∑ᶠ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        if lab i q.1 - lab j q.2 = κ then
          Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
            (Manifold.Orientation.euclidean 4)
            (fun u => ((M.system hinj hoff m hA hT).chain i).depthMap (u, 0))
            (fun u => ((M.system hinj hoff m hA hT).chain j).depthMap (u, v)) q.1 q.2
        else 0) =
        depthSign * (∑ p, ∑ q, C (P.sign i p * P.sign j q) *
          T (min (L i p.castSucc) (L i p.succ) -
            min (L j q.castSucc) (L j q.succ)) *
          chainForm W (P.label i p) (P.label j q)).coeff κ := by
  classical
  set S := M.system hinj hoff m hA hT with hS
  have hev := S.eventually_pushoff_pairs hg (fun _ => hAm) i j
    (U := fun z => {q | lab i q.1 = lab i (S.corePair z).1 ∧ lab j q.2 = lab j (S.corePair z).2})
    fun z hz => by
      obtain ⟨hi, hj, hx⟩ := (S.mem_crossingIndex hg).1 hz
      obtain ⟨⟨⟨i', p⟩, d⟩, ⟨⟨j', p'⟩, d'⟩, x⟩ := z
      simp only at hi hj hx
      subst hi hj
      have habs : |x.1| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hx.1.1.1], by linarith [hx.1.1.2]⟩
      have h1 := hlab i' (p, d) x.1 x.2.1 habs
      have h2 := hlab j' (p', d') x.1 x.2.2 habs
      refine Filter.mem_of_superset (prod_mem_nhds h1 h2) fun q hq => ?_
      exact ⟨hq.1.trans h1.self_of_nhds.symm, hq.2.trans h2.self_of_nhds.symm⟩
  filter_upwards [hev] with v ⟨e, hinje, hsol, hsig⟩
  have hunit : ∀ z ∈ S.crossingIndex hg i j,
      depthSign * -(S.branchSign z.1 * S.branchSign z.2.1 *
        crossingSign (S.movie z.1) (S.movie z.2.1) z.2.2) ≠ 0 := fun z _ => by
    refine mul_ne_zero depthSign_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero ?_ ?_) ?_))
    · unfold ChainSystem.branchSign; split_ifs <;> simp
    · unfold ChainSystem.branchSign; split_ifs <;> simp
    · unfold crossingSign; split_ifs <;> simp
  refine ⟨((S.crossingIndex hg i j).image e).finite_toSet.subset fun q hq => ?_,
    fun q hq => ?_, fun κ => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := (hsol q).1 hq
    exact Finset.mem_image_of_mem e hz
  · obtain ⟨z, hz, rfl⟩ := (hsol q).1 hq
    rw [(hsig z hz).2]
    exact hunit z hz
  rw [finsum_eq_sum_of_support_subset (s := (S.crossingIndex hg i j).image e) _ fun q hq => ?_,
    Finset.sum_image hinje, ← M.sum_crossingIndex_sheet W hlink hL hg hlab i j κ]
  · refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨⟨h1, h2⟩, hs⟩ := hsig z hz
    rw [h1, h2, hs]
  · by_contra hn
    refine hq ?_
    show (if _ then _ else (0 : ℤ)) = 0
    split_ifs
    · exact Manifold.intersectionSign_of_ne fun h =>
        hn (Finset.mem_coe.2 (Finset.mem_image.2 ((hsol q).1 h)))
    · rfl

/-- **Sheet counts of the pairs of common points of two cores**, a sphere with itself at distinct
points in both orders: they are finitely many, all with a sign, and count on each sheet the
intersection form of the walks. -/
theorem sheet_count_core
    (hlink : ∀ y y' s s', |s| ≤ width → |s'| ≤ width → s ≠ s' →
      curveLinkingNumber (fun t => b y t + s • n y t) (fun t => b y' t + s' • n y' t) =
        orderedEntry (dummyExtend W) s s' y y')
    (hL : ∀ i p, L i p.succ = L i p.castSucc + P.sign i p)
    (hg : (M.system hinj hoff m hA hT).IsGeneric) (hAm : A < m)
    (hlab : ∀ i (a : Fin (P.length i) × Bool) (c t : ℝ), |c| ≤ 3 / 4 →
      ∀ᶠ u in 𝓝 ((M.system hinj hoff m hA hT).branchPoint (⟨i, a.1⟩, a.2) c t),
        lab i u = branchLabel (L i) a)
    (i j : Fin P.count) :
      {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (i ≠ j ∨ q.1 ≠ q.2) ∧ ((M.system hinj hoff m hA hT).chain i).depthMap (q.1, 0) =
          ((M.system hinj hoff m hA hT).chain j).depthMap (q.2, 0)}.Finite ∧
      (∀ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (i ≠ j ∨ q.1 ≠ q.2) → ((M.system hinj hoff m hA hT).chain i).depthMap (q.1, 0) =
          ((M.system hinj hoff m hA hT).chain j).depthMap (q.2, 0) →
        Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
          (Manifold.Orientation.euclidean 4)
          (fun u => ((M.system hinj hoff m hA hT).chain i).depthMap (u, 0))
          (fun u => ((M.system hinj hoff m hA hT).chain j).depthMap (u, 0)) q.1 q.2 ≠ 0) ∧
      ∀ κ : ℤ, (∑ᶠ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        if (i ≠ j ∨ q.1 ≠ q.2) ∧ lab i q.1 - lab j q.2 = κ then
          Manifold.intersectionSign (Manifold.sphereOrientation 2) (Manifold.sphereOrientation 2)
            (Manifold.Orientation.euclidean 4)
            (fun u => ((M.system hinj hoff m hA hT).chain i).depthMap (u, 0))
            (fun u => ((M.system hinj hoff m hA hT).chain j).depthMap (u, 0)) q.1 q.2
        else 0) =
        depthSign * (∑ p, ∑ q, C (P.sign i p * P.sign j q) *
          T (min (L i p.castSucc) (L i p.succ) -
            min (L j q.castSucc) (L j q.succ)) *
          chainForm W (P.label i p) (P.label j q)).coeff κ := by
  classical
  set S := M.system hinj hoff m hA hT with hS
  obtain ⟨hsol, hsig⟩ := S.core_pairs hg (fun _ => hAm) i j
  have hunit : ∀ z : S.Branch × S.Branch × ℝ × ℝ × ℝ,
      depthSign * -(S.branchSign z.1 * S.branchSign z.2.1 *
        crossingSign (S.movie z.1) (S.movie z.2.1) z.2.2) ≠ 0 := fun z => by
    refine mul_ne_zero depthSign_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero ?_ ?_) ?_))
    · unfold ChainSystem.branchSign; split_ifs <;> simp
    · unfold ChainSystem.branchSign; split_ifs <;> simp
    · unfold crossingSign; split_ifs <;> simp
  refine ⟨((S.crossingIndex hg i j).image S.corePair).finite_toSet.subset fun q hq => ?_,
    fun q hne hq => ?_, fun κ => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := (hsol q).1 hq
    exact Finset.mem_image_of_mem _ hz
  · obtain ⟨z, hz, rfl⟩ := (hsol q).1 ⟨hne, hq⟩
    rw [hsig z hz]
    exact hunit z
  rw [finsum_eq_sum_of_support_subset (s := (S.crossingIndex hg i j).image S.corePair) _
      fun q hq => ?_,
    Finset.sum_image (S.injOn_corePair hg i j),
    ← M.sum_crossingIndex_sheet W hlink hL hg hlab i j κ]
  · refine Finset.sum_congr rfl fun z hz => ?_
    rw [hsig z hz]
    exact if_congr (and_iff_right ((hsol _).2 ⟨z, hz, rfl⟩).1) rfl rfl
  · by_contra hn
    refine hq ?_
    show (if _ then _ else (0 : ℤ)) = 0
    split_ifs with h
    · exact Manifold.intersectionSign_of_ne fun he =>
        hn (Finset.mem_coe.2 (Finset.mem_image.2 ((hsol q).1 ⟨h.1, he⟩)))
    · rfl

end WalkSteps.Movies

end Knot.AlexanderOne.Chain
