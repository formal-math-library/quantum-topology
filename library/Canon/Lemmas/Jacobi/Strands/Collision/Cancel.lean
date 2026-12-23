/-
Collapsed limit configurations cancel.
-/
import Canon.Lemmas.Jacobi.Strands.Collision.Limit
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Collapsed limit configurations cancel

Integrated against a bounded function of the parameter that vanishes where the lines are not
separated, the limit of the integrand for feet that move together is the integrand of their limit.

## Main results

* `Jacobi.Strands.integral_limitIntegrand`
-/

open MeasureTheory Filter Set Module
open scoped Topology

noncomputable section

namespace Jacobi.Strands

variable {t s n : ℕ} {p r v : Feet n} {col : Fin s → Fin n} {root : Fin s}
  {D : Diagram (Fin t) (Fin s)} {Z : Finset (HalfEdge (Fin t) (Fin s))} {a : Fin t} {j k : Fin 3}

/-- The exchange commutes with the pairing. -/
theorem reflectPerm_pair (h : HalfEdge (Fin t) (Fin s)) :
    reflectPerm D a j k (D.pair h) = D.pair (reflectPerm D a j k h) := by
  have key : ∀ g, (reflectPerm D a j k) (D.pair (tailOf D g)) =
      D.pair (reflectPerm D a j k (tailOf D g)) := by
    intro g
    by_cases hj : tailOf D g = tailOf D (Sum.inl (a, j))
    · rw [hj, reflectPerm_head.1, reflectPerm_tail.1]
    · by_cases hk : tailOf D g = tailOf D (Sum.inl (a, k))
      · rw [hk, reflectPerm_head.2, reflectPerm_tail.2]
      · obtain ⟨e1, e2⟩ := tailOf_tail D (tailOf_mem_edgeTails D g)
        rw [reflectPerm_of_ne (h := tailOf D g) (by rwa [e1]) (by rwa [e1]),
          reflectPerm_of_ne (h := D.pair (tailOf D g)) (by rwa [e2]) (by rwa [e2])]
  rcases eq_or_eq_pair_tailOf (D := D) h with e | e
  · rw [e, key]
  · rw [e, D.pair_pair, key, D.pair_pair]

/-- The signs of the tails multiply to one. -/
theorem prod_edgeTails_reflectSign (T : TwoCollapsed D Z a j k) :
    ∏ h ∈ D.edgeTails, reflectSign D a j k h = 1 := by
  classical
  have hs : ∀ h ∈ D.edgeTails, tailOf D h = h := fun h hh => (tailOf_tail D hh).1
  rw [Finset.prod_eq_mul (tailOf D (Sum.inl (a, j))) (tailOf D (Sum.inl (a, k))) T.tailOf_ne]
  · simp only [reflectSign, (tailOf_tail D (tailOf_mem_edgeTails D _)).1, true_or, or_true, if_true]
    rw [neg_mul_neg, mul_mul_mul_comm, tailSign_mul_self, tailSign_mul_self, one_mul]
  · intro h hh hne
    rw [reflectSign, if_neg]
    rw [hs h hh]
    exact not_or.2 hne
  all_goals intro hn; exact absurd (tailOf_mem_edgeTails D _) hn

variable (p r v col root D) in
/-- The slopes of a pattern at which legs of one line at one height stay so. -/
def rigidPattern (Z : Finset (HalfEdge (Fin t) (Fin s))) : Set (Coord t s) :=
  {u | ((system p v col root D).matrix u).det ≠ 0 ∧ pattern p v col root D u = Z ∧
    ∀ l l', col l = col l' → l < l' → heightGap root l l' ((system p v col root D).solve u) = 0 →
      ∀ x ∈ collapsed v col root D Z, (heightGap root l l').linear x = 0}

/-- **The exchange reverses the limit on a rigid pattern.** -/
theorem limitIntegrand_exchange (T : TwoCollapsed D Z a j k)
    (hdim : finrank ℝ (collapsed v col root D Z) + Z.card =
      Fintype.card (HalfEdge (Fin t) (Fin s)))
    {u : Coord t s} (hu : u ∈ rigidPattern p v col root D Z) :
    (u ∘ reflectPerm D a j k) ∈ rigidPattern p v col root D Z ∧
      (system p v col root D).solve (u ∘ reflectPerm D a j k) = (system p v col root D).solve u ∧
      limitIntegrand p r v col root D (u ∘ reflectPerm D a j k) =
        -limitIntegrand p r v col root D u := by
  classical
  obtain ⟨hd, hpat, hrig⟩ := hu
  set S := system p v col root D with hS
  set E := reflectionExchange T p r v col root with hE
  set u' := u ∘ reflectPerm D a j k with hu'
  have hV := collapsed_system (v := v) (col := col) (root := root) p T.closed
  have hd' : (S.matrix u').det ≠ 0 := E.det_ne_zero hd hV hdim
  have hzero : ∀ h ∈ Z, S.num h (S.solve u) = 0 ∧ S.den h (S.solve u) = 0 := by
    intro h hh
    have hh' : h ∈ pattern p v col root D u := hpat ▸ hh
    refine ⟨?_, mem_pattern.1 hh'⟩
    rw [(S.mulVec_eq_target_iff u _).1 (S.mulVec_solve hd) h, mem_pattern.1 hh', mul_zero]
  have hsolve : S.solve u' = S.solve u := E.solve_eq hd hd' hzero
  have hpat' : pattern p v col root D u' = Z := by
    ext h
    rw [mem_pattern, ← hS, hsolve, ← mem_pattern, hpat]
  refine ⟨⟨hd', hpat', fun l l' hc hl h0 => hrig l l' hc hl (hsolve ▸ h0)⟩, hsolve, ?_⟩
  -- the leading signs of the exchanged slopes
  have hden : ∀ h, (leadDenSign p r v col root D u' h : ℝ) =
      reflectSign D a j k h * (leadDenSign p r v col root D u (reflectPerm D a j k h) : ℝ) := by
    intro h
    by_cases hh : h ∈ Z
    · obtain ⟨c, hc1, hc2⟩ :=
        ((S.eventually_sign_shift (feetRate r col root D) 0 (S.den h) 0 u').and
          (S.eventually_sign_shift (feetRate r col root D) 0
            (S.den (reflectPerm D a j k h)) 0 u)).exists
      simp only [mul_zero, add_zero] at hc1 hc2
      have e : S.den h ((S.shift (feetRate r col root D) 0 c).solve u') =
          reflectSign D a j k h * S.den (reflectPerm D a j k h)
            ((S.shift (feetRate r col root D) 0 c).solve u) := by
        refine (E.apply_solve_shift hd hV hdim (S.den h) (fun x hx => (hV x hx h hh).2) c).trans ?_
        have hm := E.shift_den_map h hh
        simp only [Pi.zero_apply, mul_zero, add_zero] at hm
        rw [SlopeSystem.affine_add_smul, E.den_map h hh, hm, mul_zero, add_zero]
        rfl
      rw [leadDenSign, leadDenSign, ← hS, ← hc1, ← hc2, e, sign_mul, coe_sign_eq]
      rcases mul_self_eq_one_iff.1 (reflectSign_mul_self (D := D) (a := a) (j := j) (k := k) h) with
        h1 | h1 <;>
        simp [h1, coe_sign_eq]
    · have hperm : reflectPerm D a j k h = h := E.perm_of_not_mem h hh
      have hne : S.den h (S.solve u) ≠ 0 := fun e => hh (hpat ▸ mem_pattern.2 e)
      have hs : reflectSign D a j k h = 1 := by
        rw [reflectSign, if_neg]
        intro hor
        refine hh ?_
        rcases hor with e | e <;> rcases (tailOf_eq_iff _ _).1 e with e | e <;> subst e
        exacts [T.mem_left, T.closed _ T.mem_left, T.mem_right, T.closed _ T.mem_right]
      rw [hs, one_mul, hperm]
      congr 1
      rw [leadDenSign, leadDenSign, ← hS, SlopeSystem.solveSign, SlopeSystem.solveSign, hsolve,
        leadSign_of_ne_zero hne, leadSign_of_ne_zero hne]
  have hgap : ∀ l l', col l = col l' → l < l' →
      gapSign p r v col root D u' l l' = gapSign p r v col root D u l l' := by
    intro l l' hc hl
    by_cases h0 : heightGap (t := t) root l l' (S.solve u) = 0
    · obtain ⟨c, hc1, hc2⟩ :=
        ((S.eventually_sign_shift (feetRate r col root D) 0 (heightGap root l l') 0 u').and
          (S.eventually_sign_shift (feetRate r col root D) 0 (heightGap root l l') 0 u)).exists
      simp only [mul_zero, add_zero] at hc1 hc2
      rw [gapSign, gapSign, ← hS, ← hc1, ← hc2]
      congr 1
      refine (E.apply_solve_shift hd hV hdim _ (hrig l l' hc hl h0) c).trans ?_
      rw [SlopeSystem.affine_add_smul]
      by_cases h1 : l = root <;> by_cases h2 : l' = root <;>
        simp [heightGap, height, coordinate, h1, h2, hS, hE, reflectionExchange, reflectMap,
          reflectRate, AffineMap.pi_apply]
    · rw [gapSign, gapSign, ← hS, SlopeSystem.solveSign, SlopeSystem.solveSign, hsolve,
        leadSign_of_ne_zero h0, leadSign_of_ne_zero h0]
  have hdet : Real.sign (S.matrix u').det = -Real.sign (S.matrix u).det := by
    have := E.det_mul hd hV hdim
    change (S.matrix u').det * LinearMap.det (reflectMap p v col root D a j k).linear =
      (∏ h ∈ Z, reflectSign D a j k h) * ((Equiv.Perm.sign (reflectPerm D a j k) : ℤ) : ℝ) *
        (S.matrix u).det at this
    rw [det_reflectMap p v col root D T.loopFree, reflectionExchange_prod T, one_mul] at this
    rw [← this, mul_neg_one, Real.sign_neg, neg_neg]
  have hiff : ((∀ h, leadDenSign p r v col root D u' h ≠ 0) ∧
      ∀ l l', col l = col l' → l < l' → gapSign p r v col root D u' l l' = 1) ↔
      ((∀ h, leadDenSign p r v col root D u h ≠ 0) ∧
      ∀ l l', col l = col l' → l < l' → gapSign p r v col root D u l l' = 1) := by
    have hne : ∀ h, leadDenSign p r v col root D u' h ≠ 0 ↔
        leadDenSign p r v col root D u (reflectPerm D a j k h) ≠ 0 := by
      intro h
      have e := hden h
      have h1 : reflectSign D a j k h ≠ 0 := left_ne_zero_of_mul_eq_one (reflectSign_mul_self h)
      constructor
      · intro h2 h0
        rw [h0] at e
        simp only [SignType.coe_zero, mul_zero] at e
        revert h2 e
        cases leadDenSign p r v col root D u' h <;> simp
      · intro h2 h0
        rw [h0] at e
        simp only [SignType.coe_zero] at e
        revert h2 e
        cases leadDenSign p r v col root D u (reflectPerm D a j k h) <;> simp [h1, Ne.symm h1]
    refine and_congr ?_ (forall₂_congr fun l l' => forall₂_congr fun hc hl => by rw [hgap l l' hc hl])
    simp only [hne]
    exact ⟨fun h g => by simpa [reflectPerm_reflectPerm] using h (reflectPerm D a j k g),
      fun h g => h _⟩
  rw [limitIntegrand, limitIntegrand, ← hS]
  simp only [ne_eq, hd', not_false_eq_true, true_and, hd]
  by_cases hc : (∀ h, leadDenSign p r v col root D u h ≠ 0) ∧
      ∀ l l', col l = col l' → l < l' → gapSign p r v col root D u l l' = 1
  · rw [if_pos (hiff.2 hc), if_pos hc, hdet, neg_mul]
    congr 2
    · rw [Finset.prod_congr rfl fun h _ => hden h, Finset.prod_mul_distrib,
        prod_edgeTails_reflectSign T, one_mul]
      congr 1
      · exact Finset.prod_nbij' (reflectPerm D a j k) (reflectPerm D a j k)
          (fun h hh => (reflectPerm_mem_edgeTails h).2 hh)
          (fun h hh => (reflectPerm_mem_edgeTails h).2 hh)
          (fun h _ => reflectPerm_reflectPerm h) (fun h _ => reflectPerm_reflectPerm h)
          (fun h _ => rfl)
      · refine Finset.prod_nbij' (reflectPerm D a j k) (reflectPerm D a j k)
          (fun h hh => (reflectPerm_mem_edgeTails h).2 hh)
          (fun h hh => (reflectPerm_mem_edgeTails h).2 hh)
          (fun h _ => reflectPerm_reflectPerm h) (fun h _ => reflectPerm_reflectPerm h)
          (fun h _ => ?_)
        simp only [hu', Function.comp_apply, reflectPerm_pair]
  · rw [if_neg (fun e => hc (hiff.1 e)), if_neg hc, neg_zero]

variable (p r v col root D) in
/-- The rigid slopes of one pattern form a measurable set. -/
theorem measurableSet_rigidPattern (Z : Finset (HalfEdge (Fin t) (Fin s))) :
    MeasurableSet (rigidPattern p v col root D Z) := by
  classical
  set S := system p v col root D
  have hm : ∀ f : Coord t s →ᵃ[ℝ] ℝ, Measurable fun u => f (S.solve u) := fun f =>
    (SlopeSystem.continuous_affine f).measurable.comp S.measurable_solve
  have e : {u | pattern p v col root D u = Z} =
      ⋂ h, {u : Coord t s | S.den h (S.solve u) = 0 ↔ h ∈ Z} := by
    ext u
    simp [Finset.ext_iff, mem_pattern, S]
  refine S.isOpen_nonsingular.measurableSet.inter (MeasurableSet.inter ?_ ?_)
  · change MeasurableSet {u | pattern p v col root D u = Z}
    rw [e]
    refine MeasurableSet.iInter fun h => ?_
    by_cases hh : h ∈ Z
    · simp only [hh, iff_true]
      exact hm (S.den h) (measurableSet_singleton 0)
    · simp only [hh, iff_false]
      exact (hm (S.den h) (measurableSet_singleton 0)).compl
  · set P : Fin s → Fin s → Prop := fun l l' => ∀ x ∈ collapsed v col root D Z,
      (heightGap root l l').linear x = 0
    have e' : {u : Coord t s | ∀ l l', col l = col l' → l < l' →
        heightGap root l l' (S.solve u) = 0 → P l l'} =
        ⋂ q : Fin s × Fin s, {u | col q.1 = col q.2 → q.1 < q.2 →
          heightGap root q.1 q.2 (S.solve u) = 0 → P q.1 q.2} := by
      ext u
      simp
    change MeasurableSet {u : Coord t s | _}
    rw [e']
    refine MeasurableSet.iInter fun q => ?_
    by_cases h : col q.1 = col q.2 ∧ q.1 < q.2 ∧ ¬P q.1 q.2
    · convert (hm (heightGap root q.1 q.2) (measurableSet_singleton 0)).compl using 1
      ext u
      simp [h.1, h.2.1, h.2.2]
    · convert MeasurableSet.univ
      refine eq_univ_of_forall fun u a b d => ?_
      by_contra hP
      exact h ⟨a, b, hP⟩

/-- A rigid collapsed pattern gives nothing where the lines are separated. -/
theorem integral_rigidPattern (hD : D.IsLoopFree) (hconn : ∀ a b, D.Linked a b) (ψ : ℝ → ℝ)
    (hsep : ∀ c, ψ c ≠ 0 → Separated p v c) (hne : Z.Nonempty) :
    ∫ u, (rigidPattern p v col root D Z).indicator (fun u => limitIntegrand p r v col root D u *
      ψ ((system p v col root D).solve u (Sum.inr root))) u = 0 := by
  classical
  set S := system p v col root D
  set G := rigidPattern p v col root D Z
  set F := fun u => limitIntegrand p r v col root D u * ψ (S.solve u (Sum.inr root)) with hF
  by_cases hex : ∀ u ∈ G, F u = 0
  · have : ∀ u, G.indicator F u = 0 := fun u => by
      rw [indicator_apply]
      split_ifs with h
      · exact hex u h
      · rfl
    simp [this]
  push Not at hex
  obtain ⟨u₁, hu₁, hFu⟩ := hex
  obtain ⟨hd₁, hp₁, -⟩ := id hu₁
  have hZ : ∀ h ∈ Z, D.pair h ∈ Z := fun h hh => hp₁ ▸ pair_mem_pattern (hp₁.symm ▸ hh)
  have hle : finrank ℝ (collapsed v col root D Z) + Z.card ≤ _ :=
    S.finrank_add_card_le Z hd₁ _ (collapsed_system p hZ)
  by_cases hdim : finrank ℝ (collapsed v col root D Z) + Z.card =
      Fintype.card (HalfEdge (Fin t) (Fin s))
  swap
  · refine integral_eq_zero_of_ae (?_ : G.indicator F =ᵐ[volume] 0)
    have h0 : volume G = 0 := measure_mono_null
      (t := {u | (S.matrix u).det ≠ 0 ∧ pattern p v col root D u = Z})
      (fun u hu => ⟨hu.1, hu.2.1⟩)
      (volume_pattern_unbalanced p v col root D Z (lt_of_le_of_ne hle hdim))
    filter_upwards [compl_mem_ae_iff.2 h0] with u hu
    exact indicator_of_notMem hu _
  have huniv : Z ≠ Finset.univ := fun e => by
    obtain ⟨x, hx, hx1⟩ := exists_parameter_of_separated (D := D) hd₁
      (hsep _ (right_ne_zero_of_mul hFu))
    rw [hp₁] at hx
    have h0 : finrank ℝ (collapsed v col root D Z) = 0 := by
      rw [e, Finset.card_univ] at hdim
      rw [e]
      omega
    rw [Submodule.finrank_eq_zero.1 h0] at hx
    rw [Submodule.mem_bot] at hx
    simp [hx] at hx1
  obtain ⟨a, i, hi, hjk⟩ := exists_two_of_balanced hD hZ hconn huniv hne hd₁ hdim
  have T : TwoCollapsed D Z a (i + 1) (i + 2) :=
    { loopFree := hD
      closed := hZ
      ne := (by decide : ∀ i : Fin 3, i + 1 ≠ i + 2) i
      mem_left := hjk _ ((by decide : ∀ i : Fin 3, i + 1 ≠ i) i)
      mem_right := hjk _ ((by decide : ∀ i : Fin 3, i + 2 ≠ i) i)
      not_mem := fun m h1 h2 => by
        have : m = i := by omega
        exact this ▸ hi }
  set π := reflectPerm D a (i + 1) (i + 2)
  have hanti : ∀ u, G.indicator F (u ∘ π) = -G.indicator F u := by
    intro u
    by_cases hu : u ∈ G
    · obtain ⟨hm, hs, hl⟩ := limitIntegrand_exchange (r := r) T hdim hu
      rw [indicator_of_mem hm, indicator_of_mem hu]
      simp only [hF, S] at hl ⊢
      rw [hl, hs, neg_mul]
    · rw [indicator_of_notMem hu, indicator_of_notMem, neg_zero]
      intro hm
      have := (limitIntegrand_exchange (r := r) T hdim hm).1
      rw [reflectionExchange_perm_perm] at this
      exact hu this
  set e := MeasurableEquiv.piCongrLeft (fun _ : HalfEdge (Fin t) (Fin s) => ℝ) π.symm
  have he : ∀ u : Coord t s, e u = u ∘ π := fun u => funext fun h => by
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : HalfEdge (Fin t) (Fin s) => ℝ)
      π.symm u (π h)
    simpa using this
  have h := (volume_measurePreserving_piCongrLeft (fun _ : HalfEdge (Fin t) (Fin s) => ℝ)
    π.symm).integral_comp' (G.indicator F)
  change ∫ u, G.indicator F (e u) = _ at h
  simp only [he] at h
  simp only [hanti, integral_neg] at h
  linarith

/-- **Collapsed configurations give nothing.**  Integrated against a bounded function of the
parameter supported where the lines are separated, the limit of the integrand for feet moved
together is the integrand of the limiting feet. -/
theorem integral_limitIntegrand (hD : D.IsLoopFree) (hconn : ∀ a b, D.Linked a b) (ψ : ℝ → ℝ)
    (hψ : Measurable ψ) {C : ℝ} (hb : ∀ c, |ψ c| ≤ C)
    (hsep : ∀ c, ψ c ≠ 0 → Separated p v c) :
    ∫ u, limitIntegrand p r v col root D u * ψ ((system p v col root D).solve u (Sum.inr root)) =
      ∫ u, slopeIntegrand p v col root D u *
        ψ ((system p v col root D).solve u (Sum.inr root)) := by
  classical
  set S := system p v col root D
  set F := fun u => limitIntegrand p r v col root D u * ψ (S.solve u (Sum.inr root)) with hFdef
  set M := fun u => slopeIntegrand p v col root D u * ψ (S.solve u (Sum.inr root)) with hMdef
  have hψm : AEStronglyMeasurable (fun u => ψ (S.solve u (Sum.inr root))) :=
    (hψ.comp ((measurable_pi_apply _).comp S.measurable_solve)).aestronglyMeasurable
  have hFi : Integrable F :=
    (integrable_limitIntegrand p r v col root D).mul_bdd (c := C) hψm (ae_of_all _ fun u => hb _)
  have hMi : Integrable M :=
    ((integrable_prod_hemisphereDensity D.pair_pair
      (Invariance.isEdgeDirection_edgeTails D)).mono'
      (measurable_slopeIntegrand p v col root D).aestronglyMeasurable
      (ae_of_all _ fun u => abs_slopeIntegrand_le p v col root D u)).mul_bdd (c := C) hψm
      (ae_of_all _ fun u => hb _)
  set Zs := (Finset.univ : Finset (Finset (HalfEdge (Fin t) (Fin s)))).filter Finset.Nonempty
  have htie : ∀ᵐ u, (S.matrix u).det ≠ 0 → ∀ l l', col l = col l' → l < l' →
      heightGap root l l' (S.solve u) = 0 →
        ∀ x ∈ collapsed v col root D (pattern p v col root D u),
          (heightGap root l l').linear x = 0 := by
    have : ∀ q : Finset (HalfEdge (Fin t) (Fin s)) × Fin s × Fin s, ∀ᵐ u,
        (S.matrix u).det ≠ 0 → pattern p v col root D u = q.1 →
          heightGap root q.2.1 q.2.2 (S.solve u) = 0 →
            ∀ x ∈ collapsed v col root D q.1, (heightGap root q.2.1 q.2.2).linear x = 0 := by
      intro q
      by_cases hk : ∀ x ∈ collapsed v col root D q.1, (heightGap root q.2.1 q.2.2).linear x = 0
      · exact ae_of_all _ fun _ _ _ _ => hk
      push Not at hk
      rw [ae_iff]
      refine measure_mono_null (fun u hu => ?_)
        (volume_pattern p v col root D q.1 (heightGap root q.2.1 q.2.2) 0 hk)
      simp only [mem_ofPred_eq, Classical.not_imp] at hu
      exact ⟨hu.1, hu.2.1, hu.2.2.1⟩
    filter_upwards [ae_all_iff.2 this] with u hu hd l l' _ _ h0
    exact hu (pattern p v col root D u, l, l') hd rfl h0
  have hdecomp : (fun u => F u - M u) =ᵐ[volume]
      fun u => ∑ Z ∈ Zs, (rigidPattern p v col root D Z).indicator F u := by
    filter_upwards [htie] with u hu
    by_cases hd : (S.matrix u).det = 0
    · have h1 : F u = 0 := by simp [hFdef, limitIntegrand, hd, S]
      have h2 : M u = 0 := by
        simp [hMdef, slopeIntegrand, admissibleSlopes, hd, S]
      rw [h1, h2, sub_zero, eq_comm]
      refine Finset.sum_eq_zero fun Z _ => indicator_of_notMem (fun hm => hm.1 hd) _
    have hrig : u ∈ rigidPattern p v col root D (pattern p v col root D u) := ⟨hd, rfl, hu hd⟩
    rcases (pattern p v col root D u).eq_empty_or_nonempty with hp | hp
    · have hzero : ∑ Z ∈ Zs, (rigidPattern p v col root D Z).indicator F u = 0 :=
        Finset.sum_eq_zero fun Z hZ => indicator_of_notMem (fun hm => by
          simp only [Zs, Finset.mem_filter] at hZ
          exact hZ.2.ne_empty (hm.2.1.symm.trans hp)) _
      have hgap : ∀ l l', col l = col l' → l < l' →
          heightGap (t := t) root l l' (S.solve u) ≠ 0 := by
        intro l l' hc hl h0
        have hx : ∀ x : Coord t s, x ∈ collapsed v col root D (∅ : Finset _) := fun x h hh =>
          absurd hh (Finset.notMem_empty h)
        have key := hu hd l l' hc hl h0
        rw [hp] at key
        by_cases h1 : l' = root
        · have := key _ (hx (Pi.single (Sum.inr l) 1))
          have h2 : l ≠ root := fun e => hl.ne (e.trans h1.symm)
          simp [heightGap, height, coordinate, h1, h2] at this
        · have := key _ (hx (Pi.single (Sum.inr l') 1))
          by_cases h2 : l = root <;>
            simp [heightGap, height, coordinate, h1, h2, hl.ne] at this
      have hden : ∀ h, S.den h (S.solve u) ≠ 0 := fun h e => by
        have := mem_pattern.2 e
        rw [hp] at this
        exact Finset.notMem_empty h this
      rw [hzero, sub_eq_zero, hFdef, hMdef]
      refine congrArg (· * _) ?_
      have hsgn : ∀ h, leadDenSign p r v col root D u h = SignType.sign (S.den h (S.solve u)) :=
        fun h => leadSign_of_ne_zero (hden h) _
      rw [limitIntegrand, slopeIntegrand, indicator_apply]
      refine if_congr ?_ ?_ rfl
      · simp only [hsgn, admissibleSlopes, admissible, mem_ofPred_eq, SlopeSystem.Regular,
          mem_univ, true_and, ne_eq, sign_eq_zero_iff]
        refine and_congr_right fun _ => and_congr_right fun _ =>
          forall₂_congr fun l l' => forall₂_congr fun hc hl => ?_
        rw [gapSign, SlopeSystem.solveSign, leadSign_of_ne_zero (hgap l l' hc hl), sign_eq_one_iff]
        simp [heightGap, S]
      · simp only [weightDensity, hsgn, coe_sign_eq]
        rfl
    · have hM : M u = 0 := by
        obtain ⟨h, hh⟩ := hp
        refine mul_eq_zero_of_left (indicator_of_notMem (fun hm => ?_) _) _
        exact hm.2.1 h (mem_pattern.1 hh)
      rw [hM, sub_zero, Finset.sum_eq_single (pattern p v col root D u)]
      · exact (indicator_of_mem hrig F).symm
      · intro Z _ hne
        exact indicator_of_notMem (fun hm => hne hm.2.1.symm) _
      · intro hn
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩) hn
  rw [← sub_eq_zero, ← integral_sub hFi hMi, integral_congr_ae hdecomp,
    integral_finsetSum _ fun Z _ => hFi.indicator (measurableSet_rigidPattern p v col root D Z)]
  exact Finset.sum_eq_zero fun Z hZ =>
    integral_rigidPattern hD hconn ψ hsep (Finset.mem_filter.1 hZ).2

end Jacobi.Strands

end
