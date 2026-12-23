import Canon.Lemmas.Cluster.Scattering.ConsistentFamily
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A consistent family for a form that allows no walls

On the real line a generic path is monotone, so it crosses the only rational hyperplane, the origin,
at most once. Therefore every series with constant term `1` is a consistent family, whatever the
matrix of the form is. When the matrix is `0` the fixed data violate the Injectivity Assumption, and
there are no walls.

## Main statements

* `Cluster.isConsistentFamily_line`: the consistent families on the line.
* `Cluster.isEmpty_wall_zero`: there are no walls for the form `0`.
-/

namespace Cluster

open Matrix Finset

/-- A function on the interval whose derivative does not vanish is injective, and its derivative has
the sign of the difference of the end values. -/
theorem injOn_and_sign_deriv_eq {u : ℝ → ℝ} (hu : Differentiable ℝ u)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv u t ≠ 0) : Set.InjOn u (Set.Icc 0 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, SignType.sign (deriv u t) = SignType.sign (u 1 - u 0) := by
  constructor
  · have key : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1, a < b → u a ≠ u b := by
      intro a ha b hb hab he
      obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hab hu.continuous.continuousOn he
      exact h c ⟨ha.1.trans hc.1.le, hc.2.le.trans hb.2⟩ hc0
    intro a ha b hb he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    exacts [key a ha b hb hlt he, key b hb a ha hlt he.symm]
  · intro t ht
    obtain ⟨c, hc, hcs⟩ := exists_deriv_eq_slope u zero_lt_one hu.continuous.continuousOn
      hu.differentiableOn
    rw [sub_zero, div_one] at hcs
    rw [← hcs]
    have hc' : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc (0 : ℝ) 1)
      (fun x _ => (hu x).hasDerivAt.hasDerivWithinAt) h with h1 | h1
    · rw [sign_neg (h1 t ht), sign_neg (h1 c hc')]
    · rw [sign_pos (h1 t ht), sign_pos (h1 c hc')]

/-- The only primitive normal on the line. -/
theorem eq_single_of_gcd_eq_one {n : ↥(Finset.univ : Finset (Fin 1)) →₀ ℕ}
    (hn : Finset.univ.gcd n = 1) : n = Finsupp.single ⟨0, Finset.mem_univ 0⟩ 1 := by
  refine Finsupp.ext fun i => ?_
  have hi : i = ⟨0, Finset.mem_univ 0⟩ := Subtype.ext (Subsingleton.elim _ _)
  have h : n i ∣ 1 := (Finset.dvd_gcd fun j _ => by
    rw [show j = i from Subtype.ext (Subsingleton.elim _ _)]).trans hn.dvd
  rw [hi] at h ⊢
  rw [Finsupp.single_eq_same, Nat.dvd_one.1 h]

/-- The normal of the line has the value of the coordinate. -/
theorem intPairing_wallNormal_line (x : Fin 1 → ℝ) :
    intPairing (wallNormal (Finsupp.single ⟨0, Finset.mem_univ 0⟩ 1 :
      ↥(Finset.univ : Finset (Fin 1)) →₀ ℕ)) x = x 0 := by
  have h := wallNormal_coe (Finsupp.single ⟨0, Finset.mem_univ 0⟩ 1 :
    ↥(Finset.univ : Finset (Fin 1)) →₀ ℕ) ⟨0, Finset.mem_univ 0⟩
  rw [Finsupp.single_eq_same] at h
  simp only [intPairing, dotProduct, Finset.univ_unique, Finset.sum_singleton, Function.comp_apply,
    Fin.default_eq_zero, h]
  simp

variable {k : Type*} [CommRing k]

/-- On the line every series with constant term `1`, the same at all points, is a consistent family:
a generic path meets the origin at most once. -/
theorem isConsistentFamily_line (B : Matrix (Fin 1) ↥(Finset.univ : Finset (Fin 1)) ℤ) (q : kˣ)
    {f : PowerSeries k} (hf : PowerSeries.constantCoeff f = 1) :
    IsConsistentFamily B q fun _ _ => f := by
  refine ⟨fun _ _ => hf, fun γ γ' hγ hγ' h0 h1 ν ts ts' n n' hts hts' m => ?_⟩
  have key : ∀ {γ : ℝ → Fin 1 → ℝ} {ts : List ℝ} {n : ℝ → ↥(Finset.univ : Finset (Fin 1)) →₀ ℕ},
      IsGenericPath γ → IsCrossingTimes γ ν.degree ts n →
      ts.map (crossingEvent (fun _ _ => f) γ n) =
        List.replicate (open Classical in if 1 ≤ ν.degree ∧ γ 0 0 * γ 1 0 < 0 then 1 else 0)
          (Finsupp.single ⟨0, Finset.mem_univ 0⟩ 1, f, SignType.sign (γ 1 0 - γ 0 0)) := by
    intro γ ts n hγ hts
    have hdiff : ∀ t, HasDerivAt (fun t => γ t 0) (deriv γ t 0) t := fun t =>
      hasDerivAt_pi.1 ((hγ.1.differentiable (by simp)) t).hasDerivAt 0
    obtain ⟨hinj, hsign⟩ := injOn_and_sign_deriv_eq (u := fun t => γ t 0)
      (fun t => (hdiff t).differentiableAt) fun t ht => by
        rw [(hdiff t).deriv]
        exact fun h => hγ.2.1 t ht (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    have hzero : ∀ t ∈ ts, t ∈ Set.Ioo (0 : ℝ) 1 ∧ γ t 0 = 0 ∧
        n t = Finsupp.single ⟨0, Finset.mem_univ 0⟩ 1 := fun t ht => by
      obtain ⟨h2, h3, -, h4⟩ := hts.2.1 t ht
      have h5 := eq_single_of_gcd_eq_one h3
      exact ⟨h2, by rw [h5, intPairing_wallNormal_line] at h4; exact h4, h5⟩
    refine List.eq_replicate_iff.2 ⟨?_, fun e he => ?_⟩
    · rw [List.length_map]
      rcases ts with - | ⟨t, ts⟩
      · -- without a crossing the end points lie on the same side
        rw [if_neg]
        · rfl
        rintro ⟨hν, hlt⟩
        obtain ⟨t, ht, ht0⟩ : ∃ t ∈ Set.Icc (0 : ℝ) 1, γ t 0 = 0 := by
          have hcont : ContinuousOn (fun t => γ t 0) (Set.uIcc (0 : ℝ) 1) := fun t _ =>
            (hdiff t).continuousAt.continuousWithinAt
          have h2 := intermediate_value_uIcc hcont
          rw [Set.uIcc_of_le zero_le_one] at h2
          refine h2 ?_
          rcases mul_neg_iff.1 hlt with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · exact Set.mem_uIcc.2 (Or.inr ⟨h4.le, h3.le⟩)
          · exact Set.mem_uIcc.2 (Or.inl ⟨h3.le, h4.le⟩)
        have h5 := (hts.2.2 t ht (Finsupp.single ⟨0, Finset.mem_univ 0⟩ 1)
          (Finsupp.single_ne_zero.2 one_ne_zero) (by simpa using hν)
          (by rw [intPairing_wallNormal_line]; exact ht0)).1
        exact absurd h5 List.not_mem_nil
      · obtain ⟨ht, ht0, hn⟩ := hzero t List.mem_cons_self
        have hν := (hts.2.1 t List.mem_cons_self).2.2.1
        rw [hn] at hν
        rcases ts with - | ⟨t', ts⟩
        · refine (if_pos ⟨by simpa using hν, ?_⟩).symm
          -- the values at the end points have different signs
          have hmono := ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one
            (fun t _ => (hdiff t).continuousAt.continuousWithinAt) hinj
          have hm0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
          have hm1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
          have hmt : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
          rcases hmono with hmono | hmono
          · have h2 : γ 0 0 < γ t 0 := hmono hm0 hmt ht.1
            have h3 : γ t 0 < γ 1 0 := hmono hmt hm1 ht.2
            rw [ht0] at h2 h3
            exact mul_neg_of_neg_of_pos h2 h3
          · have h2 : γ t 0 < γ 0 0 := hmono hm0 hmt ht.1
            have h3 : γ 1 0 < γ t 0 := hmono hmt hm1 ht.2
            rw [ht0] at h2 h3
            exact mul_neg_of_pos_of_neg h2 h3
        · obtain ⟨ht', ht0', -⟩ := hzero t' (List.mem_cons_of_mem _ List.mem_cons_self)
          have hlt : t < t' := (List.pairwise_cons.1 hts.1).1 t' List.mem_cons_self
          exact absurd (hinj ⟨ht.1.le, ht.2.le⟩ ⟨ht'.1.le, ht'.2.le⟩ (ht0.trans ht0'.symm)) hlt.ne
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      obtain ⟨hIoo, -, hn⟩ := hzero t ht
      rw [crossingEvent, hn, intPairing_wallNormal_line, ← hsign t ⟨hIoo.1.le, hIoo.2.le⟩,
        (hdiff t).deriv]
  rw [key hγ hts, key hγ' hts', h0, h1]

/-- For the form `0` there are no walls. -/
theorem isEmpty_wall_zero :
    IsEmpty (Wall (0 : Matrix (Fin 1) ↥(Finset.univ : Finset (Fin 1)) ℤ) k) :=
  ⟨fun W => by
    have h := W.injective (a₁ := 0) (a₂ := 1) (by simp)
    exact zero_ne_one (congrFun h ⟨0, Finset.mem_univ 0⟩)⟩

end Cluster
