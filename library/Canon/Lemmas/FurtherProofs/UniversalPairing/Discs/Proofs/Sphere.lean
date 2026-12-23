/-
Discs with one rim make up a sphere of the union.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.Family
import Canon.Lemmas.FurtherProofs.UniversalPairing.Discs.Irreducible

/-!
# The sphere of two discs

Thick discs over one annulus, in two manifolds bounded by the same surface, make up a sphere with a
bicollar in the union of the manifolds.

## Main results

* `UniversalPairing.isSphereFamily_union`
-/

open Set Metric Function Topology Manifold BordismB TopManifold KneserMilnor
open scoped Manifold ContDiff

noncomputable section

namespace UniversalPairing

/-- The unit sphere of space. -/
private abbrev S2 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

private theorem sq_add_sq (v : S2) : v.1 0 ^ 2 + ‖lastTwo v.1‖ ^ 2 = 1 := by
  rw [← norm_sq_eq_add, mem_sphere_zero_iff_norm.1 v.2, one_pow]

/-- The projection of the sphere to the disc. -/
private def toDisc (v : S2) : Disc :=
  ⟨lastTwo v.1, mem_closedBall_zero_iff.2 ((sq_le_one_iff₀ (norm_nonneg _)).1
    (by nlinarith [sq_add_sq v, sq_nonneg (v.1 0)]))⟩

private theorem norm_toDisc_eq_one_iff (v : S2) : ‖(toDisc v : ℂ)‖ = 1 ↔ v.1 0 = 0 := by
  have h : v.1 0 ^ 2 + ‖(toDisc v : ℂ)‖ ^ 2 = 1 := sq_add_sq v
  rw [← pow_eq_zero_iff two_ne_zero, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
  constructor <;> intro h' <;> linarith

private theorem continuous_toDisc : Continuous toDisc := by
  refine Continuous.subtype_mk ?_ _
  have : lastTwo = fun x => x 1 • (1 : ℂ) + x 2 • Complex.I := funext fun x =>
    Complex.ext (by simp [lastTwo]) (by simp [lastTwo])
  rw [this]
  fun_prop

/-- Each point of the disc lies under one point of either hemisphere. -/
private theorem exists_toDisc_eq (z : Disc) (s : ℝ) (hs : s ^ 2 = 1) :
    ∃ v : S2, toDisc v = z ∧ v.1 0 = s * √(1 - ‖(z : ℂ)‖ ^ 2) := by
  let v : EuclideanSpace ℝ (Fin 3) :=
    !₂[s * √(1 - ‖(z : ℂ)‖ ^ 2), (z : ℂ).re, (z : ℂ).im]
  have hz : 0 ≤ 1 - ‖(z : ℂ)‖ ^ 2 :=
    sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2))
  have hl : lastTwo v = z := rfl
  have hv : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_sq_eq_add, hl, one_pow,
      show v 0 = s * √(1 - ‖(z : ℂ)‖ ^ 2) from rfl, mul_pow, hs, one_mul, Real.sq_sqrt hz]
    ring
  exact ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, Subtype.ext hl, rfl⟩

private theorem toDisc_injective {v w : S2} (h : toDisc v = toDisc w) (h0 : 0 ≤ v.1 0 * w.1 0) :
    v = w := by
  have h1 : lastTwo v.1 = lastTwo w.1 := congrArg Subtype.val h
  have h2 : v.1 0 ^ 2 = w.1 0 ^ 2 := by
    have := (sq_add_sq v).trans (sq_add_sq w).symm
    rw [h1] at this
    exact add_right_cancel this
  have h3 : v.1 0 = w.1 0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact h3
    · rw [h3] at h0 ⊢
      have : w.1 0 = 0 := by nlinarith [sq_nonneg (w.1 0)]
      rw [this, neg_zero]
  ext t
  fin_cases t
  exacts [h3, congrArg Complex.re h1, congrArg Complex.im h1]

variable {S : ClosedOrientedManifold 2} {A B : SigmaManifold S} {k : Circle × ℝ → S.carrier}
  {d : Disc × ℝ → A.carrier} {d' : Disc × ℝ → B.carrier}
  {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
  {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold 3}
  {x : A.carrier → X.carrier} {y : B.carrier → X.carrier}

/-- **Two discs make up a sphere of the union.** -/
theorem isSphereFamily_union (hA : IsThickDisc A k d) (hB : IsThickDisc B k d')
    (hU : A.IsUnionAlong B a b X x y) :
    IsSphereFamily {x '' (d '' {q | q.2 = 0}) ∪ y '' (d' '' {q | q.2 = 0})} := by
  obtain ⟨-, -, hx, hy, hxi, hyi, -, hxy, -, -, -⟩ := hU
  -- the rims agree
  have hrim : ∀ (z : Disc) (t : ℝ), ‖(z : ℂ)‖ = 1 → x (d (z, t)) = y (d' (z, t)) := by
    intro z t hz
    obtain ⟨u, rfl⟩ : ∃ u : Circle, rimPoint u = z := ⟨⟨z, by simp [Submonoid.unitSphere, hz]⟩, rfl⟩
    rw [hA.apply_rimPoint, hB.apply_rimPoint, hxy]
    exact ⟨_, rfl, rfl⟩
  let c : S2 × ℝ → X.carrier := fun q =>
    if 0 ≤ q.1.1 0 then x (d (toDisc q.1, q.2)) else y (d' (toDisc q.1, q.2))
  have hpair : Continuous fun q : S2 × ℝ => (toDisc q.1, q.2) :=
    (continuous_toDisc.comp continuous_fst).prodMk continuous_snd
  have hc : Continuous c :=
    Continuous.if_le (hx.continuous.comp (hA.isOpenEmbedding.continuous.comp hpair))
      (hy.continuous.comp (hB.isOpenEmbedding.continuous.comp hpair)) continuous_const
      (by fun_prop) fun q hq => hrim _ _ ((norm_toDisc_eq_one_iff _).2 hq.symm)
  have hmix : ∀ q r : S2 × ℝ, ¬ 0 ≤ r.1.1 0 →
      x (d (toDisc q.1, q.2)) ≠ y (d' (toDisc r.1, r.2)) := fun q r hr h => by
    obtain ⟨p, -, hp⟩ := (hxy _ _).1 h
    exact hr ((norm_toDisc_eq_one_iff _).1 (hB.norm_eq _ ⟨p, hp.symm⟩)).ge
  have hci : Injective c := by
    intro q r h
    simp only [c] at h
    split_ifs at h with h1 h2 h2
    · obtain ⟨h3, h4⟩ := Prod.mk.inj (hA.isOpenEmbedding.injective (hxi h))
      exact Prod.ext (toDisc_injective h3 (mul_nonneg h1 h2)) h4
    · exact (hmix _ _ h2 h).elim
    · exact (hmix _ _ h1 h.symm).elim
    · obtain ⟨h3, h4⟩ := Prod.mk.inj (hB.isOpenEmbedding.injective (hyi h))
      exact Prod.ext (toDisc_injective h3
        (mul_nonneg_of_nonpos_of_nonpos (not_le.1 h1).le (not_le.1 h2).le)) h4
  obtain ⟨φ, hφ⟩ := exists_isOpenEmbedding_sphere_prod
  have hco : IsOpenMap c :=
    Brouwer.isOpenMap_of_continuous_of_injective (E := EuclideanSpace ℝ (Fin 3)) rfl continuous_id
      injective_id
      (fun q => have : Nonempty (S2 × ℝ) := ⟨q⟩; ⟨hφ.toOpenPartialHomeomorph φ, trivial⟩)
      (fun z => ⟨chartAt (EuclideanSpace ℝ (Fin 3)) z, mem_chart_source _ z⟩) hc hci
  refine ⟨finite_singleton _, pairwiseDisjoint_singleton _ _, ?_⟩
  rintro _ rfl
  refine ⟨c, .of_continuous_injective_isOpenMap hc hci hco, ?_⟩
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    by_cases hv : 0 ≤ v.1 0
    · exact .inl ⟨_, ⟨(toDisc v, 0), rfl, rfl⟩, (if_pos hv).symm⟩
    · exact .inr ⟨_, ⟨(toDisc v, 0), rfl, rfl⟩, (if_neg hv).symm⟩
  · rintro (⟨_, ⟨⟨z, t⟩, rfl, rfl⟩, rfl⟩ | ⟨_, ⟨⟨z, t⟩, rfl, rfl⟩, rfl⟩)
    · obtain ⟨v, rfl, hv⟩ := exists_toDisc_eq z 1 (one_pow 2)
      exact ⟨v, if_pos (by rw [hv]; positivity)⟩
    · obtain ⟨v, rfl, hv⟩ := exists_toDisc_eq z (-1) (by norm_num)
      refine ⟨v, ?_⟩
      by_cases h0 : 0 ≤ v.1 0
      · have : v.1 0 = 0 := le_antisymm (by rw [hv]; simp) h0
        exact (if_pos h0).trans (hrim _ _ ((norm_toDisc_eq_one_iff v).2 this))
      · exact if_neg h0

end UniversalPairing
