/-
A change of the coordinates near a stratum of the compactified configurations.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.Stratum
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient

/-!
# Moved configurations near a stratum

Near a point of a stratum of the compactified configurations the points of a configuration are the
centres of their blocks plus scaled screens.  When the points are moved by smooth maps that are the
same on each block, the moved points have the same form: the increments of the maps over the points
of a set of the family are the product of the scales down to this set times vectors that depend
smoothly on the parameters.  So the new scales are the old ones times positive smooth functions.

## Main results

* `FurtherNotions.StratumCoordinates.exists_reparametrisation`: the new parameters.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Manifold Jacobi.PointClusters Gauge.AxelrodSinger
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.StratumCoordinates

variable {m : ℕ} {M : Type*} {𝒮 : Finset (Finset (Fin m))} {x : Fin m → M}
  {u : ↥𝒮 → Fin m → E3}

/-! ### A configuration and its screens -/

/-- A configuration is the means of its blocks plus its projections to the screens. -/
theorem eq_blockMean_add_sum (z : Fin m → E3)
    (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T) (i : Fin m) :
    z i = blockMean (nestedBlock 𝒮 i) z + ∑ S ∈ 𝒮, screenProjection 𝒮 S z i := by
  classical
  revert i hn
  refine Finset.induction_on_max_value Finset.card 𝒮 (fun _ i => ?_) fun A 𝒯 hA hmax ih hn i => ?_
  · simp [nestedBlock, blockMean]
  · have hn' : ∀ S ∈ 𝒯, ∀ T ∈ 𝒯, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T := fun S hS T hT =>
      hn S (Finset.mem_insert_of_mem hS) T (Finset.mem_insert_of_mem hT)
    have hbig : ∀ T ∈ 𝒯, ¬ A ⊂ T := fun T hT h =>
      absurd (Finset.card_lt_card h) (not_lt.2 (hmax T hT))
    have hsame : ∀ T ∈ 𝒯, screenProjection (insert A 𝒯) T z i = screenProjection 𝒯 T z i := by
      intro T hT
      simp only [screenProjection, nestedChild, Finset.filter_insert, hbig T hT, if_false]
    rw [Finset.sum_insert hA, Finset.sum_congr rfl hsame]
    by_cases hi : i ∈ A
    · have h1 : nestedBlock (insert A 𝒯) i = A := by
        refine Finset.Subset.antisymm (fun j hj => ?_) fun j hj => ?_
        · simp only [nestedBlock, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
            id_eq] at hj
          rcases hj with rfl | ⟨T, ⟨rfl | hT, hiT⟩, hjT⟩
          · exact hi
          · exact hjT
          · rcases hn T (Finset.mem_insert_of_mem hT) A (Finset.mem_insert_self _ _) with h | h | h
            · exact h hjT
            · rcases h.eq_or_ssubset with rfl | h
              · exact absurd hT hA
              · exact absurd h (hbig T hT)
            · exact absurd hi (Finset.disjoint_left.1 h hiT)
        · simp only [nestedBlock, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter, id_eq]
          exact Or.inr ⟨A, ⟨Or.inl rfl, hi⟩, hj⟩
      have h2 : nestedChild (insert A 𝒯) A i = nestedBlock 𝒯 i := by
        ext j
        simp only [nestedChild, nestedBlock, Finset.mem_insert, Finset.mem_biUnion,
          Finset.mem_filter, id_eq]
        refine or_congr_right ⟨?_, ?_⟩
        · rintro ⟨T, ⟨⟨rfl | hT, hTA⟩, hiT⟩, hjT⟩
          · exact absurd hTA (ssubset_irrefl _)
          · exact ⟨T, ⟨hT, hiT⟩, hjT⟩
        · rintro ⟨T, ⟨hT, hiT⟩, hjT⟩
          refine ⟨T, ⟨⟨Or.inr hT, ?_⟩, hiT⟩, hjT⟩
          rcases hn T (Finset.mem_insert_of_mem hT) A (Finset.mem_insert_self _ _) with h | h | h
          · exact h.ssubset_of_ne fun e => hA (e ▸ hT)
          · rcases h.eq_or_ssubset with rfl | h
            · exact absurd hT hA
            · exact absurd h (hbig T hT)
          · exact absurd hi (Finset.disjoint_left.1 h hiT)
      have h3 : screenProjection (insert A 𝒯) A z i =
          blockMean (nestedBlock 𝒯 i) z - blockMean A z := by
        rw [screenProjection, if_pos hi, h2]
      conv_lhs => rw [ih hn' i]
      rw [h1, h3]
      abel
    · have h1 : nestedBlock (insert A 𝒯) i = nestedBlock 𝒯 i := by
        simp only [nestedBlock, Finset.filter_insert, hi, if_false]
      rw [screenProjection, if_neg hi, zero_add, h1]
      exact ih hn' i

/-! ### The points of one set of the family -/

/-- The displacement of the point `i` from the centre of its block. -/
def tail (q : StratumParameters 𝒮) (i : Fin m) : E3 :=
  ∑ S : ↥𝒮, scaleProduct q.2.2 S • normalisedScreen 𝒮 S.1 (q.2.1 S) i

/-- The displacement of a point from the centre of its block is a smooth function of the
parameters. -/
theorem contDiffOn_tail (i : Fin m) :
    ContDiffOn ℝ ∞ (fun q : StratumParameters 𝒮 => tail q i) (screenDomain 𝒮) :=
  ContDiffOn.sum fun S _ =>
    (contDiff_scaleProduct S).contDiffOn.smul (contDiffOn_normalisedScreen S i)

/-- When all scales are zero, so are their products. -/
theorem scaleProduct_zero (S : ↥𝒮) : scaleProduct (0 : ↥𝒮 → ℝ) S = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ S) (by simp)

/-- When all scales are zero, no point is displaced from the centre of its block. -/
theorem tail_zero (p : Fin m → E3) (v : ↥𝒮 → Fin m → E3) (i : Fin m) :
    tail ((p, v, 0) : StratumParameters 𝒮) i = 0 :=
  Finset.sum_eq_zero fun S _ => by
    show scaleProduct (0 : ↥𝒮 → ℝ) S • _ = _
    rw [scaleProduct_zero, zero_smul]

/-- The points of a set `S` of the family have a common position plus the product of the scales
down to `S` times a smooth vector, which at the stratum is the screen of `S`. -/
theorem exists_tail_eq (h : IsStratumPoint 𝒮 x u) (S : ↥𝒮) :
    ∃ (b : StratumParameters 𝒮 → E3) (o : Fin m → StratumParameters 𝒮 → E3),
      ContDiffOn ℝ ∞ b (screenDomain 𝒮) ∧ (∀ i, ContDiffOn ℝ ∞ (o i) (screenDomain 𝒮)) ∧
      (∀ q, ∀ i ∈ S.1, tail q i = b q + scaleProduct q.2.2 S • o i q) ∧
      (∀ p, b (p, u, 0) = 0) ∧ ∀ p i, o i (p, u, 0) = u S i := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 (lt_of_lt_of_le two_pos (h.two_le_card S.1 S.2))
  let w : ↥𝒮 → (↥𝒮 → ℝ) → ℝ := fun T t =>
    ∏ R : ↥𝒮, if T.1 ⊆ R.1 ∧ ¬ S.1 ⊆ R.1 then t R else 1
  have hw : ∀ T : ↥𝒮, T.1 ⊆ S.1 → ∀ t, scaleProduct t T = scaleProduct t S * w T t := by
    intro T hT t
    simp only [w, scaleProduct, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun R _ => ?_
    by_cases h1 : S.1 ⊆ R.1
    · simp [h1, hT.trans h1]
    · simp [h1]
  have hws : ∀ T, ContDiff ℝ ∞ fun q : StratumParameters 𝒮 => w T q.2.2 := fun T => by
    refine contDiff_prod fun R _ => ?_
    by_cases hR : T.1 ⊆ R.1 ∧ ¬ S.1 ⊆ R.1
    · simp only [if_pos hR]
      exact (contDiff_apply ℝ ℝ R).comp (contDiff_snd.comp contDiff_snd)
    · simp only [if_neg hR]
      exact contDiff_const
  have hout : ∀ T : ↥𝒮, ¬ T.1 ⊆ S.1 → ∀ v, ∀ i ∈ S.1,
      normalisedScreen 𝒮 T.1 v i = normalisedScreen 𝒮 T.1 v i₀ := by
    intro T hT v i hi
    rcases h.nested T.1 T.2 S.1 S.2 with h1 | h1 | h1
    · exact absurd h1 hT
    · have hc : nestedChild 𝒮 T.1 i = nestedChild 𝒮 T.1 i₀ :=
        nestedBlock_congr (fun R hR Q hQ => h.nested R (Finset.mem_filter.1 hR).1 Q
          (Finset.mem_filter.1 hQ).1) (Finset.mem_filter.2 ⟨S.2, h1.ssubset_of_not_subset hT⟩)
          hi hi₀
      simp only [normalisedScreen, screenProjection, h1 hi, h1 hi₀, if_true, hc]
    · have hi' : i ∉ T.1 := fun e => Finset.disjoint_left.1 h1 e hi
      have hj' : i₀ ∉ T.1 := fun e => Finset.disjoint_left.1 h1 e hi₀
      simp only [normalisedScreen, screenProjection, hi', hj', if_false]
  refine ⟨fun q => ∑ T : ↥𝒮, if T.1 ⊆ S.1 then 0 else
      scaleProduct q.2.2 T • normalisedScreen 𝒮 T.1 (q.2.1 T) i₀,
    fun i q => ∑ T : ↥𝒮, if T.1 ⊆ S.1 then w T q.2.2 • normalisedScreen 𝒮 T.1 (q.2.1 T) i else 0,
    ContDiffOn.sum fun T _ => ?_, fun i => ContDiffOn.sum fun T _ => ?_, fun q i hi => ?_,
    fun p => Finset.sum_eq_zero fun T _ => ?_, fun p i => ?_⟩
  · by_cases hT : T.1 ⊆ S.1
    · simp only [if_pos hT]
      exact contDiffOn_const
    · simp only [if_neg hT]
      exact (contDiff_scaleProduct T).contDiffOn.smul (contDiffOn_normalisedScreen T i₀)
  · by_cases hT : T.1 ⊆ S.1
    · simp only [if_pos hT]
      exact (hws T).contDiffOn.smul (contDiffOn_normalisedScreen T i)
    · simp only [if_neg hT]
      exact contDiffOn_const
  · rw [tail, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : T.1 ⊆ S.1
    · rw [if_pos hT, if_pos hT, zero_add, smul_smul, ← hw T hT]
    · rw [if_neg hT, if_neg hT, smul_zero, add_zero, hout T hT _ i hi]
  · show (if T.1 ⊆ S.1 then 0 else scaleProduct (0 : ↥𝒮 → ℝ) T • _) = (0 : E3)
    rw [scaleProduct_zero, zero_smul, ite_self]
  · beta_reduce
    rw [Finset.sum_eq_single S (fun T _ hne => ?_) fun he => absurd (Finset.mem_univ _) he]
    · have hwS : w S (0 : ↥𝒮 → ℝ) = 1 := Finset.prod_eq_one fun R _ => if_neg fun e => e.2 e.1
      show (if S.1 ⊆ S.1 then w S (0 : ↥𝒮 → ℝ) • normalisedScreen 𝒮 S.1 (u S) i else 0) = u S i
      rw [if_pos subset_rfl, hwS, one_smul, normalisedScreen_screen h]
    · by_cases hT : T.1 ⊆ S.1
      · have hwT : w T (0 : ↥𝒮 → ℝ) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ T) ?_
          rw [if_pos ⟨subset_rfl, fun e => hne (Subtype.ext (hT.antisymm e))⟩]
          rfl
        show (if T.1 ⊆ S.1 then w T (0 : ↥𝒮 → ℝ) • _ else 0) = (0 : E3)
        rw [hwT, zero_smul, ite_self]
      · exact if_neg hT

/-! ### Scales with given products -/

/-- The product of products of scales is the product of the two products. -/
theorem scaleProduct_mul (s t : ↥𝒮 → ℝ) (S : ↥𝒮) :
    scaleProduct (fun T => s T * t T) S = scaleProduct s S * scaleProduct t S := by
  simp only [scaleProduct, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun T _ => by split_ifs <;> simp

/-- Positive smooth functions are the products of positive smooth scales. -/
theorem exists_scaleProduct_eq (hn : ∀ S ∈ 𝒮, ∀ T ∈ 𝒮, S ⊆ T ∨ T ⊆ S ∨ Disjoint S T)
    (h2 : ∀ S ∈ 𝒮, S.Nonempty) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {N : Set W}
    {ρ : ↥𝒮 → W → ℝ} (hρ : ∀ S, ContDiffOn ℝ ∞ (ρ S) N) (hpos : ∀ S, ∀ q ∈ N, 0 < ρ S q) :
    ∃ σ : ↥𝒮 → W → ℝ, (∀ S, ContDiffOn ℝ ∞ (σ S) N) ∧ (∀ S, ∀ q ∈ N, 0 < σ S q) ∧
      ∀ S, ∀ q ∈ N, scaleProduct (fun T => σ T q) S = ρ S q := by
  classical
  have hparent : ∀ S : ↥𝒮, ∃ ρ' : W → ℝ, ContDiffOn ℝ ∞ ρ' N ∧ (∀ q ∈ N, 0 < ρ' q) ∧
      ((∀ T : ↥𝒮, ¬ S.1 ⊂ T.1) ∧ ρ' = 1 ∨
        ∃ P : ↥𝒮, S.1 ⊂ P.1 ∧ (∀ T : ↥𝒮, S.1 ⊂ T.1 → P.1 ⊆ T.1) ∧ ρ' = ρ P) := by
    intro S
    rcases (Finset.univ.filter fun T : ↥𝒮 => S.1 ⊂ T.1).eq_empty_or_nonempty with h0 | hne
    · refine ⟨1, contDiffOn_const, fun _ _ => one_pos, Or.inl ⟨fun T hT => ?_, rfl⟩⟩
      exact Finset.notMem_empty T (h0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩)
    · obtain ⟨P, hP, hmin⟩ := Finset.exists_min_image _ (fun T : ↥𝒮 => T.1.card) hne
      refine ⟨ρ P, hρ P, hpos P, Or.inr ⟨P, (Finset.mem_filter.1 hP).2, fun T hT => ?_, rfl⟩⟩
      obtain ⟨i, hi⟩ := h2 S.1 S.2
      rcases hn P.1 P.2 T.1 T.2 with h | h | h
      · exact h
      · rcases h.eq_or_ssubset with h | h
        · exact h.ge
        · exact absurd (Finset.card_lt_card h)
            (not_lt.2 (hmin T (Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩)))
      · exact absurd (hT.subset hi)
          (Finset.disjoint_left.1 h ((Finset.mem_filter.1 hP).2.subset hi))
  choose ρ' hρ' hpos' hP using hparent
  refine ⟨fun S q => ρ S q / ρ' S q, fun S => (hρ S).div (hρ' S) fun q hq => (hpos' S q hq).ne',
    fun S q hq => div_pos (hpos S q hq) (hpos' S q hq), fun S => ?_⟩
  induction hk : (Finset.univ.filter fun T : ↥𝒮 => S.1 ⊂ T.1).card using Nat.strong_induction_on
    generalizing S with
  | _ k ih =>
  intro q hq
  have hsplit : scaleProduct (fun T => ρ T q / ρ' T q) S = ρ S q / ρ' S q *
      ∏ T : ↥𝒮, if S.1 ⊂ T.1 then ρ T q / ρ' T q else 1 := by
    rw [scaleProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ S), if_pos subset_rfl,
      ← Finset.mul_prod_erase (Finset.univ : Finset ↥𝒮) (fun T => if S.1 ⊂ T.1 then _ else _)
        (Finset.mem_univ S), if_neg (ssubset_irrefl _), one_mul]
    congr 1
    refine Finset.prod_congr rfl fun T hT => ?_
    have hne : S.1 ≠ T.1 := fun e => Finset.ne_of_mem_erase hT (Subtype.ext e.symm)
    by_cases h : S.1 ⊆ T.1
    · rw [if_pos h, if_pos (h.ssubset_of_ne hne)]
    · rw [if_neg h, if_neg fun h' => h h'.subset]
  rw [hsplit]
  rcases hP S with ⟨hmax, h1⟩ | ⟨P, hSP, hmin, h1⟩
  · rw [Finset.prod_eq_one fun T _ => if_neg (hmax T), h1, Pi.one_apply, div_one, mul_one]
  · have hprod : (∏ T : ↥𝒮, if S.1 ⊂ T.1 then ρ T q / ρ' T q else 1) =
        scaleProduct (fun T => ρ T q / ρ' T q) P :=
      Finset.prod_congr rfl fun T _ => by
        by_cases h : P.1 ⊆ T.1
        · rw [if_pos h, if_pos (hSP.trans_subset h)]
        · rw [if_neg h, if_neg fun h' => h (hmin T h')]
    have hlt : (Finset.univ.filter fun T : ↥𝒮 => P.1 ⊂ T.1).card < k := by
      rw [← hk]
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun T hT => ?_) |>.2
        ⟨P, Finset.mem_filter.2 ⟨Finset.mem_univ _, hSP⟩, fun h => ?_⟩)
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hSP.trans (Finset.mem_filter.1 hT).2⟩
      · exact ssubset_irrefl _ (Finset.mem_filter.1 h).2
    rw [hprod, ih _ hlt P rfl q hq, h1, div_mul_cancel₀ _ (hpos P q hq).ne']

/-! ### Moved points -/

/-- The child of a set that contains a given element of it lies in this set. -/
theorem nestedChild_subset {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S) :
    nestedChild 𝒮 S i ⊆ S := by
  intro l hl
  simp only [nestedChild, nestedBlock, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter,
    id_eq] at hl
  rcases hl with rfl | ⟨T, ⟨⟨-, hTS⟩, -⟩, hlT⟩
  · exact hi
  · exact hTS.subset hlT

/-- The projection to a screen commutes with a linear map and does not see translations. -/
theorem screenProjection_affine {S : Finset (Fin m)} {v w : Fin m → E3} {a : E3}
    (L : E3 →L[ℝ] E3) (h : ∀ j ∈ S, w j = a + L (v j)) (i : Fin m) :
    screenProjection 𝒮 S w i = L (screenProjection 𝒮 S v i) := by
  have hmean : ∀ A : Finset (Fin m), A.Nonempty → A ⊆ S →
      blockMean A w = a + L (blockMean A v) := by
    intro A hA hAS
    have h0 : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
    rw [blockMean, Finset.sum_congr rfl fun j hj => h j (hAS hj), Finset.sum_add_distrib,
      Finset.sum_const, smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ h0,
      one_smul, blockMean, map_smul, map_sum]
  unfold screenProjection
  split_ifs with hi
  · rw [hmean S ⟨i, hi⟩ subset_rfl,
      hmean (nestedChild 𝒮 S i) ⟨i, Finset.mem_insert_self _ _⟩ (nestedChild_subset hi), map_sub]
    abel
  · rw [map_zero]

/-- Translating a configuration on a set and scaling it by `κ` multiplies its projection to the
screens of this set by `κ`. -/
theorem screenProjection_smul {S : Finset (Fin m)} {v w : Fin m → E3} {a : E3} {κ : ℝ}
    (h : ∀ j ∈ S, w j = a + κ • v j) (i : Fin m) :
    screenProjection 𝒮 S w i = κ • screenProjection 𝒮 S v i :=
  screenProjection_affine (κ • ContinuousLinearMap.id ℝ E3) h i

/-- **The coordinates near a stratum see a moved configuration.**  The points are moved by maps
that agree for the points of one block, depend smoothly on the parameters and have an injective
derivative in the displacement at the stratum.  Then the moved points again have coordinates near
the same stratum: these depend smoothly on the old ones, positive scales stay positive, a point of
the stratum goes to a point of the stratum, and the new positions are the moved points. -/
theorem exists_reparametrisation (h : IsStratumPoint 𝒮 x u) (p : Fin m → E3)
    {G : Fin m → StratumParameters 𝒮 × E3 → E3}
    (hG : ∀ i, ∀ᶠ r in 𝓝 (((p, u, 0) : StratumParameters 𝒮), (0 : E3)), ContDiffAt ℝ ∞ (G i) r)
    (hcongr : ∀ S ∈ 𝒮, ∀ i ∈ S, ∀ j ∈ S, G i = G j)
    (hinj : ∀ i v, fderiv ℝ (G i) (((p, u, 0) : StratumParameters 𝒮), (0 : E3)) (0, v) = 0 →
      v = 0) :
    ∃ (N : Set (StratumParameters 𝒮)) (Ψ : StratumParameters 𝒮 → StratumParameters 𝒮)
      (u' : ↥𝒮 → Fin m → E3), IsOpen N ∧ (p, u, 0) ∈ N ∧ ContDiffOn ℝ ∞ Ψ N ∧
      IsStratumPoint 𝒮 x u' ∧ Ψ (p, u, 0) = (fun i => G i ((p, u, 0), 0), u', 0) ∧
      (∀ q ∈ N, (∀ S, 0 < q.2.2 S) → ∀ S, 0 < (Ψ q).2.2 S) ∧
      ∀ q ∈ N, ∀ i, (Ψ q).1 i = G i (q, tail q i) ∧
        stratumDisplacement (Ψ q) i = G i (q, tail q i) := by
  classical
  set q₀ : StratumParameters 𝒮 := (p, u, 0)
  have hne : ∀ S ∈ 𝒮, S.Nonempty := fun S hS =>
    Finset.card_pos.1 (lt_of_lt_of_le two_pos (h.two_le_card S hS))
  choose i₀ hi₀ using fun S : ↥𝒮 => hne S.1 S.2
  choose b o hb ho heq hb0 ho0 using fun S : ↥𝒮 => exists_tail_eq h S
  have hg : ∀ i, ∀ᶠ r in 𝓝 ((q₀, (0 : E3)), (q₀, (0 : E3))), ContDiffAt ℝ ∞
      (fun r : (StratumParameters 𝒮 × E3) × (StratumParameters 𝒮 × E3) => G i r.2) r := fun i =>
    ((continuous_snd.tendsto ((q₀, (0 : E3)), (q₀, (0 : E3)))).eventually (hG i)).mono
      fun r hr => hr.comp r contDiffAt_snd
  choose H W hH hWo haW hquot hzero using fun i => Hadamard.exists_twoPointQuotient (hg i)
  -- the difference quotients
  let K : ↥𝒮 → StratumParameters 𝒮 → Fin m → E3 := fun S q j =>
    H (i₀ S) ((q, b S q), scaleProduct q.2.2 S, (0, o S j q))
  have hK : ∀ S j, ContDiffOn ℝ ∞ (fun q => K S q j) (screenDomain 𝒮) := fun S j =>
    (hH (i₀ S)).comp_contDiffOn ((contDiffOn_id.prodMk (hb S)).prodMk
      ((contDiff_scaleProduct S).contDiffOn.prodMk (contDiffOn_const.prodMk (ho S j))))
  let A : ↥𝒮 → E3 →L[ℝ] E3 := fun S =>
    (fderiv ℝ (G (i₀ S)) (q₀, (0 : E3))).comp (ContinuousLinearMap.inr ℝ _ _)
  have hA : ∀ S v, A S v = 0 → v = 0 := fun S v hv => hinj (i₀ S) v hv
  have hK0 : ∀ S j, K S q₀ j = A S (u S j) := by
    intro S j
    show H (i₀ S) ((q₀, b S q₀), scaleProduct (0 : ↥𝒮 → ℝ) S, (0, o S j q₀)) = _
    rw [scaleProduct_zero, hb0 S p, ho0 S p j, hzero _ _ _ (haW _)]
    rfl
  let n : ↥𝒮 → StratumParameters 𝒮 → ℝ := fun S q =>
    ∑ j ∈ S.1, ‖screenProjection 𝒮 S.1 (K S q) j‖ ^ 2
  have hproj : ∀ S i, ContDiffOn ℝ ∞ (fun q => screenProjection 𝒮 S.1 (K S q) i)
      (screenDomain 𝒮) := fun S i =>
    (contDiff_screenProjection S.1 i).comp_contDiffOn (contDiffOn_pi.2 fun j => hK S j)
  have hn : ∀ S, ContDiffOn ℝ ∞ (n S) (screenDomain 𝒮) := fun S =>
    ContDiffOn.sum fun j _ => (hproj S j).norm_sq ℝ
  have hproj0 : ∀ S i, screenProjection 𝒮 S.1 (K S q₀) i = A S (u S i) := by
    intro S i
    rw [screenProjection_affine (v := u S) (a := 0) (A S) (fun j _ => by rw [zero_add, hK0]),
      screenProjection_screen h]
  have hn0 : ∀ S, n S q₀ ≠ 0 := by
    intro S h0
    have h1 : ∀ j ∈ S.1, u S j = 0 := by
      intro j hj
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h0 j hj
      rw [hproj0] at h2
      exact hA S _ (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2))
    have h3 := h.norm_eq_one S
    rw [Finset.sum_eq_zero fun j hj => by rw [h1 j hj, norm_zero, zero_pow two_ne_zero]] at h3
    exact zero_ne_one h3
  -- the neighbourhood
  have hq₀ : q₀ ∈ screenDomain 𝒮 := mem_screenDomain h p 0
  have hnear : ∀ᶠ q in 𝓝 q₀, q ∈ screenDomain 𝒮 ∧ (∀ i, ContDiffAt ℝ ∞ (G i) (q, tail q i)) ∧
      (∀ S, n S q ≠ 0) ∧ ∀ S, ∀ j, ((q, b S q), (q, b S q)) ∈ W (i₀ S) ∧
        ((q, b S q), (q, b S q) + scaleProduct q.2.2 S • ((0 : StratumParameters 𝒮), o S j q)) ∈
          W (i₀ S) := by
    have hmem := isOpen_screenDomain.mem_nhds hq₀
    have ht : ∀ i, Tendsto (fun q => (q, tail q i)) (𝓝 q₀) (𝓝 (q₀, 0)) := fun i => by
      have h1 := continuousAt_id.prodMk ((contDiffOn_tail i).continuousOn.continuousAt hmem)
      rwa [ContinuousAt, id, tail_zero] at h1
    refine (isOpen_screenDomain.eventually_mem hq₀).and (.and (eventually_all.2 fun i =>
      (ht i).eventually (hG i)) (.and (eventually_all.2 fun S =>
      ((hn S).continuousOn.continuousAt hmem).eventually_ne (hn0 S))
      (eventually_all.2 fun S => eventually_all.2 fun j => ?_)))
    have h1 : ContinuousAt (fun q => (q, b S q)) q₀ :=
      continuousAt_id.prodMk ((hb S).continuousOn.continuousAt hmem)
    have h2 : ContinuousAt (fun q => (q, b S q) + scaleProduct q.2.2 S •
        ((0 : StratumParameters 𝒮), o S j q)) q₀ :=
      h1.add ((contDiff_scaleProduct S).continuous.continuousAt.smul
        (continuousAt_const.prodMk ((ho S j).continuousOn.continuousAt hmem)))
    have hv1 : (q₀, b S q₀) = (q₀, 0) := by rw [hb0 S p]
    have hv2 : (q₀, b S q₀) + scaleProduct q₀.2.2 S • ((0 : StratumParameters 𝒮), o S j q₀) =
        (q₀, 0) := by
      rw [hv1, show scaleProduct q₀.2.2 S = 0 from scaleProduct_zero S, zero_smul, add_zero]
    refine ((h1.prodMk h1).eventually ((hWo (i₀ S)).mem_nhds ?_)).and
      ((h1.prodMk h2).eventually ((hWo (i₀ S)).mem_nhds ?_))
    · beta_reduce
      rw [hv1]
      exact haW _
    · beta_reduce
      rw [hv2, hv1]
      exact haW _
  obtain ⟨N, hN, hNo, hq₀N⟩ := eventually_nhds_iff.1 hnear
  have hNs : N ⊆ screenDomain 𝒮 := fun q hq => (hN q hq).1
  have hnpos : ∀ S, ∀ q ∈ N, 0 < n S q := fun S q hq =>
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm ((hN q hq).2.2.1 S))
  have hρ : ∀ S, ContDiffOn ℝ ∞ (fun q => √(n S q)) N := fun S =>
    ((hn S).mono hNs).sqrt fun q hq => (hnpos S q hq).ne'
  have hρpos : ∀ S, ∀ q ∈ N, 0 < √(n S q) := fun S q hq => Real.sqrt_pos.2 (hnpos S q hq)
  obtain ⟨σ, hσ, hσpos, hσprod⟩ := exists_scaleProduct_eq h.nested hne hρ hρpos
  let V : ↥𝒮 → StratumParameters 𝒮 → Fin m → E3 := fun S q j =>
    if j ∈ S.1 then (√(n S q))⁻¹ • K S q j else 0
  have hVproj : ∀ S q i, screenProjection 𝒮 S.1 (V S q) i =
      (√(n S q))⁻¹ • screenProjection 𝒮 S.1 (K S q) i := fun S q i =>
    screenProjection_smul (a := 0) (fun j hj => by simp only [V, if_pos hj, zero_add]) i
  have hVnorm : ∀ S, ∀ q ∈ N, normalisedScreen 𝒮 S.1 (V S q) = screenProjection 𝒮 S.1 (V S q) := by
    intro S q hq
    funext i
    have h1 : ∑ j ∈ S.1, ‖screenProjection 𝒮 S.1 (V S q) j‖ ^ 2 = 1 := by
      simp only [hVproj, norm_smul, mul_pow, ← Finset.mul_sum, norm_inv, inv_pow, Real.norm_eq_abs,
        sq_abs]
      rw [Real.sq_sqrt (hnpos S q hq).le]
      exact inv_mul_cancel₀ (hnpos S q hq).ne'
    rw [normalisedScreen, h1, Real.sqrt_one, inv_one, one_smul]
  have hsmul : ∀ S, ∀ q ∈ N, ∀ i, scaleProduct (fun T => q.2.2 T * σ T q) S •
      normalisedScreen 𝒮 S.1 (V S q) i =
        screenProjection 𝒮 S.1 (fun j => G j (q, tail q j)) i := by
    intro S q hq i
    rw [scaleProduct_mul, hσprod S q hq, hVnorm S q hq, hVproj, smul_smul, mul_assoc,
      mul_inv_cancel₀ (hρpos S q hq).ne', mul_one]
    refine (screenProjection_smul (a := G (i₀ S) (q, b S q)) (fun j hj => ?_) i).symm
    obtain ⟨h1, h2⟩ := (hN q hq).2.2.2 S j
    have h3 := hquot (i₀ S) (q, b S q) (scaleProduct q.2.2 S) (0, o S j q) h1 h2
    rw [hcongr S.1 S.2 j hj (i₀ S) (hi₀ S), heq S q j hj, h3]
    simp
  have hV : ∀ S, ContDiffOn ℝ ∞ (V S) N := fun S => contDiffOn_pi.2 fun j => by
    by_cases hj : j ∈ S.1
    · simp only [V, if_pos hj]
      exact ((hρ S).inv fun q hq => (hρpos S q hq).ne').smul ((hK S j).mono hNs)
    · simp only [V, if_neg hj]
      exact contDiffOn_const
  refine ⟨N, fun q => (fun i => G i (q, tail q i), fun S => V S q, fun S => q.2.2 S * σ S q),
    fun S => V S q₀, hNo, hq₀N, ?_, ?_, ?_, fun q hq hpos S => mul_pos (hpos S) (hσpos S q hq),
    fun q hq i => ⟨rfl, ?_⟩⟩
  · refine (contDiffOn_pi.2 fun i q hq => ?_).prodMk ((contDiffOn_pi.2 hV).prodMk
      (contDiffOn_pi.2 fun S =>
        ((contDiff_apply ℝ ℝ S).comp (contDiff_snd.comp contDiff_snd)).contDiffOn.mul (hσ S)))
    exact ((hN q hq).2.1 i).comp_contDiffWithinAt q
      (contDiffWithinAt_id.prodMk (((contDiffOn_tail i) q (hNs hq)).mono hNs))
  · have hV0 : ∀ S, ∀ j ∈ S.1, V S q₀ j = (√(n S q₀))⁻¹ • A S (u S j) := fun S j hj => by
      simp only [V, if_pos hj, hK0]
    have hc : ∀ S, (√(n S q₀))⁻¹ ≠ 0 := fun S => inv_ne_zero (hρpos S q₀ hq₀N).ne'
    refine ⟨h.two_le_card, h.nested, h.eq_iff, fun S i hi => if_neg hi, fun S => ?_, fun S => ?_,
      fun S T hT hTS i hi j hj => ?_, fun S i hi j hj hij => ?_⟩
    · rw [Finset.sum_congr rfl (hV0 S), ← Finset.smul_sum, ← map_sum, h.sum_eq_zero S, map_zero,
        smul_zero]
    · rw [Finset.sum_congr rfl fun j hj => by rw [hV0 S j hj]]
      simp only [norm_smul, mul_pow, ← Finset.mul_sum, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs]
      rw [Real.sq_sqrt (hnpos S q₀ hq₀N).le]
      have h1 : n S q₀ = ∑ j ∈ S.1, ‖A S (u S j)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ => by rw [hproj0]
      rw [← h1]
      exact inv_mul_cancel₀ (hnpos S q₀ hq₀N).ne'
    · rw [hV0 S i (hTS.subset hi), hV0 S j (hTS.subset hj), h.constant S T hT hTS i hi j hj]
    · rw [hV0 S i hi, hV0 S j hj] at hij
      have h1 := smul_right_injective E3 (hc S) hij
      exact h.separates S i hi j hj (sub_eq_zero.1 (hA S _ (by rw [map_sub, h1, sub_self])))
  · refine Prod.ext (funext fun i => ?_) (Prod.ext rfl (funext fun S => zero_mul _))
    show G i (q₀, tail q₀ i) = _
    rw [tail_zero]
  · show blockMean (nestedBlock 𝒮 i) (fun j => G j (q, tail q j)) +
      ∑ S : ↥𝒮, scaleProduct (fun T => q.2.2 T * σ T q) S • normalisedScreen 𝒮 S.1 (V S q) i = _
    rw [Finset.sum_congr rfl fun S _ => hsmul S q hq i,
      Finset.sum_coe_sort 𝒮 fun S => screenProjection 𝒮 S (fun j => G j (q, tail q j)) i]
    exact (eq_blockMean_add_sum (fun j => G j (q, tail q j)) h.nested i).symm

end FurtherNotions.StratumCoordinates

end
