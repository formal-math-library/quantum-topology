/-
A system of arcs of a surface is a union of loops and of arcs between its ends.
-/
import Canon.Lemmas.FurtherTheory.ColouredRelExists.HeightArc
import Canon.Lemmas.FurtherTheory.ColouredRelExists.LinkOfArcs

/-!
# The curves of a system of arcs

The double of a system of arcs is a link of the thickened surface.  Its components without zero
of the height give the closed curves of the system, and the intervals of positive height of the
other components its arcs.

## Main definitions and results

* `FurtherTheory.ColouredRelExists.IsCurveParam`: parametrisations of a system of arcs.
* `FurtherTheory.ColouredRelExists.exists_curves`: they exist.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Skein

noncomputable section

namespace FurtherTheory.ColouredRelExists

/-- Two intervals between a zero of positive slope and one of negative slope, positive inside,
which share a point are equal. -/
theorem interval_eq {h : ℝ → ℝ} {a b a' b' u : ℝ}
    (hI : h a = 0 ∧ 0 < deriv h a ∧ h b = 0 ∧ deriv h b < 0 ∧ ∀ s ∈ Ioo a b, 0 < h s)
    (hI' : h a' = 0 ∧ 0 < deriv h a' ∧ h b' = 0 ∧ deriv h b' < 0 ∧ ∀ s ∈ Ioo a' b', 0 < h s)
    (hu : u ∈ Icc a b) (hu' : u ∈ Icc a' b') : a = a' ∧ b = b' := by
  obtain ⟨ha, ha', hb, hb', hpos⟩ := hI
  obtain ⟨ka, ka', kb, kb', kpos⟩ := hI'
  have hsign : ∀ {x y}, x = y → ¬(0 < deriv h x ∧ deriv h y < 0) := by
    rintro x _ rfl ⟨h1, h2⟩
    linarith
  have h1 : a < b' := lt_of_le_of_ne (hu.1.trans hu'.2) fun he => hsign he ⟨ha', kb'⟩
  have h2 : a' < b := lt_of_le_of_ne (hu'.1.trans hu.2) fun he => hsign he ⟨ka', hb'⟩
  constructor
  · rcases lt_trichotomy a a' with h3 | h3 | h3
    · exact absurd ka (hpos a' ⟨h3, h2⟩).ne'
    · exact h3
    · exact absurd ha (kpos a ⟨h3, h1⟩).ne'
  · rcases lt_trichotomy b b' with h3 | h3 | h3
    · exact absurd hb (kpos b ⟨h2, h3⟩).ne'
    · exact h3
    · exact absurd kb (hpos b' ⟨h1, h3⟩).ne'

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {ι : Type*}

/-- The loops `ℓ` and the arcs `γ` **parametrise** the system of arcs `C`: they are regular,
embedded and disjoint, they fill `C`, every end is the beginning or the end of exactly one arc,
named by `τ`, and there the arcs run straight in the coordinates of the end. -/
structure IsCurveParam (C : Set F) (E : ι → OpenPartialHomeomorph F ℂ) {n m : ℕ}
    (ℓ : Fin n → ℝ → F) (γ : Fin m → ℝ → F) (τ : Fin m × Bool → ι) (η : ℝ) : Prop where
  /-- The collars have positive length. -/
  pos : 0 < η
  /-- The loops are smooth. -/
  contMDiff_loop : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (ℓ i)
  /-- The loops have period one. -/
  periodic : ∀ i s, ℓ i (s + 1) = ℓ i s
  /-- The loops are regular. -/
  loop_regular : ∀ i s, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (ℓ i) s ≠ 0
  /-- The loops are embedded and disjoint. -/
  loop_injective : ∀ i j s t, ℓ i s = ℓ j t → i = j ∧ ∃ z : ℤ, s = t + z
  /-- The arcs are smooth a little beyond their ends. -/
  contMDiffOn_arc : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ j) (Ioo (-η) (1 + η))
  /-- The arcs are regular. -/
  arc_regular : ∀ j, ∀ s ∈ Ioo (-η) (1 + η), mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ j) s ≠ 0
  /-- The arcs are embedded and disjoint. -/
  arc_injective : ∀ j j', ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    γ j s = γ j' t → j = j' ∧ s = t
  /-- The loops miss the arcs. -/
  loop_ne_arc : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, ℓ i s ≠ γ j t
  /-- Every end belongs to exactly one end of one arc. -/
  bijective : Function.Bijective τ
  /-- At its beginning an arc runs straight. -/
  start : ∀ j, ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) η, ((-(c * s) : ℝ) : ℂ) ∈ (E (τ (j, false))).target ∧
    γ j s = (E (τ (j, false))).symm ((-(c * s) : ℝ) : ℂ)
  /-- At its end an arc runs straight. -/
  stop : ∀ j, ∃ c > 0, ∀ s ∈ Icc (0 : ℝ) η, ((-(c * s) : ℝ) : ℂ) ∈ (E (τ (j, true))).target ∧
    γ j (1 - s) = (E (τ (j, true))).symm ((-(c * s) : ℝ) : ℂ)
  /-- They fill the system. -/
  cover : C = (⋃ i, range (ℓ i)) ∪ ⋃ j, γ j '' Icc 0 1

variable [IsManifold (𝓡 2) ∞ F] [T2Space F]

/-- **The curves of a system of arcs.** -/
theorem exists_curves [Finite ι] {C : Set F} {E : ι → OpenPartialHomeomorph F ℂ}
    (hC : IsArcSystem C E) :
    ∃ (n m : ℕ) (ℓ : Fin n → ℝ → F) (γ : Fin m → ℝ → F) (τ : Fin m × Bool → ι) (η : ℝ),
      IsCurveParam C E ℓ γ τ η := by
  classical
  cases nonempty_fintype ι
  obtain ⟨g, r, hr, hg, hnear, hg0, hg0', hDc, hDl⟩ := exists_double hC
  obtain ⟨N, K, hK⟩ := exists_link_of_isLocalArc (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) hDc hDl
  set T : ℝ := 2 * Real.pi
  have hT : 0 < T := Real.two_pi_pos
  set x : Fin N → ℝ → F := fun i t => (K i t).1
  set h : Fin N → ℝ → ℝ := fun i t => (K i t).2
  have hD : ∀ i t, x i t ∈ C ∧ h i t ^ 2 = g (x i t) := fun i t => by
    have : K i t ∈ K.carrier := mem_iUnion.2 ⟨i, mem_range_self t⟩
    rw [hK] at this
    exact this
  have hxs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (x i) := fun i => contMDiff_fst.comp (K.contMDiff i)
  have hhs : ∀ i, ContDiff ℝ ∞ (h i) := fun i =>
    contMDiff_iff_contDiff.1 (contMDiff_snd.comp (K.contMDiff i))
  have hxp : ∀ i, Function.Periodic (x i) T := fun i t => congrArg Prod.fst (K.periodic i t)
  have hhp : ∀ i, Function.Periodic (h i) T := fun i t => congrArg Prod.snd (K.periodic i t)
  have hvel : ∀ i t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (x i) t = 0 → deriv (h i) t ≠ 0 := fun i t h0 h1 => by
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (h i) t (0 : ℝ →L[ℝ] ℝ) := by
      have := ((hhs i).differentiable (by simp) t).hasDerivAt
      rw [h1] at this
      simpa using this.hasFDerivAt.hasMFDerivAt
    have h4 := (((hxs i).mdifferentiable (by simp) t).hasMFDerivAt.prodMk h3).mfderiv
    rw [h0] at h4
    exact K.mfderiv_ne_zero i t (h4.trans (ContinuousLinearMap.ext fun _ => rfl))
  have hzero : ∀ i t, h i t = 0 → ∃ j, x i t = (E j).symm 0 ∧
      ∀ᶠ u in 𝓝 t, x i u = (E j).symm ((-(h i u ^ 2) : ℝ) : ℂ) := by
    intro i t ht
    obtain ⟨j, hj⟩ := hg0' (x i t) (hD i t).1 (by rw [← (hD i t).2, ht]; ring)
    obtain ⟨hball, hax, hgz⟩ := hnear j
    refine ⟨j, hj, ?_⟩
    filter_upwards [(hxs i).continuous.continuousAt.preimage_mem_nhds
      (((E j).symm.isOpen_image_of_subset_source isOpen_ball hball).mem_nhds
        (hj ▸ mem_image_of_mem _ (mem_ball_self hr)))] with u hu
    obtain ⟨_, ⟨v, hv, rfl⟩, hve⟩ := hax.subset ⟨(hD i u).1, hu⟩
    have h1 := hgz _ (ofReal_mem_ball (abs_lt.2 ⟨hv.1, by linarith [hv.2]⟩))
    rw [hve, ← (hD i u).2, Complex.ofReal_re] at h1
    rw [show -(h i u ^ 2) = v by linarith, hve]
  have hsimple : ∀ i t, h i t = 0 → deriv (h i) t ≠ 0 := by
    intro i t ht
    obtain ⟨j, -, hev⟩ := hzero i t ht
    refine hvel i t ?_
    have h1 : HasDerivAt (fun u => -(h i u ^ 2)) 0 t :=
      (((hhs i).differentiable (by simp) t).hasDerivAt.pow 2).neg.congr_deriv (by simp [ht])
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun v : ℝ => (E j).symm (v : ℂ)) (-(h i t ^ 2)) :=
      (((hC.contMDiffOn_symm j).contMDiffAt ((E j).open_target.mem_nhds
        (by simpa [ht] using hC.zero_mem j))).mdifferentiableAt (by simp)).comp _
          Complex.ofRealCLM.differentiableAt.mdifferentiableAt
    have hev' : x i =ᶠ[𝓝 t] (fun v : ℝ => (E j).symm (v : ℂ)) ∘ fun u => -(h i u ^ 2) := hev
    rw [hev'.mfderiv_eq, (h2.hasMFDerivAt.comp t h1.hasFDerivAt.hasMFDerivAt).mfderiv]
    have h3 : ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) = 0 := by simp
    simp only [h3]
    exact ContinuousLinearMap.comp_zero _
  have hreg : ∀ i t, h i t ≠ 0 → mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (x i) t ≠ 0 := fun i t ht h0 => by
    refine hvel i t h0 ?_
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g ∘ x i) t _ :=
      (hg.mdifferentiable (by simp) _).hasMFDerivAt.comp t
        ((hxs i).mdifferentiable (by simp) t).hasMFDerivAt
    rw [h0, show g ∘ x i = fun u => h i u ^ 2 from funext fun u => ((hD i u).2).symm] at h1
    have h2 : HasFDerivAt (fun u => h i u ^ 2) (0 : ℝ →L[ℝ] ℝ) t := by
      refine hasMFDerivAt_iff_hasFDerivAt.1 ?_
      exact h1.congr_mfderiv (ContinuousLinearMap.comp_zero _)
    have h3 := h2.unique (((hhs i).differentiable (by simp) t).hasDerivAt.pow 2).hasFDerivAt
    have h4 := DFunLike.congr_fun h3 (1 : ℝ)
    simp at h4
    exact h4.resolve_left ht
  -- points of one height
  have hsame : ∀ i i' s s', x i s = x i' s' → 0 ≤ h i s → 0 ≤ h i' s' →
      i = i' ∧ ∃ k : ℤ, s = s' + k * T := by
    intro i i' s s' he hs hs'
    have h1 : h i s = h i' s' := by
      rw [← Real.sqrt_sq hs, ← Real.sqrt_sq hs', (hD i s).2, (hD i' s').2, he]
    obtain ⟨rfl, k, hk⟩ := K.injective (Prod.ext he h1 : K i s = K i' s')
    exact ⟨rfl, k, by linarith⟩
  have hshift : ∀ i (k : ℤ) t, h i (t + k * T) = h i t ∧
      deriv (h i) (t + k * T) = deriv (h i) t ∧ x i (t + k * T) = x i t := fun i k t => by
    refine ⟨(hhp i).int_mul k t, ?_, (hxp i).int_mul k t⟩
    rw [← deriv_comp_add_const, show (fun u => h i (u + k * T)) = h i from
      funext ((hhp i).int_mul k)]
  -- the ends on the link
  have htip : ∀ j, ∃ (i : Fin N) (t : ℝ), x i t = (E j).symm 0 ∧ h i t = 0 := fun j => by
    have h1 : g ((E j).symm 0) = 0 := by rw [(hnear j).2.2 0 (mem_ball_self hr)]; simp
    have h2 : ((E j).symm 0, (0 : ℝ)) ∈ K.carrier := by
      rw [hK]
      exact ⟨hC.tip_mem j, by simp [h1]⟩
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 h2
    exact ⟨i, t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩
  choose iT tT hxT hhT using htip
  have hatTip : ∀ i t, h i t = 0 → ∀ j, x i t = (E j).symm 0 →
      iT j = i ∧ ∃ k : ℤ, tT j = t + k * T := fun i t ht j hj =>
    hsame _ _ _ _ ((hxT j).trans hj.symm) (hhT j).ge ht.ge
  let S := {j : ι // 0 < deriv (h (iT j)) (tT j)}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  set ia : Fin (Fintype.card S) → Fin N := fun k => iT (e k).1
  set a : Fin (Fintype.card S) → ℝ := fun k => tT (e k).1
  have hnext : ∀ k, ∃ b, a k < b ∧ h (ia k) b = 0 ∧ deriv (h (ia k)) b < 0 ∧
      ∀ s ∈ Ioo (a k) b, 0 < h (ia k) s := fun k =>
    exists_next_zero (hhs _) hT (hhp _) (hsimple _) (hhT (e k).1) (Or.inr ⟨hhT _, (e k).2⟩)
  choose b hab hb0 hb1 hbpos using hnext
  have hI : ∀ k (z : ℤ), h (ia k) (a k + z * T) = 0 ∧ 0 < deriv (h (ia k)) (a k + z * T) ∧
      h (ia k) (b k + z * T) = 0 ∧ deriv (h (ia k)) (b k + z * T) < 0 ∧
        ∀ s ∈ Ioo (a k + z * T) (b k + z * T), 0 < h (ia k) s := fun k z => by
    refine ⟨(hshift _ z _).1.trans (hhT _), by rw [(hshift _ z _).2.1]; exact (e k).2,
      (hshift _ z _).1.trans (hb0 k), by rw [(hshift _ z _).2.1]; exact hb1 k, fun s hs => ?_⟩
    have := hbpos k (s - z * T) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rwa [← (hshift _ z _).1, sub_add_cancel] at this
  choose q hq using fun k => hzero _ _ (hb0 k)
  choose γ θ η c hη hc hγs hγr hθi hθim hγθ hstart hstop using fun k =>
    exists_heightArc (hxs (ia k)) (hhs (ia k)) (hab k) (hhT _) (hb0 k) (e k).2 (hb1 k)
      (fun t ht => hreg _ t (hbpos k t ht).ne') (hC.contMDiffOn (e k).1)
      (hC.contMDiffOn_symm (e k).1) (hC.zero_mem (e k).1) (hC.contMDiffOn (q k))
      (hC.contMDiffOn_symm (q k)) (hC.zero_mem (q k))
      (by
        obtain ⟨j, hj, hev⟩ := hzero (ia k) (a k) (hhT _)
        rwa [hC.injective (hj.symm.trans (hxT (e k).1))] at hev)
      (hq k).2
  obtain ⟨η₀, hη₀, hη₀le⟩ : ∃ η₀ > 0, ∀ k, η₀ ≤ η k := by
    rcases isEmpty_or_nonempty (Fin (Fintype.card S)) with hι | hι
    · exact ⟨1, one_pos, fun k => (IsEmpty.false k).elim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty η, (Finset.lt_inf'_iff _).2 fun i _ => hη i,
        fun i => Finset.inf'_le η (Finset.mem_univ i)⟩
  -- two arcs at one point
  have harc : ∀ k k' u u', u ∈ Icc (a k) (b k) → u' ∈ Icc (a k') (b k') →
      ∀ z : ℤ, ia k = ia k' → u = u' + z * T → k = k' ∧ u = u' := by
    intro k k' u u' hu hu' z hi huz
    have h1 := hI k 0
    simp only [Int.cast_zero, zero_mul, add_zero] at h1
    have h2 := hI k' z
    rw [← hi] at h2
    obtain ⟨hae, -⟩ := interval_eq h1 h2 (u := u) hu
      ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    have hx : x (ia k) (a k) = x (ia k') (a k') := by
      rw [hae, (hshift _ z _).2.2, hi]
    obtain rfl : k = k' := e.injective (Subtype.ext (hC.injective
      ((hxT _).symm.trans (hx.trans (hxT _)))))
    refine ⟨rfl, ?_⟩
    linarith
  have hnn : ∀ k, ∀ u ∈ Icc (a k) (b k), 0 ≤ h (ia k) u := fun k u hu => by
    rcases eq_or_lt_of_le hu.1 with rfl | h1
    · exact (hhT _).ge
    rcases eq_or_lt_of_le hu.2 with rfl | h2
    · exact (hb0 k).ge
    · exact (hbpos k u ⟨h1, h2⟩).le
  -- which arc is at an end
  set τ : Fin (Fintype.card S) × Bool → ι := fun p => if p.2 then q p.1 else (e p.1).1
  have hτtrue : ∀ k, iT (q k) = ia k ∧ ∃ z : ℤ, tT (q k) = b k + z * T := fun k =>
    hatTip _ _ (hb0 k) _ (hq k).1
  have hsgn : ∀ k, deriv (h (iT (q k))) (tT (q k)) < 0 := fun k => by
    obtain ⟨h1, z, hz⟩ := hτtrue k
    rw [h1, hz, (hshift _ z _).2.1]
    exact hb1 k
  have hτi : Function.Injective τ := by
    rintro ⟨k, β⟩ ⟨k', β'⟩ he
    cases β <;> cases β' <;> simp only [τ, Bool.false_eq_true, if_false, if_true] at he
    · rw [e.injective (Subtype.ext he)]
    · exact absurd (he ▸ (e k).2) (not_lt.2 (hsgn k').le)
    · exact absurd (he ▸ hsgn k) (not_lt.2 (e k').2.le)
    · obtain ⟨h1, z, hz⟩ := hτtrue k
      obtain ⟨h2, z', hz'⟩ := hτtrue k'
      rw [he] at h1 hz
      obtain ⟨rfl, -⟩ := harc k k' (b k) (b k') (right_mem_Icc.2 (hab k).le)
        (right_mem_Icc.2 (hab k').le) (z' - z) (h1.symm.trans h2) (by push_cast; linarith)
      rfl
  have hprev : ∀ i t z₀, h i z₀ = 0 → (0 < h i t ∨ (h i t = 0 ∧ deriv (h i) t < 0)) →
      ∃ (k : Fin (Fintype.card S)) (z : ℤ), ia k = i ∧
        t + z * T ∈ Ioc (a k) (b k) ∧ (h i t = 0 → t + z * T = b k) := by
    intro i t z₀ hz₀ ht
    obtain ⟨a', ha't, ha'0, ha'1, ha'p⟩ :=
      exists_prev_zero (hhs i) hT (hhp i) (hsimple i) hz₀ ht
    obtain ⟨j, hj, -⟩ := hzero i a' ha'0
    obtain ⟨rfl, z, hz⟩ := hatTip i a' ha'0 j hj
    have hjS : 0 < deriv (h (iT j)) (tT j) := by rw [hz, (hshift _ z _).2.1]; exact ha'1
    obtain ⟨k, hk⟩ := e.surjective ⟨j, hjS⟩
    have hak : a k = a' + z * T := by simp only [a, hk]; exact hz
    have hik : ia k = iT j := by simp only [ia, hk]
    have hle : t + z * T ≤ b k := by
      refine not_lt.1 fun hn => ?_
      have h1 := ha'p (b k - z * T) ⟨by linarith [hab k], by linarith⟩
      rw [← (hshift _ z _).1, sub_add_cancel, ← hik, hb0 k] at h1
      exact lt_irrefl _ h1
    refine ⟨k, z, hik, ⟨by linarith, hle⟩, fun ht0 => ?_⟩
    refine le_antisymm hle (not_lt.1 fun hn => ?_)
    have h1 := hbpos k (t + z * T) ⟨by linarith, hn⟩
    rw [hik, (hshift _ z _).1, ht0] at h1
    exact lt_irrefl _ h1
  have hτs : Function.Surjective τ := by
    intro j
    rcases lt_or_gt_of_ne (hsimple _ _ (hhT j)) with hneg | hpos
    · obtain ⟨k, z, hik, -, hkb⟩ := hprev (iT j) (tT j) _ (hhT j) (Or.inr ⟨hhT j, hneg⟩)
      refine ⟨(k, true), hC.injective ?_⟩
      show (E (q k)).symm 0 = (E j).symm 0
      rw [← (hq k).1, ← hxT j, hik, ← hkb (hhT j), (hshift _ z _).2.2]
    · obtain ⟨k, hk⟩ := e.surjective ⟨j, hpos⟩
      exact ⟨(k, false), by simp [τ, hk]⟩
  -- the loops
  let L := {i : Fin N // ∀ t, 0 < h i t}
  let eL : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  have hlin : ∀ s, HasDerivAt (fun u => T * u) T s := fun s => by
    simpa using (hasDerivAt_id s).const_mul T
  refine ⟨Fintype.card L, Fintype.card S, fun l s => x (eL l).1 (T * s), γ, τ, η₀,
    { pos := hη₀
      contMDiff_loop := fun l =>
        (hxs _).comp (contDiff_const.mul contDiff_id).contMDiff
      periodic := fun l s => by simp only [mul_add, mul_one]; exact hxp _ _
      loop_regular := fun l s => mfderiv_comp_ne_zero_of_hasDerivAt
        ((hxs _).mdifferentiable (by simp) _) (hlin s) hT.ne'
        (hreg _ _ ((eL l).2 _).ne')
      loop_injective := fun l l' s t he => by
        obtain ⟨h1, z, hz⟩ := hsame _ _ _ _ he ((eL l).2 _).le ((eL l').2 _).le
        exact ⟨eL.injective (Subtype.ext h1), z, mul_left_cancel₀ hT.ne' (by linarith)⟩
      contMDiffOn_arc := fun k => (hγs k).mono
        (Ioo_subset_Ioo (by linarith [hη₀le k]) (by linarith [hη₀le k]))
      arc_regular := fun k s hs => hγr k s
        ⟨by linarith [hs.1, hη₀le k], by linarith [hs.2, hη₀le k]⟩
      arc_injective := fun k k' s hs t ht he => ?_
      loop_ne_arc := fun l k s t ht he => ?_
      bijective := ⟨hτi, hτs⟩
      start := fun k => ⟨c k, hc k, fun s hs => hstart k s ⟨hs.1, hs.2.trans (hη₀le k)⟩⟩
      stop := fun k => ⟨c k, hc k, fun s hs => hstop k s ⟨hs.1, hs.2.trans (hη₀le k)⟩⟩
      cover := ?_ }⟩
  · have hu : θ k s ∈ Icc (a k) (b k) := hθim k ▸ mem_image_of_mem _ hs
    have hu' : θ k' t ∈ Icc (a k') (b k') := hθim k' ▸ mem_image_of_mem _ ht
    rw [hγθ k s hs, hγθ k' t ht] at he
    obtain ⟨hi, z, hz⟩ := hsame _ _ _ _ he (hnn k _ hu) (hnn k' _ hu')
    obtain ⟨rfl, heq⟩ := harc k k' _ _ hu hu' z hi hz
    exact ⟨rfl, hθi k hs ht heq⟩
  · have hu : θ k t ∈ Icc (a k) (b k) := hθim k ▸ mem_image_of_mem _ ht
    rw [hγθ k t ht] at he
    obtain ⟨hi, -, -⟩ := hsame _ _ _ _ he ((eL l).2 _).le (hnn k _ hu)
    exact ((eL l).2 (a k)).ne' (hi ▸ hhT _)
  · refine Subset.antisymm (fun y hy => ?_) (union_subset
      (iUnion_subset fun l => range_subset_iff.2 fun s => (hD _ _).1)
      (iUnion_subset fun k => image_subset_iff.2 fun s hs => ?_))
    · have h2 : (y, Real.sqrt (g y)) ∈ K.carrier := by
        rw [hK]
        exact ⟨hy, Real.sq_sqrt (hg0 y hy)⟩
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 h2
      obtain ⟨rfl, hht⟩ : x i t = y ∧ h i t = Real.sqrt (g y) := Prod.ext_iff.1 ht
      have hnn' : 0 ≤ h i t := hht ▸ Real.sqrt_nonneg _
      by_cases hloop : ∀ u, 0 < h i u
      · obtain ⟨l, hl⟩ := eL.surjective ⟨i, hloop⟩
        refine Or.inl (mem_iUnion.2 ⟨l, t / T, ?_⟩)
        simp only [hl]
        rw [mul_div_cancel₀ _ hT.ne']
      · have hkey : ∀ k u, ia k = i → u ∈ Icc (a k) (b k) → x i u = x i t →
            x i t ∈ ⋃ k, γ k '' Icc 0 1 := fun k u hk hu he => by
          obtain ⟨s, hs, rfl⟩ : u ∈ θ k '' Icc 0 1 := (hθim k).symm ▸ hu
          exact mem_iUnion.2 ⟨k, s, hs, by rw [hγθ k s hs, hk, he]⟩
        rcases eq_or_lt_of_le hnn' with h0 | h0
        · obtain ⟨j, hj, -⟩ := hzero i t h0.symm
          obtain ⟨⟨k, β⟩, rfl⟩ := hτs j
          cases β
          · refine Or.inr (hkey k (a k) ?_ (left_mem_Icc.2 (hab k).le) ?_)
            · exact (hatTip i t h0.symm _ hj).1
            · rw [← (hatTip i t h0.symm _ hj).1]
              exact (hxT _).trans ((hatTip i t h0.symm _ hj).1 ▸ hj.symm)
          · obtain ⟨h1, -⟩ := hτtrue k
            have h3 := (hatTip i t h0.symm _ hj).1
            have hik : ia k = i := h1.symm.trans h3
            refine Or.inr (hkey k (b k) hik (right_mem_Icc.2 (hab k).le) ?_)
            rw [← hik, (hq k).1, hik]
            exact hj.symm
        · obtain ⟨u, hu⟩ := not_forall.1 hloop
          obtain ⟨z₀, -, hz₀⟩ := intermediate_value_uIcc (a := u) (b := t)
            (hhs i).continuous.continuousOn (Icc_subset_uIcc ⟨not_lt.1 hu, h0.le⟩)
          obtain ⟨k, z, hik, hm, -⟩ := hprev i t z₀ hz₀ (Or.inl h0)
          exact Or.inr (hkey k _ hik (Ioc_subset_Icc_self hm) (hshift _ z _).2.2)
    · show γ k s ∈ C
      rw [hγθ k s hs]
      exact (hD _ _).1

end FurtherTheory.ColouredRelExists
