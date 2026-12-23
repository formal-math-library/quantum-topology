/-
Solid tori round the circles of a link that reach through the collars of a closing.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.Closing
import Canon.Lemmas.FurtherProofs.TightWeb.SolidTube
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling

/-!
# The collars of a closing in the complement of the link

The complement of a link is closed up such that the ends become halves of collars of tori.  The
collars lie in the complement as a whole, so each circle of the link has a solid torus which
contains the whole collar.

## Main results

* `FurtherProofs.TightWeb.IsClosing.exists_apply_eq`: the collars lie in the complement.
* `FurtherProofs.TightWeb.IsClosing.exists_isFilled`: the solid tori.
* `FurtherProofs.TightWeb.IsClosing.exists_tubes`: disjoint tubes over given heights.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff
open SeibergWitten.TorsionSide (Torus punctMap isLocalDiffeomorph_apply_arg
  isLocalDiffeomorph_punctMap)

namespace FurtherProofs.TightWeb

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {n : ℕ} {L : Knot.Link (𝓡 3) N n}
  {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
  {T : Knot.Tube L} {oN : Manifold.Orientation (𝓡 3) N} {oZ : Manifold.Orientation (𝓡 3) Z}
  {w : Set Z} {j : N → Z} {u : Fin n → (Circle × Circle) × ℝ → Z}

namespace IsClosing

variable (hj : IsClosing T oN oZ w j u)
include hj

omit [T2Space N] [CompactSpace N] [T2Space Z] in
/-- The point of the collar over a point of the tube. -/
theorem apply_tube_eq (i : Fin n) (t : ℝ) {z : ℂ} (hz : z ≠ 0) (hz1 : ‖z‖ ≤ 1) :
    j (T i (t, z)) = u i ((Circle.exp t, Circle.exp (Complex.arg z)), -Real.log ‖z‖) := by
  rw [← hj.apply_tube i t _ _ (neg_nonneg.2 (Real.log_nonpos (norm_nonneg z) hz1)), neg_neg,
    Real.exp_log (norm_pos_iff.2 hz), Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

omit [T2Space N] [CompactSpace N] [T2Space Z] in
/-- The collars are disjoint. -/
theorem eq_of_apply_eq {i k : Fin n} {p q : (Circle × Circle) × ℝ} (h : u i p = u k q) :
    i = k ∧ p = q := by
  have hik : i = k := by_contra fun hik => ((hj.disjoint_closure hik).mono subset_closure
    subset_closure).le_bot ⟨mem_range_self p, h ▸ mem_range_self q⟩
  subst hik
  exact ⟨rfl, (hj.isOpenEmbedding i).injective h⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ Z] [T2Space Z] hj in
theorem apply_notMem_carrier (T : Knot.Tube L) (i : Fin n) (t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    T i (t, z) ∉ L.carrier := fun h => by
  obtain ⟨k, s, hs⟩ := mem_iUnion.1 h
  exact hz (T.injective ((T.core k s).trans hs)).2.1.symm

/-- **The collars lie in the complement of the link.** -/
theorem exists_apply_eq (i : Fin n) (p : (Circle × Circle) × ℝ) : ∃ y ∉ L.carrier, j y = u i p := by
  have : Nonempty N := ⟨T i 0⟩
  have hLo : IsOpen L.carrierᶜ := L.complement.2
  have hjo : IsOpen (j '' L.carrierᶜ) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨y, hy, rfl⟩
    rw [← (hj.isLocalDiffeomorphAt y hy).map_nhds_eq']
    exact image_mem_map (hLo.mem_nhds hy))
  have hcl : IsClosed (u i ⁻¹' (j '' L.carrierᶜ)) := by
    refine isClosed_of_closure_subset fun p hp => ?_
    obtain ⟨𝓤, hU, hUp⟩ := mem_closure_iff_ultrafilter.1 hp
    set y : (Circle × Circle) × ℝ → N := fun q => invFunOn j L.carrierᶜ (u i q)
    obtain ⟨y₀, -, hy₀⟩ := isCompact_univ.ultrafilter_le_nhds (𝓤.map y) (by simp)
    have hy : Tendsto y 𝓤 (𝓝 y₀) := hy₀
    have hjy : ∀ᶠ q in (𝓤 : Filter ((Circle × Circle) × ℝ)), y q ∉ L.carrier ∧ j (y q) = u i q :=
      mem_of_superset hU fun q hq => ⟨invFunOn_mem hq, invFunOn_eq hq⟩
    by_cases h0 : y₀ ∈ L.carrier
    · obtain ⟨k, t₀, rfl⟩ := mem_iUnion.1 h0
      have hO := (T.isOpenMap k _ (isOpen_univ.prod
        (Metric.isOpen_ball (x := (0 : ℂ)) (ε := Real.exp (-(|p.2| + 1)))))).mem_nhds
          ⟨(t₀, 0), ⟨mem_univ _, Metric.mem_ball_self (Real.exp_pos _)⟩, T.core k t₀⟩
      have h1 : ∀ᶠ q in (𝓤 : Filter ((Circle × Circle) × ℝ)), q.2 < |p.2| + 1 :=
        hUp (continuous_snd.continuousAt.eventually_lt continuousAt_const
          (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)))
      obtain ⟨q, ⟨h2, h3⟩, ⟨⟨t, z⟩, ⟨-, hz⟩, htz⟩, h4⟩ := (hjy.and
        ((hy.eventually_mem hO).and h1)).exists
      rw [mem_ball_zero_iff] at hz
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact h2 (htz ▸ (T.core k t).symm ▸ L.apply_mem_carrier k t)
      rw [← htz, hj.apply_tube_eq k t hz0 (hz.le.trans (Real.exp_le_one_iff.2
        (neg_nonpos.2 (by positivity))))] at h3
      obtain ⟨-, rfl⟩ := hj.eq_of_apply_eq h3
      have h5 := (Real.log_lt_log (norm_pos_iff.2 hz0) hz).trans_eq (Real.log_exp _)
      linarith
    · refine ⟨y₀, h0, tendsto_nhds_unique (((hj.isLocalDiffeomorphAt y₀
        h0).contMDiffAt.continuousAt.tendsto.comp hy).congr' ?_)
          ((hj.isOpenEmbedding i).continuous.continuousAt.tendsto.mono_left hUp)⟩
      filter_upwards [hjy] with q hq using hq.2
  have hne : (u i ⁻¹' (j '' L.carrierᶜ)).Nonempty :=
    ⟨_, _, apply_notMem_carrier T i 0 one_ne_zero, hj.apply_tube_eq i 0 one_ne_zero (by simp)⟩
  obtain ⟨y, hy, h⟩ := (IsClopen.eq_univ ⟨hcl, hjo.preimage (hj.isOpenEmbedding i).continuous⟩
    hne).ge (mem_univ p)
  exact ⟨y, hy, h⟩

/-- **The solid tori** which contain the collars. -/
theorem exists_isFilled [Nonempty N] : ∃ (ψ : Z → N) (C : Fin n → Circle × ℂ → N),
    (∀ y ∉ L.carrier, ψ (j y) = y ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ (j y)) ∧
      (∀ i, IsFilled (fun p => ψ (u i p)) (C i)) ∧ ∀ i t, C i (Circle.exp t, 0) = L i t := by
  have hψ : ∀ y ∉ L.carrier, invFunOn j L.carrierᶜ (j y) = y := fun y hy =>
    hj.injOn.leftInvOn_invFunOn hy
  have hψd : ∀ y ∉ L.carrier, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (invFunOn j L.carrierᶜ) (j y) :=
    fun y hy => Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hj.isLocalDiffeomorphAt y hy)
      ((Diffeomorph.refl (𝓡 3) N ∞).isLocalDiffeomorph y) (by
        filter_upwards [L.complement.2.mem_nhds hy] with y' hy' using hψ y' hy')
  set ψ := invFunOn j L.carrierᶜ
  have hψu : ∀ i p, ψ (u i p) ∉ L.carrier ∧ j (ψ (u i p)) = u i p ∧
      IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (ψ ∘ u i) p := fun i p => by
    obtain ⟨y, hy, h⟩ := hj.exists_apply_eq i p
    exact ⟨by rwa [← h, hψ y hy], by rw [← h, hψ y hy],
      (hj.isLocalDiffeomorph i p).comp _ _ (h ▸ hψd y hy)⟩
  let C : Fin n → Circle × ℂ → N := fun i q => if q.2 = 0 then T i (Complex.arg q.1, 0) else
    ψ (u i ((q.1, Circle.exp (Complex.arg q.2)), -Real.log ‖q.2‖))
  have hCt : ∀ i (q : Circle × ℂ), ‖q.2‖ ≤ 1 → C i q = T i (Complex.arg q.1, q.2) := by
    intro i q hq
    by_cases h0 : q.2 = 0
    · simp only [C, if_pos h0, h0]
    · have h1 := hj.apply_tube_eq i (Complex.arg q.1) h0 hq
      rw [Circle.exp_arg] at h1
      simp only [C, if_neg h0]
      rw [← h1, hψ _ (apply_notMem_carrier T i _ h0)]
  have hCe : ∀ i (a b : Circle) (s : ℝ), C i (a, Real.exp (-s) * b) = ψ (u i ((a, b), s)) :=
    fun i a b s => by
      have h0 : (Real.exp (-s) * b : ℂ) ≠ 0 :=
        mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (Circle.coe_ne_zero b)
      simp only [C, if_neg h0]
      rw [Complex.arg_real_mul _ (Real.exp_pos _), Circle.exp_arg, norm_mul, Circle.norm_coe,
        mul_one, Complex.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, neg_neg]
  have hCL : ∀ i (q : Circle × ℂ), C i q ∈ L.carrier ↔ q.2 = 0 := fun i q => by
    by_cases h0 : q.2 = 0
    · simp only [C, if_pos h0, h0, iff_true, T.core]
      exact L.apply_mem_carrier i _
    · simp only [C, if_neg h0, h0, iff_false]
      exact (hψu i _).1
  have hpol : ∀ q : Circle × ℂ, q.2 ≠ 0 →
      (q.1, Real.exp (-(-Real.log ‖q.2‖)) • (Circle.exp (Complex.arg q.2) : ℂ)) = q := by
    intro q h0
    rw [neg_neg, Real.exp_log (norm_pos_iff.2 h0), Circle.coe_exp, Complex.real_smul,
      Complex.norm_mul_exp_arg_mul_I]
  refine ⟨ψ, C, fun y hy => ⟨hψ y hy, hψd y hy⟩, fun i => ⟨fun q => ?_, fun p q h => ?_, hCe i⟩,
    fun i t => ?_⟩
  · have hD := isLocalDiffeomorph_apply_arg T i
    by_cases h0 : q.2 = 0
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hD q) ?_
      have h1 : ∀ᶠ q' : Circle × ℂ in 𝓝 q, ‖q'.2‖ < 1 :=
        continuous_snd.norm.continuousAt.eventually_lt continuousAt_const (by simp [h0])
      filter_upwards [h1] with q' hq' using (hCt i q' hq'.le).symm
    · let P : Torus × ℝ → Circle × ℂ := fun p => (p.1.1, Real.exp (-p.2) • (p.1.2 : ℂ))
      have hP : IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ P :=
        fun p => Manifold.isLocalDiffeomorphAt_of_comp_left (fun p q h => by
          obtain ⟨-, hw, m, hm⟩ := T.injective h
          refine Prod.ext ?_ hw
          rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
          exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩) (hD _) (isLocalDiffeomorph_punctMap T i p)
      have h1 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := C i)
        (hP ((q.1, Circle.exp (Complex.arg q.2)), -Real.log ‖q.2‖)) (hψu i _).2.2
        (.of_forall fun p =>
          (congrArg (fun z => C i (p.1.1, z)) Complex.real_smul).trans (hCe i _ _ _))
      exact hpol q h0 ▸ h1
  · have h1 : p.2 = 0 ↔ q.2 = 0 := by rw [← hCL i, ← hCL i, h]
    by_cases h0 : p.2 = 0
    · rw [hCt i p (by simp [h0]), hCt i q (by simp [h1.1 h0])] at h
      obtain ⟨-, hw, m, hm⟩ := T.injective h
      refine Prod.ext ?_ hw
      rw [← Circle.exp_arg p.1, ← Circle.exp_arg q.1]
      exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
    · have h0' := mt h1.2 h0
      simp only [C, if_neg h0, if_neg h0'] at h
      have h2 := (hj.isOpenEmbedding i).injective
        ((hψu i _).2.1.symm.trans ((congrArg j h).trans (hψu i _).2.1))
      rw [← hpol p h0, ← hpol q h0', congrArg (fun x => x.1.1) h2]
      exact congrArg (fun x : (Circle × Circle) × ℝ => (q.1, Real.exp (-x.2) • (x.1.2 : ℂ))) h2
  · rw [hCt i _ (by simp), T.apply_arg_exp, T.core]

/-- **Disjoint tubes of the link** over given heights in the collars. -/
theorem exists_tubes [Nonempty N] (l : Fin n → ℝ) : ∃ (ψ : Z → N) (V : Fin n → Circle × ℂ → N),
    (∀ y ∉ L.carrier, ψ (j y) = y ∧ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ (j y)) ∧
      (∀ i, IsOpenEmbedding (V i) ∧ IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (V i)) ∧
      (∀ i k p q, V i p = V k q → i = k) ∧ (∀ i t, V i (Circle.exp t, 0) = L i t) ∧
      (∀ i (a b : Circle) (r : ℝ), 0 < r → r ≤ 2 →
        V i (a, r * b) = ψ (u i ((a, b), l i - Real.log r))) ∧
      ∀ i q, V i q ∈ L.carrier ∨ ∃ z s, l i - 1 < s ∧ V i q = ψ (u i (z, s)) := by
  obtain ⟨ψ, C, hψ, hC, hCL⟩ := hj.exists_isFilled
  choose V hVe hVd hV0 hVr hVs using fun i => (hC i).exists_tube (l i)
  have hVL : ∀ i t, V i (Circle.exp t, 0) = L i t := fun i t => (hV0 i _).trans (hCL i t)
  have hV : ∀ i q, (∃ t, q = (Circle.exp t, 0)) ∨ ∃ z s, l i - 1 < s ∧ V i q = ψ (u i (z, s)) :=
    fun i ⟨a, x⟩ => by
      by_cases h0 : x = 0
      · obtain ⟨t, rfl⟩ := Circle.exp_surjective a
        exact Or.inl ⟨t, h0 ▸ rfl⟩
      · obtain ⟨s, hs, h1⟩ := hVs i (a, x) h0
        exact Or.inr ⟨_, s, hs, h1⟩
  have hψu : ∀ i p, ψ (u i p) ∉ L.carrier ∧ j (ψ (u i p)) = u i p := fun i p => by
    obtain ⟨y, hy, h⟩ := hj.exists_apply_eq i p
    rw [← h, (hψ y hy).1]
    exact ⟨hy, rfl⟩
  refine ⟨ψ, V, hψ, fun i => ⟨hVe i, hVd i⟩, fun i k p q h => ?_, hVL, hVr, fun i q =>
    (hV i q).imp_left ?_⟩
  · obtain ⟨t, rfl⟩ | ⟨z, s, -, h1⟩ := hV i p <;> obtain ⟨t', rfl⟩ | ⟨z', s', -, h2⟩ := hV k q
    · rw [hVL, hVL] at h
      exact (L.injective h).1
    · exact absurd (h2.symm.trans (h.symm.trans (hVL i t)) ▸ L.apply_mem_carrier i t) (hψu _ _).1
    · exact absurd (h1.symm.trans (h.trans (hVL k t')) ▸ L.apply_mem_carrier k t') (hψu _ _).1
    · exact (hj.eq_of_apply_eq ((hψu i _).2.symm.trans
        ((congrArg j (h1.symm.trans (h.trans h2))).trans (hψu k _).2))).1
  · rintro ⟨t, rfl⟩
    exact hVL i t ▸ L.apply_mem_carrier i t

end IsClosing

end FurtherProofs.TightWeb

end
