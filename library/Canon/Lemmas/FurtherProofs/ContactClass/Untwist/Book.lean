/-
The open book whose monodromy is changed by a twist of an annulus.
-/
import Canon.Lemmas.Knot.TubeOffset
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Cut
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.TurnedBook

/-!
# Twisting an open book along an annulus

An open book is cut along an annulus of a page and glued again, so that its monodromy changes by a
map of the annulus, for example loses the twist of the annulus.

## Main definitions

* `FurtherProofs.ContactClass.IsRetwisted`: the map from the given manifold to the new one.
* `FurtherProofs.ContactClass.IsUntwisted`: the same when the monodromy loses the twist.

## Main results

* `FurtherProofs.ContactClass.IsTurnedBook.exists_isRetwisted`: one manifold serves for all open
  books with the annulus in common.
* `FurtherProofs.ContactClass.IsTurnedBook.exists_isUntwisted`: a twist can be removed.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff Real

noncomputable section

universe u

namespace FurtherProofs.ContactClass

/-- The map `ι` carries the open book with angle `ρ` to an open book with angle `ρ'` whose monodromy
differs by the map `f` of the annulus `A`.  The page turns agree as long as the orbit does not meet
the cut, a quarter turn before the page of `A`. -/
structure IsRetwisted (f : ℂ → ℂ) {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n : ℕ}
    {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) N n}
    (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (ρ : M → ℂ) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (o' : Manifold.Orientation (𝓡 3) N) (T' : Knot.Tube L') (ρ' : N → ℂ)
    (H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (A : ℂ → M) (ι : M → N) : Prop where
  /-- The manifolds have the same points. -/
  bijective : Bijective ι
  /-- Off the cut the map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ q ∉ cutRing H A, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι q
  /-- Off the cut the map keeps the orientation. -/
  preservesAt : ∀ q ∉ cutRing H A, o.PreservesAt o' ι q
  /-- The tubes correspond. -/
  tube_apply : ∀ i p, T' i p = ι (T i p)
  /-- The pages correspond. -/
  angle_apply : ∀ q, ρ' (ι q) = ρ q
  /-- The page turns correspond as long as an orbit misses the cut. -/
  turn_apply : ∀ q t, (∀ s ∈ uIcc 0 t, H s q ∉ cutRing H A) → H' t (ι q) = ι (H t q)
  /-- Through the cut the annulus is moved by `f`. -/
  turn_annulus : ∀ z ∈ ring, H' π (ι (H (-π) (A z))) = ι (A (f z))

/-- The map `ι` carries the open book with angle `ρ` to an open book with angle `ρ'` whose monodromy
lacks the twist of the annulus `A`. -/
abbrev IsUntwisted {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) N n}
    (o : Manifold.Orientation (𝓡 3) M) (T : Knot.Tube L) (ρ : M → ℂ) (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (o' : Manifold.Orientation (𝓡 3) N) (T' : Knot.Tube L') (ρ' : N → ℂ)
    (H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (A : ℂ → M) (ι : M → N) : Prop :=
  IsRetwisted planeUntwist o T ρ H o' T' ρ' H' A ι

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} {A : ℂ → M}
  {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {f g : ℂ → ℂ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The cut depends only on the way of the annulus. -/
theorem cutRing_congr {H₀ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hH : ∀ t, ∀ z ∈ ring, H t (A z) = H₀ t (A z)) :
    cutRing H A = cutRing H₀ A :=
  image_congr fun z hz => hH _ z ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt (by norm_num)⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The part of the manifold that is swept depends only on the way of the annulus. -/
theorem image_sweep_congr {H₀ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hH : ∀ t, ∀ z ∈ ring, H t (A z) = H₀ t (A z)) (s : Set ℝ) :
    sweep H A '' (s ×ˢ ring) = sweep H₀ A '' (s ×ˢ ring) :=
  image_congr fun p hp => hH _ p.2 hp.2

namespace IsTurnedBook

variable (h : IsTurnedBook o T ρ H)

include h

/-- The turns move the sweep. -/
theorem turn_sweep (s : ℝ) (p : ℝ × ℂ) : H s (sweep H A p) = sweep H A (s + p.1, p.2) :=
  (h.map_add s p.1 (A p.2)).symm

variable (hA : IsTwistAnnulus o L ρ A)

include hA

/-- The cut lies a quarter turn before the page of the annulus. -/
theorem angle_of_mem_cutRing {q : M} (hq : q ∈ cutRing H A) : ρ q = Complex.I := by
  obtain ⟨z, hz, rfl⟩ := hq
  refine (hA.angle_sweep h.isPageTurn (p := (-(π / 2), z))
    ⟨by linarith [hz.1], by linarith [hz.2]⟩).trans ?_
  rw [Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.ofReal_div,
    Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I, neg_neg]

/-- The cut misses the binding. -/
theorem notMem_of_mem_cutRing {q : M} (hq : q ∈ cutRing H A) : q ∉ L.carrier := by
  obtain ⟨z, hz, rfl⟩ := hq
  exact hA.sweep_notMem h.isPageTurn (p := (-(π / 2), z))
    ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- The page of angle `π` and the binding miss the cut. -/
theorem notMem_cutRing {q : M} (hq : q ∈ L.carrier ∨ ρ q = -1) : q ∉ cutRing H A := fun hc => by
  rcases hq with hq | hq
  · exact h.notMem_of_mem_cutRing hA hc hq
  · have h1 := congrArg Complex.im (hq.symm.trans (h.angle_of_mem_cutRing hA hc))
    simp at h1

/-- A map of the annulus commutes with small turns off the cut. -/
theorem eventually_twistAfter_turn (hf : IsRingTwist f) {q : M} (hqc : q ∉ cutRing H A)
    (hq : q ∈ sweep H A '' (Ioo (-π) 0 ×ˢ ring)) :
    ∀ᶠ t in 𝓝 0, twistAfter H A f (H t q) = H t (twistAfter H A f q) := by
  obtain ⟨p, hp, rfl⟩ := hq
  have hpc : p.1 = -(π / 2) → ‖p.2‖ < 1 ∨ 2 < ‖p.2‖ := fun h1 => by
    by_contra! h2
    exact hqc ((hA.sweep_mem_cutRing_iff h.isPageTurn hp).2 ⟨h1, h2⟩)
  have hc : Tendsto (fun t : ℝ => (t + p.1, p.2)) (𝓝 0) (𝓝 p) := by
    have h1 : Continuous fun t : ℝ => (t + p.1, p.2) := by fun_prop
    have h2 := h1.tendsto 0
    rwa [zero_add] at h2
  rcases hA.twistAfter_eventuallyEq h.isPageTurn hf hp hpc with h1 | ⟨-, h1⟩
  · filter_upwards [hc.eventually h1] with t ht
    rw [h.turn_sweep, show twistAfter H A f (sweep H A p) = _ from h1.self_of_nhds, h.turn_sweep]
    exact ht
  · filter_upwards [hc.eventually h1] with t ht
    rw [h.turn_sweep, show twistAfter H A f (sweep H A p) = _ from h1.self_of_nhds, h.turn_sweep]
    exact ht

end IsTurnedBook

/-- **An open book can be twisted along an annulus.**  One manifold serves for all open books that
have the annulus and its way round the binding in common. -/
theorem IsTurnedBook.exists_isRetwisted {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {n₀ : ℕ} {L₀ : Knot.Link (𝓡 3) M n₀} {T₀ : Knot.Tube L₀}
    {ρ₀ : M → ℂ} {A : ℂ → M} {H₀ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (h₀ : IsTurnedBook o T₀ ρ₀ H₀)
    (hA₀ : IsTwistAnnulus o L₀ ρ₀ A) {f g : ℂ → ℂ} (hf : IsRingTwist f) (hg : IsRingTwist g)
    (hgf : ∀ z, g (f z) = z) (hfg : ∀ z, f (g z) = z) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : CompactSpace N)
      (o' : Manifold.Orientation (𝓡 3) N) (ι : M → N), ∀ {n : ℕ} {L : Knot.Link (𝓡 3) M n}
        {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}, IsTurnedBook o T ρ H →
        IsTwistAnnulus o L ρ A → (∀ t, ∀ z ∈ ring, H t (A z) = H₀ t (A z)) →
        (∀ i p, T i p ∉ cutRing H A) →
      ∃ (L' : Knot.Link (𝓡 3) N n) (T' : Knot.Tube L') (ρ' : N → ℂ)
        (H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N),
        IsTurnedBook o' T' ρ' H' ∧ IsRetwisted f o T ρ H o' T' ρ' H' A ι := by
  have hπ := Real.pi_pos
  obtain ⟨D, hU, hZ, hσ, hD, hT2, hcomp, hor⟩ := hA₀.exists_regluing h₀.isPageTurn
    h₀.contMDiffAt_angle h₀.contMDiff hf hg hgf hfg
  have : IsManifold (𝓡 3) ∞ D.Space := Regluing.isManifold hD
  have hD1 : D.IsSmooth (𝓡 3) 1 := ⟨fun y hy hz => (hD.1 y hy hz).of_le (by simp),
    fun y hy hz => (hD.2 y hy hz).of_le (by simp)⟩
  obtain ⟨o', ho', -⟩ := Regluing.exists_orientation hD1 o hor
  let ι : M → D.Space := Regluing.Space.mk
  refine ⟨D.Space, inferInstance, inferInstance, this, hT2, hcomp, o', ι,
    fun {n L T ρ H} h hA hH hT => ?_⟩
  rw [← cutRing_congr hH] at hU
  rw [← image_sweep_congr hH] at hZ
  rw [show twistAfter H₀ A f = twistAfter H A f from funext fun q => by
    by_cases hq : q ∈ sweep H A '' (Ioo (-(π / 2)) 0 ×ˢ ring)
    · obtain ⟨p, hp, rfl⟩ := hq
      rw [hA.twistAfter_sweep h.isPageTurn hp, show sweep H A p = sweep H₀ A p from hH _ _ hp.2,
        hA₀.twistAfter_sweep h₀.isPageTurn hp]
      exact (hH _ _ (hf.mem_ring hp.2)).symm
    · rw [twistAfter_eq_self hq, twistAfter_eq_self (by rwa [← image_sweep_congr hH])]] at hσ
  have hmemU : ∀ {q}, q ∈ D.U ↔ q ∉ cutRing H A := fun {q} => Set.ext_iff.1 hU q
  have hmemZ : ∀ {q}, q ∈ D.Z ↔ q ∈ sweep H A '' (Ioo (-π) 0 ×ˢ ring) := fun {q} =>
    Set.ext_iff.1 hZ q
  obtain ⟨Ψ, hΨ, hΨ0, hΨadd, hΨU, hΨZ⟩ := exists_regluedFlow hD (Θ := fun t y => H t y) h.contMDiff
    h.turn_zero h.map_add fun y hy hz => by
      rw [hσ]
      exact h.eventually_twistAfter_turn hA hf (hmemU.1 hy) (hmemZ.1 hz)
  have hι : ∀ {q}, q ∉ cutRing H A → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι q := fun {q} hq =>
    isLocalDiffeomorphAt_mk hD (hmemU.2 hq)
  have hιo : ∀ {q}, q ∉ cutRing H A → o.PreservesAt o' ι q := fun {q} hq => by
    refine (o.restrictOpens_preserves D.U ⟨q, hmemU.2 hq⟩).of_comp_right (ho' ⟨q, hmemU.2 hq⟩)
      ((hι hq).contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  -- the angle
  let ρ' : D.Space → ℂ := fun x => ρ x.val
  have hρσ : ∀ q, ρ' ⟨D.σ q⟩ = ρ q := fun q => by
    show ρ (D.σ q) = ρ q
    rw [hσ]
    exact hA.angle_twistAfter h.isPageTurn hf q
  -- the tube
  have hTd : ∀ i p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι (T i p) := fun i p => hι (hT i p)
  obtain ⟨L', T', hT'⟩ := Knot.Tube.exists_of_family (fun i p => ι (T i p))
    (fun i p => (hTd i p).contMDiffAt.comp p (T.contMDiff i p))
    (fun i t w => congrArg ι (T.periodic i t w)) (fun i p v w hvw => by
      have hc := fun v => mfderiv_comp_apply p ((hTd i p).contMDiffAt.mdifferentiableAt (by simp))
        ((T.contMDiff i).mdifferentiable (by simp) p) v
      exact T.mfderiv_injective i p (((hTd i p).mfderivToContinuousLinearEquiv (by simp)).injective
        ((hc v).symm.trans (hvw.trans (hc w))))) fun i j s t w w' he =>
          T.injective (congrArg Regluing.Space.val he)
  have hT'a : ∀ i p, T' i p = ι (T i p) := fun i p => congrFun (hT' i) p
  have hL' : ∀ i t, L' i t = ι (L i t) := fun i t => by rw [← T'.core, hT'a, T.core]
  have hLmem : ∀ {q}, ι q ∈ L'.carrier ↔ q ∈ L.carrier := fun {q} => by
    constructor
    · intro hq
      obtain ⟨i, t, ht⟩ := mem_iUnion.1 hq
      exact mem_iUnion.2 ⟨i, t, congrArg Regluing.Space.val ((hL' i t).symm.trans ht)⟩
    · intro hq
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      exact mem_iUnion.2 ⟨i, t, hL' i t⟩
  -- for small times the angle grows with the time
  have hsmall : ∀ {y : M} {O : TopologicalSpace.Opens M}, y ∈ O →
      ∀ᶠ t in 𝓝 0, ∀ s ∈ uIcc 0 t, H s y ∈ O := fun {y O} hy => by
    have h1 : ∀ᶠ s in 𝓝 0, H s y ∈ O :=
      (h.contMDiff_orbit y).continuous.continuousAt.eventually_mem (O.isOpen.mem_nhds (by
        rwa [h.turn_zero]))
    exact ((tendsto_const_nhds (x := (0 : ℝ))).uIcc tendsto_id).eventually
      (eventually_smallSets_forall.2 h1)
  have hloc : ∀ x ∉ L'.carrier, ∀ᶠ t in 𝓝 0, ρ' (Ψ t x) = Circle.exp t * ρ' x := by
    rintro ⟨y⟩ hy
    have hyL : y ∉ L.carrier := fun hc => hy (hLmem.2 hc)
    by_cases hyU : y ∈ D.U
    · filter_upwards [hsmall hyU] with t ht
      rw [hΨU y t ht]
      exact h.angle_turn t hyL
    · have hyZ : y ∈ D.Z := (D.cover y).resolve_left hyU
      filter_upwards [hsmall hyZ] with t ht
      have h1 := hΨZ y t ht
      rw [D.σ_of_notMem y fun hc => hyU hc.1] at h1
      rw [h1, hρσ]
      exact h.angle_turn t hyL
  let H' : ℝ → D.Space ≃ₘ⟮𝓡 3, 𝓡 3⟯ D.Space := fun t =>
    { toFun := Ψ t
      invFun := Ψ (-t)
      left_inv := fun x => by rw [← hΨadd, neg_add_cancel, hΨ0]
      right_inv := fun x => by rw [← hΨadd, add_neg_cancel, hΨ0]
      contMDiff_toFun := hΨ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΨ.comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨L', T', ρ', H', ?_, ?_⟩
  · exact
      { contMDiffAt_angle := by
          rintro ⟨y⟩ hy
          have hyL : y ∉ L.carrier := fun hc => hy (hLmem.2 hc)
          by_cases hyU : y ∈ D.U
          · exact (hι (hmemU.1 hyU)).contMDiffAt_comp_iff.1 (h.contMDiffAt_angle y hyL)
          · have h1 := isLocalDiffeomorphAt_mk_σ hD ((D.cover y).resolve_left hyU)
            have h2 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ' ⟨D.σ y⟩ := h1.contMDiffAt_comp_iff.1 (by
              rw [show ρ' ∘ (fun z => (⟨D.σ z⟩ : D.Space)) = ρ from funext hρσ]
              exact h.contMDiffAt_angle y hyL)
            rwa [D.σ_of_notMem y fun hc => hyU hc.1] at h2
        norm_angle := fun x hx => h.norm_angle x.val fun hc => hx (hLmem.2 hc)
        preservesOrientation := fun i p => by
          rw [hT' i]
          exact (hιo (hT i p)).comp (h.preservesOrientation i p)
            ((hTd i p).contMDiffAt.mdifferentiableAt (by simp))
            ((T.contMDiff_self i).mdifferentiable (by simp) p)
        angle_tube := fun i t w hw => by
          rw [hT'a]
          exact h.angle_tube i t w hw
        contMDiff := hΨ
        map_add := hΨadd
        isPageTurn := by
          have hfix : ∀ t, ∀ x ∈ L'.carrier, Ψ t x = x := by
            rintro t ⟨y⟩ hy
            have hyL : y ∈ L.carrier := hLmem.1 hy
            refine (hΨU y t fun s _ => hmemU.2 fun hc => ?_).trans
              (congrArg ι (h.turn_of_mem t hyL))
            rw [h.turn_of_mem s hyL] at hc
            exact h.notMem_of_mem_cutRing hA hc hyL
          refine ⟨hΨ.continuous, hΨ0, hfix, fun t x hx => ?_⟩
          have hxs : ∀ s, Ψ s x ∉ L'.carrier := fun s hc => hx <| by
            have h1 := hfix (-s) _ hc
            rw [← hΨadd, neg_add_cancel, hΨ0] at h1
            rwa [← h1] at hc
          have hconst : IsLocallyConstant fun s => (Circle.exp (-s) : ℂ) * ρ' (Ψ s x) := by
            refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
            have hc : Tendsto (fun s => s - s₀) (𝓝 s₀) (𝓝 0) := by
              have h1 := (continuous_sub_right s₀).tendsto s₀
              rwa [sub_self] at h1
            filter_upwards [hc.eventually (hloc _ (hxs s₀))] with s hs
            rw [← hΨadd, sub_add_cancel] at hs
            rw [hs, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
            ring_nf
          have h1 := hconst.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ t)
            (mem_univ 0)
          rw [hΨ0, neg_zero, Circle.exp_zero, Circle.coe_one, one_mul] at h1
          show ρ' (Ψ t x) = _
          rw [← h1, ← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel,
            Circle.exp_zero, Circle.coe_one, one_mul]
        turn_tube := by
          intro i p hp u
          rw [hT'a, hT'a, ← h.turn_tube i p hp u]
          refine hΨU (T i p) u fun s _ => hmemU.2 ?_
          rw [h.turn_tube i p hp s]
          exact hT i _ }
  · exact
      { bijective := ⟨fun q r hqr => congrArg Regluing.Space.val hqr, fun x => ⟨x.val, rfl⟩⟩
        isLocalDiffeomorphAt := fun q hq => hι hq
        preservesAt := fun q hq => hιo hq
        tube_apply := hT'a
        angle_apply := fun q => rfl
        turn_apply := fun q t hq => hΨU q t fun s hs => hmemU.2 (hq s hs)
        turn_annulus := fun z hz => by
          have hz' := hf.mem_ring hz
          have hoff : ∀ {s : ℝ} {w : ℂ}, w ∈ ring → Real.cos s ≠ 0 → sweep H A (s, w) ∈ D.U :=
            fun {s w} hw hs => hmemU.2 fun h1 => hs <| by
              have h2 := congrArg Complex.re (h.angle_of_mem_cutRing hA h1)
              rw [hA.angle_sweep h.isPageTurn (p := (s, w)) hw] at h2
              simpa [Circle.coe_exp, Complex.exp_re] using h2
          have h1 : Ψ (π / 4) ⟨sweep H A (-π, z)⟩ = ⟨sweep H A (-(3 * π / 4), z)⟩ := by
            refine (hΨU _ _ fun s hs => ?_).trans ?_
            · rw [uIcc_of_le (by linarith)] at hs
              rw [h.turn_sweep]
              refine hoff hz (ne_of_lt ?_)
              rw [← Real.cos_neg]
              exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hs.2]) (by linarith [hs.1])
            · rw [h.turn_sweep]
              ring_nf
          have h2 : Ψ (π / 2) ⟨sweep H A (-(3 * π / 4), z)⟩ =
              ⟨sweep H A (-(π / 4), f z)⟩ := by
            have hσ1 : D.σ (sweep H A (-(3 * π / 4), z)) = sweep H A (-(3 * π / 4), z) := by
              rw [hσ]
              exact hA.twistAfter_sweep_of_le h.isPageTurn
                ⟨⟨by linarith, by linarith⟩, hz⟩ (by linarith)
            have h3 := hΨZ (sweep H A (-(3 * π / 4), z)) (π / 2) fun s hs => by
              rw [uIcc_of_le (by linarith)] at hs
              rw [h.turn_sweep]
              exact hmemZ.2 ⟨_, ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hz⟩, rfl⟩
            rw [hσ1] at h3
            rw [h3, h.turn_sweep, hσ, hA.twistAfter_sweep h.isPageTurn
              ⟨⟨by linarith, by linarith⟩, hz⟩]
            ring_nf
          have h3 : Ψ (π / 4) ⟨sweep H A (-(π / 4), f z)⟩ = ⟨A (f z)⟩ := by
            refine (hΨU _ _ fun s hs => ?_).trans ?_
            · rw [uIcc_of_le (by linarith)] at hs
              rw [h.turn_sweep]
              exact hoff hz' (Real.cos_pos_of_mem_Ioo
                ⟨by linarith [hs.1], by linarith [hs.2]⟩).ne'
            · rw [h.turn_sweep, add_neg_cancel]
              exact congrArg ι (h.turn_zero _)
          show Ψ π ⟨sweep H A (-π, z)⟩ = _
          rw [show Ψ π = Ψ (π / 4 + (π / 2 + π / 4)) by ring_nf, hΨadd, hΨadd, h1, h2, h3] }

/-- **The twist of an annulus can be removed from an open book.** -/
theorem IsTurnedBook.exists_isUntwisted {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
    {ρ : M → ℂ} {A : ℂ → M} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (h : IsTurnedBook o T ρ H)
    (hA : IsTwistAnnulus o L ρ A) (hT : ∀ i p, T i p ∉ cutRing H A) :
    ∃ (N : Type u) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : CompactSpace N)
      (o' : Manifold.Orientation (𝓡 3) N) (L' : Knot.Link (𝓡 3) N n) (T' : Knot.Tube L')
      (ρ' : N → ℂ) (H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (ι : M → N),
      IsTurnedBook o' T' ρ' H' ∧ IsUntwisted o T ρ H o' T' ρ' H' A ι := by
  obtain ⟨N, i₁, i₂, i₃, i₄, i₅, o', ι, hN⟩ := h.exists_isRetwisted hA isRingTwist_planeUntwist
    isRingTwist_planeTwist planeTwist_planeUntwist planeUntwist_planeTwist
  obtain ⟨L', T', ρ', H', h'⟩ := hN h hA (fun _ _ _ => rfl) hT
  exact ⟨N, i₁, i₂, i₃, i₄, i₅, o', L', T', ρ', H', ι, h'⟩

end FurtherProofs.ContactClass
