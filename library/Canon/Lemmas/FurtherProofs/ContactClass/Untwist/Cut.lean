/-
An open book cut along an annulus of a page and glued again by a twist.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.ReglueFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Untwist.Sweep

/-!
# Cutting an open book along an annulus of a page

The manifold is cut along an annulus of a page and glued again after a twist of the annulus.

## Main definitions

* `FurtherProofs.ContactClass.cutRing H A`: the annulus along which the manifold is cut, a quarter
  turn before the page of `A`.
* `FurtherProofs.ContactClass.twistAfter H A f`: the map `f` of the annulus applied to the pages
  between the cut and the page of `A`.

## Main results

* `FurtherProofs.ContactClass.IsTwistAnnulus.exists_regluing`: the regluing.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

open HeegaardFloer.IsContactDiagram (IsPageTurn)

/-- The map `f` of the plane keeps the norm, is smooth off the origin and moves only points with
norm between `1` and `2`. -/
structure IsRingTwist (f : ℂ → ℂ) : Prop where
  /-- The map keeps the norm. -/
  norm_apply : ∀ z, ‖f z‖ = ‖z‖
  /-- The map fixes the points off the annulus. -/
  apply_eq_self : ∀ z : ℂ, ‖z‖ ≤ 1 ∨ 2 ≤ ‖z‖ → f z = z
  /-- The map is smooth off the origin. -/
  contDiffAt : ∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ ∞ f z

/-- The inverse of the twist of the plane. -/
def planeUntwist (z : ℂ) : ℂ := conj (planeTwist (conj z))

/-- The twist undoes its inverse. -/
theorem planeTwist_planeUntwist (z : ℂ) : planeTwist (planeUntwist z) = z := by
  rw [planeUntwist, planeTwist_conj_planeTwist, Complex.conj_conj]

/-- The inverse of the twist undoes it. -/
theorem planeUntwist_planeTwist (z : ℂ) : planeUntwist (planeTwist z) = z := by
  rw [planeUntwist, planeTwist_conj_planeTwist, Complex.conj_conj]

/-- The twist of the plane is a twist of the annulus. -/
theorem isRingTwist_planeTwist : IsRingTwist planeTwist :=
  ⟨norm_planeTwist, fun _ h => planeTwist_eq_self h, fun _ h => contDiffAt_planeTwist h⟩

/-- The inverse twist of the plane is a twist of the annulus. -/
theorem isRingTwist_planeUntwist : IsRingTwist planeUntwist where
  norm_apply z := by rw [planeUntwist, RCLike.norm_conj, norm_planeTwist, RCLike.norm_conj]
  apply_eq_self z h := by
    rw [planeUntwist, planeTwist_eq_self (by rwa [RCLike.norm_conj]), Complex.conj_conj]
  contDiffAt z h := Complex.conjCLE.contDiff.contDiffAt.comp z
    ((contDiffAt_planeTwist ((map_ne_zero _).2 h)).comp z Complex.conjCLE.contDiff.contDiffAt)

/-- The annulus keeps its points under a twist. -/
theorem IsRingTwist.mem_ring {f : ℂ → ℂ} (hf : IsRingTwist f) {z : ℂ} (hz : z ∈ ring) :
    f z ∈ ring := by
  rwa [ring, mem_ofPred_eq, hf.norm_apply]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The middle of the annulus `A` a quarter turn before its page. -/
def cutRing (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (A : ℂ → M) : Set M :=
  (fun z => sweep H A (-(π / 2), z)) '' {z | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2}

/-- The map `f` of the annulus `A`, on the pages in the quarter turn before the page of `A`. -/
def twistAfter (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (A : ℂ → M) (f : ℂ → ℂ) : M → M :=
  implantMapOn (sweep H A) (Ioo (-(π / 2)) 0 ×ˢ ring) fun p => sweep H A (p.1, f p.2)

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {A : ℂ → M} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {f g : ℂ → ℂ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Points that the annulus does not reach in the last quarter turn are fixed. -/
theorem twistAfter_eq_self {q : M} (hq : q ∉ sweep H A '' (Ioo (-(π / 2)) 0 ×ˢ ring)) :
    twistAfter H A f q = q :=
  implantMapOn_of_notMem _ hq

namespace IsTwistAnnulus

variable (hA : IsTwistAnnulus o L ρ A) (hH : IsPageTurn L ρ fun t => (H t).toHomeomorph)

include hA hH

/-- In the last quarter turn the annulus is moved by the map. -/
theorem twistAfter_sweep {p : ℝ × ℂ} (hp : p ∈ Ioo (-(π / 2)) 0 ×ˢ ring) :
    twistAfter H A f (sweep H A p) = sweep H A (p.1, f p.2) :=
  implantMapOn_apply (hA.injOn_sweep hH (by linarith [Real.pi_pos])) _ hp

/-- Before the last quarter turn the annulus is fixed. -/
theorem twistAfter_sweep_of_le {p : ℝ × ℂ} (hp : p ∈ Ioo (-π) 0 ×ˢ ring) (h : p.1 ≤ -(π / 2)) :
    twistAfter H A f (sweep H A p) = sweep H A p := by
  refine twistAfter_eq_self ?_
  rintro ⟨r, hr, he⟩
  have h1 := hA.injOn_sweep hH (a := -π) (b := 0) (by linarith [Real.pi_pos])
    (show r ∈ Ioo (-π) 0 ×ˢ ring from
      ⟨⟨(neg_le_neg (half_le_self Real.pi_pos.le)).trans_lt hr.1.1, hr.1.2⟩, hr.2⟩) hp he
  subst h1
  exact absurd hr.1.1 (not_lt.2 h)

/-- The map moves the points of the annulus along circles of the annulus. -/
theorem exists_twistAfter_sweep_eq (hf : IsRingTwist f) {p : ℝ × ℂ} (hp : p ∈ Ioo (-π) 0 ×ˢ ring) :
    ∃ z, ‖z‖ = ‖p.2‖ ∧ twistAfter H A f (sweep H A p) = sweep H A (p.1, z) := by
  rcases le_or_gt p.1 (-(π / 2)) with h | h
  · exact ⟨p.2, rfl, hA.twistAfter_sweep_of_le hH hp h⟩
  · exact ⟨f p.2, hf.norm_apply _, hA.twistAfter_sweep hH ⟨⟨h, hp.1.2⟩, hp.2⟩⟩

/-- A map of the annulus and its inverse undo one another. -/
theorem twistAfter_twistAfter (hf : IsRingTwist f) (hgf : ∀ z, g (f z) = z) (q : M) :
    twistAfter H A g (twistAfter H A f q) = q := by
  by_cases hq : q ∈ sweep H A '' (Ioo (-(π / 2)) 0 ×ˢ ring)
  · obtain ⟨p, hp, rfl⟩ := hq
    rw [hA.twistAfter_sweep hH hp, hA.twistAfter_sweep hH (p := (p.1, f p.2))
      ⟨hp.1, hf.mem_ring hp.2⟩, hgf]
  · rw [twistAfter_eq_self hq, twistAfter_eq_self hq]

/-- The map keeps the pages. -/
theorem angle_twistAfter (hf : IsRingTwist f) (q : M) : ρ (twistAfter H A f q) = ρ q := by
  by_cases hq : q ∈ sweep H A '' (Ioo (-(π / 2)) 0 ×ˢ ring)
  · obtain ⟨p, hp, rfl⟩ := hq
    rw [hA.twistAfter_sweep hH hp, hA.angle_sweep hH (p := (p.1, f p.2)) (hf.mem_ring hp.2),
      hA.angle_sweep hH hp.2]
  · rw [twistAfter_eq_self hq]

/-- Off the cut the map is smooth in the coordinates of the sweep. -/
theorem twistAfter_eventuallyEq (hf : IsRingTwist f) {p : ℝ × ℂ} (hp : p ∈ Ioo (-π) 0 ×ˢ ring)
    (hpc : p.1 = -(π / 2) → ‖p.2‖ < 1 ∨ 2 < ‖p.2‖) :
    twistAfter H A f ∘ sweep H A =ᶠ[𝓝 p] sweep H A ∨
      -(π / 2) < p.1 ∧ twistAfter H A f ∘ sweep H A =ᶠ[𝓝 p] fun r => sweep H A (r.1, f r.2) := by
  have hnhds : Ioo (-π) 0 ×ˢ ring ∈ 𝓝 p := (isOpen_Ioo.prod isOpen_ring).mem_nhds hp
  rcases lt_trichotomy p.1 (-(π / 2)) with h | h | h
  · left
    filter_upwards [hnhds, (isOpen_Iio.preimage continuous_fst).mem_nhds h] with r hr hr'
    exact hA.twistAfter_sweep_of_le hH hr (le_of_lt hr')
  · left
    have hO : {r : ℝ × ℂ | ‖r.2‖ < 1 ∨ 2 < ‖r.2‖} ∈ 𝓝 p :=
      ((isOpen_lt continuous_snd.norm continuous_const).union
        (isOpen_lt continuous_const continuous_snd.norm)).mem_nhds (hpc h)
    filter_upwards [hnhds, hO] with r hr hr'
    rcases le_or_gt r.1 (-(π / 2)) with h1 | h1
    · exact hA.twistAfter_sweep_of_le hH hr h1
    · rw [comp_apply, hA.twistAfter_sweep hH ⟨⟨h1, hr.1.2⟩, hr.2⟩,
        hf.apply_eq_self _ (hr'.imp le_of_lt le_of_lt)]
  · refine Or.inr ⟨h, ?_⟩
    filter_upwards [hnhds, (isOpen_Ioi.preimage continuous_fst).mem_nhds h] with r hr hr'
    exact hA.twistAfter_sweep hH ⟨⟨hr', hr.1.2⟩, hr.2⟩

variable (hsm : ∀ x ∉ L.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x)
  (hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)

include hsm hHs

/-- Off the cut the map is smooth. -/
theorem contMDiffAt_twistAfter (hf : IsRingTwist f) {p : ℝ × ℂ} (hp : p ∈ Ioo (-π) 0 ×ˢ ring)
    (hpc : p.1 = -(π / 2) → ‖p.2‖ < 1 ∨ 2 < ‖p.2‖) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (twistAfter H A f) (sweep H A p) := by
  refine (hA.isLocalDiffeomorphAt_sweep hsm hHs hH hp.2).contMDiffAt_comp_iff.1 ?_
  rcases hA.twistAfter_eventuallyEq hH hf hp hpc with h | ⟨-, h⟩
  · exact (hA.contMDiffAt_sweep hHs hp.2).congr_of_eventuallyEq h
  · refine ContMDiffAt.congr_of_eventuallyEq ?_ h
    have hp0 : p.2 ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by norm_num) hp.2.1)
    exact ContMDiffAt.comp (g := sweep H A) p (hA.contMDiffAt_sweep hHs (hf.mem_ring hp.2))
      (contDiffAt_fst.prodMk ((hf.contDiffAt _ hp0).comp p contDiffAt_snd)).contMDiffAt

/-- Off the cut the map has a bijective differential. -/
theorem bijective_mfderiv_twistAfter (hf : IsRingTwist f) (hg : IsRingTwist g)
    (hgf : ∀ z, g (f z) = z) {p : ℝ × ℂ} (hp : p ∈ Ioo (-π) 0 ×ˢ ring)
    (hpc : p.1 = -(π / 2) → ‖p.2‖ < 1 ∨ 2 < ‖p.2‖) :
    Bijective (mfderiv (𝓡 3) (𝓡 3) (twistAfter H A f) (sweep H A p)) := by
  have hF := (hA.contMDiffAt_twistAfter hH hsm hHs hf hp hpc).mdifferentiableAt (by simp)
  obtain ⟨r, hr, hrc, he⟩ : ∃ r ∈ Ioo (-π) 0 ×ˢ ring,
      (r.1 = -(π / 2) → ‖r.2‖ < 1 ∨ 2 < ‖r.2‖) ∧
        twistAfter H A f (sweep H A p) = sweep H A r := by
    rcases hA.twistAfter_eventuallyEq hH hf hp hpc with h | ⟨-, h⟩
    · exact ⟨p, hp, hpc, h.self_of_nhds⟩
    · exact ⟨(p.1, f p.2), ⟨hp.1, hf.mem_ring hp.2⟩, by rwa [hf.norm_apply], h.self_of_nhds⟩
  have hG : MDifferentiableAt (𝓡 3) (𝓡 3) (twistAfter H A g) (twistAfter H A f (sweep H A p)) := by
    rw [he]
    exact (hA.contMDiffAt_twistAfter hH hsm hHs hg hr hrc).mdifferentiableAt (by simp)
  have hc := mfderiv_comp (sweep H A p) hG hF
  rw [show twistAfter H A g ∘ twistAfter H A f = id from
    funext fun q => hA.twistAfter_twistAfter hH hf hgf q, mfderiv_id] at hc
  have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) (twistAfter H A f) (sweep H A p)) := fun v w h => by
    have h1 := fun v => DFunLike.congr_fun hc v
    exact (h1 v).trans ((congrArg _ h).trans (h1 w).symm)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (show
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
      (mfderiv (𝓡 3) (𝓡 3) (twistAfter H A f) (sweep H A p)).toLinearMap))).1 hinj⟩

/-- Off the cut the map keeps the orientation. -/
theorem preservesAt_twistAfter (hf : IsRingTwist f) (hg : IsRingTwist g) (hgf : ∀ z, g (f z) = z)
    {p : ℝ × ℂ} (hp : p ∈ Ioo (-π) 0 ×ˢ ring) (hpc : p.1 = -(π / 2) → ‖p.2‖ < 1 ∨ 2 < ‖p.2‖) :
    o.PreservesAt o (twistAfter H A f) (sweep H A p) := by
  have hid : ∀ {p : ℝ × ℂ}, p ∈ Ioo (-π) 0 ×ˢ ring →
      twistAfter H A f ∘ sweep H A =ᶠ[𝓝 p] sweep H A →
      o.PreservesAt o (twistAfter H A f) (sweep H A p) := fun {p} hp h => by
    refine (o.preservesAt_id _).congr_of_eventuallyEq ?_
    rw [EventuallyEq, ← (hA.isLocalDiffeomorphAt_sweep hsm hHs hH hp.2).map_nhds_eq',
      eventually_map]
    exact h.mono fun r hr => hr.symm
  rcases hA.twistAfter_eventuallyEq hH hf hp hpc with h | ⟨hp1, h⟩
  · exact hid hp h
  -- along a ray of the annulus
  have hp0 : 0 < ‖p.2‖ := by linarith [hp.2.1]
  let γ : ℝ → ℝ × ℂ := fun r => (p.1, r * (p.2 / ‖p.2‖))
  have hn : ∀ r, 0 ≤ r → ‖(γ r).2‖ = r := fun r hr => by
    simp [γ, abs_of_nonneg hr, hp0.ne']
  have hγ : ∀ r ∈ uIcc (3 / 4) ‖p.2‖, γ r ∈ Ioo (-π) 0 ×ˢ ring := fun r hr => by
    have h1 : 3 / 4 ⊓ ‖p.2‖ ≤ r := hr.1
    have h2 : r ≤ 3 / 4 ⊔ ‖p.2‖ := hr.2
    have h3 : 1 / 2 < r := (lt_inf_iff.2 ⟨by norm_num, hp.2.1⟩).trans_le h1
    refine ⟨hp.1, ?_, ?_⟩ <;> rw [hn r (le_trans (by norm_num) h3.le)]
    exacts [h3, h2.trans_lt (sup_lt_iff.2 ⟨by norm_num, hp.2.2⟩)]
  have hγc : ∀ r, (γ r).1 = -(π / 2) → ‖(γ r).2‖ < 1 ∨ 2 < ‖(γ r).2‖ := fun r h =>
    absurd h hp1.ne'
  have hpre : IsPreconnected ((fun r => sweep H A (γ r)) '' uIcc (3 / 4) ‖p.2‖) := by
    refine isPreconnected_uIcc.image _ fun r hr => ?_
    refine (ContinuousAt.comp (g := sweep H A) (hA.contMDiffAt_sweep hHs (hγ r hr).2).continuousAt
      ?_).continuousWithinAt
    exact (by fun_prop : Continuous γ).continuousAt
  have hend : γ ‖p.2‖ = p := Prod.ext rfl (by
    show (‖p.2‖ : ℂ) * (p.2 / ‖p.2‖) = p.2
    rw [mul_div_cancel₀ _ (by exact_mod_cast hp0.ne')])
  have h34 : γ (3 / 4) ∈ Ioo (-π) 0 ×ˢ ring := hγ _ left_mem_uIcc
  have hstart : twistAfter H A f ∘ sweep H A =ᶠ[𝓝 (γ (3 / 4))] sweep H A := by
    rcases hA.twistAfter_eventuallyEq hH hf h34 (hγc _) with h | ⟨-, h⟩
    · exact h
    · have hO : {r : ℝ × ℂ | ‖r.2‖ < 1} ∈ 𝓝 (γ (3 / 4)) :=
        (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by
          rw [mem_ofPred_eq, hn _ (by norm_num)]
          norm_num)
      filter_upwards [h, hO] with r hr hr'
      rw [hr, hf.apply_eq_self _ (Or.inl (le_of_lt hr'))]
  rw [← hend]
  refine Manifold.Orientation.PreservesAt.of_isPreconnected hpre (x₀ := sweep H A (γ (3 / 4)))
    ?_ ?_ (mem_image_of_mem _ left_mem_uIcc) (hid h34 hstart) (mem_image_of_mem _ right_mem_uIcc)
  · rintro _ ⟨r, hr, rfl⟩
    exact (hA.contMDiffAt_twistAfter hH hsm hHs hf (hγ r hr) (hγc r)).of_le (by simp)
  · rintro _ ⟨r, hr, rfl⟩
    exact hA.bijective_mfderiv_twistAfter hH hsm hHs hf hg hgf (hγ r hr) (hγc r)

omit hH hsm in
/-- The cut is compact. -/
theorem isCompact_cutRing : IsCompact (cutRing H A) := by
  have hc : IsCompact {z : ℂ | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} :=
    (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.2
  refine hc.image_of_continuousOn fun z hz => ContinuousAt.continuousWithinAt ?_
  exact ContinuousAt.comp (g := sweep H A) (hA.contMDiffAt_sweep hHs
    ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt (by norm_num)⟩).continuousAt (by fun_prop)

omit hsm hHs in
/-- A point of the sweep is on the cut if its coordinates are. -/
theorem sweep_mem_cutRing_iff {p : ℝ × ℂ} (hp : p ∈ Ioo (-π) 0 ×ˢ ring) :
    sweep H A p ∈ cutRing H A ↔ p.1 = -(π / 2) ∧ 1 ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 := by
  have hπ := Real.pi_pos
  constructor
  · rintro ⟨z, hz, he⟩
    have h1 := hA.injOn_sweep hH (a := -π) (b := 0) (by linarith)
      (show (-(π / 2), z) ∈ Ioo (-π) 0 ×ˢ ring from
        ⟨⟨neg_lt_neg (half_lt_self hπ), neg_lt_zero.2 (div_pos hπ zero_lt_two)⟩, by linarith [hz.1],
            hz.2.trans_lt
            (by norm_num)⟩) hp he
    subst h1
    exact ⟨rfl, hz⟩
  · rintro ⟨h1, h2⟩
    exact ⟨p.2, h2, congrArg (sweep H A) (Prod.ext h1.symm rfl)⟩

/-- **The book cut along an annulus and glued again by the twist.** -/
theorem exists_regluing [T2Space M] [CompactSpace M] (hf : IsRingTwist f) (hg : IsRingTwist g)
    (hgf : ∀ z, g (f z) = z) (hfg : ∀ z, f (g z) = z) :
    ∃ D : Manifold.Regluing M, (D.U : Set M) = (cutRing H A)ᶜ ∧
      (D.Z : Set M) = sweep H A '' (Ioo (-π) 0 ×ˢ ring) ∧ D.σ = twistAfter H A f ∧
      D.IsSmooth (𝓡 3) ∞ ∧ T2Space D.Space ∧ CompactSpace D.Space ∧
      ∀ y ∈ D.U, y ∈ D.Z → o.PreservesAt o D.σ y := by
  have hπ := Real.pi_pos
  have hC := hA.isCompact_cutRing hHs
  have hld : ∀ p ∈ Ioo (-π) 0 ×ˢ ring, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sweep H A) p :=
    fun p hp => hA.isLocalDiffeomorphAt_sweep hsm hHs hH hp.2
  have hcut : ∀ {p}, p ∈ Ioo (-π) 0 ×ˢ ring → sweep H A p ∉ cutRing H A → p.1 = -(π / 2) →
      ‖p.2‖ < 1 ∨ 2 < ‖p.2‖ := fun {p} hp h h1 => by
    by_contra! h2
    exact h ((hA.sweep_mem_cutRing_iff hH hp).2 ⟨h1, h2⟩)
  have hmid : ∀ {z : ℂ}, 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 → (-(π / 2), z) ∈ Ioo (-π) 0 ×ˢ ring := fun hz =>
    ⟨⟨neg_lt_neg (half_lt_self hπ), neg_lt_zero.2 (div_pos hπ zero_lt_two)⟩, lt_of_lt_of_le
        (by norm_num) hz.1,
        hz.2.trans_lt (by norm_num)⟩
  let D : Manifold.Regluing M :=
    { U := ⟨(cutRing H A)ᶜ, hC.isClosed.isOpen_compl⟩
      Z := ⟨sweep H A '' (Ioo (-π) 0 ×ˢ ring),
        isOpen_image_of_isLocalDiffeomorphAt (isOpen_Ioo.prod isOpen_ring) hld⟩
      σ := twistAfter H A f
      τ := twistAfter H A g
      cover := fun y => by
        by_cases hy : y ∈ cutRing H A
        · obtain ⟨z, hz, rfl⟩ := hy
          exact Or.inr ⟨_, hmid hz, rfl⟩
        · exact Or.inl hy
      τ_σ := hA.twistAfter_twistAfter hH hf hgf
      σ_τ := hA.twistAfter_twistAfter hH hg hfg
      σ_mem := by
        rintro _ hU ⟨p, hp, rfl⟩
        obtain ⟨z, hz, he⟩ := hA.exists_twistAfter_sweep_eq hH hf hp
        have hz' : (p.1, z) ∈ Ioo (-π) 0 ×ˢ ring := ⟨hp.1, by rw [hz]; exact hp.2.1,
          by rw [hz]; exact hp.2.2⟩
        rw [he]
        refine ⟨fun hc => hU ?_, _, hz', rfl⟩
        rw [hA.sweep_mem_cutRing_iff hH hz'] at hc
        rw [hA.sweep_mem_cutRing_iff hH hp, ← hz]
        exact hc
      σ_of_notMem := fun y hy => twistAfter_eq_self fun ⟨p, hp, he⟩ => hy <| by
        have hp' : p ∈ Ioo (-π) 0 ×ˢ ring := ⟨⟨(neg_le_neg (half_le_self hπ.le)).trans_lt hp.1.1,
            hp.1.2⟩, hp.2⟩
        refine ⟨fun hc => ?_, p, hp', he⟩
        rw [← he, hA.sweep_mem_cutRing_iff hH hp'] at hc
        exact hp.1.1.ne' hc.1
      continuousOn_σ := by
        rintro _ ⟨hU, p, hp, rfl⟩
        exact (hA.contMDiffAt_twistAfter hH hsm hHs hf hp
          (hcut hp hU)).continuousAt.continuousWithinAt
      continuousOn_τ := by
        rintro _ ⟨hU, p, hp, rfl⟩
        exact (hA.contMDiffAt_twistAfter hH hsm hHs hg hp
          (hcut hp hU)).continuousAt.continuousWithinAt }
  -- a compact neighbourhood of the cut
  let K : Set M :=
    sweep H A '' (Icc (-(3 * π / 4)) (-(π / 4)) ×ˢ {z : ℂ | 3 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 5 / 2})
  let B : Set M :=
    sweep H A '' (Ioo (-(3 * π / 4)) (-(π / 4)) ×ˢ {z : ℂ | 3 / 4 < ‖z‖ ∧ ‖z‖ < 5 / 2})
  have hKbox : Icc (-(3 * π / 4)) (-(π / 4)) ×ˢ {z : ℂ | 3 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 5 / 2} ⊆
      Ioo (-π) 0 ×ˢ ring := fun p hp => ⟨⟨by linarith [hp.1.1], hp.1.2.trans_lt
          (neg_lt_zero.2 (div_pos hπ zero_lt_four))⟩,
    lt_of_lt_of_le (by norm_num) hp.2.1, hp.2.2.trans_lt (by norm_num)⟩
  have hK : IsCompact K := by
    have hc : IsCompact {z : ℂ | 3 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 5 / 2} :=
      (isCompact_closedBall (0 : ℂ) (5 / 2)).of_isClosed_subset
        ((isClosed_le continuous_const continuous_norm).inter
          (isClosed_le continuous_norm continuous_const)) fun z hz => mem_closedBall_zero_iff.2 hz.2
    exact (isCompact_Icc.prod hc).image_of_continuousOn fun p hp =>
      (hld p (hKbox hp)).contMDiffAt.continuousAt.continuousWithinAt
  have hBK : ∀ {h : ℂ → ℂ}, IsRingTwist h → ∀ y ∈ B, twistAfter H A h y ∈ K := by
    rintro h hh _ ⟨p, hp, rfl⟩
    have hp' : p ∈ Icc (-(3 * π / 4)) (-(π / 4)) ×ˢ {z : ℂ | 3 / 4 ≤ ‖z‖ ∧ ‖z‖ ≤ 5 / 2} :=
      ⟨Ioo_subset_Icc_self hp.1, hp.2.1.le, hp.2.2.le⟩
    obtain ⟨z, hz, he⟩ := hA.exists_twistAfter_sweep_eq hH hh (hKbox hp')
    rw [he]
    exact ⟨(p.1, z), ⟨hp'.1, by rw [mem_ofPred_eq, hz]; exact hp'.2⟩, rfl⟩
  have hBo : IsOpen B := isOpen_image_of_isLocalDiffeomorphAt (isOpen_Ioo.prod
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))) fun p hp =>
        hld p (hKbox ⟨Ioo_subset_Icc_self hp.1, hp.2.1.le, hp.2.2.le⟩)
  have hCB : cutRing H A ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨⟨by linarith, by linarith⟩, lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt
        (by norm_num)⟩, rfl⟩
  refine ⟨D, rfl, rfl, rfl, ⟨?_, ?_⟩, D.t2Space fun a b haU haZ hbZ hbU => ?_, ?_, ?_⟩
  · rintro _ hU ⟨p, hp, rfl⟩
    exact hA.contMDiffAt_twistAfter hH hsm hHs hf hp (hcut hp hU)
  · rintro _ hU ⟨p, hp, rfl⟩
    exact hA.contMDiffAt_twistAfter hH hsm hHs hg hp (hcut hp hU)
  · refine ⟨Kᶜ, B, hK.isClosed.isOpen_compl, hBo, fun h => haZ ?_, hCB (not_not.1 hbU),
      fun b' hb' _ _ h => h (hBK hf b' hb')⟩
    exact image_mono hKbox h
  · refine D.compactSpace (K₁ := Bᶜ) (K₂ := K) hBo.isClosed_compl.isCompact hK
      (compl_subset_compl.2 hCB) (image_mono hKbox) fun y => ?_
    by_cases hy : y ∈ B
    · exact Or.inr (hBK hg y hy)
    · exact Or.inl hy
  · rintro _ hU ⟨p, hp, rfl⟩
    exact hA.preservesAt_twistAfter hH hsm hHs hf hg hgf hp (hcut hp hU)

end IsTwistAnnulus

end FurtherProofs.ContactClass
