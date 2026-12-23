/-
The existence of one more handle of a planar handlebody, beyond a banded point.
-/
import Canon.Bridge.Proofs.BHMV.LagrangianExists
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchLevels
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.PointDisc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Arch
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.HoleChart
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.RimCoordinates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.Shell

/-!
# The existence of one more handle

A planar handlebody grows beyond its rim, round a hole next to a banded point.  The collar of its
boundary is continued outside.  Its lines over the banded point sweep out a chart at the rim, in
which the hole lies, and they make up a cylinder which contains the growth.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_arch`: the larger handlebody.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Filter Metric
open Canon.Skein.LineKink (Space)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- The changed coordinate leaves the points above the hole outside the hole. -/
theorem le_holeDist_of_monotone {f : ℝ → ℝ} (hf : Monotone f)
    (hfi : ∀ t ∈ Icc (-(13 / 2) : ℝ) 3, f t = t) {x y : ℝ} (hy : -(3 / 2) ≤ y)
    (h : 21 / 20 ≤ holeDist (x, y)) : -(3 / 2) ≤ f y ∧ 21 / 20 ≤ holeDist (x, f y) := by
  rcases le_total y 3 with h1 | h1
  · rw [hfi y ⟨by linarith, h1⟩]
    exact ⟨hy, h⟩
  · have h2 := hf h1
    rw [hfi 3 ⟨by norm_num, le_rfl⟩] at h2
    exact ⟨by linarith, show 21 / 20 ≤ (x - 3) ^ 2 + f y ^ 2 by nlinarith [sq_nonneg (x - 3)]⟩

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {nV nE : ℕ} {G : Skein.StripGraph F nV nE}
  {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ}

/-- **A planar handlebody has one more handle beyond a banded point.** -/
theorem IsFlatPresentation.exists_arch (hκ : IsFlatPresentation G o point P H κ)
    (hlev : ∃ d : ℝ, 0 < d ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      Manifold.halfLineCoord q.1 < d →
      |(κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, q.2))).2| < d →
        (κ (H.toBordismB.outCollar q)).2 =
          (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, q.2))).2)
    (i : Fin P.count) {ρ : F → ℝ} (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (hρc : ∀ c, IsCompact {x | c ≤ ρ x})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) :
    Nonempty (Arch o P i ρ κ) := by
  obtain ⟨β, δ, hδ, hβ, hβi, hβo, hβκ, hβr, hβv⟩ := hκ.exists_levelBicollar hlev
  have hβρ : ∀ p : ℝ × S.surface.carrier, |p.1| < δ → ((β p).2 ^ 2 ≤ ρ (β p).1 ↔ 0 ≤ p.1) :=
    fun p hp => by rw [← hβr p hp, hr]; rfl
  obtain ⟨δ', hδ', hlevel⟩ := hκ.level
  have hβ0 : ∀ y, β (0, y) = κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, y)) := fun y =>
    hβκ 0 le_rfl hδ y
  have hint : ∀ t ∈ Icc (-1 : ℝ) 1, (β (0, P.interval i t)).2 = 0 := fun t ht => by
    rw [hβ0]
    exact hlevel i 0 ⟨le_rfl, hδ'⟩ t ht
  obtain ⟨γ, ε₀, hε₀, hγ₀, hγi⟩ :=
    exists_rimStrip hρ (fun x hx => h0 x hx.le) hδ hβ hβv hβρ P i hint
  obtain ⟨d, hd, hdi, hdP⟩ := exists_pointDisc P i
  have hO : IsOpen (d '' ball 0 1) := hd.isOpenMap _ isOpen_ball
  obtain ⟨ε₁, hε₁, hγd⟩ := exists_abs_lt_of_isOpen (hO.preimage hγ₀.contMDiff.continuous)
    fun t ht => by
      show γ t ∈ d '' ball 0 1
      rw [hγi t ht]
      exact hdP t ht
  set ε := min ε₀ ε₁ with hε
  have hε0 : 0 < ε := lt_min hγ₀.pos hε₁
  have hεδ : ε ≤ δ := (min_le_left _ _).trans hε₀
  have hγ : IsRimStrip ρ β γ ε := hγ₀.mono hε0 (min_le_left _ _)
  have hγO : ∀ t, |t| < 1 + ε → γ t ∈ d '' ball 0 1 := fun t ht =>
    hγd t (ht.trans_le (by linarith [min_le_right ε₀ ε₁]))
  replace hβi : InjOn β {p | |p.1| < ε} := hβi.mono fun p hp => lt_of_lt_of_le hp hεδ
  obtain ⟨θ, hθ, hθ', hθ0, hθε, hμ⟩ := exists_isOuterCylinder hκ.injective hε0
    (fun p hp => hβ p (hp.trans_le hεδ)) hβi
    (fun p hp => hβo p (hp.trans_le hεδ)) (fun s hs hs' => hβκ s hs (hs'.trans_le hεδ))
    (fun p hp => hβr p (hp.trans_le hεδ))
  have hθm : StrictMono θ := strictMono_of_deriv_pos hθ'
  have hθ1 : 0 < θ 1 := hθ0 ▸ hθm one_pos
  have hθ1ε : θ 1 < ε := (abs_lt.1 (hθε 1)).2
  obtain ⟨c₀, hc₀, hshell⟩ := hκ.exists_shell hρ hr hρc h0 hθ1
    (fun p hp => hβ p (hp.trans (hθ1ε.trans_le hεδ))) hβ0
    (fun p hp => hβr p (hp.trans (hθ1ε.trans_le hεδ)))
  obtain ⟨e, he, hshadow⟩ := hγ.exists_shadow (fun p hp => hβ p (hp.trans_le hεδ)) hO hγO
  obtain ⟨c, g, σ, hc, hcc, hg, hgi, hgγ, hgt, hσ, hσ', hσ4, hσb, hR, hRc, hRn, hRf⟩ :=
    hγ.exists_rimChart hρ.continuous hβi (s₁ := min (θ 1) e) (c₁ := min (c₀ / 3) (e ^ 2 / 2))
      (lt_min hθ1 he) (lt_min (by positivity) (by positivity))
  have hσm : StrictMono σ := strictMono_of_deriv_pos hσ'
  set R : ℝ × ℝ → F := fun q => (β (σ q.2, g q.1)).1 with hRd
  have hRβ : ∀ x s, |s| < ε → β (s, g x) = ((β (s, g x)).1, 0) := fun x s hs => by
    obtain ⟨t, ht, hxt⟩ := hgγ x
    refine Prod.ext rfl ?_
    rw [hxt]
    exact hγ.level t s (ht.trans_lt (by linarith)) hs
  obtain ⟨v, f, hv, hf, hv0, hvc, hvf, hfc, hfr, hlt, hfh, hfo⟩ :=
    hR.exists_holeFunctions hρ hρc h0 hc fun x y hy =>
      hRn x (σ y) (hσm.monotone hy) ((le_abs_self _).trans_lt (hσb y).2)
  have hfc0 : f (R (3, 0)) < 0 := hfh (3, 0) (by norm_num [holeDist])
  have hvn : ∀ x, 0 ≤ v x := fun x => by
    by_cases hx : x = R (3, 0)
    · rw [hx, hvc]
    · exact (hv0 x hx).le
  have hsh : ∀ q : F × ℝ, q.2 ^ 2 * v q.1 ≤ f q.1 → q.2 ^ 2 - ρ q.1 ≤ c := fun q hq => by
    by_contra h
    exact absurd (hlt q.1 q.2 (by linarith)) hq.not_gt
  have hcc₀ : c ≤ c₀ / 3 := hcc.trans (min_le_left _ _)
  have hce : c ≤ e ^ 2 / 2 := hcc.trans (min_le_right _ _)
  have hsq : ∀ q : F × ℝ, q.2 ^ 2 ≤ ρ q.1 → q.2 ^ 2 * v q.1 < f q.1 := fun q hq => by
    obtain ⟨h1, h2⟩ := hvf q.1 ((sq_nonneg _).trans hq)
    rw [h1, h2]
    linarith
  -- the cylinder
  have hline : ∀ p : ℝ × S.surface.carrier, -θ 1 < p.1 → p.1 < 0 →
      ∃ z, ((cylinderDiffeomorph S.surface z).1 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ outerMap β θ z = β p :=
    fun p h1 h2 => by
    obtain ⟨u, hu, hup⟩ := intermediate_value_Ioo zero_le_one hθ.continuous.continuousOn
      (show -p.1 ∈ Ioo (θ 0) (θ 1) from ⟨by rw [hθ0]; linarith, by linarith⟩)
    refine ⟨(cylinderDiffeomorph S.surface).symm (⟨u, hu.1.le, hu.2.le⟩, p.2), ?_, ?_⟩
    · rw [Diffeomorph.apply_symm_apply]
      exact hu
    · rw [outerMap, Diffeomorph.apply_symm_apply]
      exact congrArg β (Prod.ext (by simp [hup]) rfl)
  set h : F × ℝ → ℝ := fun q => q.2 ^ 2 * v q.1 - f q.1 with hh
  have hhs : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ h :=
    ((contMDiff_snd.pow 2).mul (hv.comp contMDiff_fst)).sub (hf.comp contMDiff_fst)
  have hhr : ∀ q, h q = 0 → mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) h q ≠ 0 := fun q hq => by
    have hx : q.1 ≠ R (3, 0) := fun hx => by
      have h1 : q.2 ^ 2 * v q.1 - f q.1 = 0 := hq
      rw [hx, hvc] at h1
      linarith
    exact mfderiv_sq_mul_sub_ne_zero hv hf (hv0 _ hx) (hfr _ hx) hq
  have hbij : ∀ y, Bijective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y) := fun y => by
    obtain ⟨A, hA, -⟩ := hκ.preserves y
    rw [← show (A : _ → _) = _ from funext hA]
    exact A.bijective
  have hin : ∀ y, h (outerMap β θ ((cylinder S.surface).inEnd y)) = -(4 * c) := fun y => by
    rw [outerMap_inEnd, hθ0, neg_zero, hβ0]
    set w := H.toBordismB.outCollar (Manifold.halfLineMk 0, y) with hw
    have h1 : (κ w).2 ^ 2 ≤ ρ (κ w).1 := hr.subset (mem_range_self w)
    have h2 : ρ (κ w).1 ≤ (κ w).2 ^ 2 := by
      rw [← not_lt, ← isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hbij hρ hr h0,
        ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, not_not]
      exact H.toBordismB.boundary_eq.superset (Or.inr ⟨(Manifold.halfLineMk 0, y),
        Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
    obtain ⟨h3, h4⟩ := hvf (κ w).1 ((sq_nonneg _).trans h1)
    show (κ w).2 ^ 2 * v (κ w).1 - f (κ w).1 = _
    rw [h3, h4]
    linarith
  have hθ1' : |(-θ 1)| < ε := by rwa [abs_neg, abs_of_pos hθ1]
  have hout : ∀ y, 0 < h (outerMap β θ ((cylinder S.surface).outEnd y)) := fun y => by
    rw [outerMap_outEnd]
    by_contra h2
    have h3 : (β (-θ 1, y)).2 ^ 2 - ρ (β (-θ 1, y)).1 ≤ c₀ :=
      (hsh _ (sub_nonpos.1 (not_lt.1 h2))).trans (hcc₀.trans (by linarith))
    rcases hshell _ h3 with h3 | ⟨p, h5, h6, h7⟩
    · exact absurd ((hβr (-θ 1, y) (hθ1'.trans_le hεδ)).1 h3) (not_le.2 (neg_lt_zero.2 hθ1))
    · have h8 : |p.1| < ε := abs_lt.2 ⟨by linarith, by linarith⟩
      exact h5.ne' (congrArg Prod.fst (hβi h8 hθ1' h7))
  obtain ⟨T, D, C, l₁, l₂, hl, hl₁, hl₂, ho₁, -, hr₁, hr₂⟩ :=
    hμ.exists_cut hhs hhr (by positivity) hin hout
  obtain ⟨L, hL⟩ := T.exists_isLagrangianB
  obtain ⟨B, hB, -⟩ := id hL
  let T' : ExtendedSurface := ⟨T, L, hL⟩
  let D' : ExtendedBordismB S T' := ⟨D, 0⟩
  let C' : ExtendedBordismB T' S :=
    ⟨C, B.maslovIndexB (D.pushLagrangian S.lagrangian) L (C.pullLagrangian S.lagrangian)⟩
  have hgl : D'.IsGluing C' (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      l₁ l₂ := ⟨hl, B, hB, by
    show (0 : ℤ) = 0 + _ - _
    rw [zero_add, sub_self]⟩
  have hlevel_lt : ∀ w, ((cylinderDiffeomorph S.surface (l₁ w)).1 : ℝ) < 1 := fun w => by
    refine lt_of_le_of_ne (cylinderDiffeomorph S.surface (l₁ w)).1.2.2 fun he => ?_
    have h2 := hout (cylinderDiffeomorph S.surface (l₁ w)).2
    rw [outerMap_outEnd] at h2
    have h3 : h (outerMap β θ (l₁ w)) ≤ 0 := hr₁.subset (mem_range_self w)
    rw [outerMap, he] at h3
    exact h2.not_ge h3
  have hunion : {q | q.2 ^ 2 * v q.1 ≤ f q.1} = range κ ∪ outerMap β θ '' range l₁ := by
    refine Subset.antisymm (fun q hq => ?_) (union_subset ?_ ?_)
    · rcases hshell q ((hsh q hq).trans (hcc₀.trans (by linarith))) with h1 | ⟨p, h1, h2, rfl⟩
      · exact Or.inl h1
      · obtain ⟨z, -, hz⟩ := hline p h1 h2
        refine Or.inr ⟨z, hr₁.superset ?_, hz⟩
        show h (outerMap β θ z) ≤ 0
        rw [hz]
        exact sub_nonpos.2 hq
    · intro q hq
      exact (hsq q (hr.subset hq)).le
    · rintro _ ⟨z, hz, rfl⟩
      have h1 : h (outerMap β θ z) ≤ 0 := hr₁.subset hz
      exact sub_nonpos.1 h1
  -- the coordinates
  have hRμ : ∀ x y t, y < 4 → t ^ 2 < 2 * c → ∃ z, ((cylinderDiffeomorph S.surface z).1 : ℝ) ∈
      Ioo (0 : ℝ) 1 ∧ outerMap β θ z = (R (x, y), t) := fun x y t hy ht => by
    have h1 : ρ (R (x, y)) < 0 := hR.neg_iff.2 hy
    have h2 : -(c₀ / 3) < ρ (R (x, y)) := (neg_le_neg (min_le_left _ _)).trans_lt (hRc x y)
    rcases hshell (R (x, y), t) (show t ^ 2 - ρ (R (x, y)) ≤ c₀ by linarith) with
      h4 | ⟨q, h4, h5, h6⟩
    · have h5 : t ^ 2 ≤ ρ (R (x, y)) := hr.subset h4
      exact absurd (h5.trans_lt h1) (sq_nonneg t).not_gt
    · exact h6 ▸ hline q h4 h5
  obtain ⟨Φ, f₁, w, hΦe, hΦI, hΦ, hf₁, hf₁', hf₁i, hf₁I, hwi, hw0, hw2, hwn, hwf⟩ :=
    hμ.exists_slabCoordinates hR.isLocalDiffeomorph hR.injective hc hRμ
  have hf₁m : StrictMono f₁ := strictMono_of_deriv_pos hf₁'
  -- the lines of the cylinder in the coordinates
  have hθn : ∀ u, |(-θ u)| < ε := fun u => by
    rw [abs_neg]
    exact hθε u
  have hΦO : ∀ p, (cylinderDiffeomorph S.surface (Φ p)).2 ∈ d '' ball 0 1 := fun p => by
    obtain ⟨t, ht, hxt⟩ := hgγ (p 0)
    obtain ⟨q, hq, hqO, hqe⟩ := hshadow t ht (σ (f₁ (p 1))) (w (p 2))
      ((hσb _).1.trans_le (min_le_right _ _)) (abs_lt_of_sq_lt_sq ((hw2 _).trans_le (by linarith))
        he.le)
    have h1 : β q = β (-θ (cylinderDiffeomorph S.surface (Φ p)).1, _) :=
      (hqe.trans (by rw [← hxt])).trans (hΦ p).symm
    rw [← congrArg Prod.snd (hβi hq (hθn _) h1)]
    exact hqO
  obtain ⟨τ, hτ, hτm, hτI, hτθ⟩ := exists_archLevel hθ hθ' hθ0 hσ hσ' hσ4
    (fun y => (hσb y).1.trans_le (min_le_left _ _)) hf₁ hf₁' (by norm_num : (7 / 2 : ℝ) < 4) hf₁I
  obtain ⟨u₀, u₁, hu₀, hu₁, hτr⟩ := id hτI
  have hτp : ∀ v, 0 < τ v := fun v => hu₀.trans (hτr.subset (mem_range_self v)).1
  obtain ⟨y, hy, hy', hyθ⟩ := exists_archPlace hθ hθ' hθ0 hσ hσ' hσ4 (hτp (-(13 / 2)))
    ((hτθ _).trans (by rw [hf₁i _ ⟨le_rfl, by norm_num⟩]))
  have hgi' : ∀ t ∈ Icc (-1 : ℝ) 1, g (3 + 3 / 2 * t) = P.interval i t := fun t ht =>
    (hgt t ht).trans (hγi t ht)
  have hcyl : ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, (cylinderDiffeomorph S.surface z).2 = P.interval i t →
      ∀ y, σ y = -θ (cylinderDiffeomorph S.surface z).1 →
        outerMap β θ z = (R (3 + 3 / 2 * t, y), 0) := fun z t ht hz y hy => by
    rw [outerMap, hz, ← hy, ← hgi' t ht]
    exact hRβ _ _ (hσb y).2
  have hcyl' : ∀ z x y, outerMap β θ z = (R (x, y), 0) →
      σ y = -θ (cylinderDiffeomorph S.surface z).1 ∧ (cylinderDiffeomorph S.surface z).2 = g x :=
    fun z x y h => by
    have h1 := hβi (hσb y).2 (hθn _) ((hRβ x _ (hσb y).2).trans h.symm)
    exact ⟨congrArg Prod.fst h1, (congrArg Prod.snd h1).symm⟩
  have hcyl0 : ∀ z, ∀ t ∈ Icc (-1 : ℝ) 1, (cylinderDiffeomorph S.surface z).2 = P.interval i t →
      outerMap β θ z = ((β (-θ (cylinderDiffeomorph S.surface z).1, g (3 + 3 / 2 * t))).1, 0) :=
    fun z t ht hz => by
    rw [outerMap, hz, ← hgi' t ht]
    exact hRβ _ _ (hθn _)
  have hr₁' : range l₁ = {z | (outerMap β θ z).2 ^ 2 * v (outerMap β θ z).1 ≤
      f (outerMap β θ z).1} := by
    rw [hr₁]
    ext z
    exact sub_nonpos (a := (outerMap β θ z).2 ^ 2 * v (outerMap β θ z).1)
  have hr₂' : range l₂ = {z | f (outerMap β θ z).1 ≤
      (outerMap β θ z).2 ^ 2 * v (outerMap β θ z).1} := by
    rw [hr₂]
    ext z
    exact sub_nonneg (a := (outerMap β θ z).2 ^ 2 * v (outerMap β θ z).1)
  have hdoor : IsDoorChart P i (range l₁) (range l₂) Φ τ (1 / 20) := by
    refine ⟨hΦe, hΦI, fun p h2 hp0 hp1 hp hm => ?_, fun p hp hm => ?_, hτm, hτ, hτI,
      fun t ht u => ?_, fun p t ht hp => ?_, fun t ht z hz => ⟨fun hu hm => ?_, fun hu hm => ?_⟩⟩
    · have h3 : 0 ≤ h (outerMap β θ (Φ p)) := hr₂.subset hm
      rw [hΦ] at h3
      obtain ⟨h4, h5⟩ := le_holeDist_of_monotone hf₁m.monotone hf₁i hp1 (x := p 0) (by
        rw [show (21 / 20 : ℝ) = 1 + 1 / 20 by norm_num]
        exact hp)
      exact absurd (hfo _ _ h4 h5 (hwn _ ⟨h2.1, h2.2.trans (by norm_num)⟩))
        (not_lt.2 (sub_nonneg.1 h3))
    · have h3 : h (outerMap β θ (Φ p)) ≤ 0 := hr₁.subset hm
      rw [hΦ] at h3
      refine absurd ?_ (not_lt.2 (sub_nonpos.1 h3))
      show f (R (p 0, f₁ (p 1))) < w (p 2) ^ 2 * v (R (p 0, f₁ (p 1)))
      have h4 : ρ (R (p 0, f₁ (p 1))) < 0 := hR.neg_iff.2 ((hf₁I _).2.trans (by norm_num))
      rcases hp with hp | hp | hp | hp
      · have h6 : p 1 ∈ Icc (-1 : ℝ) 1 := mem_Icc_of_holeDist_le (z := (p 0, p 1)) hp
        rw [hf₁i _ ⟨by linarith [h6.1], by linarith [h6.2]⟩]
        exact (hfh (p 0, p 1) hp).trans_le (mul_nonneg (sq_nonneg _) (hvn _))
      · exact hlt _ _ (by linarith [hwf _ (Or.inl hp)])
      · exact hlt _ _ (by linarith [hwf _ (Or.inr hp)])
      · have h6 := hf₁m.monotone hp
        rw [hf₁i (-(11 / 2)) ⟨by norm_num, by norm_num⟩] at h6
        have h7 : ρ (R (p 0, f₁ (p 1))) < -c :=
          hRf (p 0) (σ (f₁ (p 1))) (abs_lt.1 (hσb _).2).1 (hσm.monotone h6)
        exact hlt _ _ (by linarith [sq_nonneg (w (p 2))])
    · have h1 : outerMap β θ (Φ !₂[3 + 3 / 2 * t, u, 1 / 2]) = (R (3 + 3 / 2 * t, f₁ u), 0) := by
        rw [hΦ]
        exact Prod.ext rfl hw0
      obtain ⟨h2, h3⟩ := hcyl' _ _ _ h1
      exact ⟨hθm.injective (by rw [hτθ, h2, neg_neg]), h3.trans (hgi' t ht)⟩
    · have h1 : w (p 2) = 0 := congrArg Prod.snd ((hΦ p).symm.trans (hcyl0 _ t ht hp))
      exact ⟨hgi ((hcyl' _ _ _ ((hΦ p).trans (Prod.ext rfl h1))).2.symm.trans
        (hp.trans (hgi' t ht).symm)), hwi (h1.trans hw0.symm)⟩
    · have h1 : 0 ≤ h (outerMap β θ z) := hr₂.subset hm
      have h2 := hθm.monotone hu
      rw [hτθ, hf₁i _ ⟨by norm_num, by norm_num⟩] at h2
      have h3 := hθm.monotone (cylinderDiffeomorph S.surface z).1.2.1
      rw [hθ0] at h3
      obtain ⟨b, hb, hbσ⟩ := intermediate_value_Icc (by norm_num : (3 / 2 : ℝ) ≤ 4)
        hσ.continuous.continuousOn (show -θ (cylinderDiffeomorph S.surface z).1 ∈
          Icc (σ (3 / 2)) (σ 4) from ⟨by linarith, by rw [hσ4]; linarith⟩)
      rw [hcyl z t ht hz b hbσ] at h1
      exact absurd (hfo (3 + 3 / 2 * t, b) 0 (by linarith [hb.1]) (le_holeDist_of_le _ hb.1)
        (by rw [zero_pow two_ne_zero]; positivity)) (not_lt.2 (sub_nonneg.1 h1))
    · have h1 : h (outerMap β θ z) ≤ 0 := hr₁.subset hm
      have h2 := hθm.monotone hu
      rw [hτθ, hf₁i _ ⟨by norm_num, by norm_num⟩] at h2
      have h3 := hRf (3 + 3 / 2 * t) (-θ (cylinderDiffeomorph S.surface z).1)
        (abs_lt.1 (hθn _)).1 (by linarith)
      rw [hcyl0 z t ht hz] at h1
      exact absurd (hlt _ 0 (by rw [zero_pow two_ne_zero]; linarith)) (not_lt.2 (sub_nonpos.1 h1))
  refine ⟨⟨R, v, f, T', D', C', l₁, l₂, outerMap β θ, Φ, τ, hR, fun t ht => ?_, hv, hf, hv0, hvc,
    hfh (3, 0) (by norm_num [holeDist]), hfc, hfr, hsq, fun z hz hz' => ?_, hgl, hl₁, hl₂, ho₁, hμ,
    hr₁', hr₂',
    hlevel_lt, hunion, hdoor, ⟨d, hd, hdi, hΦO⟩, ⟨y, hy, hy', ?_, fun u hu => ?_,
      fun z t ht hz hu => hcyl z t ht hz _ (hyθ _ ⟨(cylinderDiffeomorph S.surface z).1.2.1, hu⟩)⟩⟩⟩
  · rw [← hβ0, ← hgi' t ht]
    exact (congrArg (fun s => β (s, g (3 + 3 / 2 * t))) hσ4.symm).trans (hRβ _ _ (hσb 4).2)
  · have h1 := hfo z 0 hz hz' (by rw [zero_pow two_ne_zero]; positivity)
    rwa [zero_pow two_ne_zero, zero_mul] at h1
  · exact hσm.injective ((hyθ 0 ⟨le_rfl, (hτp _).le⟩).trans (by rw [hθ0, neg_zero, hσ4]))
  · exact hσm.injective ((hyθ (τ u) ⟨(hτp u).le, hτm.antitone hu.1⟩).trans
      (by rw [hτθ, neg_neg, hf₁i u hu]))

end FurtherTheorems.GraphLikeBasis
