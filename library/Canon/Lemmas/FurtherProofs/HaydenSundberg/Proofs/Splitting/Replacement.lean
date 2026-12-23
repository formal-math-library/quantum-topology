/-
Any two spheres which separate the same points are joined by a chain of disjoint ones.
-/
import Canon.Bridge.Proofs.KneserMilnor.Uniqueness.InnermostCut
import Canon.Lemmas.HandleCalculus.Proofs.Extension.SphereSystem
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Splitting.Parallel

/-!
# Chains of separating spheres

Let `X` and `Y` be smooth spheres in an open part of the three-sphere, and let both separate two
points of the rest.  Then `Y` is joined to `X` by a chain of such spheres in which neighbours are
disjoint.  For this `Y` is made the zero set of a function and cut along innermost discs of `X`
until it misses a parallel level of `X`; the two points stay on different sides, so after every
cut some sphere of the zero set separates them, and it misses a level of one before the cut.

## Main results

* `FurtherProofs.HaydenSundberg.image_core_mem`
-/

open Set Metric Filter Function Topology Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.HaydenSundberg

open HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private instance : PreconnectedSpace S3 := Subtype.preconnectedSpace
  (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp)) 0 1)

/-- A bicollared sphere of the three-sphere has two sides. -/
private theorem exists_sides {c : S2 × ℝ → S3} (hc : IsOpenEmbedding c) :
    ∃ A B : Set S3, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧ A ∪ B = (core c)ᶜ ∧ IsPreconnected A ∧
      IsPreconnected B ∧ (∀ v t, 0 < t → c (v, t) ∈ A) ∧ ∀ v t, t < 0 → c (v, t) ∈ B :=
  KneserMilnor.exists_sides hc
    (KneserMilnor.not_isPreconnected_compl_sphere_of_homeomorph (Homeomorph.refl S3) hc)

/-- Points on different sides of a set are separated by it. -/
private theorem separates_of_sides {X : Type*} [TopologicalSpace X] {S A B : Set X}
    (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B) (hu : Sᶜ ⊆ A ∪ B) {x y : X}
    (h : x ∈ A ∧ y ∈ B ∨ x ∈ B ∧ y ∈ A) : Separates S x y := by
  intro W hW hx hy
  by_contra hne
  have hsub : W ⊆ A ∪ B := fun z hz => hu fun hzS => hne ⟨z, hz, hzS⟩
  rcases hW.subset_or_subset hA hB hd hsub with h' | h' <;> rcases h with h | h
  exacts [disjoint_left.1 hd (h' hy) h.2, disjoint_left.1 hd (h' hx) h.1,
    disjoint_left.1 hd h.1 (h' hx), disjoint_left.1 hd h.2 (h' hy)]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {h : N → ℝ} {ι : N → S3} {x y : S3}

/-- The set `A` is where the function `h` of an open part of the three-sphere is positive, and `B`
where it is negative, both continued over the rest of the three-sphere. -/
private structure IsSignPair (ι : N → S3) (h : N → ℝ) (A B : Set S3) : Prop where
  isOpen : IsOpen A
  isOpen' : IsOpen B
  disjoint : Disjoint A B
  mem_iff : ∀ p, ι p ∈ A ↔ 0 < h p
  mem_iff' : ∀ p, ι p ∈ B ↔ h p < 0
  mem_or : ∀ z ∉ range ι, z ∈ A ∨ z ∈ B

/-- If the zeros of a sphere system lie between two points, one of its spheres separates them. -/
private theorem exists_separates (o : Canon.ManifoldOrientation (𝓡 3) N)
    (hh : KneserMilnor.IsSphereSystem h) (hι : IsOpenEmbedding ι) {A B : Set S3}
    (hs : IsSignPair ι h A B) (hxy : x ∈ A ∧ y ∈ B ∨ x ∈ B ∧ y ∈ A) (hxι : x ∉ range ι)
    (hyι : y ∉ range ι) :
    ∃ p, h p = 0 ∧ Separates (ι '' connectedComponentIn {q | h q = 0} p) x y := by
  classical
  let 𝒞 := {S | ∃ p, h p = 0 ∧ connectedComponentIn {q | h q = 0} p = S}
  have : Fintype 𝒞 := hh.finite_spheres.fintype
  have hside : ∀ S : 𝒞, ∃ (c : S2 × ℝ → N) (P Q : Set S3), IsSphereChart c ∧ core c = S ∧
      (∀ v t, (0 < h (c (v, t)) ↔ 0 < t) ∧ (h (c (v, t)) = 0 ↔ t = 0)) ∧ IsOpen P ∧ IsOpen Q ∧
      Disjoint P Q ∧ P ∪ Q = (ι '' S)ᶜ ∧ (∀ v t, 0 < t → ι (c (v, t)) ∈ P) ∧
      ∀ v t, t < 0 → ι (c (v, t)) ∈ Q := by
    rintro ⟨_, p, hp, rfl⟩
    obtain ⟨c, hc, hcC, hsign⟩ := exists_sphereChart_of_isSphereSystem o hh hp
    obtain ⟨P, Q, hP, hQ, hd, hu, -, -, hPc, hQc⟩ := exists_sides (hι.comp hc.isOpenEmbedding)
    refine ⟨c, P, Q, hc, hcC, hsign, hP, hQ, hd, ?_, hPc, hQc⟩
    exact hu.trans (congrArg compl ((range_comp ι fun v => c (v, 0)).trans (congrArg (ι '' ·) hcC)))
  choose c P Q hc hcS hsign hP hQ hPQ hu hPc hQc using hside
  let s : 𝒞 → S3 → ℤ := fun S z => if z ∈ P S then 1 else -1
  let G : S3 → ℤ := fun z => (if z ∈ A then 1 else -1) * ∏ S, s S z
  -- a side is locally constant off its sphere
  have hlc : ∀ S : 𝒞, ∀ z ∉ ι '' (S : Set N), ∀ᶠ w in 𝓝 z, s S w = s S z := fun S z hz => by
    rcases (hu S).superset hz with h' | h'
    · filter_upwards [(hP S).mem_nhds h'] with w hw
      simp only [s, if_pos hw, if_pos h']
    · filter_upwards [(hQ S).mem_nhds h'] with w hw
      simp only [s, if_neg fun h => disjoint_left.1 (hPQ S) h hw,
        if_neg fun h => disjoint_left.1 (hPQ S) h h']
  have hzero : ∀ S : 𝒞, ∀ p ∈ (S : Set N), h p = 0 := by
    rintro ⟨_, q, hq, rfl⟩ p hp
    exact connectedComponentIn_subset {q | h q = 0} _ hp
  have hG : IsLocallyConstant G := IsLocallyConstant.iff_eventually_eq _ |>.2 fun z => by
    by_cases hz : ∃ p, h p = 0 ∧ ι p = z
    · obtain ⟨p, hp, rfl⟩ := hz
      let S₀ : 𝒞 := ⟨_, p, hp, rfl⟩
      have hpS : p ∈ (S₀ : Set N) := mem_connectedComponentIn hp
      have h1 : ∀ᶠ w in 𝓝 (ι p), (if w ∈ A then 1 else -1) * s S₀ w = 1 := by
        obtain ⟨v, hv⟩ := (hcS S₀).superset hpS
        have hj := hι.comp (hc S₀).isOpenEmbedding
        filter_upwards [hj.isOpen_range.mem_nhds ⟨(v, 0), congrArg ι hv⟩] with w hw
        obtain ⟨⟨v', t⟩, rfl⟩ := hw
        simp only [comp_apply, s, hs.mem_iff, (hsign S₀ v' t).1]
        rcases lt_trichotomy t 0 with ht | ht | ht
        · rw [if_neg ht.not_gt, if_neg fun h => disjoint_left.1 (hPQ S₀) h (hQc S₀ v' t ht)]
          norm_num
        · subst ht
          rw [if_neg (lt_irrefl _), if_neg fun h => (hu S₀).subset (.inl h)
            ⟨_, (hcS S₀).subset ⟨v', rfl⟩, rfl⟩]
          norm_num
        · rw [if_pos ht, if_pos (hPc S₀ v' t ht), one_mul]
      have h2 : ∀ᶠ w in 𝓝 (ι p), ∀ S ∈ Finset.univ.erase S₀, s S w = s S (ι p) := by
        rw [Finset.eventually_all]
        intro S hS
        refine hlc S _ ?_
        rintro ⟨q, hq, hqp⟩
        obtain rfl := hι.injective hqp
        refine (Finset.mem_erase.1 hS).1 (Subtype.ext ?_)
        obtain ⟨_, q', hq', rfl⟩ := S
        exact connectedComponentIn_eq hq
      have h3 : ∀ w, G w = ((if w ∈ A then 1 else -1) * s S₀ w) *
          ∏ S ∈ Finset.univ.erase S₀, s S w := fun w => by
        rw [mul_assoc, Finset.mul_prod_erase Finset.univ (s · w) (Finset.mem_univ S₀)]
      filter_upwards [h1, h2] with w hw hw'
      rw [h3, h3, hw, h1.self_of_nhds, Finset.prod_congr rfl hw']
    · have h1 : ∀ᶠ w in 𝓝 z, (w ∈ A ↔ z ∈ A) := by
        have hor : z ∈ A ∨ z ∈ B := by
          by_cases hzι : z ∈ range ι
          · obtain ⟨p, rfl⟩ := hzι
            rcases lt_trichotomy (h p) 0 with h' | h' | h'
            exacts [.inr ((hs.mem_iff' p).2 h'), absurd ⟨p, h', rfl⟩ hz, .inl ((hs.mem_iff p).2 h')]
          · exact hs.mem_or z hzι
        rcases hor with h' | h'
        · filter_upwards [hs.isOpen.mem_nhds h'] with w hw using iff_of_true hw h'
        · filter_upwards [hs.isOpen'.mem_nhds h'] with w hw using
            iff_of_false (fun h => disjoint_left.1 hs.disjoint h hw)
              fun h => disjoint_left.1 hs.disjoint h h'
      have h2 : ∀ᶠ w in 𝓝 z, ∀ S ∈ Finset.univ, s S w = s S z := by
        rw [Finset.eventually_all]
        exact fun S _ => hlc S z fun ⟨p, hp, hpz⟩ => hz ⟨p, hzero S p hp, hpz⟩
      filter_upwards [h1, h2] with w hw hw'
      simp only [G, hw, Finset.prod_congr rfl hw']
  have heq := hG.apply_eq_of_preconnectedSpace x y
  obtain ⟨S, hS⟩ : ∃ S, s S x ≠ s S y := by
    by_contra! hall
    have hne : ∏ S, s S y ≠ 0 := Finset.prod_ne_zero_iff.2 fun S _ => by
      simp only [s]
      split_ifs <;> norm_num
    have hBA : ∀ {z}, z ∈ B → z ∉ A := fun hz h => disjoint_left.1 hs.disjoint h hz
    simp only [G, Finset.prod_congr rfl fun S _ => hall S] at heq
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [if_pos hx, if_neg (hBA hy)] at heq
      omega
    · rw [if_neg (hBA hx), if_pos hy] at heq
      omega
  obtain ⟨p, hp, hpS⟩ := S.2
  refine ⟨p, hp, hpS ▸ separates_of_sides (hP S) (hQ S) (hPQ S) (hu S).superset ?_⟩
  have hx' := (hu S).superset fun ⟨q, _, hq⟩ => hxι ⟨q, hq⟩
  have hy' := (hu S).superset fun ⟨q, _, hq⟩ => hyι ⟨q, hq⟩
  have hQn : ∀ {z}, z ∈ Q S → s S z = -1 := fun hz =>
    if_neg fun h => disjoint_left.1 (hPQ S) h hz
  rcases hx' with hx' | hx' <;> rcases hy' with hy' | hy'
  · exact absurd ((if_pos hx').trans (if_pos hy').symm) hS
  · exact .inl ⟨hx', hy'⟩
  · exact .inr ⟨hx', hy'⟩
  · exact absurd ((hQn hx').trans (hQn hy').symm) hS

omit [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N] in
/-- A collared sphere is the only sphere of a system with the sides of the sphere as signs. -/
private theorem exists_system {c : S2 × ℝ → N} (hc : IsSphereChart c) {A B : Set S3}
    (hA : IsOpen A) (hB : IsOpen B) (hd : Disjoint A B) (hu : A ∪ B = (core (ι ∘ c))ᶜ)
    (hAc : ∀ v t, 0 < t → ι (c (v, t)) ∈ A) (hBc : ∀ v t, t < 0 → ι (c (v, t)) ∈ B)
    (hι : IsOpenEmbedding ι) :
    ∃ h : N → ℝ, KneserMilnor.IsSphereSystem h ∧ IsSignPair ι h A B ∧
      ∀ p, h p = 0 → connectedComponentIn {q | h q = 0} p = core c := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have : ConnectedSpace S2 := Subtype.connectedSpace
    (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one)
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  let g : ℝ → ℝ := fun t => b t * t + (1 - b t) * SignType.sign t
  have hb1 : ∀ t : ℝ, |t| ≤ 1 → b t = 1 := fun t ht =>
    b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ht)
  have hg1 : ∀ t : ℝ, |t| ≤ 1 → g t = t := fun t ht => by simp [g, hb1 t ht]
  have hg2 : ∀ t : ℝ, 2 ≤ |t| → g t = SignType.sign t := fun t ht => by
    simp [g, b.zero_of_le_dist (x := t) (by rwa [Real.dist_eq, sub_zero])]
  have hgp : ∀ t, 0 < t → 0 < g t := fun t ht => by
    have h0 := b.nonneg (x := t)
    have h1 := b.le_one (x := t)
    simp only [g, sign_pos ht, SignType.coe_one, mul_one]
    rcases h0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [mul_pos h ht]
  have hgn : ∀ t, t < 0 → g t < 0 := fun t ht => by
    have h0 := b.nonneg (x := t)
    have h1 := b.le_one (x := t)
    simp only [g, sign_neg ht, SignType.coe_neg_one]
    rcases h0.eq_or_lt with h | h
    · rw [← h]; norm_num
    · nlinarith [mul_pos_of_neg_of_neg ht (neg_neg_of_pos h)]
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun t => by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine ((b.contDiff.mul contDiff_id).sub (contDiff_const.sub b.contDiff)).contDiffAt
        (x := t) |>.congr_of_eventuallyEq (f := fun t => b t * t - (1 - b t)) ?_
      filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
      simp [g, sign_neg (show s < 0 from hs), sub_eq_add_neg]
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
      exact hg1 s (mem_ball_zero_iff.1 hs).le
    · refine ((b.contDiff.mul contDiff_id).add (contDiff_const.sub b.contDiff)).contDiffAt
        (x := t) |>.congr_of_eventuallyEq (f := fun t => b t * t + (1 - b t)) ?_
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      simp [g, sign_pos (show 0 < s from hs)]
  let κ := hc.isOpenEmbedding.toOpenPartialHomeomorph c
  have hκ : ∀ p, κ.symm (c p) = p := fun p => hc.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  let h : N → ℝ := fun x => if x ∈ range c then g (κ.symm x).2 else if ι x ∈ A then 1 else -1
  have hval : ∀ p, h (c p) = g p.2 := fun p => by
    simp only [h, if_pos (mem_range_self p), hκ]
  have hcore : ∀ v, ι (c (v, 0)) ∉ A ∧ ι (c (v, 0)) ∉ B := fun v =>
    ⟨fun h => hu.subset (.inl h) ⟨v, rfl⟩, fun h => hu.subset (.inr h) ⟨v, rfl⟩⟩
  have hoff : ∀ x ∉ range c, ι x ∈ A ∨ ι x ∈ B := fun x hx => hu.superset fun ⟨v, hv⟩ =>
    hx ⟨(v, 0), hι.injective hv⟩
  have hout : ∀ x ∉ range c, h x = if ι x ∈ A then 1 else -1 := fun x hx => if_neg hx
  have hA1 : ∀ p, ι p ∈ A ↔ 0 < h p := fun p => by
    by_cases hp : p ∈ range c
    · obtain ⟨⟨v, t⟩, rfl⟩ := hp
      rw [hval]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact iff_of_false (fun h => disjoint_left.1 hd h (hBc v t ht)) (hgn t ht).not_gt
      · exact iff_of_false (hcore v).1 (by rw [hg1 0 (by norm_num)]; exact lt_irrefl _)
      · exact iff_of_true (hAc v t ht) (hgp t ht)
    · by_cases hA' : ι p ∈ A
      · rw [hout p hp, if_pos hA']
        exact iff_of_true hA' one_pos
      · rw [hout p hp, if_neg hA']
        exact iff_of_false hA' (by norm_num)
  have hB1 : ∀ p, ι p ∈ B ↔ h p < 0 := fun p => by
    by_cases hp : p ∈ range c
    · obtain ⟨⟨v, t⟩, rfl⟩ := hp
      rw [hval]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact iff_of_true (hBc v t ht) (hgn t ht)
      · exact iff_of_false (hcore v).2 (by rw [hg1 0 (by norm_num)]; exact lt_irrefl _)
      · exact iff_of_false (fun h => disjoint_left.1 hd (hAc v t ht) h) (hgp t ht).not_gt
    · by_cases hA' : ι p ∈ A
      · rw [hout p hp, if_pos hA']
        exact iff_of_false (disjoint_left.1 hd hA') (by norm_num)
      · rw [hout p hp, if_neg hA']
        exact iff_of_true ((hoff p hp).resolve_left hA') (by norm_num)
  have hfar : ∀ x ∉ c '' univ ×ˢ Icc (-2) 2, h x = if ι x ∈ A then 1 else -1 := fun x hx => by
    by_cases hp : x ∈ range c
    · obtain ⟨⟨v, t⟩, rfl⟩ := hp
      have ht : 2 ≤ |t| := not_lt.1 fun ht => hx ⟨(v, t), ⟨trivial, abs_le.1 ht.le⟩, rfl⟩
      rw [hval, hg2 t ht]
      rcases lt_trichotomy t 0 with ht' | rfl | ht'
      · rw [if_neg fun h => disjoint_left.1 hd h (hBc v t ht'), sign_neg ht', SignType.coe_neg_one]
      · norm_num at ht
      · rw [if_pos (hAc v t ht'), sign_pos ht', SignType.coe_one]
    · exact hout x hp
  have hsmooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      have hd := hc.isLocalDiffeomorph p
      refine ((hg.contMDiff.comp contMDiff_snd).contMDiffAt.comp _
        hd.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hd.localInverse_eventuallyEq_right] with y hy
      conv_lhs => rw [← show c (hd.localInverse y) = y from hy, hval]
      rfl
    · refine (contMDiffAt_const (c := if ι x ∈ A then 1 else -1)).congr_of_eventuallyEq ?_
      have hside : ∀ᶠ y in 𝓝 x, (ι y ∈ A ↔ ι x ∈ A) := by
        rcases hoff x hx with h' | h'
        · filter_upwards [(hA.preimage hι.continuous).mem_nhds h'] with y hy using iff_of_true hy h'
        · filter_upwards [(hB.preimage hι.continuous).mem_nhds h'] with y hy using
            iff_of_false (fun h => disjoint_left.1 hd h hy) fun h => disjoint_left.1 hd h h'
      filter_upwards [hside, (hc.isCompact_band (-2) 2).isClosed.isOpen_compl.mem_nhds
        (fun hx' => hx (image_subset_range _ _ hx'))] with y hy hy'
      rw [hfar y hy']
      simp only [hy]
  have hz : {p | h p = 0} = core c := by
    ext p
    constructor
    · intro hp
      by_contra hpc
      have hp' : ι p ∈ A ∪ B := hu.superset fun ⟨v, hv⟩ => hpc ⟨v, hι.injective hv⟩
      rcases hp' with h' | h'
      · exact ((hA1 p).1 h').ne' hp
      · exact ((hB1 p).1 h').ne hp
    · rintro ⟨v, rfl⟩
      show h (c (v, 0)) = 0
      rw [hval, hg1 0 (by norm_num)]
  have hcomp : ∀ p, h p = 0 → connectedComponentIn {q | h q = 0} p = core c := fun p hp => by
    refine Subset.antisymm ((connectedComponentIn_subset _ _).trans hz.subset) ?_
    exact (isConnected_range (hc.isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isPreconnected.subset_connectedComponentIn
      (hz.subset hp) hz.superset
  refine ⟨h, ⟨hsmooth, fun x hx h0 => ?_, hz ▸ hc.isCompact_core, fun x hx => ?_⟩,
    ⟨hA, hB, hd, hA1, hB1, fun z hz => hu.superset fun ⟨v, hv⟩ => hz ⟨_, hv⟩⟩, hcomp⟩
  · obtain ⟨v, rfl⟩ := hz.subset hx
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun r => (v, r)) (0 : ℝ) _ :=
      (hasMFDerivAt_const v 0).prodMk (hasMFDerivAt_id 0)
    have hd := ((hc.isLocalDiffeomorph (v, 0)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := ((hsmooth.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 (hd.comp 0 h1)).mfderiv
    simp only [Function.comp_apply] at h2
    rw [h0, ContinuousLinearMap.zero_comp] at h2
    have h3 : (h ∘ c ∘ fun r => (v, r)) =ᶠ[𝓝 0] id := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with r hr
      simp [hval, hg1 r (mem_ball_zero_iff.1 hr).le]
    rw [h3.mfderiv_eq, mfderiv_eq_fderiv, fderiv_id] at h2
    have h4 : (1 : ℝ) = 0 := DFunLike.congr_fun h2 (1 : ℝ)
    norm_num at h4
  · rw [hcomp x hx]
    exact ⟨((hc.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph).symm⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Every level of a collared sphere which separates two points off the manifold is the middle of
a collar, and separates them. -/
private theorem exists_level (hι : IsOpenEmbedding ι) (hxι : x ∉ range ι) (hyι : y ∉ range ι)
    {c : S2 × ℝ → N} (hc : IsSphereChart c) (hs : Separates (ι '' core c) x y) (b : ℝ) :
    ∃ c' : S2 × ℝ → N, IsSphereChart c' ∧ core c' = (range fun v => c (v, b)) ∧
      Separates (ι '' core c') x y := by
  obtain ⟨c', hc', h0, -, -⟩ := hc.exists_squeeze b one_pos
  have hcore : core c' = range fun v => c (v, b) := congrArg range (funext h0)
  refine ⟨c', hc', hcore, fun W hW hx hy => ?_⟩
  obtain ⟨f, D, -, ⟨F, -, -, hF1, hFD⟩, hf⟩ :=
    exists_isIsotopicToIdRel_level (hι.comp hc.isOpenEmbedding) 0 b
  have hfix : ∀ z ∉ range ι, f z = z := fun z hz => by
    have h := (hF1 z).symm.trans (hFD 1 z fun ⟨q, _, hq⟩ => hz ⟨_, hq⟩)
    exact congrArg Prod.snd h
  obtain ⟨z, hz, _, ⟨v, rfl⟩, hv⟩ := hs (f ⁻¹' W) (f.isPreconnected_preimage.2 hW)
    (by rwa [mem_preimage, hfix x hxι]) (by rwa [mem_preimage, hfix y hyι])
  refine ⟨f z, hz, c' (v, 0), ⟨v, rfl⟩, ?_⟩
  rw [← hv, h0]
  exact (hf v).symm

/-- **Chains of spheres.** A family of spheres in an open part of the three-sphere which separate
two points of the rest and which holds, with a sphere, every such sphere disjoint from it, holds
all such spheres if it holds one. -/
theorem image_core_mem (o : Canon.ManifoldOrientation (𝓡 3) N) (hι : IsOpenEmbedding ι)
    (hxι : x ∉ range ι) (hyι : y ∉ range ι) {𝒪 : Set (Set S3)}
    (hclosed : ∀ c c' : S2 × ℝ → N, IsSphereChart c → IsSphereChart c' → ι '' core c ∈ 𝒪 →
      Separates (ι '' core c) x y → Separates (ι '' core c') x y → Disjoint (core c) (core c') →
      ι '' core c' ∈ 𝒪)
    {cY : S2 × ℝ → N} (hY : IsSphereChart cY) (hYs : Separates (ι '' core cY) x y)
    (hY𝒪 : ι '' core cY ∈ 𝒪) {cX : S2 × ℝ → N} (hX : IsSphereChart cX)
    (hXs : Separates (ι '' core cX) x y) : ι '' core cX ∈ 𝒪 := by
  obtain ⟨A, B, hA, hB, hAB, hu, hAc, hBc, hp, hq⟩ := exists_sides (hι.comp hY.isOpenEmbedding)
  have hcoreY : core (ι ∘ cY) = ι '' core cY := range_comp ι fun v => cY (v, 0)
  obtain ⟨h, hh, hs, hcomp⟩ := exists_system hY hA hB hAB hu hp hq hι
  have hxy : x ∈ A ∧ y ∈ B ∨ x ∈ B ∧ y ∈ A := by
    have hoff : ∀ z ∉ range ι, z ∈ A ∨ z ∈ B := fun z hz => hu.superset fun ⟨v, hv⟩ => hz ⟨_, hv⟩
    have hno : ∀ W ⊆ (core (ι ∘ cY))ᶜ, IsPreconnected W → x ∈ W → y ∉ W := fun W hW hWc hx hy =>
      let ⟨z, hzW, hz⟩ := hYs W hWc hx hy
      hW hzW (hcoreY ▸ hz)
    rcases hoff x hxι with hx | hx
    · exact .inl ⟨hx, (hoff y hyι).resolve_left
        (hno A (hu ▸ subset_union_left) hAc hx)⟩
    · exact .inr ⟨hx, (hoff y hyι).resolve_right
        (hno B (hu ▸ subset_union_right) hBc hx)⟩
  have hmem : ∀ p, h p = 0 → Separates (ι '' connectedComponentIn {q | h q = 0} p) x y →
      ι '' connectedComponentIn {q | h q = 0} p ∈ 𝒪 := fun p hp0 _ => by rwa [hcomp p hp0]
  have hc1 : ∀ j : Fin 1, IsOpenEmbedding ((fun _ => cX) j) := fun _ => hX.isOpenEmbedding
  have hd1 : ∀ (j : Fin 1) (p : S2 × ℝ), |p.2| ≤ 2 →
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ ((fun _ => cX) j) p :=
    fun _ p _ => hX.isLocalDiffeomorph p
  obtain ⟨t, ht, htr⟩ := KneserMilnor.exists_transverseLevels hh hc1 hd1
  have hdis : Pairwise fun i j : Fin 1 =>
      Disjoint (range ((fun _ => cX) i)) (range ((fun _ => cX) j)) :=
    fun i j hij => absurd (Subsingleton.elim i j) hij
  obtain ⟨n, hn⟩ := KneserMilnor.exists_hasCircleCover hh hc1 hdis hd1 ht htr
  clear hA hB hAB hu hAc hBc hp hq hcomp
  induction n using Nat.strong_induction_on generalizing h A B with
  | _ n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · -- a sphere of the system misses a level
      obtain ⟨p, hp, hps⟩ : ∃ p, h p = 0 ∧
          Separates (ι '' connectedComponentIn {q | h q = 0} p) x y :=
        exists_separates o hh hι hs hxy hxι hyι
      obtain ⟨c, hc, hcC, -⟩ := exists_sphereChart_of_isSphereSystem o hh hp
      obtain ⟨c', hc', hcC', hcs'⟩ := exists_level hι hxι hyι hX hXs (t 0)
      have h1 : ι '' core c' ∈ 𝒪 := by
        refine hclosed c c' hc hc' (hcC ▸ hmem p hp hps) (hcC ▸ hps) hcs' (disjoint_left.2 ?_)
        intro z hz hz'
        rw [hcC'] at hz'
        have hmem : z ∈ KneserMilnor.levelTrace h (fun _ => cX) t :=
          ⟨connectedComponentIn_subset {y | h y = 0} _ (hcC ▸ hz), mem_iUnion.2 ⟨0, hz'⟩⟩
        obtain ⟨C, -, -, hCu⟩ := hn
        rw [← hCu] at hmem
        exact (mem_iUnion.1 hmem).elim fun k => k.elim0
      by_cases ht0 : t 0 = 0
      · rwa [hcC', ht0] at h1
      · refine hclosed c' cX hc' hX h1 hcs' hXs (disjoint_left.2 ?_)
        rintro _ hz ⟨v, rfl⟩
        obtain ⟨w, hw⟩ := hcC'.subset hz
        exact ht0 (Prod.mk.inj (hX.injective hw)).2
    obtain ⟨σ, hσ, e, τ, h₁, he, hcut, -, htr₁, n', hn', hcov⟩ :=
      KneserMilnor.exists_innermost_cut hh hc1 hdis hd1 ht htr hn hn0
    -- the sides of the multiple
    obtain ⟨A', B', hs', hxy', hS, hSz⟩ : ∃ A' B', IsSignPair ι (fun p => σ * h p) A' B' ∧
        (x ∈ A' ∧ y ∈ B' ∨ x ∈ B' ∧ y ∈ A') ∧ KneserMilnor.IsSphereSystem (fun p => σ * h p) ∧
        {p | σ * h p = 0} = {p | h p = 0} := by
      rcases hσ with rfl | rfl
      · exact ⟨A, B, by simpa using hs, hxy, by simpa using hh, by simp⟩
      · refine ⟨B, A, ⟨hs.isOpen', hs.isOpen, hs.disjoint.symm, ?_, ?_, fun z hz =>
          (hs.mem_or z hz).symm⟩, hxy.symm, by simpa using hh.neg, by simp⟩
        · simpa using hs.mem_iff'
        · simpa using hs.mem_iff
    obtain ⟨p, hp, hps⟩ := exists_separates o hS hι hs' hxy' hxι hyι
    obtain ⟨c, hc, hcC, hsign⟩ := exists_sphereChart_of_isSphereSystem o hS hp
    have hcs : Separates (ι '' core c) x y := hcC ▸ hps
    have hc𝒪 : ι '' core c ∈ 𝒪 := by
      have h0 : h p = 0 := hSz.subset hp
      rw [hcC, hSz]
      exact hmem p h0 (hSz ▸ hps)
    obtain ⟨c', hc', hcC', hcs'⟩ := exists_level hι hxι hyι hc hcs (-1)
    have hc'𝒪 : ι '' core c' ∈ 𝒪 := by
      refine hclosed c c' hc hc' hc𝒪 hcs hcs' (disjoint_left.2 ?_)
      rintro _ ⟨v, rfl⟩ hz
      obtain ⟨w, hw⟩ := hcC'.subset hz
      have := (Prod.mk.inj (hc.injective hw)).2
      norm_num at this
    set K := ι '' (e '' slab τ)
    have hK : IsClosed K := (((isCompact_slab τ).image_of_continuousOn
      (e.continuousOn.mono hcut.slab_subset)).image hι.continuous).isClosed
    have hKι : ∀ z ∉ range ι, z ∉ K := fun z hz ⟨q, _, hq⟩ => hz ⟨q, hq⟩
    have hKm : ∀ q, ι q ∈ K ↔ q ∈ e '' slab τ := fun q => hι.injective.mem_set_image
    have hpos : ∀ q, ι q ∉ K → (ι q ∈ A' ↔ 0 < h₁ q) := fun q hq =>
      (hs'.mem_iff q).trans (hcut.pos_iff q ((hKm q).not.1 hq)).symm
    have hneg : ∀ q, ι q ∉ K → (ι q ∈ B' ↔ h₁ q < 0) := fun q hq => by
      have h1 := hcut.pos_iff q ((hKm q).not.1 hq)
      have h2 := hcut.eq_zero_iff q ((hKm q).not.1 hq)
      rw [hs'.mem_iff', ← not_iff_not, not_lt, not_lt, le_iff_lt_or_eq, le_iff_lt_or_eq, h1,
        eq_comm, ← h2, eq_comm]
    have hcont := hcut.contMDiff.continuous
    refine ih n' hn' (A := A' \ K ∪ ι '' {q | 0 < h₁ q}) (B := B' \ K ∪ ι '' {q | h₁ q < 0}) h₁
      (hS.handleCut he hcut) ⟨?_, ?_, ?_, fun q => ⟨?_, fun hq => .inr ⟨q, hq, rfl⟩⟩,
        fun q => ⟨?_, fun hq => .inr ⟨q, hq, rfl⟩⟩, fun z hz => ?_⟩ ?_ ?_ htr₁ hcov
    · exact (hs'.isOpen.sdiff hK).union (hι.isOpenMap _ (isOpen_lt continuous_const hcont))
    · exact (hs'.isOpen'.sdiff hK).union (hι.isOpenMap _ (isOpen_lt hcont continuous_const))
    · refine disjoint_left.2 ?_
      rintro z (⟨hz, hzK⟩ | ⟨q, (hq : 0 < h₁ q), rfl⟩)
        (⟨hz', hzK'⟩ | ⟨q', (hq' : h₁ q' < 0), hqq⟩)
      · exact disjoint_left.1 hs'.disjoint hz hz'
      · subst hqq
        exact lt_asymm ((hpos q' hzK).1 hz) hq'
      · exact lt_asymm ((hneg q hzK').1 hz') hq
      · obtain rfl := hι.injective hqq
        exact lt_asymm hq hq'
    · rintro (⟨hz, hzK⟩ | ⟨q', hq', hqq⟩)
      exacts [(hpos q hzK).1 hz, hι.injective hqq ▸ hq']
    · rintro (⟨hz, hzK⟩ | ⟨q', hq', hqq⟩)
      exacts [(hneg q hzK).1 hz, hι.injective hqq ▸ hq']
    · exact (hs'.mem_or z hz).imp (fun h => .inl ⟨h, hKι z hz⟩) fun h => .inl ⟨h, hKι z hz⟩
    · exact hxy'.imp (fun h => ⟨.inl ⟨h.1, hKι x hxι⟩, .inl ⟨h.2, hKι y hyι⟩⟩)
        fun h => ⟨.inl ⟨h.1, hKι x hxι⟩, .inl ⟨h.2, hKι y hyι⟩⟩
    · intro q hq hqs
      obtain ⟨cq, hcq, hcqC, -⟩ := exists_sphereChart_of_isSphereSystem o (hS.handleCut he hcut) hq
      rw [← hcqC] at hqs ⊢
      refine hclosed c' cq hc' hcq hc'𝒪 hcs' hqs (disjoint_left.2 fun z hz hz' => ?_)
      obtain ⟨v, rfl⟩ := hcC'.subset hz
      have h1 := KneserMilnor.nonneg_of_cut_eq_zero he hcut
        (connectedComponentIn_subset {y | h₁ y = 0} _ (hcqC ▸ hz'))
      have h2 := hsign v (-1)
      rcases h1.lt_or_eq with h1 | h1
      · exact absurd (h2.1.1 h1) (by norm_num)
      · exact absurd (h2.2.1 h1.symm) (by norm_num)

end FurtherProofs.HaydenSundberg
