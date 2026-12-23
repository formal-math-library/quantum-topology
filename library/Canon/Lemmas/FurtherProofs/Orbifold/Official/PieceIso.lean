/-
Isomorphisms of marked bifold bundles over products with times.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FormPairs
import Canon.Lemmas.FurtherProofs.FoamMaps.PulledLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Official.IsoMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Official.LiftPullBack
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MovedLifts

/-!
# Isomorphisms over products

On the ends of a bifold of dimension four the marked bundles are pull-backs of marked bundles over
bifolds of dimension three.  Isomorphisms of the latter give isomorphisms over the ends.

## Main results

* `FurtherProofs.Orbifold.Official.IsIsoOver.isCompatible_trans`: composites of isomorphisms
  which extend to lifts.
* `FurtherProofs.Orbifold.Official.exists_isIsoOver_of_charts`: isomorphisms which are given in
  some charts.
* `FurtherProofs.Orbifold.Official.IsPiece.exists_isIsoOver`: isomorphisms over a product.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb GaugeAnalysis
open GaugeAnalysis.BifoldConnection (contDiff_star isBundleIso_refl isCompatible_refl
  isCompatible_trans)
open FarTopology.Excision.ParallelFrame (lifts_mul)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Composites

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q V : BifoldBundle A}
  {R R' R'' O T : Set M}

/-- **Composites** of isomorphisms over an open set extend to the lifts. -/
theorem IsIsoOver.isCompatible_trans {L : SpinLift P R} {L' : SpinLift Q R'} {L'' : SpinLift V R''}
    {τ τ' : FrameZeroForm A} (hτ' : IsIsoOver Q V O τ') (hO : T ⊆ O) (hT : T ⊆ R')
    (h : L.IsCompatible L' T τ) (h' : L'.IsCompatible L'' T τ') :
    L.IsCompatible L'' T fun i x => τ' i x * τ i x := by
  obtain ⟨u, hu⟩ := isCompatible_iff.1 h
  obtain ⟨v, hv⟩ := isCompatible_iff.1 h'
  have hr {P : BifoldBundle A} {R : Set M} (L : SpinLift P R) {p} (hp : p ∈ L.pieces) {x}
      (hx : x ∈ p.2) := ((L.isOpen_piece p hp).2 x hx).1
  -- the composite does not depend on the point between
  have hw (p o : A.Index × Set (Coord n)) (x z : Coord n) : ∃ w : ℍ[ℝ], p ∈ L.pieces →
      o ∈ L''.pieces → x ∈ p.2 → z ∈ o.2 → A.chart p.1 x = A.chart o.1 z → A.chart p.1 x ∈ T →
        ∀ q ∈ L'.pieces, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y → v q o y z * u p q x y = w := by
    by_cases hm : A.chart p.1 x ∈ T
    · obtain ⟨q, hq, y, hy, e⟩ := L'.exists_piece _ (hT hm)
      refine ⟨v q o y z * u p q x y, fun hp ho hx hz e' _ q' hq' y' hy' e'' => ?_⟩
      have h1 := hu.mul_eq hp hp hq hq' hx hx hy hy' rfl e.symm e'' hm
      have h2 := hv.mul_eq hq hq' ho ho hy hy' hz hz (e.trans e'') (e.trans e') (e.trans e')
        (e.symm ▸ hm)
      rw [lift_self L hp hx, mul_one] at h1
      rw [lift_self L'' ho hz, one_mul] at h2
      rw [h1, ← mul_assoc, h2]
    · exact ⟨0, fun _ _ _ _ _ h => absurd h hm⟩
  choose w hw using hw
  refine isCompatible_iff.2 ⟨w, fun {p o x z} hp ho hx hz e hm => ?_,
    fun {p p' o o' x x' z z'} hp hp' ho ho' hx hx' hz hz' e e' e'' hm => ?_,
      fun {p o U ψ} hp ho hψ r hr' => ?_⟩
  · obtain ⟨q, hq, y, hy, e'⟩ := L'.exists_piece _ (hT hm)
    rw [← hw p o x z hp ho hx hz e hm q hq y hy e'.symm]
    have h1 := lifts_mul (hv.liftsRotation hq ho hy hz (e'.trans e) (e'.symm ▸ hm))
      (hu.liftsRotation hp hq hx hy e'.symm hm)
    rwa [mul_assoc, ← mul_assoc (τ' _ _), ← hτ'.transition_mul (hr L hp hx) (hr L' hq hy) e'.symm
      (hO hm), ← mul_assoc, ← mul_assoc, V.transition_comp _ _ _ _ _ _ (hr L hp hx) (hr L' hq hy)
        (hr L'' ho hz) e'.symm (e'.trans e), mul_assoc] at h1
  · obtain ⟨q, hq, y, hy, e1⟩ := L'.exists_piece _ (hT hm)
    have h1 := hv.mul_eq hq hq ho ho' hy hy hz hz' rfl (e1.trans e') (e1.trans e'') (e1.symm ▸ hm)
    rw [lift_self L' hq hy, mul_one] at h1
    have h2 := hu.mul_eq hp hp' hq hq hx hx' hy hy e e1.symm e1.symm hm
    rw [lift_self L' hq hy, one_mul] at h2
    rw [← hw p o x z hp ho hx hz e' hm q hq y hy e1.symm, ← hw p' o' x' z' hp' ho' hx' hz'
      (e.symm.trans e'') (e ▸ hm) q hq y hy (e.symm.trans e1.symm), mul_assoc, h2, h1, mul_assoc]
  · obtain ⟨q, hq, y, hy, e⟩ := L'.exists_piece _ (hT hr'.2.2)
    obtain ⟨N, φ, hN, hrN, hNd, rfl, hφm, hφ, hφc⟩ := A.exists_lift p.1 q.1 r (hψ.2.1 hr'.1.1) y
      (hr L' hq hy).1 e.symm
    set Z := {r ∈ U ∩ p.2 | ψ r ∈ o.2 ∧ A.chart p.1 r ∈ T}
    have h1 : ContinuousAt φ r := hφ.continuousOn.continuousAt (hN.mem_nhds hrN)
    have h2 : ContinuousAt ψ r := hψ.2.2.2.1.continuousOn.continuousAt (hψ.1.mem_nhds hr'.1.1)
    have h3 : ∀ᶠ s in 𝓝[Z] r, s ∈ Z ∧ s ∈ N ∧ φ s ∈ q.2 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hN.mem_nhds hrN),
        mem_nhdsWithin_of_mem_nhds (h1.eventually_mem ((L'.isOpen_piece q hq).1.mem_nhds hy))]
        with s h3 h4 h5 using ⟨h3, h4, h5⟩
    have h4 : ContinuousWithinAt (fun s => u p q s (φ s)) Z r :=
      (hu.continuousOn hp hq ⟨hN, hNd, hφm, hφ, hφc⟩ r ⟨⟨hrN, hr'.1.2⟩, hy, hr'.2.2⟩)
        |>.mono_of_mem_nhdsWithin (h3.mono fun s hs => ⟨⟨hs.2.1, hs.1.1.2⟩, hs.2.2, hs.1.2.2⟩)
    have h5 := (continuousOn_pairs (fun _ _ => hv.continuousOn hq ho) (fun x hx => hr L' hq hx)
      (fun x hx => hr L'' ho hx) (φ r, ψ r) ⟨hy, hr'.2.1, e.symm ▸ hr'.2.2,
        e.trans (hψ.2.2.2.2 r hr'.1.1).symm⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨((h1.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds
            (h2.tendsto.mono_left nhdsWithin_le_nhds) : Tendsto (fun s => (φ s, ψ s)) (𝓝[Z] r) _),
            h3.mono fun s hs => ⟨hs.2.2, hs.1.2.1, (hφc s hs.2.1).symm ▸ hs.1.2.2,
              (hφc s hs.2.1).trans (hψ.2.2.2.2 s hs.1.1.1).symm⟩⟩)
    have h6 {s} (hs : s ∈ Z) := hw p o s (ψ s) hp ho hs.1.2 hs.2.1 (hψ.2.2.2.2 s hs.1.1).symm
      hs.2.2 q hq
    have h7 := h5.mul h4.tendsto
    rw [h6 hr' _ hy e.symm] at h7
    exact h7.congr' (h3.mono fun s hs => h6 hs.1 _ hs.2.2 (hφc s hs.2.1).symm)

/-- **Isomorphisms in some charts** give isomorphisms over the open sets covered by these. -/
theorem exists_isIsoOver_of_charts {κ : Type*} {k : κ → A.Index} {f : κ → Coord n → End3}
    (hf : ∀ a, ContDiffOn ℝ ∞ (f a) (A.domain (k a)))
    (hr : ∀ a, ∀ x ∈ A.domain (k a), IsRotation (f a x))
    (hl : ∀ {a b x y}, A.IsRegularPoint (k a) x → A.IsRegularPoint (k b) y →
      A.chart (k a) x = A.chart (k b) y →
        Q.transition (k a) (k b) x y * f a x = f b y * P.transition (k a) (k b) x y)
    (hO : IsOpen O) (hk : ∀ m ∈ O, ∃ a, ∃ z ∈ A.domain (k a), A.chart (k a) z = m) :
    ∃ τ, IsIsoOver P Q O τ ∧
      ∀ a, ∀ x ∈ A.domain (k a), A.chart (k a) x ∈ O → τ (k a) x = f a x := by
  classical
  choose a z hz hm using hk
  let θ (j : A.Index) (x : Coord n) : End3 := if h : A.chart j x ∈ O then
    Q.transition (k (a _ h)) j (z _ h) x * f (a _ h) (z _ h) *
      P.transition j (k (a _ h)) x (z _ h) else 1
  have h1 {j x b y} (hx : A.IsRegularPoint j x) (hy : A.IsRegularPoint (k b) y)
      (e : A.chart j x = A.chart (k b) y) (h : A.chart j x ∈ O) : θ j x =
        Q.transition (k b) j y x * f b y * P.transition j (k b) x y := by
    have h2 := isRegularPoint_of_chart_eq hx (hz _ h) (hm _ h).symm
    rw [show θ j x = _ from dif_pos h, ← Q.transition_comp _ _ _ _ _ _ h2 hy hx
      ((hm _ h).trans e) e.symm, mul_assoc (Q.transition _ _ _ _), hl h2 hy ((hm _ h).trans e),
      ← P.transition_comp _ _ _ _ _ _ hx h2 hy (hm _ h).symm ((hm _ h).trans e)]
    simp only [mul_assoc]
  obtain ⟨τ, hτ, h2⟩ := exists_isIsoOver_of_isFree (P := P) (Q := Q) (θ := θ) hO
    (fun j x hx h => by
      obtain ⟨U, ψ, t, H, hxU, hψ⟩ := exists_isFrameChange_point P hx (hz _ h) (hm _ h).symm
      obtain ⟨t', H'⟩ := exists_isFrameChange Q H.isLift
      have h3 := H.isLift.1.mem_nhds hxU
      refine ⟨fun r => star (t' r) * f (a _ h) (ψ r) * t r,
        ((contDiff_star.contDiffAt.comp x (H'.contDiffOn.contDiffAt h3)).clm_comp
          (((hf _).contDiffAt ((A.isOpen_domain _).mem_nhds (H.isLift.2.2.1 hxU))).comp x
            (H.contDiffAt hxU))).clm_comp (H.contDiffOn.contDiffAt h3), ?_⟩
      filter_upwards [h3, (isOpen_inter_preimage_chart A j hO).mem_nhds ⟨hx, h⟩] with r hr hr' hf
      have h4 := H.isLift.2.2.2.2 r hr
      have h5 : A.IsRegularPoint j r := ⟨hr'.1, hf⟩
      have h6 := isRegularPoint_of_chart_eq h5 (H.isLift.2.2.1 hr) h4.symm
      rw [h1 h5 h6 h4.symm hr'.2, H.apply_eq hr hf, H'.apply_eq hr hf,
        transition_eq_star Q h5 h6 h4.symm])
    (fun {j x} hx h => by
      have h2 := isRegularPoint_of_chart_eq hx (hz _ h) (hm _ h).symm
      rw [h1 hx h2 (hm _ h).symm h]
      exact isRotation_mul (isRotation_mul (Q.isRotation _ _ _ _ h2 hx (hm _ h)) (hr _ _ h2.1))
        (P.isRotation _ _ _ _ hx h2 (hm _ h).symm))
    fun {i l x y} hx hy e h => by
      have h2 := isRegularPoint_of_chart_eq hx (hz _ h) (hm _ h).symm
      rw [h1 hx h2 (hm _ h).symm h, h1 hy h2 (e.symm.trans (hm _ h).symm) (e ▸ h),
        ← Q.transition_comp _ _ _ _ _ _ h2 hx hy (hm _ h) e,
        ← P.transition_comp _ _ _ _ _ _ hx hy h2 e (e.symm.trans (hm _ h).symm)]
      simp only [mul_assoc]
  refine ⟨τ, hτ, fun b x hx h => eqOn_of_isFree (T := A.axes (k b))
    (isOpen_inter_preimage_chart A _ hO)
    (hτ.contDiffOn _).continuousOn ((hf b).continuousOn.mono inter_subset_left)
      (fun r hr hf => ?_) ⟨hx, h⟩⟩
  have h3 : A.IsRegularPoint (k b) r := ⟨hr.1, hf⟩
  rw [h2 h3 hr.2, h1 h3 h3 rfl hr.2, Q.transition_self _ _ h3, P.transition_self _ _ h3, one_mul,
    mul_one]

end Composites

section Products

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {S : Set M} {A' : BifoldAtlas 3 J M S} {g : BifoldMetric A}
  {g' : BifoldMetric A'} {T : Set ℝ} {c : ℝ × M → W} {k : A'.Index → A.Index}
  {P P' : BifoldBundle A} {Q Q' : BifoldBundle A'} {V V' : Set W} {U U' : Set M}

theorem IsPiece.isOpen_image (h : IsPiece g g' T c k) : IsOpen (c '' (T ×ˢ univ)) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨t, m⟩, ⟨ht, -⟩, rfl⟩
  rw [h.nhds_eq ht]
  exact image_mem_map ((h.isOpen.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)

/-- **The singular points** of a product are those of the bifold of dimension three. -/
theorem IsPiece.mem_iff (h : IsPiece g g' T c k) {t : ℝ} (ht : t ∈ T) {m : M} :
    c (t, m) ∈ R ↔ m ∈ S := by
  obtain ⟨i, x, hx, rfl⟩ := A'.exists_chart m
  rw [← h.chart_timeCons i ht hx, A.chart_mem_iff _ _ (h.timeCons_mem ht hx),
    A'.chart_mem_iff i x hx, h.isFree_iff]
  rfl

/-- The marked parts of a lift which are pull-backs form a pull-back. -/
private theorem IsPiece.exists_part (h : IsPiece g g' T c k) {L : SpinLift P V} {l : SpinLift Q U}
    (hL : IsLiftPullBack L l T k) : ∃ K : SpinLift P (c '' (T ×ˢ U)),
      K.pieces = pullPiece T k '' l.pieces ∧ IsLiftPullBack K l T k ∧
        K.IsPulled L id fun _ => id := by
  obtain ⟨K, e, H⟩ := L.exists_isPulled (P := P) (R := c '' (T ×ˢ U)) (a := id) (e := fun _ => id)
    (s := pullPiece T k '' l.pieces) (by
      rintro _ ⟨p, hp, rfl⟩
      have h1 := L.isOpen_piece _ (hL.1 p hp)
      refine ⟨h1.1, fun z hz => ⟨(h1.2 z hz).1, (z 0, A'.chart p.1 (spacePart z)),
        ⟨hz.1, ((l.isOpen_piece p hp).2 _ hz.2).2⟩, ?_⟩⟩
      rw [← h.chart_timeCons p.1 hz.1 ((l.isOpen_piece p hp).2 _ hz.2).1.1]
      exact congrArg (A.chart (k p.1)) (timeEquiv.apply_symm_apply z)) (by
      rintro _ ⟨⟨t, m⟩, ⟨ht, hm⟩, rfl⟩
      obtain ⟨p, hp, x, hx, rfl⟩ := l.exists_piece m hm
      exact ⟨_, ⟨p, hp, rfl⟩, timeCons t x, ⟨ht, hx⟩,
        h.chart_timeCons p.1 ht ((l.isOpen_piece p hp).2 x hx).1.1⟩) (by
      rintro _ ⟨p, hp, rfl⟩
      exact hL.1 p hp) (fun _ _ => continuousOn_id) (fun _ _ => mapsTo_id _)
    fun _ _ _ _ _ _ _ _ h => ⟨h, rfl⟩
  refine ⟨K, e, ⟨fun p hp => e ▸ ⟨p, hp, rfl⟩, fun p hp q hq x hx y hy e' t ht => ?_⟩, H⟩
  rw [← hL.2 p hp q hq x hx y hy e' t ht]
  refine H.lift_eq (e ▸ ⟨p, hp, rfl⟩) (e ▸ ⟨q, hq, rfl⟩) ⟨ht, hx⟩ ⟨ht, hy⟩ ?_
  rw [h.chart_timeCons p.1 ht ((l.isOpen_piece p hp).2 x hx).1.1,
    h.chart_timeCons q.1 ht ((l.isOpen_piece q hq).2 y hy).1.1, e']

/-- **Isomorphisms over a product** from isomorphisms over the bifold of dimension three, with their
extensions to the lifts. -/
theorem IsPiece.exists_isIsoOver (h : IsPiece g g' T c k) (hT : T.Nonempty)
    (hP : IsPullBack P Q T k) (hP' : IsPullBack P' Q' T k) {σ : FrameZeroForm A'}
    (hσ : Q.IsBundleIso Q' σ) {L : SpinLift P V} {L' : SpinLift P' V'} {l : SpinLift Q U}
    {l' : SpinLift Q' U'} (hL : IsLiftPullBack L l T k) (hL' : IsLiftPullBack L' l' T k) {O : Set M}
    (hO : O ⊆ U ∩ U') (h' : l.IsCompatible l' O σ) :
    ∃ τ, IsIsoOver P P' (c '' (T ×ˢ univ)) τ ∧ L.IsCompatible L' (c '' (T ×ˢ O)) τ := by
  have h0 (z : Coord 4) : timeCons (z 0) (spacePart z) = z := timeEquiv.apply_symm_apply z
  have hm {i z} (hz : z ∈ A.domain (k i)) : z 0 ∈ T ∧ spacePart z ∈ A'.domain i :=
    (h.domain_eq i).subset hz
  obtain ⟨τ, hτ, h1⟩ := exists_isIsoOver_of_charts (P := P) (Q := P') (k := k)
    (O := c '' (T ×ˢ univ)) (f := fun i z => σ i (spacePart z))
    (fun i => (hσ.1 i).comp (contDiff_snd.comp timeEquiv.symm.contDiff).contDiffOn fun z hz =>
      (hm hz).2) (fun i z hz => hσ.2.1 i _ (hm hz).2) (fun {i j z z'} hz hz' e => by
      obtain ⟨e0, e1⟩ := (h.chart_eq_iff hz.1 hz'.1).1 e
      have h1 := h.isRegularPoint_iff.1 hz
      have h2 := h.isRegularPoint_iff.1 hz'
      have h3 := hP i j _ _ h1.2 h2.2 e1 (z 0) h1.1
      have h4 := hP' i j _ _ h1.2 h2.2 e1 (z 0) h1.1
      rw [e0, h0, ← e0, h0] at h3 h4
      rw [h3, h4, hσ.2.2 i j _ _ h1.2 h2.2 e1])
    h.isOpen_image (by
      rintro _ ⟨⟨t, m⟩, ⟨ht, -⟩, rfl⟩
      obtain ⟨i, x, hx, rfl⟩ := A'.exists_chart m
      exact ⟨i, timeCons t x, h.timeCons_mem ht hx, h.chart_timeCons i ht hx⟩)
  refine ⟨τ, hτ, ?_⟩
  obtain ⟨K, hK, hKl, HK⟩ := h.exists_part hL
  obtain ⟨K', hK', hKl', HK'⟩ := h.exists_part hL'
  have h2 : K.IsCompatible K' (c '' (T ×ˢ O)) τ := h.isCompatible_pullBack hT hP' hKl hK hKl' hK'
    (fun i z hz => h1 i z hz ⟨(z 0, A'.chart i (spacePart z)), ⟨(hm hz).1, trivial⟩, by
      rw [← h.chart_timeCons i (hm hz).1 (hm hz).2, h0]⟩) h'
  have h3 : L.IsCompatible K (c '' (T ×ˢ O)) fun _ _ => 1 :=
    L.isPulled_refl.isCompatible HK (isCompatible_refl L (T := univ))
      fun p hp q hq x hx y hy e _ => ⟨e, trivial, rfl⟩
  have h4 : K'.IsCompatible L' (c '' (T ×ˢ O)) fun _ _ => 1 :=
    HK'.isCompatible L'.isPulled_refl (isCompatible_refl L' (T := univ))
      fun p hp q hq x hx y hy e _ => ⟨e, trivial, rfl⟩
  have h5 {O U : Set M} (hO : O ⊆ U) : c '' (T ×ˢ O) ⊆ c '' (T ×ˢ U) :=
    image_mono (prod_mono_right hO)
  have h6 := hτ.isCompatible_trans (h5 (subset_univ O)) (h5 (hO.trans inter_subset_left)) h3 h2
  simpa using isCompatible_trans (isBundleIso_refl P') (h5 (hO.trans inter_subset_right)) h6 h4

end Products

end FurtherProofs.Orbifold.Official
