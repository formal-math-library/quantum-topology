/-
Frames of the SU(2) lift of a bifold bundle over subsets.
-/
import Canon.Lemmas.FurtherTheorems.DottedFoams.LiftHomotopy

/-!
# Frames of a lift

A frame of a lift of a bifold bundle to `SU(2)` over a set consists of unit quaternions on its
pieces which the changes of frames of the lift carry into each other.  Over a contractible set,
open or not, there is one for each choice of quaternions on the charts that gives the changes of
frames of the bundle.  Two frames differ by one quaternion on a connected set where their quotient
takes only two values.

## Main definitions

* `GaugeAnalysis.Marking.IsSpinFrame`: frames of a lift.

## Main results

* `GaugeAnalysis.Marking.exists_isSpinFrame`: frames over contractible sets.
* `GaugeAnalysis.Marking.IsSpinFrame.exists_eq_mul`: the quotient of two frames.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb
open FarTopology.Excision (CircleModel.eq_or_neg_of_lifts)
open FarTopology.Excision.ParallelFrame (unit_mul_star)
open FurtherTheorems.DottedFoams (exists_potential_of_homotopy)

noncomputable section

namespace GaugeAnalysis.Marking

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A}
  {R : Set M}

/-- The quaternions `Φ` on the pieces are a frame of the lift over the set `T`. -/
structure IsSpinFrame (L : SpinLift P R) (T : Set M)
    (Φ : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]) : Prop where
  /-- They have length one. -/
  norm_eq_one : ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ T → ‖Φ p x‖ = 1
  /-- The changes of frames of the lift carry them into each other. -/
  lift_mul : ∀ p ∈ L.pieces, ∀ q ∈ L.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
    A.chart p.1 x ∈ T → L.lift p q x y * Φ p x = Φ q y
  /-- They are continuous. -/
  continuousOn : ∀ p ∈ L.pieces, ContinuousOn (Φ p) {x ∈ p.2 | A.chart p.1 x ∈ T}

/-- The signs between quaternions on the charts and a lift over a contractible set. -/
theorem exists_sign_of_contractible (L : SpinLift P R) {T : Set M} (hT : T ⊆ R)
    [ContractibleSpace T] {c : A.Index → Coord n → ℍ[ℝ]}
    (hc : ∀ i, ContinuousOn (c i) {x | A.IsRegularPoint i x ∧ A.chart i x ∈ T})
    (hl : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
      A.chart i x ∈ T → LiftsRotation (c j y * star (c i x)) (P.transition i j x y)) :
    ∃ δ : A.Index × Set (Coord n) → Coord n → ℝ, (∀ p x, δ p x = 1 ∨ δ p x = -1) ∧
      (∀ p ∈ L.pieces, ContinuousOn (δ p) {x ∈ p.2 | A.chart p.1 x ∈ T}) ∧
      ∀ p ∈ L.pieces, ∀ q ∈ L.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
        A.chart p.1 x ∈ T → L.lift p q x y * (δ p x • c p.1 x) = δ q y • c q.1 y := by
  classical
  -- the signs between the changes of frames of the lift and those of the quaternions
  let e : A.Index × Set (Coord n) → A.Index × Set (Coord n) → Coord n → Coord n → ℝ :=
    fun p q x y => (star (c q.1 y) * L.lift p q x y * c p.1 x).re
  have hreg : ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.IsRegularPoint p.1 x := fun p hp x hx =>
    ((L.isOpen_piece p hp).2 x hx).1
  have hnorm : ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ T → ‖c i x‖ = 1 := fun i x hx hm => by
    have h := (hl i i x x hx hx rfl hm).1
    rw [norm_mul, norm_star] at h
    nlinarith [norm_nonneg (c i x)]
  have he : ∀ p ∈ L.pieces, ∀ q ∈ L.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A.chart p.1 x = A.chart q.1 y →
      A.chart p.1 x ∈ T → (e p q x y = 1 ∨ e p q x y = -1) ∧
        L.lift p q x y * c p.1 x = e p q x y • c q.1 y := by
    intro p hp q hq x hx y hy h hm
    have hcp := unit_mul_star (hnorm _ x (hreg p hp x hx) hm)
    have hcq := unit_mul_star (hnorm _ y (hreg q hq y hy) (h ▸ hm))
    have key : L.lift p q x y * c p.1 x = c q.1 y ∨ L.lift p q x y * c p.1 x = -c q.1 y := by
      rcases CircleModel.eq_or_neg_of_lifts (L.liftsRotation p hp q hq x hx y hy h)
        (hl _ _ x y (hreg p hp x hx) (hreg q hq y hy) h hm) with e1 | e1 <;> rw [e1]
      · exact Or.inl (by rw [mul_assoc, hcp.2, mul_one])
      · exact Or.inr (by rw [neg_mul, mul_assoc, hcp.2, mul_one])
    have hval : e p q x y = (star (c q.1 y) * (L.lift p q x y * c p.1 x)).re := by
      rw [← mul_assoc]
    rcases key with k | k <;> rw [hval, k]
    · rw [hcq.2]
      exact ⟨Or.inl rfl, by rw [Quaternion.re_one, one_smul]⟩
    · rw [mul_neg, hcq.2]
      exact ⟨Or.inr (by simp), by simp⟩
  have hinv : ∀ p ∈ L.pieces, ∀ x ∈ p.2, ∃ (V : Set (Coord n)) (τ : M → Coord n), IsOpen V ∧
      x ∈ V ∧ V ⊆ p.2 ∧ IsOpen (A.chart p.1 '' V) ∧ (∀ r ∈ V, τ (A.chart p.1 r) = r) ∧
        ContinuousOn τ (A.chart p.1 '' V) := fun p hp x hx => by
    obtain ⟨V, τ, hV, hxV, hVr, -, hτ, hτc⟩ := exists_chartInverse A (hreg p hp x hx)
    have hV' := hV.inter (L.isOpen_piece p hp).1
    exact ⟨V ∩ p.2, τ, hV', ⟨hxV, hx⟩, inter_subset_right,
      A.isOpen_image _ _ hV' fun r hr => (hVr hr.1).1, fun r hr => hτ r hr.1,
      hτc.continuousOn.mono (image_mono inter_subset_left)⟩
  let ι : Type _ := {k : (A.Index × Set (Coord n)) × Coord n // k.1 ∈ L.pieces ∧ k.2 ∈ k.1.2}
  choose V τ hV hxV hVp himg hτ hτc using fun k : ι => hinv k.1.1 k.2.1 k.1.2 k.2.2
  have hmem : ∀ (k : ι) (m : M), m ∈ A.chart k.1.1.1 '' V k → τ k m ∈ V k ∧
      A.chart k.1.1.1 (τ k m) = m := by
    rintro k _ ⟨x, hx, rfl⟩
    rw [hτ k x hx]
    exact ⟨hx, rfl⟩
  let W : ι → Set T := fun k => {m | (m : M) ∈ A.chart k.1.1.1 '' V k}
  let s : ι → ι → T → ℝ := fun k l m => e k.1.1 l.1.1 (τ k m) (τ l m)
  have hs : ∀ k l, ∀ m ∈ W k ∩ W l, s k l m = 1 ∨ s k l m = -1 := fun k l m hm => by
    have h1 := hmem k m hm.1
    have h2 := hmem l m hm.2
    exact (he _ k.2.1 _ l.2.1 _ (hVp k h1.1) _ (hVp l h2.1) (h1.2.trans h2.2.symm)
      (by rw [h1.2]; exact m.2)).1
  have hsc : ∀ k l, ContinuousOn (s k l) (W k ∩ W l) := fun k l m hm => by
    have h1 := hmem k m hm.1
    have h2 := hmem l m hm.2
    obtain ⟨U, ψ, hU, hxU, hUd, hψx, hψm, hψ, hch⟩ := A.exists_lift _ _ (τ k m)
      (hreg _ k.2.1 _ (hVp k h1.1)).1 (τ l m) (hreg _ l.2.1 _ (hVp l h2.1)).1
      (h1.2.trans h2.2.symm)
    have hψc := hψ.continuousOn.continuousAt (hU.mem_nhds hxU)
    let D : Set (Coord n) := {r ∈ U ∩ k.1.1.2 | ψ r ∈ l.1.1.2 ∧ A.chart k.1.1.1 r ∈ T}
    have hxD : τ k m ∈ D :=
      ⟨⟨hxU, hVp k h1.1⟩, hψx ▸ hVp l h2.1, by rw [h1.2]; exact m.2⟩
    have hF : ContinuousWithinAt (fun r => e k.1.1 l.1.1 r (ψ r)) D (τ k m) := by
      refine Quaternion.continuous_re.continuousAt.comp_continuousWithinAt (.mul (.mul
        (.star (.comp (t := {x | A.IsRegularPoint l.1.1.1 x ∧ A.chart l.1.1.1 x ∈ T}) (hc _ _ ?_)
          hψc.continuousWithinAt ?_)) ?_) ?_)
      · exact ⟨hreg _ l.2.1 _ hxD.2.1, by rw [hch _ hxU]; exact hxD.2.2⟩
      · exact fun r hr => ⟨hreg _ l.2.1 _ hr.2.1, by rw [hch _ hr.1.1]; exact hr.2.2⟩
      · exact (L.continuousOn_lift _ k.2.1 _ l.2.1 U ψ ⟨hU, hUd, hψm, hψ, hch⟩ _
          ⟨hxD.1, hxD.2.1⟩).mono fun r hr => ⟨hr.1, hr.2.1⟩
      · exact (hc _ _ ⟨hreg _ k.2.1 _ hxD.1.2, hxD.2.2⟩).mono fun r hr =>
          ⟨hreg _ k.2.1 _ hr.1.2, hr.2.2⟩
    have hτm : Tendsto (fun m' : T => τ k m') (𝓝[W k ∩ W l] m) (𝓝 (τ k m)) :=
      ((hτc k).continuousWithinAt hm.1).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt.mono_left
          nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun m' h => h.1⟩)
    have hev : ∀ᶠ m' : T in 𝓝[W k ∩ W l] m, τ k m' ∈ D ∧ ψ (τ k m') = τ l m' := by
      filter_upwards [eventually_mem_nhdsWithin, hτm.eventually (hU.mem_nhds hxU),
        hτm.eventually (hψc.eventually ((hV l).mem_nhds (hψx ▸ h2.1)))] with m' hm' h3 h4
      have h5 := hmem k m' hm'.1
      refine ⟨⟨⟨h3, hVp k h5.1⟩, hVp l h4, by rw [h5.2]; exact m'.2⟩, ?_⟩
      rw [← hτ l _ h4, hch _ h3, h5.2]
    refine Tendsto.congr' ?_ (hψx ▸ hF.tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hτm, hev.mono fun m' h => h.1⟩))
    filter_upwards [hev] with m' h
    show e _ _ _ _ = e _ _ _ _
    rw [h.2]
  have hcov : ∀ m, ∃ k, m ∈ W k := fun m => by
    obtain ⟨p, hp, x, hx, h⟩ := L.exists_piece m (hT m.2)
    exact ⟨⟨(p, x), hp, hx⟩, x, hxV _, h⟩
  have hcomp : ∀ k l o, ∀ m ∈ W k ∩ W l ∩ W o,
      signParity (s l o m) + signParity (s k l m) = signParity (s k o m) := by
    intro k l o m hm
    have h1 := hmem k m hm.1.1
    have h2 := hmem l m hm.1.2
    have h3 := hmem o m hm.2
    have hT1 : A.chart k.1.1.1 (τ k m) ∈ T := by rw [h1.2]; exact m.2
    have e1 := (he _ k.2.1 _ l.2.1 _ (hVp k h1.1) _ (hVp l h2.1) (h1.2.trans h2.2.symm) hT1).2
    have e2 := (he _ l.2.1 _ o.2.1 _ (hVp l h2.1) _ (hVp o h3.1) (h2.2.trans h3.2.symm)
      (by rw [h2.2]; exact m.2)).2
    have e3 := (he _ k.2.1 _ o.2.1 _ (hVp k h1.1) _ (hVp o h3.1) (h1.2.trans h3.2.symm) hT1).2
    rw [← L.lift_comp _ k.2.1 _ l.2.1 _ o.2.1 _ (hVp k h1.1) _ (hVp l h2.1) _ (hVp o h3.1)
      (h1.2.trans h2.2.symm) (h2.2.trans h3.2.symm), mul_assoc, e1, mul_smul_comm, e2,
      smul_smul] at e3
    have hne : c o.1.1.1 (τ o m) ≠ 0 := fun h => by
      have := hnorm _ _ (hreg _ o.2.1 _ (hVp o h3.1)) (by rw [h3.2]; exact m.2)
      simp [h] at this
    have e4 : s k l m * s l o m = s k o m := smul_left_injective ℝ hne e3
    rw [← e4, signParity_mul (hs k l m hm.1) (hs l o m ⟨hm.1.2, hm.2⟩), add_comm]
  have hloc : ∀ k l, IsLocallyConstant ((W k ∩ W l).domRestrict fun m => signParity (s k l m)) :=
    fun k l => (IsLocallyConstant.iff_eventually_eq _).2 fun z => by
      have ht := tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto z,
        Eventually.of_forall fun y : ↥(W k ∩ W l) => y.2⟩
      filter_upwards [ht.eventually (eventually_eq_of_continuousOn_sign (hsc k l) (hs k l) z.2)]
        with y hy
      simp only [Set.domRestrict_apply, hy]
  obtain ⟨m₀, ⟨F⟩⟩ := id_nullhomotopic T
  obtain ⟨k₀, hk₀⟩ := hcov m₀
  obtain ⟨d, hd, hdd⟩ := exists_potential_of_homotopy
    (fun k => (himg k).preimage continuous_subtype_val) hcov hloc hcomp F.toContinuousMap
    (fun m => F.apply_zero m) (T := {m₀}) (fun m => F.apply_one m)
    (c := fun k m => signParity (s k₀ k m))
    (fun k => (IsLocallyConstant.iff_eventually_eq _).2 fun z => Eventually.of_forall fun y => by
      rw [Set.domRestrict_apply, Set.domRestrict_apply, y.2.1, z.2.1])
    fun k l m hm => by
      obtain ⟨⟨rfl, hk⟩, hl⟩ := hm
      rw [add_comm, hcomp k₀ k l _ ⟨⟨hk₀, hk⟩, hl⟩]
  let δ : A.Index × Set (Coord n) → Coord n → ℝ := fun p x =>
    if h : (p ∈ L.pieces ∧ x ∈ p.2) ∧ A.chart p.1 x ∈ T then
      paritySign (d ⟨(p, x), h.1⟩ ⟨_, h.2⟩) else 1
  have hδ : ∀ (k : ι) (m : T), m ∈ W k → δ k.1.1 (τ k m) = paritySign (d k m) := fun k m hm => by
    have h1 := hmem k m hm
    have hT1 : A.chart k.1.1.1 (τ k m) ∈ T := by rw [h1.2]; exact m.2
    have hx := hVp k h1.1
    let l : ι := ⟨(k.1.1, τ k m), k.2.1, hx⟩
    have hl : m ∈ W l := ⟨τ k m, hxV l, h1.2⟩
    have hτl : τ l m = τ k m := by
      have := hτ l _ (hxV l)
      rwa [show A.chart l.1.1.1 l.1.2 = m from h1.2] at this
    have hone : L.lift k.1.1 k.1.1 (τ k m) (τ k m) = 1 := by
      have hn := (L.liftsRotation _ k.2.1 _ k.2.1 _ hx _ hx rfl).1
      refine mul_left_cancel₀ (norm_ne_zero_iff.1 (hn ▸ one_ne_zero)) ?_
      rw [L.lift_comp _ k.2.1 _ k.2.1 _ k.2.1 _ hx _ hx _ hx rfl rfl, mul_one]
    have hs1 : s k l m = 1 := by
      show (star (c k.1.1.1 (τ l m)) * L.lift k.1.1 k.1.1 (τ k m) (τ l m) *
        c k.1.1.1 (τ k m)).re = 1
      rw [hτl, hone, mul_one, (unit_mul_star (hnorm _ _ (hreg _ k.2.1 _ hx) hT1)).2]
      rfl
    have hm' : (⟨A.chart k.1.1.1 (τ k m), hT1⟩ : T) = m := Subtype.ext h1.2
    simp only [δ]
    rw [dif_pos ⟨⟨k.2.1, hx⟩, hT1⟩, hm', show d ⟨(k.1.1, τ k m), k.2.1, hx⟩ m = _ from
      hdd k l m ⟨hm, hl⟩, hs1, signParity, if_pos rfl, add_zero]
  have hW : ∀ (k : ι) (x : Coord n) (hx : A.chart k.1.1.1 x ∈ T), x ∈ V k →
      (⟨_, hx⟩ : T) ∈ W k ∧ δ k.1.1 x = paritySign (d k ⟨_, hx⟩) := fun k x hx hxk => by
    have h : (⟨_, hx⟩ : T) ∈ W k := ⟨x, hxk, rfl⟩
    refine ⟨h, ?_⟩
    rw [← hδ k _ h, hτ k x hxk]
  refine ⟨δ, fun p x => ?_, fun p hp x hx => ?_, fun p hp q hq x hx y hy h hm => ?_⟩
  · simp only [δ, paritySign]
    split_ifs <;> simp
  · let k : ι := ⟨(p, x), hp, hx.1⟩
    obtain ⟨h1, h2⟩ := hW k x hx.2 (hxV k)
    have hWo : IsOpen (W k) := (himg k).preimage continuous_subtype_val
    have hn : {m : T | d k m = d k ⟨_, hx.2⟩} ∈ 𝓝 (⟨_, hx.2⟩ : T) := by
      refine mem_of_superset ((hWo.isOpenMap_subtype_val _ ((hd k).isOpen_fiber
        (d k ⟨_, hx.2⟩))).mem_nhds ⟨⟨_, h1⟩, rfl, rfl⟩) ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hz
    obtain ⟨O, hO, hOs⟩ := mem_nhds_subtype _ _ _ |>.1 hn
    refine continuousWithinAt_const (b := δ p x) |>.congr_of_eventuallyEq ?_ rfl
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hV k).mem_nhds (hxV k)),
      ((A.continuousOn_chart p.1).continuousAt ((A.isOpen_domain p.1).mem_nhds
        (hreg p hp x hx.1).1)).continuousWithinAt.preimage_mem_nhdsWithin hO] with y hy hyV hyO
    rw [h2, (hW k y hy.2 hyV).2, hOs (show (⟨_, hy.2⟩ : T) ∈ _ from hyO)]
  · let k : ι := ⟨(p, x), hp, hx⟩
    let l : ι := ⟨(q, y), hq, hy⟩
    obtain ⟨h1, h2⟩ := hW k x hm (hxV k)
    obtain ⟨h3, h4⟩ := hW l y (h ▸ hm) (hxV l)
    have hm' : (⟨A.chart q.1 y, h ▸ hm⟩ : T) = ⟨_, hm⟩ := Subtype.ext h.symm
    have e1 := he p hp q hq x hx y hy h hm
    have h5 : s k l ⟨_, hm⟩ = e p q x y := by
      have h6 : τ l (A.chart p.1 x) = y := by rw [h]; exact hτ l y (hxV l)
      show e p q (τ k (A.chart p.1 x)) (τ l (A.chart p.1 x)) = _
      rw [h6, show τ k (A.chart p.1 x) = x from hτ k x (hxV k)]
    rw [hm'] at h3 h4
    rw [mul_smul_comm, e1.2, smul_smul, h2, h4, hdd k l _ ⟨h1, h3⟩, paritySign_add, h5,
      paritySign_signParity e1.1]

/-- **Frames over contractible sets.**  If the changes of frames over a contractible set come from
unit quaternions on the charts, each lift has a frame that is equal to these up to signs. -/
theorem exists_isSpinFrame (L : SpinLift P R) {T : Set M} (hT : T ⊆ R)
    [ContractibleSpace T] {c : A.Index → Coord n → ℍ[ℝ]}
    (hc : ∀ i, ContinuousOn (c i) {x | A.IsRegularPoint i x ∧ A.chart i x ∈ T})
    (hl : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
      A.chart i x ∈ T → LiftsRotation (c j y * star (c i x)) (P.transition i j x y)) :
    ∃ Φ, IsSpinFrame L T Φ ∧ ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ T →
      Φ p x = c p.1 x ∨ Φ p x = -c p.1 x := by
  obtain ⟨δ, h1, h2, h3⟩ := exists_sign_of_contractible L hT hc hl
  have hreg : ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.IsRegularPoint p.1 x := fun p hp x hx =>
    ((L.isOpen_piece p hp).2 x hx).1
  refine ⟨fun p x => δ p x • c p.1 x, ⟨fun p hp x hx hm => ?_, h3, fun p hp => (h2 p hp).smul
    ((hc p.1).mono fun x hx => ⟨hreg p hp x hx.1, hx.2⟩)⟩, fun p _ x _ _ => ?_⟩
  · have h := (hl _ _ x x (hreg p hp x hx) (hreg p hp x hx) rfl hm).1
    rw [norm_mul, norm_star] at h
    have h4 : ‖c p.1 x‖ = 1 := by nlinarith [norm_nonneg (c p.1 x)]
    rcases h1 p x with e | e <;> simp [e, h4]
  · rcases h1 p x with e | e <;> simp [e]

omit [IsManifold I ∞ M] in
/-- A frame times a unit quaternion is a frame. -/
theorem IsSpinFrame.mul_const {L : SpinLift P R} {T : Set M}
    {Φ : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]} (h : IsSpinFrame L T Φ) {q : ℍ[ℝ]}
    (hq : ‖q‖ = 1) : IsSpinFrame L T fun p x => Φ p x * q where
  norm_eq_one p hp x hx hm := by rw [norm_mul, h.norm_eq_one p hp x hx hm, hq, one_mul]
  lift_mul p hp q' hq' x hx y hy e hm := by
    rw [← mul_assoc, h.lift_mul p hp q' hq' x hx y hy e hm]
  continuousOn p hp := (h.continuousOn p hp).mul continuousOn_const

omit [IsManifold I ∞ M] in
/-- A frame restricts. -/
theorem IsSpinFrame.mono {L : SpinLift P R} {T T' : Set M}
    {Φ : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]} (h : IsSpinFrame L T Φ) (hT : T' ⊆ T) :
    IsSpinFrame L T' Φ where
  norm_eq_one p hp x hx hm := h.norm_eq_one p hp x hx (hT hm)
  lift_mul p hp q hq x hx y hy e hm := h.lift_mul p hp q hq x hx y hy e (hT hm)
  continuousOn p hp := (h.continuousOn p hp).mono fun _ hx => ⟨hx.1, hT hx.2⟩

/-- **The quotient of two frames** is constant on a connected set where it takes two values. -/
theorem IsSpinFrame.exists_eq_mul {L : SpinLift P R} {T : Set M} (hT : T ⊆ R)
    (hTc : IsPreconnected T) {Φ Φ' : A.Index × Set (Coord n) → Coord n → ℍ[ℝ]}
    (h : IsSpinFrame L T Φ) (h' : IsSpinFrame L T Φ') {c : ℍ[ℝ]}
    (hc : ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ T →
      Φ' p x = Φ p x * c ∨ Φ' p x = Φ p x * -c) :
    ∃ q, (q = c ∨ q = -c) ∧ ∀ p ∈ L.pieces, ∀ x ∈ p.2, A.chart p.1 x ∈ T → Φ' p x = Φ p x * q := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨m₀, hm₀⟩
  · exact ⟨c, Or.inl rfl, fun _ _ _ _ h => h.elim⟩
  obtain ⟨p₀, -⟩ := L.exists_piece m₀ (hT hm₀)
  have : Nonempty (A.Index × Set (Coord n)) := ⟨p₀⟩
  choose! p hp x hx hpx using L.exists_piece
  let j : M → ℍ[ℝ] := fun m => star (Φ (p m) (x m)) * Φ' (p m) (x m)
  have hj : ∀ q ∈ L.pieces, ∀ y ∈ q.2, A.chart q.1 y ∈ T →
      star (Φ q y) * Φ' q y = j (A.chart q.1 y) := fun q hq y hy hm => by
    have hm' := hT hm
    have e := hpx _ hm'
    have hl := unit_mul_star (L.liftsRotation _ (hp _ hm') q hq _ (hx _ hm') y hy e).1
    have hm1 : A.chart (p (A.chart q.1 y)).1 (x (A.chart q.1 y)) ∈ T := by rwa [e]
    rw [← h.lift_mul _ (hp _ hm') q hq _ (hx _ hm') y hy e hm1,
      ← h'.lift_mul _ (hp _ hm') q hq _ (hx _ hm') y hy e hm1, star_mul, mul_assoc,
      ← mul_assoc (star (L.lift _ _ _ _)), hl.2, one_mul]
  have hΦ : ∀ q ∈ L.pieces, ∀ y ∈ q.2, A.chart q.1 y ∈ T → Φ' q y = Φ q y * j (A.chart q.1 y) :=
    fun q hq y hy hm => by
      rw [← hj q hq y hy hm, ← mul_assoc, (unit_mul_star (h.norm_eq_one q hq y hy hm)).1, one_mul]
  have hjc : ContinuousOn j T := fun m hm => by
    have hmR := hT hm
    obtain ⟨V, τ, hV, hxV, hVr, himg, hτ, hτc⟩ := exists_chartInverse A
      ((L.isOpen_piece _ (hp m hmR)).2 _ (hx m hmR)).1
    have hV' := hV.inter (L.isOpen_piece _ (hp m hmR)).1
    have himg' := (A.isOpen_image _ _ hV' fun r hr => (hVr hr.1).1).mem_nhds
      ⟨_, ⟨hxV, hx m hmR⟩, hpx m hmR⟩
    have hτm : τ m = x m := by
      conv_lhs => rw [← hpx m hmR]
      exact hτ _ hxV
    let D : Set (Coord n) := {y ∈ (p m).2 | A.chart (p m).1 y ∈ T}
    have hev : ∀ᶠ m' in 𝓝[T] m, τ m' ∈ D ∧ A.chart (p m).1 (τ m') = m' := by
      filter_upwards [nhdsWithin_le_nhds himg', self_mem_nhdsWithin] with m' h1 h2
      obtain ⟨y, hy, rfl⟩ := h1
      rw [hτ y hy.1]
      exact ⟨⟨hy.2, h2⟩, rfl⟩
    have ht : Tendsto τ (𝓝[T] m) (𝓝[D] (x m)) := tendsto_nhdsWithin_iff.2
      ⟨hτm ▸ (hτc.continuousOn.continuousAt (himg.mem_nhds ⟨_, hxV, hpx m hmR⟩)).continuousWithinAt,
        hev.mono fun _ h => h.1⟩
    have hxD : x m ∈ D := ⟨hx m hmR, by rwa [hpx m hmR]⟩
    have hc1 := ((h.continuousOn _ (hp m hmR) _ hxD).star.mul
      (h'.continuousOn _ (hp m hmR) _ hxD)).tendsto.comp ht
    refine Tendsto.congr' ?_ hc1
    filter_upwards [hev] with m' h1
    show star (Φ (p m) (τ m')) * Φ' (p m) (τ m') = j m'
    rw [hj _ (hp m hmR) _ h1.1.1 h1.1.2, h1.2]
  obtain ⟨q, hq, hqj⟩ := hTc.eqOn_const_of_mapsTo (T := {c, -c}) (toFinite _).isDiscrete hjc
    (fun m hm => by
      have hmR := hT hm
      have hm' : A.chart (p m).1 (x m) ∈ T := by rwa [hpx m hmR]
      have h1 := (unit_mul_star (h.norm_eq_one _ (hp m hmR) _ (hx m hmR) hm')).2
      rcases hc _ (hp m hmR) _ (hx m hmR) hm' with e | e <;> simp only [j, e]
      · left
        rw [← mul_assoc, h1, one_mul]
      · right
        rw [← mul_assoc, h1, one_mul]
        rfl) ⟨c, Or.inl rfl⟩
  exact ⟨q, by simpa using hq, fun p hp x hx hm => by rw [hΦ p hp x hx hm, hqj hm]; rfl⟩

/-- A function on a set is continuous if it is on finitely many relatively closed parts. -/
theorem continuousOn_of_finite_cover {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Finite ι] {D : Set X} {K : ι → Set X} {f : X → Y} (hcov : ∀ x ∈ D, ∃ i, x ∈ K i)
    (hK : ∀ i, ∀ x ∈ D, x ∉ K i → ∀ᶠ y in 𝓝[D] x, y ∉ K i)
    (hf : ∀ i, ContinuousOn f (D ∩ K i)) : ContinuousOn f D := by
  intro x hx
  have hD : D = ⋃ i, D ∩ K i := by
    rw [← inter_iUnion]
    exact (inter_eq_left.2 fun y hy => mem_iUnion.2 (hcov y hy)).symm
  unfold ContinuousWithinAt
  conv => enter [2]; rw [hD]
  rw [nhdsWithin_iUnion, tendsto_iSup]
  intro i
  by_cases h : x ∈ K i
  · exact hf i x ⟨hx, h⟩
  · have : 𝓝[D ∩ K i] x = ⊥ := by
      refine Filter.eventually_false_iff_eq_bot.1 ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono x inter_subset_left (hK i x hx h)]
        with y h1 h2
      exact h2 h1.2
    rw [this]
    exact tendsto_bot

end GaugeAnalysis.Marking

end
