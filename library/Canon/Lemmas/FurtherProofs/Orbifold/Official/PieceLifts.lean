/-
Lifts of bundles to determinant one over slices of the ends of a bifold.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ParallelFrame
import Canon.Lemmas.FurtherProofs.BifoldPart.Atlas
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Piece

/-!
# Lifts over products

On the ends of a bifold of dimension four the bundle is the pull-back of a bundle over a bifold of
dimension three, and so is its lift to determinant one.  An isomorphism of such bundles extends to
the lifts over a slice of the end if and only if its restriction to the slice extends.

## Main definition

* `FurtherProofs.Orbifold.Official.IsLiftPullBack`: lifts which are products on a piece.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.isCompatible_slice`,
  `FurtherProofs.Orbifold.Official.IsPiece.isCompatible_of_slice`: isomorphisms near a slice.
* `FurtherProofs.Orbifold.Official.IsPiece.isCompatible_slice_iff`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb
open FarTopology.Excision.ParallelFrame (lifts_mul)

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {S : Set M} {A' : BifoldAtlas 3 J M S} {P P' : BifoldBundle A}
  {Q Q' : BifoldBundle A'} {V V' : Set W} {U U' : Set M}

/-- On the product with the times in `T` the lift `L` is the pull-back of the lift `l`. -/
def IsLiftPullBack (L : SpinLift P V) (l : SpinLift Q U) (T : Set ℝ) (k : A'.Index → A.Index) :
    Prop :=
  (∀ p ∈ l.pieces, (k p.1, {z | z 0 ∈ T ∧ spacePart z ∈ p.2}) ∈ L.pieces) ∧
    ∀ p ∈ l.pieces, ∀ q ∈ l.pieces, ∀ x ∈ p.2, ∀ y ∈ q.2, A'.chart p.1 x = A'.chart q.1 y →
      ∀ t ∈ T, L.lift (k p.1, {z | z 0 ∈ T ∧ spacePart z ∈ p.2})
        (k q.1, {z | z 0 ∈ T ∧ spacePart z ∈ q.2}) (timeCons t x) (timeCons t y) = l.lift p q x y

/-- Functions of two points over one point of a bifold are continuous if they are so along the
changes of charts. -/
theorem continuousOn_pairs {n : ℕ} {B : BifoldAtlas n I W R} {i j : B.Index}
    {D D' : Set (Coord n)} {O : Set W} {F : Coord n → Coord n → ℍ[ℝ]}
    (hF : ∀ V ψ, B.IsLift i j V ψ →
      ContinuousOn (fun r => F r (ψ r)) {r ∈ V ∩ D | ψ r ∈ D' ∧ B.chart i r ∈ O})
    (hD : ∀ x ∈ D, B.IsRegularPoint i x) (hD' : ∀ x ∈ D', B.IsRegularPoint j x) :
    ContinuousOn (fun z : Coord n × Coord n => F z.1 z.2)
      {z | z.1 ∈ D ∧ z.2 ∈ D' ∧ B.chart i z.1 ∈ O ∧ B.chart i z.1 = B.chart j z.2} := by
  rintro ⟨x, y⟩ ⟨hx, hy, hO, he⟩
  dsimp only at hx hy hO he
  obtain ⟨N, ψ, hN, hxN, hNd, hψy, hψm, hψ, hψc⟩ :=
    B.exists_lift i j x (hD x hx).1 y (hD' y hy).1 he
  obtain ⟨k, hk, hyk, -⟩ := BifoldPart.exists_piece (O := ⊤) (hD' y hy) trivial univ_mem
  have h1 : ContinuousAt ψ x := hψ.continuousOn.continuousAt (hN.mem_nhds hxN)
  set Z := {z : Coord n × Coord n | z.1 ∈ D ∧ z.2 ∈ D' ∧ B.chart i z.1 ∈ O ∧
    B.chart i z.1 = B.chart j z.2}
  have h2 : Tendsto Prod.fst (𝓝[Z] (x, y)) (𝓝 x) := continuousAt_fst.mono_left nhdsWithin_le_nhds
  have h3 : Tendsto Prod.snd (𝓝[Z] (x, y)) (𝓝 y) := continuousAt_snd.mono_left nhdsWithin_le_nhds
  have h4 : ∀ᶠ z in 𝓝[Z] (x, y), z.1 ∈ N ∧ ψ z.1 = z.2 := by
    filter_upwards [h2.eventually (hN.mem_nhds hxN), self_mem_nhdsWithin,
      (h1.tendsto.comp h2).eventually (k.isOpen_domain.mem_nhds (hψy ▸ hyk)),
      h3.eventually (k.isOpen_domain.mem_nhds hyk)] with z h5 h6 h7 h8
    exact ⟨h5, k.injOn_chart h7 h8 (hk ▸ (hψc _ h5).trans h6.2.2.2)⟩
  have h5 := hF N ψ ⟨hN, hNd, hψm, hψ, hψc⟩ x ⟨⟨hxN, hx⟩, hψy ▸ hy, hO⟩
  have h6 : Tendsto Prod.fst (𝓝[Z] (x, y))
      (𝓝[{r ∈ N ∩ D | ψ r ∈ D' ∧ B.chart i r ∈ O}] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨h2, ?_⟩
    filter_upwards [h4, self_mem_nhdsWithin] with z h7 h8
    exact ⟨⟨h7.1, h8.1⟩, h7.2 ▸ h8.2.1, h8.2.2.1⟩
  have h7 := h5.tendsto.comp h6
  rw [hψy] at h7
  refine h7.congr' ?_
  filter_upwards [h4] with z h8 using congrArg (F z.1) h8.2

/-- The changes of frames of a lift are continuous. -/
theorem continuousOn_lift_pairs {n : ℕ} {B : BifoldAtlas n I W R} {P : BifoldBundle B}
    (L : SpinLift P V) {p q : B.Index × Set (Coord n)} (hp : p ∈ L.pieces) (hq : q ∈ L.pieces) :
    ContinuousOn (fun z : Coord n × Coord n => L.lift p q z.1 z.2)
      {z | z.1 ∈ p.2 ∧ z.2 ∈ q.2 ∧ B.chart p.1 z.1 = B.chart q.1 z.2} :=
  (continuousOn_pairs (O := univ) (fun N ψ hψ => (L.continuousOn_lift p hp q hq N ψ hψ).mono
    fun _ hr => ⟨hr.1, hr.2.1⟩) (fun x hx => ((L.isOpen_piece p hp).2 x hx).1)
      fun x hx => ((L.isOpen_piece q hq).2 x hx).1).mono fun _ hz => ⟨hz.1, hz.2.1, trivial, hz.2.2⟩

section

variable {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ} {c : ℝ × M → W}
  {k : A'.Index → A.Index} (h : IsPiece g g' T c k)
include h

/-- Near a point of a slice the points of the slice have continuous coordinates in a chart. -/
private theorem IsPiece.exists_space {t : ℝ} (ht : t ∈ T) {i : A.Index} {r : Coord 4}
    (hr : r ∈ A.domain i) {j : A'.Index} {D : Set (Coord 3)} (hD : IsOpen D) {x : Coord 3}
    (hx : x ∈ A'.domain j) (hxD : x ∈ D) (he : A.chart i r = c (t, A'.chart j x)) :
    ∃ a : Coord 4 → Coord 3, ContinuousAt a r ∧ a r = x ∧
      ∀ᶠ s in 𝓝 r, a s ∈ D ∧ ∀ m, A.chart i s = c (t, m) → A'.chart j (a s) = m := by
  obtain ⟨N, φ, hN, hrN, -, hφx, hφm, hφ, hφc⟩ := A.exists_lift i (k j) r hr (timeCons t x)
    (h.timeCons_mem ht hx) (he.trans (h.chart_timeCons j ht hx).symm)
  have h1 : ContinuousAt (fun s => timeEquiv.symm (φ s)) r :=
    timeEquiv.symm.continuous.continuousAt.comp (hφ.continuousOn.continuousAt (hN.mem_nhds hrN))
  have h2 : (timeEquiv.symm (φ r)).2 = x := by rw [hφx]; rfl
  refine ⟨fun s => (timeEquiv.symm (φ s)).2, h1.snd, h2, ?_⟩
  filter_upwards [h1.snd.eventually_mem (hD.mem_nhds (h2.symm ▸ hxD)), hN.mem_nhds hrN] with s h3 h4
  refine ⟨h3, fun m hm => ?_⟩
  have h5 : (timeEquiv.symm (φ s)).1 ∈ T ∧ (timeEquiv.symm (φ s)).2 ∈ A'.domain j :=
    (h.domain_eq j).le (hφm h4)
  have h6 := hφc s h4
  rw [← timeEquiv.apply_symm_apply (φ s), timeEquiv_apply, h.chart_timeCons j h5.1 h5.2, hm] at h6
  exact congrArg Prod.snd (h.injOn ⟨h5.1, trivial⟩ ⟨ht, trivial⟩ h6)

variable {t : ℝ} (ht : t ∈ T)
include ht

/-- Points of two charts over one point of the slice. -/
private theorem IsPiece.chart_eq {i j : A'.Index} {x y : Coord 3} (hx : A'.IsRegularPoint i x)
    (hy : A'.IsRegularPoint j y) (e : A'.chart i x = A'.chart j y) :
    A.chart (k i) (timeCons t x) = A.chart (k j) (timeCons t y) := by
  rw [h.chart_timeCons i ht hx.1, h.chart_timeCons j ht hy.1, e]

variable {L : SpinLift P V} {L' : SpinLift P' V'} {l : SpinLift Q U} {l' : SpinLift Q' U'}
  (hP' : IsPullBack P' Q' T k) (hL : IsLiftPullBack L l T k) (hL' : IsLiftPullBack L' l' T k)
  {τ : FrameZeroForm A} {O : Set M}
include hP' hL hL'

/-- An isomorphism which lifts over the slice lifts in dimension three. -/
theorem IsPiece.isCompatible_slice (hu : L.IsCompatible L' (c '' ({t} ×ˢ O)) τ) :
    l.IsCompatible l' O fun i x => τ (k i) (timeCons t x) := by
  obtain ⟨u, hu1, hu2, hu3⟩ := hu
  have hl {p} (hp : p ∈ l.pieces) {x} (hx : x ∈ p.2) := ((l.isOpen_piece p hp).2 x hx).1
  have hl' {p} (hp : p ∈ l'.pieces) {x} (hx : x ∈ p.2) := ((l'.isOpen_piece p hp).2 x hx).1
  have hm {i x} (hx : A'.IsRegularPoint i x) (hm : A'.chart i x ∈ O) :
      A.chart (k i) (timeCons t x) ∈ c '' ({t} ×ˢ O) :=
    h.chart_timeCons i ht hx.1 ▸ ⟨(t, _), ⟨rfl, hm⟩, rfl⟩
  have hK {D : Set (Coord 3)} {x} (hx : x ∈ D) :
      timeCons t x ∈ {z : Coord 4 | z 0 ∈ T ∧ spacePart z ∈ D} := ⟨ht, hx⟩
  refine ⟨fun p q x y => u (k p.1, {z | z 0 ∈ T ∧ spacePart z ∈ p.2})
      (k q.1, {z | z 0 ∈ T ∧ spacePart z ∈ q.2}) (timeCons t x) (timeCons t y),
    fun p hp q hq x hx y hy e hx' => ?_,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hx'' => ?_,
    fun p hp q hq N ψ hψ => ?_⟩
  · rw [← hP' p.1 q.1 x y (hl hp hx) (hl' hq hy) e t ht]
    exact hu1 _ (hL.1 p hp) _ (hL'.1 q hq) _ (hK hx) _ (hK hy)
      (h.chart_eq ht (hl hp hx) (hl' hq hy) e) (hm (hl hp hx) hx')
  · rw [← hL.2 p hp p' hp' x hx x' hx' e t ht,
      ← hL'.2 q hq q' hq' y hy y' hy' (e'.symm.trans e'') t ht]
    exact hu2 _ (hL.1 p hp) _ (hL.1 p' hp') _ (hL'.1 q hq) _ (hL'.1 q' hq') _ (hK hx) _ (hK hx') _
      (hK hy) _ (hK hy') (h.chart_eq ht (hl hp hx) (hl hp' hx') e)
      (h.chart_eq ht (hl hp hx) (hl' hq hy) e') (h.chart_eq ht (hl hp hx) (hl' hq' hy') e'')
      (hm (hl hp hx) hx'')
  · have h1 : Continuous (timeCons t) := timeEquiv.continuous.comp (Continuous.prodMk_right t)
    refine (continuousOn_pairs (hu3 _ (hL.1 p hp) _ (hL'.1 q hq))
      (fun z hz => ((L.isOpen_piece _ (hL.1 p hp)).2 z hz).1)
      (fun z hz => ((L'.isOpen_piece _ (hL'.1 q hq)).2 z hz).1)).comp
      (f := fun r => (timeCons t r, timeCons t (ψ r))) (h1.continuousOn.prodMk
        (h1.comp_continuousOn (hψ.2.2.2.1.continuousOn.mono fun r hr => hr.1.1))) fun r hr => ?_
    exact ⟨hK hr.1.2, hK hr.2.1, hm (hl hp hr.1.2) hr.2.2,
      h.chart_eq ht (hl hp hr.1.2) (hl' hq hr.2.1) (hψ.2.2.2.2 r hr.1.1).symm⟩

/-- An isomorphism near the slice which lifts in dimension three lifts over the slice. -/
theorem IsPiece.isCompatible_of_slice (hτ : ∀ {i j x y}, A.IsRegularPoint i x →
      A.IsRegularPoint j y → A.chart i x = A.chart j y → A.chart i x ∈ c '' ({t} ×ˢ O) →
        P'.transition i j x y * τ i x = τ j y * P.transition i j x y) (hO : O ⊆ U ∩ U')
    (hu : l.IsCompatible l' O fun i x => τ (k i) (timeCons t x)) :
    L.IsCompatible L' (c '' ({t} ×ˢ O)) τ := by
  obtain ⟨u, hu1, hu2, hu3⟩ := hu
  let K (p : A'.Index × Set (Coord 3)) : A.Index × Set (Coord 4) :=
    (k p.1, {z | z 0 ∈ T ∧ spacePart z ∈ p.2})
  have hl {p} (hp : p ∈ l.pieces) {x} (hx : x ∈ p.2) := ((l.isOpen_piece p hp).2 x hx).1
  have hl' {p} (hp : p ∈ l'.pieces) {x} (hx : x ∈ p.2) := ((l'.isOpen_piece p hp).2 x hx).1
  have hK {p : A'.Index × Set (Coord 3)} {x} (hx : x ∈ p.2) : timeCons t x ∈ (K p).2 := ⟨ht, hx⟩
  have hc {i x} (hx : A'.IsRegularPoint i x) : A.chart (k i) (timeCons t x) = c (t, A'.chart i x) :=
    h.chart_timeCons i ht hx.1
  -- the points over a point of the slice
  have hw {w : W} (hw : w ∈ c '' ({t} ×ˢ O)) : ∃ p₀ ∈ l.pieces, ∃ q₀ ∈ l'.pieces, ∃ x₀ ∈ p₀.2,
      ∃ y₀ ∈ q₀.2, A'.chart p₀.1 x₀ = A'.chart q₀.1 y₀ ∧ A'.chart p₀.1 x₀ ∈ O ∧
        w = c (t, A'.chart p₀.1 x₀) := by
    obtain ⟨⟨s, m⟩, ⟨hs, hm⟩, hmc⟩ := hw
    obtain ⟨p₀, hp₀, x₀, hx₀, rfl⟩ := l.exists_piece m (hO hm).1
    obtain ⟨q₀, hq₀, y₀, hy₀, e₀⟩ := l'.exists_piece _ (hO hm).2
    exact ⟨p₀, hp₀, q₀, hq₀, x₀, hx₀, y₀, hy₀, e₀.symm, hm, (mem_singleton_iff.1 hs) ▸ hmc.symm⟩
  -- the lift does not depend on them
  have hv (p q x y) : ∃ v : ℍ[ℝ], p ∈ L.pieces → q ∈ L'.pieces → x ∈ p.2 → y ∈ q.2 →
      A.chart p.1 x = A.chart q.1 y → ∀ p₀ ∈ l.pieces, ∀ q₀ ∈ l'.pieces, ∀ x₀ ∈ p₀.2,
        ∀ y₀ ∈ q₀.2, A'.chart p₀.1 x₀ = A'.chart q₀.1 y₀ → A'.chart p₀.1 x₀ ∈ O →
          A.chart p.1 x = c (t, A'.chart p₀.1 x₀) → L'.lift (K q₀) q (timeCons t y₀) y *
            u p₀ q₀ x₀ y₀ * L.lift p (K p₀) x (timeCons t x₀) = v := by
    by_cases hex : ∃ p₀ ∈ l.pieces, ∃ q₀ ∈ l'.pieces, ∃ x₀ ∈ p₀.2, ∃ y₀ ∈ q₀.2,
      A'.chart p₀.1 x₀ = A'.chart q₀.1 y₀ ∧ A'.chart p₀.1 x₀ ∈ O ∧
        A.chart p.1 x = c (t, A'.chart p₀.1 x₀)
    · obtain ⟨p₁, hp₁, q₁, hq₁, x₁, hx₁, y₁, hy₁, e₁, m₁, c₁⟩ := hex
      refine ⟨L'.lift (K q₁) q (timeCons t y₁) y * u p₁ q₁ x₁ y₁ *
        L.lift p (K p₁) x (timeCons t x₁),
          fun hp hq hx hy e p₀ hp₀ q₀ hq₀ x₀ hx₀ y₀ hy₀ e₀ _ c₀ => ?_⟩
      have e₂ : A'.chart p₁.1 x₁ = A'.chart p₀.1 x₀ :=
        congrArg Prod.snd (h.injOn ⟨ht, trivial⟩ ⟨ht, trivial⟩ (c₁.symm.trans c₀))
      have e₃ : A'.chart q₁.1 y₁ = A'.chart q₀.1 y₀ := e₁.symm.trans (e₂.trans e₀)
      have h1 := L'.lift_comp (K q₁) (hL'.1 q₁ hq₁) (K q₀) (hL'.1 q₀ hq₀) q hq _ (hK hy₁) _
        (hK hy₀) y hy (h.chart_eq ht (hl' hq₁ hy₁) (hl' hq₀ hy₀) e₃)
          ((hc (hl' hq₀ hy₀)).trans (e₀ ▸ c₀.symm.trans e))
      have h2 := L.lift_comp p hp (K p₁) (hL.1 p₁ hp₁) (K p₀) (hL.1 p₀ hp₀) x hx _ (hK hx₁) _
        (hK hx₀) (c₁.trans (hc (hl hp₁ hx₁)).symm) (h.chart_eq ht (hl hp₁ hx₁) (hl hp₀ hx₀) e₂)
      have h3 := hu2 p₁ hp₁ p₀ hp₀ q₁ hq₁ q₀ hq₀ x₁ hx₁ x₀ hx₀ y₁ hy₁ y₀ hy₀ e₂ e₁ (e₂.trans e₀) m₁
      rw [← h1, ← h2, hL'.2 q₁ hq₁ q₀ hq₀ y₁ hy₁ y₀ hy₀ e₃ t ht,
        hL.2 p₁ hp₁ p₀ hp₀ x₁ hx₁ x₀ hx₀ e₂ t ht, mul_assoc _ (l'.lift _ _ _ _), ← h3]
      simp only [mul_assoc]
    · exact ⟨0, fun _ _ _ _ _ p₀ hp₀ q₀ hq₀ x₀ hx₀ y₀ hy₀ e₀ m₀ c₀ =>
        absurd ⟨p₀, hp₀, q₀, hq₀, x₀, hx₀, y₀, hy₀, e₀, m₀, c₀⟩ hex⟩
  choose v hv using hv
  refine ⟨v, fun p hp q hq x hx y hy e hm => ?_,
    fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm => ?_,
    fun p hp q hq N ψ hψ r hr => ?_⟩
  · obtain ⟨p₀, hp₀, q₀, hq₀, x₀, hx₀, y₀, hy₀, e₀, hm', hmc⟩ := hw hm
    have h1 : A.chart p.1 x = A.chart (k p₀.1) (timeCons t x₀) := hmc.trans (hc (hl hp₀ hx₀)).symm
    have h2 := h.chart_eq ht (hl hp₀ hx₀) (hl' hq₀ hy₀) e₀
    have h3 := h2.symm.trans (h1.symm.trans e)
    have hx' := ((L.isOpen_piece p hp).2 x hx).1
    have hx₀' := ((L.isOpen_piece _ (hL.1 p₀ hp₀)).2 _ (hK hx₀)).1
    have hy₀' := ((L'.isOpen_piece _ (hL'.1 q₀ hq₀)).2 _ (hK hy₀)).1
    have h4 : P'.transition (k q₀.1) q.1 (timeCons t y₀) y * (Q'.transition p₀.1 q₀.1 x₀ y₀ *
        τ (k p₀.1) (timeCons t x₀)) * P.transition p.1 (k p₀.1) x (timeCons t x₀) =
          P'.transition p.1 q.1 x y * τ p.1 x := by
      rw [← hP' p₀.1 q₀.1 x₀ y₀ (hl hp₀ hx₀) (hl' hq₀ hy₀) e₀ t ht, mul_assoc, mul_assoc _ (τ _ _),
        ← hτ hx' hx₀' h1 hm, ← mul_assoc (P'.transition (k p₀.1) _ _ _),
        P'.transition_comp _ _ _ _ _ _ hx' hx₀' hy₀' h1 h2, ← mul_assoc,
        P'.transition_comp _ _ _ _ _ _ hx' hy₀' ((L'.isOpen_piece q hq).2 y hy).1 (h1.trans h2) h3]
    rw [← hv p q x y hp hq hx hy e p₀ hp₀ q₀ hq₀ x₀ hx₀ y₀ hy₀ e₀ hm' hmc, ← h4]
    exact lifts_mul (lifts_mul (L'.liftsRotation (K q₀) (hL'.1 q₀ hq₀) q hq _ (hK hy₀) y hy h3)
      (hu1 p₀ hp₀ q₀ hq₀ x₀ hx₀ y₀ hy₀ e₀ hm'))
        (L.liftsRotation p hp (K p₀) (hL.1 p₀ hp₀) x hx _ (hK hx₀) h1)
  · obtain ⟨p₀, hp₀, q₀, hq₀, x₀, hx₀, y₀, hy₀, e₀, hm, hmc⟩ := hw hm
    have h1 : A.chart p.1 x = A.chart (k p₀.1) (timeCons t x₀) := hmc.trans (hc (hl hp₀ hx₀)).symm
    have h2 : A.chart (k q₀.1) (timeCons t y₀) = A.chart q.1 y :=
      (h.chart_eq ht (hl hp₀ hx₀) (hl' hq₀ hy₀) e₀).symm.trans (h1.symm.trans e')
    rw [← hv p q x y hp hq hx hy e' p₀ hp₀ q₀ hq₀ x₀ hx₀ y₀ hy₀ e₀ hm hmc,
      ← hv p' q' x' y' hp' hq' hx' hy' (e.symm.trans e'') p₀ hp₀ q₀ hq₀ x₀ hx₀ y₀ hy₀ e₀ hm
        (e.symm.trans hmc), mul_assoc _ (L.lift _ _ _ _), L.lift_comp p hp p' hp' (K p₀)
          (hL.1 p₀ hp₀) x hx x' hx' _ (hK hx₀) e (e.symm.trans h1), ← mul_assoc, ← mul_assoc,
      L'.lift_comp (K q₀) (hL'.1 q₀ hq₀) q hq q' hq' _ (hK hy₀) y hy y' hy' h2 (e'.symm.trans e'')]
  · obtain ⟨p₀, hp₀, q₀, hq₀, x₀, hx₀, y₀, hy₀, e₀, hm, hmc⟩ := hw hr.2.2
    have hr' := ((L.isOpen_piece p hp).2 r hr.1.2).1.1
    have hψ' {s} (hs : s ∈ N) : A.chart p.1 s = A.chart q.1 (ψ s) := (hψ.2.2.2.2 s hs).symm
    obtain ⟨a, ha, rfl, ha'⟩ :=
      h.exists_space ht hr' (l.isOpen_piece p₀ hp₀).1 (hl hp₀ hx₀).1 hx₀ hmc
    obtain ⟨b, hb, rfl, hb'⟩ :=
      h.exists_space ht hr' (l'.isOpen_piece q₀ hq₀).1 (hl' hq₀ hy₀).1 hy₀ (e₀ ▸ hmc)
    set Z := {r ∈ N ∩ p.2 | ψ r ∈ q.2 ∧ A.chart p.1 r ∈ c '' ({t} ×ˢ O)}
    have h1 : ∀ᶠ s in 𝓝[Z] r, s ∈ Z ∧ a s ∈ p₀.2 ∧ b s ∈ q₀.2 ∧
        A'.chart p₀.1 (a s) = A'.chart q₀.1 (b s) ∧ A'.chart p₀.1 (a s) ∈ O ∧
          A.chart p.1 s = c (t, A'.chart p₀.1 (a s)) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ha', nhdsWithin_le_nhds hb']
        with s hs h2 h3
      obtain ⟨⟨s', m⟩, ⟨hs', hm⟩, h1⟩ := hs.2.2
      obtain rfl : s' = t := hs'
      have h4 := h2.2 m h1.symm
      exact ⟨hs, h2.1, h3.1, h4.trans (h3.2 m h1.symm).symm, h4 ▸ hm, h4 ▸ h1.symm⟩
    have ht' : Continuous (timeCons t) := timeEquiv.continuous.comp (Continuous.prodMk_right t)
    have h2 : Tendsto a (𝓝[Z] r) (𝓝 (a r)) := ha.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto b (𝓝[Z] r) (𝓝 (b r)) := hb.mono_left nhdsWithin_le_nhds
    have h4 : Tendsto ψ (𝓝[Z] r) (𝓝 (ψ r)) :=
      (hψ.2.2.2.1.continuousOn.continuousAt (hψ.1.mem_nhds hr.1.1)).mono_left nhdsWithin_le_nhds
    have h5 {s} (hs : a s ∈ p₀.2) (e : A.chart p.1 s = c (t, A'.chart p₀.1 (a s))) :
        A.chart p.1 s = A.chart (k p₀.1) (timeCons t (a s)) := e.trans (hc (hl hp₀ hs)).symm
    have h6 := (continuousOn_pairs (hu3 p₀ hp₀ q₀ hq₀) (fun x hx => hl hp₀ hx)
      (fun x hx => hl' hq₀ hx) (a r, b r) ⟨hx₀, hy₀, hm, e₀⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨h2.prodMk_nhds h3, h1.mono fun s hs =>
          ⟨hs.2.1, hs.2.2.1, hs.2.2.2.2.1, hs.2.2.2.1⟩⟩)
    have h7 := (continuousOn_lift_pairs L hp (hL.1 p₀ hp₀) (r, timeCons t (a r))
      ⟨hr.1.2, hK hx₀, h5 hx₀ hmc⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds ((ht'.tendsto _).comp h2),
          h1.mono fun s hs => ⟨hs.1.1.2, hK hs.2.1, h5 hs.2.1 hs.2.2.2.2.2⟩⟩)
    have h8 := (continuousOn_lift_pairs L' (hL'.1 q₀ hq₀) hq (timeCons t (b r), ψ r)
      ⟨hK hy₀, hr.2.1, (h.chart_eq ht (hl hp₀ hx₀) (hl' hq₀ hy₀) e₀).symm.trans
        ((h5 hx₀ hmc).symm.trans (hψ' hr.1.1))⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨((ht'.tendsto _).comp h3).prodMk_nhds h4, h1.mono fun s hs => ⟨hK hs.2.2.1, hs.1.2.1,
            (h.chart_eq ht (hl hp₀ hs.2.1) (hl' hq₀ hs.2.2.1) hs.2.2.2.1).symm.trans
              ((h5 hs.2.1 hs.2.2.2.2.2).symm.trans (hψ' hs.1.1.1))⟩⟩)
    have h9 {s} (hs : s ∈ Z) := hv p q s (ψ s) hp hq hs.1.2 hs.2.1 (hψ' hs.1.1) p₀ hp₀ q₀ hq₀
    have h10 := (h8.mul h6).mul h7
    rw [h9 hr _ hx₀ _ hy₀ e₀ hm hmc] at h10
    exact h10.congr' (h1.mono fun s hs => h9 hs.1 _ hs.2.1 _ hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1
      hs.2.2.2.2.2)

end

/-- **Isomorphisms over a product** lift to determinant one over a slice if their slice does. -/
theorem IsPiece.isCompatible_slice_iff {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ}
    {c : ℝ × M → W} {k : A'.Index → A.Index} (h : IsPiece g g' T c k)
    (hP' : IsPullBack P' Q' T k) {L : SpinLift P V} {L' : SpinLift P' V'} {l : SpinLift Q U}
    {l' : SpinLift Q' U'} (hL : IsLiftPullBack L l T k) (hL' : IsLiftPullBack L' l' T k)
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso P' τ) {t : ℝ} (ht : t ∈ T) {O : Set M}
    (hO : O ⊆ U ∩ U') : l.IsCompatible l' O (fun i x => τ (k i) (timeCons t x)) ↔
      L.IsCompatible L' (c '' ({t} ×ˢ O)) τ :=
  ⟨h.isCompatible_of_slice ht hP' hL hL' (fun hx hy e _ => hτ.2.2 _ _ _ _ hx hy e) hO,
    h.isCompatible_slice ht hP' hL hL'⟩

end FurtherProofs.Orbifold.Official
