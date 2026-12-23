/-
Bundles with lifts over the standard cobordism of a crossing.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Marked
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Half

/-!
# Lifts over standard cobordisms

A bundle over the standard cobordism from `Y` to the orbifold `Y'` which arises from `Y` by cutting
and gluing crosswise comes from `Y` on one of its parts and from `S` on the other one.  Then it
comes from `Y` at early times and from `Y'` at late times, and the lifts of the bundles over `Y` and
`Y'` to the unit quaternions give one over the cobordism.

## Main results

* `FurtherProofs.Orbifold.Join.IsCobordism.agreesAlong_early`: the bundle at early times.
* `FurtherProofs.Orbifold.Join.IsCobordism.agreesAlong_late`: the bundle at late times.
* `FurtherProofs.Orbifold.Join.IsMarkedCrossing.exists_isUnitLift`: **the lift.**
-/

open scoped Manifold Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

section Sheets

variable {Y W S N : Type*} [TopologicalSpace Y] [TopologicalSpace W] [TopologicalSpace S]
  [TopologicalSpace N] {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {a : Bool → OpenPartialHomeomorph (ℝ × S) W} {φ : Y ≃ W} {Θ : Set ℝ}

/-- At the times of `Θ` the double covering of the plane has two sheets, which belong to the collars
`a` of `S` in `W`. -/
private structure IsSheeted (u : Bool → OpenPartialHomeomorph (ℝ × S) Y)
    (a : Bool → OpenPartialHomeomorph (ℝ × S) W) (φ : Y ≃ W) (Θ : Set ℝ) : Prop where
  source_eq (b : Bool) : (a b).source = univ
  apply_zero (b : Bool) (x : S) : φ (u b (0, x)) = a b (0, x)
  exists_apply_eq (b : Bool) (q : ℝ × S) : ∃ b', φ (u b q) = a b' q
  exists_sheet (b : Bool) {s : ℝ} : s ∈ Θ → ∃ w ≠ 0, square w = ⟨0, s⟩ ∧ ∀ᶠ z in 𝓝 w,
    (square z).re ≠ 0 → ∀ x, φ (u (decide (0 < z.re)) ((square z).re, x)) = a b ((square z).re, x)

/-- At early times the sheets belong to the collars in `Y`. -/
private theorem IsPair.isSheeted (hu : IsPair u) (hΘ : ∀ s ∈ Θ, s < 0) :
    IsSheeted u u (.refl Y) Θ where
  source_eq := hu.source_eq
  apply_zero _ _ := rfl
  exists_apply_eq b _ := ⟨b, rfl⟩
  exists_sheet b s hs := by
    have h1 : 0 < √(-s) := Real.sqrt_pos.2 (neg_pos.2 (hΘ s hs))
    have h2 : √(-s) ^ 2 = -s := Real.sq_sqrt (neg_pos.2 (hΘ s hs)).le
    have h3 (w : ℂ) (h : w.im = 0) (h' : w.re ^ 2 = -s) : square w = ⟨0, s⟩ :=
      Complex.ext (by rw [re_square, h]; ring) (by rw [im_square, h, h']; ring)
    cases b
    · refine ⟨⟨-√(-s), 0⟩, fun h => h1.ne' (neg_eq_zero.1 (congrArg Complex.re h)),
        h3 _ rfl (by rw [neg_sq, h2]), ?_⟩
      filter_upwards [Complex.continuous_re.continuousAt.eventually_lt continuousAt_const
        (neg_lt_zero.2 h1)] with z hz _ x
      rw [decide_eq_false hz.not_gt]
      rfl
    · refine ⟨⟨√(-s), 0⟩, fun h => h1.ne' (congrArg Complex.re h), h3 _ rfl h2, ?_⟩
      filter_upwards [continuousAt_const.eventually_lt Complex.continuous_re.continuousAt h1]
        with z hz _ x
      rw [decide_eq_true hz]
      rfl

/-- The line times the complement of the middles. -/
private theorem IsCobordism.mem_source {j : OpenPartialHomeomorph (ℝ × Y) N}
    {k : OpenPartialHomeomorph (ℝ × ℝ × S) N} (h : IsCobordism u j k) {q : ℝ × Y} :
    q ∈ j.source ↔ ∀ b x, u b (0, x) ≠ q.2 := by
  rw [h.source_left]
  rfl

/-- The tubes off the middles of the collars. -/
private theorem IsCobordism.tube_mem_source {j : OpenPartialHomeomorph (ℝ × Y) N}
    {k : OpenPartialHomeomorph (ℝ × ℝ × S) N} (h : IsCobordism u j k) (hu : IsPair u)
    {z : ℝ × ℝ × S} (hz : (square (toPlane z)).re ≠ 0) (b : Bool) :
    tube (u b) (planeMap square z) ∈ j.source :=
  h.mem_source.2 fun _ _ hx => hz (congrArg Prod.fst (hu.apply_eq_iff.1 hx).2).symm

/-- Near the middles of the collars, the cobordism at the times of `Θ` is a part of the product of
`S` and the plane. -/
private theorem IsSheeted.exists_eventually_eq [T2Space N] (ha : IsSheeted u a φ Θ)
    {j : OpenPartialHomeomorph (ℝ × Y) N} {k : OpenPartialHomeomorph (ℝ × ℝ × S) N}
    {c : OpenPartialHomeomorph (ℝ × W) N} (h : IsCobordism u j k) (hu : IsPair u)
    (hc : c.source = Θ ×ˢ univ)
    (hcj : ∀ s ∈ Θ, ∀ y, (∀ b x, u b (0, x) ≠ y) → c (s, φ y) = j (s, y)) (b : Bool) {s : ℝ}
    (hs : s ∈ Θ) (x : S) :
    ∃ p : ℝ × ℝ × S, p.2.2 = x ∧ toPlane p ≠ 0 ∧ square (toPlane p) = ⟨0, s⟩ ∧
      ∀ᶠ z in 𝓝 p, c (tube (a b) (planeMap square z)) = k z := by
  obtain ⟨w, hw0, hw, h1⟩ := ha.exists_sheet b hs
  refine ⟨(w.im, w.re, x), rfl, hw0, hw, ?_⟩
  have hsq : Continuous square := by unfold square; fun_prop
  have h2 : Continuous fun z : ℝ × ℝ × S => tube (a b) (planeMap square z) := by
    have h3 : Continuous (a b) := continuousOn_univ.1 (ha.source_eq b ▸ (a b).continuousOn)
    have h4 := hsq.comp (continuous_toPlane (X := S))
    exact (Complex.continuous_im.comp h4).prodMk
      (h3.comp ((Complex.continuous_re.comp h4).prodMk continuous_snd.snd))
  have h3 : ∀ᶠ z in 𝓝 (w.im, w.re, x), tube (a b) (planeMap square z) ∈ c.source :=
    h2.continuousAt.eventually_mem (c.open_source.mem_nhds (hc ▸ ⟨by
      show (square w).im ∈ Θ
      rwa [hw], mem_univ _⟩))
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1
    (h3.and (continuous_toPlane.continuousAt.eventually h1))
  have hD : Dense {z : ℝ × ℝ × S | (square (toPlane z)).re ≠ 0} := by
    convert (dense_compl_singleton (0 : ℝ)).prod ((dense_compl_singleton (0 : ℝ)).prod
      (dense_univ (X := S))) using 1
    ext z
    simp [re_square, toPlane, and_comm]
  refine mem_of_superset (hUo.mem_nhds hpU) (EqOn.of_subset_closure (s := U ∩ _) ?_
    (c.continuousOn.comp h2.continuousOn fun z hz => (hU z hz).1)
    (k.continuousOn.mono fun z _ => h.source_right ▸ mem_univ z) inter_subset_left
    (hD.open_subset_closure_inter hUo))
  rintro z ⟨hz, hz'⟩
  have h4 : tube (a b) (planeMap square z) ∈ Θ ×ˢ univ := hc ▸ (hU z hz).1
  exact (congrArg (fun y => c ((square (toPlane z)).im, y)) ((hU z hz).2 hz' z.2.2)).symm.trans
    ((hcj _ h4.1 _ (h.mem_source.1 (h.tube_mem_source hu hz' _))).trans (h.apply_right z hz').symm)

end Sheets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y Y' : Type*} [TopologicalSpace Y]
  [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y'] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type*} [TopologicalSpace S]
  [OrbifoldSpace I' S] {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
  [FiniteDimensional ℝ E₄] {H₄ : Type*} [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄}
  {N : Type*} [TopologicalSpace N] [T2Space N] [OrbifoldSpace I₄ N] {n : ℕ}
  {TS : MetricFrame I' S n} {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)}
  {TN : MetricFrame I₄ N (n + 2)} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F₄ : QuaternionBundle TN} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {Ψ : Y ≃ Y'} {j : OpenPartialHomeomorph (ℝ × Y) N}
  {k : OpenPartialHomeomorph (ℝ × ℝ × S) N} {Θ : Set ℝ} {c : OpenPartialHomeomorph (ℝ × Y) N}
  {d : OpenPartialHomeomorph (ℝ × Y') N}

/-- At late times the sheets belong to the collars in `Y'`. -/
private theorem IsCrossing.isSheeted (hΨ : IsCrossing G F F' u v Ψ) (hΘ : ∀ s ∈ Θ, 0 < s) :
    IsSheeted u v Ψ Θ where
  source_eq := hΨ.isPair'.source_eq
  apply_zero b x := hΨ.apply_of_nonpos b 0 x le_rfl
  exists_apply_eq b q := by
    rcases le_or_gt q.1 0 with hq | hq
    · exact ⟨b, hΨ.apply_of_nonpos b q.1 q.2 hq⟩
    · exact ⟨!b, hΨ.apply_of_pos b q.1 q.2 hq⟩
  exists_sheet b s hs := by
    have h1 : 0 < √s := Real.sqrt_pos.2 (hΘ s hs)
    have h2 : √s ^ 2 = s := Real.sq_sqrt (hΘ s hs).le
    have h3 (w : ℂ) (h : w.re = 0) (h' : w.im ^ 2 = s) : square w = ⟨0, s⟩ :=
      Complex.ext (by rw [re_square, h]; ring) (by rw [im_square, h, h']; ring)
    cases b
    · refine ⟨⟨0, √s⟩, fun h => h1.ne' (congrArg Complex.im h), h3 _ rfl h2, ?_⟩
      filter_upwards [continuousAt_const.eventually_lt Complex.continuous_im.continuousAt h1]
        with z hz h0 x
      rw [re_square] at h0 ⊢
      obtain h4 | h4 | h4 := lt_trichotomy z.re 0
      · rw [decide_eq_false h4.not_gt]
        exact hΨ.apply_of_nonpos false _ x (by nlinarith)
      · simp [h4] at h0
      · rw [decide_eq_true h4]
        exact hΨ.apply_of_pos true _ x (by positivity)
    · refine ⟨⟨0, -√s⟩, fun h => h1.ne' (neg_eq_zero.1 (congrArg Complex.im h)),
        h3 _ rfl (by rw [neg_sq, h2]), ?_⟩
      filter_upwards [Complex.continuous_im.continuousAt.eventually_lt continuousAt_const
        (neg_lt_zero.2 h1)] with z hz h0 x
      rw [re_square] at h0 ⊢
      obtain h4 | h4 | h4 := lt_trichotomy z.re 0
      · rw [decide_eq_false h4.not_gt]
        exact hΨ.apply_of_pos false _ x (by nlinarith [mul_pos_of_neg_of_neg h4 hz])
      · simp [h4] at h0
      · rw [decide_eq_true h4]
        exact hΨ.apply_of_nonpos true _ x (by nlinarith)

/-- The bundle at the times of `Θ`. -/
private theorem IsSheeted.agreesAlong (ha : IsSheeted u v Ψ Θ) (h : IsCobordism u j k)
    (hu : IsPair u) (hv : ∀ b, G.cylinder.AgreesAlong F'.toMetricBundle (v b))
    (hΨ : ∀ y, (∀ b x, u b (0, x) ≠ y) → F.AgreesAt F'.toMetricBundle Ψ y)
    (hj : F.cylinder.AgreesAlong F₄.toMetricBundle j)
    (hk : G.cylinder.cylinder.AgreesAlong F₄.toMetricBundle k) (hd : d.source = Θ ×ˢ univ)
    (hdj : ∀ s ∈ Θ, ∀ y, (∀ b x, u b (0, x) ≠ y) → d (s, Ψ y) = j (s, y)) :
    F'.cylinder.AgreesAlong F₄.toMetricBundle d := by
  refine .of_forall fun q hq => ?_
  obtain ⟨s, y, rfl⟩ : ∃ s y, q = (s, Ψ y) := ⟨q.1, Ψ.symm q.2, by simp⟩
  have hs : s ∈ Θ := (hd ▸ hq : (s, Ψ y) ∈ Θ ×ˢ univ).1
  by_cases hy : ∀ b x, u b (0, x) ≠ y
  · have h1 := (hΨ y hy).prodMap s
    have h2 : (s, y) ∈ j.source := h.mem_source.2 hy
    refine h1.of_comp_eq (hj.agreesAt h2) ?_
    filter_upwards [h1.continuousAt.eventually_mem (d.open_source.mem_nhds hq),
      j.open_source.mem_nhds h2] with z hz hz'
    exact hdj _ (hd ▸ hz : (z.1, Ψ z.2) ∈ Θ ×ˢ univ).1 _ (h.mem_source.1 hz')
  · push Not at hy
    obtain ⟨b, x, rfl⟩ := hy
    obtain ⟨p, rfl, h0, h1, h2⟩ := ha.exists_eventually_eq h hu hd hdj b hs x
    have h3 : G.cylinder.cylinder.AgreesAt F'.cylinder.toMetricBundle
        (tube (v b) ∘ planeMap square) p :=
      .comp (((hv b).agreesAt (ha.source_eq b ▸ mem_univ _)).prodMap _)
        (G.agreesAt_planeMap_of_analyticAt (by unfold square; fun_prop) (by
          unfold square
          simp [h0]))
    have h4 := h3.of_comp_eq (hk.agreesAt (h.source_right ▸ mem_univ p)) h2
    have h5 : (tube (v b) ∘ planeMap square) p = (s, Ψ (u b (0, p.2.2))) := by
      rw [ha.apply_zero]
      show ((square (toPlane p)).im, v b ((square (toPlane p)).re, p.2.2)) = _
      rw [h1]
    rwa [h5] at h4

/-- **At early times** the bundle comes from `Y`, also over the middles of the collars. -/
theorem IsCobordism.agreesAlong_early (h : IsCobordism u j k) (hu : IsPair u)
    (hF : ∀ b, G.cylinder.AgreesAlong F.toMetricBundle (u b))
    (hj : F.cylinder.AgreesAlong F₄.toMetricBundle j)
    (hk : G.cylinder.cylinder.AgreesAlong F₄.toMetricBundle k) (hc : c.source = Θ ×ˢ univ)
    (hΘ : ∀ s ∈ Θ, s < 0) (hcj : ∀ s ∈ Θ, ∀ y, (∀ b x, u b (0, x) ≠ y) → c (s, y) = j (s, y)) :
    F.cylinder.AgreesAlong F₄.toMetricBundle c :=
  (hu.isSheeted hΘ).agreesAlong h hu hF
    (fun y _ => (MetricBundle.AgreesAlong.refl F.toMetricBundle).agreesAt (mem_univ y)) hj hk hc hcj

/-- **At late times** the bundle comes from `Y'`. -/
theorem IsCobordism.agreesAlong_late (h : IsCobordism u j k) (hΨ : IsCrossing G F F' u v Ψ)
    (hj : F.cylinder.AgreesAlong F₄.toMetricBundle j)
    (hk : G.cylinder.cylinder.AgreesAlong F₄.toMetricBundle k) (hd : d.source = Θ ×ˢ univ)
    (hΘ : ∀ s ∈ Θ, 0 < s) (hdj : ∀ s ∈ Θ, ∀ y, (∀ b x, u b (0, x) ≠ y) → d (s, Ψ y) = j (s, y)) :
    F'.cylinder.AgreesAlong F₄.toMetricBundle d :=
  (hΨ.isSheeted hΘ).agreesAlong h hΨ.isPair hΨ.agreesAlong' hΨ.agreesAt hj hk hd hdj

/-- A map is continuous where it is so on a collar. -/
private theorem continuousAt_of_collar {W : Type*} [TopologicalSpace W]
    {a : OpenPartialHomeomorph (ℝ × S) W} (ha : a.source = univ) {P : Set S} (hP : IsClosed P)
    {A : Set W} (hA : IsOpen A) {f : W → ℍ[ℝ]}
    (hf : ContinuousOn (fun q => f (a q)) {q | q.2 ∉ P ∧ a q ∈ A}) {q : ℝ × S} (hq : q.2 ∉ P)
    (hqA : a q ∈ A) : ContinuousAt f (a q) := by
  have h1 : q ∈ a.source := ha ▸ mem_univ q
  rw [a.continuousAt_iff_continuousAt_comp_right (a.map_source h1), a.left_inv h1]
  exact hf.continuousAt (inter_mem (continuous_snd.continuousAt (hP.isOpen_compl.mem_nhds hq))
    (a.continuousAt h1 (hA.mem_nhds hqA)))

/-- The lift over the cobordism fits to one over the slices at the times of `Θ`. -/
private theorem IsSheeted.continuousOn_ratio (ha : IsSheeted u v Ψ Θ) (h : IsCobordism u j k)
    (hu : IsPair u) (hΨ : ∀ y, (∀ b x, u b (0, x) ≠ y) → F.AgreesAt F'.toMetricBundle Ψ y)
    (hd : d.source = Θ ×ˢ univ)
    (hdj : ∀ s ∈ Θ, ∀ y, (∀ b x, u b (0, x) ≠ y) → d (s, Ψ y) = j (s, y)) {P : Set S}
    (hP : IsClosed P) {κ κ' : Type*} {O : κ → Set Y} {p : κ → Y → ℍ[ℝ]} {O' : κ' → Set Y'}
    {p' : κ' → Y' → ℍ[ℝ]} (hO : ∀ b, IsOpen (O b)) (hO' : ∀ a, IsOpen (O' a))
    (hp' : ∀ b a, ContinuousOn (fun q => p' a (v b q)) {q | q.2 ∉ P ∧ v b q ∈ O' a})
    (hpp' : ∀ b a, ContinuousOn (fun y => (p b y)⁻¹ * p' a (Ψ y))
      {y | (∀ b s, u b (0, s) ≠ y) ∧ y ∈ O b ∧ Ψ y ∈ O' a}) (a : κ') (l : κ ⊕ Unit) :
    ContinuousOn (fun q : ℝ × Y' =>
      (Sum.elim (fun b z => p b (j.symm z).2) (fun _ _ => 1) l (d q))⁻¹ * p' a q.2)
        {q ∈ d.source | q.2 ∈ O' a ∧ d q ∈ Sum.elim (fun b => j '' (univ ×ˢ O b ∩ j.source))
          (fun _ => k '' (univ ×ˢ univ ×ˢ Pᶜ ∩ k.source)) l} := by
  rintro ⟨s, y'⟩ ⟨hq, hqO, hql⟩
  obtain ⟨y, rfl⟩ := Ψ.surjective y'
  have hs : s ∈ Θ := (hd ▸ hq : (s, Ψ y) ∈ Θ ×ˢ univ).1
  have hmid (b : Bool) (x : S) : ∃ z : ℝ × ℝ × S, z.2.2 = x ∧ (square (toPlane z)).re = 0 ∧
      k z = d (s, Ψ (u b (0, x))) := by
    obtain ⟨z, rfl, -, h1, h2⟩ := ha.exists_eventually_eq h hu hd hdj b hs x
    refine ⟨z, rfl, by rw [h1], h2.self_of_nhds.symm.trans ?_⟩
    show d ((square (toPlane z)).im, v b ((square (toPlane z)).re, z.2.2)) = _
    rw [h1, ha.apply_zero]
  have hoff (hy : d (s, Ψ y) ∈ j.target) (b : Bool) (x : S) : u b (0, x) ≠ y := by
    rintro rfl
    obtain ⟨z, -, h1, h2⟩ := hmid b x
    exact h.compl_target.ge ⟨z, h1, h2⟩ hy
  refine ContinuousAt.continuousWithinAt ?_
  rcases l with b | l
  · obtain ⟨z, ⟨hz, hzj⟩, hzq⟩ := hql
    have hy := hoff (hzq ▸ j.map_source hzj)
    rw [hdj s hs y hy] at hzq
    obtain rfl := j.injOn hzj (h.mem_source.2 hy) hzq
    obtain ⟨i, hi, h1, -⟩ := hΨ y hy
    have h2 : Tendsto Ψ.symm (𝓝 (Ψ y)) (𝓝 y) := by
      rw [← h1.eq_of_nhds, ← i.map_nhds_eq hi, map_congr h1, tendsto_map'_iff,
        Equiv.symm_comp_self]
      exact tendsto_id
    have h3 : ∀ᶠ y' in 𝓝 y, (∀ b x, u b (0, x) ≠ y') ∧ y' ∈ O b ∧ Ψ y' ∈ O' a := by
      filter_upwards [(Continuous.prodMk_right s).continuousAt.eventually_mem
        (j.open_source.mem_nhds hzj), (hO b).mem_nhds hz.2,
          (hΨ y hy).continuousAt.eventually_mem ((hO' a).mem_nhds hqO)] with y' h3 h4 h5
      exact ⟨h.mem_source.1 h3, h4, h5⟩
    have h4 : Tendsto (fun q : ℝ × Y' => Ψ.symm q.2) (𝓝 (s, Ψ y)) (𝓝 y) :=
      h2.comp continuousAt_snd
    refine (ContinuousAt.comp_of_eq ((hpp' b a).continuousAt h3)
      (h4.trans_eq (congrArg 𝓝 (Ψ.symm_apply_apply y).symm)) (Ψ.symm_apply_apply y)).congr ?_
    filter_upwards [h4.eventually h3, d.open_source.mem_nhds hq] with q h6 h7
    have h8 := hdj q.1 (hd ▸ h7 : q ∈ Θ ×ˢ univ).1 (Ψ.symm q.2) h6.1
    rw [Ψ.apply_symm_apply] at h8
    show (p b (Ψ.symm q.2))⁻¹ * p' a (Ψ (Ψ.symm q.2)) = (p b (j.symm (d q)).2)⁻¹ * p' a q.2
    rw [Ψ.apply_symm_apply, show d q = _ from h8, j.left_inv (h.mem_source.2 h6.1)]
  · obtain ⟨z, ⟨hz, hzk⟩, hzq⟩ := hql
    obtain ⟨b, r, hr, hr'⟩ : ∃ b r, r.2 ∉ P ∧ v b r = Ψ y := by
      by_cases h0 : (square (toPlane z)).re = 0
      · obtain ⟨b, x, rfl⟩ : ∃ b x, u b (0, x) = y := by
          by_contra! hy
          refine h.compl_target.ge ⟨z, h0, hzq⟩ ?_
          rw [hdj s hs y hy]
          exact j.map_source (h.mem_source.2 hy)
        obtain ⟨z', rfl, -, h1⟩ := hmid b x
        obtain rfl := k.injOn hzk (h.source_right ▸ mem_univ z') (hzq.trans h1.symm)
        exact ⟨b, (0, z.2.2), hz.2.2, (ha.apply_zero b _).symm⟩
      · have h1 := h.tube_mem_source hu h0 (decide (0 < (toPlane z).re))
        rw [h.apply_right z h0] at hzq
        have hy := hoff (hzq ▸ j.map_source h1)
        rw [hdj s hs y hy] at hzq
        have h2 := congrArg (fun q => Ψ q.2) (j.injOn h1 (h.mem_source.2 hy) hzq)
        obtain ⟨b, h3⟩ := ha.exists_apply_eq (decide (0 < (toPlane z).re))
          ((square (toPlane z)).re, z.2.2)
        exact ⟨b, ((square (toPlane z)).re, z.2.2), hz.2.2, h3.symm.trans h2⟩
    have h1 := continuousAt_of_collar (ha.source_eq b) hP (hO' a) (hp' b a) hr (hr' ▸ hqO)
    rw [hr'] at h1
    have h2 : ContinuousAt (fun q : ℝ × Y' => p' a q.2) (s, Ψ y) :=
      ContinuousAt.comp (f := Prod.snd) h1 continuousAt_snd
    simpa using h2

/-- **The lift over the cobordism**: it fits to the lifts over `Y` and `Y'` at early and at late
times, and it turns round the lines over `w` and the planes over `P`. -/
theorem IsMarkedCrossing.exists_isUnitLift [I.Boundaryless] [I'.Boundaryless] [I₄.Boundaryless]
    {P : Set S} {V w : Set Y} {κ κ' : Type} {O : κ → Set Y} {p : κ → Y → ℍ[ℝ]} {O' : κ' → Set Y'}
    {p' : κ' → Y' → ℍ[ℝ]}
    (hΨ : IsMarkedCrossing G F F' u v Ψ P V w O p O' p') (h : IsCobordism u j k)
    (hj : F.cylinder.AgreesAlong F₄.toMetricBundle j)
    (hk : G.cylinder.cylinder.AgreesAlong F₄.toMetricBundle k) (hP : IsClosed P)
    (hG : ∀ s ∉ P, ∀ q, G.IsSmoothAt (fun _ => q) s)
    (ho : ∀ s ∈ P, G.IsOddAt (fun _ : Unit => Pᶜ) (fun _ _ => 1) s) :
    ∃ (μ : Type) (A : μ → Set N) (m : μ → N → ℍ[ℝ]),
      F₄.IsUnitLift (j '' {q ∈ j.source | q.2 ∈ V} ∪ k '' {p | p.2.2 ∉ P}) A m ∧
      (∀ q ∈ j.source, q.2 ∈ w → F₄.IsOddAt A m (j q)) ∧
      (∀ p : ℝ × ℝ × S, p.2.2 ∈ P → F₄.IsOddAt A m (k p)) ∧
      (∀ (Θ : Set ℝ) (c : OpenPartialHomeomorph (ℝ × Y) N), c.source = Θ ×ˢ univ →
        (∀ s ∈ Θ, s < 0) → (∀ s ∈ Θ, ∀ y, (∀ b x, u b (0, x) ≠ y) → c (s, y) = j (s, y)) →
        ∀ a l, ContinuousOn (fun q : ℝ × Y => (m l (c q))⁻¹ * p a q.2)
          {q ∈ c.source | q.2 ∈ O a ∧ c q ∈ A l}) ∧
      ∀ (Θ : Set ℝ) (d : OpenPartialHomeomorph (ℝ × Y') N), d.source = Θ ×ˢ univ →
        (∀ s ∈ Θ, 0 < s) → (∀ s ∈ Θ, ∀ y, (∀ b x, u b (0, x) ≠ y) → d (s, Ψ y) = j (s, y)) →
        ∀ a l, ContinuousOn (fun q : ℝ × Y' => (m l (d q))⁻¹ * p' a q.2)
          {q ∈ d.source | q.2 ∈ O' a ∧ d q ∈ A l} := by
  have hu := hΨ.isPair
  have hL : G.IsUnitLift Pᶜ (fun _ : Unit => Pᶜ) fun _ _ => 1 :=
    { isOpen := fun _ => hP.isOpen_compl
      iUnion_eq := iUnion_const _
      isUnitFrame := fun _ => ⟨fun _ => norm_one, fun s hs q => by simpa using hG s hs q⟩
      continuousOn := fun _ _ => continuousOn_const }
  have h1 := (hΨ.isUnitLift.cylinder.image hj).sum (hL.cylinder.cylinder.image hk) fun a _ => by
    rintro _ ⟨⟨q, ⟨hq, hqj⟩, rfl⟩, z, ⟨hz, -⟩, hzq⟩
    have h0 : (square (toPlane z)).re ≠ 0 := fun h0 =>
      h.compl_target.ge ⟨z, h0, hzq⟩ (j.map_source hqj)
    rw [h.apply_right z h0] at hzq
    obtain rfl := j.injOn (h.tube_mem_source hu h0 _) hqj hzq
    have h2 : ContinuousAt (fun x => p a (j.symm x).2) (j _) :=
      ContinuousAt.comp (by
        rw [j.left_inv hqj]
        exact continuousAt_of_collar (hu.source_eq _) hP (hΨ.isUnitLift.isOpen a)
          (hΨ.continuousOn_collar _ a) hz.2.2 hq.2)
        (continuousAt_snd.comp (j.continuousAt_symm (j.map_source hqj)))
    exact ((h2.inv₀ (norm_ne_zero_iff.1 (by
      simp [(hΨ.isUnitLift.isUnitFrame a).1]))).mul continuousAt_const).continuousWithinAt
  have h2 : j '' (univ ×ˢ V ∩ j.source) ∪ k '' (univ ×ˢ univ ×ˢ Pᶜ ∩ k.source) =
      j '' {q ∈ j.source | q.2 ∈ V} ∪ k '' {p | p.2.2 ∉ P} := by
    congr 2 <;> ext
    · simp [and_comm]
    · simp [h.source_right]
  rw [h2] at h1
  refine ⟨_, _, _, h1, fun q hq hqw => ?_, fun z hz => ?_, fun Θ c hc hΘ hcj => ?_,
    fun Θ d hd hΘ hdj => ?_⟩
  · exact .of_comp (e := Sum.inl) (((hΨ.isOddAt q.2 hqw).cylinder q.1).image hj hq)
  · exact .of_comp (e := Sum.inr) ((((ho z.2.2 hz).cylinder z.2.1).cylinder z.1).image hk
      (h.source_right ▸ mem_univ z))
  · exact (hu.isSheeted hΘ).continuousOn_ratio h hu
      (fun y _ => (MetricBundle.AgreesAlong.refl F.toMetricBundle).agreesAt (mem_univ y)) hc hcj hP
      hΨ.isUnitLift.isOpen hΨ.isUnitLift.isOpen hΨ.continuousOn_collar
      fun b a => (hΨ.isUnitLift.continuousOn b a).mono fun y hy => hy.2
  · exact (hΨ.toIsCrossing.isSheeted hΘ).continuousOn_ratio h hu hΨ.agreesAt hd hdj hP
      hΨ.isUnitLift.isOpen hΨ.isUnitLift'.isOpen hΨ.continuousOn_collar' hΨ.continuousOn_ratio

end FurtherProofs.Orbifold.Join
