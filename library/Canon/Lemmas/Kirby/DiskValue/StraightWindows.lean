/-
The strands of a Kirby tangle pass straight through the windows of its disks.
-/
import Canon.Lemmas.Kirby.DiskValue.LocalWindows
import Canon.Lemmas.Kirby.DiskValue.StraightGerm
import Canon.Lemmas.Kirby.EmbeddedTangle.HalfPlanes
import Canon.Lemmas.FieldTheoryResults.Orbifold.Rigidity.FaceCoordinates.Lift

/-!
# Straight strands through windows

`CubeTangle.exists_windows` moves a Kirby tangle such that a diagram shows it, with a window around
every disk.  Here the windows are made thinner and the motion is changed in them.  Near given points
of the disks there are coordinates in which the disks are horizontal and the strands vertical.  In
these coordinates and those of the window the motion becomes affine.

## Main results

* `eventually_meetsIn_midBox`: a motion of the cylinder that keeps the middle level, and the strands
  near this level, changes nothing in thin boxes.
* `exists_straight_row`: the strands of one window are made straight.
* `CubeTangle.exists_straight_windows`: **the windows of a Kirby tangle with straight strands**.
-/

open CategoryTheory MonoidalCategory Set Filter Metric RibbonGraphB TangleB Manifold
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff Topology

universe v u

noncomputable section

namespace Kirby.DiskValue

/-- **Inverse germs.**  A smooth map whose derivative is invertible at a point has near it a smooth
inverse, which is defined everywhere. -/
theorem exists_inverse_germ {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hφ : ContDiff ℝ ∞ φ) {p : ℝ × ℝ × ℝ}
    (hd : (fderiv ℝ φ p).det ≠ 0) : ∃ ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ ψ ∧
      (∀ᶠ q in 𝓝 p, ψ (φ q) = q) ∧ ∀ᶠ x in 𝓝 (φ p), φ (ψ x) = x := by
  obtain ⟨N, hN, hpN, hNi, -, hNb⟩ := exists_isOpen_embedded hφ isCompact_singleton isOpen_univ
    (injOn_singleton _ _) (fun _ _ => mem_univ _) fun u hu => by
      obtain rfl : u = p := hu
      exact hd
  obtain ⟨hN', hinv⟩ := contDiffOn_invFunOn_of_bijective_fderiv hN hφ.contDiffOn hNi hNb
  obtain ⟨ψ, hψ, h⟩ := FieldTheoryResults.Orbifold.Rigidity.exists_contDiff_eventuallyEq
    (isClosed_singleton (x := φ p)) hN'
    (singleton_subset_iff.2 (mem_image_of_mem φ (hpN rfl))) hinv
  have h' := h (φ p) rfl
  refine ⟨ψ, hψ, ?_, ?_⟩
  · filter_upwards [hN.mem_nhds (hpN rfl), hφ.continuous.continuousAt.eventually h'] with q h1 h2
    rw [h2]
    exact hNi.leftInvOn_invFunOn h1
  · filter_upwards [hN'.mem_nhds (mem_image_of_mem φ (hpN rfl)), h'] with x h1 h2
    rw [h2]
    exact Function.invFunOn_eq h1

variable {V : Type u} [Category.{v} V] {Z : Boundary V}

theorem midBox_half (c : ℝ) (x : ℝ × ℝ × ℝ) :
    midBox (1 / 2) (1 / 2) c x = (x.1, x.2.1, 1 / 2 + 2 * c * (x.2.2 - 1 / 2)) := by
  simp only [midBox, Prod.mk.injEq, and_true]
  constructor <;> ring

/-- The point of the strand over `a` in the middle level. -/
def midPoint (a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool) : ℝ × ℝ × ℝ :=
  (a.1.1, a.1.2, 1 / 2)

theorem mem_cylinder_iff (hZ : Z.IsCentred)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × V} : z ∈ Z.cylinder.1 ↔
      z.1.2.2 ∈ Icc 0 1 ∧ ∃ a ∈ Z.pts,
        OnStrand (midPoint a) (outward a.2.2.2) z.1 z.2.1 z.2.2.1 ∧ z.2.2.2 = a.2.2.1 := by
  have ho : ∀ b : Bool, outward b * outward b = 1 := fun b => by cases b <;> simp [outward]
  constructor
  · rintro ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
    refine ⟨ht, a, ha, ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, ?_⟩, ?_, ?_⟩, rfl⟩
    · have := ho a.2.2.2
      simp only
      nlinarith
    · simp [(hZ a ha).2]
    · simpa [(hZ a ha).2] using hy
  · obtain ⟨⟨z1, z2, z3⟩, ⟨v1, v2, v3⟩, ⟨w1, w2, w3⟩, X⟩ := z
    rintro ⟨ht, a, ha, ⟨⟨h1, h2⟩, ⟨h3, h4, h5⟩, h6, h7⟩, h8⟩
    refine ⟨a, ha, z3, ht, _, h5, _, h7, w3, ?_⟩
    simp only [midPoint] at h1 h2 h3 h4 h6 h8
    simp only [h1, h2, h3, h4, h6, h8, (hZ a ha).2, mul_one, mul_zero, Prod.mk.injEq, true_and,
      and_true]
    linear_combination (-v3) * ho a.2.2.2

/-- Near the middle of a strand there are no other strands. -/
theorem eventually_mem_cylinder_iff (hZ : Z.IsCentred) {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool}
    (ha : a ∈ Z.pts) : ∀ᶠ u in 𝓝 (midPoint a), ∀ v w X, (u, v, w, X) ∈ Z.cylinder.1 ↔
      OnStrand (midPoint a) (outward a.2.2.2) u v w ∧ X = a.2.2.1 := by
  have h1 : ∀ᶠ u in 𝓝 (midPoint a), ∀ b ∈ Z.pts, u.2.1 = b.1.2 → b = a :=
    (eventually_all_finite Z.finite).2 fun b hb => by
      by_cases h : b = a
      · exact Eventually.of_forall fun u _ => h
      · have h2 : (midPoint a).2.1 ≠ b.1.2 := fun e => h (Z.position_injective b hb a ha
          (Prod.ext ((hZ b hb).1.trans (hZ a ha).1.symm) e.symm))
        have h3 : Continuous fun u : ℝ × ℝ × ℝ => u.2.1 := by fun_prop
        filter_upwards [h3.continuousAt.eventually_ne h2] with u hu e using absurd e hu
  have h2 : Continuous fun u : ℝ × ℝ × ℝ => u.2.2 := by fun_prop
  filter_upwards [h1, (isOpen_Ioo.preimage h2).mem_nhds (x := midPoint a)
    (show (1 / 2 : ℝ) ∈ Ioo 0 1 by norm_num)] with u hu hu' v w X
  rw [mem_cylinder_iff hZ]
  refine ⟨fun ⟨_, b, hb, h⟩ => ?_, fun h => ⟨Ioo_subset_Icc_self hu', a, ha, h⟩⟩
  obtain rfl := hu b hb h.1.1.2
  exact h

/-- **Thin boxes.**  A motion that keeps the middle level and the strands near this level does not
change the strands in a thin box. -/
theorem eventually_meetsIn_midBox (hZ : Z.IsCentred) {μ μ' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hμ : ContDiff ℝ ∞ μ) (hμ' : ContDiff ℝ ∞ μ') (hinv : ∀ u, μ' (μ u) = u ∧ μ (μ' u) = u)
    (hl : ∀ u, (μ u).2.2 = 1 / 2 ↔ u.2.2 = 1 / 2) (hfix : ∀ a ∈ Z.pts, μ (midPoint a) = midPoint a)
    (hs : ∀ a ∈ Z.pts, ∀ᶠ u in 𝓝 (midPoint a), ∀ o v w,
      OnStrand (midPoint a) o (μ u) (fderiv ℝ μ u v) (fderiv ℝ μ u w) ↔
        OnStrand (midPoint a) o u v w) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), MeetsIn (Z.cylinder.map μ) (midBox (1 / 2) (1 / 2) c) Z.cylinder := by
  -- where the motion keeps the strands
  let E (u : ℝ × ℝ × ℝ) : Prop := ∀ v w X, (u, v, w, X) ∈ Z.cylinder.1 ↔
    (μ u, fderiv ℝ μ u v, fderiv ℝ μ u w, X) ∈ Z.cylinder.1
  have hE : ∀ u, u.2.2 = 1 / 2 → ∀ᶠ x in 𝓝 u, E x := fun u hu => by
    by_cases h : ∃ a ∈ Z.pts, midPoint a = u
    · obtain ⟨a, ha, rfl⟩ := h
      have h1 := eventually_mem_cylinder_iff hZ ha
      filter_upwards [hs a ha, h1, (hμ.continuous.tendsto' _ _ (hfix a ha)).eventually h1]
        with x h2 h3 h4 v w X
      rw [h3, h4, h2]
    · let S : Set (ℝ × ℝ × ℝ) := ⋃ a ∈ Z.pts, (fun t : ℝ => (a.1.1, a.1.2, t)) '' Icc 0 1
      have hS : IsClosed S := Z.finite.isClosed_biUnion fun a _ =>
        (isCompact_Icc.image (by fun_prop)).isClosed
      have hZS : ∀ z ∈ Z.cylinder.1, z.1 ∈ S := by
        rintro _ ⟨a, ha, t, ht, x, hx, y, hy, w, rfl⟩
        exact mem_iUnion₂.2 ⟨a, ha, t, ht, rfl⟩
      have hSu : ∀ x : ℝ × ℝ × ℝ, x.2.2 = 1 / 2 → x ∈ S → ∃ a ∈ Z.pts, midPoint a = x := by
        intro x hx h
        obtain ⟨a, ha, t, ht, rfl⟩ := mem_iUnion₂.1 h
        exact ⟨a, ha, by simp [midPoint, ← hx]⟩
      have h1 : u ∉ S := fun h' => h (hSu u hu h')
      have h2 : μ u ∉ S := fun h' => by
        obtain ⟨a, ha, e⟩ := hSu _ ((hl u).2 hu) h'
        refine h ⟨a, ha, ?_⟩
        rw [← (hinv (midPoint a)).1, hfix a ha, e, (hinv u).1]
      filter_upwards [hS.isOpen_compl.mem_nhds h1,
        (hS.isOpen_compl.preimage hμ.continuous).mem_nhds h2] with x h3 h4 v w X
      exact iff_of_false (fun h => h3 (hZS _ h)) fun h => h4 (hZS _ h)
  have hc : Continuous fun x : ℝ × ℝ × ℝ × ℝ => μ' (midBox (1 / 2) (1 / 2) x.1 x.2) := by
    refine hμ'.continuous.comp ?_
    unfold midBox
    fun_prop
  have hev : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, E (μ' (midBox (1 / 2) (1 / 2) c x)) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x _ =>
      (hc.tendsto (0, x)).eventually (hE _ (by
        rw [← hl, (hinv _).2]
        simp [midBox]))
  obtain ⟨Y, -, hY, hYm⟩ := exists_row_midBox hZ one_half_pos fun a ha => by
    have := (Z.mem_openSquare a ha).2
    rw [abs_lt]
    constructor <;> linarith [this.1, this.2]
  have hYZ : Y = Z := Boundary.eq_of_pts_eq (by
    rw [hY]
    refine (image_congr fun a ha => ?_).trans (image_id _)
    obtain ⟨h1, h2⟩ := hZ a ha
    exact Prod.ext (Prod.ext h1.symm (by simp)) (Prod.ext h2.symm rfl))
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT one_half_pos] with c hc hc'
  obtain ⟨h1, h2⟩ := (hYm (1 / 2) one_half_pos c hc').1
  rw [hYZ] at h1 h2
  refine ⟨Eq.trans (Set.ext fun z => and_congr_left ?_) h1, ?_⟩
  · rintro ⟨x, hx, hxz⟩
    have h3 := hc x hx
    rw [hxz] at h3
    have h4 : ∀ v, fderiv ℝ μ (μ' z.1) (fderiv ℝ μ' z.1 v) = v := fun v => by
      rw [← ContinuousLinearMap.comp_apply, ← fderiv_comp _ (hμ.differentiable (by simp) _)
        (hμ'.differentiable (by simp) _), show μ ∘ μ' = id from funext fun u => (hinv u).2,
        fderiv_id]
      rfl
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [(hinv _).1] at h3
      exact (h3 _ _ _).1 hy
    · intro hz
      refine ⟨(μ' z.1, fderiv ℝ μ' z.1 z.2.1, fderiv ℝ μ' z.1 z.2.2.1, z.2.2.2), (h3 _ _ _).2 ?_,
        Prod.ext (hinv _).2 (Prod.ext (h4 _) (Prod.ext (h4 _) rfl))⟩
      rw [(hinv _).2, h4, h4]
      exact hz
  · rw [← h2]
    refine Set.ext fun w => ⟨fun h => ?_, fun h => h.1.elim⟩
    obtain ⟨⟨_, h, -⟩, -⟩ := h
    exact h.elim

/-- **The strands through one window.**  The map `g` embeds the window, with the inverse `F`.  At
the points of `Q` there are coordinates `φ`, in which the middle level is a level and the strands
are vertical lines framed towards the viewer.  Then a motion of the window, which keeps the middle
of it and changes nothing in a thin box, makes `F` affine near these points, in the coordinates
`φ`. -/
theorem exists_straight_row (hZ : Z.IsCentred) {r : ℝ} (hZr : ∀ a ∈ Z.pts, |a.1.2 - 1 / 2| < r)
    {g F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hg : ContDiff ℝ ∞ g) (hF : ContDiff ℝ ∞ F)
    (hgd : ∀ a ∈ Z.pts, 0 < (fderiv ℝ g (midPoint a)).det)
    (hFg : ∀ a ∈ Z.pts, ∀ᶠ u in 𝓝 (midPoint a), F (g u) = u)
    (hgF : ∀ a ∈ Z.pts, ∀ᶠ q in 𝓝 (g (midPoint a)), g (F q) = q) {Q : Set (ℝ × ℝ × ℝ)}
    {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hφ : ∀ p ∈ Q, ContDiff ℝ ∞ (φ p) ∧ φ p 0 = p ∧ 0 < (fderiv ℝ (φ p) 0).det)
    (hl : ∀ a ∈ Z.pts, ∀ p ∈ Q, g (midPoint a) = p →
      ∀ᶠ q in 𝓝 0, (F (φ p q)).2.2 = 1 / 2 → q.2.2 = 0)
    (hline : ∀ a ∈ Z.pts, ∀ p ∈ Q, g (midPoint a) = p → ∀ᶠ z in 𝓝 (0 : ℝ),
      (F (φ p (0, 0, z))).1 = a.1.1 ∧ (F (φ p (0, 0, z))).2.1 = a.1.2 ∧
        ∃ y > 0, ∃ w, fderiv ℝ (F ∘ φ p) (0, 0, z) (0, -1, 0) = (y, 0, w)) :
    ∃ μ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily openCube μ ∧
      (∀ u : ℝ × ℝ × ℝ, ((μ 1 u).1 - 1 / 2) ^ 2 + ((μ 1 u).2.1 - 1 / 2) ^ 2 ≤ r ^ 2 ∧
        (μ 1 u).2.2 = 1 / 2 ↔ (u.1 - 1 / 2) ^ 2 + (u.2.1 - 1 / 2) ^ 2 ≤ r ^ 2 ∧ u.2.2 = 1 / 2) ∧
      (∀ᶠ c in 𝓝[>] (0 : ℝ),
        MeetsIn (Z.cylinder.map (μ 1)) (midBox (1 / 2) (1 / 2) c) Z.cylinder) ∧
      ∀ a ∈ Z.pts, ∀ p ∈ Q, g (midPoint a) = p → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ q in 𝓝 0,
        μ 1 (F (φ p q)) = (1 / 2 - q.2.1, a.1.2 + σ * q.1, 1 / 2 + σ * q.2.2) := by
  have : Finite Z.pts := Z.finite
  obtain ⟨U, hU, hUd⟩ := exists_isOpen_disjoint (K := fun a : Z.pts => {midPoint a.1})
    (O := openCube ∩ {u | (u.1 - 1 / 2) ^ 2 + (u.2.1 - 1 / 2) ^ 2 < r ^ 2})
    (isOpen_openCube'.inter (isOpen_lt (by fun_prop) continuous_const))
    (fun a => isClosed_singleton) (fun a => singleton_nonempty _)
    (fun a b hab => disjoint_singleton.2 fun h => hab (Subtype.ext
      (Z.position_injective _ a.2 _ b.2 (Prod.ext (Prod.ext_iff.1 h).1
        (Prod.ext_iff.1 (Prod.ext_iff.1 h).2).1))))
    (fun a => singleton_subset_iff.2 ⟨⟨Z.mem_openSquare _ a.2, by norm_num [midPoint]⟩, by
      have := sq_lt_sq' (abs_lt.1 (hZr a a.2)).1 (abs_lt.1 (hZr a a.2)).2
      simpa [midPoint, (hZ a a.2).1] using this⟩)
  have hUm : ∀ a : Z.pts, midPoint a.1 ∈ U a := fun a => (hU a).2.1 rfl
  have key : ∀ a : Z.pts, ∃ M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, IsSupportedFamily (U a) M ∧
      (∀ u, (M 1 u).2.2 = 1 / 2 ↔ u.2.2 = 1 / 2) ∧ M 1 (midPoint a.1) = midPoint a.1 ∧
      (∀ᶠ u in 𝓝 (midPoint a.1), ∀ o v w, OnStrand (midPoint a.1) o (M 1 u) (fderiv ℝ (M 1) u v)
        (fderiv ℝ (M 1) u w) ↔ OnStrand (midPoint a.1) o u v w) ∧
      ∀ p ∈ Q, g (midPoint a.1) = p → ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ q in 𝓝 0, M 1 (F (φ p q)) =
        (1 / 2 - q.2.1, a.1.1.2 + σ * q.1, 1 / 2 + σ * q.2.2) := by
    rintro ⟨a, ha⟩
    by_cases hQ : g (midPoint a) ∈ Q
    · obtain ⟨hφ1, hφ2, hφ3⟩ := hφ _ hQ
      set p := g (midPoint a) with hp
      obtain ⟨ψ, hψ, hψφ, hφψ⟩ := exists_inverse_germ hφ1 hφ3.ne'
      rw [hφ2] at hφψ
      have hψp : ψ p = 0 := by
        have := hψφ.self_of_nhds
        rwa [hφ2] at this
      have hgp : Tendsto g (𝓝 (midPoint a)) (𝓝 p) := hg.continuous.tendsto _
      have hφp : Tendsto (φ p) (𝓝 0) (𝓝 p) := hφ1.continuous.tendsto' _ _ hφ2
      obtain ⟨M, σ, hσ, hM, hMl, hMF, hMs⟩ := exists_straight_germ (hψ.comp hg) (hF.comp hφ1)
        (P := midPoint a) (p := 0) hψp
        (by
          filter_upwards [hFg a ha, hgp.eventually hφψ] with u h1 h2
          rw [Function.comp_apply, Function.comp_apply, h2, h1])
        (by
          filter_upwards [hφp.eventually (hgF a ha), hψφ] with q h1 h2
          rw [Function.comp_apply, Function.comp_apply, h1, h2])
        (by
          have h1 : φ p ∘ ψ ∘ g =ᶠ[𝓝 (midPoint a)] g := hgp.eventually hφψ
          have h2 := h1.fderiv_eq (𝕜 := ℝ)
          rw [fderiv_comp _ (hφ1.differentiable (by simp) _)
            ((hψ.comp hg).differentiable (by simp) _), Function.comp_apply, ← hp, hψp] at h2
          have h3 := hgd a ha
          rw [← h2, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
            LinearMap.det_comp] at h3
          exact (pos_iff_pos_of_mul_pos h3).1 hφ3)
        (by
          have h1 := ((hψ.continuous.tendsto' p 0 hψp).comp hgp).eventually (hl a ha p hQ rfl)
          filter_upwards [h1, hFg a ha, hgp.eventually hφψ] with u h2 h3 h4 h5
          simp only [Function.comp_apply] at h2 ⊢
          rw [h4, h3] at h2
          exact h2 h5) (hline a ha p hQ rfl) (hU ⟨a, ha⟩).1 (hUm ⟨a, ha⟩)
      refine ⟨M, hM, hMl 1, ?_, hMs, ?_⟩
      · have := hMF.self_of_nhds
        rw [Function.comp_apply, hφ2, hp, (hFg a ha).self_of_nhds] at this
        simpa using this
      · rintro _ - rfl
        refine ⟨σ, hσ, ?_⟩
        filter_upwards [hMF] with q hq
        rw [← Function.comp_apply (f := F), hq]
        simp [midPoint, (hZ a ha).1]
    · refine ⟨_, .refl _, fun u => Iff.rfl, rfl, ?_, fun p hp h => (hQ (h ▸ hp)).elim⟩
      simp
  choose M hM hMl hMm hMs hMQ using key
  obtain ⟨μ, hμ, hμM⟩ := exists_supportedFamily_iUnion hUd hM
  obtain ⟨μ', hμ', hinv⟩ := hμ.exists_inverse
  have hcase : ∀ u, μ 1 u = u ∨ ∃ a, u ∈ U a ∧ μ 1 u ∈ U a ∧ μ 1 u = M a 1 u := fun u => by
    by_cases hu : ∃ a, u ∈ U a
    · obtain ⟨a, ha⟩ := hu
      have h1 := hμM a 1 u ha
      exact Or.inr ⟨a, ha, h1 ▸ (hM a).mapsTo 1 ha, h1⟩
    · exact Or.inl (hμ.eq_of_notMem 1 (by simpa using hu))
  have hlevel : ∀ u, (μ 1 u).2.2 = 1 / 2 ↔ u.2.2 = 1 / 2 := fun u => by
    obtain h | ⟨a, -, -, h⟩ := hcase u
    · rw [h]
    · rw [h, hMl]
  have hev : ∀ a : Z.pts, μ 1 =ᶠ[𝓝 (midPoint a.1)] M a 1 := fun a => by
    filter_upwards [(hU a).1.mem_nhds (hUm a)] with u hu using hμM a 1 u hu
  refine ⟨μ, hμ.mono (iUnion_subset fun a => (hU a).2.2.trans inter_subset_left), fun u => ?_,
    eventually_meetsIn_midBox hZ (hμ.contDiff 1) (hμ'.contDiff 1) (hinv 1) hlevel
      (fun a ha => (hev ⟨a, ha⟩).self_of_nhds.trans (hMm ⟨a, ha⟩)) fun a ha => ?_,
    fun a ha p hp hap => ?_⟩
  · rw [hlevel]
    refine and_congr_left fun _ => ?_
    obtain h | ⟨a, h1, h2, -⟩ := hcase u
    · rw [h]
    · exact iff_of_true ((hU a).2.2 h2).2.le ((hU a).2.2 h1).2.le
  · filter_upwards [hMs ⟨a, ha⟩, (hev ⟨a, ha⟩).eventuallyEq_nhds] with u h1 h2
    rw [h2.fderiv_eq, h2.self_of_nhds]
    exact h1
  · obtain ⟨σ, hσ, h⟩ := hMQ ⟨a, ha⟩ p hp hap
    refine ⟨σ, hσ, ?_⟩
    filter_upwards [h, ((hF.continuous.tendsto' p (midPoint a) (hap ▸ (hFg a ha).self_of_nhds)).comp
      ((hφ p hp).1.continuous.tendsto' _ _ (hφ p hp).2.1)).eventually (hev ⟨a, ha⟩)] with q h1 h2
    exact h2.trans h1

end Kirby.DiskValue

namespace Kirby

open DiskValue

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- **Straight strands through windows.**  A Kirby tangle moves, near its disks, such that a diagram
shows it and every disk has a window.  At given points of the disks there are coordinates `φ`, in
which the disk is horizontal and the strand is vertical and framed towards the viewer.  There the
motion is affine in the coordinates of the window, which may be as thin as one likes. -/
theorem CubeTangle.exists_straight_windows {X Y : Finset ℝ} (K : CubeTangle X Y)
    {O : Set (ℝ × ℝ × ℝ)} (hO : IsOpen O) (hKO : ∀ Δ ∈ K.disks, Δ ⊆ O) {S : V} (hS : Sᘁ = S)
    {Q : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hφ : ∀ p ∈ Q, ContDiff ℝ ∞ (φ p) ∧ φ p 0 = p ∧ 0 < (fderiv ℝ (φ p) 0).det)
    (hφΔ : ∀ p ∈ Q, ∀ Δ ∈ K.disks, p ∈ Δ → ∀ᶠ q in 𝓝 0, φ p q ∈ Δ → q.2.2 = 0)
    (hφK : ∀ p ∈ Q, ∀ᶠ z in 𝓝 (0 : ℝ), (φ p (0, 0, z), fderiv ℝ (φ p) (0, 0, z) (0, -1, 0)) ∈
      halfPlanes K.toKirbyTangle.toFramedTangleB) (γ₀ : ℝ) :
    ∃ (m : ℕ) (Δ : Fin m → Set (ℝ × ℝ × ℝ)) (Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (A B : Boundary V)
      (D : Diagram A B) (Ω : Fin m → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (Z : Fin m → Boundary V),
      K.disks = range Δ ∧ IsSupportedFamily (O ∩ openBox 1 1) Θ ∧ A.IsCentred ∧ B.IsCentred ∧
        D.graph.coupons = 0 ∧ IsColoured S D ∧ framedPoints D.figure =
          pushPair (toCube ∘ Θ 1) '' halfPlanes K.toKirbyTangle.toFramedTangleB ∧
        (∀ k, IsWindow D.figure (toCube ∘ Θ 1 '' Δ k) (Ω k) (Z k) ∧
          MapsTo (Ω k) (Icc 0 1) (toCube '' O)) ∧
        (Pairwise fun k l => Disjoint (Ω k '' Icc 0 1) (Ω l '' Icc 0 1)) ∧
        ∀ k, ∀ p ∈ Q ∩ Δ k, ∃ a ∈ (Z k).pts, ∃ σ γ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < γ ∧ γ₀ ≤ γ ∧
          0 < τ ∧ ∀ q : ℝ × ℝ × ℝ, |q.1| < τ → |q.2.1| < τ → γ * |q.2.2| < 1 →
            toCube (Θ 1 (φ p q)) =
              Ω k (1 / 2 - q.2.1, a.1.2 + σ * q.1, 1 / 2 + σ * γ * q.2.2) := by
  obtain ⟨m, Δ, Θ, A, B, D, Ω, Z, hΔ, hΘ, hA, hB, h0, hc, hf, hΩ, hd⟩ := K.exists_windows hO hKO hS
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  choose Ψ hΨ hΨl hΨr using fun k => exists_inverse (hΩ k).1.contDiff (hΩ k).1.injOn
    (hΩ k).1.mem_openCube (hΩ k).1.det_pos
  choose r hr hΔr hZr using fun k => (hΩ k).1.disk
  -- the windows in the box and their inverses
  let g (k : Fin m) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := Θ' 1 ∘ ofCube ∘ Ω k
  let f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := toCube ∘ Θ 1
  have hgc : ∀ k, ContDiff ℝ ∞ (g k) := fun k =>
    (hΘ'.contDiff 1).comp (contDiff_ofCube.comp (hΩ k).1.contDiff)
  have hfc : ContDiff ℝ ∞ f := contDiff_toCube.comp (hΘ.contDiff 1)
  have hfg : ∀ k u, f (g k u) = Ω k u := fun k u => by
    simp only [f, g, Function.comp_apply, (hinv 1 _).2, toCube_ofCube]
  have hgf : ∀ k u p, Ω k u = f p → g k u = p := fun k u p h => by
    simp only [f, g, Function.comp_apply] at h ⊢
    rw [h, ofCube_toCube, (hinv 1 _).1]
  have hmid : ∀ k, ∀ a ∈ (Z k).pts, midPoint a ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun k a ha =>
    openCube_subset_Icc ⟨(Z k).mem_openSquare a ha, by norm_num [midPoint]⟩
  have hdisk : ∀ k, ∀ u : ℝ × ℝ × ℝ, (u.1 - 1 / 2) ^ 2 + (u.2.1 - 1 / 2) ^ 2 ≤ r k ^ 2 →
      u.2.2 = 1 / 2 → g k u ∈ Δ k := fun k u h1 h2 => by
    obtain ⟨q, hq, e⟩ := (hΔr k).symm.subset (mem_image_of_mem _ ⟨h1, h2⟩)
    rwa [hgf k u q e.symm]
  have hmid' : ∀ k, ∀ a ∈ (Z k).pts,
      ((midPoint a).1 - 1 / 2) ^ 2 + ((midPoint a).2.1 - 1 / 2) ^ 2 < r k ^ 2 := fun k a ha => by
    have := sq_lt_sq' (abs_lt.1 (hZr k a ha)).1 (abs_lt.1 (hZr k a ha)).2
    simpa [midPoint, ((hΩ k).1.isCentred a ha).1] using this
  -- the points of the tangle in the windows
  have hstrand : ∀ k, ∀ u ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      ∀ x ∈ halfPlanes K.toKirbyTangle.toFramedTangleB, f x.1 = Ω k u →
        ∃ c, (u, c) ∈ (Z k).cylinder.1 ∧ fderiv ℝ (Ω k) u c.2.1 = fderiv ℝ f x.1 x.2 := by
    intro k u hu x hx hxu
    obtain ⟨w, hw, hwx⟩ := hf.symm.subset (mem_image_of_mem _ hx)
    have h1 : w.1 = f x.1 := congrArg Prod.fst hwx
    have h2 : w.2.2.1 = fderiv ℝ f x.1 x.2 := congrArg Prod.snd hwx
    obtain ⟨c, hcZ, rfl⟩ := (hΩ k).1.meetsIn.1.subset ⟨hw, u, hu, hxu.symm.trans h1.symm⟩
    have h3 := hcZ
    rw [← Boundary.figure_cylinderDiagram] at h3
    obtain rfl := (hΩ k).1.injOn ((Z k).cylinderDiagram.mem_Icc_of_mem_figure.1 c h3) hu
      (h1.trans hxu)
    exact ⟨c.2, hcZ, h2⟩
  have hφf : ∀ k u, ∀ p ∈ Q, g k u = p → Tendsto (fun q => f (φ p q)) (𝓝 0) (𝓝 (Ω k u)) :=
    fun k u p hp hup => (hfc.continuous.comp (hφ p hp).1.continuous).tendsto' _ _ (by
      rw [Function.comp_apply, (hφ p hp).2.1, ← hup, hfg])
  have hline : ∀ k, ∀ a ∈ (Z k).pts, ∀ p ∈ Q, g k (midPoint a) = p → ∀ᶠ z in 𝓝 (0 : ℝ),
      ((Ψ k ∘ f) (φ p (0, 0, z))).1 = a.1.1 ∧ ((Ψ k ∘ f) (φ p (0, 0, z))).2.1 = a.1.2 ∧
        ∃ y > 0, ∃ w, fderiv ℝ ((Ψ k ∘ f) ∘ φ p) (0, 0, z) (0, -1, 0) = (y, 0, w) := by
    rintro k a ha p hp hap
    have h1 : Tendsto (fun z : ℝ => f (φ p (0, 0, z))) (𝓝 0) (𝓝 (Ω k (midPoint a))) :=
      (hφf k _ p hp hap).comp (Continuous.tendsto' (by fun_prop) _ _ rfl)
    have h2 := ((hΨ k).continuous.tendsto' _ _ (hΨl k _ (hmid k a ha)).self_of_nhds).comp h1
    filter_upwards [hφK p hp, h1.eventually (hΨr k _ (hmid k a ha)),
      h2.eventually (isOpen_openCube'.mem_nhds (x := midPoint a)
        ⟨(Z k).mem_openSquare a ha, by norm_num [midPoint]⟩),
      h2.eventually (eventually_mem_cylinder_iff (hΩ k).1.isCentred ha)] with z h3 h4 h5 h6
    have h5' := openCube_subset_Icc h5
    obtain ⟨c, h7, h8⟩ := hstrand k _ h5' _ h3 h4.symm
    obtain ⟨⟨h9, h10⟩, -, h11, h12⟩ := ((h6 _ _ _).1 h7).1
    refine ⟨h9, h10, _, h12, c.2.1.2.2, Eq.trans (b := c.2.1) ?_
      (Prod.ext rfl (Prod.ext h11 rfl))⟩
    have h13 := EventuallyEq.fderiv_eq (𝕜 := ℝ) (f₁ := Ψ k ∘ Ω k) (f := id) (hΨl k _ h5')
    rw [fderiv_comp _ ((hΨ k).differentiable (by simp) _)
      ((hΩ k).1.contDiff.differentiable (by simp) _), fderiv_id] at h13
    rw [fderiv_comp _ (((hΨ k).comp hfc).differentiable (by simp) _)
      ((hφ p hp).1.differentiable (by simp) _), ContinuousLinearMap.comp_apply,
      fderiv_comp _ ((hΨ k).differentiable (by simp) _) (hfc.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply, ← h8, ← h4]
    exact DFunLike.congr_fun h13 c.2.1
  have hrow := fun k => exists_straight_row (hΩ k).1.isCentred (hZr k) (hgc k) ((hΨ k).comp hfc)
    (fun a ha => (hΩ k).1.det_fderiv_ofCube_pos hΘ' (hmid k a ha))
    (fun a ha => by
      filter_upwards [hΨl k _ (hmid k a ha)] with u hu
      rw [Function.comp_apply, hfg, hu])
    (fun a ha => by
      filter_upwards [(hfc.continuous.tendsto' (g k (midPoint a)) _ (hfg k _)).eventually
        (hΨr k _ (hmid k a ha))] with q hq using hgf k _ q hq)
    hφ (fun a ha p hp hap => by
      have h1 : Continuous fun u : ℝ × ℝ × ℝ => (u.1 - 1 / 2) ^ 2 + (u.2.1 - 1 / 2) ^ 2 := by
        fun_prop
      have h2 := hφf k _ p hp hap
      have h3 := ((hΨ k).continuous.tendsto' _ _ (hΨl k _ (hmid k a ha)).self_of_nhds).comp h2
      filter_upwards [h3.eventually (h1.continuousAt.eventually_lt_const (hmid' k a ha)),
        h2.eventually (hΨr k _ (hmid k a ha)), hφΔ p hp _ (hΔ ▸ mem_range_self k)
          (hap ▸ hdisk k _ (hmid' k a ha).le rfl)] with q h4 h5 h6 h7
      exact h6 (hgf k _ _ h5 ▸ hdisk k _ h4.le h7)) (hline k)
  choose μ hμ hμD hμm hμQ using hrow
  -- the motions of the windows in the box
  have hφO : ∀ k, MapsTo (ofCube ∘ Ω k) (Icc 0 1) (O ∩ openBox 1 1) := fun k u hu => by
    obtain ⟨p, hp, e⟩ := (hΩ k).2 hu
    have h1 := (hΩ k).1.mem_openCube u hu
    rw [← e, toCube_mem_openCube_iff] at h1
    rw [Function.comp_apply, ← e, ofCube_toCube]
    exact ⟨hp, h1⟩
  have hφi : ∀ k, InjOn (ofCube ∘ Ω k) (Icc 0 1) := fun k =>
    (Function.LeftInverse.injective toCube_ofCube).comp_injOn (hΩ k).1.injOn
  have hφc : ∀ k, ContDiff ℝ ∞ (ofCube ∘ Ω k) := fun k => contDiff_ofCube.comp (hΩ k).1.contDiff
  obtain ⟨W, hW, hWd⟩ := exists_isOpen_disjoint (K := fun k => ofCube ∘ Ω k '' Icc 0 1)
    (hO.inter (isOpen_openBox 1 1))
    (fun k => (isCompact_Icc.image (hφc k).continuous).isClosed)
    (fun k => (nonempty_Icc.2 zero_le_one).image _)
    (fun k l hkl => by
      simp only [Function.onFun, image_comp]
      exact (disjoint_image_iff (Function.LeftInverse.injective toCube_ofCube)).2 (hd hkl))
    (fun k => (hφO k).image_subset)
  choose N hN hIN hNi hNW hNb using fun k => exists_isOpen_embedded (hφc k) isCompact_Icc (hW k).1
    (hφi k) (mapsTo_iff_image_subset.2 (hW k).2.1)
    fun u hu => ((hΩ k).1.det_fderiv_ofCube_pos (.refl univ) hu).ne'
  choose R hR hRμ using fun k => ((hμ k).mono (openCube_subset_Icc.trans (hIN k))).exists_conj
    (hN k) (hφc k).contDiffOn (hNi k) (hNb k)
  obtain ⟨R', hR', hRR'⟩ := exists_supportedFamily_iUnion hWd
    fun k => (hR k).mono (hNW k).image_subset
  have hΘ₂ := (hR'.mono (iUnion_subset fun k => (hW k).2.2)).comp hΘ
  obtain ⟨G, hG, e⟩ := exists_motion_of_cube (hΘ.mono inter_subset_right)
    (hΘ₂.mono inter_subset_right)
  obtain ⟨D', h0', hc', hD'⟩ := exists_moved h0 hc hG
  have hGΩ : ∀ k, ∀ u ∈ N k, G 1 (Ω k u) = Ω k (μ k 1 u) := fun k u hu => by
    have h1 := congrFun e (g k u)
    simp only [Function.comp_apply, g, (hinv 1 _).2, toCube_ofCube] at h1
    exact h1.trans ((congrArg toCube ((hRR' k 1 _ (hNW k hu)).trans (hRμ k 1 u hu))).trans
      (toCube_ofCube _))
  have hΩd : ∀ k, Differentiable ℝ (Ω k) := fun k => (hΩ k).1.contDiff.differentiable (by simp)
  have hμd : ∀ k, Differentiable ℝ (μ k 1) := fun k => ((hμ k).contDiff 1).differentiable (by simp)
  have hμI : ∀ k u, μ k 1 u ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ↔ u ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := fun k =>
    ((hμ k).mono openCube_subset_Icc).mem_iff 1
  have hthin : ∀ c ∈ Ioo (0 : ℝ) (1 / 2),
      MapsTo (midBox (1 / 2) (1 / 2) c) (Icc 0 1) (Icc (0 : ℝ × ℝ × ℝ) 1) := fun c hc u hu => by
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hu
    rw [midBox_half]
    simp only [Prod.snd_zero, Prod.snd_one] at h3 h6
    refine ⟨⟨h1, h2, ?_⟩, h4, h5, ?_⟩ <;> simp only [Prod.snd_zero, Prod.snd_one] <;>
      nlinarith [hc.1, hc.2]
  have hmeet : ∀ k, ∀ᶠ c in 𝓝[>] (0 : ℝ),
      MeetsIn D'.figure (Ω k ∘ midBox (1 / 2) (1 / 2) c) (Z k).cylinder := fun k => by
    have h1 := (hΩ k).1.meetsIn.map (hΩd k) ((hG.contDiff 1).differentiable (by simp))
      (hG.bijective 1).1
    rw [← hD', ← Boundary.figure_cylinderDiagram] at h1
    have h2 := h1.congr (Ψ := Ω k ∘ μ k 1) (by
      filter_upwards [(hN k).mem_nhdsSet.2 (hIN k)] with u hu using hGΩ k u hu)
    have h3 : μ k 1 '' Icc 0 1 = Icc 0 1 := ((preimage_eq_iff_eq_image ((hμ k).bijective 1)).1
      (show μ k 1 ⁻¹' Icc 0 1 = Icc 0 1 from Set.ext (hμI k))).symm
    rw [Boundary.figure_cylinderDiagram, MeetsIn, image_comp, h3,
      ← Figure.map_map (hμd k) (hΩd k)] at h2
    filter_upwards [hμm k, Ioo_mem_nhdsGT one_half_pos] with c h4 h5
    refine MeetsIn.comp h2 h4 (hΩd k) ((contDiff_midBox _ _ _).differentiable (by simp))
      (hΩ k).1.injOn (hthin c h5).image_subset ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [← Boundary.figure_cylinderDiagram] at hz
      exact (hμI k _).2 ((Z k).cylinderDiagram.mem_Icc_of_mem_figure.1 z hz)
    · rintro _ ⟨w, hw, rfl⟩
      exact hw.elim
  -- the germs at the points of `Q`
  have hgerm : ∀ k, ∀ a ∈ (Z k).pts, ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ p ∈ Q, g k (midPoint a) = p →
      ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < τ ∧ ∀ q : ℝ × ℝ × ℝ, |q.1| < τ → |q.2.1| < τ →
        |q.2.2| < 2 * c → toCube (R' 1 (Θ 1 (φ p q))) =
          Ω k (1 / 2 - q.2.1, a.1.2 + σ * q.1, 1 / 2 + σ * q.2.2) := by
    intro k a ha
    by_cases hp : g k (midPoint a) ∈ Q
    · obtain ⟨σ, hσ, h⟩ := hμQ k a ha _ hp rfl
      have h1 := hφf k _ _ hp rfl
      obtain ⟨τ, hτ, h2⟩ := Metric.eventually_nhds_iff.1 ((h.and (h1.eventually
        (hΨr k _ (hmid k a ha)))).and (((hΨ k).continuous.tendsto' _ _
          (hΨl k _ (hmid k a ha)).self_of_nhds).comp h1 |>.eventually
            ((hN k).mem_nhds (hIN k (hmid k a ha)))))
      filter_upwards [Ioo_mem_nhdsGT (half_pos hτ)] with c hc
      rintro _ - rfl
      refine ⟨σ, τ, hσ, hτ, fun q h3 h4 h5 => ?_⟩
      obtain ⟨⟨h6, h7⟩, h8⟩ := @h2 q (by
        simp only [Prod.dist_eq, Real.dist_eq, max_lt_iff, Prod.fst_zero, Prod.snd_zero, sub_zero]
        exact ⟨h3, h4, by linarith [hc.2]⟩)
      rw [← h6]
      refine Eq.trans ?_ (hGΩ k _ h8)
      exact (congrFun e _).symm.trans (congrArg (G 1) h7.symm)
    · exact Eventually.of_forall fun c p hp' h => (hp (h ▸ hp')).elim
  obtain ⟨c, ⟨hcm, hcg⟩, hc2, hcγ⟩ : ∃ c, ((∀ k, MeetsIn D'.figure (Ω k ∘ midBox (1 / 2) (1 / 2) c)
      (Z k).cylinder) ∧ _) ∧ c ∈ Ioo (0 : ℝ) (1 / 2) ∧ c < 1 / (2 * (|γ₀| + 1)) :=
    (((eventually_all.2 hmeet).and (eventually_all.2 fun k =>
      (eventually_all_finite (Z k).finite).2 (hgerm k))).and (Filter.Eventually.and
        (Ioo_mem_nhdsGT one_half_pos) ((eventually_lt_nhds (by positivity)).filter_mono
          nhdsWithin_le_nhds))).exists
  have hc0 := hc2.1
  have e' : (toCube ∘ fun p => R' 1 (Θ 1 p)) = G 1 ∘ f := e.symm
  refine ⟨m, Δ, _, A, B, D', fun k => Ω k ∘ midBox (1 / 2) (1 / 2) c, Z, hΔ, hΘ₂, hA, hB, h0', hc',
    ?_, fun k => ⟨?_, fun u hu => (hΩ k).2 (hthin c hc2 hu)⟩, fun k l hkl => (hd hkl).mono ?_ ?_,
      ?_⟩
  · show framedPoints D'.figure = pushPair (toCube ∘ fun p => R' 1 (Θ 1 p)) '' _
    rw [hD', framedPoints_map, hf, e', pushPair_comp (hfc.differentiable (by simp))
      ((hG.contDiff 1).differentiable (by simp)), image_comp]
    rfl
  · refine ⟨(hΩ k).1.contDiff.comp (contDiff_midBox _ _ _),
      (hΩ k).1.injOn.comp (fun x _ y _ h => ?_) (hthin c hc2),
      fun x hx => (hΩ k).1.mem_openCube _ (hthin c hc2 hx), fun x hx => det3_comp_pos
        ((contDiff_midBox _ _ _).differentiable (by simp) x) (hΩd k _) ?_
          ((hΩ k).1.det_pos _ (hthin c hc2 hx)), ?_, (hΩ k).1.isCentred, hcm k, r k, hr k, ?_,
      hZr k⟩
    · simp only [midBox_half, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff, sub_left_inj,
        mul_eq_zero, OfNat.ofNat_ne_zero, hc0.ne', or_false] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    · simp only [fderiv_midBox, det3]
      simpa using hc0
    · obtain ⟨h, ρ, hρ, hl⟩ := (hΩ k).1.level
      exact ⟨h + ρ * (1 / 2 - c), ρ * (2 * c), by positivity, fun x => (hl _).trans (by
        rw [midBox_half]
        ring)⟩
    · let E : Set (ℝ × ℝ × ℝ) :=
        {x | (x.1 - 1 / 2) ^ 2 + (x.2.1 - 1 / 2) ^ 2 ≤ r k ^ 2 ∧ x.2.2 = 1 / 2}
      have h1 : μ k 1 '' E = E := ((preimage_eq_iff_eq_image ((hμ k).bijective 1)).1
        (show μ k 1 ⁻¹' E = E from Set.ext (hμD k))).symm
      have h2 : midBox (1 / 2) (1 / 2) c '' E = E := (image_congr fun u hu => by
        rw [midBox_half, hu.2, sub_self, mul_zero, add_zero, ← hu.2]
        rfl).trans (image_id _)
      show (toCube ∘ fun p => R' 1 (Θ 1 p)) '' Δ k = Ω k ∘ midBox (1 / 2) (1 / 2) c '' E
      rw [e', image_comp, hΔr k, ← image_comp, image_comp _ (midBox _ _ _), h2]
      conv_rhs => rw [← h1, ← image_comp]
      exact image_congr fun u hu => hGΩ k u (hIN k (openCube_subset_Icc
        (mem_openCube_of_disk (hr k) hu.1 hu.2)))
  · rw [image_comp]
    exact image_mono (hthin c hc2).image_subset
  · rw [image_comp]
    exact image_mono (hthin c hc2).image_subset
  · rintro k p ⟨hp, hpΔ⟩
    obtain ⟨u, ⟨hu, hu3⟩, hup⟩ := (hΔr k).subset (mem_image_of_mem _ hpΔ)
    obtain ⟨b, hb, -⟩ := hstrand k u (openCube_subset_Icc (mem_openCube_of_disk (hr k) hu hu3)) _
      (hφK p hp).self_of_nhds ((congrArg f (hφ p hp).2.1).trans hup.symm)
    obtain ⟨-, a, ha, ⟨⟨h1, h2⟩, -⟩, -⟩ := (mem_cylinder_iff (hΩ k).1.isCentred).1 hb
    obtain rfl : u = midPoint a := Prod.ext h1 (Prod.ext h2 hu3)
    obtain ⟨σ, τ, hσ, hτ, h⟩ := hcg k a ha p hp (hgf k _ p hup)
    rw [lt_div_iff₀ (by positivity)] at hcγ
    refine ⟨a, ha, σ, 1 / (2 * c), τ, hσ, by positivity, ?_, hτ, fun q h3 h4 h5 =>
      (h q h3 h4 ?_).trans (congrArg (Ω k) ?_)⟩
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [le_abs_self γ₀]
    · rwa [one_div, inv_mul_lt_iff₀ (by positivity), mul_one] at h5
    · rw [midBox_half]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      field_simp
      ring

end Kirby

end
