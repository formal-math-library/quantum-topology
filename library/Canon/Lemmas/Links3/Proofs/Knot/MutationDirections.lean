import Canon.Lemmas.Khovanov.Mutation.MutationAlong
import Canon.Published3.Knot.MutationDirections
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# The directions of a mutant

`Knot.Link.KeepsDirections` compares the directions of two links of `ℝ³` at the points off the
sphere that bounds a ball. When the links differ by a half turn of this ball and the first one is
radial near the sphere, the directions then fit at the sphere as well, and the condition is the
official one.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Knot Knot.Link

noncomputable section

namespace Published3.Links.MutationDirections

variable {n : ℕ} {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The velocity of a component of a link of `ℝ³` is its derivative. -/
theorem velocity_eq_deriv (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) :
    K.velocity i t = deriv (K i) t :=
  (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => D 1) mfderiv_eq_fderiv).trans
    fderiv_apply_one_eq_deriv

/-- **Crossing the sphere.** A link that is radial, in the coordinates `φ`, near the point `p` of
the sphere runs through `p` along the radius: it takes the radial points near `p`, with velocities
that are multiples of the radial one by numbers of the same sign. -/
theorem exists_crossing {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {i : Fin n} {t : ℝ}
    {k : ZMod 4} (hφ : ContDiffAt ℝ ∞ φ (wallPoint k))
    (hb : Function.Bijective (fderiv ℝ φ (wallPoint k)))
    (hK : ∀ᶠ x in 𝓝 (wallPoint k), φ x ∈ K.carrier → ∃ l, x = ‖x‖ • wallPoint l)
    (ht : K i t = φ (wallPoint k)) :
    ∃ c : ℝ, deriv (K i) t = c • fderiv ℝ φ (wallPoint k) (wallPoint k) ∧
      ∀ᶠ r : ℝ in 𝓝 1, ∃ s d, 0 < d * c ∧ K i s = φ (r • wallPoint k) ∧
        deriv (K i) s = d • fderiv ℝ φ (r • wallPoint k) (wallPoint k) := by
  have hn : ‖wallPoint k‖ = 1 := by simpa using norm_smul_wallPoint zero_le_one k
  let D : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ φ (wallPoint k)) (LinearMap.ker_eq_bot.2 hb.1)
      (LinearMap.range_eq_top.2 hb.2)
  have hD : HasFDerivAt φ (D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (wallPoint k) := (hφ.differentiableAt (by simp)).hasFDerivAt
  let Φ := hφ.toOpenPartialHomeomorph φ hD (by simp)
  have hg : ContDiffAt ℝ ∞ Φ.symm (φ (wallPoint k)) := hφ.to_localInverse hD (by simp)
  have hp : wallPoint k ∈ Φ.source := hφ.mem_toOpenPartialHomeomorph_source hD (by simp)
  let h : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => Φ.symm (K i s)
  have hht : h t = wallPoint k := by
    simp only [h, ht]
    exact Φ.left_inv hp
  have hh : ContDiffAt ℝ ∞ h t := ContDiffAt.comp t (ht ▸ hg) (K.contDiff i).contDiffAt
  have h1 : ∀ᶠ s in 𝓝 t, φ (h s) = K i s := by
    have : ∀ᶠ y in 𝓝 (K i t), y ∈ Φ.target :=
      Φ.open_target.mem_nhds (ht ▸ Φ.map_source hp)
    filter_upwards [(K.contDiff i).continuous.continuousAt.eventually this] with s hs
    exact Φ.right_inv hs
  have h2 : ∀ᶠ s in 𝓝 t, ∀ l ≠ k, h s ≠ ‖h s‖ • wallPoint l := by
    refine Filter.eventually_all.2 fun l => ?_
    by_cases hl : l = k
    · exact Filter.Eventually.of_forall fun _ h => (h hl).elim
    have hc : ContinuousAt (fun s => h s - ‖h s‖ • wallPoint l) t :=
      hh.continuousAt.sub (hh.continuousAt.norm.smul continuousAt_const)
    filter_upwards [hc.eventually_ne (y := 0) (by
      rw [hht, hn, one_smul, sub_ne_zero]
      exact fun e => hl (wallPoint_injective e.symm))] with s hs _
    exact sub_ne_zero.1 hs
  have h3 : ∀ᶠ s in 𝓝 t, h s = ‖h s‖ • wallPoint k := by
    filter_upwards [h1, h2, hh.continuousAt.eventually (hht ▸ hK)] with s hs hs' hs''
    obtain ⟨l, hl⟩ := hs'' (hs ▸ mem_iUnion.2 ⟨i, mem_range_self s⟩)
    by_cases h : l = k
    · rwa [h] at hl
    · exact (hs' l h hl).elim
  let N : ℝ → ℝ := fun s => ‖h s‖
  have hNt : N t = 1 := by simp only [N, hht, hn]
  have hN : ContDiffAt ℝ ∞ N t := hh.norm ℝ fun e => by
    rw [← hht, e, norm_zero] at hn
    exact zero_ne_one hn
  have h4 : ∀ᶠ s in 𝓝 t, K i s = φ (N s • wallPoint k) := by
    filter_upwards [h1, h3] with s hs hs'
    rw [← hs, ← hs']
  have hNd : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ N s :=
    ((hN.of_le (m := 1) (by simp)).eventually (by simp)).mono fun s hs =>
      hs.differentiableAt one_ne_zero
  have hφd : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ φ (N s • wallPoint k) := by
    have h0 : Tendsto (fun s => N s • wallPoint k) (𝓝 t) (𝓝 (N t • wallPoint k)) :=
      hN.continuousAt.smul continuousAt_const
    rw [hNt, one_smul] at h0
    exact h0.eventually (((hφ.of_le (m := 1) (by simp)).eventually (by simp)).mono fun x hx =>
      hx.differentiableAt one_ne_zero)
  have h5 : ∀ᶠ s in 𝓝 t, deriv (K i) s =
      deriv N s • fderiv ℝ φ (N s • wallPoint k) (wallPoint k) := by
    filter_upwards [h4.eventually_nhds, hNd, hφd] with s hs hs' hs''
    exact (Filter.EventuallyEq.deriv_eq hs).trans ((hs''.hasFDerivAt.comp_hasDerivAt s
      (hs'.hasDerivAt.smul_const _)).deriv.trans (map_smul _ _ _))
  have h6 := h5.self_of_nhds
  rw [hNt, one_smul] at h6
  have hc : deriv N t ≠ 0 := fun h0 => K.deriv_ne_zero i t (by rw [h6, h0, zero_smul])
  have hcont : ContinuousAt (deriv N) t :=
    ((hN.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const).congr
      (Filter.Eventually.of_forall fun s => fderiv_apply_one_eq_deriv)
  refine ⟨deriv N t, h6, ?_⟩
  rw [← hNt, ← (hN.hasStrictDerivAt (by simp)).map_nhds_eq hc, eventually_map]
  filter_upwards [h4, h5, (hcont.mul continuousAt_const).eventually_const_lt
    (mul_self_pos.2 hc)] with s hs hs' hs''
  exact ⟨s, deriv N s, hs'', hs, hs'⟩

/-- Multiples of a vector by two numbers of the same sign have the same direction. -/
theorem sameRay_of_mul_pos {c d : ℝ} (h : 0 < d * c) (v : EuclideanSpace ℝ (Fin 3)) :
    SameRay ℝ (c • v) (d • v) := by
  have hc : c ≠ 0 := right_ne_zero_of_mul h.ne'
  have h1 : d • v = (d * c / c ^ 2) • c • v := by
    rw [smul_smul]
    congr 1
    field_simp
  rw [h1]
  exact SameRay.sameRay_pos_smul_right _ (by positivity)

/-- The sign of a multiplier is that at nearby points. -/
theorem pos_of_mul_pos {c c' d d' e : ℝ} (he : 0 < e) (hd : 0 < d * c) (hd' : 0 < d' * c')
    (h : d' = e * d) : 0 < c' * c := by
  have h1 : 0 < c' * c * (e * d ^ 2) := by
    have := mul_pos hd' hd
    rw [h] at this
    linarith
  have h2 : d ≠ 0 := left_ne_zero_of_mul hd.ne'
  exact (pos_iff_pos_of_mul_pos h1).2 (by positivity)

variable {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {a : Fin 3}

/-- **The directions of a mutant.** For two links that differ by a half turn of a ball, the first
one radial near its boundary, the directions are kept in the sense of the proofs exactly when they
fit in the official sense. The hypotheses on the ball and the links are those under which the proofs
use the notion. -/
theorem keepsDirections_iff {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W)
    (hDW : closedBall 0 1 ⊆ W) (hφ : ContDiffOn ℝ ∞ φ W) (hinj : InjOn φ W)
    (hbij : ∀ x ∈ W, Function.Bijective (fderiv ℝ φ x))
    (hshell : ∃ ε > 0, ∀ x, |‖x‖ - 1| ≤ ε → (φ x ∈ L.carrier ↔ ∃ k, x = ‖x‖ • wallPoint k))
    (hin : ∀ x, ‖x‖ < 1 → (φ x ∈ L'.carrier ↔ φ (axisTurn a x) ∈ L.carrier))
    (hout : ∀ y, y ∉ φ '' ball 0 1 → (y ∈ L'.carrier ↔ y ∈ L.carrier)) :
    KeepsDirections φ a L L' ↔ HasMutationDirections L L' φ a := by
  obtain ⟨ε, hε, hsh⟩ := hshell
  have hn (k : ZMod 4) : ‖wallPoint k‖ = 1 := by simpa using norm_smul_wallPoint zero_le_one k
  have hkW (k : ZMod 4) : wallPoint k ∈ W := hDW (mem_closedBall_zero_iff.2 (hn k).le)
  have hW' (k : ZMod 4) : ∀ᶠ x in 𝓝 (wallPoint k), x ∈ W ∧ |‖x‖ - 1| ≤ ε := by
    refine Filter.Eventually.and (hW.mem_nhds (hkW k)) ?_
    have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) => |‖x‖ - 1| := by fun_prop
    exact (hc.continuousAt.eventually_lt_const (by simpa [hn k] using hε)).mono fun _ => le_of_lt
  have hL (k : ZMod 4) : ∀ᶠ x in 𝓝 (wallPoint k), φ x ∈ L.carrier → ∃ l, x = ‖x‖ • wallPoint l :=
    (hW' k).mono fun x hx => (hsh x hx.2).1
  have hnot {x : EuclideanSpace ℝ (Fin 3)} {S : Set (EuclideanSpace ℝ (Fin 3))} (hx : x ∈ W)
      (hS : S ⊆ closedBall 0 1) (hxS : x ∉ S) : φ x ∉ φ '' S := by
    rintro ⟨y, hy, hyx⟩
    exact hxS (hinj (hDW (hS hy)) hx hyx ▸ hy)
  have hL' (k : ZMod 4) : ∀ᶠ x in 𝓝 (wallPoint k),
      φ x ∈ L'.carrier → ∃ l, x = ‖x‖ • wallPoint l := by
    filter_upwards [hW' k] with x hx hxL
    by_cases h1 : ‖x‖ < 1
    · obtain ⟨l, hl⟩ := (hsh _ (by rw [norm_axisTurn]; exact hx.2)).1 ((hin x h1).1 hxL)
      exact ⟨axisPerm a l, by
        rw [← axisTurn_wallPoint, ← map_smul, ← norm_axisTurn a x, ← hl, axisTurn_axisTurn]⟩
    · exact (hsh x hx.2).1 ((hout _ (hnot hx.1 ball_subset_closedBall
        (by simpa using h1))).1 hxL)
  have hwall {x : EuclideanSpace ℝ (Fin 3)} {i t} (hx : ‖x‖ = 1) (h : L i t = φ x) :
      ∃ k, x = wallPoint k := by
    obtain ⟨k, hk⟩ := (hsh x (by simpa [hx] using hε.le)).1 (h ▸ mem_iUnion.2 ⟨i, mem_range_self t⟩)
    exact ⟨k, by rwa [hx, one_smul] at hk⟩
  have hφ' (k : ZMod 4) : ContDiffAt ℝ ∞ φ (wallPoint k) := hφ.contDiffAt (hW.mem_nhds (hkW k))
  have hr (k : ZMod 4) : ∀ᶠ r : ℝ in 𝓝 1, r • wallPoint k ∈ W := by
    have hc : Continuous fun r : ℝ => r • wallPoint k := by fun_prop
    exact hc.continuousAt.eventually (by simpa using hW.mem_nhds (hkW k))
  have hm (y v : EuclideanSpace ℝ (Fin 3)) : mfderiv (𝓡 3) (𝓡 3) φ y v = fderiv ℝ φ y v :=
    congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => D v)
      mfderiv_eq_fderiv
  constructor
  · rintro ⟨hO, b, hI⟩
    refine ⟨fun i t j s hji hq => ?_, if b then -1 else 1, fun x hx i t j s w hi hj hw => ?_⟩
    · rw [velocity_eq_deriv, velocity_eq_deriv]
      by_cases h : L i t ∈ φ '' closedBall 0 1
      · obtain ⟨x, hx, hxt⟩ := h
        have hx1 : ‖x‖ = 1 := (mem_closedBall_zero_iff.1 hx).eq_of_not_lt fun h =>
          hq ⟨x, mem_ball_zero_iff.2 h, hxt⟩
        obtain ⟨k, rfl⟩ := hwall hx1 hxt.symm
        obtain ⟨c, hc, hcr⟩ := exists_crossing (hφ' k) (hbij _ (hkW k)) (hL k) hxt.symm
        obtain ⟨c', hc', hcr'⟩ := exists_crossing (hφ' k) (hbij _ (hkW k)) (hL' k)
          (hji.trans hxt.symm)
        obtain ⟨r, ⟨⟨u, d, hd, hu, hdu⟩, ⟨u', d', hd', hu', hdu'⟩, hrW⟩, hr1⟩ :=
          (((hcr.and (hcr'.and (hr k))).filter_mono nhdsWithin_le_nhds).and
            (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
        have hr0 : (0 : ℝ) ≤ r := zero_le_one.trans (mem_Ioi.1 hr1).le
        obtain ⟨e, he, hee⟩ := hO i u j u' (hu'.trans hu.symm) (hu ▸ hnot hrW subset_rfl (by
          rw [mem_closedBall_zero_iff, norm_smul_wallPoint hr0]
          exact not_le.2 hr1))
        have hV : fderiv ℝ φ (r • wallPoint k) (wallPoint k) ≠ 0 := fun h0 =>
          L.deriv_ne_zero i u (by rw [hdu, h0, smul_zero])
        rw [hdu', hdu, smul_smul] at hee
        have := smul_left_injective ℝ hV hee
        rw [hc, hc']
        refine sameRay_of_mul_pos (pos_of_mul_pos he hd hd' this) _
      · obtain ⟨c, hc, h1⟩ := hO i t j s hji h
        rw [h1]
        exact SameRay.sameRay_pos_smul_right _ hc
    · obtain ⟨σ, hσ, hσb, hσc⟩ : ∃ σ : ℝ, σ * σ = 1 ∧
          (∀ v : EuclideanSpace ℝ (Fin 3), (if b then -1 else 1 : ℤˣ) • v = σ • v) ∧
          ∀ c : ℝ, (if b then -c else c) = σ * c := by
        cases b
        · exact ⟨1, by simp⟩
        · exact ⟨-1, by simp⟩
      rw [halfTurn_eq_axisTurn] at hj
      have hw' : fderiv ℝ φ x w = deriv (L i) t :=
        (hm x w).symm.trans (hw.trans (velocity_eq_deriv L i t))
      suffices H : SameRay ℝ (σ • fderiv ℝ φ (axisTurn a x) (axisTurn a w)) (deriv (L' j) s) by
        rw [← halfTurn_eq_axisTurn, ← halfTurn_eq_axisTurn] at H
        exact (congrArg₂ (SameRay ℝ) ((hσb _).trans (congrArg (σ • ·) (hm _ _)))
          (velocity_eq_deriv L' j s)).mpr H
      by_cases hx1 : ‖x‖ < 1
      · obtain ⟨v, c, hc, hv, hv'⟩ := hI i t j s x hx1 hi hj
        obtain rfl := (hbij x (hDW hx)).1 (hw'.trans hv)
        rw [hv', hσc, mul_comm, mul_smul]
        exact SameRay.sameRay_pos_smul_right _ hc
      · obtain ⟨k, rfl⟩ := hwall ((mem_closedBall_zero_iff.1 hx).eq_of_not_lt hx1) hi
        obtain ⟨c, hc, hcr⟩ := exists_crossing (hφ' k) (hbij _ (hkW k)) (hL k) hi
        rw [axisTurn_wallPoint] at hj ⊢
        obtain ⟨c', hc', hcr'⟩ := exists_crossing (hφ' _) (hbij _ (hkW _)) (hL' _) hj
        obtain ⟨r, ⟨⟨u, d, hd, hu, hdu⟩, ⟨u', d', hd', hu', hdu'⟩, hrW, hrW', hr0⟩, hr1⟩ :=
          (((hcr.and (hcr'.and ((hr k).and ((hr (axisPerm a k)).and
            (eventually_gt_nhds zero_lt_one))))).filter_mono nhdsWithin_le_nhds).and
            (self_mem_nhdsWithin : Iio (1 : ℝ) ∈ 𝓝[<] 1)).exists
        have hwc : w = c • wallPoint k := (hbij _ (hkW k)).1 (by rw [hw', hc, map_smul])
        obtain ⟨v, e, he, hv, hv'⟩ := hI i u j u' (r • wallPoint k)
          (by rwa [norm_smul_wallPoint hr0.le]) hu (by rw [map_smul, axisTurn_wallPoint, hu'])
        have hvd : v = d • wallPoint k := (hbij _ hrW).1 (by rw [← hv, hdu, map_smul])
        have hV : fderiv ℝ φ (r • wallPoint (axisPerm a k)) (wallPoint (axisPerm a k)) ≠ 0 :=
          fun h0 => L'.deriv_ne_zero j u' (by rw [hdu', h0, smul_zero])
        rw [hdu', hσc, hvd, map_smul, map_smul, map_smul, axisTurn_wallPoint, smul_smul] at hv'
        have h1 := smul_left_injective ℝ hV hv'
        rw [hwc, hc', map_smul, map_smul, axisTurn_wallPoint, smul_smul]
        refine sameRay_of_mul_pos (pos_of_mul_pos he (d := σ * d) ?_ hd' (h1.trans (by ring))) _
        calc 0 < d * c := hd
          _ = σ * σ * (d * c) := by rw [hσ, one_mul]
          _ = σ * d * (σ * c) := by ring
  · rintro ⟨hO, ε', hI⟩
    refine ⟨fun i s j u hji hs => ?_, decide (ε' = -1), fun i s j u x hx hi hj => ?_⟩
    · have h1 := hO i s j u hji fun h => hs (image_mono ball_subset_closedBall h)
      rw [velocity_eq_deriv, velocity_eq_deriv] at h1
      obtain ⟨c, hc, hv⟩ := h1.exists_pos_left (L.deriv_ne_zero i s) (L'.deriv_ne_zero j u)
      exact ⟨c, hc, hv.symm⟩
    · have hxc : x ∈ closedBall 0 1 := mem_closedBall_zero_iff.2 hx.le
      have hxc' : axisTurn a x ∈ closedBall 0 1 := by
        rw [mem_closedBall_zero_iff, norm_axisTurn]
        exact hx.le
      obtain ⟨w, hw⟩ := (hbij x (hDW hxc)).2 (deriv (L i) s)
      have hσ (v : EuclideanSpace ℝ (Fin 3)) : ε' • v = ((ε' : ℤ) : ℝ) • v := by
        rcases Int.units_eq_one_or ε' with rfl | rfl <;> simp
      have h1 : SameRay ℝ (((ε' : ℤ) : ℝ) • fderiv ℝ φ (axisTurn a x) (axisTurn a w))
          (deriv (L' j) u) := by
        rw [← halfTurn_eq_axisTurn] at hj ⊢
        rw [← halfTurn_eq_axisTurn]
        exact (congrArg₂ (SameRay ℝ) ((hσ _).trans (congrArg (((ε' : ℤ) : ℝ) • ·) (hm _ _)))
          (velocity_eq_deriv L' j u)).mp (hI x hxc i s j u w hi hj
            ((hm x w).trans (hw.trans (velocity_eq_deriv L i s).symm)))
      have hw0 : w ≠ 0 := fun h0 => L.deriv_ne_zero i s (by rw [← hw, h0, map_zero])
      have h2 : fderiv ℝ φ (axisTurn a x) (axisTurn a w) ≠ 0 := fun h0 => by
        have := (hbij _ (hDW hxc')).1 (h0.trans (map_zero _).symm)
        exact hw0 (norm_eq_zero.1 (by rw [← norm_axisTurn a w, this, norm_zero]))
      obtain ⟨c, hc, hv⟩ := h1.exists_pos_left (smul_ne_zero (by
        rcases Int.units_eq_one_or ε' with rfl | rfl <;> simp) h2) (L'.deriv_ne_zero j u)
      refine ⟨w, c, hc, hw.symm, hv.symm.trans ?_⟩
      rw [smul_smul]
      congr 1
      rcases Int.units_eq_one_or ε' with rfl | rfl <;> simp

end Published3.Links.MutationDirections
