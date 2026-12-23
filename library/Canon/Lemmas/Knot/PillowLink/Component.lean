/-
Schubert's two-bridge links with one component run backwards.
-/
import Canon.Lemmas.Knot.PillowLink.Symmetry
import Canon.Lemmas.Knot.PillowLink.Unique

/-!
# Schubert's two-bridge links with one component run backwards

For even `p` the two bridges of `b(p, q)` belong to different components.  The shear of the
pillowcase by one keeps the one bridge, runs the other backwards, and changes the slope of the arcs
beneath them.  So `b(p, q)` with one component run backwards is `b(p, q + p)`.

## Main results

* `Knot.PillowLink.InPosition.reorient`
-/

open Real Set Metric Function
open scoped Manifold

noncomputable section

namespace Knot.PillowLink

variable {p : ℕ} {q : ℤ}

/-- The shear by one carries the four arcs of Schubert's normal form for `q` to those for `q + p`;
it keeps the first bridge and runs the second one backwards. -/
theorem image_arcs_shear_one (hq : Odd q) (hp : Even p)
    {H : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hH : ∀ (z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (ε x y : ℝ), ε ^ 2 = 1 →
      z.1 = pillowPoint ε x y → (H z).1 = pillowPoint ε (x + y) y) :
    H '' arcs p q = arcs p (q + p) ∧
      ∀ t, ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
        (z.1 = pillowPoint 1 t 0 → (H z).1 = pillowPoint 1 t 0) ∧
          (z.1 = pillowPoint 1 t 1 → (H z).1 = pillowPoint 1 (1 - t) 1) := by
  have hup : ∀ t, ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (z.1 = pillowPoint 1 t 0 → (H z).1 = pillowPoint 1 t 0) ∧
        (z.1 = pillowPoint 1 t 1 → (H z).1 = pillowPoint 1 (1 - t) 1) := fun t z =>
    ⟨fun h => by rw [hH z _ _ _ (one_pow 2) h, add_zero], fun h => by
      rw [hH z _ _ _ (one_pow 2) h]
      exact pillowPoint_congr 1 (a := 1) (b := 1) (.inr ⟨by push_cast; ring, by norm_num⟩)⟩
  obtain ⟨m, hm⟩ := hq
  obtain ⟨r, hr⟩ := hp
  have hm' : (q : ℝ) = 2 * m + 1 := by exact_mod_cast hm
  have hr' : (p : ℝ) = r + r := by exact_mod_cast hr
  have hlo : ∀ t, ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (z.1 = pillowPoint (-1) (q * t) (p * t + 0) →
        (H z).1 = pillowPoint (-1) ((q + p : ℤ) * t) (p * t + 0)) ∧
      (z.1 = pillowPoint (-1) (q * t) (p * t + 1) →
        (H z).1 = pillowPoint (-1) ((q + p : ℤ) * (1 - t)) (p * (1 - t) + 1)) := fun t z =>
    ⟨fun h => by
      rw [hH z _ _ _ neg_one_sq h]
      congr 1
      push_cast
      ring, fun h => by
      rw [hH z _ _ _ neg_one_sq h]
      refine pillowPoint_congr (-1) (a := m + r + 1) (b := r + 1) (.inr ⟨?_, ?_⟩)
      · push_cast
        rw [hm', hr']
        ring
      · push_cast
        rw [hr']
        ring⟩
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, hup⟩
  · rintro ⟨z, ⟨t, ht, b, rfl | rfl, h | h⟩, rfl⟩
    · exact ⟨t, ht, 0, by simp, .inl ((hup t z).1 h)⟩
    · exact ⟨t, ht, 0, by simp, .inr ((hlo t z).1 h)⟩
    · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, 1, by simp, .inl ((hup t z).2 h)⟩
    · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, 1, by simp, .inr ((hlo t z).2 h)⟩
  · rintro ⟨t, ht, b, rfl | rfl, h | h⟩
    · obtain ⟨w, hw⟩ := exists_coe_eq_pillowPoint (one_pow 2) t 0
      exact ⟨w, ⟨t, ht, 0, by simp, .inl hw⟩, Subtype.ext (((hup t w).1 hw).trans h.symm)⟩
    · obtain ⟨w, hw⟩ := exists_coe_eq_pillowPoint neg_one_sq (q * t) (p * t + 0)
      exact ⟨w, ⟨t, ht, 0, by simp, .inr hw⟩, Subtype.ext (((hlo t w).1 hw).trans h.symm)⟩
    · obtain ⟨w, hw⟩ := exists_coe_eq_pillowPoint (one_pow 2) (1 - t) 1
      refine ⟨w, ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, 1, by simp, .inl hw⟩,
        Subtype.ext (((hup _ w).2 hw).trans ?_)⟩
      rw [sub_sub_cancel, h]
    · obtain ⟨w, hw⟩ := exists_coe_eq_pillowPoint neg_one_sq (q * (1 - t)) (p * (1 - t) + 1)
      refine ⟨w, ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, 1, by simp, .inr hw⟩,
        Subtype.ext (((hlo _ w).2 hw).trans ?_)⟩
      rw [sub_sub_cancel, h]

/-- The two bridges of a link with two components in Schubert's normal form belong to different
components. -/
theorem exists_bridges_ne (hc : IsCoprime (p : ℤ) q) (hq : Odd q)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hK : InPosition (arcs p q) (fun b t => pillowPoint 1 t b) K) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      PreservesSphereOrientation g ∧ g '' K.carrier = arcs p q ∧ ∃ (i j : Fin 2) (θ φ : ℝ ≃o ℝ),
        i ≠ j ∧ ∀ t ∈ Icc (0 : ℝ) 1,
          (g (K i (θ t))).1 = pillowPoint 1 t 0 ∧ (g (K j (φ t))).1 = pillowPoint 1 t 1 := by
  obtain ⟨m, hm, -, hpm, hcm, hcs⟩ := exists_periods p
  obtain ⟨K₀, hK₀⟩ := exists_link hc hq hm (fun i => (i : ℕ)) hpm hcm
  obtain ⟨g₀, hg₀, hA₀, hβ₀, hmeet⟩ := exists_homeomorph_arcs hc hq hm hcs hK₀
  obtain ⟨f, σ, ψ, hf, hψ, hfK⟩ := hK.equivalent hg₀ hA₀ hβ₀ hmeet
  obtain ⟨i, θ, hi⟩ := hβ₀ 0 (by simp)
  obtain ⟨j, φ, hj⟩ := hβ₀ 1 (by simp)
  have hfK' : ∀ i t, f (K (σ.symm i) ((ψ (σ.symm i)).symm t)) = K₀ i t := fun i t => by
    rw [hfK, σ.apply_symm_apply, OrderIso.apply_symm_apply]
  refine ⟨f.trans g₀, Sphere.IsOrientationPreserving.comp isOpen_univ hg₀ hf, ?_, σ.symm i,
    σ.symm j, θ.trans (ψ (σ.symm i)).symm, φ.trans (ψ (σ.symm j)).symm, fun hij => ?_,
    fun t ht => ⟨?_, ?_⟩⟩
  · refine Eq.trans ?_ hA₀
    rw [show ⇑(f.trans g₀) = g₀ ∘ f from rfl, image_comp]
    congr 1
    ext x
    simp only [mem_image, Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨σ i, ψ i t, (hfK i t).symm⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨_, _, rfl⟩, hfK' i t⟩
  · obtain rfl := σ.symm.injective hij
    obtain ⟨k, hk⟩ : ∃ k, σ k ≠ i := by
      by_contra! h
      exact absurd (σ.injective ((h 0).trans (h 1).symm)) (by decide)
    obtain ⟨b, hb, h0⟩ := hmeet (σ k)
    refine hk ?_
    rcases hb with rfl | rfl
    · exact (K₀.injective (g₀.injective (Subtype.ext (h0.trans (hi 0 (by simp)).symm)))).1
    · exact (K₀.injective (g₀.injective (Subtype.ext (h0.trans (hj 0 (by simp)).symm)))).1
  · exact (congrArg (fun x => (g₀ x).1) (hfK' i (θ t))).trans (hi t ht)
  · exact (congrArg (fun x => (g₀ x).1) (hfK' j (φ t))).trans (hj t ht)

/-- For even `p` the link in Schubert's normal form for `q`, with one of its two components run
backwards, is the link for `q + p`. -/
theorem InPosition.reorient (hc : IsCoprime (p : ℤ) q) (hq : Odd q) (hp : Even p)
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hK : InPosition (arcs p q) (fun b t => pillowPoint 1 t b) K) {ε : Fin 2 → Bool}
    (hε : ε 0 ≠ ε 1) :
    InPosition (arcs p (q + p)) (fun b t => pillowPoint 1 t b) (K.reorient ε) := by
  obtain ⟨g, hg, hgA, i, j, θ, φ, hij, h⟩ := exists_bridges_ne hc hq hK
  obtain ⟨H, hHo, hH⟩ := exists_homeomorph_linear (a := 1) (b := 1) (c := 0) (d := 1) (by ring)
  obtain ⟨hA, hup⟩ := image_arcs_shear_one hq hp (H := H) fun z ε x y hε hz => by
    rw [hH z ε x y hε hz]
    congr 1 <;> push_cast <;> ring
  have key : ∀ ε : Fin 2 → Bool, ε i = false → ε j = true →
      InPosition (arcs p (q + p)) (fun b t => pillowPoint 1 t b) (K.reorient ε) :=
    fun ε h0 h1 => by
      refine ⟨g.trans H, Sphere.IsOrientationPreserving.comp isOpen_univ hHo hg, ?_, ?_⟩
      · rw [Link.carrier_reorient, show ⇑(g.trans H) = H ∘ g from rfl, image_comp, hgA, hA]
      · rintro b (rfl | rfl)
        · refine ⟨i, θ, fun t ht => ?_⟩
          rw [Link.reorient_apply, h0, Link.flip_false]
          exact (hup t _).1 (h t ht).1
        · refine ⟨j, StrictMono.orderIsoOfSurjective (fun t => -φ (1 - t))
            (fun s t hst => neg_lt_neg (φ.strictMono (by linarith)))
            (fun s => ⟨1 - φ.symm (-s), by simp⟩), fun t ht => ?_⟩
          rw [Link.reorient_apply, h1, Link.flip_true]
          have e := (hup (1 - t) _).2 (h (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
          rw [sub_sub_cancel] at e
          refine Eq.trans ?_ e
          show (H (g (K j (-(-φ (1 - t)))))).1 = _
          rw [neg_neg]
  have hε' : ε i ≠ ε j := by
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hε, hε.symm, absurd rfl hij]
  rcases h0 : ε i with _ | _
  · exact key ε h0 (by simpa [h0] using hε'.symm)
  · have h1 := (key (fun k => !ε k) (by simp [h0]) (by simpa [h0] using hε'.symm)).reverse
      (hq.add_even (by exact_mod_cast hp))
    rwa [Link.reverse, Link.reorient_reorient, show (fun k => xor (!ε k) true) = ε from
      funext fun k => by simp] at h1

end Knot.PillowLink
