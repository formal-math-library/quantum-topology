/-
The outside of a neck in a four-orbifold which is a cylinder off the inside of the neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.CylinderOffCompact
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PassageMap
import Canon.Lemmas.FurtherProofs.SkeinTriangle.InnerNeck

/-!
# The outside of a neck between walls

A slice `J` bounds a region in the cylinder over a slice `N`.  The outside of this region is a
bordism.  Another four-orbifold, in which something else is inside of `J`, may contain the cylinder
off the region.  If there are walls at `J` and along two graphs, then the part between these walls
is the same bordism.

## Main result

* `FurtherProofs.Orbifold.WallPart.exists_isIsomorphism_of_isOuter`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism OrbifoldSpace SkeinTriangle
open InstantonKnot.Join (earlyEnd earlyEnd_apply)

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {N J : FloerSlice}
  {c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × N.Space)} {n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {f : ℝ × N.Space → ℝ} {β δ : ℝ}

/-- **The outside of a neck** in a four-orbifold which is a cylinder off the inside of the neck.
Along `φ`, a part of the homeomorphism `Φ`, the bundle `F` is that of the cylinder.  The neck and
the graphs of `g` and `g'` become the walls `w`, `K` and `K'` of the bundle `F'`, by the isomorphisms
`V` of the fibres. -/
theorem WallPart.exists_isIsomorphism_of_isOuter (h : IsInnerNeck N J c n f β δ)
    {R : Bordism (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)} (hR : R.IsOuter c n f β)
    {Φ : ℝ × N.Space ≃ₜ M} {φ : OpenPartialHomeomorph (ℝ × N.Space) M}
    (hφΦ : ∀ p ∈ φ.source, φ p = Φ p) (hφ : N.bundle.cylinder.AgreesAlong F.toMetricBundle φ)
    {g g' : N.Space → ℝ} (hg : IsSmoothFunction (𝓡 3) g) (hg' : IsSmoothFunction (𝓡 3) g')
    (hgg' : ∀ y, g y + 1 ≤ g' y)
    (hfg : ∀ p, f p < 1 → p.1 ∈ Icc (g p.2 + 1 / 4) (g' p.2 - 1 / 4))
    (hs : ∀ p, 0 < f p → p.1 ∈ Ioo (g p.2 - 1 / 4) (g' p.2 + 1 / 4) → p ∈ φ.source)
    (hcs : c.target ⊆ φ.source)
    {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F' : QuaternionBundle T'}
    {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hT : T'.IsPositive T (.refl M))
    (hV : ∀ x p q, V x (p * q) = V x p * V x q) (hF : F.IsCovered F'.toMetricBundle (.refl M) V)
    (hVc : EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => V (Φ (c p))) (fun p => (n p).symm)
      {p | |p.1| < 1 / 8})
    (hVg : ∀ p, |p.1 - g p.2| < 1 / 4 ∨ |p.1 - g' p.2| < 1 / 4 → V (Φ p) = .refl ℝ ℍ[ℝ])
    {w : Wall F' J.datum r} {K K' : Wall F' N.datum r}
    (hw : ∀ p, w.place (Φ p) = 16 * (r + 4) * f p)
    (hwc : ∀ p ∈ w.map.source, w.map p = Φ (c (1 / (16 * (r + 4)) * p.1, p.2)))
    (hK : ∀ p, K.place (Φ p) = 4 * (r + 4) * (p.1 - g p.2))
    (hKg : ∀ p ∈ K.map.source, K.map p = Φ (g p.2 + 1 / (4 * (r + 4)) * p.1, p.2))
    (hK' : ∀ p, K'.place (Φ p) = 4 * (r + 4) * (p.1 - g' p.2))
    (hKg' : ∀ p ∈ K'.map.source, K'.map p = Φ (g' p.2 + 1 / (4 * (r + 4)) * p.1, p.2)) (hr : 0 ≤ r)
    (X : WallPart (N := slice (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice))
      (Sum.rec (Sum.rec (fun _ => K) fun _ => w) (Sum.rec (fun _ => K') fun k => k.elim))
      (endSign (Unit ⊕ Unit) (Unit ⊕ Empty)))
    (hM : HasIndexStep (SliceType.indexStep FloerSlice) (𝓘(ℝ, ℝ).prod (𝓡 3)) X.part) :
    ∃ i S, R.IsIsomorphism (X.ends.toBordism hM X.exists_time_pos) i S := by
  obtain ⟨_, _, hR⟩ := hR
  have hr4 : 0 < 4 * (r + 4) := by positivity
  have hr16 : 0 < 16 * (r + 4) := by positivity
  have hε : 0 < 1 / (4 * (r + 4)) := by positivity
  have hε' : 1 / (4 * (r + 4)) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hearly {t : ℝ} (ht : t < -1) : (1 - t)⁻¹ ∈ Ioo (-1 : ℝ) 1 := by
    have h1 := inv_lt_one_of_one_lt₀ (show 1 < 1 - t by linarith)
    have h2 := inv_pos.2 (show 0 < 1 - t by linarith)
    constructor <;> linarith
  -- the map of the cylinder
  have hφf {p : ℝ × N.Space} (hp : 0 < f p) (h1 : g p.2 - 1 / 4 < p.1) (h2 : p.1 < g' p.2 + 1 / 4) :
      φ p = Φ p := hφΦ p (hs p hp ⟨h1, h2⟩)
  -- the outside of the neck lies in the four-orbifold
  obtain ⟨e₁, e₁', a₁, S₁, h₁, ⟨r₁, hin, hout⟩, hneck, -⟩ := hR.exists_isPart_between hφ
    (h := ⟨g, IsSmoothFunction.continuous hg⟩) (h' := ⟨g', IsSmoothFunction.continuous hg'⟩)
    (δ := 1 / 4) (ε := 1 / (4 * (r + 4))) (ε' := 1 / (4 * (r + 4))) (β := β) (β' := β)
    (fun p hp => hs p hp.1 ⟨(sub_lt_self _ (by norm_num)).trans hp.2.1,
      hp.2.2.trans (lt_add_of_pos_right _ (by norm_num))⟩) hg hg' (by norm_num) hε hε
    (fun y => (by linarith [hgg' y] : g y + 2 * (1 / 4) ≤ g' y))
    (fun p hp => hfg p ((not_lt.1 hp).trans_lt one_pos)) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ p hp => hfg _ ((h.apply_neck _ p.2 (hearly hp)).trans_lt (hearly hp).2)) fun k => k.elim
  -- so does the part between the walls
  obtain ⟨e₂, e₂', a₂, h₂, hin₂, hout₂⟩ := X.exists_isPart hr hM
    (δ := Sum.elim (fun _ => 1) fun _ => 16 * (r + 4)) (δ' := fun _ => 1)
    (Sum.rec (fun _ => one_pos) fun _ => hr16) fun _ => one_pos
  have h₃ := h₂.trans hT (F' := F) (S := fun x => (V x).symm)
    (fun x p q => (V x).injective (by simp [hV])) hF.symm (subset_univ _)
  -- the ends are the same
  have hnear {p : ℝ × N.Space} (hp : |p.1 - g p.2| < 1 / 4 ∨ |p.1 - g' p.2| < 1 / 4) :
      φ p = Φ p := by
    have h1 := hgg' p.2
    have h2 : 1 ≤ f p := not_lt.1 fun h2 => by
      have h3 := hfg p h2
      rcases hp with hp | hp <;> rw [abs_lt] at hp <;> linarith [h3.1, h3.2]
    rcases hp with hp | hp <;> rw [abs_lt] at hp <;>
      exact hφf (one_pos.trans_le h2) (by linarith) (by linarith)
  have hinv {t : ℝ} (ht : 1 < t) : 0 < t⁻¹ ∧ t⁻¹ < 1 ∧ |1 / (4 * (r + 4)) * t⁻¹| < 1 / 4 := by
    have h1 : 0 < t⁻¹ := inv_pos.2 (one_pos.trans ht)
    have h2 := inv_lt_one_of_one_lt₀ ht
    refine ⟨h1, h2, ?_⟩
    rw [abs_of_pos (mul_pos hε h1)]
    nlinarith
  have hK₂ {p : ℝ × N.Space} (hp : p.1 ≤ -2) :
      φ (g p.2 + 1 / (4 * (r + 4)) * (1 - p.1)⁻¹, p.2) = e₂ (.inl ()) p ∧
        V (e₂ (.inl ()) p) = .refl ℝ ℍ[ℝ] := by
    have h1 := hinv (show 1 < 1 - p.1 by linarith)
    have h2 : e₂ (.inl ()) p = K.map (1 * (1 - p.1)⁻¹, p.2) :=
      hin₂ (.inl ()) p (hp.trans_eq (by norm_num))
    have h3 := (congrArg abs (add_sub_cancel_left (g p.2) _)).trans_lt h1.2.2
    rw [h2, one_mul, hKg _ (K.source_eq.ge ⟨⟨by linarith, by linarith⟩, trivial⟩)]
    exact ⟨hnear (.inl h3), hVg _ (.inl h3)⟩
  have hK₂' {p : ℝ × N.Space} (hp : 2 ≤ p.1) :
      φ (g' p.2 - 1 / (4 * (r + 4)) * (1 + p.1)⁻¹, p.2) = e₂' (.inl ()) p ∧
        V (e₂' (.inl ()) p) = .refl ℝ ℍ[ℝ] := by
    have h1 := hinv (show 1 < 1 + p.1 by linarith)
    have h2 : e₂' (.inl ()) p = K'.map (-(1 * (1 + p.1)⁻¹), p.2) :=
      hout₂ (.inl ()) p (hp.trans_eq' (by norm_num))
    have h3 := ((abs_sub_comm _ _).trans (congrArg abs (sub_sub_cancel (g' p.2) _))).trans_lt h1.2.2
    rw [h2, one_mul, hKg' _ (K'.source_eq.ge ⟨⟨by linarith, by linarith⟩, trivial⟩), mul_neg,
      ← sub_eq_add_neg]
    exact ⟨hnear (.inr h3), hVg _ (.inr h3)⟩
  have hw₂ {p : ℝ × J.Space} (hp : p.1 ≤ -(16 * (r + 4) + 1)) :
      e₂ (.inr ()) p = Φ (earlyEnd c p) := by
    have h1 : 16 * (r + 4) * (1 - p.1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one] <;> linarith
    have h2 : 0 < 16 * (r + 4) * (1 - p.1)⁻¹ := mul_pos hr16 (inv_pos.2 (by linarith))
    have h3 : e₂ (.inr ()) p = w.map (16 * (r + 4) * (1 - p.1)⁻¹, p.2) := hin₂ (.inr ()) p hp
    rw [h3, hwc _ (w.source_eq.ge ⟨⟨by linarith, by linarith⟩, trivial⟩), ← mul_assoc,
      one_div_mul_cancel hr16.ne', one_mul, earlyEnd_apply]
  have hr₁ := abs_nonneg r₁
  have hr₁' := le_abs_self r₁
  have hVe {x : M} {m : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : V x = m.symm) :
      m = (LinearIsometryEquiv.refl ℝ ℍ[ℝ]).trans (V x).symm := by rw [h]; rfl
  refine ⟨_, h₁.isIsomorphism_of_eqOn { h₃ with target_eq := h₃.target_eq.trans ?_ }
    (r := |r₁| + 16 * (r + 4) + 1) (by linarith)
    (Sum.rec (fun _ p (hp : p.1 < -(|r₁| + 16 * (r + 4) + 1)) =>
        (hin p (by linarith)).trans (hK₂ (by linarith)).1)
      fun _ p (hp : p.1 < -(|r₁| + 16 * (r + 4) + 1)) => (hneck () p (by linarith)).trans
        ((hφΦ _ (hcs (c.map_source (h.source_eq.ge ⟨hearly (by linarith), trivial⟩)))).trans
          (hw₂ (by linarith)).symm))
    (Sum.rec (fun _ p (hp : |r₁| + 16 * (r + 4) + 1 < p.1) =>
        (hout p (by linarith)).trans (hK₂' (by linarith)).1) fun k => k.elim)
    (Sum.rec (fun _ z _ (hp : (proj z).1 < -(|r₁| + 16 * (r + 4) + 1)) =>
      hVe (hK₂ (by linarith)).2) fun _ z hz (hp : (proj z).1 < -(|r₁| + 16 * (r + 4) + 1)) =>
        hVe ?_)
    (Sum.rec (fun _ z _ (hp : |r₁| + 16 * (r + 4) + 1 < (proj z).1) =>
      hVe (hK₂' (by linarith)).2) fun k => k.elim)⟩
  · refine (image_id _).trans (subset_antisymm (fun x hx => ?_) (image_subset_iff.2 fun p hp => ?_))
    · obtain ⟨p, rfl⟩ := Φ.surjective x
      have h1 : -1 * K.place (Φ p) < 0 := hx (.inl (.inl ()))
      have h2 : -1 * w.place (Φ p) < 0 := hx (.inl (.inr ()))
      have h3 : 1 * K'.place (Φ p) < 0 := hx (.inr (.inl ()))
      rw [hK, neg_one_mul, neg_lt_zero] at h1
      rw [hw, neg_one_mul, neg_lt_zero] at h2
      rw [hK', one_mul] at h3
      replace h1 := (mul_pos_iff_of_pos_left hr4).1 h1
      replace h2 := (mul_pos_iff_of_pos_left hr16).1 h2
      replace h3 := neg_of_mul_neg_right h3 hr4.le
      exact ⟨p, ⟨h2, sub_pos.1 h1, sub_neg.1 h3⟩, hφf h2 (by linarith) (by linarith)⟩
    · have h1 : g p.2 < p.1 := hp.2.1
      have h2 : p.1 < g' p.2 := hp.2.2
      have h3 : φ p = Φ p := hφf hp.1 (by linarith) (by linarith)
      rw [mem_preimage, h3]
      rintro ((_ | _) | (_ | k))
      · show -1 * K.place (Φ p) < 0
        rw [hK, neg_one_mul, neg_lt_zero]
        exact mul_pos hr4 (sub_pos.2 h1)
      · show -1 * w.place (Φ p) < 0
        rw [hw, neg_one_mul, neg_lt_zero]
        exact mul_pos hr16 hp.1
      · show 1 * K'.place (Φ p) < 0
        rw [hK', one_mul]
        exact mul_neg_of_pos_of_neg hr4 (sub_neg.2 h2)
      · exact k.elim
  · have h1 : (1 - (proj z).1)⁻¹ < 1 / 8 := by
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) (by linarith)
    have h2 : 0 < (1 - (proj z).1)⁻¹ := inv_pos.2 (by linarith)
    refine (congrArg V (hw₂ (by linarith))).trans ((hVc.comp (agreesAlong_earlyTime J).isPositive) z
      hz ⟨⟨(by linarith : (proj z).1 < 0), trivial⟩, ?_⟩)
    show |(1 - (proj z).1)⁻¹| < 1 / 8
    rwa [abs_of_pos h2]

end FurtherProofs.Orbifold
