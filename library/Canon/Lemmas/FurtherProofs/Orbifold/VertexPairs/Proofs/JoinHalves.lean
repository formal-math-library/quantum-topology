/-
Standard cobordisms are the halves of joins.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.HalfBundles
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Middles
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.StandardBundles

/-!
# Standard cobordisms in joins

The join of the cylinder over `Y` is cut at time zero.  Its early half is the standard cobordism
from `Y` to the crossing, and its late half is the standard cobordism back.  The bundles and the
ends are the same up to the isomorphisms which belong to the collars.

## Main results

* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_earlyHalf`
* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_lateHalf`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

open MetricBundle (AgreesAlong)

/-- **A clock** which is a given translation at early times, and is given at late times too. -/
theorem exists_isClock_of_one_le {γ r : ℝ} (hγ : 1 ≤ γ) (hr : 1 ≤ r) :
    ∃ τ, IsClock τ ∧ (∀ s ≤ -1, τ s = s - γ) ∧ ∀ s, r ≤ s → τ s = -(2 + s - r)⁻¹ := by
  obtain ⟨τ, hτ, h0, h1⟩ := exists_isClock hr
  obtain ⟨Φ, hΦm, hΦ, h2, h3, -⟩ := SmoothReparam.exists_diffeomorph_eq_affine (a := -2)
    (b := -(3 / 2)) (α₀ := 1) (β₀ := 1 - γ) (α₁ := 1) (β₁ := 0) (by norm_num) one_pos one_pos
    (by linarith)
  have h4 (s : ℝ) (hs : -(3 / 2) ≤ s) : Φ s = s := by rw [h3 s hs, one_mul, add_zero]
  refine ⟨Φ ∘ τ, ⟨Φ.contDiff.comp hτ.contDiff, fun s => ?_, ?_, ?_⟩, fun s hs => ?_, fun s hs => ?_⟩
  · rw [deriv_comp _ (Φ.contDiff.differentiable (by simp) _)
      (hτ.contDiff.differentiable (by simp) _)]
    exact mul_pos (hΦ _) (hτ.deriv_pos s)
  · rw [range_comp, hτ.range_eq]
    ext s
    have h5 : Φ 0 = 0 := h4 0 (by norm_num)
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact (hΦm hs).trans_eq h5
    · intro hs
      obtain ⟨s, rfl⟩ := Φ.surjective s
      exact ⟨s, hΦm.lt_iff_lt.1 (h5.symm ▸ hs : Φ s < Φ 0), rfl⟩
  · filter_upwards [hτ.eventually_eq, eventually_ge_nhds (show -(1 / 2) < (0 : ℝ) by norm_num)]
      with s hs hs'
    rw [Function.comp_apply, hs, h4 _ (by linarith)]
  · rw [Function.comp_apply, h0 s (by linarith), h2 _ (by linarith)]
    ring
  · have h5 : (2 + s - r)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [Function.comp_apply, h1 s hs, h4 _ (by linarith)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {Y Y' : Type}
  [TopologicalSpace Y] [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S : Type}
  [TopologicalSpace S] [OrbifoldSpace I' S] [Nonempty S] {E₄ : Type*} [NormedAddCommGroup E₄]
  [NormedSpace ℝ E₄] [FiniteDimensional ℝ E₄] {H₄ : Type*} [TopologicalSpace H₄]
  {I₄ : ModelWithCorners ℝ E₄ H₄} [I₄.Boundaryless] {M Z : Type} [TopologicalSpace M]
  [OrbifoldSpace I₄ M] [TopologicalSpace Z] [T2Space Z] [OrbifoldSpace (𝓘(ℝ, ℝ).prod I) Z] {n : ℕ}
  {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)} {TS : MetricFrame I' S n}
  {TM : MetricFrame I₄ M (n + 2)} {TZ : MetricFrame (𝓘(ℝ, ℝ).prod I) Z (n + 2)}
  {G : QuaternionBundle TS} {F F₁ : QuaternionBundle T} {F' F₁' : QuaternionBundle T'}
  {F₄ : QuaternionBundle TM} {F₀ : QuaternionBundle TZ}
  {u : Bool → OpenPartialHomeomorph (ℝ × S) Y} {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'}
  {Ψ : Y ≃ Y'} {m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {j : OpenPartialHomeomorph (ℝ × Y) M}
  {k : OpenPartialHomeomorph (ℝ × ℝ × S) M} {a : OpenPartialHomeomorph (ℝ × Y) M}
  {d : OpenPartialHomeomorph (ℝ × Y') M} {r : Y → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {r' : Y' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

namespace IsStandardCobordism

variable {i : OpenPartialHomeomorph (ℝ × Y) Z} {ρ : OpenPartialHomeomorph (ℝ × ℝ × S) Z} {t : Z → ℝ}
  {c : OpenPartialHomeomorph (ℝ × Y') Z}

/-- **The early half of a join** is the standard cobordism. -/
theorem exists_earlyHalf (h : IsStandardCobordism G F F' F₄ u v Ψ m j k a d)
    (hr : ∀ y p q, r y (p * q) = r y p * r y q) (hF : F₁.IsCovered F.toMetricBundle (.refl Y) r)
    (hm : ∀ b, EqOnRegular (𝓘(ℝ, ℝ).prod I') (fun p => r (u b p)) (m b) {p | p.1 ≠ 0})
    (hF' : F₁'.IsCovered F'.toMetricBundle (.refl Y') r')
    (hrr : ∀ y, (∀ b s, u b (0, s) ≠ y) → r' (Ψ y) = r y)
    (hZ : IsJoin u i ρ t) (hi : F₁.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hρ : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle ρ) (hcs : c.source = Ioo (-1) 1 ×ˢ univ)
    (hca : F₁'.cylinder.AgreesAlong F₀.toMetricBundle c)
    (hci : ∀ s y, |s| < 1 → (∀ b s, u b (0, s) ≠ y) → c (s, Ψ y) = i (s, y)) {b b' : ℝ}
    (hb : 0 ≤ b) (hb' : b + 2 ≤ b') :
    ∃ (e : OpenPartialHomeomorph M Z) (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), e.source = univ ∧
      e.target = {z | t z < 0} ∧ TM.IsPositive TZ e ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
      F₄.IsCovered F₀.toMetricBundle e V ∧
      (∀ s < -1, ∀ y, e (a (s - b, y)) = i (s - b', y)) ∧
      (∀ s > 1, ∀ y, e (d (s + b, y)) = c (-(1 + s)⁻¹, y)) ∧
      EqOnRegular (𝓘(ℝ, ℝ).prod I) (fun p : ℝ × Y => V (a (p.1 - b, p.2))) (fun p => (r p.2).symm)
        {p | p.1 < -1} ∧
      EqOnRegular (𝓘(ℝ, ℝ).prod I) (fun p : ℝ × Y' => V (d (p.1 + b, p.2))) (fun p => (r' p.2).symm)
        {p | 1 < p.1} := by
  obtain ⟨τ, hτ, hτ0, hτ1⟩ := exists_isClock_of_one_le (γ := b' - b - 1) (r := b + 2) (by linarith)
    (by linarith)
  obtain ⟨e, T₄, F₂, he, het, hej, hT, hF₂, h1, h2⟩ := hZ.exists_bundle_early h.isPair hi hρ
    h.isCobordism h.agreesAlong.isPositive h.isPositive_glued hτ
  obtain ⟨V, hV, hVc, hVj⟩ := h.exists_isCovered_of_parts hr hF hm h1 h2
  have hep : TM.IsPositive TZ e :=
    OpenPartialHomeomorph.refl_trans e ▸ hT.isPositive.symm.trans hF₂.isPositive
  have heV : F₄.IsCovered F₀.toMetricBundle e V :=
    OpenPartialHomeomorph.refl_trans e ▸ hVc.trans hF₂.isCovered
  have hes (x : M) : x ∈ e.source := he.ge trivial
  have hjs {s : ℝ} {y : Y} (hy : ∀ b s, u b (0, s) ≠ y) : (s, y) ∈ j.source :=
    h.isCobordism.source_left.ge hy
  have hF₀ (x : M) : F₄.IsCoveredAt F₀.toMetricBundle e V x := heV.isCoveredAt hep (hes x)
  -- the early end
  obtain ⟨h3, h4⟩ := h.isPair.eqOn_end (hF :) h.agreesAlong_incoming hi hF₀
    (τ := fun s => s + -b') (contDiff_id.add contDiff_const) (fun s => by
      rw [deriv_add_const, deriv_id'']
      exact one_pos) (ε := -b) isOpen_Iio (J := Iio (-1))
    (fun s (hs : s < -1) y => h.source_incoming.ge ⟨by
      show s + -b < 0
      linarith, trivial⟩)
    (fun s (hs : s < -1) y => hZ.source_left.ge fun h4 => by
      have h5 := neg_le_of_abs_le h4.1
      linarith [show -1 ≤ s + -b' from h5]) fun s (hs : s < -1) y hy => by
      have h4 : a (s + -b, y) = j (s + -b - 1, y) := h.incoming_apply (by linarith) hy
      rw [h4, hej _ (hjs hy), hVj _ (hjs hy), hτ0 _ (show s + -b - 1 ≤ -1 by linarith)]
      exact ⟨congrArg (fun s => i (s, y)) (by ring), rfl⟩
  -- the late end
  have hτ' (s : ℝ) (hs : 1 < s) : τ (s + (b + 1)) = -(1 + s)⁻¹ := by
    rw [hτ1 _ (by linarith)]
    ring_nf
  have hinv (s : ℝ) (hs : 1 < s) : |-(1 + s)⁻¹| < 1 := by
    rw [abs_neg, abs_inv]
    exact inv_lt_one_of_one_lt₀ (by rw [abs_of_pos] <;> linarith)
  obtain ⟨h5, h6⟩ := h.isPair'.eqOn_end (hF' :) h.agreesAlong_outgoing hca hF₀
    (τ := fun s => τ (s + (b + 1))) (hτ.contDiff.comp (contDiff_id.add contDiff_const))
    (fun s => by
      rw [deriv_comp_add_const]
      exact hτ.deriv_pos _) (ε := b) isOpen_Ioi (J := Ioi 1)
    (fun s (hs : 1 < s) y => h.source_outgoing.ge ⟨by
      show 0 < s + b
      linarith, trivial⟩)
    (fun s (hs : 1 < s) y => hcs.ge ⟨abs_lt.1 (by
      rw [hτ' s hs]
      exact hinv s hs), trivial⟩) fun s (hs : 1 < s) y hy => by
      obtain ⟨y, rfl⟩ := Ψ.surjective y
      have hy' (o : Bool) (x : S) : u o (0, x) ≠ y := fun hx =>
        hy o x ((h.apply_of_nonpos o 0 x le_rfl).symm.trans (congrArg Ψ hx))
      have h5 : d (s + b, Ψ y) = j (s + b + 1, y) := h.outgoing_apply (by linarith) hy'
      rw [h5, hej _ (hjs hy'), hVj _ (hjs hy'), hrr y hy', add_assoc, hτ' s hs,
        hci _ _ (hinv s hs) hy']
      exact ⟨rfl, rfl⟩
  refine ⟨e, V, he, het, hep, hV, heV, fun s hs y => h3 s hs y, fun s hs y => ?_, h4, h6⟩
  rw [h5 s hs y, hτ' s hs]

/-- **The late half of a join** is the standard cobordism back. -/
theorem exists_lateHalf {m' : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {j : OpenPartialHomeomorph (ℝ × Y') M} {a : OpenPartialHomeomorph (ℝ × Y') M}
    {d : OpenPartialHomeomorph (ℝ × Y) M}
    (h : IsStandardCobordism G F' F F₄ v u Ψ.symm m' j k a d)
    (hF : F₁.IsCovered F.toMetricBundle (.refl Y) r)
    (hr : ∀ y p q, r' y (p * q) = r' y p * r' y q)
    (hF' : F₁'.IsCovered F'.toMetricBundle (.refl Y') r')
    (hm : ∀ b, EqOnRegular (𝓘(ℝ, ℝ).prod I') (fun p => r' (v b p)) (m' b) {p | p.1 ≠ 0})
    (hrr : ∀ y, (∀ b s, u b (0, s) ≠ y) → r' (Ψ y) = r y) (hΨ : IsCrossing G F₁ F₁' u v Ψ)
    (hZ : IsJoin u i ρ t) (hi : F₁.cylinder.AgreesAlong F₀.toMetricBundle i)
    (hρ : G.cylinder.cylinder.AgreesAlong F₀.toMetricBundle ρ) (hcs : c.source = Ioo (-1) 1 ×ˢ univ)
    (hca : F₁'.cylinder.AgreesAlong F₀.toMetricBundle c)
    (hci : ∀ s y, |s| < 1 → (∀ b s, u b (0, s) ≠ y) → c (s, Ψ y) = i (s, y)) {b b' : ℝ}
    (hb : 0 ≤ b) (hb' : b + 2 ≤ b') :
    ∃ (e : OpenPartialHomeomorph M Z) (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), e.source = univ ∧
      e.target = {z | 0 < t z} ∧ TM.IsPositive TZ e ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
      F₄.IsCovered F₀.toMetricBundle e V ∧
      (∀ s < -1, ∀ y, e (a (s - b, y)) = c ((1 - s)⁻¹, y)) ∧
      (∀ s > 1, ∀ y, e (d (s + b, y)) = i (s + b', y)) ∧
      EqOnRegular (𝓘(ℝ, ℝ).prod I) (fun p : ℝ × Y' => V (a (p.1 - b, p.2))) (fun p => (r' p.2).symm)
        {p | p.1 < -1} ∧
      EqOnRegular (𝓘(ℝ, ℝ).prod I) (fun p : ℝ × Y => V (d (p.1 + b, p.2))) (fun p => (r p.2).symm)
        {p | 1 < p.1} := by
  obtain ⟨τ, hτ, hτ0, hτ1⟩ := exists_isClock_of_one_le (γ := b' - b - 1) (r := b + 2) (by linarith)
    (by linarith)
  obtain ⟨e, T₄, F₂, he, het, hej, hT, hF₂, h1, h2⟩ := hZ.exists_bundle_late hi hρ hΨ
    h.isCobordism h.agreesAlong.isPositive h.isPositive_glued hτ
  obtain ⟨V, hV, hVc, hVj⟩ := h.exists_isCovered_of_parts hr hF' hm h1 h2
  have hep : TM.IsPositive TZ e :=
    OpenPartialHomeomorph.refl_trans e ▸ hT.isPositive.symm.trans hF₂.isPositive
  have heV : F₄.IsCovered F₀.toMetricBundle e V :=
    OpenPartialHomeomorph.refl_trans e ▸ hVc.trans hF₂.isCovered
  have hF₀ (x : M) : F₄.IsCoveredAt F₀.toMetricBundle e V x :=
    heV.isCoveredAt hep (he.ge trivial)
  have hu {y : Y} : (∀ o x, v o (0, x) ≠ Ψ y) ↔ ∀ o x, u o (0, x) ≠ y := by
    simp only [← hΨ.apply_of_nonpos _ _ _ le_rfl, ne_eq, Ψ.injective.eq_iff]
  have hj (s : ℝ) {y : Y} (hy : ∀ o x, u o (0, x) ≠ y) :
      e (j (s, Ψ y)) = i (-τ (-s), y) ∧ V (j (s, Ψ y)) = (r y).symm := by
    have h3 : (s, Ψ y) ∈ j.source := h.isCobordism.source_left.ge (hu.2 hy)
    rw [hej _ h3, Ψ.symm_apply_apply, hVj _ h3, hrr y hy]
    exact ⟨rfl, rfl⟩
  -- the early end
  have hτ' (s : ℝ) (hs : s < -1) : -τ (-(s + -(b + 1))) = (1 - s)⁻¹ := by
    rw [hτ1 _ (by linarith), neg_neg]
    ring_nf
  have hinv (s : ℝ) (hs : s < -1) : |(1 - s)⁻¹| < 1 := by
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ (by rw [abs_of_pos] <;> linarith)
  obtain ⟨h3, h4⟩ := hΨ.isPair'.eqOn_end (hF' :) h.agreesAlong_incoming hca hF₀
    (τ := fun s => -τ (-(s + -(b + 1)))) (hτ.neg.1.comp (contDiff_id.add contDiff_const))
    (fun s => (deriv_comp_add_const (fun s => -τ (-s)) _ s).symm ▸ hτ.neg.2.1 _) (ε := -b)
    isOpen_Iio (J := Iio (-1))
    (fun s (hs : s < -1) y => h.source_incoming.ge ⟨by
      show s + -b < 0
      linarith, trivial⟩)
    (fun s (hs : s < -1) y => hcs.ge ⟨abs_lt.1 (by
      rw [hτ' s hs]
      exact hinv s hs), trivial⟩) fun s (hs : s < -1) y hy => by
      obtain ⟨y, rfl⟩ := Ψ.surjective y
      have hy' := hu.1 hy
      have h4 : a (s + -b, Ψ y) = j (s + -b - 1, Ψ y) := h.incoming_apply (by linarith) hy
      rw [h4, (hj _ hy').1, (hj _ hy').2, hrr y hy', hci _ _ ((hτ' s hs).symm ▸ hinv s hs) hy']
      exact ⟨congrArg (fun s => i (-τ s, y)) (by ring), rfl⟩
  -- the late end
  obtain ⟨h5, h6⟩ := hΨ.isPair.eqOn_end (hF :) h.agreesAlong_outgoing hi hF₀
    (τ := fun s => s + b') (contDiff_id.add contDiff_const) (fun s => by
      rw [deriv_add_const, deriv_id'']
      exact one_pos) (ε := b) isOpen_Ioi (J := Ioi 1)
    (fun s (hs : 1 < s) y => h.source_outgoing.ge ⟨by
      show 0 < s + b
      linarith, trivial⟩)
    (fun s (hs : 1 < s) y => hZ.source_left.ge fun h4 => by
      linarith [show s + b' ≤ 1 from le_of_abs_le h4.1]) fun s (hs : 1 < s) y hy => by
      have h5 := h.outgoing_apply (t := s + b) (by linarith) (hu.2 hy)
      rw [Ψ.symm_apply_apply] at h5
      rw [h5, (hj _ hy).1, (hj _ hy).2, hτ0 _ (by linarith)]
      exact ⟨congrArg (fun s => i (s, y)) (by ring), rfl⟩
  refine ⟨e, V, he, het, hep, hV, heV, fun s hs y => ?_, fun s hs y => h5 s hs y, h4, h6⟩
  exact (h3 s hs y).trans (congrArg (fun s => c (s, y)) (hτ' s hs))

end IsStandardCobordism

end FurtherProofs.Orbifold.Join
