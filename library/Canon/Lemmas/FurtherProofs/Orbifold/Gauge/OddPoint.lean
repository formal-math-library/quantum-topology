/-
Bundles of quaternion algebras near a curve about which their lifts turn.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitFrame
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.UnitSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FlatCurve

/-!
# Bundles near a curve about which their lifts turn

Two bundles of quaternion algebras have lifts to the unit quaternions off a flat curve, and no lift
extends over the curve.  Near each point of the curve there is an isomorphism of the bundles which
lifts to the unit quaternions off the curve.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_signs_of_isOddAt`: the ratio of two frames.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConjugation_of_isOddAt`: the isomorphism.
-/

open scoped Quaternion
open Set Filter Topology
open FurtherProofs.Orbifold.Official (IsFlatAt)

namespace FurtherProofs.Orbifold

/-- Coordinates near a flat curve. -/
theorem Official.IsFlatAt.exists_isOpenEmbedding {M : Type*} [TopologicalSpace M] {w : Set M}
    {m : M} (h : IsFlatAt w m) (hm : m ∈ w) {N : Set M} (hN : N ∈ 𝓝 m) :
    ∃ (k : ℕ) (b : ℂ × EuclideanSpace ℝ (Fin k) → M), IsOpenEmbedding b ∧ b 0 = m ∧ range b ⊆ N ∧
      ∀ z, b z ∈ w ↔ z.1 = 0 := by
  obtain ⟨k, φ, hφ, hw⟩ := h
  have h0 : (φ m).1 = 0 := (hw m hφ).1 hm
  obtain ⟨ε, hε, hB⟩ := Metric.mem_nhds_iff.1 (inter_mem (φ.open_target.mem_nhds (φ.map_source hφ))
    (φ.symm.continuousAt (φ.map_source hφ) (by simpa [φ.left_inv hφ] using hN)))
  let c := (OpenPartialHomeomorph.univBall (0 : ℂ) ε).prod
    (OpenPartialHomeomorph.univBall (φ m).2 ε)
  have hcs : c.source = univ := by simp [c]
  have hc (z : ℂ × EuclideanSpace ℝ (Fin k)) : c z ∈ Metric.ball (φ m) ε := by
    have h1 := c.map_source (hcs ▸ mem_univ z)
    rwa [OpenPartialHomeomorph.prod_target, OpenPartialHomeomorph.univBall_target _ hε,
      OpenPartialHomeomorph.univBall_target _ hε, ball_prod_same, ← h0] at h1
  have hb : (c.trans φ.symm).source = univ :=
    eq_univ_of_forall fun z => ⟨hcs.ge (mem_univ z), (hB (hc z)).1⟩
  refine ⟨k, c.trans φ.symm, (c.trans φ.symm).isOpenEmbedding hb, ?_, ?_, fun z => ?_⟩
  · have h1 : c 0 = φ m := Prod.ext ((OpenPartialHomeomorph.univBall_apply_zero _ _).trans h0.symm)
      (OpenPartialHomeomorph.univBall_apply_zero _ _)
    exact (congrArg φ.symm h1).trans (φ.left_inv hφ)
  · rintro _ ⟨z, rfl⟩
    exact (hB (hc z)).2
  · have h1 : φ (φ.symm (c z)) = c z := φ.right_inv (hB (hc z)).1
    refine (hw _ (φ.map_target (hB (hc z)).1)).trans ?_
    rw [h1]
    have h2 := OpenPartialHomeomorph.univBall_apply_zero (0 : ℂ) ε
    have h3 := OpenPartialHomeomorph.univBall_source (0 : ℂ) ε
    exact ⟨fun h => (OpenPartialHomeomorph.univBall (0 : ℂ) ε).injOn (h3 ▸ mem_univ _)
      (h3 ▸ mem_univ _) (Eq.trans h h2.symm), fun h => (congrArg _ h).trans h2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X X'} {x : X}

/-- **Frames near a flat curve.**  Constants are smooth sections of the first bundle off the curve
`w`.  The ratio of frames of the two bundles is continuous there with respect to the lifts, if its
signs are changed. -/
theorem QuaternionBundle.exists_signs_of_isOddAt (hx : x ∈ j.source) {w : Set X} (hxw : x ∈ w)
    (hw : IsFlatAt w x) (hF : ∀ᶠ y in 𝓝 x, y ∉ w → ∀ q, F.IsSmoothAt (fun _ => q) y)
    (ho : F.IsOddAt (fun _ : Unit => wᶜ) (fun _ _ => 1) x) {κ : Type*} {V' : Set X'}
    {O : κ → Set X'} {p : κ → X' → ℍ[ℝ]} (hF' : F'.IsUnitLift V' O p)
    (hV' : ∀ᶠ y in 𝓝 x, j y ∈ V' ↔ y ∉ w) (ho' : F'.IsOddAt O p (j x)) {O₁ : Set X} {O₂ : Set X'}
    {e : X → ℍ[ℝ]} {e' : X' → ℍ[ℝ]} (he : F.IsUnitFrame O₁ e) (he' : F'.IsUnitFrame O₂ e')
    (hO₁ : O₁ ∈ 𝓝 x) (hO₂ : O₂ ∈ 𝓝 (j x)) :
    ∃ (N : Set X) (g : X → ℍ[ℝ]), IsOpen N ∧ x ∈ N ∧
      (∀ y, g y = e' (j y) * (e y)⁻¹ ∨ g y = -(e' (j y) * (e y)⁻¹)) ∧
        ∀ k, ContinuousOn (fun y => (p k (j y))⁻¹ * g y) {y ∈ N | y ∉ w ∧ j y ∈ O k} := by
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ O₁ ∧ y ∈ j.source ∧ j y ∈ O₂ ∧ (j y ∈ V' ↔ y ∉ w) ∧
      (y ∉ w → ∀ q, F.IsSmoothAt (fun _ => q) y) := by
    filter_upwards [hO₁, j.open_source.mem_nhds hx, (j.continuousAt hx).eventually hO₂, hV', hF]
      with y h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨m, b, hb, hb0, hbN, hbw⟩ := hw.exists_isOpenEmbedding hxw h1
  have hN (z) := hbN (mem_range_self z)
  have hbo : IsOpen (b '' {z | z.1 ≠ 0}) := hb.isOpenMap _
    (isOpen_compl_singleton.preimage continuous_fst)
  -- the frame of the first bundle changes its sign
  obtain ⟨s, hs, hsc, hsτ⟩ := exists_antiperiodic hb (κ := Unit) (O := fun _ => b '' {z | z.1 ≠ 0})
    (p := fun _ _ => 1) (e := e) (fun _ => hbo) (fun z => by simp [hb.injective.eq_iff]) (by simp)
    (fun _ _ => continuousOn_const) he.1 (fun _ y hy => IsUnitFrame.continuousAt_conj
      (O := b '' {z | z.1 ≠ 0}) ⟨by simp, by
        rintro _ ⟨z, hz, rfl⟩ q
        simpa using (hN z).2.2.2.2 ((hbw z).not.2 hz) q⟩ he ⟨hy.1, by
          obtain ⟨z, rfl⟩ := hy.2
          exact (hN z).1⟩) fun s hs => by
      obtain ⟨k, hk⟩ := ho (range b) hb.isOpen_range (hb0 ▸ mem_range_self 0) s (he.of_eq_or_eq_neg
        (by rintro _ ⟨z, rfl⟩; exact (hN z).1) hs)
      refine ⟨k, mt (fun h => h.mono ?_) hk⟩
      rintro _ ⟨hy, z, rfl⟩
      exact ⟨⟨z, (hbw z).not.1 hy, rfl⟩, mem_range_self z⟩
  -- so does the frame of the second one
  have hb' : IsOpenEmbedding (j ∘ b) :=
    ((hb.toOpenPartialHomeomorph b).trans j).isOpenEmbedding
      (eq_univ_of_forall fun z => ⟨mem_univ z, (hN z).2.1⟩)
  have hO (z) : (∃ k, (j ∘ b) z ∈ O k) ↔ z.1 ≠ 0 := by
    rw [← mem_iUnion, hF'.iUnion_eq]
    exact (hN z).2.2.2.1.trans (hbw z).not
  obtain ⟨s', hs', hsc', hsτ'⟩ := exists_antiperiodic hb' (O := O) (p := p) (e := e') hF'.isOpen
    hO (fun k => (hF'.isUnitFrame k).1) hF'.continuousOn he'.1
    (fun k y hy => (hF'.isUnitFrame k).continuousAt_conj he' ⟨hy.1, by
      obtain ⟨z, rfl⟩ := hy.2
      exact (hN z).2.2.1⟩) fun s hs => by
      exact ho' (range (j ∘ b)) hb'.isOpen_range ⟨0, congrArg j hb0⟩ s (he'.of_eq_or_eq_neg
        (by rintro _ ⟨z, rfl⟩; exact (hN z).2.2.1) hs)
  -- so their ratio does not change
  have hG := factorsThrough_polar hb (f := fun z => s' z * (s z)⁻¹) fun z => by
    simp only [hsτ, hsτ', inv_neg, neg_mul_neg]
  refine ⟨range b, Function.extend (fun z => b (Complex.exp z.1, z.2)) (fun z => s' z * (s z)⁻¹)
    fun y => e' (j y) * (e y)⁻¹, hb.isOpen_range, ⟨0, hb0⟩, fun y => ?_, fun k y hy => ?_⟩
  · by_cases hy : ∃ z : ℂ × EuclideanSpace ℝ (Fin m), b (Complex.exp z.1, z.2) = y
    · obtain ⟨z, rfl⟩ := hy
      rw [hG.extend_apply _ z]
      rcases hs z with h | h <;> rcases hs' z with h' | h' <;> simp [h, h', inv_neg]
    · exact .inl (Function.extend_apply' _ _ _ hy)
  · obtain ⟨⟨z, rfl⟩, hzw, hzO⟩ := hy
    have hz : b (Complex.exp (Complex.log z.1), z.2) = b z := by
      rw [Complex.exp_log ((hbw z).not.1 hzw)]
    rw [← hz] at hzO ⊢
    refine (continuousAt_polar hb (z := (Complex.log z.1, z.2)) ?_).continuousWithinAt
    have h2 := hsc () (Complex.log z.1, z.2) ⟨_, Complex.exp_ne_zero _, rfl⟩
    simp only [inv_one, one_mul] at h2
    refine ((hsc' k (Complex.log z.1, z.2) hzO).mul (h2.inv₀ ?_)).congr (.of_forall fun z =>
      (mul_assoc _ _ _).trans (congrArg (_ * ·) (hG.extend_apply _ z).symm))
    have h3 := norm_ne_zero_iff.1 ((he.1 (b (Complex.exp (Complex.log z.1), z.2))).trans_ne
      one_ne_zero)
    rcases hs (Complex.log z.1, z.2) with h | h <;> simpa [h] using h3

/-- **Isomorphisms near a flat curve.**  Constants are smooth sections of the first bundle off the
curve `w`. -/
theorem QuaternionBundle.exists_isConjugation_of_isOddAt [I.Boundaryless] [I'.Boundaryless]
    (hx : x ∈ j.source) (hj : ∃ e, OrbifoldSpace.IsLift (I := I') (I' := I) j x e)
    (hr : x ∉ singularSet I X) {w : Set X} (hxw : x ∈ w) (hw : IsFlatAt w x)
    (hF : ∀ᶠ y in 𝓝 x, y ∉ w → ∀ q, F.IsSmoothAt (fun _ => q) y)
    (ho : F.IsOddAt (fun _ : Unit => wᶜ) (fun _ _ => 1) x) {κ : Type*} {V' : Set X'}
    {O : κ → Set X'} {p : κ → X' → ℍ[ℝ]} (hF' : F'.IsUnitLift V' O p)
    (hV' : ∀ᶠ y in 𝓝 x, j y ∈ V' ↔ y ∉ w) (ho' : F'.IsOddAt O p (j x)) :
    ∃ (A : Set X) (hA : IsOpen A) (g : X → ℍ[ℝ]), x ∈ A ∧
      F.IsConjugation F' (j.restrOpen A hA) wᶜ g ∧
        ∀ k, ContinuousOn (fun y => (p k (j y))⁻¹ * g y) {y ∈ A | y ∉ w ∧ j y ∈ O k} := by
  have hr' : j x ∉ singularSet I' X' := by
    obtain ⟨d, hd⟩ := hj
    exact mt hd.mem_singularSet_iff.1 hr
  obtain ⟨O₁, e, hO₁, hx₁, he⟩ := F.exists_isUnitFrame hr
  obtain ⟨O₂, e', hO₂, hx₂, he'⟩ := F'.exists_isUnitFrame hr'
  obtain ⟨N, g, hN, hxN, hg, hgc⟩ := exists_signs_of_isOddAt hx hxw hw hF ho hF' hV' ho' he he'
    (hO₁.mem_nhds hx₁) (hO₂.mem_nhds hx₂)
  obtain ⟨A, hA, hxA, hc, U, hU, hm, hUe⟩ := he.exists_isConjugation hx hj he' (hO₁.mem_nhds hx₁)
    (hO₂.mem_nhds hx₂) wᶜ
  refine ⟨A ∩ N, hA.inter hN, g, ⟨hxA, hxN⟩, ⟨fun y => ?_, U, ?_, hm, fun y hy q => ?_⟩,
    fun k => (hgc k).mono fun y hy => ⟨hy.1.2, hy.2⟩⟩
  · rcases hg y with h | h <;> simpa [h] using hc y
  · exact .of_forall fun y hy => ⟨U, .rfl, j.restrOpen A hA, ⟨hy.1, hy.2.1⟩, .rfl, hU⟩
  · rw [hUe y ⟨⟨hy.1.1, hy.1.2.1⟩, hy.2⟩]
    rcases hg y with h | h <;> simp [h, inv_neg]

end FurtherProofs.Orbifold
