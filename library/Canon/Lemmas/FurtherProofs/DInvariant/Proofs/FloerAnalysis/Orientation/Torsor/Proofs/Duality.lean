import Canon.Lemmas.FloerAnalysis.Diag.Proofs.PeriodicExtension
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.DualityLift
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Orientation.Torsor.Proofs.DualityCutting
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinAdmissible.DualLift

/-!
# Periodic domains and maps to the circle

On a diagram with one basepoint each family of circles bounds a system of discs off which every
map to the circle has a real lift.  So a map is dual to a domain as soon as on the surface it has
lifts off the two families with the domain as their difference.  It follows that every map is
dual to a periodic domain, unique up to a constant, that every periodic domain has a dual map,
and that products of maps go with sums of domains.  This is the correspondence of periodic
domains with `H¹(Y; ℤ)` of Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Proposition 2.15.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Orientation.isDual_of_surface_lifts`: duality is seen on
  the surface.
* `FurtherProofs.DInvariant.FloerAnalysis.Orientation.exists_isDual_of_isPeriodicDomain`: every
  periodic domain has a dual map.
* `FurtherProofs.DInvariant.FloerAnalysis.Orientation.exists_isPeriodicDomain_isDual`: every map
  is dual to a periodic domain.
* `FurtherProofs.DInvariant.FloerAnalysis.Orientation.isDual_mul`,
  `FurtherProofs.DInvariant.FloerAnalysis.Orientation.isDual_add_const`,
  `FurtherProofs.DInvariant.FloerAnalysis.Orientation.isDual_congr`,
  `FurtherProofs.DInvariant.FloerAnalysis.Orientation.exists_eq_add_of_isDual`: sums and
  uniqueness. -/

open Set Function Topology Metric Manifold

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Orientation

open _root_.FloerAnalysis _root_.FloerAnalysis.Orientation

open _root_.HeegaardFloer _root_.HeegaardFloer.HasChernPairing Manifold3

/-- Domains with one dual map stay so when a constant is added. -/
theorem isDual_add_const {M : Type} [TopologicalSpace M] {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {φ : M → ℤ} {θ : M → ℂ} (h : IsDual H₁ H₂ α β φ θ) (n : ℤ) :
    IsDual H₁ H₂ α β (fun y => φ y + n) θ := by
  obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, e₁, e₂, hd⟩ := h
  refine ⟨F₁, F₂, fun y => f₁ y + n, f₂, hF₁, hF₂, hc₁.add continuousOn_const, hc₂,
    fun y hy => ?_, e₂, fun y hy => by push_cast; linarith [hd y hy]⟩
  rw [e₁ y hy, mul_add, Circle.exp_add,
    show Circle.exp (2 * π * n) = 1 from Circle.exp_eq_one.2 ⟨n, by ring⟩, mul_one]

/-- A dual map sees a domain only on the surface off the circles. -/
theorem isDual_congr {M : Type} [TopologicalSpace M] {g : ℕ} {H₁ H₂ : Set M}
    {α β : Fin g → Circle → M} {φ ψ : M → ℤ} {θ : M → ℂ} (h : IsDual H₁ H₂ α β φ θ)
    (he : ∀ y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), ψ y = φ y) :
    IsDual H₁ H₂ α β ψ θ := by
  obtain ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, e₁, e₂, hd⟩ := h
  exact ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, e₁, e₂, fun y hy => by rw [he y hy]; exact hd y hy⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + 1 - 1) → Circle → M} {w : Fin 1 → M}

omit [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- Both families of circles leave the surface preconnected. -/
private theorem isPreconnected_off (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) :
    IsPreconnected ((H₁ ∩ H₂) \ circleSet α) ∧ IsPreconnected ((H₁ ∩ H₂) \ circleSet β) :=
  ⟨h.isHeegaardDiagram.lower_connected.isPreconnected,
    h.isHeegaardDiagram.upper_connected.isPreconnected⟩

/-- **Disc systems off which every map to the circle has a lift.** -/
theorem exists_discSystems (o : Manifold.Orientation (𝓡 3) M)
    (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) :
    ∃ F₁ F₂ : Fin (g + 1 - 1) → closedBall (0 : ℂ) 1 → M,
      IsDiscSystem H₁ H₂ α F₁ ∧ IsDiscSystem H₂ H₁ β F₂ ∧
      ∀ θ : C(M, Circle), ∃ f₁ f₂ : M → ℝ,
        ContinuousOn f₁ (H₁ \ ⋃ i, range (F₁ i)) ∧ ContinuousOn f₂ (H₂ \ ⋃ i, range (F₂ i)) ∧
        (∀ y ∈ H₁ \ ⋃ i, range (F₁ i), θ y = Circle.exp (2 * π * f₁ y)) ∧
        ∀ y ∈ H₂ \ ⋃ i, range (F₂ i), θ y = Circle.exp (2 * π * f₂ y) := by
  obtain ⟨⟨P⟩, ⟨Q⟩⟩ := exists_cuttingMaps o h.isHeegaardDiagram h.transverse (h.basepoint_mem 0)
  obtain ⟨F₁, hF₁, l₁⟩ := exists_isDiscSystem_lift (H' := H₂) P rfl h.lower_isEmbedding
  obtain ⟨F₂, hF₂, l₂⟩ := exists_isDiscSystem_lift (H' := H₁) Q (inter_comm _ _) h.upper_isEmbedding
  refine ⟨F₁, F₂, hF₁, hF₂, fun θ => ?_⟩
  obtain ⟨f₁, hc₁, e₁⟩ := l₁ θ
  obtain ⟨f₂, hc₂, e₂⟩ := l₂ θ
  exact ⟨f₁, f₂, hc₁, hc₂, e₁, e₂⟩

/-- **Duality is seen on the surface**: a map with lifts there off the lower and off the upper
circles whose difference is the domain is dual to the domain. -/
theorem isDual_of_surface_lifts (o : Manifold.Orientation (𝓡 3) M)
    (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) (θ : C(M, Circle)) {φ : M → ℤ}
    {f₁ f₂ : M → ℝ} (hf₁ : ContinuousOn f₁ ((H₁ ∩ H₂) \ circleSet α))
    (hf₂ : ContinuousOn f₂ ((H₁ ∩ H₂) \ circleSet β))
    (e₁ : ∀ y ∈ (H₁ ∩ H₂) \ circleSet α, θ y = Circle.exp (2 * π * f₁ y))
    (e₂ : ∀ y ∈ (H₁ ∩ H₂) \ circleSet β, θ y = Circle.exp (2 * π * f₂ y))
    (hφ : ∀ y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), f₁ y - f₂ y = φ y) :
    IsDual H₁ H₂ α β φ fun y => (θ y : ℂ) := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hl⟩ := exists_discSystems o h
  obtain ⟨p₁, p₂, hc₁, hc₂, q₁, q₂⟩ := hl θ
  have hA : (H₁ ∩ H₂) \ circleSet α ⊆ H₁ \ ⋃ i, range (F₁ i) := fun q hq =>
    ⟨hq.1.1, SpinAdmissible.notMem_range_of_isDiscSystem hF₁ hq.1.2 hq.2⟩
  have hB : (H₁ ∩ H₂) \ circleSet β ⊆ H₂ \ ⋃ i, range (F₂ i) := fun q hq =>
    ⟨hq.1.2, SpinAdmissible.notMem_range_of_isDiscSystem hF₂ hq.1.1 hq.2⟩
  obtain ⟨a, ha, hae⟩ := Bruschlinsky.exists_sub_eq_of_isPreconnected (isPreconnected_off h).1
    (F := fun y => 2 * π * p₁ y) (G := fun y => 2 * π * f₁ y)
    (continuousOn_const.mul (hc₁.mono hA)) (continuousOn_const.mul hf₁)
    fun y hy => by rw [← q₁ y (hA hy), ← e₁ y hy]
  obtain ⟨c, hc, hce⟩ := Bruschlinsky.exists_sub_eq_of_isPreconnected (isPreconnected_off h).2
    (F := fun y => 2 * π * p₂ y) (G := fun y => 2 * π * f₂ y)
    (continuousOn_const.mul (hc₂.mono hB)) (continuousOn_const.mul hf₂)
    fun y hy => by rw [← q₂ y (hB hy), ← e₂ y hy]
  refine ⟨F₁, F₂, fun y => p₁ y - a / (2 * π), fun y => p₂ y - c / (2 * π), hF₁, hF₂,
    hc₁.sub continuousOn_const, hc₂.sub continuousOn_const, fun y hy => ?_, fun y hy => ?_,
    fun y hy => ?_⟩
  · refine congrArg (fun z : Circle => (z : ℂ)) ?_
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), Circle.exp_sub, ha, div_one,
      q₁ y hy]
  · refine congrArg (fun z : Circle => (z : ℂ)) ?_
    rw [mul_sub, mul_div_cancel₀ _ (by positivity : (2 : ℝ) * π ≠ 0), Circle.exp_sub, hc, div_one,
      q₂ y hy]
  · have h1 := hae y ⟨hy.1, fun h' => hy.2 (Or.inl h')⟩
    have h2 := hce y ⟨hy.1, fun h' => hy.2 (Or.inr h')⟩
    rw [← hφ y hy, ← h1, ← h2]
    field_simp
    ring

/-- **Every periodic domain has a dual map.** -/
theorem exists_isDual_of_isPeriodicDomain (o : Manifold.Orientation (𝓡 3) M)
    (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) {b : Set M} {φ : M → ℤ}
    (hφ : IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) b φ) :
    ∃ θ : C(M, Circle), IsDual H₁ H₂ α β φ fun y => (θ y : ℂ) := by
  obtain ⟨⟨P⟩, ⟨Q⟩⟩ := exists_cuttingMaps o h.isHeegaardDiagram h.transverse (h.basepoint_mem 0)
  obtain ⟨N, Θ, θ, F, G, hN, hΘ, hF, hG, hθF, hθG, hFG⟩ := Diag.exists_pow_extends_manifold h hφ
  obtain ⟨η₁, hη₁⟩ := exists_root_extends P (isPreconnected_off h).1 hN Θ θ hΘ hF hθF
  obtain ⟨η₂, hη₂⟩ := exists_root_extends Q (isPreconnected_off h).2 hN Θ θ hΘ hG hθG
  have hsp := h.isHeegaardSplitting
  obtain ⟨η, hηA, -⟩ := Bruschlinsky.exists_continuousMap_union hsp.isClosed_fst hsp.isClosed_snd
    η₁ η₂ fun x h₁ h₂ => (hη₁ ⟨x, h₁, h₂⟩).trans (hη₂ ⟨x, h₁, h₂⟩).symm
  have hmem : ∀ x, x ∈ H₁ ∪ H₂ := fun x => hsp.union_eq_univ ▸ mem_univ x
  let η' : C(M, Circle) := η.comp ⟨fun x => ⟨x, hmem x⟩, continuous_id.subtype_mk _⟩
  have hval : ∀ x : ↥(H₁ ∩ H₂), η' x = θ x := fun x => by
    show η ⟨(x : M), _⟩ = _
    rw [show (⟨(x : M), hmem x⟩ : ↥(H₁ ∪ H₂)) =
        inclusion subset_union_left (⟨x, x.2.1⟩ : ↥H₁) from rfl, hηA]
    exact hη₁ x
  obtain ⟨f₁, hf₁, hfF⟩ := Bruschlinsky.exists_continuousOn_eq (S := (H₁ ∩ H₂) \ circleSet α)
    ⟨fun y => F ⟨y, y.2.1⟩, hF.comp_continuous (continuous_subtype_val.subtype_mk _) fun y => y.2.2⟩
  obtain ⟨f₂, hf₂, hfG⟩ := Bruschlinsky.exists_continuousOn_eq (S := (H₁ ∩ H₂) \ circleSet β)
    ⟨fun y => G ⟨y, y.2.1⟩, hG.comp_continuous (continuous_subtype_val.subtype_mk _) fun y => y.2.2⟩
  refine ⟨η', isDual_of_surface_lifts o h η' hf₁ hf₂ (fun y hy => ?_) (fun y hy => ?_)
    fun y hy => ?_⟩
  · rw [hfF y hy]
    exact (hval ⟨y, hy.1⟩).trans (hθF _ hy.2)
  · rw [hfG y hy]
    exact (hval ⟨y, hy.1⟩).trans (hθG _ hy.2)
  · rw [hfF y ⟨hy.1, fun h' => hy.2 (Or.inl h')⟩, hfG y ⟨hy.1, fun h' => hy.2 (Or.inr h')⟩]
    exact hFG ⟨y, hy.1⟩ hy.2

/-- **Every map to the circle is dual to a periodic domain.** -/
theorem exists_isPeriodicDomain_isDual (o : Manifold.Orientation (𝓡 3) M)
    (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) (θ : C(M, Circle)) :
    ∃ φ : M → ℤ, IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) {w 0} φ ∧
      IsDual H₁ H₂ α β φ fun y => (θ y : ℂ) := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hl⟩ := exists_discSystems o h
  obtain ⟨f₁, f₂, hc₁, hc₂, e₁, e₂⟩ := hl θ
  have hd : IsDual H₁ H₂ α β (fun y => ⌊f₁ y - f₂ y⌋) fun y => (θ y : ℂ) := by
    refine ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, fun y hy => congrArg _ (e₁ y hy),
      fun y hy => congrArg _ (e₂ y hy), fun y hy => ?_⟩
    have hy₁ : y ∈ H₁ \ ⋃ i, range (F₁ i) :=
      ⟨hy.1.1, SpinAdmissible.notMem_range_of_isDiscSystem hF₁ hy.1.2 fun h' => hy.2 (Or.inl h')⟩
    have hy₂ : y ∈ H₂ \ ⋃ i, range (F₂ i) :=
      ⟨hy.1.2, SpinAdmissible.notMem_range_of_isDiscSystem hF₂ hy.1.1 fun h' => hy.2 (Or.inr h')⟩
    obtain ⟨m, hm⟩ := SpinAdmissible.exists_int_of_exp_eq
      (congrArg Subtype.val ((e₁ y hy₁).symm.trans (e₂ y hy₂)))
    simp only [hm, Int.floor_intCast]
  have hd' := isDual_add_const hd (-⌊f₁ (w 0) - f₂ (w 0)⌋)
  refine ⟨_, SpinAdmissible.isPeriodicDomain_of_isDual (continuous_subtype_val.comp θ.continuous)
    (fun x => Circle.norm_coe _) hd' fun y hy => ?_, hd'⟩
  rw [mem_singleton_iff] at hy
  simp [hy]

/-- **Products of maps go with sums of domains**, whatever discs show the dualities. -/
theorem isDual_mul (o : Manifold.Orientation (𝓡 3) M)
    (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) {θ θ' : C(M, Circle)} {φ ψ : M → ℤ}
    (hθ : IsDual H₁ H₂ α β φ fun y => (θ y : ℂ)) (hθ' : IsDual H₁ H₂ α β ψ fun y => (θ' y : ℂ)) :
    IsDual H₁ H₂ α β (fun y => φ y + ψ y) fun y => ((θ * θ') y : ℂ) := by
  obtain ⟨f₁, f₂, hc₁, hc₂, e₁, e₂, ej⟩ := SpinAdmissible.exists_surface_lifts hθ
  obtain ⟨p₁, p₂, hp₁, hp₂, q₁, q₂, qj⟩ := SpinAdmissible.exists_surface_lifts hθ'
  refine isDual_of_surface_lifts o h (θ * θ') (hc₁.add hp₁) (hc₂.add hp₂)
    (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
  · rw [Pi.add_apply, mul_add, Circle.exp_add, ← Circle.ext (e₁ y hy), ← Circle.ext (q₁ y hy)]
    rfl
  · rw [Pi.add_apply, mul_add, Circle.exp_add, ← Circle.ext (e₂ y hy), ← Circle.ext (q₂ y hy)]
    rfl
  · simp only [Pi.add_apply]
    push_cast
    linarith [ej y hy, qj y hy]

omit [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- **Two domains dual to one map differ by a constant** off the circles. -/
theorem exists_eq_add_of_isDual (h : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) {θ : M → ℂ}
    {φ ψ : M → ℤ} (hφ : IsDual H₁ H₂ α β φ θ) (hψ : IsDual H₁ H₂ α β ψ θ) :
    ∃ n : ℤ, ∀ y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), ψ y = φ y + n := by
  obtain ⟨f₁, f₂, hc₁, hc₂, e₁, e₂, ej⟩ := SpinAdmissible.exists_surface_lifts hφ
  obtain ⟨p₁, p₂, hp₁, hp₂, q₁, q₂, qj⟩ := SpinAdmissible.exists_surface_lifts hψ
  have hconst : ∀ {C : Set M} {f p : M → ℝ}, IsPreconnected ((H₁ ∩ H₂) \ C) →
      ContinuousOn f ((H₁ ∩ H₂) \ C) → ContinuousOn p ((H₁ ∩ H₂) \ C) →
      (∀ y ∈ (H₁ ∩ H₂) \ C, θ y = Circle.exp (2 * π * f y)) →
      (∀ y ∈ (H₁ ∩ H₂) \ C, θ y = Circle.exp (2 * π * p y)) →
      ∀ y ∈ (H₁ ∩ H₂) \ C, ∀ z ∈ (H₁ ∩ H₂) \ C, p y - f y = p z - f z := by
    intro C f p hC hf hp he hq y hy z hz
    exact SpinAdmissible.eq_of_isPreconnected_of_intValued (f := fun y => p y - f y) hC
      (hp.sub hf)
      (fun x hx => SpinAdmissible.exists_int_of_exp_eq ((hq x hx).symm.trans (he x hx))) hy hz
  have hw := h.basepoint_mem 0
  refine ⟨ψ (w 0) - φ (w 0), fun y hy => ?_⟩
  have h₁ := hconst (isPreconnected_off h).1 hc₁ hp₁ e₁ q₁ y ⟨hy.1, fun h' => hy.2 (Or.inl h')⟩
    (w 0) ⟨hw.1, fun h' => hw.2 (Or.inl h')⟩
  have h₂ := hconst (isPreconnected_off h).2 hc₂ hp₂ e₂ q₂ y ⟨hy.1, fun h' => hy.2 (Or.inr h')⟩
    (w 0) ⟨hw.1, fun h' => hw.2 (Or.inr h')⟩
  have : ((ψ y : ℝ)) = φ y + ((ψ (w 0) : ℝ) - φ (w 0)) := by
    rw [← qj y hy, ← ej y hy, ← qj _ hw, ← ej _ hw]
    linarith
  exact_mod_cast this

end FurtherProofs.DInvariant.FloerAnalysis.Orientation

end
