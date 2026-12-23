/-
Gauge transformations carry framings of operators over an orbifold along.
-/
import Canon.Lemmas.GaugeAnalysis.InstantonChain.GaugeFraming
import Canon.Lemmas.FurtherProofs.SingularForms.Gauge
import Canon.Lemmas.FurtherProofs.SingularSigns.LineFramings
import Canon.Lemmas.FurtherProofs.SingularSigns.Structures

/-!
# Framings and gauge transformations

A gauge transformation over the complement of a link and an arc acts on the sections over `ℝ × S³`
by conjugation.  It carries the borders of an operator to borders of the conjugate operator.  Over
an orbifold these have the same signs, if the signs of operators over the cylinder correspond.

## Main results

* `FurtherProofs.Orbifold.WeightedSpaces.IsLine.isFraming_of_hasSign`: borders with a sign are
  framings.
* `FurtherProofs.Orbifold.WeightedSpaces.IsLine.isFraming_transport`: **gauge transformations**
  keep framings and their signs.
-/

open scoped Manifold Quaternion BoundedContinuousFunction Topology
open Set SingularInstanton MeasureTheory UniformSpace Filter
open FloerAnalysis.Orientation (Realisation)
open GaugeAnalysis.InstantonChain (classBorder_transport extendOne_of_mem isTestBorder_transport
  isUnitField_extendOne)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm IsMultiple carried carried_symm_carried
  corner_carried isInvertible_carried)

section Transport

variable {X W E G H : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] {α : G ≃L[ℝ] W} {β : H ≃L[ℝ] E} {A : G ≃L[ℝ] G}
  {B : H ≃L[ℝ] H}

variable (α β A B) in
/-- An operator with further unknowns and equations, carried along by automorphisms in other
coordinates. -/
private def conjugated {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (S : W × Y →L[ℝ] E × Z) : W × Y →L[ℝ] E × Z :=
  carried α β (carried A B (carried α.symm β.symm S))

private theorem conjugated_apply {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : W × Y →L[ℝ] E × Z} (x : G) (p : Y) :
    (conjugated α β A B S (α (A x), p)).1 = β (B (β.symm (S (α x, p)).1)) ∧
      (conjugated α β A B S (α (A x), p)).2 = (S (α x, p)).2 := by
  simp [conjugated, carried, Prod.map]

/-- The sign of a border which is carried along by isomorphisms. -/
private theorem hasSign_transport {U₀ T₀ : Submodule ℝ X} {Q₀ : Set (X → ℝ)}
    {R : Realisation U₀ T₀ Q₀ W E} {K K' k k' i : G →L[ℝ] H} {j L L' : W →L[ℝ] E}
    {σ σ' : BorderFunction G H} {b : Border X X} {s : ℤ} {e e' : X → X} {ε : ℝ}
    (h : R.HasSign L (σ.carried α β) b s) (hle : U₀ ≤ T₀)
    (hR : ∀ u : U₀, j (R.emb u) = R.tgt ⟨u, hle u.2⟩) (hR' : Function.Surjective R.emb)
    (he : ∀ y : T₀, ∃ z : T₀, (z : X) = e y ∧ R.tgt z = β (B (β.symm (R.tgt y))))
    (he' : ∀ y, e' (e y) = y) (hj : ∀ x, j (α x) = β (i x)) (hL : ∀ x, L (α x) = β (K x))
    (hL' : ∀ x, L' (α x) = β (K' x)) (hi : ∀ x, i (A x) = B (i x))
    (hk : ∀ x, k' (A x) = B (k x)) (hK : ∀ x, K x = k x - ε • i x)
    (hK' : ∀ x, K' x = k' x - ε • i x) (hσ : IsMultiple 1 {K} σ (σ'.carried A.symm B.symm)) :
    R.HasSign L' (σ'.carried α β) (b.transport e e') s := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨S, hS, hi', rfl⟩ := h
  choose z hz hz' using fun j => he ⟨ψ j, hS.mem j⟩
  have h1 (j) : e (ψ j) ∈ T₀ := hz j ▸ (z j).2
  refine ⟨conjugated α β A B S, ⟨h1, fun x p => ?_, fun u p => ?_⟩,
    isInvertible_carried (isInvertible_carried (isInvertible_carried hi')), ?_⟩
  · obtain ⟨x, rfl⟩ := α.surjective x
    obtain ⟨x, rfl⟩ := A.surjective x
    have h3 (j) : β (B (β.symm (R.tgt ⟨ψ j, hS.mem j⟩))) = R.tgt ⟨e (ψ j), h1 j⟩ :=
      (hz' j).symm.trans (congrArg R.tgt (Subtype.ext (hz j)))
    refine ((conjugated_apply x p).1.trans (congrArg (fun y => β (B (β.symm y)))
      (hS.fst_eq (α x) p))).trans ?_
    rw [hL, hL', hK, hK', hk, hi]
    simp only [map_add, map_sub, map_sum, map_smul, β.symm_apply_apply]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => congrArg (p j • ·) (h3 j))
  · obtain ⟨w, hw⟩ := hR' (α (A.symm (α.symm (R.emb u))))
    obtain ⟨v, hv, hv'⟩ := he ⟨w, hle w.2⟩
    have h2 : R.emb u = α (A (α.symm (R.emb w))) := by simp [hw]
    have h3 : v = ⟨u, hle u.2⟩ := R.tgt_injective <| by
      rw [hv', ← hR, ← hR, h2, hj, hi, ← α.apply_symm_apply (R.emb w), hj, β.symm_apply_apply,
        α.symm_apply_apply]
    have h4 : (w : X) = e' u := by rw [← he' w, ← hv, h3]
    rw [h2]
    refine (conjugated_apply _ p).2.trans ?_
    rw [α.apply_symm_apply]
    exact (hS.snd_eq w p).trans (congrArg (fun u => Q u + M.mulVec p) h4)
  · refine (congrArg (fun S => σ' S) (carried_symm_carried _)).trans
      ((hσ _ ?_ (isInvertible_carried hi')).trans (one_mul _))
    rw [mem_singleton_iff, corner_carried, hS.corner_eq]
    ext x
    simp [hL]

/-- Borders with a sign are framings. -/
private theorem isFraming_of_realises [CompleteSpace W] [CompleteSpace E] {U₀ T₀ : Submodule ℝ X}
    {Q₀ : Set (X → ℝ)} {R : Realisation U₀ T₀ Q₀ W E} {D : X → X} {L : W →L[ℝ] E}
    {σ : BorderFunction W E} {b : Border X X} {s : ℤ} (hD : R.Realises D L)
    (hQ : ∀ i, (fun u => b.Q u i) ∈ Q₀) (h : R.HasSign L σ b s) : b.IsFraming D U₀ T₀ Q₀ :=
  let ⟨_, hS, hi, _⟩ := h
  hS.isFraming hi hD hQ

end Transport

/-- An operator with a weight. -/
private theorem apply_sub_const {P Y Z : Type*} [NormedRing P] [NormedAlgebra ℝ P]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {l : (ℝ →ᵇ P) → Y →L[ℝ] Z} {v : (ℝ →ᵇ P) → Z →L[ℝ] Z} {j : Y →L[ℝ] Z}
    (hl : ∀ b b', l (b + b') = l b + v b' ∘L j) (hv : ∀ (ε : ℝ) b, v (ε • b) = ε • v b)
    (h1 : v 1 = .id ℝ Z) (c : ℝ →ᵇ P) (ε : ℝ) (y : Y) :
    l (c - .const ℝ (ε • 1)) y = l c y - ε • j y := by
  have h2 := hl (c - .const ℝ (ε • 1)) (.const ℝ (ε • 1))
  have h3 : v (.const ℝ (ε • 1)) = ε • .id ℝ Z := h1 ▸ hv ε 1
  rw [sub_add_cancel, h3] at h2
  simp [h2]

set_option maxSynthPendingDepth 3

variable {N : SliceDatum (𝓡 3)} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : N.Slice → ℍ[ℝ]}

namespace SliceDatum

/-- An operator with a weight. -/
private theorem line_weightedPath (c : ℝ →ᵇ N.ZeroTerm) (ε : ℝ)
    (K : N.bundle.cylinder.imaginaryForms.jets) :
    N.line (c - .const ℝ (ε • .id ℝ _)) K =
      N.line c K - ε • N.bundle.cylinder.imaginaryForms.jetValue K :=
  apply_sub_const line_add valueTerm_smul valueTerm_one c ε K

end SliceDatum

namespace WeightedSpaces

variable {𝒮 : WeightedSpaces N V G} {c c' : ℝ →ᵇ N.ZeroTerm}

/-- Gauge transformations keep the signs of borders for one weight. -/
private theorem hasSign_transport_conj (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r)
    {g : ℍ[ℝ] → ℍ[ℝ]} (hg : IsUnitField g) {u : N.bundle.gaugeGroup}
    (hu : ∀ x, r x ∈ V → u.1 x = g (r x))
    (hc : ∀ K, N.line c' (N.conjugateJets u⁻¹ K) = N.conjugateLp u⁻¹ (N.line c K)) {ε : ℝ}
    {σ σ' : BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}
    (hσ : IsMultiple 1 {N.line (c - .const ℝ (ε • .id ℝ _))} σ
      (σ'.carried (N.conjugateJets u⁻¹).symm (N.conjugateLp u⁻¹).symm))
    {b : Border SectionClass SectionClass} {s : ℤ}
    (hs : (𝒮.realisation ε).HasSign (N.pairLine (c - .const ℝ (ε • .id ℝ _)))
      (σ.carried N.bundle.toPairJets (toPairs N.frame)) b s) :
    (𝒮.realisation ε).HasSign (N.pairLine (c' - .const ℝ (ε • .id ℝ _)))
      (σ'.carried N.bundle.toPairJets (toPairs N.frame)) (b.transport hg.conj hg.inv.conj) s :=
  hasSign_transport hs (𝒮.areWeightedPaths ε).le (𝒮.areWeightedPaths ε).jetValue_emb
    (𝒮.areWeightedPaths ε).surjective_emb (h𝒮.exists_gaugeConj h hu)
    (fun y => (hg.conj_inv_conj y).1) QuaternionBundle.jetValue_toPairJets
    (fun K => (toPairs_line_eq _ K).symm) (fun K => (toPairs_line_eq _ K).symm)
    (SliceDatum.jetValue_conjugateJets u⁻¹) hc (SliceDatum.line_weightedPath c ε)
    (SliceDatum.line_weightedPath c' ε) hσ

variable {D : PairPath → PairPath} {σ σ' : N.WeightSigns} {b : Border PairPath PairPath} {s : ℤ}

/-- Borders which have a sign are framings. -/
theorem IsLine.isFraming_of_hasSign (hD : 𝒮.IsLine D c) (hb : (cylinderData V G).IsTestBorder b)
    (hs : 𝒮.HasSign c σ b s) : (cylinderData V G).IsFraming D b := by
  refine ⟨hb, ?_⟩
  filter_upwards [hs] with ε hs
  rw [hD.domain_eq, ← 𝒮.coe_values]
  exact isFraming_of_realises (hD.realises ε) (𝒮.isCompactBorder hb).form_mem hs

/-- **Gauge transformations** carry framings along, and keep their signs. -/
theorem IsLine.isFraming_transport (h𝒮 : 𝒮.IsReadBy R r) (h : IsSphere V G A₀ R N.bundle r)
    (hD : 𝒮.IsLine D c') {g : ℍ[ℝ] → ℍ[ℝ]} (hg : g ∈ gaugeGroup V) {u : N.bundle.gaugeGroup}
    (hu : ∀ x, r x ∈ V → u.1 x = g (r x))
    (hc : ∀ K, N.line c' (N.conjugateJets u⁻¹ K) = N.conjugateLp u⁻¹ (N.line c K))
    (hσ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsMultiple 1 {N.line (c - .const ℝ (ε • .id ℝ _))} (σ ε)
      ((σ' ε).carried (N.conjugateJets u⁻¹).symm (N.conjugateLp u⁻¹).symm))
    (hb : (cylinderData V G).IsTestBorder b) (hs : 𝒮.HasSign c σ b s) :
    (cylinderData V G).IsFraming D (b.transport (gaugeConj g) (gaugeConj g⁻¹)) ∧
      𝒮.HasSign c' σ' (b.transport (gaugeConj g) (gaugeConj g⁻¹)) s := by
  have hU := h.isReading.isOpen
  have h1 : 𝒮.HasSign c' σ' (b.transport (gaugeConj g) (gaugeConj g⁻¹)) s := by
    filter_upwards [hs, hσ] with ε hs hσ
    rw [classBorder_transport hU h.eq_inter_sphere hg hb]
    exact hasSign_transport_conj h𝒮 h (isUnitField_extendOne hU h.eq_inter_sphere hg)
      (fun x hx => (hu x hx).trans (extendOne_of_mem hx).symm) hc hσ hs
  exact ⟨hD.isFraming_of_hasSign (isTestBorder_transport hU h.eq_inter_sphere hg hb) h1, h1⟩

end WeightedSpaces

end FurtherProofs.Orbifold
