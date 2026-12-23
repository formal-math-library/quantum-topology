/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.TwistedModuli.ClosedGraphs
import Canon.Lemmas.FurtherProofs.TwistedModuli.Proofs.ModuliVariety

/-!
# Uniqueness of the moduli variety

A normal variety whose complex points are the classes of flat connections is determined by the
complex structure and the prequantum line bundle.  So ampleness of the prequantum line bundle means
the same on every such variety: its algebraic line bundle is ample and generates the Picard group.

## Main results

* `QuantumRep.SUn.QuantumModuli.exists_iso_moduliVariety`: the variety is unique.
* `QuantumRep.SUn.QuantumModuli.IsAnalyticLine.eventuallyEmbeds_iff`: ampleness on every such
  variety.
-/

open CategoryTheory AlgebraicGeometry StatementNotions StatementNotions.SchemePoints FlatConnection
open FurtherTheory TwistedModuli Scheme.ValuedPoints
open AlgebraicGeometry.Scheme.Modules (tensorPower)
open scoped Manifold MatrixGroups

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {X X' : Over (Spec (CommRingCat.of ℂ))}

/-- **The identity of the moduli space as a morphism** between two varieties, if sections of line
bundles on them have the same values and these separate the classes. -/
theorem exists_hom_of_range [IsProper X.hom] [IsProper X'.hom] [IsIntegral X.left]
    (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x))
    (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (Φ' : analyticPoints X' ≃ₜ SpecialUnitaryModuli g n d) {N : X.left.Modules}
    {N' : X'.left.Modules} (hN : N.IsInvertible) (hN' : N'.IsInvertible) {k k' : ℕ+}
    {v : ∀ {W : X.left.Opens}, Γ(N, W) → Q.Total → ℂ}
    {v' : ∀ {W : X'.left.Opens}, Γ(N', W) → Q.Total → ℂ}
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) N k v)
    (hv' : Q.IsAnalyticLine h hh (fun p => Φ'.symm (Q.proj p)) N' k' v') {S : Set (Q.Total → ℂ)}
    (h₀ : NoCommonZero S) (h₁ : SeparatesFibres Q.proj S)
    (hS : ∀ F ∈ S, ∃ s : Γ(N, ⊤), v s = F) (hS' : ∀ F ∈ S, ∃ s : Γ(N', ⊤), v' s = F) :
    ∃ f : X ⟶ X', ∀ x, Φ' (AnalyticPoints.map f x) = Φ x := by
  suffices H : ∃ f : X ⟶ X', ∀ x, AnalyticPoints.map f x = Φ'.symm (Φ x) from
    H.imp fun f hf x => by rw [hf, Φ'.apply_symm_apply]
  refine exists_hom_of_graph hX (Φ'.symm.continuous.comp Φ.continuous) fun x y hxy => ?_
  obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective (Φ x)
  obtain ⟨q, hq⟩ := Q.isQuotientMap_proj.surjective (Φ' y)
  obtain rfl : Φ.symm (Q.proj p) = x := by rw [hp, Φ.symm_apply_apply]
  obtain rfl : Φ'.symm (Q.proj q) = y := by rw [hq, Φ'.symm_apply_apply]
  obtain ⟨F, hF, hFp, hFq⟩ := h₁ p q fun h => hxy (by rw [Φ.apply_symm_apply, h])
  obtain ⟨G, hG, hGp⟩ := h₀ p
  obtain ⟨U, hU, e, he⟩ := hN.exists_isGenerator (basePoint (Φ.symm (Q.proj p)))
  obtain ⟨V, hV, e', he'⟩ := hN'.exists_isGenerator (basePoint (Φ'.symm (Q.proj q)))
  have key {F} (hF : F ∈ S) : ∃ a : Γ(X.left, U), ∀ r, Φ.symm (Q.proj r) ∈ pointsIn U →
      F r = evalOrZero a (Φ.symm (Q.proj r)) * v e r := by
    obtain ⟨s, rfl⟩ := hS F hF
    obtain ⟨a, ha⟩ := (he U le_rfl).2 (N.res le_top s)
    dsimp only at ha
    rw [Scheme.Modules.res_self] at ha
    exact ⟨a, fun r hr => by rw [← hv.smul_apply a e hr, ha, hv.res le_top s hr]⟩
  have key' {F} (hF : F ∈ S) : ∃ a : Γ(X'.left, V), ∀ r, Φ'.symm (Q.proj r) ∈ pointsIn V →
      F r = evalOrZero a (Φ'.symm (Q.proj r)) * v' e' r := by
    obtain ⟨s, rfl⟩ := hS' F hF
    obtain ⟨a, ha⟩ := (he' V le_rfl).2 (N'.res le_top s)
    dsimp only at ha
    rw [Scheme.Modules.res_self] at ha
    exact ⟨a, fun r hr => by rw [← hv'.smul_apply a e' hr, ha, hv'.res le_top s hr]⟩
  obtain ⟨a, ha⟩ := key hF
  obtain ⟨b, hb⟩ := key hG
  obtain ⟨a', ha'⟩ := key' hF
  obtain ⟨b', hb'⟩ := key' hG
  have hp' := mem_pointsIn_iff.2 hU
  have hq' := mem_pointsIn_iff.2 hV
  refine ⟨U, V, a, b, a', b', hp', hq', ?_, fun z hz hz' => ?_⟩
  · rw [ha p hp', mul_eq_zero_iff_right (hv.ne_zero e he p hp')] at hFp
    rw [hb p hp'] at hGp
    rw [ha' q hq'] at hFq
    rw [hFp, zero_mul]
    exact (mul_ne_zero (left_ne_zero_of_mul hGp) (left_ne_zero_of_mul hFq)).symm
  · obtain ⟨r, hr⟩ := Q.isQuotientMap_proj.surjective (Φ z)
    obtain rfl : Φ.symm (Q.proj r) = z := by rw [hr, Φ.symm_apply_apply]
    rw [Φ.apply_symm_apply] at hz' ⊢
    refine mul_right_cancel₀ (mul_ne_zero (hv.ne_zero e he r hz) (hv'.ne_zero e' he' r hz')) ?_
    have h1 := ha r hz
    have h2 := hb r hz
    rw [ha' r hz'] at h1
    rw [hb' r hz'] at h2
    linear_combination (evalOrZero b' (Φ'.symm (Q.proj r)) * v' e' r) * (h1.symm) -
      (evalOrZero a' (Φ'.symm (Q.proj r)) * v' e' r) * h2.symm

/-- **The moduli variety is unique**: the identity of the moduli space is an isomorphism between two
normal varieties with this space of complex points, the complex structure of `h` over the
irreducible classes and the prequantum line bundle. -/
theorem exists_iso_moduliVariety [IsProper X.hom] [IsProper X'.hom] [IsIntegral X.left]
    [IsIntegral X'.left] (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x))
    (hX' : ∀ x, IsIntegrallyClosed (X'.left.presheaf.stalk x))
    (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (Φ' : analyticPoints X' ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : @IsComplexStructure _ _ _ _ _ (𝓡 (moduliDim g n)) _ _ Q.charted _
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
    (hΦ' : @IsComplexStructure _ _ _ _ _ (𝓡 (moduliDim g n)) _ _ Q.charted _
      (fun m : irreducibleModuli g n d => Φ'.symm m.1) (Q.J h hh))
    {U : X.left.Opens} (hU₀ : (U : Set X.left).Nonempty)
    (hU : ∀ p ∈ pointsIn U, Φ p ∈ irreducibleModuli g n d)
    {U' : X'.left.Opens} (hU₀' : (U' : Set X'.left).Nonempty)
    (hU' : ∀ p ∈ pointsIn U', Φ' p ∈ irreducibleModuli g n d) {L : X.left.Modules}
    {L' : X'.left.Modules} (hL : L.IsInvertible) (hL' : L'.IsInvertible)
    {v : ∀ {W : X.left.Opens}, Γ(L, W) → Q.Total → ℂ}
    {v' : ∀ {W : X'.left.Opens}, Γ(L', W) → Q.Total → ℂ}
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) L 1 v)
    (hv' : Q.IsAnalyticLine h hh (fun p => Φ'.symm (Q.proj p)) L' 1 v') :
    ∃ f : X ≅ X', ∀ x, Φ' (AnalyticPoints.map f.hom x) = Φ x := by
  obtain ⟨k, h₀, h₁⟩ := (isAmple_quantumModuli Q h hh).exists
  obtain ⟨w, hw⟩ := hv.exists_tensorPower hL Φ hΦ k
  obtain ⟨w', hw'⟩ := hv'.exists_tensorPower hL' Φ' hΦ' k
  have hN := isInvertible_tensorPower hL k
  have hN' := isInvertible_tensorPower hL' k
  have hr := (hw.range_eq_globalSections hX hN Φ hΦ hU₀ hU).ge
  have hr' := (hw'.range_eq_globalSections hX' hN' Φ' hΦ' hU₀' hU').ge
  obtain ⟨f, hf⟩ := exists_hom_of_range hX Φ Φ' hN hN' hw hw' h₀ h₁ hr hr'
  obtain ⟨f', hf'⟩ := exists_hom_of_range hX' Φ' Φ hN' hN hw' hw h₀ h₁ hr' hr
  refine ⟨⟨f, f', hom_ext_of_map fun x => ?_, hom_ext_of_map fun x => ?_⟩, hf⟩
  · rw [map_comp, ← Φ.injective.eq_iff, hf', hf]
    exact congrArg Φ (toHom_injective (Category.comp_id _).symm)
  · rw [map_comp, ← Φ'.injective.eq_iff, hf, hf']
    exact congrArg Φ' (toHom_injective (Category.comp_id _).symm)

/-- **Ampleness on the moduli variety**: let the moduli space be the space of complex points of a
proper normal variety `X`, with the complex structure of `h` over the irreducible classes, and let
the line bundle `L` on `X` have the prequantum line bundle as its analytic line bundle.  The
holomorphic sections of the large powers have no common zero and separate points exactly when `L` is
ample and generates the Picard group. -/
theorem IsAnalyticLine.eventuallyEmbeds_iff [IsProper X.hom] [IsIntegral X.left]
    (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x)) {L : X.left.Modules}
    (hL : L.IsInvertible) (Φ : analyticPoints X ≃ₜ SpecialUnitaryModuli g n d)
    (hΦ : @IsComplexStructure _ _ _ _ _ (𝓡 (moduliDim g n)) _ _ Q.charted _
      (fun m : irreducibleModuli g n d => Φ.symm m.1) (Q.J h hh))
    {U : X.left.Opens} (hU₀ : (U : Set X.left).Nonempty)
    (hU : ∀ p ∈ pointsIn U, Φ p ∈ irreducibleModuli g n d)
    {v : ∀ {W : X.left.Opens}, Γ(L, W) → Q.Total → ℂ}
    (hv : Q.IsAnalyticLine h hh (fun p => Φ.symm (Q.proj p)) L 1 v) :
    EventuallyEmbeds Q.proj (fun k => Q.globalSections k h hh) ↔
      StatementNotions.IsAmple L ∧ Subgroup.zpowers (Scheme.LineClass.mk L hL) = ⊤ := by
  rw [← hv.isAmple_iff_eventuallyEmbeds hX hL Φ hΦ hU₀ hU]
  refine ⟨fun hL₁ => ⟨hL₁, ?_⟩, And.left⟩
  obtain rfl | hn : n = 1 ∨ 2 ≤ n := (Nat.succ_le_iff.2 Q.rank_pos).eq_or_lt'
  · have := Φ.toEquiv.subsingleton
    have := subsingleton_lineClass (X := X)
    exact Subsingleton.elim _ _
  obtain ⟨X', L', Φ', U', hP, _, hX', hΦ', hU', ⟨hL', hgen⟩, ⟨v', hv'⟩, -⟩ :=
    Q.exists_moduliVariety hh
  have := CautisKamnitzer.isProper_of_isProjectiveOverComplex hP
  obtain ⟨p, hp⟩ := exists_basePoint_mem U.2.isLocallyClosed hU₀
  obtain ⟨f, -⟩ := exists_iso_moduliVariety (U' := U') hX hX' Φ Φ' hΦ hΦ' hU₀ hU
    ⟨_, mem_pointsIn_iff.1 ((hU' (Φ'.symm (Φ p))).2 (by
      rw [Φ'.apply_symm_apply]
      exact hU p (mem_pointsIn_iff.2 hp)))⟩ (fun p => (hU' p).1) hL hL'.1 hv hv'
  have : IsCyclic X'.left.LineClass := isCyclic_iff_exists_zpowers_eq_top.2 ⟨_, hgen⟩
  have : IsCyclic X.left.LineClass := isCyclic_of_surjective (Scheme.LineClass.pullback f.hom.left)
    fun c => ⟨Scheme.LineClass.pullback f.inv.left c, by
      rw [Scheme.LineClass.pullback_pullback, ← Over.comp_left, f.hom_inv_id]
      exact Scheme.LineClass.pullback_id c⟩
  exact hv.zpowers_eq_top hn Φ hΦ hL₁

end QuantumRep.SUn.QuantumModuli
