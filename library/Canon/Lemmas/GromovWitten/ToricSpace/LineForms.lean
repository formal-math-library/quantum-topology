/-
Differentials with values in the cotangent bundle of a toric threefold along an invariant curve.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.LinePoles
import Canon.Lemmas.GromovWitten.ToricSpace.LineSections

/-!
# Differentials along an invariant curve

The cotangent bundle of the toric threefold of a triangulation is the sum of three line bundles
along the compact invariant curve of an interior side.  So the differentials with values in its
pull-back under a map to the curve are given by differentials with values in the three pulled back
line bundles.

## Main definitions

* `GromovWitten.ToricTriangulation.InteriorSide.formParts`: the differentials of the summands.

## Main results

* `GromovWitten.ToricTriangulation.InteriorSide.mem_tangentPoleForms_iff`: differentials with simple
  poles.
-/

open Function Set RiemannSurface
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.ToricTriangulation.InteriorSide

open FixedMaps (framePole lineForms HasLinePoles)

variable {X : ToricTriangulation} (e : X.InteriorSide) {Y κ : Type*} [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {S : Set Y}
  {θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ}

/-- The change of frames for covectors. -/
theorem pairing_iff {z : ℂ} (hz : z ≠ 0) {α β : Fin 3 → ℂ} :
    (∀ w : Fin 3 → ℂ, ∑ i, α i * w i =
      ∑ i, β i * changeOfFrame e.source.1 e.target.1 (e.line z) w i) ↔
        ∀ s, α (e.tangentAxis false s) =
          z ^ (-e.tangentDegree s) * (tangentSign true s * β (e.tangentAxis true s)) := by
  have h (w : Fin 3 → ℂ) (s : Fin 3) :
      changeOfFrame e.source.1 e.target.1 (e.line z) w (e.tangentAxis true s) =
        tangentSign true s * z ^ (-e.tangentDegree s) * w (e.tangentAxis false s) := by
    have h1 := (e.eq_changeOfFrame_iff hz).1 (rfl : _ = changeOfFrame _ _ _ w) s
    rw [h1, zpow_neg, mul_assoc (tangentSign true s), inv_mul_cancel_left₀ (zpow_ne_zero _ hz),
      ← mul_assoc, tangentSign_mul_self, one_mul]
  have h1 (w : Fin 3 → ℂ) : (∑ i, α i * w i =
      ∑ i, β i * changeOfFrame e.source.1 e.target.1 (e.line z) w i) ↔
        ∑ s, α (e.tangentAxis false s) * w (e.tangentAxis false s) =
          ∑ s, z ^ (-e.tangentDegree s) * (tangentSign true s * β (e.tangentAxis true s)) *
            w (e.tangentAxis false s) := by
    rw [← (e.tangentAxis false).sum_comp, ← (e.tangentAxis true).sum_comp (fun i => β i * _)]
    refine Eq.congr rfl (Finset.sum_congr rfl fun s _ => ?_)
    rw [h]
    ring
  simp only [h1]
  refine ⟨fun h s => ?_, fun h w => Finset.sum_congr rfl fun s _ => by rw [h s]⟩
  have h2 := h (Pi.single (e.tangentAxis false s) 1)
  simpa [Pi.single_apply] using h2

/-- Differentials with values in the pulled back cotangent bundle, in terms of their parts. -/
theorem forms_iff : ((∀ σ i, θ σ i ∈ formsOn ((e.line ∘ φ) ⁻¹' (chart σ).source \ S)) ∧
    ∀ σ τ (c : atlas ℂ Y), ∀ z ∈ c.1.target, (e.line ∘ φ) (c.1.symm z) ∈ (chart σ).source →
      (e.line ∘ φ) (c.1.symm z) ∈ (chart τ).source → ∀ w : Fin 3 → ℂ,
        ∑ i, θ σ i c z * w i =
          ∑ i, θ τ i c z * changeOfFrame σ τ ((e.line ∘ φ) (c.1.symm z)) w i) ↔
    (∀ s, (∀ b, e.lineParts θ s b ∈ formsOn (S ∪ φ ⁻¹' {framePole b})ᶜ) ∧
      ∀ c : atlas ℂ Y, ∀ z ∈ c.1.target, ∀ a : ℂ, a ≠ 0 → φ (c.1.symm z) = a →
        e.lineParts θ s false c z = a ^ (-e.tangentDegree s) * e.lineParts θ s true c z) ∧
      ∀ σ, (∀ b, (sideEnd e b).1 ≠ σ) → θ σ = 0 := by
  have hU (b : Bool) : (e.line ∘ φ) ⁻¹' (chart (sideEnd e b).1).source \ S =
      (S ∪ φ ⁻¹' {framePole b})ᶜ := by
    ext y
    rw [mem_sdiff, mem_preimage, comp_apply, line_mem_sideEnd_iff, mem_compl_iff, mem_union,
      not_or, and_comm]
    rfl
  have h0 (z : ℂ) (hz : z ≠ 0) (b : Bool) : e.line z ∈ (chart (sideEnd e b).1).source :=
    e.line_mem_sideEnd_iff.2 (by cases b <;> simp [framePole, hz])
  have h1 (a : ℂ) (ha : a ≠ 0) (c : atlas ℂ Y) (z : ℂ) : (∀ w : Fin 3 → ℂ,
      ∑ i, θ e.source.1 i c z * w i =
        ∑ i, θ e.target.1 i c z * changeOfFrame e.source.1 e.target.1 (e.line a) w i) ↔
      ∀ s, e.lineParts θ s false c z = a ^ (-e.tangentDegree s) * e.lineParts θ s true c z := by
    rw [e.pairing_iff ha]
    refine forall_congr' fun s => ?_
    simp [lineParts, tangentSign, sideEnd]
  refine ⟨fun hθ => ⟨fun s => ⟨fun b => ?_, fun c z hz a ha h => ?_⟩, fun σ hσ => ?_⟩,
    fun hθ => ⟨fun σ i => ?_, fun σ τ c z hz => e.frames_induction (x := φ (c.1.symm z))
      (P := fun σ τ => ∀ w : Fin 3 → ℂ, ∑ i, θ σ i c z * w i =
        ∑ i, θ τ i c z * changeOfFrame σ τ (e.line (φ (c.1.symm z))) w i)
      (fun σ w => ?_) fun a ha h => ?_⟩⟩
  · exact hU b ▸ Submodule.smul_mem _ _ (hθ.1 _ _)
  · have h2 := hθ.2 e.source.1 e.target.1 c z hz
    rw [comp_apply, h] at h2
    exact (h1 a ha c z).1 (h2 (h0 a ha false) (h0 a ha true)) s
  · refine funext₃ fun i c z => (hθ.1 σ i c c).2.1 fun h => ?_
    exact (e.exists_fst_sideEnd_eq h.2.1).elim hσ
  · obtain hσ | ⟨b, s, rfl, rfl⟩ := e.frame_cases σ i
    · rw [hθ.2 σ hσ]
      exact zero_mem _
    · rw [e.apply_sideEnd θ, hU]
      exact Submodule.smul_mem _ _ ((hθ.1 s).1 b)
  · rw [changeOfFrame_self]
    rfl
  · have h2 := (h1 a ha c z).2 fun s => (hθ.1 s).2 c z hz a ha h
    rw [h]
    refine ⟨h2, fun w => ?_⟩
    rw [h2]
    refine Finset.sum_congr rfl fun i _ => congrArg _ (congrFun ?_ i)
    refine Eq.trans ?_
      (changeOfFrame_changeOfFrame (h0 a ha true) (h0 a ha false) (h0 a ha true) w).symm
    rw [changeOfFrame_self]
    rfl

/-- **Differentials with simple poles** and values in the pulled back cotangent bundle, in terms of
their parts. -/
theorem mem_tangentPoleForms_iff : θ ∈ tangentPoleForms S (e.line ∘ φ) ↔
    (∀ s, ∃ a, HasLinePoles φ (-e.tangentDegree s) (e.lineParts θ s) S a) ∧
      ∀ σ, (∀ b, (sideEnd e b).1 ≠ σ) → θ σ = 0 := by
  classical
  refine ⟨fun hθ => ?_, fun hθ => ?_⟩
  · have h := e.forms_iff.1 ⟨hθ.1, hθ.2.1⟩
    refine ⟨fun s => ?_, h.2⟩
    have hr (b : Bool) (x : Y) : ∃ r, x ∈ S → φ x ≠ framePole b →
        HasSimpleResidue (e.lineParts θ s b) x r := by
      by_cases hx : x ∈ S ∧ φ x ≠ framePole b
      · exact (hθ.2.2 _ (e.tangentAxis b s) x hx.1 (e.line_mem_sideEnd_iff.2 hx.2)).elim
          fun r hr => ⟨_, fun _ _ => hr.smul _⟩
      · exact ⟨0, fun h h' => (hx ⟨h, h'⟩).elim⟩
    choose a ha using hr
    exact ⟨a, fun b => (h.1 s).1 b, (h.1 s).2, ha⟩
  · have h := e.forms_iff.2 ⟨fun s => ⟨fun b => (hθ.1 s).choose_spec.isForm b,
      (hθ.1 s).choose_spec.eq_zpow_mul⟩, hθ.2⟩
    refine ⟨h.1, h.2, fun σ i x hx hσ => ?_⟩
    obtain h' | ⟨b, s, rfl, rfl⟩ := e.frame_cases σ i
    · exact ((e.exists_fst_sideEnd_eq hσ).elim h').elim
    · obtain ⟨a, ha⟩ := hθ.1 s
      rw [e.apply_sideEnd θ]
      exact ⟨_, (ha.hasSimpleResidue b x hx (e.line_mem_sideEnd_iff.1 hσ)).smul _⟩

/-- **Regular differentials** with values in the pulled back cotangent bundle, in terms of their
parts. -/
theorem mem_tangentForms_iff (hφ : ∀ k, φ (node k).1 = φ (node k).2) :
    θ ∈ tangentForms node (e.line ∘ φ) ↔
      (∀ s, e.lineParts θ s ∈ lineForms node φ (-e.tangentDegree s)) ∧
        ∀ σ, (∀ b, (sideEnd e b).1 ≠ σ) → θ σ = 0 := by
  refine ⟨fun hθ => ?_, fun hθ => ?_⟩
  · have h := e.forms_iff.1 ⟨hθ.1.1, hθ.1.2.1⟩
    refine ⟨fun s => ⟨fun b => (h.1 s).1 b, (h.1 s).2, fun b k hk => ?_⟩, h.2⟩
    obtain ⟨r, h1, h2⟩ := hθ.2 _ (e.tangentAxis b s) k (e.line_mem_sideEnd_iff.2 hk)
    exact ⟨_, h1.smul _, mul_neg _ r ▸ h2.smul _⟩
  · have h := e.forms_iff.2 ⟨fun s => ⟨fun b => (hθ.1 s).1 b, (hθ.1 s).2.1⟩, hθ.2⟩
    have hr (σ : Fin X.numTriangles) (i : Fin 3) (k : κ)
        (hσ : e.line (φ (node k).1) ∈ (chart σ).source) :
        ∃ r, HasSimpleResidue (θ σ i) (node k).1 r ∧ HasSimpleResidue (θ σ i) (node k).2 (-r) := by
      obtain h' | ⟨b, s, rfl, rfl⟩ := e.frame_cases σ i
      · exact ((e.exists_fst_sideEnd_eq hσ).elim h').elim
      · obtain ⟨r, h1, h2⟩ := (hθ.1 s).2.2 b k (e.line_mem_sideEnd_iff.1 hσ)
        rw [e.apply_sideEnd θ]
        exact ⟨_, h1.smul _, mul_neg _ r ▸ h2.smul _⟩
    refine ⟨⟨h.1, h.2, fun σ i x hx hσ => ?_⟩, hr⟩
    obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := hx
    · exact (hr σ i k hσ).imp fun r hr => hr.1
    · exact (hr σ i k (hφ k ▸ hσ)).elim fun r hr => ⟨-r, hr.2⟩

/-- **The regular differentials** with values in the pulled back cotangent bundle are given by
differentials with values in three line bundles. -/
def formParts (hφ : ∀ k, φ (node k).1 = φ (node k).2) :
    tangentForms node (e.line ∘ φ) ≃ₗ[ℂ] ∀ s, lineForms node φ (-e.tangentDegree s) where
  toFun θ s := ⟨e.lineParts θ.1 s, ((e.mem_tangentForms_iff hφ).1 θ.2).1 s⟩
  map_add' θ η := funext fun s => Subtype.ext (funext fun b => smul_add _ _ _)
  map_smul' c θ := funext fun s => Subtype.ext (funext fun b => smul_comm (tangentSign b s) c _)
  invFun u := ⟨e.ofLineParts fun s => (u s).1, (e.mem_tangentForms_iff hφ).2
    ⟨fun s => by rw [lineParts_ofLineParts]; exact (u s).2, fun _ => e.ofLineParts_eq_zero⟩⟩
  left_inv θ := Subtype.ext (e.ofLineParts_lineParts ((e.mem_tangentForms_iff hφ).1 θ.2).2)
  right_inv u := funext fun s =>
    Subtype.ext (congrFun (e.lineParts_ofLineParts (u := fun s => (u s).1)) s)

end GromovWitten.ToricTriangulation.InteriorSide
