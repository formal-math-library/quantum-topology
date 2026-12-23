/-
The law at a neck from one spliced section with a known value.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.NeckLaw.GluedConstant

/-!
# The law at a neck from cuts

If the long necks have decaying sections, arbitrarily near the spliced one, where the orientation
of the rectangles has a given value, then the slices at the glued zeros near the spliced section
have that sign.

## Main results

* `FloerTheory.RectangleSigns.eventually_exists_cut`: late sections give decaying sections near the
  spliced one.
* `FloerTheory.RectangleSigns.hasNeckSign_of_cuts`: the law.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory HeegaardFloer SingularInstanton
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured
open FarFloer.ContactIndependence (triangleSections)
open FarFloer.Signs (shiftPair exists_norm_shiftPair_sub_le)

noncomputable section

namespace FloerTheory.RectangleSigns

/-- A section on a punctured strip is one on the strip of the height with the same punctures. -/
theorem exists_rectangleW_rep_eq {d : ℕ} {h : ℝ} (hh : 1 / 5 ≤ h) {C : Finset ℝ}
    {hC : IsSpaced C} (hC' : C = {0, h}) (ζ : PuncturedSections d hC 4) :
    ∃ ζ' : RectangleW d hh, rep ζ' = rep ζ := by
  subst hC'
  exact ⟨ζ, rfl⟩

/-- **Late sections give cuts.**  Sections of two pieces that vanish late and are near their zeros
glue, on long necks, to decaying sections near the spliced one. -/
theorem eventually_exists_cut {d : ℕ} {G : Bool → Type*} [∀ k, NormedAddCommGroup (G k)]
    [∀ k, NormedSpace ℝ (G k)]
    (Q : ∀ k, PuncturedPiece (CR.realSubspace d) isSpaced_zero 4 (G k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ m > 0, ∀ (η₁ η₂ : PuncturedSections d isSpaced_zero 4) (N r ρ : ℝ), 1 ≤ N → r < ρ →
      rep η₁ ∈ triangleSections d → rep η₂ ∈ triangleSections d →
      (∀ q, ‖rep η₁ q‖ ≤ r ∧ ‖rep η₂ q‖ ≤ r) →
      (∀ q : ℝ × ℝ, (N ≤ |q.2| ∨ (cornerCoord q).2 ≤ -N) → rep η₁ q = 0 ∧ rep η₂ q = 0) →
      ‖η₁ - (Q false).sol‖ ≤ m → ‖η₂ - (Q true).sol‖ ≤ m →
      ∀ᶠ T in atTop, ∀ (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T)
        (hh : 1 / 5 ≤ 2 * T), ∃ (ζ : PuncturedSections d (hN.isSpaced fun _ => isSpaced_zero) 4)
          (ζ' : RectangleW d hh), rep ζ' = rep ζ ∧ ‖ζ - gluedSection Q hN‖ ≤ ε ∧
          IsDecayingSection hh ρ ζ' ∧ rep ζ' = glueField T (rep η₁) (rep η₂) := by
  obtain ⟨A, hA, hpair⟩ := exists_norm_shiftPair_sub_le (p := 4) Q
  refine ⟨ε / (2 * A), by positivity, fun η₁ η₂ N r ρ hN hr hη₁ hη₂ hle hzero hd₁ hd₂ => ?_⟩
  filter_upwards [eventually_ge_atTop (N + 2)] with T hT hL hh
  obtain ⟨ζ', hζ'⟩ := exists_rectangleW_rep_eq hh (gluePunctures_pair T) (shiftPair hL η₁ η₂)
  have hrep := hζ'.trans (rep_shiftPair_late hN hT hL η₁ η₂ (fun q hq => (hzero q (.inl hq)).1)
    fun q hq => (hzero q (.inl hq)).2)
  refine ⟨_, ζ', hζ', (hpair T (by linarith) hL η₁ η₂).trans ((mul_le_mul_of_nonneg_left
    (add_le_add hd₁ hd₂) (by linarith)).trans_eq ?_), isDecayingSection_glued hh rfl hN hT hη₁ hη₂
    (fun q hq => (hzero q hq).1) (fun q hq => (hzero q hq).2) hr hle hrep, hrep⟩
  field_simp
  ring

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l o : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
  {P : Fin 4 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
  {ς : Fin 4 → ℝ → ℝ} {J : RectangleFields D.Surface D.d}
  (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P ς J)
  {x₁ y₁ w y₂ v : SymmetricProductSpace D.Surface D.d}
  {M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))}
  (hS : IsRectangleSpace (D.curve i) (D.curve j) (D.curve l) (D.curve o) J x₁ y₁ y₂ v M)
  {F : FramedQuadruple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))} (hF : F.ExtendsLocally)
  {sgn : (Fin 4 → Fin D.d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → RealLinearMaps D.d) → RectangleBorder D.d hH → ℤ}
  (hsgn : ∀ k, IsRectangleSignSystem (F.angles x₁ y₁ y₂ v k) (sgn (F.angles x₁ y₁ y₂ v k)))
  (hφ : ∀ k, IsGenericEnds (F.angles x₁ y₁ y₂ v k))
  {F₁ F₂ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {u₁ u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {Φ₁ Φ₂ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ₁ Ψ₂ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V₁ V₂ : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W₁ W₂ : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R R₀ B TJ : ℝ}
  {Q : Bool → PuncturedPiece (CR.realSubspace D.d) isSpaced_zero 4 (Fin 0 → ℝ)}
  (h : IsNeckPieces (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x₁ y₁ w y₂ v F₁ F₂ u₁ u₂
    Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R Q)
  {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {σ : ℤ}

include hij hjl hlo hio hP hJ hS hF hsgn hφ h in
/-- **The law at a neck from cuts.**  Where decaying sections arbitrarily near the spliced one
have the orientation `σ`, the slices at the glued zeros near the spliced section have sign `σ`. -/
theorem hasNeckSign_of_cuts (hR₀ : R + 1 ≤ R₀) (hK : HasNeckCoefficients Q Φ₁ Φ₂ K R₀ B)
    (hJT : ∀ S > TJ, ∀ z, (2 * S, z) ∈ rectangleDomain → J (2 * S, z) = K S z)
    (hcut : ∀ ε > 0, ∀ᶠ T in atTop, ∀ (hN : IsLongNeck (fun _ : Bool => ({0} : Finset ℝ)) T)
      (hh : 1 / 5 ≤ 2 * T), ∃ (ζ : PuncturedSections D.d (hN.isSpaced fun _ => isSpaced_zero) 4)
        (ζ' : RectangleW D.d hh), rep ζ' = rep ζ ∧ ‖ζ - gluedSection Q hN‖ ≤ ε ∧
        IsDecayingSection hh ρ ζ' ∧
        (IsRectangleFraming emptyColumns (sliceLinearization J hh (glueTop T Φ₁ Φ₂) 0 ζ') →
          rectangleOrientation J F sgn x₁ y₁ y₂ v (2 * T) hh (glueTop T Φ₁ Φ₂) 0 ζ'
            emptyColumns = σ)) :
    HasNeckSign (D.curve i) (D.curve j) (D.curve l) (D.curve o) J M
      (rectangleOrientation J F sgn x₁ y₁ y₂ v) Φ₁ Φ₂ Ψ₁ Ψ₂ K (ρ / 2) Q σ := by
  obtain ⟨ε, hε, hnear⟩ := exists_orientation_eq_near Δ hP hJ hS hF hsgn hφ h hR₀ hK hJT
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (hnear.and (hcut ε hε))
  refine ⟨ε, hε, T₀, fun T hT hN ξ hh ξ' q hq hξr _ hξd hrep hread _ => ?_⟩
  obtain ⟨hT₁, hT₂⟩ := hT₀ T hT.le
  obtain ⟨ζ, ζ', hζrep, hζd, hζdec, hζval⟩ := hT₂ hN hh
  obtain ⟨_, _, _, _, _, _, hd⟩ := hS.isDecayingSection Δ hij hjl hlo hio hP hJ q.2 hread
    (by linarith)
  have hρ0 := h.joined.fst.radius_pos
  have hξdec : IsDecayingSection hh ρ ξ' :=
    ⟨hd.smooth, ⟨ρ / 2, half_lt_self hρ0, fun p => hrep ▸ hξr p⟩, hd.decay⟩
  obtain ⟨hfr, heq⟩ := hT₁ hN hh ξ ζ ξ' ζ' hrep hζrep hξd hζd hξdec hζdec
  rw [heq, hζval hfr]

end FloerTheory.RectangleSigns

end
