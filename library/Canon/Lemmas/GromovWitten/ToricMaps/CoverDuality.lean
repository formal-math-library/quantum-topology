/-
Serre duality for the pulled back tangent bundle on a cover of an invariant curve.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.CoverResidues
import Canon.Lemmas.GromovWitten.ToricMaps.EndForms
import Canon.Lemmas.GromovWitten.ToricMaps.EndValues
import Canon.Lemmas.GromovWitten.ToricSpace.LineForms

/-!
# Residues at the ends of a cover

A stable map to a toric threefold that the torus fixes covers an invariant curve on the sphere of an
edge.  Numbers at the two ends are the residues of a differential with values in the pulled back
cotangent bundle if and only if they are orthogonal to the values of all sections of the pulled back
tangent bundle.

## Main result

* `GromovWitten.ToricTriangulation.MapGraph.exists_endResidue_eq_iff`
-/

open Function Set RiemannSurface Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

noncomputable section

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

namespace GromovWitten.ToricTriangulation

open FixedMaps

variable {X : ToricTriangulation}

namespace InteriorSide

variable (e : X.InteriorSide) {d : ℕ}

/-- **Residues at the ends of a cover** of an invariant curve. -/
theorem exists_residues_iff (hd : d ≠ 0) (r : Bool → Fin 3 → ℂ) :
    (∃ θ ∈ tangentPoleForms {((0 : ℂ) : OnePoint ℂ), ∞}
        (e.line ∘ OnePoint.map fun z : ℂ => z ^ d),
      ∀ b i, HasSimpleResidue (θ (sideEnd e b).1 i) (endPoint b) (r b i)) ↔
    ∀ v ∈ tangentSections (Empty.elim : Empty → OnePoint ℂ × OnePoint ℂ)
      (e.line ∘ OnePoint.map fun z : ℂ => z ^ d),
      ∑ b, ∑ i, r b i * v (sideEnd e b).1 i (endPoint b) = 0 := by
  have hs (v : Fin X.numTriangles → Fin 3 → OnePoint ℂ → ℂ) :
      ∑ b, ∑ i, r b i * v (sideEnd e b).1 i (endPoint b) = ∑ s, ∑ b,
        tangentSign b s * r b (e.tangentAxis b s) * e.lineParts v s b (endPoint b) := by
    refine Eq.trans (Finset.sum_congr rfl fun b _ => ?_) Finset.sum_comm
    rw [← (e.tangentAxis b).sum_comp]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [e.apply_sideEnd v, Pi.smul_apply, smul_eq_mul]
    ring
  have hb (b : Bool) : endPoint b ∈ ({((0 : ℂ) : OnePoint ℂ), ∞} : Set (OnePoint ℂ)) ∧
      (OnePoint.map fun z : ℂ => z ^ d) (endPoint b) ≠ framePole b := by
    cases b <;> simp [endPoint, framePole, hd]
  simp only [hs]
  refine ⟨fun ⟨θ, hθ, hr⟩ v hv => Finset.sum_eq_zero fun s _ => ?_, fun h => ?_⟩
  · obtain ⟨a, ha⟩ := (e.mem_tangentPoleForms_iff.1 hθ).1 s
    have h (b : Bool) : a b (endPoint b) = tangentSign b s * r b (e.tangentAxis b s) :=
      (ha.hasSimpleResidue b _ (hb b).1 (hb b).2).unique ((hr b (e.tangentAxis b s)).smul _)
    exact (exists_hasLinePoles_iff hd).1 ⟨_, a, ha, h⟩ _ ((e.mem_tangentSections_iff.1 hv).1 s)
  · have hθ (s : Fin 3) := (exists_hasLinePoles_iff hd (l := e.tangentDegree s)
      (r := fun b => tangentSign b s * r b (e.tangentAxis b s))).2 fun u hu => by
        have h1 := h (e.ofLineParts (Pi.single s u)) (e.mem_tangentSections_iff.2
          ⟨fun s' => ?_, fun _ => e.ofLineParts_eq_zero⟩)
        · rw [e.lineParts_ofLineParts, Finset.sum_eq_single s (fun s' _ hs' => by
            simp [Pi.single_eq_of_ne hs']) (fun hs => (hs (Finset.mem_univ s)).elim),
            Pi.single_eq_same] at h1
          exact h1
        · rw [e.lineParts_ofLineParts]
          obtain rfl | hs' := eq_or_ne s' s
          · rwa [Pi.single_eq_same]
          · rw [Pi.single_eq_of_ne hs']
            exact zero_mem _
    choose θ a ha h1 using hθ
    refine ⟨e.ofLineParts θ, e.mem_tangentPoleForms_iff.2 ⟨fun s => ⟨a s, ?_⟩,
      fun _ => e.ofLineParts_eq_zero⟩, fun b i => ?_⟩
    · rw [e.lineParts_ofLineParts]
      exact ha s
    · obtain ⟨s, rfl⟩ := (e.tangentAxis b).surjective i
      have h2 := ((ha s).hasSimpleResidue b _ (hb b).1 (hb b).2).smul (tangentSign b s)
      rw [h1, ← mul_assoc, tangentSign_mul_self, one_mul] at h2
      rw [e.apply_sideEnd (e.ofLineParts θ), e.lineParts_ofLineParts]
      exact h2

end InteriorSide

variable {V E : Type} {n : ℕ}

/-- **Residues at the ends of the sphere of an edge**: they are orthogonal to the values of all
sections. -/
theorem MapGraph.exists_endResidue_eq_iff (Γ : X.MapGraph V E n) (k : E) (r : Bool → Fin 3 → ℂ) :
    (∃ θ : Γ.sphereForms k, ∀ s l, Γ.endResidue (k, s) l θ = r s l) ↔
      ∀ v : Γ.coverSections k, ∑ s, ∑ l, r s l * Γ.endValue (k, s) v l = 0 := by
  have h := (Γ.side k).exists_residues_iff (Γ.degree_pos k).ne' r
  have hs (s : Bool) : (sideEnd (Γ.side k) s).1 = Γ.place (Γ.ends k s) := by cases s <;> rfl
  simp only [hs] at h
  refine Iff.trans ⟨fun ⟨θ, hθ⟩ => ⟨θ.1, θ.2, fun s l => ?_⟩, fun ⟨θ, hθ, hr⟩ => ⟨⟨θ, hθ⟩,
    fun s l => ?_⟩⟩ (h.trans ⟨fun h v => h v.1 v.2, fun h v hv => h ⟨v, hv⟩⟩)
  · exact hθ s l ▸ Γ.hasSimpleResidue_endResidue (k, s) l θ
  · exact (Γ.hasSimpleResidue_endResidue (k, s) l ⟨θ, hθ⟩).unique (hr s l)

end GromovWitten.ToricTriangulation
