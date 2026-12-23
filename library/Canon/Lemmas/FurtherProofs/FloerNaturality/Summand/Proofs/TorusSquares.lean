/-
Maps to the torus whose limits are confined are so off small squares.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckDiscFacts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.ConfinedSquares
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.Proofs.TorusStrips
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.TorusFamily

/-!
# Maps to the torus with confined limits

Let the solutions on the whole strip in the torus with edges on two curves, for structures in a
compact family, stay in an open set, which may move across the strip.  Then solutions on the strip
without boundedly many squares whose sides tend to zero, with bounded Dirichlet integral, stay there
off boundedly many such squares.  For the two coordinate circles the solutions on the whole strip
are constant, so that any neighbourhood of the crossing will do.

## Main definitions

* `FurtherProofs.FloerNaturality.HasConfinedStrips`: curves with this property.

## Main results

* `FurtherProofs.FloerNaturality.HasConfinedStrips.exists_squares`: the squares.
* `FurtherProofs.FloerNaturality.hasConfinedStrips_coordinateCircles`: the coordinate circles.
-/

open Filter Set Metric MeasureTheory HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {κ : Type*} [TopologicalSpace κ] {P : κ → EndomorphismPath 𝓘(ℝ, ℂ) AngleTorus}
  {T₀ T₁ : Set AngleTorus} {O : Set (ℝ × AngleTorus)} {S : AngleTorus → AngleTorus → Prop}

variable (P T₀ T₁ O S) in
/-- The solutions on the whole strip of finite energy in the torus with edges in `T₀` and `T₁`, for
one of the paths `P i`, have ends in the relation `S` and are in the open set `O` at every time. -/
structure HasConfinedStrips : Prop where
  isStripTarget : IsStripTarget (E := ℂ) T₀ T₁ torusEmbedding
  isStructureFamily : IsStructureFamily T₀ T₁ (pathFamily P)
  isOpen : IsOpen O
  confined (i : κ) (g : ℝ × ℝ → AngleTorus) (a b : AngleTorus) :
    IsStripSolution T₀ T₁ (fun z => P i z.1) univ g →
    dirichletIntegral (torusEmbedding ∘ g) univ ≠ ⊤ → a ∈ T₀ ∩ T₁ → b ∈ T₀ ∩ T₁ →
    (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Iic (-R),
      dist (torusEmbedding (g z)) (torusEmbedding a) < ε) →
    (∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Ici R,
      dist (torusEmbedding (g z)) (torusEmbedding b) < ε) →
    S a b ∧ ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (z.1, g z) ∈ O

variable (hP : Continuous P) (hac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, ℂ) (P i))

include hP hac

/-- **Maps to the torus with confined limits.** -/
theorem HasConfinedStrips.exists_squares [SeqCompactSpace κ] (h : HasConfinedStrips P T₀ T₁ O S)
    {ι : Type*} [Finite ι] {Z : ℕ → ι → ℝ × ℝ} {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {r : ℕ → κ} {D : ℕ → Set (ℝ × ℝ)} {v : ℕ → ℝ × ℝ → AngleTorus}
    (hD : ∀ n, Icc (0 : ℝ) 1 ×ˢ univ \ (⋃ i, ball (Z n i) (δ n)) ⊆ D n)
    (hv : ∀ n, IsStripSolution T₀ T₁ (fun z => P (r n) z.1) (D n) (v n)) {A : ℝ}
    (hA : ∀ n, ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ⋃ i, closedBall (Z n i) (δ n),
      ENNReal.ofReal (‖fderiv ℝ (torusEmbedding ∘ v n) z‖ ^ 2) ≤ ENNReal.ofReal A)
    {x y : AngleTorus} (hx : x ∈ T₀ ∩ T₁) (hy : y ∈ T₀ ∩ T₁)
    (hbot : ∀ n, Tendsto (v n) GLUB.stripBot (𝓝 x))
    (htop : ∀ n, Tendsto (v n) GLUB.stripTop (𝓝 y)) :
    Relation.ReflTransGen S x y ∧ ∃ (ψ : ℕ → ℕ) (M : ℕ) (Z' : ℕ → Fin M → ℝ × ℝ) (δ' : ℕ → ℝ),
      StrictMono ψ ∧ Tendsto δ' atTop (𝓝 0) ∧
      ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, δ' n < dist z (Z' n i)) →
        (∀ i, δ (ψ n) < dist z (Z (ψ n) i)) ∧ (z.1, v (ψ n) z) ∈ O := by
  have hends := fun n =>
    exists_forall_dist_lt h.isStripTarget.contMDiff.continuous (hbot n) (htop n)
  exact exists_squares_of_confined h.isStripTarget h.isStructureFamily
    (fun i a => ⟨i, funext fun z => by simp [pathFamily]⟩) (exists_subseq_tendsto_chartCoeff hP hac)
    hδ hD hv hA hx hy (fun n => (hends n).1) (fun n => (hends n).2) h.isOpen
    fun i g a b hg hgA => h.confined i g a b hg (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hgA)

/-- **The coordinate circles** confine strips to the crossing. -/
theorem hasConfinedStrips_coordinateCircles [CompactSpace κ]
    (hpos : ∀ i, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ (x : AngleTorus) (u : ℂ), u ≠ 0 →
      0 < u.re * Complex.im (P i s x u) - u.im * Complex.re (P i s x u)) {V : Set AngleTorus}
    (hV : V ∈ 𝓝 (AngleTorus.mk 1 1)) :
    HasConfinedStrips P (range torusUpper) (range torusLower) (univ ×ˢ interior V)
      fun _ _ => True where
  isStripTarget := isStripTarget_torus
  isStructureFamily := isStructureFamily_torus hP hac
  isOpen := isOpen_univ.prod isOpen_interior
  confined i g a b hg hA ha hb hbot htop := by
    obtain rfl : a = AngleTorus.mk 1 1 := torusUpper_inter_torusLower.subset ha
    obtain rfl : b = AngleTorus.mk 1 1 := torusUpper_inter_torusLower.subset hb
    refine ⟨trivial, fun z hz => ⟨mem_univ _, ?_⟩⟩
    rw [eq_crossing_of_isStripSolution (fun z hz x u hu => hpos i z.1 hz.1 x u hu) hg hA
      (hbot 1 one_pos) htop z hz]
    exact mem_interior_iff_mem_nhds.2 hV

end FurtherProofs.FloerNaturality
