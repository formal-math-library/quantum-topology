/-
The dots of a pair with mapped marks.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.MarkedPairs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Opposite

/-!
# The dots of mapped marks

If the matrices of the marks of a pair are given to other points, or replaced by matrices with the
orthogonal images, the dots go along, with the opposite sign in the second case.

## Main definition

* `SeidelSmith.MovesMarks f g ε`: the map `f` of marks gives the point `k` the matrix of the point
  `g k`, or the orthogonal one, according to the sign `ε k`.

## Main result

* `SeidelSmith.MarkedPair.HasDots.map`: the dots of the pair with these marks.
-/

open scoped Manifold ContDiff
open HeegaardFloer MeasureTheory

noncomputable section

namespace SeidelSmith

attribute [local instance] MarkedPair.topologicalSpace MarkedPair.chartedSpace
  MarkedPair.isManifold DottedSpace.addCommGroup DottedSpace.module

/-- Dots with other names. -/
theorem DottedSpace.IsDot.relabel {F : Type} [Field F] {M : Type*} [AddCommGroup M] [Module F M]
    {V : DottedSpace F} {d X Y : M →ₗ[F] M} {q : M →ₗ[F] V.carrier} {p : ℕ} {g : ℕ → ℕ} {ε : ℕ → F}
    (h : V.IsDot d q (g p) X) (hY : Y = ε p • X) : (V.relabel g ε).IsDot d q p Y := fun z hz => by
  subst hY
  exact ⟨by simp [(h z hz).1], (map_smul q (ε p) (X z)).trans (congrArg (ε p • ·) (h z hz).2)⟩

variable {m m' : ℕ} {F : Type} [Field F] {V : DottedSpace F}
  {f : (Fin m → Matrix (Fin 2) (Fin 2) ℂ) → Fin m' → Matrix (Fin 2) (Fin 2) ℂ} {g : ℕ → ℕ}
  {ε : ℕ → F}

/-- The map `f` gives the point `k` the matrix of the point `g k`, if the sign `ε k` is `1`, or one
with the orthogonal image, if it is `-1`. -/
def MovesMarks (f : (Fin m → Matrix (Fin 2) (Fin 2) ℂ) → Fin m' → Matrix (Fin 2) (Fin 2) ℂ)
    (g : ℕ → ℕ) (ε : ℕ → F) : Prop :=
  (∀ k : Fin m', ∃ hk : g k < m, (∀ v, f v k = v ⟨g k, hk⟩) ∧ ε k = 1 ∨
    (∀ v, f v k = (v ⟨g k, hk⟩).adjugate.conjTranspose) ∧ ε k = -1) ∧ ∀ p ≥ m', m ≤ g p

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X}
  {deg : X → ℤ} {v : X → Fin m → Matrix (Fin 2) (Fin 2) ℂ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
theorem MovesMarks.contMDiff (h : MovesMarks f g ε)
    (hv : ∀ k i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x k i j) (k : Fin m')
    (i j : Fin 2) : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => f (v x) k i j := by
  obtain ⟨hk, ⟨hfk, -⟩ | ⟨hfk, -⟩⟩ := h.1 k <;> simp only [hfk]
  · exact hv _ _ _
  · have hc := fun i j => Complex.conjCLE.contDiff.contMDiff.comp (hv ⟨g k, hk⟩ i j)
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
    exacts [hc 1 1, (hc 1 0).neg, (hc 0 1).neg, hc 0 0]

/-- **The dots of mapped marks.** -/
theorem MovesMarks.hasDots (h : MovesMarks f g ε) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hS : ∀ x, v x ∈ singularTuples m)
    {hv : ∀ k i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x k i j}
    (hV : HasDots F J Tα Tβ deg (fun k => lineCondition (fun x => v x k) (hv k)) V) :
    HasDots F J Tα Tβ deg (fun k => lineCondition (fun x => f (v x) k) (h.contMDiff hv k))
      (V.relabel g ε) := by
  obtain ⟨h1, h2, h3⟩ := hV
  refine ⟨h1, fun o => ?_, fun p hp => (congrArg (ε p • ·) (h3 _ (h.2 p hp))).trans
    (smul_zero (A := Module.End F V.carrier) _)⟩
  obtain ⟨q, hq, hX⟩ := h2 o
  refine ⟨q, ⟨hq.mem_part_iff, hq.eq_zero_iff⟩, fun k => ?_⟩
  obtain ⟨hk, ⟨hfk, he⟩ | ⟨hfk, he⟩⟩ := h.1 k
  · exact (hX ⟨g k, hk⟩).mono fun c hc => hc.relabel (by simp only [he, one_smul, hfk])
  · filter_upwards [ae_neg_inv_conj (hX ⟨g k, hk⟩), Measure.ae_ne volume (0 : ℂ)] with c hc hc0
    refine hc.relabel ?_
    simp only [hfk, he]
    exact (dot_lineCondition_adjugate o hJ (fun x => (hS x _).2) (hv _) _ hc0 F).trans
      (LinearMap.ext fun z => by simp)

/-- **The dots of a pair with mapped marks.** -/
theorem MarkedPair.HasDots.map {P : MarkedPair (Fin m → Matrix (Fin 2) (Fin 2) ℂ)}
    (hV : P.HasDots F V) (h : MovesMarks f g ε)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin P.dim → ℂ) P.path) (hS : ∀ x, P.mark x ∈ singularTuples m) :
    (P.map f).HasDots F (V.relabel g ε) := by
  obtain ⟨hv, hV⟩ := hV
  exact ⟨h.contMDiff hv, h.hasDots hJ hS hV⟩

end SeidelSmith
