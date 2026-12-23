/-
Lemmas only: guards of loops pass along small triangles.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Translate.Proofs.Transfer
import Canon.Lemmas.FurtherTheory.TriangleLevels.Proofs.StepClasses
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerApplications.Signs.Finger.FingerRegions

/-!
# Guards of loops along small triangles

Let points meet every region of two pairs of a multi-diagram and let classes of discs pass from
the second pair to the first with their index and their values there.  Then an antichain of domains
of the first pair gives a guard of the loops of both pairs.

## Main results

* `FurtherTheory.FloerNaturality.hasLoopGuard_of_antichain`,
  `FurtherTheory.FloerNaturality.hasLoopGuard_of_strongAntichain`: guards of the own loops.
* `FurtherTheory.FloerNaturality.hasLoopGuard_of_passage`: guards pass.
* `FurtherTheory.FloerNaturality.exists_class_of_waves`: classes pass along the copies at a wave.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
  FloerTheory
open FloerAnalysis.FlavourLevels (HasDomainAntichain HasStrongDomainAntichain IsClassClosed)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open FarFloer.Signs (HasWaveRegion')
open scoped Manifold

noncomputable section

namespace FurtherTheory.FloerNaturality

section Pair

variable {D : PointedDiagram} {Q : Set D.Surface} {S : Set D.Generator}
  (hQ : MeetsEveryRegion (range ∘ D.lower) (range ∘ D.upper) Q)

include hQ in
/-- Points that meet every region see everything of the domain of a class. -/
theorem exists_mem_eq_of_meetsEveryRegion {x y : D.Generator} {φ : Cls D.lower D.upper x y}
    {f : D.Surface → ℤ} (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) {p : D.Surface}
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) : ∃ q ∈ Q, f q = f p := by
  have hp' : p ∉ ⋃ k, (range ∘ D.lower) k ∪ (range ∘ D.upper) k := by
    rw [iUnion_union_distrib]
    exact hp
  obtain ⟨q, hqQ, hq⟩ := hQ p hp'
  rw [iUnion_union_distrib] at hq
  exact ⟨q, hqQ, hf.eq_of_mem_connectedComponentIn D.isCurveFamily_lower.isClosed_range
    D.isCurveFamily_upper.isClosed_range hp hq⟩

/-- A loop of index zero has the index and the domain of the difference from itself. -/
theorem exists_zero_loop [Nonempty D.Surface] {x : D.Generator} {φ : Cls D.lower D.upper x x}
    {f : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    ∃ ψ : Cls D.lower D.upper x x, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 0 ∧
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ 0 := by
  obtain ⟨ψ, hψ, hg⟩ := exists_class_disc_sub_target D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses x.2 x.2 x.2 hμ hf hμ hf
  exact ⟨ψ, by simpa using hψ, by simpa using hg⟩

include hQ in
/-- **An antichain gives a guard** at points that meet every region. -/
theorem hasLoopGuard_of_antichain [Nonempty D.Surface] (hS : HasDomainAntichain D S) :
    HasLoopGuard D (range D.w) Q S := by
  intro x hx φ f hμ hf hw hpos q hq
  obtain ⟨ψ, hψ, h0⟩ := exists_zero_loop hμ hf
  refine (hS x hx x hx ψ φ 0 f 0 hψ hμ h0 hf (fun i => (hw _ (mem_range_self i)).symm)
    (fun p hp => ?_) q hq).symm
  obtain ⟨r, hr, e⟩ := exists_mem_eq_of_meetsEveryRegion hQ hf hp
  exact e ▸ hpos r hr

include hQ in
/-- **A strong antichain gives a guard** with nothing prescribed. -/
theorem hasLoopGuard_of_strongAntichain [Nonempty D.Surface]
    (hS : HasStrongDomainAntichain D S) : HasLoopGuard D ∅ Q S := by
  intro x hx φ f hμ hf _ hpos q hq
  obtain ⟨ψ, hψ, h0⟩ := exists_zero_loop hμ hf
  refine (hS x hx x hx ψ φ 0 f 0 hψ hμ h0 hf (fun p hp => ?_) q hq).symm
  obtain ⟨r, hr, e⟩ := exists_mem_eq_of_meetsEveryRegion hQ hf hp
  exact e ▸ hpos r hr

end Pair

section Waves

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} (hij : i ≠ j) (hil : i ≠ l)
  {Q : Set D.Surface}

/-- **Guards pass** to a pair whose loops come from those of a guarded one with their values. -/
theorem hasLoopGuard_of_passage (e : D.Generator i j ≃ D.Generator i l) {W : Set D.Surface}
    (hQj : ∀ p ∈ Q, p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j))
    (hQl : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve l) Q) (hWQ : W ⊆ Q)
    (hpass : ∀ (x y : D.Generator i j)
      (φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) (e x).1 (e y).1)
      (μ : ℤ) (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ μ →
      IsDomain (range ∘ D.curve i) (range ∘ D.curve l) φ f →
      ∃ (φ' : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 y.1)
        (f' : D.Surface → ℤ), IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ' μ ∧
        IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ' f' ∧ ∀ p ∈ Q, f' p = f p)
    {S : Set (D.Generator i j)} {S' : Set (D.Generator i l)} (hSS : ∀ x, e x ∈ S' → x ∈ S)
    (hS : HasLoopGuard (D.pair i j hij) W Q S) : HasLoopGuard (D.pair i l hil) W Q S' := by
  intro y hy φ f hμ hf hW hpos p hp
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨φ', f', hμ', hf', hQ'⟩ := hpass x x φ 0 f hμ hf
  have h0 := hS x (hSS x hy) φ' f' hμ' hf' (fun q hq => (hQ' q (hWQ hq)).trans (hW q hq))
    fun q hq => hQ' q hq ▸ hpos q hq
  obtain ⟨q, hq, e'⟩ := exists_mem_eq_of_meetsEveryRegion (D := D.pair i l hil) hQl hf hp
  rw [← e', ← hQ' q hq]
  exact h0 q (hQj q hq)

variable {K₀ : Set D.Surface} {G : Fin D.d → ℝ × ℝ → D.Surface} (hG : IsBandFamily K₀ G)
  {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1) (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v')
  (hj : D.curve j = bandCurve G v) (hl : D.curve l = bandCurve G v') (hjl : j ≠ l)
  (hQK : Q ⊆ K₀) (hoff : ∀ p ∈ Q, ∀ a k, p ∉ range (D.curve a k)) {ε : ℝ}

include hG hv hv' hne hj hl hjl hij hil hQK hoff in
/-- **Classes of discs pass along copies at a wave** with their index and their values. -/
theorem exists_class_of_waves {x x' : D.Generator i j} {y y' : D.Generator i l}
    {τ τ' : Equiv.Perm (Fin D.d)} {r r' s s' : Fin D.d → D.Surface}
    (hx : x.1 = SymmetricProductSpace.mk r) (hy : y.1 = SymmetricProductSpace.mk r')
    (hreg : ∀ k, HasWaveRegion' G (D.curve i) ε v v' k (τ k) (r k) (r' k))
    (hx' : x'.1 = SymmetricProductSpace.mk s) (hy' : y'.1 = SymmetricProductSpace.mk s')
    (hreg' : ∀ k, HasWaveRegion' G (D.curve i) ε v v' k (τ' k) (s k) (s' k))
    {φ : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) x.1 x'.1} {μ : ℤ}
    {f : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ)
    (hf : IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ f) :
    ∃ (φ' : WhitneyClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) y.1 y'.1)
      (f' : D.Surface → ℤ), IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ' μ ∧
        IsDomain (range ∘ D.curve i) (range ∘ D.curve l) φ' f' ∧ ∀ p ∈ Q, f' p = f p := by
  have hθ : SymmetricProductSpace.mk (topPoint G v v') ∈
      torus (range ∘ D.curve j) ∩ torus (range ∘ D.curve l) := by
    rw [hj, hl]
    exact ⟨⟨_, fun k => (Isotopy.topPoint_mem hG v v' k).1, rfl⟩,
      ⟨_, fun k => (Isotopy.topPoint_mem hG v v' k).2, rfl⟩⟩
  obtain ⟨ψ, g, hψ, hg, hg0⟩ := exists_class_of_waveRegions (D := D) (i := i) hG hv hv' hj hl hQK
    (θ := ⟨_, hθ⟩) rfl hoff τ hx hy hreg
  obtain ⟨ψ', g', hψ', hg', hg0'⟩ := exists_class_of_waveRegions (D := D) (i := i) hG hv hv' hj hl
    hQK (θ := ⟨_, hθ⟩) rfl hoff τ' hx' hy' hreg'
  exact exists_class_of_triangles (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.pair i j hij).crosses (D.pair j l hjl).crosses
    (D.pair i l hil).crosses (fun p hp => ⟨hoff p hp i, hoff p hp j, hoff p hp l⟩) x.2 hθ y.2 y'.2
    (exists_loop_of_waves (D := D) hG hv hv' hj hl hQK hne ⟨_, hθ⟩) hψ hψ' hg hg' hg0 hg0' hμ hf

end Waves

end FurtherTheory.FloerNaturality

end
