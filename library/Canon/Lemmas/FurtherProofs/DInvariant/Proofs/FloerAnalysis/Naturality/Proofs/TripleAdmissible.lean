import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.Lemmas.FloerAnalysis.ISO.CircleWitness
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound

/-!
# Admissible triples

Let `a`, `b`, `c` be three families on the surface and let the pairings of the pairs `(a, b)` and
`(a, c)` be one additive function of the coefficient on `a`, that of `(b, c)` being zero.  A sum
of three periodic domains either has a coefficient on `a`, and then finitely many points have to
show the values that the flavour asks for, or it is a periodic domain of `(b, c)` with pairing
zero, and an admissible pair `(b, c)` gives it both signs.

## Main definitions

* `FloerAnalysis.Isotopy.IsFlavourWitness f k V Q`: the values that the flavour asks for.
* `FloerAnalysis.Isotopy.IsPairingWitness f h F G b Q`: a witness of admissibility for one class.
-/

open Set Function Filter Topology

open scoped Manifold ContDiff

open HeegaardFloer (Flavour)

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open FurtherProofs.DInvariant

namespace Isotopy

open _root_.FloerAnalysis.Isotopy

open HeegaardFloer.CurveFamily

variable {X : Type*} [TopologicalSpace X] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The values `V` on `Q` are those that admissibility for the flavour asks of a domain with the
pairing `k`: one above half the pairing for a flavour with a negative level, and values of both
signs when the pairing is zero for the others. -/
def IsFlavourWitness (f : Flavour) (k : ℝ) (V : X → ℝ) (Q : Set X) : Prop :=
  ((-1 : ℤ) ∈ f.levels → ∀ n : ℕ, k = 2 * n → ∃ q ∈ Q, (n : ℝ) < V q) ∧
    ((-1 : ℤ) ∉ f.levels → k = 0 → (∃ q ∈ Q, 0 < V q) ∧ ∃ q ∈ Q, V q < 0)

/-- The set `Q` is a witness for one class: `h` is its pairing as a function of the coefficients
on the first family, and each lift with a coefficient there has the values that the flavour asks
for. -/
def IsPairingWitness (f : Flavour) (h : (ι → ℤ) →+ ℝ) (F : CutFamily X ι) (G : CutFamily X κ)
    (b Q : Set X) : Prop :=
  ∀ v u L, IsPeriodicLift F G b v u L → v ≠ 0 →
    IsFlavourWitness f (h v) (liftValue F G v u L) Q

variable {f : Flavour} {h : (ι → ℤ) →+ ℝ} {F : CutFamily X ι} {G : CutFamily X κ} {b Q : Set X}

omit [TopologicalSpace X] in
/-- Equal values on the witness serve alike. -/
theorem IsFlavourWitness.congr {k : ℝ} {V V' : X → ℝ} (hV : IsFlavourWitness f k V Q)
    (he : ∀ q ∈ Q, V' q = V q) : IsFlavourWitness f k V' Q :=
  ⟨fun hf n hn => (hV.1 hf n hn).imp fun q hq => ⟨hq.1, by rw [he q hq.1]; exact hq.2⟩,
    fun hf hk => ⟨(hV.2 hf hk).1.imp fun q hq => ⟨hq.1, by rw [he q hq.1]; exact hq.2⟩,
      (hV.2 hf hk).2.imp fun q hq => ⟨hq.1, by rw [he q hq.1]; exact hq.2⟩⟩⟩

/-- **Witnesses follow isotopies of the second family** which fix the base points and the
witness. -/
theorem IsPairingWitness.move {e : unitInterval → X ≃ₜ X}
    (he : Continuous fun p : unitInterval × X => e p.1 p.2) (he0 : ∀ x, e 0 x = x)
    (hfix : ∀ y ∈ b ∪ Q, ∀ t, e t y = y) (hw : IsPairingWitness f h F G b Q) :
    IsPairingWitness f h F (G.comap (e 1)) b Q := by
  intro v u L hL hv
  have hF : F.comap (Homeomorph.refl X) = F := F.comap_eq_self fun _ => rfl
  obtain ⟨L', hL', hval⟩ := exists_periodicLift_move (e := fun _ => Homeomorph.refl X) (F := F)
    (G := G) continuous_snd he (fun y hy t => ⟨rfl, hfix y (Or.inl hy) t⟩) 1 0 (by rwa [hF])
  rw [hF, G.comap_eq_self he0] at hL'
  refine (hw v u L' hL' hv).congr fun q hq => ?_
  have := hval q fun t => ⟨rfl, hfix q (Or.inr hq) t⟩
  rw [hF, G.comap_eq_self he0] at this
  exact this.symm

end Isotopy

namespace Isotopy

open _root_.FloerAnalysis.Isotopy

open HeegaardFloer.CurveFamily FloerAnalysis.MOV

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {n : ℕ} {M : Type} [TopologicalSpace M] {ι : X → M}
  {f : Flavour} {h : (Fin n → ℤ) →+ ℝ}

omit [CompactSpace X] [ConnectedSpace X] in
/-- A pair of families with the crossing charts of their crossings. -/
theorem exists_crossingCharts {a b : Fin n → Circle → X} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {F G : CutFamily X (Fin n)}
    (hF : F.union = Manifold3.circleSet a) (hG : G.union = Manifold3.circleSet b) :
    ∀ p ∈ F.union ∩ G.union, ∃ e, Manifold3.IsCrossingChart univ F.union G.union p e := by
  intro p hp
  rw [hF, hG] at hp ⊢
  exact exists_isCrossingChart_of_crosses ha hb hab hp

omit [CompactSpace X] [ConnectedSpace X] in
/-- A periodic domain in the manifold is a lift on the surface. -/
theorem exists_lift_of_domain (hι : IsEmbedding ι) {a b : Fin n → Circle → X}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b) {F G : CutFamily X (Fin n)}
    (hF : F.union = Manifold3.circleSet a) (hG : G.union = Manifold3.circleSet b) {w : X}
    (hw : w ∉ F.union ∪ G.union) {φ : M → ℤ}
    (hφ : Manifold3.IsPeriodicDomain (range ι) (Manifold3.circleSet fun i => ι ∘ a i)
      (Manifold3.circleSet fun i => ι ∘ b i) {ι w} φ) :
    ∃ v u L, IsPeriodicLift F G {w} v u L ∧
      ∀ x ∉ F.union ∪ G.union, liftValue F G v u L x = φ (ι x) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  rw [← image_univ, Manifold3.circleSet_comp, Manifold3.circleSet_comp, ← image_singleton,
    ← hF, ← hG] at hφ
  exact exists_periodicLift_of_isPeriodicDomain (singleton_subset_iff.2 hw) (hφ.comp hι)
    (exists_crossingCharts ha hb hab hF hG)

end Isotopy

end FurtherProofs.DInvariant.FloerAnalysis

end
