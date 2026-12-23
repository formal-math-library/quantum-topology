/-
The rigid parts of the standard cobordism which belongs to the vertices of a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.StandardCobordism
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.Proofs.TubedCobordism
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.RigidBalls

/-!
# Rigid parts of standard cobordisms

The collars round the vertices of a three-orbifold have a standard cobordism.  Off its static part
flat connections are rigid.

## Main results

* `FurtherProofs.Orbifold.Join.IsStandardCobordism.isTwistedAt_glued`: the bundle over the part
  which is glued in.
* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_hasRigidParts`: **the rigid parts.**
* `FurtherProofs.Orbifold.Join.IsStandardCobordism.exists_hasRigidParts_reverse`: those of the
  cobordism back.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.WebHomology (Turnover)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

namespace Join.IsStandardCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y Y' : Type}
  [TopologicalSpace Y] [OrbifoldSpace I Y] [TopologicalSpace Y'] [OrbifoldSpace I Y']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {S : Type}
  [TopologicalSpace S] [OrbifoldSpace I' S] {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
  [FiniteDimensional ℝ E₄] {H₄ : Type*} [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄}
  [I₄.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I₄ N] {n : ℕ}
  {T : MetricFrame I Y (n + 1)} {T' : MetricFrame I Y' (n + 1)} {TS : MetricFrame I' S n}
  {TN : MetricFrame I₄ N (n + 2)} {G : QuaternionBundle TS} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F₄ : QuaternionBundle TN} {u : Bool → OpenPartialHomeomorph (ℝ × S) Y}
  {v : Bool → OpenPartialHomeomorph (ℝ × S) Y'} {Ψ : Y ≃ Y'}
  {m : Bool → ℝ × S → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {j : OpenPartialHomeomorph (ℝ × Y) N}
  {k : OpenPartialHomeomorph (ℝ × ℝ × S) N} {a : OpenPartialHomeomorph (ℝ × Y) N}
  {d : OpenPartialHomeomorph (ℝ × Y') N} (h : IsStandardCobordism G F F' F₄ u v Ψ m j k a d)
include h

/-- The bundle over the part which is glued in is twisted where the given one is. -/
theorem isTwistedAt_glued {p : ℝ × ℝ × S} (hp : G.IsTwistedAt p.2.2) : F₄.IsTwistedAt (k p) := by
  obtain ⟨l, -, hl, -⟩ := h.exists_isCovered_glued
  have h1 : p ∈ k.source := h.isCobordism.source_right ▸ mem_univ p
  refine hl.symm.isTwistedAt (k.map_source h1) ?_
  rw [k.left_inv h1]
  exact (hp.cylinder p.2.1).cylinder p.1

end Join.IsStandardCobordism

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [OrbifoldSpace I M] {T₄ T₁ : MetricFrame I M 4} {F₄ : QuaternionBundle T₄}
  {F₁ : QuaternionBundle T₁} {κ : Type*} {L : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {W : F₁.Ends L ε}
  {τ : (M → FormSpace) → M → FormSpace} {N : SliceDatum (𝓡 3)} {ι : Type}
  {φ : Bool × ι → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
    (EuclideanSpace ℝ (Fin 3)) (Cover (𝓡 3) N.Slice) ∞} {R : Bool × ι → ℝ}
  {u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Turnover) N.Slice} {r : ℝ → ℝ}
  [OrbifoldSpace (𝓡 2) (Σ _ : ι, Turnover)] {S : MetricFrame (𝓡 2) (Σ _ : ι, Turnover) 2}
  {S₀ : MetricFrame (𝓡 2) Turnover 2} {G : QuaternionBundle S} {Y' : Type} [TopologicalSpace Y']
  [OrbifoldSpace (𝓡 3) Y'] {T' : MetricFrame (𝓡 3) Y' 3} {F' : QuaternionBundle T'}
  {v : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Turnover) Y'} {Ψ : N.Slice ≃ Y'}
  {q : Bool → ℝ × (Σ _ : ι, Turnover) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {j₁ j : OpenPartialHomeomorph (ℝ × N.Slice) M}
  {k : OpenPartialHomeomorph (ℝ × ℝ × Σ _ : ι, Turnover) M}
  {a : OpenPartialHomeomorph (ℝ × N.Slice) M} {d : OpenPartialHomeomorph (ℝ × Y') M}
  {O K : Set N.Slice} {e : Bool → κ} {i : ∀ b, N.Slice → (L (e b)).Slice}
  {γ : ℝ → ℝ} {f : Bool} {p : OpenPartialHomeomorph (L (e f)).Slice Y'}

/-- **The rigid parts of a standard cobordism** for the collars round the vertices. -/
theorem Join.IsStandardCobordism.exists_hasRigidParts
    (h : IsStandardCobordism G N.bundle F' F₄ u v Ψ q j k a d)
    (h₁ : F₄.AgreesAlong F₁.toMetricBundle (.refl M)) (hu : N.bundle.AreVertexCollars φ R u r)
    (hS : ∀ i, S₀.IsPositive S (summand (fun _ => Turnover) i))
    (hG : ∀ p, (lift p : Cover (𝓡 2) (Σ _ : ι, Turnover)) ∉ regular → G.IsTwistedAt p)
    (ht : ∀ y ∈ singularSet (𝓡 3) N.Slice, N.bundle.IsTwistedAt y)
    (hW : W.HasStaticPart τ N j₁ O K e i)
    (hK : K = (⋃ k, (fun z => (proj (φ k z) : N.Slice)) '' ball 0 (R k / 2) ∪
      (collarPart u k).target)ᶜ)
    (hO : O = (⋃ k, (fun z => (proj (φ k z) : N.Slice)) '' ball 0 (R k / 2) ∪
      collarPart u k '' {p | -1 ≤ cond k.1 1 (-1) * p.1})ᶜ)
    (hγ : Surjective γ) (hj : ∀ t y, j₁ (t, y) = j (γ t, y)) (hp : p.source = univ)
    (hpF : (L (e f)).bundle.AgreesAlong F'.toMetricBundle p) (hp' : IsClosed p.target)
    (hpi : ∀ y ∈ O, p (i f y) = Ψ y) : ∃ Z : ι → Set M, W.HasRigidParts j₁ K (e f) Z := by
  have hjF := h.agreesAlong.trans h₁
  have hk := h.isPositive_glued.trans h₁.isPositive
  rw [OpenPartialHomeomorph.trans_refl] at hjF hk
  have hM := h.isCobordism.isTubed (hu.areCollared h.isPair) h.isPair
  refine hu.hasRigidParts h.toIsFrameCrossing hS hG ((h.exists_isCovered true).imp fun _ h => h.2.1)
    ht hW hM hK hO hγ hj hjF (fun m => (hS m).prod_refl.prod_refl.trans hk) (fun m p hp => ?_) hp
    hpF hp' hpi
  exact h₁.isCovered.symm.isTwistedAt (mem_univ _) (h.isTwistedAt_glued (hG _ fun h7 =>
    hp (((hS m).lift_mem_regular_iff (mem_univ p.2.2)).1 h7)))

/-- **The rigid parts of the cobordism back** from the crossing. -/
theorem Join.IsStandardCobordism.exists_hasRigidParts_reverse [Finite ι] [Nonempty ι]
    {j a : OpenPartialHomeomorph (ℝ × Y') M} {d : OpenPartialHomeomorph (ℝ × N.Slice) M}
    (h : IsStandardCobordism G F' N.bundle F₄ v u Ψ.symm q j k a d)
    (h₁ : F₄.AgreesAlong F₁.toMetricBundle (.refl M)) (hu : N.bundle.AreVertexCollars φ R u r)
    (hS : ∀ i, S₀.IsPositive S (summand (fun _ => Turnover) i))
    (hG : ∀ p, (lift p : Cover (𝓡 2) (Σ _ : ι, Turnover)) ∉ regular → G.IsTwistedAt p)
    (ht : ∀ y ∈ singularSet (𝓡 3) N.Slice, N.bundle.IsTwistedAt y)
    (hW : W.HasStaticPart τ N j₁ O K e i)
    (hK : K = (⋃ k, (fun z => (proj (φ k z) : N.Slice)) '' ball 0 (R k / 2) ∪
      (collarPart u k).target)ᶜ)
    (hO : O = (⋃ k, (fun z => (proj (φ k z) : N.Slice)) '' ball 0 (R k / 2) ∪
      collarPart u k '' {p | -1 ≤ cond k.1 1 (-1) * p.1})ᶜ)
    (hγ : Surjective γ) (hj : ∀ t y, j₁ (t, y) = j (γ t, Ψ y)) (hp : p.source = univ)
    (hpF : (L (e f)).bundle.AgreesAlong F'.toMetricBundle p) (hp' : IsClosed p.target)
    (hpi : ∀ y ∈ O, p (i f y) = Ψ y) : ∃ Z : ι → Set M, W.HasRigidParts j₁ K (e f) Z := by
  obtain ⟨r₁, r₂, hc, -⟩ := h.exists_isCoveredCrossing
  have hc := hc.symm
  have hΨ : IsFrameCrossing S N.frame T' u v Ψ := hc.isFrameCrossing
  have : Nonempty N.Slice := ⟨u true (0, ⟨Classical.arbitrary ι, Classical.arbitrary _⟩)⟩
  obtain ⟨i₀, hi₀, hi₀Ψ, hi₀F⟩ := MetricBundle.exists_agreesAlong_of_agreesAt
    hΨ.isPair.isOpen_compl_middles Ψ.injective.injOn fun _ => hc.agreesAt
  have hjF := ((hi₀F.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id fun t _ =>
    (deriv_id t).symm ▸ one_pos).trans h.agreesAlong).trans h₁
  have hk := h.isPositive_glued.trans h₁.isPositive
  rw [OpenPartialHomeomorph.trans_refl] at hjF hk
  have hM := h.isCobordism.isTubed_reverse (hu.areCollared hΨ.isPair) hΨ.isPair hΨ.isPair'
    hΨ.apply_of_nonpos hΨ.apply_of_pos hi₀ fun y _ => hi₀Ψ y
  refine hu.hasRigidParts hΨ hS hG ⟨_, hc.symm.isCovered true⟩ ht hW hM hK hO hγ
    (fun t y => (hj t y).trans (congrArg (fun y => j (γ t, y)) (hi₀Ψ y).symm)) hjF
    (fun m => (hS m).prod_refl.prod_refl.trans hk) (fun m p hp => ?_) hp hpF hp' hpi
  exact h₁.isCovered.symm.isTwistedAt (mem_univ _) (h.isTwistedAt_glued (hG _ fun h7 =>
    hp (((hS m).lift_mem_regular_iff (mem_univ p.2.2)).1 h7)))

end FurtherProofs.Orbifold
