/-
Common eigenvectors of the operators of surfaces in instanton homology.
-/
import Canon.Lemmas.InstantonFloer.Admissible.MapOperator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Algebra
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Finite
import Canon.Lemmas.FurtherProofs.InstantonKnot.Laws
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Fold
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Weights of instanton homology

The operators of the surfaces in a closed three-manifold and that of a point commute.  So every
subspace of instanton homology that they keep contains a common eigenvector.  Its eigenvalues are an
additive function of the surfaces.

## Main definitions

* `FurtherProofs.InstantonKnot.IsOddSurface.marked`: a manifold with a surface on which the bundle
  is odd, as a marked manifold.
* `FurtherProofs.InstantonKnot.IsWeight`

## Main results

* `FurtherProofs.InstantonKnot.IsWeight.isAdditive`
* `FurtherProofs.InstantonKnot.Laws.exists_isWeight`
-/

noncomputable section

open Set Function Module
open InstantonFloer.Admissible
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- Commuting operators have a common eigenvector in each subspace that they keep. -/
theorem exists_mem_maxGenEigenspace {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {f : ι → End ℂ V} (hf : ∀ i j, Commute (f i) (f j))
    {W : Submodule ℂ V} (hW : ∀ i, ∀ x ∈ W, f i x ∈ W) (h0 : W ≠ ⊥) :
    ∃ (χ : ι → ℂ), ∃ x ∈ W, x ≠ 0 ∧ ∀ i, x ∈ End.maxGenEigenspace (f i) (χ i) := by
  have h1 := End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun i => (f i).restrict (hW i)) (fun i j _ => LinearMap.ext fun x => Subtype.ext
      (DFunLike.congr_fun (hf i j) (x : V))) fun i => End.iSup_maxGenEigenspace_eq_top _
  have := Submodule.nontrivial_iff_ne_bot.2 h0
  obtain ⟨χ, hχ⟩ : ∃ χ : ι → ℂ, ⨅ i, End.maxGenEigenspace ((f i).restrict (hW i)) (χ i) ≠ ⊥ := by
    by_contra h
    push Not at h
    rw [iSup_congr h, iSup_bot] at h1
    exact bot_ne_top h1
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hχ
  refine ⟨χ, x, x.2, fun h => hx0 (Subtype.ext h), fun i => ?_⟩
  have h2 := (Submodule.mem_iInf _).1 hx i
  rwa [End.maxGenEigenspace, End.genEigenspace_restrict] at h2

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The angular form of a map to the circle vanishes only where the map is critical. -/
theorem _root_.FurtherProofs.PropertyP.IsCircleMap.angularForm_ne_zero {θ : N → ℂ}
    (hθ : IsCircleMap θ) {y : N} (h : mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y ≠ 0) :
    Manifold.angularForm (𝓡 3) θ y ≠ 0 := by
  intro h0
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) θ y
  refine h (ContinuousLinearMap.ext fun v => ?_)
  have h1 : (2 * Real.pi)⁻¹ * (conj (θ y) * L v).im = 0 := DFunLike.congr_fun h0 fun _ => v
  have h2 := re_conj_mul_eq_zero hθ.norm_eq_one
    (hθ.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ y).hasMFDerivAt v
  have h3 : conj (θ y) * L v = 0 :=
    Complex.ext h2 ((mul_eq_zero.1 h1).resolve_left (by positivity))
  exact (mul_eq_zero.1 h3).resolve_left
    ((map_ne_zero _).2 (norm_pos_iff.1 (hθ.norm_eq_one y ▸ one_pos)))

variable [IsManifold (𝓡 3) ∞ N] {w : Set N} {K : (N → ℂ) → ℂ}

/-- A manifold with a surface on which the bundle is odd, as a marked manifold. -/
def IsOddSurface.marked [T2Space N] [CompactSpace N] [ConnectedSpace N] {θ : N → ℂ} {g : ℕ}
    (h : IsOddSurface w θ g) (o : Manifold.Orientation (𝓡 3) N) : Marked where
  Y := N
  orientation := o
  surface := θ
  contMDiff_surface := h.contMDiff
  norm_surface := h.norm_eq_one
  regular_surface y hy := h.angularForm_ne_zero (h.mfderiv_ne_zero y hy)
  grading := θ
  contMDiff_grading := h.contMDiff
  norm_grading := h.norm_eq_one
  curve := w
  isTransverseCurve := h.isTransverseCurve
  odd_ncard := h.odd_ncard
  genus := g

/-- The function `K` gives the eigenvalues of the operators of surfaces on a common eigenvector in
the instanton homology of a closed manifold, on which that of a point has the eigenvalue `2`.  The
bundle is odd on some surface. -/
def IsWeight (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) N) (w : Set N)
    (K : (N → ℂ) → ℂ) : Prop :=
  (∃ θ g, IsOddSurface w θ g) ∧ ∃ (_ : T2Space N) (_ : CompactSpace N) (a : FloerData o w)
    (d : OrientationData a) (x : d.homology), x ≠ 0 ∧ x ∈ End.maxGenEigenspace d.muPoint 2 ∧
      ∀ θ, IsCircleMap θ → x ∈ End.maxGenEigenspace (d.muOfMap θ) (K θ)

/-- The eigenvalue of an operator on a vector is unique. -/
theorem eq_of_mem_maxGenEigenspace {V : Type*} [AddCommGroup V] [Module ℂ V] {f : End ℂ V} {x : V}
    (hx : x ≠ 0) {a b : ℂ} (ha : x ∈ End.maxGenEigenspace f a) (hb : x ∈ End.maxGenEigenspace f b) :
    a = b :=
  by_contra fun h => hx (Submodule.disjoint_def.1 (f.disjoint_genEigenspace h _ _) x ha hb)

section Closed

variable [ConnectedSpace N] {o : Manifold.Orientation (𝓡 3) N} (L : Laws)
include L

/-- **Weights are additive.** -/
theorem IsWeight.isAdditive (h : IsWeight N o w K) : IsAdditive K := by
  obtain ⟨⟨θ, g, hθ⟩, _, _, a, d, x, hx, -, hK⟩ := h
  have hmu := L.isAdditive_mu (A := hθ.marked o) d
  refine ⟨fun {E E'} hE hE' => ?_, fun {f} hf => ?_⟩
  · have h1 := hK _ (hE.mul hE')
    rw [show d.muOfMap (fun x => E x * E' x) = d.muOfMap E + d.muOfMap E' from hmu.mul hE hE'] at h1
    exact eq_of_mem_maxGenEigenspace hx h1 (mem_maxGenEigenspace_add
      (L.commute_mu (A := hθ.marked o) d hE hE') (hK _ hE) (hK _ hE'))
  · have h1 := hK _ (.exp hf)
    rw [show d.muOfMap (fun x => Complex.exp (f x * Complex.I)) = 0 from hmu.exp hf] at h1
    exact eq_of_mem_maxGenEigenspace hx h1 ((End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩)

/-- **Each part that the operators keep has a weight.** -/
theorem Laws.exists_isWeight_of_le [T2Space N] [CompactSpace N] {θ : N → ℂ} {g : ℕ}
    (hθ : IsOddSurface w θ g) {a : FloerData o w} (d : OrientationData a)
    {W : Submodule ℂ d.homology} (hW : ∀ E, IsCircleMap E → ∀ x ∈ W, d.muOfMap E x ∈ W)
    (h2 : W ≤ End.maxGenEigenspace d.muPoint 2) (h0 : W ≠ ⊥) :
    ∃ K, IsWeight N o w K ∧ ∀ E, IsCircleMap E → ∀ z, W ≤ End.maxGenEigenspace (d.muOfMap E) z →
      K E = z := by
  have : FiniteDimensional ℂ d.homology :=
    Marked.finiteDimensional_homology (A := hθ.marked o) d
  obtain ⟨χ, x, hx, hx0, hχ⟩ := exists_mem_maxGenEigenspace
    (f := fun E : {E : N → ℂ // IsCircleMap E} => d.muOfMap E)
    (fun E E' => L.commute_mu (A := hθ.marked o) d E.2 E'.2) (fun E => hW E E.2) h0
  classical
  let K : (N → ℂ) → ℂ := fun E => if h : IsCircleMap E then χ ⟨E, h⟩ else 0
  have hK : ∀ E, IsCircleMap E → x ∈ End.maxGenEigenspace (d.muOfMap E) (K E) := fun E hE => by
    rw [show K E = χ ⟨E, hE⟩ from dif_pos hE]
    exact hχ ⟨E, hE⟩
  exact ⟨K, ⟨⟨θ, g, hθ⟩, ‹_›, ‹_›, a, d, x, hx0, h2 hx, hK⟩, fun E hE z hz =>
    eq_of_mem_maxGenEigenspace hx0 (hK E hE) (hz hx)⟩

/-- **Each eigenvalue belongs to a weight.** -/
theorem Laws.exists_isWeight [T2Space N] [CompactSpace N] {θ : N → ℂ} {g : ℕ}
    (hθ : IsOddSurface w θ g) {a : FloerData o w} (d : OrientationData a) {E : N → ℂ}
    (hE : IsCircleMap E) {z : ℂ}
    (h : End.maxGenEigenspace (d.muOfMap E) z ⊓ End.maxGenEigenspace d.muPoint 2 ≠ ⊥) :
    ∃ K, IsWeight N o w K ∧ K E = z := by
  obtain ⟨K, hK, h1⟩ := L.exists_isWeight_of_le hθ d
    (W := End.maxGenEigenspace (d.muOfMap E) z ⊓
        End.maxGenEigenspace d.muPoint 2) (fun E' hE' x hx =>
    ⟨End.mapsTo_maxGenEigenspace_of_comm (L.commute_mu (A := hθ.marked o) d hE hE') z hx.1,
      End.mapsTo_maxGenEigenspace_of_comm (L.commute_muPoint (A := hθ.marked o) d hE').symm 2
        hx.2⟩) inf_le_right h
  exact ⟨K, hK, h1 E hE z inf_le_left⟩

end Closed

end FurtherProofs.InstantonKnot
