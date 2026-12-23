/-
The plumbing tree of a knot of the 3-sphere is unimodular.
-/
import Canon.GukovManolescu.PlumbedKnot
import Canon.Lemmas.CGP.SurgeryClass
import Canon.Lemmas.GukovManolescu.AttachChain
import Canon.Lemmas.GukovManolescu.PushedKnot
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Unimodular linking matrices

A surgery on a framed link of the 3-sphere that gives a simply connected manifold has a linking
matrix of determinant `± 1`: a prime dividing the determinant gives values on the meridians with
all relations modulo it, hence a first cohomology class that is not zero. So the plumbing graph
of a plumbed knot of the 3-sphere, which is a tree, has determinant `± 1`.

## Main results

* `Manifold3.IsSurgeryMap.isUnit_det_linkingMatrix`
* `Plumbing.IsPlumbedKnot.isTree`
* `Plumbing.IsPlumbedKnot.isUnit_det_linkingMatrix`
-/

noncomputable section

open scoped Manifold ContDiff
open Metric FundamentalGroup

universe u

namespace Manifold3

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {T : Knot.Tube L} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The linking matrix of a framed link with simply connected surgery has determinant `± 1`. -/
theorem IsSurgeryMap.isUnit_det_linkingMatrix [SimplyConnectedSpace M]
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 o φ) :
    IsUnit (L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1).det := by
  set B := L.linkingMatrix fun i => (T.corePair i).sphereLinkingNumber 0 1
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hd
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hd
  have : Fact p.Prime := ⟨hp⟩
  have h0 : ((Int.castRingHom (ZMod p)).mapMatrix B).det = 0 := by
    rw [← RingHom.map_det, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.2 hdvd
  obtain ⟨β, hβ0, hβ⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨c, hc⟩ := hφ.exists_class_of_sum_linkingMatrix_eq_zero β fun j => by
    simpa [Matrix.mulVec, dotProduct, zsmul_eq_mul, RingHom.mapMatrix_apply] using congrFun hβ j
  refine hβ0 (funext fun i => ?_)
  obtain ⟨-, -, -, -, -, he, -⟩ := hφ
  obtain ⟨ℓ, hℓ, hℓ'⟩ := T.exists_meridianCurve i
  let f : C(L.complement, M) := ⟨fun y => φ y, he.continuous⟩
  have hr := (representsLoop_fromPath _ ℓ hℓ').map f
  rw [← hc i (f.comp ℓ) fun z => congrArg φ (hℓ z), Pi.zero_apply,
    evalLoop_circleLoop_eq_of_representsLoop c hr,
    Subsingleton.elim (FundamentalGroup.map f _ _) 1, ofMul_one, map_zero]

end Manifold3

namespace Plumbing

variable {s : ℕ}

/-- If a graph with a chain of one vertex attached is a tree, so is the graph. -/
theorem Graph.isTree_of_attachChain {Γ : Graph s} {v : Fin s} {k : Fin 1 → ℤ}
    (h : (Γ.attachChain v k).graph.IsTree) : Γ.graph.IsTree := by
  have hadj : ∀ a b, (Γ.attachChain v k).graph.Adj a b →
      Fin.append id (fun _ : Fin 1 => v) a = Fin.append id (fun _ : Fin 1 => v) b ∨
        Γ.graph.Adj (Fin.append id (fun _ : Fin 1 => v) a)
          (Fin.append id (fun _ : Fin 1 => v) b) := by
    intro a b hab
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left j =>
        rw [Graph.adj_attachChain_castAdd_castAdd] at hab
        exact Or.inr (by simpa using hab)
      | right j =>
        rw [Graph.adj_attachChain_castAdd_natAdd] at hab
        exact Or.inl (by simp [hab.1])
    | right i =>
      induction b using Fin.addCases with
      | left j =>
        rw [SimpleGraph.adj_comm, Graph.adj_attachChain_castAdd_natAdd] at hab
        exact Or.inl (by simp [hab.1])
      | right j => exact Or.inl (by simp)
  have : Nonempty (Fin s) := ⟨v⟩
  refine ⟨⟨fun i j => ?_⟩, h.isAcyclic.comap
    ⟨Fin.castAdd 1, fun hab => (Graph.adj_attachChain_castAdd_castAdd ..).2 hab⟩
    (Fin.castAdd_injective _ _)⟩
  obtain ⟨w⟩ := h.connected.preconnected (Fin.castAdd 1 i) (Fin.castAdd 1 j)
  have key : ∀ {a b}, (Γ.attachChain v k).graph.Walk a b →
      Γ.graph.Reachable (Fin.append id (fun _ : Fin 1 => v) a)
        (Fin.append id (fun _ : Fin 1 => v) b) := by
    intro a b w
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a c b hac _ ih =>
      rcases hadj a c hac with e | e
      · exact e ▸ ih
      · exact e.reachable.trans ih
  simpa using key w

variable {Γ : Graph s} {v : Fin s}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The plumbing graph of the fibre over a vertex, a plumbed knot, is a tree. -/
theorem IsPlumbedKnot.isTree (h : IsPlumbedKnot (Γ.attachChain v ![0]) (Fin.last s) K) :
    Γ.graph.IsTree := by
  obtain ⟨L, T, φ, ⟨hL, -⟩, -⟩ := h
  exact Graph.isTree_of_attachChain hL.1.1

/-- The linking matrix of the vertices other than the distinguished one of a plumbed knot of the
3-sphere has determinant `± 1`. -/
theorem IsPlumbedKnot.isUnit_det_submatrix {G : Graph (s + 1)} {v₀ : Fin (s + 1)}
    (h : IsPlumbedKnot G v₀ K) :
    IsUnit (G.linkingMatrix.submatrix v₀.succAbove v₀.succAbove).det := by
  obtain ⟨L, T, φ, ⟨⟨-, hw⟩, -, hM, hφ⟩, -⟩ := h
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hdet := hφ.isUnit_det_linkingMatrix
  rw [show G.linkingMatrix.submatrix v₀.succAbove v₀.succAbove =
    (G.deleteVertex v₀).linkingMatrix from ?_, ← hM]
  · convert hdet using 4 with i
    rw [Knot.Tube.corePair_congr (T := T) (T' := T.sublink v₀.succAboveEmb) (i := v₀.succAbove i)
      (i' := i) fun _ => rfl]
    exact (hw _).symm
  · ext i j
    simp only [Graph.linkingMatrix, Graph.deleteVertex, Matrix.submatrix_apply, Matrix.of_apply, Function.comp_apply,
      SimpleGraph.comap_adj, (Fin.succAbove_right_injective (p := v₀)).eq_iff]
    classical exact if_congr Iff.rfl rfl (if_congr Iff.rfl rfl rfl)

/-- The linking matrix of the plumbing graph of a fibre over a vertex that is a plumbed knot of
the 3-sphere has determinant `± 1`. -/
theorem IsPlumbedKnot.isUnit_det_linkingMatrix
    (h : IsPlumbedKnot (Γ.attachChain v ![0]) (Fin.last s) K) :
    IsUnit Γ.linkingMatrix.det := by
  convert h.isUnit_det_submatrix using 2
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_last, Graph.linkingMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos rfl]
    exact (Graph.weight_attachChain_castAdd ..).symm
  · rw [if_neg hij, if_neg (fun e => hij (Fin.castSucc_injective _ e))]
    classical
    exact if_congr (Graph.adj_attachChain_castAdd_castAdd ..).symm rfl rfl

end Plumbing

end
