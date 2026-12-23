/-
The singular cochain of a two-cocycle of the fundamental group.
-/
import Canon.Lemmas.Goldman.Symplectic.FundamentalChain
import Canon.Lemmas.FurtherProofs.UniversalPairing.Peripheral

/-!
# Two-cocycles of the fundamental group on singular chains

A two-cocycle `b` of the fundamental group of a path connected space gives a singular two-cocycle
of the space: a singular triangle has the value of `b` on the loops of its first and its last
edge, closed up by chosen paths.  A continuous map compares the loops of a singular triangle with
the loops of its image, when the chosen paths are compatible.

## Main results

* `UniversalPairing.singularCoboundary_edgePair`: the singular cochain of a two-cocycle is a
  cocycle.
* `UniversalPairing.edgePair_singularSimplexMap`: the loops of the image of a singular triangle.
-/

open CategoryTheory Simplicial AlgebraicTopology MulOpposite Goldman

noncomputable section

namespace UniversalPairing

section Cochain

variable {A : Type} [TopologicalSpace A] [PathConnectedSpace A] {a : A} (q : ∀ y, Path a y)
  {M : Type} [AddCommGroup M]

/-- **The singular cochain of a two-cocycle is a cocycle.** -/
theorem singularCoboundary_edgePair
    {b : (FundamentalGroup A a)ᵐᵒᵖ → (FundamentalGroup A a)ᵐᵒᵖ → M}
    (hb : ∀ x y z, b y z + b x (y * z) = b (x * y) z + b x y) :
    singularCoboundary ℤ A M 2 (fun τ => b (edgePair q τ).1 (edgePair q τ).2) = 0 := by
  funext σ
  let X : SSet := TopCat.toSSet.obj (TopCat.of A)
  have h22 : X.δ 2 (X.δ 3 σ) = X.δ 2 (X.δ 2 σ) :=
    X.δ_comp_δ_apply (n := 1) (i := 2) (j := 2) le_rfl σ
  have h12 : X.δ 0 (X.δ 3 σ) = X.δ 2 (X.δ 0 σ) :=
    X.δ_comp_δ_apply (n := 1) (i := 0) (j := 2) (by decide) σ
  have h23 : X.δ 0 (X.δ 1 σ) = X.δ 0 (X.δ 0 σ) :=
    X.δ_comp_δ_apply (n := 1) (i := 0) (j := 0) le_rfl σ
  have h02 : X.δ 1 (X.δ 3 σ) = X.δ 2 (X.δ 1 σ) :=
    X.δ_comp_δ_apply (n := 1) (i := 1) (j := 2) (by decide) σ
  have h13 : X.δ 0 (X.δ 2 σ) = X.δ 1 (X.δ 0 σ) :=
    X.δ_comp_δ_apply (n := 1) (i := 0) (j := 1) (by decide) σ
  have e02 : edgeLoop q (X.δ 2 (X.δ 1 σ)) =
      edgeLoop q (X.δ 2 (X.δ 2 σ)) * edgeLoop q (X.δ 2 (X.δ 0 σ)) := by
    rw [← h02, ← h22, ← h12]
    exact edgeLoop_triangle q (X.δ 3 σ)
  have e13 : edgeLoop q (X.δ 0 (X.δ 2 σ)) =
      edgeLoop q (X.δ 2 (X.δ 0 σ)) * edgeLoop q (X.δ 0 (X.δ 0 σ)) := by
    rw [h13]
    exact edgeLoop_triangle q (X.δ 0 σ)
  have hc := hb (edgeLoop q (X.δ 2 (X.δ 2 σ))) (edgeLoop q (X.δ 2 (X.δ 0 σ)))
    (edgeLoop q (X.δ 0 (X.δ 0 σ)))
  rw [← e02, ← e13] at hc
  show ∑ i : Fin 4, ((-1) ^ (i : ℕ) : ℤ) •
    b (edgeLoop q (X.δ 2 (X.δ i σ))) (edgeLoop q (X.δ 0 (X.δ i σ))) = 0
  rw [Fin.sum_univ_four, h22, h12, h23]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, h3]
  norm_num
  rw [← sub_eq_zero.2 hc]
  abel

end Cochain

section Map

variable {S A : Type} [TopologicalSpace S] [TopologicalSpace A] (f : C(S, A)) {x : S} {a : A}
  (γ : Path a (f x))

/-- The loop of the image of a path, when the paths chosen at the image of the two ends are the
images of the chosen paths. -/
theorem closedUp_map (q : ∀ y, Path x y) (q' : ∀ z, Path a z) {y z : S} (p : Path y z)
    (hy : q' (f y) = γ.trans ((q y).map f.continuous))
    (hz : q' (f z) = γ.trans ((q z).map f.continuous)) :
    closedUp q' (p.map f.continuous) = peripheral f γ (closedUp q p) := by
  unfold closedUp
  rw [hy, hz]
  change _ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    (γ.trans ((((q y).trans (p.trans (q z).symm)).map f.continuous).trans γ.symm)))
  simp only [Path.map_trans, Path.map_symm, Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc]

/-- The loop of the image of a singular edge. -/
theorem edgeLoop_singularSimplexMap (q : ∀ y, Path x y) (q' : ∀ z, Path a z)
    (hq : ∀ y, q' (f y) = γ.trans ((q y).map f.continuous))
    (e : (TopCat.toSSet.obj (TopCat.of S)) _⦋1⦌) :
    edgeLoop q' (singularSimplexMap 1 f e) = op (peripheral f γ (edgeLoop q e).unop) := by
  refine congrArg op ?_
  refine (closedUp_congr q' (Hurewicz.simplexPath (singularSimplexMap 1 f e))
    ((Hurewicz.simplexPath e).map f.continuous) fun t => rfl).trans ?_
  exact closedUp_map f γ q q' _ (hq _) (hq _)

/-- The loops of the first and of the last edge of the image of a singular triangle. -/
theorem edgePair_singularSimplexMap (q : ∀ y, Path x y) (q' : ∀ z, Path a z)
    (hq : ∀ y, q' (f y) = γ.trans ((q y).map f.continuous))
    (τ : (TopCat.toSSet.obj (TopCat.of S)) _⦋2⦌) :
    edgePair q' (singularSimplexMap 2 f τ) =
      (op (peripheral f γ (edgePair q τ).1.unop), op (peripheral f γ (edgePair q τ).2.unop)) := by
  simp only [edgePair, δ_singularSimplexMap, edgeLoop_singularSimplexMap f γ q q' hq]

end Map

end UniversalPairing
