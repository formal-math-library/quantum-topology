/-
Lemmas only: integral knot Floer groups of knots with lens space surgeries.
-/
import Canon.Lemmas.FloerApplications.LensSpace.Integral.FreeReduction
import Canon.Lemmas.FloerApplications.LensSpace.Integral.PrimeTorsion
import Canon.Lemmas.FloerLinks.Staircase.GridHomology
import Canon.Lemmas.GridConcordance.Mirror.SignedHatMirror
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.BergeKnot

/-!
# The integral groups of knots with lens space surgeries

The integral hat groups of a knot with a lens space surgery of slope `n ≥ 1` have no torsion, and
its staircase has at most one class modulo two in each Alexander grading.  So the groups are those
of every such knot with the same Alexander polynomial.  The mirror images have the dual groups, so
the same holds for slopes `n ≤ -1`.

## Main results

* `FurtherProofs.LensSpaceIntegral.exists_isDoublyPrimitive_sparse`: the partner of a surgery.
* `FurtherProofs.LensSpaceIntegral.IsSparse.nonempty_addEquiv`: the integral groups.
-/

open Metric LaurentPolynomial Manifold3 Knot Grid
open FloerAnalysis.Surgery FarFloer.LensSpace
open scoped Manifold ContDiff LaurentPolynomial

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

section Diagrams

variable {a b : ℕ} {G : Diagram a} {G' : Diagram b}

/-- No two adjacent groups of a diagram in one Alexander grading are non-zero modulo a prime. -/
def IsSparse (G : Diagram a) (i : Fin a) (s : ℤ) : Prop :=
  ∀ (S : SignAssignment a) (l : ℕ), l.Prime → ∀ d : ℤ,
    Subsingleton (G.gridHomology (ZMod l) S.sign {i} d fun _ => (s : ℚ)) ∨
      Subsingleton (G.gridHomology (ZMod l) S.sign {i} (d + 1) fun _ => (s : ℚ))

/-- Groups without torsion with at most one class modulo two are sparse. -/
theorem isSparse_of_isAddTorsionFree {i : Fin a} {s : ℤ}
    (htf : ∀ (S : SignAssignment a) (e : ℤ),
      IsAddTorsionFree (G.gridHomology ℤ S.sign {i} e fun _ => (s : ℚ)))
    (hfin : Module.Finite (ZMod 2)
      (DirectSum ℤ fun d => G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (s : ℚ)))
    (hle : Module.finrank (ZMod 2)
      (DirectSum ℤ fun d => G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (s : ℚ)) ≤ 1) :
    IsSparse G i s := by
  intro S l hl d
  have := NeZero.mk hl.ne_zero
  set V := fun d => G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (s : ℚ)
  rcases subsingleton_or_nontrivial (V d) with h0 | h0
  · exact Or.inl (subsingleton_gridHomology_zmod_of_torsionFree G S {i} _ l (htf S) h0)
  rcases subsingleton_or_nontrivial (V (d + 1)) with h1 | h1
  · exact Or.inr (subsingleton_gridHomology_zmod_of_torsionFree G S {i} _ l (htf S) h1)
  -- two adjacent classes modulo two are one too many
  let f : (V d × V (d + 1)) →ₗ[ZMod 2] DirectSum ℤ fun e => V e :=
    (DirectSum.lof (ZMod 2) ℤ (fun e => V e) d).coprod
      (DirectSum.lof (ZMod 2) ℤ (fun e => V e) (d + 1))
  have hf : Function.Injective f := fun x y hxy => by
    have hd : d + 1 ≠ d := by omega
    have h₀ := congrArg (DirectSum.component (ZMod 2) ℤ (fun e => V e) d) hxy
    have h₁ := congrArg (DirectSum.component (ZMod 2) ℤ (fun e => V e) (d + 1)) hxy
    simp only [f, LinearMap.coprod_apply, map_add, DirectSum.component.lof_self,
      DirectSum.component.of, dif_neg hd, dif_neg hd.symm, add_zero, zero_add] at h₀ h₁
    exact Prod.ext h₀ h₁
  have h2 := (LinearMap.finrank_le_finrank_of_injective hf).trans hle
  have := G.finite_gridHomology (k := ZMod 2) (fun _ => 1) {i} d fun _ => (s : ℚ)
  have := G.finite_gridHomology (k := ZMod 2) (fun _ => 1) {i} (d + 1) fun _ => (s : ℚ)
  rw [Module.finrank_prod] at h2
  have := Module.finrank_pos (R := ZMod 2) (M := V d)
  have := Module.finrank_pos (R := ZMod 2) (M := V (d + 1))
  omega

/-- A knot diagram is sparse if its mirror image is. -/
theorem IsSparse.of_reflectCols (hG : ∀ i j, G.comp i = G.comp j) {i : Fin a} {s : ℤ}
    (h : IsSparse (GridConcordance.reflectCols G) i (-s)) : IsSparse G i s := by
  intro S l hl d
  have := Fact.mk hl
  have key : ∀ d : ℤ, Subsingleton ((GridConcordance.reflectCols G).gridHomology (ZMod l)
      S.sign {i} (-d) fun _ => ((-s : ℤ) : ℚ)) →
      Subsingleton (G.gridHomology (ZMod l) S.sign {i} d fun _ => (s : ℚ)) := fun d hd => by
    have := G.finite_gridHomology (k := ZMod l) S.sign {i} d fun _ => (s : ℚ)
    have h0 := Module.finrank_zero_of_subsingleton (R := ZMod l)
      (M := (GridConcordance.reflectCols G).gridHomology (ZMod l) S.sign {i} (-d)
        fun _ => ((-s : ℤ) : ℚ))
    rw [GridConcordance.finrank_gridHomology_singleton_reflectCols (G := G) (k := ZMod l)
      hG S S i i, neg_neg, Int.cast_neg, neg_neg] at h0
    exact Module.finrank_zero_iff.1 h0
  rcases h S l hl (-(d + 1)) with hd | hd
  · exact Or.inr (key _ hd)
  · exact Or.inl (key _ (by rwa [show -(d + 1) + 1 = -d by ring] at hd))

/-- Sparse diagrams with isomorphic groups modulo two have isomorphic integral groups. -/
theorem IsSparse.nonempty_addEquiv {i : Fin a} {j : Fin b} {d s : ℤ} (h : IsSparse G i s)
    (h' : IsSparse G' j s) (S : SignAssignment a) (S' : SignAssignment b)
    (e : G.gridHomology (ZMod 2) (fun _ => 1) {i} d (fun _ => (s : ℚ)) ≃ₗ[ZMod 2]
      G'.gridHomology (ZMod 2) (fun _ => 1) {j} d (fun _ => (s : ℚ))) :
    Nonempty (G.gridHomology ℤ S.sign {i} d (fun _ => (s : ℚ)) ≃+
      G'.gridHomology ℤ S'.sign {j} d (fun _ => (s : ℚ))) :=
  nonempty_addEquiv_gridHomology_of_torsionFree G S S'
    (isAddTorsionFree_gridHomology_of_zmod G S {i} _ (h S))
    (isAddTorsionFree_gridHomology_of_zmod G' S' {j} _ (h' S')) d e

/-- Knot diagrams have isomorphic groups modulo two if their mirror images have. -/
theorem nonempty_gridHomology_equiv_of_reflectCols (hG : ∀ i j, G.comp i = G.comp j)
    (hG' : ∀ i j, G'.comp i = G'.comp j) {i : Fin a} {j : Fin b} {d s : ℤ}
    (h : Nonempty ((GridConcordance.reflectCols G).gridHomology (ZMod 2) (fun _ => 1) {i} (-d)
        (fun _ => ((-s : ℤ) : ℚ)) ≃ₗ[ZMod 2]
      (GridConcordance.reflectCols G').gridHomology (ZMod 2) (fun _ => 1) {j} (-d)
        (fun _ => ((-s : ℤ) : ℚ)))) :
    Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) {i} d (fun _ => (s : ℚ)) ≃ₗ[ZMod 2]
      G'.gridHomology (ZMod 2) (fun _ => 1) {j} d (fun _ => (s : ℚ))) := by
  obtain ⟨e⟩ := h
  obtain ⟨S⟩ := nonempty_signAssignment a
  obtain ⟨S'⟩ := nonempty_signAssignment b
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hr : ∀ {m : ℕ} (D : Diagram m) (U : SignAssignment m) (c : Fin m),
      (∀ k l, D.comp k = D.comp l) →
      Module.finrank (ZMod 2) (D.gridHomology (ZMod 2) (fun _ => 1) {c} d fun _ => (s : ℚ)) =
        Module.finrank (ZMod 2) ((GridConcordance.reflectCols D).gridHomology (ZMod 2)
          (fun _ => 1) {c} (-d) fun _ => ((-s : ℤ) : ℚ)) := fun D U c hD => by
    rw [D.gridHomology_eq_of_two_eq_zero h2 (fun _ => 1) U.sign,
      (GridConcordance.reflectCols D).gridHomology_eq_of_two_eq_zero h2 (fun _ => 1) U.sign,
      GridConcordance.finrank_gridHomology_singleton_reflectCols (G := D) (k := ZMod 2) hD U U c c,
      neg_neg, Int.cast_neg, neg_neg]
  have := G.finite_gridHomology (k := ZMod 2) (fun _ => 1) {i} d fun _ => (s : ℚ)
  have := G'.finite_gridHomology (k := ZMod 2) (fun _ => 1) {j} d fun _ => (s : ℚ)
  exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [hr G S i hG, hr G' S' j hG', e.finrank_eq])⟩

end Diagrams

section Knots

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {K : Link (𝓡 3) S3 1} {T : Tube K} {n : ℕ} {q : ℤ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {L : Type} [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [IsManifold (𝓡 3) ∞ L] {oL : Manifold.Orientation (𝓡 3) L} {h : M ≃ₜ L}

/-- The groups of a knot are sparse if its surgery of slope `n ≥ 1` is a lens space. -/
theorem isSparse_of_surgery (hT : T.IsZeroFramed) (hn : 1 ≤ n)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM)
    (hL : IsOrientedLensSpace n q oL) (h : M ≃ₜ L) {a : ℕ} {G : Diagram a} (hG : G.Presents K)
    (i : Fin a) (s : ℤ) : IsSparse G i s := by
  obtain ⟨_, _, _, _, _, hC⟩ := exists_staircase hT hn hM hL h
  obtain ⟨hfin, hle⟩ := hC.finrank_gridHomology_le_one.2 a G hG i s
  obtain ⟨-, π, hπ, -⟩ := hL
  obtain ⟨e, -⟩ := hπ.exists_homeomorph_lensSpace
  exact isSparse_of_isAddTorsionFree (fun S d =>
    isAddTorsionFree_gridHomology_of_lensSpace_surgery hT hn (hπ.isCoprime hn)
      (by simpa only [Matrix.cons_fin_one] using hM) (e.trans h.symm) hG S i s d) hfin hle

/-- **The partner of a lens space surgery.**  If the surgery of slope `n ≥ 1` on a knot is an
oriented lens space, then a doubly primitive knot has the same surgery, the groups of both knots are
sparse, and they are isomorphic modulo two. -/
theorem exists_isDoublyPrimitive_sparse (hT : T.IsZeroFramed) (hn : 1 ≤ n)
    (hM : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![(n : ℤ)] ![1] oM)
    (hL : IsOrientedLensSpace n q oL) (hh : oM.HomeomorphPreserves oL h) :
    ∃ (B : Link (𝓡 3) S3 1) (T' : Tube B) (M' : Type) (_ : TopologicalSpace M')
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M') (_ : IsManifold (𝓡 3) ∞ M')
      (oM' : Manifold.Orientation (𝓡 3) M') (h' : M' ≃ₜ L),
      IsDoublyPrimitive B ∧ T'.IsZeroFramed ∧
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![(n : ℤ)] ![1] oM' ∧
        oM'.HomeomorphPreserves oL h' ∧
        ∀ (a b : ℕ) (G : Diagram a) (G' : Diagram b), G.Presents K → G'.Presents B →
          ∀ (i : Fin a) (j : Fin b) (d s : ℤ), IsSparse G i s ∧ IsSparse G' j s ∧
            Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) {i} d (fun _ => (s : ℚ)) ≃ₗ[ZMod 2]
              G'.gridHomology (ZMod 2) (fun _ => 1) {j} d (fun _ => (s : ℚ))) := by
  obtain ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh', Δ, hΔ, hΔ'⟩ :=
    exists_isDoublyPrimitive_alexander hT hn hM hL hh
  obtain ⟨_, _, _, _, _, hC⟩ := exists_staircase hT hn hM hL h
  obtain ⟨_, _, _, _, _, hC'⟩ := exists_staircase hT' hn hM' hL h'
  exact ⟨B, T', M', i₁, i₂, i₃, oM', h', hB, hT', hM', hh', fun a b G G' hG hG' i j d s =>
    ⟨isSparse_of_surgery hT hn hM hL h hG i s, isSparse_of_surgery hT' hn hM' hL h' hG' j s,
      FloerLinks.Staircase.nonempty_gridHomology_equiv_of_isStaircaseOf hC hC' hΔ hΔ' hG hG'
        i j d s⟩⟩

end Knots

end FurtherProofs.LensSpaceIntegral
