/-
The skein lasagna module of the 4-ball, up to the integral algebras of two or more colours.
-/
import Canon.Lasagna.Transport.Proofs.UnitBall
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Proofs.Foam

/-!
# The 4-ball, with the case of one pigment closed

The claim on the 4-ball asks for an integral algebra of foam homology for every `N ≥ 1` and for the
isomorphism for each algebra.  The isomorphism holds for every algebra and the algebra of one
pigment is constructed, so the claim follows from the algebras for `N ≥ 2`.

## Main results

* `KhovanovStudies.LasagnaOne.skeinModule_unitBall_of_two_le`
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Lasagna

noncomputable section

namespace KhovanovStudies.LasagnaOne

-- So that model spaces get the charted space structure that they have in the statement.
attribute [local instance 2000] chartedSpaceSelf

/-- **The skein lasagna module of the 4-ball, given the algebras of two or more colours.** -/
theorem skeinModule_unitBall_of_two_le
    (htwo : ∀ N : ℕ, 2 ≤ N → ∃ A : Lasagna.Theory.{0} ℤ N, FoamCat.IsFoamKhRAlgebra A)
    {N : ℕ} (hN : 1 ≤ N) :
    (∃ A : Lasagna.Theory.{0} ℤ N, FoamCat.IsFoamKhRAlgebra A) ∧
    ∀ A : Lasagna.Theory.{0} ℤ N, FoamCat.IsFoamKhRAlgebra A → ∀ {W : Type} [TopologicalSpace W]
      [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
      (o : Manifold.Orientation (𝓡∂ 4) W) (j : W → EuclideanSpace ℝ (Fin 4)), IsUnitBall o j →
    ∀ (L : OrientedFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (bd : OrientedFramedLink (𝓡∂ 4) W)
      (K : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))), bd.IsMappedTo j K →
      L.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (x : EuclideanSpace ℝ (Fin 4))) K →
    (∀ r : ℝ, 0 < r → r < 1 → ∃ (D : Diagram (fun _ : Unit => L) L)
      (F : Filling o bd fun _ : Fin 1 => L), D.IsRadial ∧
      IsImageUnder j F.ball F.surface (fun _ => D.ball ()) D.surface ∧
      ∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (D.ball ()).toFun q = r • q) ∧
    ∀ (D : Diagram (fun _ : Unit => L) L) (F : Filling o bd fun _ : Fin 1 => L), D.IsRadial →
      IsImageUnder j F.ball F.surface (fun _ => D.ball ()) D.surface →
      ∃ Φ : (⨁ p, A.space L p) ≃+ SkeinModule A o bd,
        (∀ p (v : A.space L p), Φ (DirectSum.of (fun p => A.space L p) p v) =
          SkeinModule.mk ⟨1, fun _ => L, F, fun _ => p, fun _ => v⟩) ∧
        ∀ p, Φ '' Set.range (DirectSum.of (fun p => A.space L p) p) =
          SkeinModule.gradedPiece A o bd p := by
  refine ⟨?_, fun A _ W _ _ _ _ o j hj L bd K hbd hL => ?_⟩
  · rcases (Nat.lt_or_ge N 2) with h | h
    · obtain rfl : N = 1 := by omega
      exact KhovanovStudies.LasagnaOne.exists_isFoamKhRAlgebra_one ℤ
    · exact htwo N h
  obtain ⟨hex, hiso⟩ := skeinModule_unitBall_eq_linkHomology_of_algebra A o j hj L bd K hbd hL
  refine ⟨hex, fun D F hD hF => ?_⟩
  obtain ⟨Φ, h₁, h₂⟩ := hiso D F hD hF
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' (fun x => Φ x) (map_add Φ)) Φ.bijective, h₁, fun p => ?_⟩
  have e := congrArg SetLike.coe (h₂ p)
  refine Eq.trans ?_ e
  ext z
  simp only [Set.mem_image, Set.mem_range, SetLike.mem_coe, Submodule.mem_map, LinearMap.mem_range]
  rfl

end KhovanovStudies.LasagnaOne

end
