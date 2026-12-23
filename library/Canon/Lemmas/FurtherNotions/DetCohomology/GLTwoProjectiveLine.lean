import Canon.Lemmas.FurtherTheory.ProjectiveLine.Points
import Canon.Lemmas.FurtherNotions.DetCohomology.GLTwoInduced
import Canon.Lemmas.FurtherNotions.DetCohomology.PointClass
import Canon.Lemmas.StatementNotions.AmpleGenerator.ProjectiveLine
import Canon.Lemmas.StatementNotions.RankOne

/-!
# The determinant bundle of `GL₂` on the projective line

On the projective line let `F` be a family of torus bundles of `GL₂` over `S` with root line bundle
`N ⊠ O(n)`. At the induced `GL₂`-bundle the determinant bundle `det_G` is the power `2n` of `N`, and
for a square root of the canonical bundle the line bundle `R` at `F` is the power `n`.

## Main results

* `FurtherNotions.mk_squareRoot_projectiveLine`: a square root of the canonical bundle is isomorphic to
  the ideal of a point.
* `FurtherNotions.mk_adjoint_glTwo_projectiveLine`, `FurtherNotions.mk_radical_glTwo_projectiveLine`: the
  values.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry ClassicalLanglands
open AlgebraicGeometry.DetCohomology (isInvertible_idealModule_point)

namespace FurtherNotions

open Scheme (LineClass)

attribute [local instance] projectiveLine.isSmoothProjectiveCurve_hom

section LineBundles

variable {k : Type u} [Field k] [IsAlgClosed k] {y : Spec (.of k) ⟶ (projectiveLine k).left}
  (hy : y ≫ (projectiveLine k).hom = 𝟙 _)

/-- The ideal of a point generates the line bundles on the projective line. -/
theorem exists_eq_mk_idealModule_zpow (c : (projectiveLine k).left.LineClass) :
    ∃ n : ℤ, c = LineClass.mk _ (isInvertible_idealModule_point hy) ^ n := by
  obtain ⟨δ, hd⟩ := exists_hom_mk_idealModule hy
  have hg := StatementNotions.zpowers_twist_one k
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.1 (hg.ge (Subgroup.mem_top
    (LineClass.mk _ (isInvertible_idealModule_point hy))))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hg.ge (Subgroup.mem_top c))
  generalize LineClass.mk _ (isInvertible_idealModule_point hy) = i at *
  generalize LineClass.mk _ _ = t at *
  have h : a * (δ t).toAdd = -1 := by
    rw [← ha, map_zpow] at hd
    simpa using congrArg Multiplicative.toAdd hd
  have h' := Int.isUnit_mul_self (.of_mul_eq_one (-(δ t).toAdd) (by rw [mul_neg, h, neg_neg]))
  exact ⟨a * n, by rw [← ha, ← zpow_mul, ← mul_assoc, h', one_mul, hn]⟩

/-- The square roots of the canonical bundle of the projective line are isomorphic to the ideal of a
point. -/
theorem mk_squareRoot_projectiveLine [CharZero k] {θ : (projectiveLine k).left.Modules}
    (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (hω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle (projectiveLine k).hom)) :
    LineClass.mk θ (StatementNotions.isInvertible_of_rank_one hθ) =
      LineClass.mk _ (isInvertible_idealModule_point hy) := by
  obtain ⟨m, hm⟩ := exists_eq_mk_idealModule_zpow hy
    (LineClass.mk θ (StatementNotions.isInvertible_of_rank_one hθ))
  let S := projectiveLine k
  let c : S.left.LineClass := LineClass.mk _ (isInvertible_idealModule_point hy)
  obtain ⟨M, hM, hc⟩ := LineClass.mk_surjective
    (LineClass.pullback (pullback.snd (projectiveLine k).hom S.hom) c)
  obtain ⟨F, hF⟩ := SplitTorus.exists_pushoutTorsor (k := k) (Y := projectiveLine k ⊗ S)
    (AddEquiv.ulift.{0, u} (α := ℤ)).toAddMonoidHom (θ := M)
    (StatementNotions.isLocallyFreeOfRank_one hM)
  obtain ⟨e⟩ := hF ⟨1⟩
  let e' := e ≪≫ Scheme.Modules.tensorUnitIso M
  obtain ⟨d⟩ := nonempty_associatedBundle_dual_iso e'
  obtain ⟨h₁, e₁⟩ := mk_normalisedDet_projectiveLine hy
    (StatementNotions.isInvertible_of_rank_one hθ) (hM := hM) e' (c := c) (n := m)
    (by rw [hm, hc, map_zpow])
  obtain ⟨h₂, e₂⟩ := mk_normalisedDet_projectiveLine hy
    (StatementNotions.isInvertible_of_rank_one hθ) (hM := hM.dual) d (c := c⁻¹) (n := m)
    (by rw [hm, ← LineClass.inv_mk hM, hc, map_zpow, map_inv])
  obtain ⟨i⟩ := NormalisedDet.nonempty_dual_iso hθ (FDComod.character k (ULift.up.{u} (1 : ℤ))) hω
  have h := (e₂.symm.trans (LineClass.mk_eq_mk_iff.2 ⟨StackModule.isoApp i ⟨S, F⟩⟩)).trans e₁
  have h' : c ^ (2 * (1 - m)) = 1 := by
    rw [two_mul, zpow_add]
    nth_rw 1 [← h]
    rw [← mul_zpow, inv_mul_cancel, one_zpow]
  have := (mk_idealModule_zpow_eq_one_iff hy _).1 h'
  rw [hm, show m = 1 by omega, zpow_one]

end LineBundles

section GLTwo

open HopfAlgebra HopfAlgebra.GLTwoBorelTorus

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {S : Over (Spec (.of k))}
  {θ : (projectiveLine k).left.Modules} {hθ : θ.IsInvertible}
  (hω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle (projectiveLine k).hom))

variable {c : S.left.LineClass} {n : ℤ}
  {F : SchemeTorsor (glTwo k).torusGroup (projectiveLine k ⊗ S)}
  (hF : ∃ hM, LineClass.mk (F.associatedBundle (glTwo k).radicalComodule) hM =
    LineClass.pullback (pullback.snd (projectiveLine k).hom S.hom) c * LineClass.pullback
      (pullback.fst (projectiveLine k).hom S.hom) (LineClass.mk θ hθ) ^ (-n))

include hω hF

/-- **The line bundle `R` of `GL₂` on the projective line.** If the root line bundle of a family `F`
of torus bundles is `N ⊠ θ⁻ⁿ`, for a square root `θ` of the canonical bundle, then the normalised
determinant of `n` with twist `θᵐ` is at `F` the power `n + 1 - m` of `N`. -/
theorem mk_radical_glTwo_projectiveLine {L : (projectiveLine k).left.Modules} (hL : L.IsInvertible)
    {m : ℤ} (hm : LineClass.mk L hL = LineClass.mk θ hθ ^ m) :
    ∃ hD, LineClass.mk ((Bun.normalisedDet (glTwo k).radicalComodule L).obj ⟨S, F⟩) hD =
      c ^ (n + 1 - m) := by
  have hy := projectiveLine.chartPoint_hom k 0 0
  have ht := mk_squareRoot_projectiveLine hy (StatementNotions.isLocallyFreeOfRank_one hθ) hω
  obtain ⟨hM, hF⟩ := hF
  obtain ⟨hD, hd⟩ := mk_normalisedDet_projectiveLine hy hL (hM := hM) (Iso.refl _) (c := c)
    (n := m - n) (by rw [hF, hm, ht, map_zpow, mul_assoc, ← zpow_add, neg_add_eq_sub])
  exact ⟨hD, hd.trans (congrArg _ (by ring))⟩

/-- **The determinant bundle of `GL₂` on the projective line.** If the root line bundle of a family
`F` of torus bundles is `N ⊠ θ⁻ⁿ`, for a square root `θ` of the canonical bundle, then `det_G` is
`N²ⁿ` at the induced bundle. -/
theorem mk_adjoint_glTwo_projectiveLine
    {E : SchemeTorsor (glTwo k).ambientGroup (projectiveLine k ⊗ S)} {h : F.tot ⟶ E.tot}
    (hp : h ≫ E.proj = F.proj)
    (ha : F.act ≫ h = lift (fst _ _ ≫ h) (snd _ _ ≫ algHomEquivSpec
      ((glTwo k).torus : G k →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ))) ≫ E.act) :
    ∃ hD, LineClass.mk ((Bun.normalisedDet (adjointComodule k (G k))
      (Scheme.Modules.structureModule (projectiveLine k).left)).obj ⟨S, E⟩) hD = c ^ (2 * n) := by
  have hy := projectiveLine.chartPoint_hom k 0 0
  have ht := mk_squareRoot_projectiveLine hy (StatementNotions.isLocallyFreeOfRank_one hθ) hω
  exact mk_adjoint_glTwo hy (hF.imp fun _ e ↦ e.trans (by rw [ht])) hp ha

end GLTwo

end FurtherNotions
