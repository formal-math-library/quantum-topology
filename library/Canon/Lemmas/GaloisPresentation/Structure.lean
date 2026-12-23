import Canon.Lemmas.Bimod.SeparableOfFusion
import Canon.Lemmas.GaloisPresentation.BimodGrading
import Canon.Lemmas.GaloisPresentation.BimodProj
import Canon.Lemmas.GaloisPresentation.Defs
import Canon.Lemmas.GaloisPresentation.DegreeOneFrobenius
import Canon.Lemmas.GaloisPresentation.Invertible
import Canon.Lemmas.GaloisPresentation.MonOfMonHom
import Canon.Lemmas.GaloisPresentation.PrimeGrading
import Canon.Lemmas.GaloisPresentation.VectorSpaces

/-!
# The structure of a solvable fusion category

A solvable fusion category `A` that is not the category of vector spaces has, for some prime
`p`, a faithful grading by the cyclic group with `p` elements whose component of degree `1` is
solvable, or a Galois presentation at `p`.

`A` is the category of bimodules over a connected special Frobenius algebra `B` of a
cyclically nilpotent fusion category `D`, which is not the vector spaces and so has a faithful
grading by a cyclic group of prime order `p` with solvable component of degree `1`.

* If `B` has degree `1`, the `B`-`B`-bimodules are graded by the degree of the underlying
  object, and the grading is carried to `A`.
* Otherwise let `B₀` be the part of degree `1` of `B`, a connected special Frobenius algebra
  of degree `1`. The bimodules over `B₀` are a fusion category `𝔇` with a faithful grading whose
  component of degree `1` is solvable, `B` is a connected special Frobenius algebra `𝔅` of `𝔇`
  whose bimodules are those of `B`, and the part of degree `1` of `𝔅` is the unit object of
  `𝔇`; so `𝔅` is the sum of the powers of an invertible object of the degree of a generator.

* `TensorCat.IsSolvable.exists_grading_or_galoisPresentation`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

/-- A solvable fusion category that is not the vector spaces has, for some prime `p`, a
faithful grading by the cyclic group with `p` elements with solvable component of degree `1`,
or a Galois presentation at `p`. -/
theorem IsSolvable.exists_grading_or_galoisPresentation {A : Type u} [Category.{v} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] (h : IsSolvable k A)
    (hvec : ¬ IsTensorEquivalent k A (FGModuleCat k)) :
    ∃ p : ℕ, p.Prime ∧
      ((∃ γ : Grading (Multiplicative (ZMod p)) A, γ.IsFaithful ∧
          IsSolvable k (γ.component 1).FullSubcategory) ∨
        HasGaloisPresentation.{w, v, u} k p A) := by
  obtain ⟨D, _, _, _, _, hDfus, hcyc, hdual⟩ := h.exists_isAlgebraDual
  have hDvec : ¬ IsTensorEquivalent k D (FGModuleCat.{w} k) := fun hD =>
    hvec (hdual.isTensorEquivalent_fgModuleCat k hD)
  obtain ⟨p, hp, γ, hγ, hsol⟩ := hcyc.exists_grading_zmod k hDvec
  obtain ⟨_, _, _, _, _, B, hfrob, hconn, hfusB, hAB⟩ := hdual
  refine ⟨p, hp, ?_⟩
  by_cases hB : γ.component 1 B.X
  · -- the algebra has degree `1`: the bimodules are graded
    left
    obtain ⟨_, γ', -, hfaith, hsol'⟩ :=
      BimodCatB.exists_grading_of_mem_one k γ hγ hsol B hB hfrob hconn
    obtain ⟨F, hM, hF, hE⟩ := hAB.symm
    have := hF.additive
    have := hF.linear
    exact ⟨γ'.map F, (γ'.map_isFaithful_iff F).2 hfaith,
      IsSolvable.of_isTensorEquivalent' k hsol' (γ'.isTensorEquivalent_component_one_map F).symm⟩
  · -- the algebra is not of degree `1`: its part of degree `1`
    right
    classical
    have hic : IsIdempotentComplete D := by
      let := IsLocallyFinite.toAbelian k D
      infer_instance
    obtain ⟨B₀, ι, π, hB₀, hιπ, hπι⟩ := γ.exists_mon_proj_one B
    obtain ⟨hfrob₀, hconn₀⟩ :=
      isSpecialFrobenius_of_proj_one k hp γ B hfrob hconn hB B₀ ι π hιπ hπι
    obtain ⟨hfus₀, γ', hγ', hfaith', hsol'⟩ :=
      BimodCatB.exists_grading_of_mem_one k γ hγ hsol B₀ hB₀ hfrob₀ hconn₀
    have hadd := IsMultitensor.monoidalPreadditiveB (k := k) (C := BimodCatB B₀)
    have hlin := IsMultitensor.monoidalLinear (k := k) (C := BimodCatB B₀)
    have hco := IsMultitensor.hasCoequalizers k (BimodCatB B₀)
    have hL := IsMultitensor.preservesColimits_tensorLeft k (C := BimodCatB B₀)
    have hR := IsMultitensor.preservesColimits_tensorRight k (C := BimodCatB B₀)
    -- the algebra `B`, as an algebra of the bimodules over its part of degree `1`: its
    -- bimodules are those of `B`, a fusion category, so it is separable, and it is connected
    have hrl := γ.retraction_mul_left ι π hB₀ hιπ hπι
    have hrr := γ.retraction_mul_right ι π hB₀ hιπ hπι
    have hconn𝔅 : Module.finrank k (𝟙_ (BimodCatB B₀) ⟶ (Bimod.monOfMonHom ι).X) = 1 :=
      finrank_unit_hom_monOfMonHom k ι hconn
    have he : IsTensorEquivalent k (BimodCatB (Bimod.monOfMonHom ι)) (BimodCatB B) :=
      BimodCatB.isTensorEquivalent_monOfMonHom k ι hfus₀
    have hfus𝔅 : IsFusion k (BimodCatB (Bimod.monOfMonHom ι)) := he.symm.isFusion
    have hfrob𝔅 : IsSpecialFrobenius (Bimod.monOfMonHom ι).X :=
      isSpecialFrobenius_of_isFusion_bimodCat k _ hfus𝔅 hconn𝔅
    -- the retraction onto the unit bimodule: the part of degree `1` is the unit object
    let r : (Bimod.monOfMonHom ι).X ⟶ 𝟙_ (BimodCatB B₀) :=
      { hom := π, left_act_hom := hrl, right_act_hom := hrr }
    have hr : η[(Bimod.monOfMonHom ι).X] ≫ r = 𝟙 (𝟙_ (BimodCatB B₀)) :=
      Bimod.hom_ext _ _ hιπ
    have hr' : r ≫ η[(Bimod.monOfMonHom ι).X] = γ'.proj 1 (Bimod.monOfMonHom ι).X :=
      Bimod.hom_ext _ _
        (hπι.trans (BimodCatB.proj_hom γ B₀ hB₀ γ' hγ' 1 (Bimod.monOfMonHom ι).X).symm)
    have hB' : ¬ γ'.component 1 (Bimod.monOfMonHom ι).X := fun h => hB ((hγ' 1 _).1 h)
    obtain ⟨z, hz, hzinv, c, hc, hiso⟩ := exists_invertible_of_proj_one_eq k hp γ'
      (Bimod.monOfMonHom ι) hfrob𝔅 hconn𝔅 hB' r hr hr'
    exact ⟨BimodCatB B₀, inferInstance, inferInstance, inferInstance, inferInstance, hfus₀, γ',
      hadd, hlin, hco, hL, hR, Bimod.monOfMonHom ι, z, hfaith', hsol', hfrob𝔅, hconn𝔅, hfus𝔅,
      hAB.trans he.symm, hz, hzinv, c, hc, hiso⟩

end TensorCat
