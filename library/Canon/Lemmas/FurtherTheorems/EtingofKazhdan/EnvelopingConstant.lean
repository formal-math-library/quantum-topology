/-
The enveloping algebra of a Lie bialgebra over the power series ring, modulo `ħ`.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EnvelopingHopf
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EnvelopingModel
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PrimitiveFull

/-!
# The enveloping algebra over `k⟦ħ⟧` modulo `ħ`

Let `V` be a Lie bialgebra over `k⟦ħ⟧` that reduces to the Lie algebra `g` modulo `ħ`.  Modulo `ħ`
the structure maps of its enveloping algebra are those of `U(g)`.

## Main results

* `FurtherTheorems.EtingofKazhdan.Enveloping.isEnveloping_maps`: the structure maps modulo `ħ`.
-/

universe u v

open CategoryTheory MonoidalCategory FormalHom
open FormalHom.SeriesModule (envObj)
open scoped TensorProduct PowerSeries MonObj

namespace FurtherTheorems.EtingofKazhdan

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The constant term of a power. -/
theorem constTerm_pow {k : Type u} [CommRing k] {A : SeriesModule.{u, v} k} [MonObj A]
    (x : (seriesRealisation k).obj A) (m : ℕ) : constTerm (x ^ m) = constTerm x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, constTerm_one]
  | succ m ih => rw [pow_succ, pow_succ, constTerm_mul, ih]

namespace Enveloping

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g]
  {V : SeriesModule.{u, v} k} [LieBialgObj V] [MonObj (envObj k g)] (P : Enveloping V (envObj k g))
  {e : V.carrier ≃ₗ[k] g}
  (he : ∀ x y, e ((LieBialgObj.bracket (L := V)).series 0 (x ⊗ₜ y)) = ⁅e x, e y⁆)
  (hpow : ∀ v m, (seriesRealisation k).map P.incl (constElt V v) ^ m =
    constElt (envObj k g) (UniversalEnvelopingAlgebra.ι k (e v) ^ m))

include hpow

/-- Modulo `ħ` the unit is that of `U(g)`. -/
theorem series_one_zero :
    (η[envObj k g]).series 0 (ULift.up 1) = (1 : UniversalEnvelopingAlgebra k g) := by
  have h := congrArg constTerm (hpow 0 0)
  rw [pow_zero, pow_zero, constTerm_one, constTerm_constElt] at h
  exact h

/-- Modulo `ħ` the inclusion of `V` is that of `g` in `U(g)`. -/
theorem series_incl_zero (v : V.carrier) :
    P.incl.series 0 v = UniversalEnvelopingAlgebra.ι k (e v) := by
  have h := congrArg constTerm (hpow v 1)
  rw [pow_one, pow_one, constTerm_map, constTerm_constElt, constTerm_constElt] at h
  exact h

include he

/-- Modulo `ħ` the product is that of `U(g)`. -/
theorem series_mul_zero :
    (μ[envObj k g]).series 0 = LinearMap.mul' k (UniversalEnvelopingAlgebra k g) := by
  let j : g →ₗ⁅k⁆ (constantRealisation k).obj V :=
    { toLinearMap := (e.symm.toLinearMap : g →ₗ[k] (constantRealisation k).obj V)
      map_lie' := fun {x y} => by
        change e.symm ⁅x, y⁆ = (LieBialgObj.bracket (L := V)).series 0 (e.symm x ⊗ₜ e.symm y)
        rw [LinearEquiv.symm_apply_eq, he, e.apply_symm_apply, e.apply_symm_apply] }
  let φ : UniversalEnvelopingAlgebra k g →ₐ[k] (constantRealisation k).obj (envObj k g) :=
    UniversalEnvelopingAlgebra.lift k (((constantRealisation k).lieHom P.incl P.isLieHom).comp j)
  have hφ : ∀ a, φ a = a := by
    have h1 : φ.toLinearMap = (LinearMap.id : UniversalEnvelopingAlgebra k g →ₗ[k] _) := by
      refine LinearMap.ext_on_range (v := fun p : g × ℕ => UniversalEnvelopingAlgebra.ι k p.1 ^ p.2)
        (UniversalEnvelopingAlgebra.span_range_ι_pow k g) ?_
      rintro ⟨x, n⟩
      obtain ⟨v, rfl⟩ := e.surjective x
      have h2 := congrArg constTerm (hpow v n)
      rw [constTerm_pow, constTerm_map, constTerm_constElt, constTerm_constElt] at h2
      change φ (UniversalEnvelopingAlgebra.ι k (e v) ^ n) = _
      rw [map_pow, UniversalEnvelopingAlgebra.lift_ι_apply]
      exact (congrArg (fun w : (constantRealisation k).obj V =>
        (constantRealisation k).map P.incl w ^ n) (e.symm_apply_apply v)).trans h2
    exact fun a => LinearMap.congr_fun h1 a
  refine TensorProduct.ext' fun a b => ?_
  have h3 := map_mul φ a b
  rw [hφ, hφ, hφ] at h3
  exact h3.symm

/-- Modulo `ħ` the comultiplication is that of `U(g)`. -/
theorem series_comul_zero :
    P.comul.series 0 = (UniversalEnvelopingAlgebra.hopfAlgebra.comul k g).toLinearMap := by
  have h1 := P.series_one_zero hpow
  have hmul := P.series_mul_zero he hpow
  obtain ⟨F, hF⟩ : ∃ F : UniversalEnvelopingAlgebra k g →ₗ[k]
    UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g, P.comul.series 0 = F :=
      ⟨_, rfl⟩
  rw [hF]
  refine LinearMap.ext fun a => ?_
  change F a = UniversalEnvelopingAlgebra.hopfAlgebra.comul k g a
  induction a using UniversalEnvelopingAlgebra.hopfAlgebra.induction with
  | hr r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul]
    have h := map_one ((constantRealisation k).algHom P.comul)
    rw [← Realisation.pair_one_one] at h
    have h' : F ((η[envObj k g]).series 0 (ULift.up 1)) =
      (η[envObj k g]).series 0 (ULift.up 1) ⊗ₜ (η[envObj k g]).series 0 (ULift.up 1) := hF ▸ h
    rw [h1] at h'
    exact congrArg (r • ·) h'
  | hι x =>
    obtain ⟨v, rfl⟩ := e.surjective x
    have h : ∀ w, (constantRealisation k).map (P.incl ≫ P.comul) w =
        (constantRealisation k).pair ((constantRealisation k).map P.incl w) 1 +
          (constantRealisation k).pair 1 ((constantRealisation k).map P.incl w) := fun w => by
      rw [P.incl_comul]
      simp [inl, inr, Realisation.one_def]
    have h' : F (P.incl.series 0 v) = P.incl.series 0 v ⊗ₜ (η[envObj k g]).series 0 (ULift.up 1) +
        (η[envObj k g]).series 0 (ULift.up 1) ⊗ₜ P.incl.series 0 v :=
      (LinearMap.congr_fun hF _).symm.trans
        (((constantRealisation k).map_comp P.incl P.comul v).symm.trans (h v))
    rw [h1, P.series_incl_zero hpow] at h'
    rw [h', UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι]
  | hmul a b ha hb =>
    have h := congrArg (fun f => f.series 0 (a ⊗ₜ[k] b)) (IsMonHom.mul_hom (f := P.comul))
    have h' := h.trans (series_zero_tensorHom_mul hmul hF hF a b)
    rw [map_mul (UniversalEnvelopingAlgebra.hopfAlgebra.comul k g), ← ha, ← hb, ← h']
    change _ = (μ[envObj k g] ≫ P.comul).series 0 (a ⊗ₜ[k] b)
    rw [series_comp_zero, hF, hmul]
    rfl
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]

/-- Modulo `ħ` the counit is that of `U(g)`. -/
theorem series_counit_zero (a : UniversalEnvelopingAlgebra k g) :
    (P.counit.series 0 a).down = UniversalEnvelopingAlgebra.hopfAlgebra.counit k g a := by
  let F : UniversalEnvelopingAlgebra k g →ₗ[k] k :=
    (ULift.moduleEquiv : ULift.{v} k ≃ₗ[k] k).toLinearMap ∘ₗ P.counit.series 0
  have hF1 : F 1 = 1 := by
    rw [← P.series_one_zero hpow]
    exact congrArg ULift.down (map_one ((constantRealisation k).algHom P.counit))
  have hFι : ∀ v, F (UniversalEnvelopingAlgebra.ι k (e v)) = 0 := fun v => by
    have h := congrArg (fun f => f.series 0 v) P.incl_counit
    rw [← P.series_incl_zero hpow]
    refine congrArg ULift.down (Eq.trans ?_ h)
    rw [series_comp_zero]
    rfl
  have hFmul : ∀ a b, F (a * b) = F a * F b := fun a b => by
    have h := map_mul (M := (constantRealisation k).obj (envObj k g))
      ((constantRealisation k).algHom P.counit) a b
    have h' : a * b = (μ[envObj k g]).series 0 (a ⊗ₜ b) := by
      rw [P.series_mul_zero he hpow]
      rfl
    rw [h']
    exact (congrArg ULift.down h).trans (congrArg ULift.down (SeriesModule.lidEquiv_tmul _ _))
  change F a = UniversalEnvelopingAlgebra.hopfAlgebra.counit k g a
  induction a using UniversalEnvelopingAlgebra.hopfAlgebra.induction with
  | hr r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, hF1]
    exact mul_one r
  | hι x =>
    obtain ⟨v, rfl⟩ := e.surjective x
    rw [UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι, hFι]
  | hmul a b ha hb =>
    rw [map_mul (UniversalEnvelopingAlgebra.hopfAlgebra.counit k g), hFmul, ha, hb]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]

/-- The structure maps of the enveloping algebra are those of `U(g)` modulo `ħ`. -/
theorem isEnveloping_maps : P.maps.IsEnveloping where
  mul := P.series_mul_zero he hpow
  one := P.series_one_zero hpow
  comul := P.series_comul_zero he hpow
  counit := P.series_counit_zero he hpow

end Enveloping

end FurtherTheorems.EtingofKazhdan
