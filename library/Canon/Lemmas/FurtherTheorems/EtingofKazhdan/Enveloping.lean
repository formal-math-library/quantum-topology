/-
Enveloping algebras of Lie bialgebras over the power series ring.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PowerExt
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.PowerMap
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.SeriesAlgebra
import Canon.Lemmas.Quantization.BimonQUE

/-!
# Enveloping algebras over the power series ring

Let `V` be a Lie bialgebra in the category of topologically free modules over `k⟦ħ⟧`.  Its formal
series form a Lie algebra `V⟦ħ⟧` over `k⟦ħ⟧`.  An enveloping algebra of `V` is a monoid object whose
algebra of formal series is the completion of `U(V⟦ħ⟧)`.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.Enveloping`: an enveloping algebra of a Lie bialgebra.
-/

universe u v

open CategoryTheory MonoidalCategory FormalHom
open FormalHom.SeriesModule (envObj)
open scoped TensorProduct PowerSeries

namespace FurtherTheorems.EtingofKazhdan

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- An enveloping algebra of a Lie bialgebra `V` over `k⟦ħ⟧`: a monoid object `A` with a morphism
from `V` that turns the bracket into the commutator, such that the linear maps from `A⟦ħ⟧` to a
module of formal series are those from the enveloping algebra of the Lie algebra `V⟦ħ⟧`. -/
structure Enveloping (V A : SeriesModule.{u, v} k) [LieBialgObj V] [MonObj A] where
  /-- The inclusion of the Lie bialgebra. -/
  incl : V ⟶ A
  isLieHom : IsLieHom incl
  exists_map : ∀ {W : SeriesModule.{u, v} k}
    (F : UniversalEnvelopingAlgebra k⟦X⟧ ((seriesRealisation k).obj V) →ₗ[k⟦X⟧]
      (seriesRealisation k).obj W),
    ∃ f : A ⟶ W, ∀ x, (seriesRealisation k).map f
      (UniversalEnvelopingAlgebra.lift k⟦X⟧ ((seriesRealisation k).lieHom incl isLieHom) x) = F x
  linearMap_ext : ∀ {W : SeriesModule.{u, v} k}
    {F G : (seriesRealisation k).obj A →ₗ[k⟦X⟧] (seriesRealisation k).obj W},
    (∀ x, F (UniversalEnvelopingAlgebra.lift k⟦X⟧
        ((seriesRealisation k).lieHom incl isLieHom) x) =
      G (UniversalEnvelopingAlgebra.lift k⟦X⟧
        ((seriesRealisation k).lieHom incl isLieHom) x)) → F = G

section Power

variable {g : Type v} [LieRing g] [LieAlgebra k g] {V : SeriesModule.{u, v} k} [LieBialgObj V]
  (e : V.carrier ≃ₗ[k] g)

/-- The power `v ^ m` in the enveloping algebra of `V⟦ħ⟧` has a counterpart in `U(g)⟦ħ⟧`. -/
theorem exists_linearMap_pow_constElt :
    ∃ π : UniversalEnvelopingAlgebra k⟦X⟧ ((seriesRealisation k).obj V) →ₗ[k⟦X⟧]
        (seriesRealisation k).obj (envObj k g),
      ∀ v m, π (UniversalEnvelopingAlgebra.ι k⟦X⟧ (constElt V v) ^ m) =
        constElt (envObj k g) (UniversalEnvelopingAlgebra.ι k (e v) ^ m) := by
  let a : V ⊗ envObj k g ⟶ envObj k g := ⟨const (TensorProduct.lift
    (LinearMap.mul k (UniversalEnvelopingAlgebra k g) ∘ₗ
      (UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g).toLinearMap ∘ₗ
        e.toLinearMap))⟩
  let j : (seriesRealisation k).obj V →ₗ[k⟦X⟧]
      Module.End k⟦X⟧ ((seriesRealisation k).obj (envObj k g)) :=
    (seriesRealisation k).pair.compr₂ ((seriesRealisation k).map a)
  have hj : ∀ v (b : UniversalEnvelopingAlgebra k g), j (constElt V v) (constElt (envObj k g) b) =
      constElt (envObj k g) (UniversalEnvelopingAlgebra.ι k (e v) * b) := fun v b => by
    change (seriesRealisation k).map a ((seriesRealisation k).pair _ _) = _
    rw [pair_constElt]
    exact map_const_constElt _ _
  obtain ⟨f, hf⟩ := exists_linearMap_pow j
  refine ⟨LinearMap.applyₗ (constElt (envObj k g) 1) ∘ₗ f, fun v m => ?_⟩
  rw [LinearMap.comp_apply, hf, LinearMap.applyₗ_apply_apply]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, hj, pow_succ']

/-- A linear map from the enveloping algebra of `V⟦ħ⟧` to a module of formal series extends to
`U(g)⟦ħ⟧`. -/
theorem exists_map_of_pow
    {π : UniversalEnvelopingAlgebra k⟦X⟧ ((seriesRealisation k).obj V) →ₗ[k⟦X⟧]
      (seriesRealisation k).obj (envObj k g)}
    (hπ : ∀ v m, π (UniversalEnvelopingAlgebra.ι k⟦X⟧ (constElt V v) ^ m) =
      constElt (envObj k g) (UniversalEnvelopingAlgebra.ι k (e v) ^ m)) {W : SeriesModule.{u, v} k}
    (F : UniversalEnvelopingAlgebra k⟦X⟧ ((seriesRealisation k).obj V) →ₗ[k⟦X⟧]
      (seriesRealisation k).obj W) :
    ∃ f : envObj k g ⟶ W, ∀ x, (seriesRealisation k).map f (π x) = F x := by
  obtain ⟨σ, hσ⟩ := exists_semilinearMap_pow
    ((UniversalEnvelopingAlgebra.ι k⟦X⟧ : (seriesRealisation k).obj V →ₗ⁅k⟦X⟧⁆ _).toLinearMap.comp
      ((constElt V).comp e.symm.toLinearMap))
  obtain ⟨f, hf⟩ := exists_series_map (V := envObj k g) (F.comp σ)
  refine ⟨f, LinearMap.congr_fun (f := (seriesRealisation k).map f ∘ₗ π) (env_hom_ext_of_pow
    (PowerSeries.X : k⟦X⟧) (exists_eq_constElt_add_smul (V := V)) fun v m => ?_)⟩
  have h1 := hσ (e v) m
  rw [LinearMap.comp_apply, hπ, hf, LinearMap.comp_apply, h1]
  simp

/-- A linear map from `U(g)⟦ħ⟧` is determined by its values on the enveloping algebra of `V⟦ħ⟧`. -/
theorem linearMap_ext_of_pow
    {π : UniversalEnvelopingAlgebra k⟦X⟧ ((seriesRealisation k).obj V) →ₗ[k⟦X⟧]
      (seriesRealisation k).obj (envObj k g)}
    (hπ : ∀ v m, π (UniversalEnvelopingAlgebra.ι k⟦X⟧ (constElt V v) ^ m) =
      constElt (envObj k g) (UniversalEnvelopingAlgebra.ι k (e v) ^ m)) {W : SeriesModule.{u, v} k}
    {F G : (seriesRealisation k).obj (envObj k g) →ₗ[k⟦X⟧] (seriesRealisation k).obj W}
    (h : ∀ x, F (π x) = G (π x)) : F = G := by
  refine series_linearMap_ext fun b => ?_
  have hb : b ∈ Submodule.span k
      (Set.range fun p : g × ℕ => UniversalEnvelopingAlgebra.ι k p.1 ^ p.2) := by
    rw [UniversalEnvelopingAlgebra.span_range_ι_pow]
    exact Submodule.mem_top
  refine LinearMap.eqOn_span (f := F.comp (constElt (envObj k g)))
    (g := G.comp (constElt (envObj k g))) ?_ hb
  rintro _ ⟨⟨x, m⟩, rfl⟩
  have h1 := h (UniversalEnvelopingAlgebra.ι k⟦X⟧ (constElt V (e.symm x)) ^ m)
  rwa [hπ, e.apply_symm_apply] at h1

/-- The product of the enveloping algebra of `V⟦ħ⟧` extends to `U(g)⟦ħ⟧`. -/
theorem exists_monObj_of_pow
    {π : UniversalEnvelopingAlgebra k⟦X⟧ ((seriesRealisation k).obj V) →ₗ[k⟦X⟧]
      (seriesRealisation k).obj (envObj k g)}
    (hπ : ∀ v m, π (UniversalEnvelopingAlgebra.ι k⟦X⟧ (constElt V v) ^ m) =
      constElt (envObj k g) (UniversalEnvelopingAlgebra.ι k (e v) ^ m)) :
    ∃ _ : MonObj (envObj k g), (∀ x y, π (x * y) = π x * π y) ∧ π 1 = 1 := by
  have hext := fun F G => linearMap_ext_of_pow e hπ (W := envObj k g) (F := F) (G := G)
  let P := LinearEquiv.ofBijective
    (LinearMap.lcomp k⟦X⟧ ((seriesRealisation k).obj (envObj k g)) π)
    ⟨fun F G h => hext F G (LinearMap.congr_fun h), fun F => by
      obtain ⟨f, hf⟩ := exists_map_of_pow e hπ F
      exact ⟨(seriesRealisation k).map f, LinearMap.ext hf⟩⟩
  have hP : ∀ F x, P.symm F (π x) = F x := fun F => LinearMap.congr_fun (P.apply_symm_apply F)
  let M := (LinearMap.mul k⟦X⟧ (UniversalEnvelopingAlgebra k⟦X⟧ ((seriesRealisation k).obj V))
    ).compr₂ π
  let B := (P.symm.toLinearMap ∘ₗ (P.symm.toLinearMap ∘ₗ M).flip).flip
  have hB : ∀ x y, B (π x) (π y) = π (x * y) := fun x y => (hP _ x).trans (hP _ y)
  obtain ⟨i, hi, hi'⟩ := exists_monObj (V := envObj k g) B (π 1)
    (fun x => LinearMap.congr_fun (hext (B (π 1)) LinearMap.id fun x => by
      rw [hB, one_mul, LinearMap.id_apply]) x)
    (fun x => LinearMap.congr_fun (hext (B.flip (π 1)) LinearMap.id fun x => by
      rw [LinearMap.flip_apply, hB, mul_one, LinearMap.id_apply]) x)
    fun x y z => by
      refine LinearMap.congr_fun (hext (B (B x y)) (B x ∘ₗ B y) fun c => ?_) z
      refine LinearMap.congr_fun (hext (B.flip (π c) ∘ₗ B x) (B x ∘ₗ B.flip (π c)) fun b => ?_) y
      refine LinearMap.congr_fun (hext (B.flip (π c) ∘ₗ B.flip (π b))
        (B.flip (B (π b) (π c))) fun a => ?_) x
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, hB, mul_assoc]
  exact ⟨i, fun x y => by rw [hi, hB], hi'.symm⟩

/-- **Existence of the enveloping algebra.**  Let `V` be a Lie bialgebra over `k⟦ħ⟧` whose space of
constant terms is the space of the Lie algebra `g`.  Then `V` has an enveloping algebra on the
module `U(g)⟦ħ⟧`, in which the power `v ^ m` of a constant element is that of `U(g)`. -/
theorem exists_enveloping : ∃ (_ : MonObj (envObj k g)) (P : Enveloping V (envObj k g)),
    P.incl = ⟨const ((UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ UniversalEnvelopingAlgebra k g
      ).toLinearMap ∘ₗ e.toLinearMap)⟩ ∧
    ∀ v m, (seriesRealisation k).map P.incl (constElt V v) ^ m =
      constElt (envObj k g) (UniversalEnvelopingAlgebra.ι k (e v) ^ m) := by
  obtain ⟨π, hπ⟩ := exists_linearMap_pow_constElt e
  obtain ⟨_, hmul, hone⟩ := exists_monObj_of_pow e hπ
  obtain ⟨i, hi⟩ : ∃ i : V ⟶ envObj k g, i = ⟨const ((UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆
    UniversalEnvelopingAlgebra k g).toLinearMap ∘ₗ e.toLinearMap)⟩ := ⟨_, rfl⟩
  have hiπ : ∀ x, (seriesRealisation k).map i x = π (UniversalEnvelopingAlgebra.ι k⟦X⟧ x) := by
    refine LinearMap.congr_fun (g := π ∘ₗ (UniversalEnvelopingAlgebra.ι k⟦X⟧ :
      (seriesRealisation k).obj V →ₗ⁅k⟦X⟧⁆ _).toLinearMap) (series_linearMap_ext fun v => ?_)
    have h1 := hπ v 1
    rw [pow_one, pow_one] at h1
    rw [hi]
    exact (map_const_constElt _ v).trans h1.symm
  have hlie : IsLieHom i := series_hom_ext_pair fun x y => by
    rw [Realisation.map_comp, Realisation.map_comp, Realisation.map_tensorHom, Realisation.map_sub,
      Realisation.map_comp, Realisation.map_braiding, ← Realisation.mul_def, ← Realisation.mul_def,
      ← Realisation.lie_def, hiπ, hiπ, hiπ, LieHom.map_lie, Ring.lie_def, map_sub, hmul, hmul]
  have hlift : ∀ x, UniversalEnvelopingAlgebra.lift k⟦X⟧ ((seriesRealisation k).lieHom i hlie) x =
      π x := by
    refine AlgHom.congr_fun (φ₂ := AlgHom.ofLinearMap π hone hmul)
      (UniversalEnvelopingAlgebra.hom_ext k⟦X⟧ (LieHom.ext fun x => ?_))
    simp [hiπ]
  refine ⟨_, ⟨i, hlie, fun F => ?_, fun h => ?_⟩, hi, fun v m => ?_⟩
  · obtain ⟨f, hf⟩ := exists_map_of_pow e hπ F
    exact ⟨f, fun x => by rw [hlift, hf]⟩
  · exact linearMap_ext_of_pow e hπ fun x => by rw [← hlift, h]
  · rw [← hπ]
    induction m with
    | zero => rw [pow_zero, pow_zero, hone]
    | succ m ih => rw [pow_succ, pow_succ, hmul, ih, hiπ]

end Power

end FurtherTheorems.EtingofKazhdan
