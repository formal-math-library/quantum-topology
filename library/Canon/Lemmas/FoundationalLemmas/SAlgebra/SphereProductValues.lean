import Canon.Lemmas.FoundationalLemmas.SAlgebra.SphereProductAssoc
import Canon.Lemmas.FoundationalLemmas.SAlgebra.UnitInduction

/-!
# Uniqueness of the product of the sphere

The product of the sphere is the only product that is based, commutes with structure maps and has
the left unit law.

## Main results

* `FoundationalLemmas.SAlgebra.eq_sphereMul`: uniqueness.
-/

universe u

open CategoryTheory CoordinateFree OnePoint
open CoordinateFree.IndexingSet (mapIsometry imageLevel)
open FoundationalLemmas.SphereLSpectrum (allLevels)
open WithLp (toLp)

noncomputable section

namespace FoundationalLemmas.SAlgebra

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {𝕃 : LinearIsometriesMonad.{u, u} U} {R : LSpectrum 𝕃}
  (η : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) R.A.obj)
  (huniv : ∀ (Y : Spectrum.{u, u} (allLevels U))
    (f : SuspensionHom (∞ : OnePoint (EuclideanSpace ℝ (Fin 0))) Y.obj),
    ∃! φ : R.A ⟶ Y, ∀ V, (φ.hom.map V).comp (η.map V) = f.map V)

/-- A based product that commutes with structure maps and has the left unit law is `sphereMul`,
with no continuity asked. -/
theorem eq_sphereMul
    (μ : ∀ (g : Iso2 U) (V : Fin 2 → allLevels U) (W : allLevels U), W.1 = (imageLevel g V).1 →
      (∀ i, R.A.obj.space (V i)) → R.A.obj.space W)
    (hbase : ∀ g V W hW (x : ∀ i, R.A.obj.space (V i)) i, x i = R.A.obj.base (V i) →
      μ g V W hW x = R.A.obj.base W)
    (hstr : ∀ g (V V' : Fin 2 → allLevels U) (hV : ∀ i, (V i).1 ≤ (V' i).1) (W W' : allLevels U) hW
      hW' (hle : W.1 ≤ W'.1) (x : ∀ i, R.A.obj.space (V i))
      (a : ∀ i, ↥((V' i).1 ⊓ (V i).1ᗮ)) (b : ↥(W'.1 ⊓ W.1ᗮ)),
      (b : U) = g (toLp 2 fun i => (a i : U)) →
      μ g V' W' hW' (fun i => R.A.obj.structureMap _ _ (hV i) (x i, OnePoint.some (a i))) =
        R.A.obj.structureMap W W' hle (μ g V W hW x, OnePoint.some b))
    (hunit : ∀ (g : Iso2 U) (V₀ V₁ W : allLevels U) hW
      (hle : (mapIsometry g.restrictSecond.toLinearIsometry V₁).1 ≤ W.1) (v : V₀.1)
      (y : R.A.obj.space V₁)
      (b : ↥(W.1 ⊓ (mapIsometry g.restrictSecond.toLinearIsometry V₁).1ᗮ)),
      (b : U) = g (toLp 2 ![(v : U), 0]) →
      μ g ![V₀, V₁] W hW
          (Fin.cons (η.map V₀ (OnePoint.some v, OnePoint.some 0)) (Fin.cons y finZeroElim)) =
        R.A.obj.structureMap _ W hle
          (LSpectrum.act R g.restrictSecond V₁ y, OnePoint.some b))
    (g : Iso2 U) (V₀ V₁ W : allLevels U) (hW : W.1 = (imageLevel g ![V₀, V₁]).1)
    (x : R.A.obj.space V₀) (y : R.A.obj.space V₁) :
    μ g ![V₀, V₁] W hW (Fin.cons x (Fin.cons y finZeroElim)) =
      sphereMul η huniv g ![V₀, V₁] W hW (Fin.cons x (Fin.cons y finZeroElim)) := by
  obtain rfl : W = imageLevel g ![V₀, V₁] := Subtype.ext hW
  refine Eq.trans ?_ (R.A.obj.structureMap_self _ _).symm
  refine eq_of_unit η huniv (Z := slice ((Spectrum.pullback g.toLinearIsometry).obj R.A) V₁)
    (fun V z => μ g ![V, V₁] (imageLevel g ![V, V₁]) rfl (Fin.cons z (Fin.cons y finZeroElim)))
    (fun V z => (productHom η huniv g y).hom.map V z) (fun V => ?_)
    (fun V => (productHom η huniv g y).hom.map_base V) (fun V V' hVV z a => ?_)
    (fun V V' hVV z a => (productHom η huniv g y).hom.map_structureMap V V' hVV (z, a))
    (fun V v => ?_) V₀ x
  · exact hbase g ![V, V₁] _ rfl (Fin.cons (R.A.obj.base V) (Fin.cons y finZeroElim)) 0 rfl
  · induction a using OnePoint.rec with
    | infty =>
      refine Eq.trans ?_ ((slice ((Spectrum.pullback g.toLinearIsometry).obj R.A)
        V₁).obj.structureMap_infty V V' hVV _).symm
      exact hbase g ![V', V₁] _ rfl (Fin.cons _ (Fin.cons y finZeroElim)) 0
        (R.A.obj.structureMap_infty V V' hVV z)
    | coe a => ?_
    have hV : ∀ i, ((![V, V₁] : Fin 2 → allLevels U) i).1 ≤ (![V', V₁] i).1 :=
      Fin.forall_fin_two.2 ⟨hVV, le_rfl⟩
    have hb : g (toLp 2 ![(a : U), 0]) ∈ (imageLevel g ![V', V₁]).1 ⊓
        (imageLevel g ![V, V₁]).1ᗮ := by
      refine ⟨⟨_, (left_mem V₁ a).1, rfl⟩, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (g.toLinearIsometry.inner_map_map _ _).trans ((left_mem V₁ a).2 u hu)
    refine Eq.trans ?_ ((hstr g ![V, V₁] ![V', V₁] hV _ _ rfl rfl
      (Submodule.map_mono (pair_mono hVV le_rfl)) (Fin.cons z (Fin.cons y finZeroElim))
      (Fin.cons a (Fin.cons ⟨0, zero_mem _, zero_mem _⟩ finZeroElim)) ⟨_, hb⟩ ?_).trans rfl)
    · refine congrArg (μ g ![V', V₁] _ rfl) (funext fun i => ?_)
      fin_cases i
      · rfl
      · exact (R.A.obj.structureMap_self V₁ y).symm
    · refine congrArg (fun u => g (toLp 2 u)) (funext fun i => ?_)
      fin_cases i <;> rfl
  · exact (hunit g V V₁ _ rfl (map_restrictSecond_le g V V₁) v y ⟨_, left_vector_mem g v⟩
      rfl).trans (productHom_unit η huniv g y V v).symm

end FoundationalLemmas.SAlgebra
