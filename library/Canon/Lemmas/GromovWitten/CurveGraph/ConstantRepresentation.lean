/-
Torus bundles with constant fibres.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Representation
import Canon.Lemmas.GromovWitten.ToricMaps.MovingDet
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Constant representations of a torus

A finite-dimensional vector space with a diagonalisable endomorphism is a natural representation of
the torus, the same for all objects.  Its bundle is a sum of trivial lines, one for each vector of a
basis of eigenvectors.  So its Euler class is a number.

## Main definitions

* `GromovWitten.FixedMaps.TorusBundle.const`: the bundle.
* `GromovWitten.CurveObjects.Representation.const`: the representation.

## Main results

* `GromovWitten.CurveObjects.Representation.HasBundle.const`
* `GromovWitten.FixedMaps.TorusBundle.eulerClass_moving_const`: the Euler class of the part that the
  torus moves.
-/

open Filter Finset Module FurtherNotions.EdgeWeights StableMappingClass.Moduli
open scoped Topology

noncomputable section

namespace Module.End

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] {a : End K W}

/-- An endomorphism with a basis of eigenvectors is diagonalisable. -/
theorem iSup_eigenspace_eq_top {ι : Type*} (b : Basis ι K W) {w : ι → K}
    (h : ∀ i, a (b i) = w i • b i) : ⨆ c, a.eigenspace c = ⊤ :=
  (Submodule.eq_top_iff_forall_basis_mem b).2 fun i =>
    Submodule.mem_iSup_of_mem (w i) (mem_eigenspace_iff.2 (h i))

variable [FiniteDimensional K W] (ha : ⨆ c, a.eigenspace c = ⊤)

include ha

/-- A diagonalisable endomorphism has a basis of eigenvectors. -/
theorem exists_eigenbasis :
    ∃ b : Basis (Σ c : a.Eigenvalues, Fin (finrank K (a.eigenspace c))) K W,
      ∀ i, a (b i) = (i.1 : K) • b i := by
  classical
  have h : DirectSum.IsInternal fun c : a.Eigenvalues => a.eigenspace c := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (a.eigenspaces_iSupIndep.comp Subtype.val_injective) (top_le_iff.1 (ha ▸ iSup_le fun c => ?_))
    by_cases hc : a.HasEigenvalue c
    · exact le_iSup (fun c : a.Eigenvalues => a.eigenspace c) ⟨c, hc⟩
    · rw [not_not.1 (hasEigenvalue_iff.not.1 hc)]
      exact bot_le
  exact ⟨h.collectedBasis fun c => finBasis K (a.eigenspace c), fun i =>
    mem_eigenspace_iff.1 (h.collectedBasis_mem _ i)⟩

/-- The dual basis consists of eigenvectors of the contragredient endomorphism. -/
theorem exists_eigenbasis_dual :
    ∃ b : Basis (Σ c : a.Eigenvalues, Fin (finrank K (a.eigenspace c))) K (Dual K W),
      ∀ i, (-a.dualMap) (b i) = (-i.1 : K) • b i := by
  classical
  obtain ⟨b, hb⟩ := exists_eigenbasis ha
  refine ⟨b.dualBasis, fun i => b.ext fun j => ?_⟩
  obtain rfl | hij := eq_or_ne j i <;> simp [*]

/-- The contragredient endomorphism is diagonalisable. -/
theorem iSup_eigenspace_neg_dualMap : ⨆ c, End.eigenspace (-a.dualMap) c = ⊤ := by
  obtain ⟨b, hb⟩ := exists_eigenbasis_dual ha
  exact iSup_eigenspace_eq_top b hb

end Module.End

namespace GromovWitten

variable {V : Type} {g n : V → ℕ} {K : Type} [AddCommGroup K] [Module ℂ K] [FiniteDimensional ℂ K]

namespace FixedMaps.TorusBundle

/-- The **constant bundle** of a diagonalisable endomorphism `a`: for each eigenvalue as many trivial
lines as its eigenspace has dimensions.  They are pulled back from the factor `v`. -/
def const (v : V) (a : End ℂ K) : TorusBundle g n :=
  pi fun i : Σ c : a.Eigenvalues, Fin (finrank ℂ (a.eigenspace c)) => .line v i.1

variable (v : V) {a : End ℂ K} (hg : ∀ v, 2 < 2 * g v + n v)

/-- The Euler class of the part that the torus moves is the product of the nonzero eigenvalues. -/
theorem eulerClass_moving_const (ha : ⨆ c, a.eigenspace c = ⊤) :
    (const v a).moving.eulerClass hg = algebraMap ℂ _ (movingDet a) := by
  classical
  obtain ⟨b, hb⟩ := End.exists_eigenbasis ha
  rw [const, eulerClass_moving_pi, movingDet_eq_prod b a _ hb, prod_filter, map_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [eulerClass_moving_line, ite_not]

end FixedMaps.TorusBundle

namespace CurveObjects.Representation

open FixedMaps

variable {𝒜 : CurveObjects g n} (a : End ℂ K)

variable (𝒜) in
/-- The **constant representation** `K`, on which the torus acts by `a`.  Vectors converge when all
linear forms do so. -/
def const : 𝒜.Representation where
  space _ := K
  action _ := a
  map _ := LinearMap.id
  map_action _ _ := rfl
  TendsTo _ x x₀ := ∀ φ : Dual ℂ K, Tendsto (fun k => φ (x k)) atTop (𝓝 (φ x₀))

variable {a}

theorem HasBundle.const (v : V) (ha : ⨆ c, a.eigenspace c = ⊤) :
    (const 𝒜 a).HasBundle (.const v a) := by
  obtain ⟨b, hb⟩ := End.exists_eigenbasis ha
  refine HasBundle.congr (HasBundle.pi fun i : Σ c : a.Eigenvalues,
    Fin (finrank ℂ (a.eigenspace c)) => HasBundle.line 𝒜 v (i.1 : ℂ)) (fun _ => b.equivFun)
      (fun _ x => funext fun i => ?_) (fun _ _ => rfl)
        fun _ x x₀ => ⟨fun h i => h (b.coord i), fun h φ => ?_⟩
  · classical
    have hi : b.coord i ∘ₗ a = (i.1 : ℂ) • b.coord i := b.ext fun j => by
      obtain rfl | hij := eq_or_ne j i <;> simp [*]
    exact LinearMap.congr_fun hi x
  · have hφ (y : K) : φ y = ∑ i, b.coord i y * φ (b i) := by
      conv_lhs => rw [← b.sum_repr y, map_sum]
      simp
    exact (congrArg (fun c => Tendsto _ _ (𝓝 c)) (hφ x₀)).mpr <|
      (tendsto_finsetSum univ fun i _ => Tendsto.mul_const (φ (b i)) (h i)).congr fun k =>
        (hφ (x k)).symm

end CurveObjects.Representation

end GromovWitten
