/-
Symmetries of manifolds with bundles of quaternion algebras.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend

/-!
# Symmetries

A symmetry is a diffeomorphism which keeps the orientation, with a lift to the bundle.  It need not
keep the metric or the connection.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSymmetry F r U C`: smooth families of symmetries
  which are the identity off `C`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSymmetry.isPositive`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.IsSymmetry.isCovered`: the single symmetries.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSymmetry.comp`: a change of the parameters.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ]

/-- The permutations `r l` of the manifold and the automorphisms `U l x` of the fibres are a smooth
family of symmetries of the bundle.  Off the set `C` they are the identity. -/
structure IsSymmetry (F : QuaternionBundle T) (r : Λ → Equiv.Perm M)
    (U : Λ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (C : Set M) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, Λ).prod I) I ∞ fun q : Λ × M => r q.1 q.2
  contMDiff_symm : ContMDiff (𝓘(ℝ, Λ).prod I) I ∞ fun q : Λ × M => (r q.1).symm q.2
  exists_matrix (l : Λ) (x : M) : ∃ B : Matrix (Fin n) (Fin n) ℝ, 0 < B.det ∧
    ∀ i, mfderiv I I (r l) x (T.frame i x) = ∑ j, B i j • T.frame j (r l x)
  map_mul (l : Λ) (x : M) (p q : ℍ[ℝ]) : U l x (p * q) = U l x p * U l x q
  contMDiffAt_lift {k m : T.Index} {q : Λ × M} : r q.1 q.2 ∈ T.source k → q.2 ∈ T.source m →
    ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞
      (fun q : Λ × M => (((F.turn m q.2).symm.trans ((U q.1 q.2).trans
        (F.turn k (r q.1 q.2)))).toContinuousLinearEquiv : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) q
  apply_eq (l : Λ) {x : M} : x ∉ C → r l x = x
  lift_eq (l : Λ) {x : M} : x ∉ C → U l x = .refl ℝ ℍ[ℝ]

namespace IsSymmetry

variable {F : QuaternionBundle T} {r : Λ → Equiv.Perm M} {U : Λ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Set M}
  (h : F.IsSymmetry r U C)
include h

/-- A change of the parameters. -/
theorem comp {Λ' : Type*} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {f : Λ' → Λ}
    (hf : ContDiff ℝ ∞ f) : F.IsSymmetry (r ∘ f) (U ∘ f) C where
  contMDiff := h.contMDiff.comp ((hf.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  contMDiff_symm := h.contMDiff_symm.comp ((hf.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  exists_matrix l := h.exists_matrix (f l)
  map_mul l := h.map_mul (f l)
  contMDiffAt_lift {_ _ q} hk hm := (h.contMDiffAt_lift (q := (f q.1, q.2)) hk hm).comp q
    ((hf.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
  apply_eq l := h.apply_eq (f l)
  lift_eq l := h.lift_eq (f l)

/-- The single diffeomorphisms. -/
def diffeomorph (l : Λ) : M ≃ₘ⟮I, I⟯ M where
  toEquiv := r l
  contMDiff_toFun := h.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := h.contMDiff_symm.comp (contMDiff_const.prodMk contMDiff_id)

theorem isPositive (l : Λ) :
    T.IsPositive T (h.diffeomorph l).toHomeomorph.toOpenPartialHomeomorph :=
  ⟨(h.diffeomorph l).contMDiff_toFun.contMDiffOn, (h.diffeomorph l).contMDiff_invFun.contMDiffOn,
    fun x _ => h.exists_matrix l x⟩

theorem isCovered (l : Λ) : F.IsCovered F.toMetricBundle
    (h.diffeomorph l).toHomeomorph.toOpenPartialHomeomorph (U l) := fun _ _ x _ hk hm =>
  (h.contMDiffAt_lift (q := (l, x)) hk hm).comp x
    (contMDiff_const.prodMk contMDiff_id).contMDiffAt

end IsSymmetry

end FurtherProofs.InstantonKnot.QuaternionBundle
