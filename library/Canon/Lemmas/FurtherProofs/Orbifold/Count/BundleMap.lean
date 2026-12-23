/-
Problems of gauge theory on isomorphic bundles over a Riemannian four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Rebase
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Transfer
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.BundleMap

/-!
# Problems on isomorphic bundles

Let two bundles over a Riemannian four-orbifold be isomorphic, and let their reference connections
differ by a bounded one-form.  If the equations of two problems of gauge theory correspond, then the
problems are isomorphic.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_isomorphism`
-/

open scoped Manifold Quaternion
open FurtherProofs.InstantonKnot (formEquiv formMap formMap_one_apply norm_formMap_one toForm)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : M → FormSpace}
  (h : F'.IsBundleMap F (.refl M) U (fun _ => 1) b) {A a : M → FormSpace}
include h

/-- Bounded connections correspond, if the reference connections differ by a bounded form. -/
private theorem isField_iff (hT : T'.IsPositive T (.refl M)) (hb : ∃ C, ∀ x, ‖b x‖ ≤ C) :
    F'.theory.IsField (fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x) ↔
      F.theory.IsField A := by
  obtain ⟨C, hC⟩ := hb
  refine and_congr (h.isConnection_iff hT rfl rfl) ⟨fun ⟨D, hD⟩ => ⟨D + C, fun x => ?_⟩,
    fun ⟨D, hD⟩ => ⟨D + C, fun x => ?_⟩⟩
  · have h1 := norm_sub_le (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x) (b x)
    rw [add_sub_cancel_right, norm_formMap_one] at h1
    exact h1.trans (add_le_add (hD x) (hC x))
  · refine (norm_add_le _ _).trans (add_le_add ?_ (hC x))
    rw [norm_formMap_one]
    exact hD x

/-- The terms which fix the gauge correspond, for each metric. -/
private theorem fixing_eq [T2Space M] {G : T.Stretch} {G' : T'.Stretch}
    (hG : ∀ x, G'.toFun x = G.toFun x) (ha : F.forms.IsSmooth a) (x : M) :
    F'.theory.fixing G' (fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x)
        (fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x)) x =
      formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.theory.fixing G A a x) := by
  have h0 (x : M) : G'.toFun x * 1 = 1 * G.toFun x := by rw [mul_one, one_mul, hG]
  have h1 := (h.stretch G' G (R := fun _ => 1) fun x _ => h0 x).divergence_eq (x := x)
    (fun _ _ => one_mem _) trivial (((F.isSmooth_components G).2 ha).isDiffAt x)
  have h2 : G'.components (fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x)) =
      fun x => (formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (G.components a x) : FormSpace) :=
    funext fun x => by
      ext i : 1
      simp only [MetricFrame.Stretch.components_apply, formMap_one_apply, map_sum, map_smul, hG]
  have h3 : G'.components (fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x) =
      fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (G.components A x) + G'.components b x :=
    funext fun x => components_eq (j := .refl M) (B := fun _ => 1) (R := fun _ => 1) (h0 x) A
  have hm (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
    (U x).injective (by simp [h.map_mul])
  ext i : 1
  rw [formMap_one_apply]
  refine Fin.cases ?_ (fun i => (map_zero _).symm) i
  show (F'.stretch G').divergence (G'.components _) x +
    ∑ k, ⁅G'.components (fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x) x k,
      G'.components _ x k⁆ = (U x).symm ((F.stretch G).divergence (G.components a) x +
        ∑ k, ⁅G.components A x k, G.components a x k⁆)
  rw [h2, h3]
  refine (congrArg (· + _) h1).trans ?_
  simp only [OpenPartialHomeomorph.refl_apply, id_eq, map_add, map_sum, PiLp.add_apply,
    formMap_one_apply, Ring.lie_def, map_sub, hm, add_mul, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  abel

variable [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Problem F.theory Λ Φ} {P' : Problem F'.theory Λ Φ}

/-- **Problems on isomorphic bundles** are isomorphic if their equations correspond. -/
theorem exists_isomorphism (hT : T'.IsIdentification T (.refl M)) (hb : ∃ C, ∀ x, ‖b x‖ ≤ C)
    (hG : ∀ l x, (P'.metric l).toFun x = (P.metric l).toFun x)
    (hc : ∀ l A, P'.condition l
      (fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x) = P.condition l A)
    (he : ∀ l A x, F.IsConnection A →
      P'.equation (l, fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x) x =
        formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.equation (l, A) x)) :
    ∃ e : P.Isomorphism P', ∀ A, e.field A =
      fun x => formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A x) + b x := by
  obtain ⟨j, hj⟩ := h.exists_jetEquiv hT hb
  obtain ⟨v, hv⟩ := h.exists_lpEquiv hT
  let S : P.Transfer P' :=
    { map := .refl M
      linear := fun x => formEquiv (A := 1) (by simp) (U x).symm
      shift := b
      variation := h.variation
      value := fun _ x => formEquiv (A := 1) (by simp) (U x).symm
      jets := j
      values := fun _ => v
      continuous_value := fun _ => continuous_const
      continuous_value_symm := fun _ => continuous_const
      ae_iff := fun _ => by rw [hT.volume_eq]; rfl
      linear_inclusion := fun x d => (h.toForm_variation x d).symm
      isJet_iff := hj
      coeFn_values := fun _ f => (hv f).mono fun x hx =>
        (congrArg toForm hx).trans (h.toForm_variation x _)
      isField_iff := fun _ => h.isField_iff hT.isPositive hb
      isGaugeEquivalent_iff := fun _ _ => h.isGaugeEquivalent_iff hT.isPositive rfl rfl
      condition_eq := hc
      equation_eq := fun l x hA hw => he l _ x (hA.1.add (isConnection_toForm hw))
      fixing_zero := fun {A} l x _ => fixing_zero (P.metric l) A x
      fixing_eq := fun {A w} l _ x _ hw => by
        have h1 := h.fixing_eq (A := A) (hG l) (isConnection_toForm hw).1 x
        simp only [← h.toForm_variation] at h1
        exact h1 }
  exact ⟨S.isomorphism, fun A => S.isomorphism_field A⟩

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
