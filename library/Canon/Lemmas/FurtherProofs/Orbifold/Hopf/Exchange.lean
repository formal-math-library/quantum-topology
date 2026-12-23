/-
Hopf maps whose two functions are exchanged.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic

/-!
# Exchanged functions of Hopf maps

The two functions of a Hopf map may be exchanged.  The orbifold and the bundle are the same then.
The identifications of the fibres with the quaternions change by the automorphism which exchanges
`i` and `j`.

## Main definition

* `FurtherProofs.Orbifold.exchangeTurn`: this automorphism.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.swap`: the bundle.
* `FurtherProofs.Orbifold.IsHopfSpace.swap`: the orbifold.
-/

open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The automorphism of the quaternions which exchanges `i` and `j`. -/
private def exchangeMap (p : ℍ[ℝ]) : ℍ[ℝ] := ⟨p.re, p.imJ, p.imI, -p.imK⟩

section

variable (p q : ℍ[ℝ])

@[simp] private theorem re_exchangeMap : (exchangeMap p).re = p.re := rfl

@[simp] private theorem imI_exchangeMap : (exchangeMap p).imI = p.imJ := rfl

@[simp] private theorem imJ_exchangeMap : (exchangeMap p).imJ = p.imI := rfl

@[simp] private theorem imK_exchangeMap : (exchangeMap p).imK = -p.imK := rfl

/-- The automorphism of the quaternions which exchanges `i` and `j`. -/
def exchangeTurn : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun := exchangeMap
  invFun := exchangeMap
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' c p := by ext <;> simp
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  norm_map' p := by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    show ‖exchangeMap p‖ ^ 2 = ‖p‖ ^ 2
    rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Quaternion.normSq_def']
    simp
    ring

private theorem exchangeTurn_mul : exchangeTurn (p * q) = exchangeTurn p * exchangeTurn q := by
  show exchangeMap (p * q) = exchangeMap p * exchangeMap q
  ext <;> simp <;> ring

theorem signTurn_exchangeTurn (a b : ℤˣ) :
    signTurn a b (exchangeTurn p) = exchangeTurn (signTurn b a p) :=
  Quaternion.ext _ _ rfl rfl rfl <| by
    show (a : ℤ) * (b : ℤ) * -p.imK = -((b : ℤ) * (a : ℤ) * p.imK)
    ring

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] {ψ : M → ℂ × ℂ}

theorem IsHopfMap.swap [ChartedSpace H M] (h : IsHopfMap I ψ) :
    IsHopfMap I fun x => (ψ x).swap :=
  ⟨(ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).contDiff.contMDiff.comp h.contMDiff,
    fun x hx => h.ne_zero x (Prod.swap_injective hx), h.surjective_snd, h.surjective_fst⟩

variable [FiniteDimensional ℝ E] [OrbifoldSpace I M]

private theorem IsRoot.swap {W : Set (Cover I M)} {r : Cover I M → ℂ × ℂ} (h : IsRoot I ψ W r) :
    IsRoot I (fun x => (ψ x).swap) W fun y => (r y).swap where
  isOpen := h.isOpen
  contMDiffOn :=
    (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).contDiff.contMDiff.comp_contMDiffOn h.contMDiffOn
  sq_eq hy := congrArg Prod.swap (h.sq_eq hy)

variable {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The functions of a bundle may be exchanged.** -/
theorem QuaternionBundle.IsHopfBy.swap (h : F.IsHopfBy ψ U) :
    F.IsHopfBy (fun x => (ψ x).swap) fun x => exchangeTurn.trans (U x) where
  map_mul x p q := (congrArg (U x) (exchangeTurn_mul p q)).trans (h.map_mul x _ _)
  exists_frame x := by
    obtain ⟨W, r, V, hx, hr, hV, hVU⟩ := h.exists_frame x
    exact ⟨W, _, fun y => exchangeTurn.trans (V y), hx, hr.swap, fun p => hV _, fun y hy hy' =>
      LinearIsometryEquiv.ext fun p => (congrArg (· (exchangeTurn p)) (hVU y hy hy')).trans
        (congrArg (U (proj y)) (signTurn_exchangeTurn p _ _))⟩

variable [ChartedSpace H M]

/-- **The functions of an orbifold may be exchanged.** -/
theorem IsHopfSpace.swap (h : IsHopfSpace I ψ) : IsHopfSpace I fun x => (ψ x).swap where
  contMDiff_proj := h.contMDiff_proj
  mem_regular_iff := h.mem_regular_iff.trans and_comm
  exists_isRoot y := by
    obtain ⟨W, r, hy, hr, hi⟩ := h.exists_isRoot y
    refine ⟨W, _, hy, hr.swap, fun z hz => ?_⟩
    have h1 : ContMDiff (I.prod 𝓘(ℝ, ℂ × ℂ)) (I.prod 𝓘(ℝ, ℂ × ℂ)) ∞
        fun p : M × ℂ × ℂ => (p.1, p.2.swap) :=
      contMDiff_fst.prodMk
        ((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).contDiff.contMDiff.comp contMDiff_snd)
    have h2 := hi z hz
    rw [show (fun z => (proj z, r z)) = (fun p : M × ℂ × ℂ => (p.1, p.2.swap)) ∘
      fun z => (proj z, (r z).swap) from rfl, mfderiv_comp (I' := I.prod 𝓘(ℝ, ℂ × ℂ)) z
      (h1.mdifferentiable (by simp) _) ((h.contMDiff_proj.mdifferentiableAt (by simp)).prodMk
        ((hr.swap.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)))]
      at h2
    exact .of_comp h2

end FurtherProofs.Orbifold
