/-
Borders of linear maps in Banach spaces which converge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WeakSpaces

/-!
# Borders in converging spaces

The same good sections may be elements of Banach spaces in several ways, for example after
exponential weights.  If the weights tend to zero, then a border which is read by an operator
without a weight is read by operators with the weights, and these converge.

## Main result

* `FurtherProofs.InstantonKnot.WeakSpaces.Reads.exists_tendsto`
-/

open Set Filter Topology Module

noncomputable section

namespace FurtherProofs.InstantonKnot.WeakSpaces

variable {X E F ι : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ ν : ℕ}

/-- The operator `S` with another operator and other vectors in the first component. -/
private def withVectors (S : E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ))
    (x : (E →L[ℝ] F) × (Fin μ → F)) : E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ) :=
  .inl ℝ F _ ∘L (x.1 ∘L .fst ℝ E _ +
    ∑ j, (.proj j ∘L .snd ℝ E _ : E × (Fin μ → ℝ) →L[ℝ] ℝ).smulRight (x.2 j)) +
      .inr ℝ F _ ∘L .snd ℝ F _ ∘L S

private theorem continuous_withVectors (S : E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ)) :
    Continuous (withVectors S) := by
  refine .add (continuous_const.clm_comp ((continuous_fst.clm_comp continuous_const).add
    (continuous_finsetSum _ fun j _ => ?_))) continuous_const
  exact (ContinuousLinearMap.smulRightL ℝ _ F _).continuous.comp
    ((continuous_apply j).comp continuous_snd)

private theorem withVectors_apply (S : E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ))
    (x : (E →L[ℝ] F) × (Fin μ → F)) (z : E × (Fin μ → ℝ)) :
    withVectors S x z = (x.1 z.1 + ∑ j, z.2 j • x.2 j, (S z).2) :=
  Prod.ext (by simp [withVectors, Prod.fst_sum]) (by simp [withVectors, Prod.snd_sum])

/-- The solutions without right-hand side, given by the last components. -/
private def solutions (i : E →L[ℝ] F) (S : E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ)) :
    (Fin ν → ℝ) →L[ℝ] F × (Fin μ → ℝ) :=
  i.prodMap (.id ℝ _) ∘L S.inverse ∘L .inr ℝ F _

variable {i : E →L[ℝ] F} {S₀ : E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ)}

private theorem solutions_eq (hS : S₀.IsInvertible) {z : E × (Fin μ → ℝ)} {y : Fin ν → ℝ}
    (hz : S₀ z = (0, y)) : solutions i S₀ y = (i z.1, z.2) := by
  have h1 : S₀.inverse (0, y) = z := hz ▸ hS.inverse_apply_self z
  exact congrArg (fun z : E × (Fin μ → ℝ) => (i z.1, z.2)) h1

/-- The last components are determined by the solutions. -/
private theorem exists_leftInverse (hS : S₀.IsInvertible) (hi : Function.Injective i) :
    ∃ g : F × (Fin μ → ℝ) →L[ℝ] Fin ν → ℝ, g ∘L solutions i S₀ = .id ℝ _ := by
  have hinj : Function.Injective (solutions i S₀) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    have h1 := hS.self_apply_inverse (0, y)
    have h2 : S₀.inverse (0, y) = 0 := Prod.ext
      (hi ((congrArg Prod.fst hy).trans (map_zero _).symm))
      (show (solutions i S₀ y).2 = 0 from congrArg Prod.snd hy)
    rw [h2, map_zero] at h1
    exact (congrArg Prod.snd h1).symm
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ)
    (solutions i S₀).range
  let e := LinearEquiv.ofInjective (solutions i S₀).toLinearMap hinj
  exact ⟨LinearMap.toContinuousLinearMap e.symm.toLinearMap ∘L π, ContinuousLinearMap.ext fun y =>
    (congrArg e.symm (hπ ⟨_, y, rfl⟩)).trans (e.symm_apply_apply y)⟩

/-- Determinants of maps with given values. -/
private theorem det_pos {A A₀ T : (Fin ν → ℝ) →L[ℝ] Fin ν → ℝ} {y c : Fin ν → Fin ν → ℝ}
    (hA : ∀ k, A (y k) = A₀ (Pi.single k 1)) (hT : ∀ k, T (y k) = c k) (h₀ : 0 < A₀.det)
    (h₁ : 0 < T.det) (hc : 0 < (Matrix.of c).det) : 0 < A.det := by
  let b := Pi.basisFun ℝ (Fin ν)
  have h1 : A.det * b.det y = A₀.det * b.det b := by
    refine (b.det_comp A.toLinearMap y).symm.trans (Eq.trans ?_ (b.det_comp A₀.toLinearMap b))
    exact congrArg b.det (funext fun k => (hA k).trans
      (congrArg A₀ (Pi.basisFun_apply ℝ _ k).symm))
  have h2 : T.det * b.det y = (Matrix.of c).det :=
    (b.det_comp T.toLinearMap y).symm.trans ((congrArg b.det (funext hT)).trans
      (Pi.basisFun_det_apply c))
  rw [b.det_self, mul_one] at h1
  exact pos_of_mul_pos_left (h1 ▸ h₀) (pos_of_mul_pos_right (h2 ▸ hc) h₁.le).le

variable {l : Filter ι} {U₀ : Submodule ℝ X} {U : ι → Submodule ℝ X} {P₀ : WeakSpaces U₀ E F}
  {P : ∀ i, WeakSpaces (U i) E F} {D : X → X} {L₀ : E →L[ℝ] F} {L : ι → E →L[ℝ] F}
  {ψ : Fin μ → X} {Q : X → Fin ν → ℝ} {M : Matrix (Fin ν) (Fin μ) ℝ}

/-- **Borders are read by converging operators** in converging spaces. -/
theorem Reads.exists_tendsto [CompleteSpace E] (h : P₀.Realises D L₀) (hS : P₀.Reads L₀ ψ Q M S₀)
    (hP : ∀ᶠ i in l, (P i).incl = P₀.incl ∧ (P i).Realises D (L i))
    (hQ : ∀ᶠ i in l, IsLinearMap ℝ fun u : U i => Q u) (hL : Tendsto L l (𝓝 L₀))
    (hv : ∀ u : U₀, ∀ ε > 0, ∀ᶠ i in l, ∃ h : (u : X) ∈ U i,
      dist ((P i).value ⟨u, h⟩) (P₀.value u) < ε) :
    ∃ S : ι → E × (Fin μ → ℝ) →L[ℝ] F × (Fin ν → ℝ), Tendsto S l (𝓝 S₀) ∧
      ∀ᶠ i in l, (P i).Reads (L i) ψ Q M (S i) := by
  classical
  let V (i : ι) (u : U₀) : F := if h : (u : X) ∈ U i then (P i).value ⟨u, h⟩ else 0
  have hU (u : U₀) : ∀ᶠ i in l, (u : X) ∈ U i := (hv u 1 one_pos).mono fun i h => h.1
  have hV (u : U₀) : Tendsto (V · u) l (𝓝 (P₀.value u)) := Metric.tendsto_nhds.2 fun ε hε =>
    (hv u ε hε).mono fun i ⟨h, h'⟩ => by rwa [show V i u = _ from dif_pos h]
  let S (i : ι) := withVectors S₀ (L i, fun j => V i ⟨ψ j, hS.mem j⟩)
  have hSl : Tendsto S l (𝓝 S₀) := by
    have h1 : withVectors S₀ (L₀, fun j => P₀.value ⟨ψ j, hS.mem j⟩) = S₀ :=
      ContinuousLinearMap.ext fun z => (withVectors_apply _ _ z).trans
        (Prod.ext (hS.fst_eq z.1 z.2).symm rfl)
    exact ((continuous_withVectors S₀).tendsto' _ _ h1).comp
      (hL.prodMk_nhds (tendsto_pi_nhds.2 fun j => hV _))
  obtain ⟨A₀, hA₀, hA₀'⟩ := hS.exists_lastMap
  obtain ⟨z, hz⟩ : ∃ z : Fin ν → E × (Fin μ → ℝ), ∀ k, S₀ (z k) = (0, Pi.single k 1) :=
    ⟨_, fun k => hS.isInvertible.self_apply_inverse _⟩
  choose u hu hu' using fun k => hS.exists_good h (x := (z k).1) (p := (z k).2) (f := 0)
    ((congrArg Prod.fst (hz k)).trans (map_zero _).symm)
  obtain ⟨g, hg⟩ := exists_leftInverse hS.isInvertible P₀.incl_injective
  have hT : ∀ᶠ i in l, 0 < (g ∘L solutions P₀.incl (S i)).det := by
    have h1 : ContinuousAt (fun S => (g ∘L solutions P₀.incl S).det) S₀ :=
      ContinuousLinearMap.continuous_det.continuousAt.comp (continuousAt_const.clm_comp
        (continuousAt_const.clm_comp (.clm_comp
          (hS.isInvertible.contDiffAt_map_inverse (n := 0)).continuousAt continuousAt_const)))
    refine hSl.eventually (h1.eventually (lt_mem_nhds ?_))
    change 0 < (g ∘L solutions P₀.incl S₀).det
    simp [hg, ContinuousLinearMap.det]
  have hc : ∀ᶠ i in l, 0 < (Matrix.of fun k => g (V i (u k), (z k).2)).det := by
    have h1 (k : Fin ν) : Tendsto (fun i => g (V i (u k), (z k).2)) l (𝓝 (Pi.single k 1)) := by
      have h2 : g (P₀.value (u k), (z k).2) = Pi.single k 1 := by
        rw [← hu k, ← solutions_eq hS.isInvertible (hz k)]
        exact DFunLike.congr_fun hg _
      exact (g.continuous.tendsto' _ _ h2).comp ((hV (u k)).prodMk_nhds tendsto_const_nhds)
    have h2 : Continuous fun c : Fin ν → Fin ν → ℝ => (Matrix.of c).det := continuous_id.matrix_det
    have h3 : Matrix.of (fun k : Fin ν => (Pi.single k 1 : Fin ν → ℝ)) = 1 := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    exact ((h2.tendsto' _ _ ((congrArg _ h3).trans Matrix.det_one)).comp
      (tendsto_pi_nhds.2 h1)).eventually (lt_mem_nhds one_pos)
  refine ⟨S, hSl, ?_⟩
  filter_upwards [hP, hQ, hT, hc, hSl.eventually hS.isInvertible.eventually_nhds,
    eventually_all.2 fun k => hU (u k), eventually_all.2 fun j => hU ⟨ψ j, hS.mem j⟩] with
    i ⟨hi, hr⟩ hQ hT hc hSi hui hψ
  have hw : (P i).HasVectors (L i) ψ (S i) := ⟨hψ, fun x p =>
    (congrArg Prod.fst (withVectors_apply _ _ _)).trans (by simp [V, hψ])⟩
  obtain ⟨A, hA⟩ := hw.exists_lastMap hr hSi hQ M
  choose x hx hx' using fun k => hw.exists_weak hr (u := ⟨u k, hui k⟩) (f := 0) (p := (z k).2)
    (hu' k)
  have h1 (k : Fin ν) : S i (x k, (z k).2) = (0, (S i (x k, (z k).2)).2) :=
    Prod.ext ((hx' k).trans (map_zero _)) rfl
  refine ⟨hw, hSi, A, det_pos (y := fun k => (S i (x k, (z k).2)).2) (fun k => ?_) (fun k => ?_)
    hA₀ hT hc, hA⟩
  · exact (hA _ _ _ (hx k) (h1 k)).symm.trans (hA₀' (z k) _ _ (hu k) (hz k))
  · refine congrArg g ((solutions_eq hSi (h1 k)).trans ?_)
    rw [← hi, hx k]
    simp [V, hui k]

end FurtherProofs.InstantonKnot.WeakSpaces
