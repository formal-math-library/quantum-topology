/-
Orientations along maps of cylinders.
-/
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Canon.Lemmas.Manifold.Orientation.Prod

/-!
# Orientations along maps of cylinders

A map of cylinders that grows along the line preserves orientation exactly if its second component
does so on the slices.

## Main results

* `FurtherProofs.InstantonKnot.Handle.preservesAt_of_cylinder`
-/

open scoped Manifold ContDiff Topology
open Module Function Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

/-- If a triangular map with a positive first entry carries a product orientation to another, its
second entry carries the second factors. -/
theorem carriesOrientation_of_triangular {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))}
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {c : ℝ} (hc : 0 < c)
    {B : ℝ × E →L[ℝ] E'} (h : CarriesOrientation (E := ℝ × E) (E' := ℝ × E')
      (_root_.Orientation.prod w₁ w) (_root_.Orientation.prod w₁ w')
      ((c • ContinuousLinearMap.fst ℝ ℝ E).prod B)) :
    CarriesOrientation w w' (B.comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
  have hL : Bijective ((c • ContinuousLinearMap.fst ℝ ℝ E).prod B) := by
    obtain ⟨A, hA, -⟩ := id h
    exact funext hA ▸ A.bijective
  have hA : Bijective (B.comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
    refine ⟨fun v v' hv => ?_, fun u => ?_⟩
    · exact congrArg Prod.snd (hL.1 (a₁ := (0, v)) (a₂ := (0, v')) (Prod.ext (by simp) hv))
    · obtain ⟨p, hp⟩ := hL.2 (0, u)
      obtain ⟨hp1, hp2⟩ := Prod.ext_iff.1 hp
      have h0 : p.1 = 0 := by simpa [hc.ne'] using hp1
      exact ⟨p.2, (congrArg B (Prod.ext h0.symm rfl : (0, p.2) = p)).trans hp2⟩
  let T : ℝ × ℝ → ℝ × E →L[ℝ] ℝ × E' := fun q => (q.2 • ContinuousLinearMap.fst ℝ ℝ E).prod
    (q.1 • B.comp ((ContinuousLinearMap.inl ℝ ℝ E).comp (ContinuousLinearMap.fst ℝ ℝ E)) +
      (B.comp (ContinuousLinearMap.inr ℝ ℝ E)).comp (ContinuousLinearMap.snd ℝ ℝ E))
  have hT (q : ℝ × ℝ) (p : ℝ × E) : T q p = (q.2 * p.1, q.1 • B (p.1, 0) + B (0, p.2)) := rfl
  have hT1 : T (1, c) = (c • ContinuousLinearMap.fst ℝ ℝ E).prod B := by
    ext p <;> simp [T, ← map_add]
  have hT0 : T (0, 1) = (ContinuousLinearMap.id ℝ ℝ).prodMap
      (B.comp (ContinuousLinearMap.inr ℝ ℝ E)) := by
    ext p <;> simp [T]
  have hbij : ∀ q ∈ (univ : Set ℝ) ×ˢ Ioi (0 : ℝ), Bijective (T q) := fun q hq => by
    have hq' : q.2 ≠ 0 := (mem_Ioi.1 hq.2).ne'
    refine ⟨fun p p' hp => ?_, fun u => ?_⟩
    · rw [hT, hT] at hp
      obtain ⟨hp1, hp2⟩ := Prod.ext_iff.1 hp
      have h1 : p.1 = p'.1 := mul_left_cancel₀ hq' hp1
      simp only [h1, add_right_inj] at hp2
      exact Prod.ext h1 (hA.1 hp2)
    · obtain ⟨v, hv⟩ := hA.2 (u.2 - q.1 • B (u.1 / q.2, 0))
      refine ⟨(u.1 / q.2, v), ?_⟩
      rw [hT]
      exact Prod.ext (mul_div_cancel₀ _ hq') (eq_sub_iff_add_eq'.1 hv)
  have hTc : ContinuousOn T ((univ : Set ℝ) ×ˢ Ioi (0 : ℝ)) :=
    ((ContinuousLinearMap.prodL ℝ).continuous.comp ((continuous_snd.smul continuous_const).prodMk
      ((continuous_fst.smul continuous_const).add continuous_const))).continuousOn
  have h0 := CarriesOrientation.of_isPreconnected (isPreconnected_univ.prod isPreconnected_Ioi) hTc
    hbij (x₀ := ((1 : ℝ), c)) (mk_mem_prod (mem_univ _) hc) (hT1 ▸ h) (x := ((0 : ℝ), (1 : ℝ)))
    (mk_mem_prod (mem_univ _) (mem_Ioi.2 one_pos))
  refine (carriesOrientation_or_neg w w' hA).resolve_right fun h1 => h0.not_neg ?_
  rw [hT0, ← _root_.Orientation.prod_neg_right]
  exact (CarriesOrientation.id w₁).prodMap h1

/-- If a triangular map with a positive last entry carries a product orientation to another, its
first entry carries the first factors. -/
theorem carriesOrientation_of_triangular_left {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {w₁ : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))}
    {w : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {w' : _root_.Orientation ℝ E' (Fin (finrank ℝ E'))} {c : ℝ} (hc : 0 < c) {A : E →L[ℝ] E'}
    {μ : E →L[ℝ] ℝ} (h : CarriesOrientation (E := E × ℝ) (E' := E' × ℝ)
      (_root_.Orientation.prod w w₁) (_root_.Orientation.prod w' w₁)
      ((A.comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
        (μ.comp (ContinuousLinearMap.fst ℝ E ℝ) + c • ContinuousLinearMap.snd ℝ E ℝ))) :
    CarriesOrientation w w' A := by
  have hL : Bijective ((A.comp (ContinuousLinearMap.fst ℝ E ℝ)).prod
      (μ.comp (ContinuousLinearMap.fst ℝ E ℝ) + c • ContinuousLinearMap.snd ℝ E ℝ)) := by
    obtain ⟨A, hA, -⟩ := id h
    exact funext hA ▸ A.bijective
  have hA : Bijective A := by
    refine ⟨fun v v' hv => ?_, fun u => ?_⟩
    · refine congrArg Prod.fst (hL.1 (a₁ := (v, -μ v / c)) (a₂ := (v', -μ v' / c))
        (Prod.ext hv ?_))
      simp [mul_div_cancel₀ _ hc.ne']
    · obtain ⟨p, hp⟩ := hL.2 (u, 0)
      exact ⟨p.1, congrArg Prod.fst hp⟩
  refine (carriesOrientation_or_neg w w' hA).resolve_right fun h1 => h.not_neg ?_
  rw [← _root_.Orientation.prod_neg_left]
  exact h1.triangular_pos w₁ μ hc

/-- If a map of cylinders that grows along the line preserves orientation, so does its second
component on the slice. -/
theorem preservesAt_of_cylinder {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {I : ModelWithCorners ℝ E H}
    {I' : ModelWithCorners ℝ E' H'} {N N' : Type*} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I 1 N] [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' 1 N']
    {oL : Manifold.Orientation 𝓘(ℝ, ℝ) ℝ} {o : Manifold.Orientation I N}
    {o' : Manifold.Orientation I' N'} {c : ℝ × N → ℝ × N'} {x : N} {δ : ℝ} (hδ : 0 < δ)
    (hc : (fun q => (c q).1) =ᶠ[𝓝 (0, x)] fun q => δ * q.1)
    (hd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I') c (0, x))
    (h : (oL.prod o).PreservesAt (oL.prod o') c (0, x)) :
    o.PreservesAt o' (fun y => (c (0, y)).2) x := by
  have h1 : mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (fun q => (c q).1) (0, x) =
      δ • ContinuousLinearMap.fst ℝ ℝ E := by
    rw [hc.mfderiv_eq]
    exact ((hasMFDerivAt_fst (0, x)).const_smul δ).mfderiv
  let B : ℝ × E →L[ℝ] E' := mfderiv (𝓘(ℝ, ℝ).prod I) I' (fun q => (c q).2) (0, x)
  have h2 : mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I') c (0, x) =
      (δ • ContinuousLinearMap.fst ℝ ℝ E).prod B :=
    (hd.fst.mfderiv_prod hd.snd).trans (by rw [h1]; rfl)
  let w : ℝ → _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) := oL.toFun
  have h3 : CarriesOrientation (E := ℝ × E) (E' := ℝ × E')
      (_root_.Orientation.prod (w 0) (o.toFun x))
      (_root_.Orientation.prod (w (c (0, x)).1) (o'.toFun (c (0, x)).2))
      ((δ • ContinuousLinearMap.fst ℝ ℝ E).prod B) := h2 ▸ h
  rw [show (c (0, x)).1 = 0 from hc.self_of_nhds.trans (mul_zero δ)] at h3
  have h4 : mfderiv I I' (fun y => (c (0, y)).2) x = B.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    refine (mfderiv_comp x (g := fun q => (c q).2) hd.snd
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).trans ?_
    rw [mfderiv_prod_right]
    rfl
  obtain ⟨A, hA, hAo⟩ := carriesOrientation_of_triangular hδ h3
  exact ⟨A, fun v => (hA v).trans (DFunLike.congr_fun h4 v).symm, hAo⟩

end FurtherProofs.InstantonKnot.Handle

end
