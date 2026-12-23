/-
A fixed point of the gluing map gives gluing transformations.
-/
import Canon.Lemmas.Kleinian.Gluing.Setup
import Canon.Lemmas.Kleinian.Skinning.Restriction
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv
import Canon.Lemmas.MeasurableRiemannMapping.Gluing
import Canon.Lemmas.MeasurableRiemannMapping.Locality
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The fixed point glues

A fixed point of the gluing map is a family `z` of deformations, with equivalent ones `x`, such
that at every disc the map `x ∘ glue ∘ z⁻¹` of the deformed disc onto the exterior of the deformed
partner is conformal.  Inverted, the same map at the partner is conformal on the exterior of the
deformed disc and has the same boundary values, so the two glue to a quasiconformal map of the
plane with vanishing coefficient, the identity: in the normalised coordinates the deformed disc is
the exterior of its deformed partner, and the boundary values of the gluing map are the identity.

## Main results

* `Kleinian.Gluing.eq_self_of_conformal_sides`: two sided rigidity.
* `Kleinian.Gluing.Setup.IsValid.image_disc_eq_of_fixed`: the gluing.
-/

noncomputable section

open Complex Function Hyperbolic MeasureTheory Set Topology
open MeasurableRiemann Kleinian.Teichmueller Kleinian.Deformation
open scoped MatrixGroups OnePoint

namespace Kleinian.Gluing

/-- **Rigidity of two conformal sides.**  Quasiconformal maps that agree on the null frontier of
an open set and send it to the same image, one conformal on the set and the other on its exterior,
are the identity there. -/
theorem eq_self_of_conformal_sides {k : ℝ} {P Q : ℂ ≃ₜ ℂ} {V : Set ℂ} (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hP : IsNormalisedQC k P) (hQ : IsNormalisedQC k Q) (hV : IsOpen V)
    (heq : ∀ z ∈ frontier V, P z = Q z) (himg : P '' V = Q '' V)
    (hPV : DifferentiableOn ℂ P V) (hQV : DifferentiableOn ℂ Q (closure V)ᶜ)
    (hnull : volume (frontier V) = 0) :
    (∀ z ∈ V, P z = z) ∧ ∀ z ∉ V, Q z = z := by
  classical
  obtain ⟨H, hH, hHe⟩ := hP.exists_piecewise hQ h₀ h₁ hV heq himg
  obtain ⟨μ, p, hμm, hμb, hp⟩ := hH.exists_coefficient
  obtain ⟨ν, r, hνm, hνb, hr⟩ := isNormalisedQC_refl.exists_coefficient
  have h0 : ∀ {W : Set ℂ} {g : ℂ → ℂ}, IsOpen W → EqOn H g W → DifferentiableOn ℂ g W →
      ∀ᵐ z, z ∈ W → μ z = 0 := by
    intro W g hW hHg hg
    filter_upwards [hνb, coefficient_ae_eq_of_differentiableOn (F := Homeomorph.refl ℂ) (G := H)
      h₀ h₁ hνm (hνb.mono fun z hz => hz.trans h₀) hμm hμb rfl rfl hr hH.map_zero hH.map_one hp hW
      (by simpa using hg.congr hHg)] with z h1 h2 hzW
    rw [← h2 hzW, norm_le_zero_iff.1 h1]
  have hzero : ∀ᵐ z, μ z = 0 := by
    filter_upwards [h0 hV (fun z hz => by simp [hHe, hz]) hPV,
      h0 isClosed_closure.isOpen_compl (fun z hz => by
        simp [hHe, show z ∉ V from fun h => hz (subset_closure h)]) hQV,
      measure_eq_zero_iff_ae_notMem.1 hnull] with z h1 h2 h3
    by_cases hz : z ∈ V
    · exact h1 hz
    · exact h2 fun hc => h3 ⟨hc, by rwa [hV.interior_eq]⟩
  have hid : H = Homeomorph.refl ℂ := IsNormalisedQC.eq_refl
    ⟨hH.map_zero, hH.map_one, μ, p, hμm, hzero.mono fun z hz => by rw [hz, norm_zero], hp⟩
  have hval : ∀ z, V.piecewise P Q z = z := fun z => by rw [← hHe, hid]; rfl
  exact ⟨fun z hz => by simpa [hz] using hval z, fun z hz => by simpa [hz] using hval z⟩

namespace Setup

variable {I J : Type*} {S : Setup I J}

/-- The frontier of a disc is null. -/
theorem IsValid.volume_frontier_disc (hS : S.IsValid) (j : J) :
    volume (frontier (S.disc j)) = 0 := by
  set g := (S.chart j).out
  have hg : (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = S.chart j :=
    QuotientGroup.out_eq' _
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_comp_moebiusMap g⁻¹ (measure_eq_zero_iff_ae_notMem.1 (hS.null (S.piece j))),
    ae_denom_ne_zero g⁻¹] with z hz hd hzf
  refine hz (((hS.carries j).symm.mem_boundary (z : OnePoint ℂ)).2
    (hS.frontier_subset_side j z hzf) |> fun h => ?_)
  rw [← hg, ← QuotientGroup.mk_inv, sphereMoebius_mk, moebiusAtInfinity_coe_of_ne hd] at h
  exact h

/-- The gluing map carries the frontier of a disc to that of its partner. -/
theorem IsValid.glue_mem_frontier (hS : S.IsValid) {j : J} {u : ℂ}
    (hu : u ∈ frontier (S.disc j)) : S.glue j u ∈ frontier (S.disc (S.τ j)) := by
  have h : S.glue j u ∈ frontier (S.glue j '' S.disc j) := by
    rw [← (S.glue j).image_frontier]
    exact mem_image_of_mem _ hu
  rw [hS.image_disc j, frontier_compl] at h
  exact frontier_closure_subset h

/-- Paired gluing maps undo each other on the frontier of a disc. -/
theorem IsValid.glue_τ_glue (hS : S.IsValid) {j : J} {u : ℂ} (hu : u ∈ frontier (S.disc j)) :
    S.glue (S.τ j) (S.glue j u) = u := by
  have h := hS.glue_glue (S.τ j)
  rw [hS.τ_τ] at h
  exact h u hu

/-- Equivalent deformations send a disc to the same image. -/
theorem IsValid.image_disc_congr (hS : S.IsValid) (j : J) {y y' : Deformation (S.side j)}
    (h : y ≈ y') : y.map '' S.disc j = y'.map '' S.disc j := by
  have heq : ∀ u : ℂ, (u : OnePoint ℂ) ∈ (S.side j).boundary → y.map u = y'.map u := fun u hu => by
    simpa [onePointCongr_coe] using h hu
  obtain ⟨u, hu, hmem⟩ := hS.exists_mem (S.τ j)
  have hext : S.glue (S.τ j) u ∈ (closure (S.disc j))ᶜ := by
    have := hS.image_disc (S.τ j) ▸ mem_image_of_mem (S.glue (S.τ j)) hu
    rwa [hS.τ_τ] at this
  have hb : ((S.glue (S.τ j) u : ℂ) : OnePoint ℂ) ∈ (S.side j).boundary := by
    have := (hS.pulls (S.τ j)).mapsTo hmem
    rwa [onePointCongr_coe, hS.τ_τ] at this
  exact Skinning.image_eq_image_of_eqOn_frontier (hS.isOpen j) (hS.isPreconnected j)
    (hS.isPreconnected_exterior j) (fun u hu => heq u (hS.frontier_subset_side j u hu)) hext
    (heq _ hb)

/-- The gluing map carries the exterior of a disc onto the partner. -/
theorem IsValid.image_exterior (hS : S.IsValid) (j : J) :
    S.glue j '' (closure (S.disc j))ᶜ = S.disc (S.τ j) := by
  rw [image_compl_eq (S.glue j).bijective, (S.glue j).image_closure, hS.image_disc, closure_compl,
    compl_compl, hS.interior_closure]

/-- **A fixed point glues.**  If the maps `x ∘ glue ∘ z⁻¹` are conformal on the deformed discs,
then in the normalised coordinates every deformed disc is the exterior of its deformed partner,
and the gluing map has the identity as boundary values. -/
theorem IsValid.image_disc_eq_of_fixed (hS : S.IsValid) {x z : ∀ i, Deformation (S.frame i)}
    (hxz : ∀ i, x i ≈ z i)
    (hfix : ∀ j, ∀ xj : Deformation (S.side (S.τ j)), ∀ zj : Deformation (S.side j),
      Transported (S.chart (S.τ j)) (x (S.piece (S.τ j))) xj →
      Transported (S.chart j) (z (S.piece j)) zj →
      DifferentiableOn ℂ (fun w => xj.map (S.glue j (zj.map.symm w))) (zj.map '' S.disc j))
    {j : J} {zj : Deformation (S.side j)} {zt : Deformation (S.side (S.τ j))}
    (hzj : Transported (S.chart j) (z (S.piece j)) zj)
    (hzt : Transported (S.chart (S.τ j)) (z (S.piece (S.τ j))) zt) :
    zj.map '' S.disc j = (closure (zt.map '' S.disc (S.τ j)))ᶜ ∧
      ∀ u ∈ frontier (S.disc j), zt.map (S.glue j u) = zj.map u := by
  obtain ⟨xj, hxj⟩ := exists_transported (hS.carries (S.τ j)) (x (S.piece (S.τ j)))
  obtain ⟨x', hx'⟩ := exists_transported (hS.carries j) (x (S.piece j))
  have hej : x' ≈ zj := Transported.equiv (hS.carries j) (hxz _) hx' hzj
  have het : xj ≈ zt := Transported.equiv (hS.carries (S.τ j)) (hxz _) hxj hzt
  have hfr : ∀ u ∈ frontier (S.disc j), x'.map u = zj.map u := fun u hu => by
    simpa [onePointCongr_coe] using hej (hS.frontier_subset_side j u hu)
  have hfr' : ∀ u ∈ frontier (S.disc (S.τ j)), xj.map u = zt.map u := fun u hu => by
    simpa [onePointCongr_coe] using het (hS.frontier_subset_side _ u hu)
  set P := zj.map.symm.trans ((S.glue j).trans xj.map)
  set R := zt.map.symm.trans ((S.glue (S.τ j)).trans x'.map)
  set V := zj.map '' S.disc j
  have hvol := hS.volume_frontier_disc j
  -- the bounds
  obtain ⟨d₁, hd₁, hzq⟩ := zj.exists_bound
  obtain ⟨d₂, hd₂, hgq⟩ := (hS.pulls j).exists_bound
  obtain ⟨d₃, hd₃, hxq⟩ := xj.exists_bound
  obtain ⟨d₄, hd₄, htq⟩ := zt.exists_bound
  obtain ⟨d₅, hd₅, hgq'⟩ := (hS.pulls (S.τ j)).exists_bound
  obtain ⟨d₆, hd₆, hxq'⟩ := x'.exists_bound
  set d := d₁ + (d₂ + d₃) + (d₄ + (d₅ + d₆))
  have hd : 0 ≤ d := by positivity
  have hPq : IsNormalisedQC (Real.tanh d) P :=
    (isNormalisedQC_trans hd₁ (by positivity) (hzq.symm (tanh_nonneg hd₁) (Real.tanh_lt_one _))
      (isNormalisedQC_trans hd₂ hd₃ hgq hxq)).mono (tanh_mono (le_add_of_nonneg_right
        (by positivity)))
  have hRq : IsNormalisedQC (Real.tanh d) R.symm :=
    ((isNormalisedQC_trans hd₄ (by positivity) (htq.symm (tanh_nonneg hd₄) (Real.tanh_lt_one _))
      (isNormalisedQC_trans hd₅ hd₆ hgq' hxq')).mono (tanh_mono (le_add_of_nonneg_left
        (by positivity)))).symm (tanh_nonneg hd) (Real.tanh_lt_one _)
  -- the images and the boundary values
  have hRimg : R '' (zt.map '' S.disc (S.τ j)) = (closure V)ᶜ := by
    have h := hS.image_disc (S.τ j)
    rw [hS.τ_τ] at h
    rw [image_image, show (fun u => R (zt.map u)) = fun u => x'.map (S.glue (S.τ j) u) from
      funext fun u => by simp [R], ← image_image x'.map (S.glue (S.τ j)), h,
      image_compl_eq x'.map.bijective, x'.map.image_closure, hS.image_disc_congr j hej]
  have himg : P '' V = R.symm '' V := by
    have hP : P '' V = zt.map '' (closure (S.disc (S.τ j)))ᶜ := by
      rw [image_image, show (fun u => P (zj.map u)) = fun u => xj.map (S.glue j u) from
        funext fun u => by simp [P], ← image_image xj.map (S.glue j), hS.image_disc j,
        image_compl_eq xj.map.bijective, xj.map.image_closure,
        hS.image_disc_congr (S.τ j) het, ← zt.map.image_closure,
        image_compl_eq zt.map.bijective]
    have hR : R '' (zt.map '' (closure (S.disc (S.τ j)))ᶜ) = V := by
      rw [image_image, show (fun u => R (zt.map u)) = fun u => x'.map (S.glue (S.τ j) u) from
        funext fun u => by simp [R], ← image_image x'.map (S.glue (S.τ j)),
        hS.image_exterior (S.τ j), hS.τ_τ, hS.image_disc_congr j hej]
    rw [hP]
    conv_rhs => rw [← hR, image_image]
    simp
  have hbd : ∀ u ∈ frontier (S.disc j),
      P (zj.map u) = zt.map (S.glue j u) ∧ R (zt.map (S.glue j u)) = zj.map u := fun u hu =>
    ⟨by simp [P, hfr' _ (hS.glue_mem_frontier hu)], by simp [R, hS.glue_τ_glue hu, hfr u hu]⟩
  have heq : ∀ w ∈ frontier V, P w = R.symm w := by
    rw [← zj.map.image_frontier]
    rintro _ ⟨u, hu, rfl⟩
    rw [(hbd u hu).1, eq_comm, R.symm_apply_eq, (hbd u hu).2]
  -- conformality
  have hPV : DifferentiableOn ℂ P V :=
    (hfix j xj zj hxj hzj).congr fun w _ => by simp [P]
  have hQV : DifferentiableOn ℂ R.symm (closure V)ᶜ := by
    have h := hfix (S.τ j)
    rw [hS.τ_τ] at h
    have hR : DifferentiableOn ℂ R (zt.map '' S.disc (S.τ j)) :=
      (h x' zt hx' hzt).congr fun w _ => by simp [R]
    rw [← hRimg]
    rintro _ ⟨u, hu, rfl⟩
    have hW : IsOpen (zt.map '' S.disc (S.τ j)) := zt.map.isOpenMap _ (hS.isOpen _)
    refine (HasDerivAt.of_local_left_inverse R.symm.continuous.continuousAt ?_
      (StableMappingClass.Moduli.deriv_ne_zero_of_injOn hW hR R.injective.injOn hu)
      (Filter.Eventually.of_forall R.apply_symm_apply)).differentiableAt.differentiableWithinAt
    rw [R.symm_apply_apply]
    exact (hR.differentiableAt (hW.mem_nhds hu)).hasDerivAt
  have hnull : volume (frontier V) = 0 := by
    rw [← zj.map.image_frontier, zj.map.image_eq_preimage_symm]
    exact (hzq.quasiMeasurePreserving_symm (tanh_nonneg hd₁) (Real.tanh_lt_one _)).preimage_null hvol
  obtain ⟨h1, h2⟩ := eq_self_of_conformal_sides (tanh_nonneg hd) (Real.tanh_lt_one _) hPq hRq
    (zj.map.isOpenMap _ (hS.isOpen j)) heq himg hPV hQV hnull
  constructor
  · calc V = P '' V := by
          conv_lhs => rw [← image_id V]
          exact image_congr fun w hw => (h1 w hw).symm
      _ = _ := by
          rw [image_image, show (fun u => P (zj.map u)) = fun u => xj.map (S.glue j u) from
            funext fun u => by simp [P], ← image_image xj.map (S.glue j), hS.image_disc j,
            image_compl_eq xj.map.bijective, xj.map.image_closure,
            hS.image_disc_congr (S.τ j) het]
  · intro u hu
    have hw : zj.map u ∈ frontier V := zj.map.image_frontier _ ▸ mem_image_of_mem _ hu
    have hwV : zj.map u ∉ V := fun h => hw.2 (by
      rwa [(zj.map.isOpenMap _ (hS.isOpen j)).interior_eq])
    have := h2 _ hwV
    rw [R.symm_apply_eq] at this
    exact R.injective ((hbd u hu).2.trans this)

/-- An open nonempty plane set with nonempty exterior has three frontier points. -/
theorem exists_three_mem_frontier {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty)
    (hext : (closure U)ᶜ.Nonempty) :
    ∃ a b c, a ∈ frontier U ∧ b ∈ frontier U ∧ c ∈ frontier U ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  have hinf : (frontier U).Infinite := fun hfin => by
    have hconn : IsConnected (frontier U)ᶜ :=
      hfin.countable.isConnected_compl_of_one_lt_rank (by
        rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two)
    obtain ⟨a, ha⟩ := hne
    obtain ⟨b, hb⟩ := hext
    obtain ⟨c, -, hcU, hcE⟩ := hconn.isPreconnected U (closure U)ᶜ hU
      isClosed_closure.isOpen_compl (fun w hw => (em (w ∈ U)).imp_right fun h hc =>
        hw ⟨hc, by rwa [hU.interior_eq]⟩)
      ⟨a, fun h => h.2 (by rwa [hU.interior_eq]), ha⟩
      ⟨b, fun h => hb h.1, hb⟩
    exact hcE (subset_closure hcU)
  obtain ⟨s, hs, hcard⟩ := hinf.exists_subset_card_eq 3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
  exact ⟨a, b, c, hs (by simp), hs (by simp), hs (by simp), hab, hac, hbc⟩

end Setup

end Kleinian.Gluing
