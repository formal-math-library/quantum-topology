/-
Torsion-free groups of matrices over groups of Möbius transformations and their deformations.
-/
import Canon.Lemmas.GroupTheory.LinearResiduallyFinite
import Canon.Lemmas.Kleinian.Teichmueller.Segment
import Canon.Lemmas.MeasurableRiemannMapping.CoefficientLimit
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Lifts to matrices

A finitely generated subgroup of `PSL(2, ℂ)` with a torsion-free subgroup of finite index has, over
it, a torsion-free group of matrices of finite index, by residual finiteness.  Along a deformation
such a group is carried to matrices by a homomorphism: the multiples `t • μ` of the coefficient
give paths in `PSL(2, ℂ)`, whose lifts to `SL(2, ℂ)` multiply.

## Main results

* `Kleinian.Gluing.exists_torsionFree_le`: torsion-free subgroups of matrices of finite index.
* `Kleinian.Gluing.exists_hom_deformation`: the homomorphism along a deformation.
* `Kleinian.Gluing.exists_lift_deformation`: the same for a torsion-free group.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint unitInterval
open MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller

namespace Kleinian.Gluing

/-- Matrices with one class differ by at most a sign. -/
theorem eq_or_eq_neg_of_coe_eq {g h : SL(2, ℂ)}
    (e : (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = h) : g = h ∨ g = -h :=
  eq_or_eq_neg_of_moebiusAtInfinity_eq fun p => by
    rw [← sphereMoebius_mk, e, sphereMoebius_mk]

/-- The class map is a covering. -/
theorem isCoveringMap_coe :
    IsCoveringMap ((↑) : SL(2, ℂ) → Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  refine ((Subgroup.center SL(2, ℂ)).isQuotientCoveringMap ?_).isCoveringMap
  refine (((finite_singleton (-1 : SL(2, ℂ))).insert 1).subset fun g hg => ?_).isDiscrete
  exact eq_or_eq_neg_of_coe_eq ((QuotientGroup.eq_one_iff g).2 hg)

/-- **Torsion-free subgroups of finite index.**  A finitely generated group of matrices, the
torsion of a finite-index subgroup of which is central, has a torsion-free subgroup of finite
index. -/
theorem exists_torsionFree_le {Γ N : Subgroup SL(2, ℂ)} (hfg : Γ.FG) (hN : N.relIndex Γ ≠ 0)
    (htors : ∀ g ∈ N, IsOfFinOrder g → g = 1 ∨ g = -1) :
    ∃ K ≤ Γ ⊓ N, K.relIndex Γ ≠ 0 ∧ ∀ g ∈ K, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1 := by
  classical
  have : Group.FG Γ := (Group.fg_iff_subgroup_fg Γ).2 hfg
  have hne : (-1 : SL(2, ℂ)) ≠ 1 := fun h => by
    have := congrArg (fun A : SL(2, ℂ) => A 0 0) h
    norm_num at this
  obtain ⟨M, hM, hneg⟩ :
      ∃ M : Subgroup Γ, M.FiniteIndex ∧ ∀ g : Γ, (g : SL(2, ℂ)) = -1 → g ∉ M := by
    by_cases h : (-1 : SL(2, ℂ)) ∈ Γ
    · have hres := Group.residuallyFinite_of_injective_matrix
        ((Units.coeHom _).comp ((Matrix.SpecialLinearGroup.toGL).comp Γ.subtype))
        (Units.val_injective.comp
          ((Matrix.SpecialLinearGroup.toGL_injective).comp Γ.subtype_injective))
      obtain ⟨M, hM, hmem⟩ := Group.residuallyFinite_iff_exists_finiteIndex.1 hres ⟨-1, h⟩
        fun e => hne (congrArg Subtype.val e)
      exact ⟨M, hM, fun g hg => by rwa [show g = ⟨-1, h⟩ from Subtype.ext hg]⟩
    · exact ⟨⊤, inferInstance, fun g hg => (h (hg ▸ g.2)).elim⟩
  refine ⟨M.map Γ.subtype ⊓ N, inf_le_inf_right _ (Subgroup.map_subtype_le M),
    Subgroup.relIndex_inf_ne_zero ?_ hN, ?_⟩
  · rw [Subgroup.relIndex, Subgroup.subgroupOf,
      Subgroup.comap_map_eq_self_of_injective Γ.subtype_injective]
    exact hM.index_ne_zero
  · rintro _ ⟨⟨g, hg, rfl⟩, hgN⟩ m hm hgm
    exact (htors _ hgN (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, hgm⟩)).resolve_right
      fun h => hneg g h hg

/-- **Discreteness.**  A homomorphism from a discrete torsion-free group of matrices whose classes
are conjugate to those of the group by a homeomorphism has discrete image. -/
theorem discreteTopology_range_of_conjugates {F : ℂ ≃ₜ ℂ} {K : Subgroup SL(2, ℂ)}
    [DiscreteTopology K] (htf : ∀ g ∈ K, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1) {r : K →* SL(2, ℂ)}
    (hr : ∀ g : K, Conjugates F ((g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
      (r g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) : DiscreteTopology r.range := by
  have hconv : Tendsto (fun g : K =>
      ((g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) (comap r (𝓝 1)) (𝓝 1) := by
    have key : ∀ y, Tendsto (fun g : K => sphereMoebius ((g : SL(2, ℂ)) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) y) (comap r (𝓝 1)) (𝓝 y) := fun y => by
      have h := (F.onePointCongr.symm.continuous.tendsto _).comp
        (((OnePoint.continuous_sl_smul_left (F.onePointCongr y)).tendsto' 1
          (F.onePointCongr y) (moebiusAtInfinity_one _)).comp (tendsto_comap (f := r)))
      rw [F.onePointCongr.symm_apply_apply] at h
      refine h.congr fun g => ?_
      show F.onePointCongr.symm (moebiusAtInfinity (r g) (F.onePointCongr y)) = _
      rw [← sphereMoebius_mk, ← hr g,
        F.onePointCongr.symm_apply_apply]
    exact tendsto_one_of_three (key _) (key _) (key _)
  obtain ⟨U, hU, hU1⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set K))
  have hcl : IsClosed (K : Set SL(2, ℂ)) := Subgroup.isClosed_of_discrete
  have hW : IsOpen (U ∩ (fun g : SL(2, ℂ) => -1 * g) ⁻¹' (K : Set SL(2, ℂ))ᶜ) :=
    hU.inter (hcl.isOpen_compl.preimage (continuous_const_mul (-1 : SL(2, ℂ))))
  have h1 : (1 : SL(2, ℂ)) ∈ U ∩ (fun g : SL(2, ℂ) => -1 * g) ⁻¹' (K : Set SL(2, ℂ))ᶜ := by
    refine ⟨(hU1.symm ▸ mem_singleton 1 : (1 : K) ∈ Subtype.val ⁻¹' U),
      fun (h : -1 * (1 : SL(2, ℂ)) ∈ K) => ?_⟩
    rw [mul_one] at h
    have := congrArg (fun A : SL(2, ℂ) => A 0 0) (htf _ h 2 two_pos (by simp))
    norm_num at this
  obtain ⟨V, hV, hVW⟩ := mem_comap.1 (hconv
    ((QuotientGroup.isOpenMap_coe (N := Subgroup.center SL(2, ℂ))).image_mem_nhds
      (hW.mem_nhds h1)))
  obtain ⟨V', hV'V, hV'o, h1V'⟩ := mem_nhds_iff.1 hV
  refine discreteTopology_of_isOpen_singleton_one (isOpen_induced_iff.2 ⟨V', hV'o, ?_⟩)
  refine Subset.antisymm ?_ (by rintro _ rfl; exact h1V')
  rintro ⟨_, g, rfl⟩ hg
  obtain ⟨w, ⟨hwU, hwK⟩, hw⟩ := hVW (hV'V hg)
  rcases eq_or_eq_neg_of_coe_eq hw with rfl | rfl
  · have : g ∈ ({1} : Set K) := hU1 ▸ hwU
    exact Subtype.ext ((congrArg r (mem_singleton_iff.1 this)).trans (map_one r))
  · exact absurd g.2 (by simp at hwK)

variable {A : Frame}

/-- **Homomorphisms along deformations.**  A group of matrices over the group of a frame is
carried by each deformation to matrices by an injective homomorphism that keeps signs. -/
theorem exists_hom_deformation {K : Subgroup SL(2, ℂ)}
    (hK : ∀ g ∈ K, (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ A.group)
    (x : Teichmueller.Deformation A) :
    ∃ r : K →* SL(2, ℂ), Injective r ∧
      (∀ g : K, Conjugates x.map ((g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
        (r g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) ∧
      ∀ g g' : K, (g' : SL(2, ℂ)) = -g → r g' = -r g := by
  obtain ⟨d, hd, hx⟩ := x.exists_bound
  set k := Real.tanh d
  have h₀ : 0 ≤ k := tanh_nonneg hd
  have h₁ : k < 1 := Real.tanh_lt_one d
  obtain ⟨μ, p, hμ, hb, hp⟩ := hx.exists_coefficient
  have hinv : ∀ g : K, μ =ᵐ[volume] beltramiPullback g μ := fun g => by
    obtain ⟨b, hb'⟩ := x.exists_conjugates _ (hK g g.2)
    exact hb'.coefficient_invariant h₀ h₁ hμ hb x.map_zero x.map_one hp
  have hm : ∀ t : I, AEStronglyMeasurable (fun z => ((t : ℝ) : ℂ) * μ z) volume := fun t =>
    hμ.const_mul _
  have hbt : ∀ t : I, ∀ᵐ z, ‖((t : ℝ) : ℂ) * μ z‖ ≤ k := fun t => hb.mono fun z hz => by
    rw [norm_mul, norm_real, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans hz
  choose F q hF0 hF1 hq using fun t : I => exists_solution h₀ h₁ (hm t) (hbt t)
  have hconj : ∀ (t : I) (g : K), ∃ b, Conjugates (F t)
      ((g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) b := fun t g =>
    exists_conjugates_of_invariant h₀ h₁ (hm t) (hbt t) (hF0 t) (hF1 t) (hq t)
      ((hinv g).mono fun z hz => by
        simp only [beltramiPullback]
        rw [mul_assoc, hz, beltramiPullback])
  choose b hb' using hconj
  have hzero : F 0 = Homeomorph.refl ℂ := IsNormalisedQC.eq_refl
    ⟨hF0 0, hF1 0, _, q 0, hm 0, ae_of_all _ fun z => by simp, hq 0⟩
  have hone : F 1 = x.map := eq_of_coefficient h₀ h₁ hμ hb (hF0 1) (hF1 1)
    (hq 1) (ae_of_all _ fun z => by simp) x.map_zero x.map_one hp (ae_of_all _ fun _ => rfl)
  have hb0 : ∀ g : K, ((g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = b 0 g :=
    fun g => (hzero ▸ conjugates_refl _ : Conjugates (F 0) _ _).unique (hb' 0 g)
  have hmul : ∀ t g g', b t (g * g') = b t g * b t g' := fun t g g' => (hb' t (g * g')).unique
    fun y => by
      rw [Subgroup.coe_mul, QuotientGroup.mk_mul, map_mul, map_mul, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, hb' t g, hb' t g']
  have hcont : ∀ c : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ,
      Continuous fun y => sphereMoebius c y := fun c => by
    induction c using QuotientGroup.induction_on with | _ M => ?_
    simpa only [sphereMoebius_mk] using! (moebiusHomeomorph M).continuous
  have hpath : ∀ g : K, Continuous fun t => b t g := fun g => SeqContinuous.continuous
    fun u t hu => by
      have hlim : ∀ y, Tendsto (fun n => (F (u n)).onePointCongr y) atTop
          (𝓝 ((F t).onePointCongr y)) := fun y => by
        induction y using OnePoint.rec with
        | infty => exact tendsto_const_nhds
        | coe z =>
          refine (OnePoint.continuous_coe.tendsto _).comp (tendsto_of_coefficients_ae h₀ h₁
            (fun n => hm (u n)) (fun n => hbt (u n)) (ae_of_all _ fun w => ?_) (fun n => hF0 _)
            (fun n => hF1 _) (fun n => hq _) (hF0 t) (hF1 t) (hq t) z).1
          exact (((continuous_ofReal.comp continuous_subtype_val).tendsto t).comp hu).mul_const _
      have key : ∀ y, (∀ s, (F s).onePointCongr y = y) →
          Tendsto (fun n => sphereMoebius ((b t g)⁻¹ * b (u n) g) y) atTop (𝓝 y) := fun y hy => by
        have e : ∀ s, sphereMoebius (b s g) y =
            (F s).onePointCongr (sphereMoebius ((g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup
              (Fin 2) ℂ) y) := fun s => by rw [hb' s g, hy]
        have h := ((hcont (b t g)⁻¹).tendsto _).comp (hlim (sphereMoebius ((g : SL(2, ℂ)) :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) y))
        rw [← e t, map_inv, Equiv.Perm.coe_inv, Equiv.symm_apply_apply] at h
        simpa only [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.coe_inv, comp_def, ← e]
          using h
      have hone' := tendsto_one_of_three (key _ fun s => by rw [onePointCongr_coe, hF0])
        (key _ fun s => by rw [onePointCongr_coe, hF1]) (key _ fun s => rfl)
      simpa [comp_def] using hone'.const_mul (b t g)
  set L : K → C(I, SL(2, ℂ)) := fun g =>
    isCoveringMap_coe.liftPath ⟨fun t => b t g, hpath g⟩ g (hb0 g).symm
  have hL : ∀ g t, ((L g t : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = b t g :=
    fun g t => congrFun
      (isCoveringMap_coe.liftPath_lifts ⟨fun t => b t g, hpath g⟩ g (hb0 g).symm) t
  have hL0 : ∀ g, L g 0 = g := fun g => isCoveringMap_coe.liftPath_zero ..
  let r : K →* SL(2, ℂ) := MonoidHom.mk' (fun g => L g 1) fun g g' => by
    have h : (fun t => L g t * L g' t) = L (g * g') :=
      (isCoveringMap_coe.eq_liftPath_iff _).2 ⟨(L g).continuous.mul (L g').continuous,
        funext fun t => by
          simp only [comp_apply, QuotientGroup.mk_mul, hL]
          exact (hmul t g g').symm,
        by simp [hL0]⟩
    exact (congrFun h 1).symm
  have hr : ∀ g : K, Conjugates x.map
      ((g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (r g) := fun g => by
    rw [show ((r g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = b 1 g from hL g 1,
      ← hone]
    exact hb' 1 g
  have hneg : ∀ g g' : K, (g' : SL(2, ℂ)) = -g → r g' = -r g := fun g g' e => by
    have hbb : ∀ t, b t g' = b t g := fun t => (hb' t g').unique (by
      rw [e, coe_neg_eq]
      exact hb' t g)
    have h : (fun t => -L g t) = L g' :=
      (isCoveringMap_coe.eq_liftPath_iff _).2 ⟨by
          exact ((continuous_const (y := (-1 : SL(2, ℂ)))).mul (L g).continuous).congr
            fun t => by simp, funext fun t => by
        simp only [comp_apply, coe_neg_eq, hL]
        exact (hbb t).symm, by simp [hL0, e]⟩
    exact (congrFun h 1).symm
  refine ⟨r, (injective_iff_map_eq_one _).2 fun g hg => ?_, hr, hneg⟩
  have h1 : Conjugates x.map (1 : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) 1 := fun y => by
    simp
  have h2 := hr g
  rw [hg, QuotientGroup.mk_one] at h2
  rcases eq_or_eq_neg_of_coe_eq ((h2.symm.unique h1.symm).trans (QuotientGroup.mk_one _).symm)
    with h | h
  · exact Subtype.ext h
  · have := congrArg (fun M : SL(2, ℂ) => M 0 0)
      (hg.symm.trans ((hneg 1 g h).trans (congrArg (- ·) (map_one r))))
    norm_num at this

/-- **Lifts along deformations.**  A torsion-free group of matrices over the group of a frame is
carried by each deformation to a torsion-free group of matrices, a discrete one to a discrete
one. -/
theorem exists_lift_deformation {K : Subgroup SL(2, ℂ)}
    (hK : ∀ g ∈ K, (g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) ∈ A.group)
    (htf : ∀ g ∈ K, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1) (x : Teichmueller.Deformation A) :
    ∃ r : K →* SL(2, ℂ), Injective r ∧
      (∀ g : K, Conjugates x.map ((g : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)
        (r g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ)) ∧
      (∀ g ∈ r.range, ∀ m : ℕ, 0 < m → g ^ m = 1 → g = 1) ∧
      (DiscreteTopology K → DiscreteTopology r.range) := by
  obtain ⟨r, hinj, hr, -⟩ := exists_hom_deformation hK x
  refine ⟨r, hinj, hr, ?_, fun hdisc => discreteTopology_range_of_conjugates htf hr⟩
  · rintro _ ⟨g, rfl⟩ m hm' hgm
    rw [← map_pow, ← map_one r] at hgm
    rw [show g = 1 from
      Subtype.ext (htf g g.2 m hm' (by simpa using congrArg Subtype.val (hinj hgm))), map_one]
end Kleinian.Gluing
