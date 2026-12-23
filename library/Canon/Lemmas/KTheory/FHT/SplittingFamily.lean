/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.InvariantSubspaces
import Canon.Lemmas.KTheory.FHT.Splitting
import Canon.Lemmas.KTheory.Sections.InvariantLine
import Canon.Lemmas.Lie.CompactStrata.TorusRepresentation
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Continuous families of splittings

A strongly continuous representation of a torus has a common eigenvector, so after a shift every
splitting fixes a vector.  Near a point fixed by the torus it then extends to a continuous family
of splittings, and the weight between two continuous families is locally constant.

## Main results

* `KTheory.CompactOperatorBundle.TorusSplitting.exists_shift_fix`: some shift fixes a vector.
* `KTheory.CompactOperatorBundle.exists_family_of_splitting`: a splitting extends to a family.
* `KTheory.CompactOperatorBundle.eventually_shift_eq`: weights between families are locally
  constant.
-/

open Filter InnerProductSpace LieStrata Set
open scoped Topology

noncomputable section

namespace KTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Strongly continuous unitary operators at a continuous vector are continuous. -/
theorem continuous_unitary_apply {Z : Type*} [TopologicalSpace Z]
    {U : Z → unitary (H →L[ℂ] H)} (hU : ∀ v, Continuous fun z => (U z : H →L[ℂ] H) v)
    {x : Z → H} (hx : Continuous x) : Continuous fun z => (U z : H →L[ℂ] H) (x z) := by
  refine continuous_iff_continuousAt.2 fun z => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hb := (((hx.sub (continuous_const (y := x z))).norm).add
    (((hU (x z)).sub (continuous_const (y := (U z : H →L[ℂ] H) (x z)))).norm)).tendsto' z 0
      (by simp)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z' => ?_) hb
  rw [← sub_add_sub_cancel ((U z' : H →L[ℂ] H) (x z')) ((U z' : H →L[ℂ] H) (x z))]
  refine (norm_add_le _ _).trans_eq ?_
  rw [← map_sub, Unitary.norm_map]
  rfl

namespace CompactOperatorBundle

variable {ι G X P : Type*} [Fintype ι] [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}

/-- **Some shift of a splitting fixes a unit vector.** -/
theorem TorusSplitting.exists_shift_fix (S : τ.TorusSplitting a) :
    ∃ (ν : ι → ℤ) (e : H), ‖e‖ = 1 ∧ ∀ y, ((S.shift ν).rep y : H →L[ℂ] H) e = e := by
  let q : (ι → ℝ) → (ι → UnitAddCircle) := Pi.map fun _ => ((↑) : ℝ → UnitAddCircle)
  have hq : IsOpenQuotientMap q :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  have hrep : ∀ y y', q y = q y' → S.rep y = S.rep y' := fun y y' h => by
    have hm : ∀ i, ∃ k : ℤ, y' i = y i + k := fun i => by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1 (congrFun h i))
      exact ⟨k, by rw [zsmul_one] at hk; rw [hk, add_neg_cancel_left]⟩
    choose k hk using hm
    rw [show y' = y + fun i => (k i : ℝ) from funext hk, S.rep_add, S.rep_int, mul_one]
  let s : (ι → UnitAddCircle) → (ι → ℝ) := Function.surjInv hq.surjective
  have hs : ∀ y, S.rep (s (q y)) = S.rep y := fun y =>
    hrep _ _ (Function.surjInv_eq hq.surjective _)
  have h0 : S.rep 0 = 1 := by
    simpa [show (fun _ : ι => (0 : ℝ)) = 0 from rfl] using S.rep_int 0
  let W : Multiplicative (ι → UnitAddCircle) →* (H →L[ℂ] H) :=
    { toFun := fun θ => (S.rep (s θ.toAdd) : H →L[ℂ] H)
      map_one' := by
        rw [toAdd_one, show (0 : ι → UnitAddCircle) = q 0 from rfl, hs, h0]
        rfl
      map_mul' := fun θ θ' => by
        obtain ⟨y, hy⟩ := hq.surjective θ.toAdd
        obtain ⟨y', hy'⟩ := hq.surjective θ'.toAdd
        rw [toAdd_mul, ← hy, ← hy', show q y + q y' = q (y + y') from rfl, hs, hs, hs, S.rep_add]
        rfl }
  have hW : ∀ v, Continuous fun θ => W θ v := fun v =>
    hq.continuous_comp_iff.1 ((S.continuous_rep v).congr fun y =>
      show (S.rep y : H →L[ℂ] H) v = (S.rep (s (q y)) : H →L[ℂ] H) v by rw [hs])
  obtain ⟨f, hf⟩ := exists_norm_eq H zero_le_one
  obtain ⟨V, hV⟩ : ∃ V : FiniteInvariant W, V.1 ≠ ⊥ := by
    by_contra hno
    push Not at hno
    have h := topologicalClosure_iSup_finiteInvariant hW fun θ v => Unitary.norm_map _ v
    simp only [hno, iSup_bot] at h
    have hz : f ∈ ((⊥ : Submodule ℂ H).topologicalClosure : Submodule ℂ H) := by rw [h]; trivial
    rw [(Submodule.closed_of_finiteDimensional (⊥ : Submodule ℂ H)).submodule_topologicalClosure_eq,
      Submodule.mem_bot] at hz
    simp [hz] at hf
  let bV := Module.finBasis ℂ V.1
  let η : (ι → ℝ) → Matrix _ _ ℂ := fun y => LinearMap.toMatrix bV bV
    ((W (Multiplicative.ofAdd (q y)) : H →ₗ[ℂ] H).restrict fun v hv => V.2.2 _ v hv)
  have hcomm : ∀ y y', Commute (η y) (η y') := fun y y' => by
    show η y * η y' = η y' * η y
    rw [← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
    refine congrArg _ (LinearMap.ext fun v => Subtype.ext ?_)
    show W _ (W _ (v : H)) = W _ (W _ (v : H))
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← W.map_mul, ← W.map_mul, mul_comm]
  have : Nontrivial V.1 := Submodule.nontrivial_iff_ne_bot.2 hV
  obtain ⟨v, hv0, hv⟩ := exists_common_eigenvector Module.finrank_pos η hcomm
  set w : V.1 := bV.equivFun.symm v
  have hw0 : (w : H) ≠ 0 := fun h =>
    hv0 (bV.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext h))
  have hev : ∀ y, ∃ c : ℂ, (S.rep y : H →L[ℂ] H) (w : H) = c • (w : H) := fun y => by
    obtain ⟨c, hc⟩ := hv y
    refine ⟨c, ?_⟩
    have hr : bV.repr w = v := bV.equivFun.apply_symm_apply v
    have h := LinearMap.toMatrix_mulVec_repr bV bV
      ((W (Multiplicative.ofAdd (q y)) : H →ₗ[ℂ] H).restrict fun v hv => V.2.2 _ v hv) w
    rw [hr, hc, ← hr, ← Finsupp.coe_smul, ← map_smul] at h
    have h' := congrArg Subtype.val (bV.repr.injective (DFunLike.coe_injective h))
    exact ((congrArg (fun u : unitary (H →L[ℂ] H) => (u : H →L[ℂ] H) (w : H)) (hs y)).symm.trans
      h'.symm)
  obtain ⟨e, he, hev'⟩ : ∃ e : H, ‖e‖ = 1 ∧
      ∀ y, ∃ d : ℂ, (S.rep y : H →L[ℂ] H) e = d • e := by
    refine ⟨((‖(w : H)‖⁻¹ : ℝ) : ℂ) • (w : H), ?_, fun y => ?_⟩
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0)]
    · obtain ⟨d, hd⟩ := hev y
      exact ⟨d, by rw [map_smul, hd, smul_comm]⟩
  let c : (ι → ℝ) → ℂ := fun y => inner ℂ e ((S.rep y : H →L[ℂ] H) e)
  have hce : ∀ y, (S.rep y : H →L[ℂ] H) e = c y • e := fun y => by
    obtain ⟨d, hd⟩ := hev' y
    simp [c, hd, he]
  have hc1 : ∀ y, ‖c y‖ = 1 := fun y => by
    have h := congrArg norm (hce y)
    rwa [Unitary.norm_map, norm_smul, he, mul_one, eq_comm] at h
  let z : (ι → ℝ) → Circle := fun y => ⟨c y, mem_sphere_zero_iff_norm.2 (hc1 y)⟩
  have he0 : e ≠ 0 := fun h => by simp [h] at he
  obtain ⟨ν, hν, -⟩ := existsUnique_weightExp_eq (z := z)
    ((continuous_const.inner (S.continuous_rep e)).subtype_mk _)
    (fun y y' => Subtype.ext (smul_left_injective ℂ he0 (by
      show c (y + y') • e = (c y * c y') • e
      rw [← hce, S.rep_add, Submonoid.coe_mul, mul_apply_eq_comp, hce y', map_smul, hce, smul_smul,
        mul_comm])))
    (fun m => Subtype.ext (smul_left_injective ℂ he0 (by
      show c _ • e = (1 : ℂ) • e
      rw [← hce, S.rep_int]
      simp)))
  refine ⟨ν, e, he, fun y => ?_⟩
  have hone : weightExp (-ν) y * weightExp ν y = 1 := by
    rw [← weightExp_add_weight, neg_add_cancel, weightExp_zero]
  rw [TorusSplitting.shift_rep, Submonoid.coe_mul, mul_apply_eq_comp, hce, coe_weightUnitary,
    FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, smul_smul,
    show c y = (weightExp ν y : ℂ) from (congrArg Subtype.val (congrFun hν y)).symm,
    ← Circle.coe_mul, hone, Circle.coe_one, one_smul]

/-- A family of splittings is continuous when the frames and, at each vector, the operators
are. -/
structure IsContinuousFamily {W : Type*} [TopologicalSpace W] (S : W → τ.TorusSplitting a) :
    Prop where
  continuous_frame : Continuous fun w => (S w).frame
  continuous_rep : ∀ v, Continuous fun q : W × (ι → ℝ) => ((S q.1).rep q.2 : H →L[ℂ] H) v

omit [Fintype ι] in
/-- A continuous family pulled back along a continuous map is continuous. -/
theorem IsContinuousFamily.comp {W W' : Type*} [TopologicalSpace W] [TopologicalSpace W']
    {S : W → τ.TorusSplitting a} (hS : IsContinuousFamily S) {f : W' → W} (hf : Continuous f) :
    IsContinuousFamily fun w => S (f w) :=
  ⟨hS.continuous_frame.comp hf,
    fun v => (hS.continuous_rep v).comp ((hf.comp continuous_fst).prodMk continuous_snd)⟩

/-- A continuous family shifted by a weight is continuous. -/
theorem IsContinuousFamily.shift {W : Type*} [TopologicalSpace W] {S : W → τ.TorusSplitting a}
    (hS : IsContinuousFamily S) (μ : ι → ℤ) : IsContinuousFamily fun w => (S w).shift μ where
  continuous_frame := hS.continuous_frame
  continuous_rep v := by
    simp only [TorusSplitting.shift_rep, Submonoid.coe_mul, coe_weightUnitary, smul_mul_assoc,
      one_mul, FunLike.coe_smul, Pi.smul_apply]
    exact (continuous_subtype_val.comp ((continuous_weightExp (-μ)).comp continuous_snd)).smul
      (hS.continuous_rep v)

variable {W : Type*} [TopologicalSpace W]

/-- **Near a point fixed by the torus a splitting extends to a continuous family.** -/
theorem exists_family_of_splitting [IsTopologicalGroup G] (ha : Continuous a)
    (ha_add : ∀ y y', a (y + y') = a y * a y') (ha_int : ∀ m : ι → ℤ, a (fun i => (m i : ℝ)) = 1)
    {c : W → X} (hc : Continuous c) (hfix : ∀ w y, a y • c w = c w) {w₀ : W}
    (S₀ : τ.TorusSplitting a) (h₀ : S₀.point = c w₀) :
    ∃ N ∈ 𝓝 w₀, ∃ S : N → τ.TorusSplitting a, IsContinuousFamily S ∧
      (∀ w : N, (S w).point = c w) ∧ ∀ h : w₀ ∈ N, (S ⟨w₀, h⟩).toClass = S₀.toClass := by
  -- the torus as a compact group
  have ha0 : a 0 = 1 := by simpa [show (fun _ : ι => (0 : ℝ)) = 0 from rfl] using ha_int 0
  let aHom : Multiplicative (ι → ℝ) →* G :=
    { toFun := fun y => a y.toAdd, map_one' := ha0, map_mul' := fun y y' => ha_add _ _ }
  let K : Subgroup G := aHom.range
  have hKc : IsCompact (K : Set G) := by
    have hK : (K : Set G) = a '' Set.pi univ fun _ => Icc (0 : ℝ) 1 := by
      refine Subset.antisymm ?_ fun g hg => ?_
      · rintro _ ⟨y, rfl⟩
        refine ⟨fun i => Int.fract (y.toAdd i),
          fun i _ => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
        have h : a y.toAdd = a (fun i => Int.fract (y.toAdd i)) * a fun i => (⌊y.toAdd i⌋ : ℝ) := by
          rw [← ha_add]
          exact congrArg a (funext fun i => (Int.fract_add_floor _).symm)
        exact (h.trans (by rw [ha_int, mul_one])).symm
      · obtain ⟨y, -, rfl⟩ := hg
        exact ⟨Multiplicative.ofAdd y, rfl⟩
    rw [hK]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).image ha
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  let aK : (ι → ℝ) → K := fun y => ⟨a y, Multiplicative.ofAdd y, rfl⟩
  have haK : Continuous aK := ha.subtype_mk _
  -- a frame near the point
  obtain ⟨U, hU, hxU, φ, hφ₁, hφ₂⟩ := τ.exists_trivialization (c w₀)
  let N₀ : Set W := c ⁻¹' U
  let p : N₀ → τ.proj ⁻¹' U := fun w => φ.symm (⟨c w, w.2⟩, Frame.one)
  have hp : ∀ w : N₀, τ.proj (p w).1 = c w := fun w => by rw [← hφ₁, φ.apply_symm_apply]
  have hpc : Continuous p :=
    φ.symm.continuous.comp (((hc.comp continuous_subtype_val).subtype_mk _).prodMk continuous_const)
  have hKfix : ∀ (k : K) (w : N₀), (k : G) • c w = c w := fun k w => by
    obtain ⟨y, hy⟩ := k.2
    rw [← hy]
    exact hfix _ _
  have hkp : ∀ (k : K) (w : N₀), (k : G) • (p w).1 ∈ τ.proj ⁻¹' U := fun k w => by
    rw [mem_preimage, τ.proj_smul, hp, hKfix]
    exact w.2
  let Ψ : K → N₀ → Frame H := fun k w => (φ ⟨(k : G) • (p w).1, hkp k w⟩).2
  have hΨ : Continuous fun q : K × N₀ => Ψ q.1 q.2 :=
    continuous_snd.comp (φ.continuous.comp ((τ.continuous_smul.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp (hpc.comp continuous_snd)))).subtype_mk _))
  have hpφ : ∀ w, (φ (p w)).2 = Frame.one := fun w => by rw [φ.apply_symm_apply]
  have hΨe : ∀ k w (u : unitary (H →L[ℂ] H)),
      Frame.one.act u = Ψ k w ↔ (k : G) • (p w).1 = τ.act (p w).1 u := fun k w u => by
    have hm : τ.act (p w).1 u ∈ τ.proj ⁻¹' U := by
      rw [mem_preimage, τ.proj_act]
      exact (p w).2
    have h2 : (φ ⟨_, hm⟩).2 = Frame.one.act u := by rw [hφ₂ (p w) u hm, hpφ]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · refine congrArg Subtype.val (φ.injective (a₁ := ⟨_, hkp k w⟩) (a₂ := ⟨_, hm⟩)
        (Prod.ext (Subtype.ext ?_) (h.symm.trans h2.symm)))
      rw [hφ₁, hφ₁, τ.proj_smul, τ.proj_act, hp, hKfix]
    · rw [← h2]
      exact congrArg (fun r => (φ r).2) (Subtype.ext h.symm)
  have hmul : ∀ k k' w T, (Ψ (k * k') w).1 T = (Ψ k' w).1 ((Ψ k w).1 T) := fun k k' w T => by
    obtain ⟨u, hu⟩ := Frame.one.exists_act_eq (Ψ k w)
    obtain ⟨u', hu'⟩ := Frame.one.exists_act_eq (Ψ k' w)
    have h : Frame.one.act (u * u') = Ψ (k * k') w := (hΨe _ _ _).2 (by
      rw [Subgroup.coe_mul, mul_smul, (hΨe _ _ _).1 hu', τ.smul_act, (hΨe _ _ _).1 hu, τ.act_mul])
    rw [← hu, ← hu', ← h]
    simp only [Frame.act_apply, Frame.one_apply, Submonoid.coe_mul, star_mul, mul_assoc]
  -- the given splitting, shifted and moved to this frame
  let w₁ : N₀ := ⟨w₀, hxU⟩
  obtain ⟨ν, e, he, hfixe⟩ := S₀.exists_shift_fix
  obtain ⟨m, hm⟩ := τ.exists_act_eq S₀.frame (p w₁).1 (h₀.trans (hp w₁).symm)
  let S₁ := (S₀.shift ν).move m
  let v : H := star (m : H →L[ℂ] H) e
  have hv : ‖v‖ = 1 := by rw [← Unitary.norm_map m, apply_star_apply, he]
  have hS₁v : ∀ y, (S₁.rep y : H →L[ℂ] H) v = v := fun y => by
    rw [TorusSplitting.move_rep, Submonoid.coe_mul, Submonoid.coe_mul, mul_apply_eq_comp,
      mul_apply_eq_comp, apply_star_apply, hfixe, ← Unitary.star_eq_inv, Unitary.coe_star]
  have hS₁ : ∀ y, Frame.one.act (S₁.rep y) = Ψ (aK y) w₁ := fun y => (hΨe _ _ _).2 (by
    have h := S₁.smul_frame y
    rwa [show S₁.frame = (p w₁).1 from hm] at h)
  have hfix₁ : ∀ k, (Ψ k w₁).1 (rankOne ℂ v v) = rankOne ℂ v v := fun k => by
    obtain ⟨y, hy⟩ := k.2
    rw [show k = aK y.toAdd from Subtype.ext hy.symm, ← hS₁]
    ext x
    have hs : star (S₁.rep y.toAdd : H →L[ℂ] H) v = v := by
      conv_lhs => rw [← hS₁v y.toAdd]
      exact star_apply_apply _ v
    rw [Frame.act_apply, Frame.one_apply, star_mul_rankOne_mul_apply, hs, rankOne_apply,
      ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hs]
  obtain ⟨N, hN, R, hRc, hRact, hRmul, hRv⟩ := Frame.exists_continuousOn_lift hΨ hmul hv hfix₁
  have hRone : ∀ w ∈ N, R 1 w = 1 := fun w hw => by
    have h := hRmul w hw 1 1
    rw [mul_one] at h
    exact left_eq_mul.1 h
  -- the family
  let N' : Set W := Subtype.val '' N
  have hN' : N' ∈ 𝓝 w₀ :=
    (hU.preimage hc).isOpenMap_subtype_val.image_mem_nhds hN
  let l : N' → N₀ := fun w => ⟨w.1, by obtain ⟨u, -, hu⟩ := w.2; exact hu ▸ u.2⟩
  have hl : ∀ w, l w ∈ N := fun w => by
    obtain ⟨u, huN, hu⟩ := w.2
    rwa [show l w = u from Subtype.ext hu.symm]
  have hlc : Continuous l := continuous_subtype_val.subtype_mk _
  have haK_add : ∀ y y', aK (y + y') = aK y * aK y' := fun y y' => Subtype.ext (ha_add y y')
  have haK_int : ∀ m : ι → ℤ, aK (fun i => (m i : ℝ)) = 1 := fun m => Subtype.ext (ha_int m)
  have hjoint : ∀ x, Continuous fun q : N' × (ι → ℝ) =>
      (R (aK q.2) (l q.1) : H →L[ℂ] H) x := fun x =>
    (hRc x).comp_continuous (((haK.comp continuous_snd).prodMk (hlc.comp continuous_fst)))
      fun q => ⟨trivial, hl q.1⟩
  let S : N' → τ.TorusSplitting a := fun w =>
    { frame := (p (l w)).1
      rep := fun y => R (aK y) (l w)
      continuous_rep := fun x => (hjoint x).comp (continuous_const.prodMk continuous_id)
      rep_add := fun y y' => by rw [haK_add, hRmul _ (hl w)]
      rep_int := fun m => by rw [haK_int, hRone _ (hl w)]
      smul_frame := fun y => (hΨe (aK y) (l w) _).1 (hRact _ (hl w) _) }
  have hSc : IsContinuousFamily S :=
    ⟨continuous_subtype_val.comp (hpc.comp hlc), hjoint⟩
  refine ⟨N', hN', fun w => (S w).shift (-ν), hSc.shift _, fun w => hp (l w), fun h => ?_⟩
  have hS₁eq : S ⟨w₀, h⟩ = S₁ := TorusSplitting.ext' hm.symm (funext fun y => by
    refine Frame.eq_of_act_eq_of_fix Frame.one ?_ (w := v) (fun h => by simp [h] at hv)
      (hRv _) (hS₁v y)
    rw [hS₁]
    exact hRact w₁ (mem_of_mem_nhds hN) _)
  rw [← SplittingClass.shift_toClass, hS₁eq,
    show S₁.toClass = (S₀.shift ν).toClass from
      (TorusSplitting.toClass_eq_iff.2 ⟨m, rfl⟩).symm,
    ← SplittingClass.shift_toClass, SplittingClass.shift_shift, neg_add_cancel,
    SplittingClass.shift_zero]

/-- **The weight between two continuous families is locally constant.** -/
theorem eventually_shift_eq {S S' : W → τ.TorusSplitting a} (hS : IsContinuousFamily S)
    (hS' : IsContinuousFamily S') {μ : W → ι → ℤ}
    (hμ : ∀ w, ((S w).toClass).shift (μ w) = (S' w).toClass) (w₁ : W) :
    ∀ᶠ w in 𝓝 w₁, μ w = μ w₁ := by
  classical
  have hmv : ∀ w, ∃ v, S' w = ((S w).shift (μ w)).move v := fun w =>
    TorusSplitting.toClass_eq_iff.1 (by rw [← SplittingClass.shift_toClass, hμ])
  choose v hv using hmv
  obtain ⟨κ, e, he, hκ⟩ := (S' w₁).exists_shift_fix
  obtain ⟨U, hU, hxU, φ, -, hφ₂⟩ := τ.exists_trivialization (S w₁).point
  let O : Set W := (fun w => (S w).point) ⁻¹' U
  have hO : IsOpen O := hU.preimage (τ.continuous_proj.comp hS.continuous_frame)
  have hw₁ : w₁ ∈ O := hxU
  have hmem' : ∀ w : O, (S' w).frame ∈ τ.proj ⁻¹' U := fun w => by
    rw [hv, mem_preimage, TorusSplitting.move_frame, τ.proj_act]
    exact w.2
  let ψ : O → Frame H := fun w => (φ ⟨(S w).frame, w.2⟩).2
  let ψ' : O → Frame H := fun w => (φ ⟨(S' w).frame, hmem' w⟩).2
  have hψ' : ∀ w : O, ψ' w = (ψ w).act (v w) := fun w => by
    have hm : τ.act (S w).frame (v w) ∈ τ.proj ⁻¹' U := by
      rw [mem_preimage, τ.proj_act]
      exact w.2
    exact (congrArg (fun r => (φ r).2) (Subtype.ext
      (congrArg TorusSplitting.frame (hv w.1)))).trans (hφ₂ ⟨_, w.2⟩ _ hm)
  have hψc : Continuous ψ := continuous_snd.comp (φ.continuous.comp
    ((hS.continuous_frame.comp continuous_subtype_val).subtype_mk _))
  have hψ'c : Continuous ψ' := continuous_snd.comp (φ.continuous.comp
    ((hS'.continuous_frame.comp continuous_subtype_val).subtype_mk _))
  have hP := isCompactOperator_rankOne_apply e e
  let f : H := (v w₁ : H →L[ℂ] H) e
  let x : O → H := fun w => (ψ w).1 ((ψ' w).inverse (rankOne ℂ e e)) f
  have hxc : Continuous x := (ContinuousLinearMap.apply ℂ H f).continuous.comp
    (Frame.continuous_apply_comp hψc (Frame.continuous_inverse hψ'c hP)
      fun w => (ψ' w).isCompactOperator_inverse hP)
  have hx : ∀ w : O, x w =
      inner ℂ ((v w : H →L[ℂ] H) e) f • (v w : H →L[ℂ] H) e := fun w => by
    have h : star (v w : H →L[ℂ] H) * (ψ w).1 ((ψ' w).inverse (rankOne ℂ e e)) *
        (v w : H →L[ℂ] H) = rankOne ℂ e e := by
      rw [← Frame.act_apply, ← hψ', Frame.apply_inverse]
    have h' : (ψ w).1 ((ψ' w).inverse (rankOne ℂ e e)) =
        (v w : H →L[ℂ] H) * rankOne ℂ e e * star (v w : H →L[ℂ] H) := by
      refine Eq.trans ?_ (congrArg
        (fun T : H →L[ℂ] H => (v w : H →L[ℂ] H) * T * star (v w : H →L[ℂ] H)) h)
      simp only [mul_assoc, Unitary.mul_star_self_of_mem (v w).2, mul_one]
      rw [← mul_assoc (v w : H →L[ℂ] H), Unitary.mul_star_self_of_mem (v w).2, one_mul]
    show (ψ w).1 _ f = _
    rw [h', mul_apply_eq_comp, mul_apply_eq_comp, rankOne_apply, map_smul,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  -- the character of the weight, continuous in both variables
  let g : O × (ι → ℝ) → ℂ := fun q =>
    inner ℂ (x q.1) (((S q.1).rep q.2 : H →L[ℂ] H) (x q.1))
  let g' : O × (ι → ℝ) → ℂ := fun q => inner ℂ e (((S' q.1).rep q.2 : H →L[ℂ] H) e)
  let h : O × (ι → ℝ) → ℂ := fun q =>
    g q / ((‖x q.1‖ : ℂ) ^ 2 * g' q) * (weightExp (-μ w₁) q.2 : ℂ)
  have hgc : Continuous g := by
    have hval : Continuous fun q : O × (ι → ℝ) => ((q.1 : W), q.2) :=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact (hxc.comp continuous_fst).inner
      (continuous_unitary_apply (U := fun q : O × (ι → ℝ) => (S q.1).rep q.2)
        (fun z => (hS.continuous_rep z).comp hval) (hxc.comp continuous_fst))
  have hg'c : Continuous g' :=
    continuous_const.inner ((hS'.continuous_rep e).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hident : ∀ q : O × (ι → ℝ), x q.1 ≠ 0 → g' q ≠ 0 →
      h q = (weightExp (μ q.1 - μ w₁) q.2 : ℂ) := fun q hx0 hg0 => by
    set u := (v q.1 : H →L[ℂ] H)
    set b := inner ℂ (u e) f
    have hb : b ≠ 0 := fun h0 => hx0 (by rw [hx, show inner ℂ (u e) f = 0 from h0, zero_smul])
    have hg' : g' q = (weightExp (-μ q.1) q.2 : ℂ) *
        inner ℂ (u e) (((S q.1).rep q.2 : H →L[ℂ] H) (u e)) := by
      show inner ℂ e _ = _
      rw [hv q.1, TorusSplitting.move_rep, TorusSplitting.shift_rep, Submonoid.coe_mul,
        Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
        mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        coe_weightUnitary, FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self, inner_smul_right]
    have hg : g q = starRingEnd ℂ b * b *
        inner ℂ (u e) (((S q.1).rep q.2 : H →L[ℂ] H) (u e)) := by
      simp only [g, hx, map_smul, inner_smul_left, inner_smul_right]
      ring
    have hn : ((‖x q.1‖ : ℂ) ^ 2) = starRingEnd ℂ b * b := by
      rw [hx, norm_smul, Unitary.norm_map, he, mul_one, ← Complex.normSq_eq_conj_mul_self,
        Complex.normSq_eq_norm_sq]
      norm_cast
    have hw0 : inner ℂ (u e) (((S q.1).rep q.2 : H →L[ℂ] H) (u e)) ≠ 0 := fun h0 =>
      hg0 (by rw [hg', h0, mul_zero])
    have hbb : starRingEnd ℂ b * b ≠ 0 :=
      mul_ne_zero ((map_ne_zero _).2 hb) hb
    show g q / ((‖x q.1‖ : ℂ) ^ 2 * g' q) * (weightExp (-μ w₁) q.2 : ℂ) = _
    rw [hg, hn, hg', mul_div_mul_left _ _ hbb, mul_comm (weightExp (-μ q.1) q.2 : ℂ),
      ← div_div, div_self hw0, one_div, ← Circle.coe_inv, ← Circle.coe_mul]
    congr 1
    refine mul_left_cancel (a := weightExp (-μ q.1) q.2) ?_
    rw [← mul_assoc, mul_inv_cancel, one_mul, ← weightExp_add_weight]
    congr 1
    abel
  let o₁ : O := ⟨w₁, hw₁⟩
  have hx₁ : x o₁ ≠ 0 := fun h0 => by
    rw [hx, inner_self_eq_one_of_norm_eq_one (by rw [Unitary.norm_map, he]), one_smul] at h0
    have h1 : (v w₁ : H →L[ℂ] H) e = 0 := h0
    simpa [h1, he] using Unitary.norm_map (v w₁) e
  have hg₁ : ∀ y, g' (o₁, y) ≠ 0 := fun y h0 => by
    have hk := hκ y
    rw [TorusSplitting.shift_rep, Submonoid.coe_mul, mul_apply_eq_comp, coe_weightUnitary,
      FunLike.coe_smul, Pi.smul_apply, one_apply_eq_self] at hk
    have h1 := congrArg (inner ℂ e) hk
    rw [inner_smul_right, show inner ℂ e (((S' w₁).rep y : H →L[ℂ] H) e) = g' (o₁, y) from rfl,
      h0, mul_zero, inner_self_eq_one_of_norm_eq_one he] at h1
    exact zero_ne_one h1
  have hcont : ∀ y, ContinuousAt h (o₁, y) := fun y =>
    (hgc.continuousAt.div ((((Complex.continuous_ofReal.comp (hxc.comp continuous_fst).norm).pow
      2).mul hg'c).continuousAt) (mul_ne_zero (pow_ne_zero _ (by simpa using hx₁)) (hg₁ y))).mul
      (continuous_subtype_val.comp ((continuous_weightExp _).comp continuous_snd)).continuousAt
  have hone : ∀ y, h (o₁, y) = 1 := fun y => by
    rw [hident _ hx₁ (hg₁ y), sub_self, weightExp_zero, Circle.coe_one]
  have hev : ∀ j, ∀ᶠ w in 𝓝 o₁, ∀ t ∈ Icc (0 : ℝ) 1, ‖h (w, Pi.single j t) - 1‖ < 1 :=
    fun j => isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => by
      have hcj : ContinuousAt (fun q : O × ℝ => ‖h (q.1, Pi.single j q.2) - 1‖) (o₁, t) :=
        ((ContinuousAt.comp (f := fun q : O × ℝ => (q.1, (Pi.single j q.2 : ι → ℝ))) (x := (o₁, t))
          (hcont (Pi.single j t))
          (continuous_fst.prodMk ((continuous_single j).comp continuous_snd)).continuousAt).sub
            continuousAt_const).norm
      exact hcj.eventually_lt continuousAt_const (by simp [hone])
  have hall : ∀ᶠ w : O in 𝓝 o₁, μ w.1 = μ w₁ := by
    filter_upwards [eventually_all.2 hev] with w hw
    refine sub_eq_zero.1 (eq_zero_of_dist_weightExp_lt_one fun j t ht => ?_)
    have hlt := hw j t ht
    have hne : h (w, Pi.single j t) ≠ 0 := fun h0 => by
      rw [h0, zero_sub, norm_neg, norm_one] at hlt
      exact lt_irrefl _ hlt
    rwa [hident _ (fun h0 => hne (by simp [h, h0])) fun h0 => hne (by simp [h, h0])] at hlt
  rw [← hO.nhdsWithin_eq hw₁, ← map_nhds_subtype_val o₁]
  exact hall

end CompactOperatorBundle

end KTheory
