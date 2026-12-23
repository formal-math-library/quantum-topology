/-
The group of matrices of a reductive affine algebraic group is reductive.
-/
import Mathlib.Algebra.Lie.Engel
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Canon.RingTheory.HopfAlgebra.Radical
import Canon.Lemmas.Hopf.BorelTwoBaseChange
import Canon.Lemmas.Hopf.ReductivePoints.ExpParametrisation
import Canon.Lemmas.Hopf.ReductivePoints.Subgroup
import Canon.Lemmas.LinearAlgebraicGroup.MaximalTorus
import Canon.Lemmas.LinearAlgebraicGroup.ExpDensity

/-!
# Reductive affine algebraic groups as groups of matrices

Let `c` be a point matrix of a reductive affine complex algebraic group `Spec H`.  A space of
commuting nilpotent matrices in the Lie algebra of the group of matrices that the group
normalises gives a smooth connected normal unipotent subgroup scheme, so it is zero.  A closed
connected normal unipotent group of matrices has a nilpotent Lie algebra of nilpotent matrices,
whose centre is such a space; so the group of matrices is reductive.

## Main results

* `HopfPoint.IsPointMatrix.exists_pow_translate_sub_one_eq_zero`: a point with unipotent matrix
  is unipotent.
* `HopfPoint.IsPointMatrix.isReductive_pointGroup`: the group of matrices is reductive.
-/

open scoped Matrix.Norms.L2Operator Topology TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open WithConv

namespace HopfPoint.IsPointMatrix

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.Smooth ℂ H] {ι : Type*} [Fintype ι]
  [DecidableEq ι] {c : Matrix ι ι H}

/-- A point with unipotent matrix is unipotent: translation by it is locally unipotent. -/
theorem exists_pow_translate_sub_one_eq_zero (hc : IsPointMatrix c) (g : WithConv (H →ₐ[ℂ] ℂ))
    (hg : IsNilpotent ((hc.pointHom g : Matrix ι ι ℂ) - 1)) (x : H) :
    ∃ k : ℕ, (((translate g.ofConv).toLinearMap - 1) ^ k) x = 0 := by
  obtain ⟨N, hN⟩ := hg
  refine exists_pow_sub_one_eq_zero_of_adjoin (translate g.ofConv) hc.adjoin_eq_top ?_ x
  rintro _ ⟨⟨i, j⟩, rfl⟩
  let M : Matrix ι ι H := ((hc.pointHom g : Matrix ι ι ℂ) - 1).map (algebraMap ℂ H)
  have hT : ∀ f : WithConv (H →ₐ[ℂ] ℂ), ∀ y,
      f.ofConv (translate g.ofConv y) = (f * g).ofConv y := fun f y => by
    rw [← apply_reynolds_self f g y]
    refine congrArg f.ofConv ?_
    simp only [translate, RightComodule.reynolds_apply, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom]
    change _ = TensorProduct.rid ℂ H (g.ofConv.toLinearMap.lTensor H (Coalgebra.comul y))
    rw [Bialgebra.comulAlgHom_apply]
    induction Coalgebra.comul (R := ℂ) y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have hstep : ∀ k p q, (((translate g.ofConv).toLinearMap - 1) ^ k) (c p q) =
      (c * M ^ k) p q := by
    intro k
    induction k with
    | zero => intro p q; simp
    | succ k ih =>
      intro p q
      refine sub_eq_zero.1 (HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ)
        fun e => ?_)
      rw [map_sub, sub_eq_zero, pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply,
        map_sub, Module.End.one_apply]
      change e (translate g.ofConv ((c * M ^ k) p q)) - _ = _
      rw [show e = (toConv e).ofConv from rfl, hT]
      have hf : ∀ f : WithConv (H →ₐ[ℂ] ℂ), f.ofConv.mapMatrix M =
          (hc.pointHom g : Matrix ι ι ℂ) - 1 := fun f => by
        ext r s
        simp [M, -map_sub]
      have hfc : ∀ f : WithConv (H →ₐ[ℂ] ℂ), ∀ (L : Matrix ι ι H) (r s : ι),
          f.ofConv (L r s) = f.ofConv.mapMatrix L r s := fun f L r s => rfl
      have hcm : ∀ f : WithConv (H →ₐ[ℂ] ℂ), f.ofConv.mapMatrix c = hc.pointHom f :=
        fun f => rfl
      rw [hfc, hfc, hfc, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hf, hf, hcm, hcm,
        map_mul hc.pointHom, Units.val_mul, pow_succ', ← Matrix.sub_apply, mul_assoc, ← mul_sub,
        sub_mul _ _ (_ ^ k), one_mul]
  refine ⟨N, ?_⟩
  have hM : M ^ N = 0 := by
    change ((algebraMap ℂ H).mapMatrix _) ^ N = 0
    rw [← map_pow, hN, map_zero]
  rw [hstep, hM, mul_zero, Matrix.zero_apply]

/-- A space of commuting nilpotent matrices in the Lie algebra of the group of matrices of a
reductive group that the group normalises is zero. -/
theorem eq_bot_of_forall_conj (hc : IsPointMatrix c) (hH : HopfAlgebra.IsReductive ℂ H)
    {a : Submodule ℂ (Matrix ι ι ℂ)} (ha : ∀ X ∈ a, ∀ Y ∈ a, Commute X Y)
    (hn : ∀ X ∈ a, IsNilpotent X)
    (hle : a ≤ (LinearAlgebraicGroup.lieAlgebra hc.pointGroup).toSubmodule)
    (hst : ∀ g ∈ hc.pointGroup, ∀ X ∈ a,
      (g : Matrix ι ι ℂ) * X * ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) ∈ a) : a = ⊥ := by
  obtain ⟨d, ψ, hsurj, hU⟩ := hc.exists_expParametrisation a ha hn hle
  set U := LinearAlgebraicGroup.expSubgroup a ha
  have hnorm : ∀ g, ∀ u ∈ U, hc.pointHom g * u * (hc.pointHom g)⁻¹ ∈ U := by
    rintro g _ ⟨X, hX, rfl⟩
    exact ⟨_, hst _ (hc.pointHom_mem g) X hX, LinearAlgebraicGroup.expUnit_conj _ X⟩
  let J : Ideal H := RingHom.ker ψ
  have : J.IsHopfIdeal ℂ := hc.isHopfIdeal_ker hU
  have : Algebra.Smooth ℂ (MvPolynomial (Fin d) ℂ) := ⟨inferInstance, inferInstance⟩
  have eJ : (H ⧸ J) ≃ₐ[ℂ] MvPolynomial (Fin d) ℂ :=
    Ideal.quotientKerAlgEquivOfSurjective hsurj
  have : Algebra.Smooth ℂ (H ⧸ J) := Algebra.Smooth.of_equiv eJ.symm
  let K := AlgebraicClosure ℂ
  let eK : ℂ ≃ₐ[ℂ] K := AlgEquiv.ofBijective (Algebra.ofId ℂ K)
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let J' : Ideal (K ⊗[ℂ] H) :=
    J.map (Algebra.TensorProduct.includeRight : H →ₐ[ℂ] K ⊗[ℂ] H)
  have hmem : ∀ x ∈ J, (1 : K) ⊗ₜ[ℂ] x ∈ J' := fun x hx => Ideal.mem_map_of_mem _ hx
  have hres : ∀ (R : Type) [CommRing R] [Algebra K R] [Algebra ℂ R] [IsScalarTower ℂ K R],
      ∀ f g : WithConv (K ⊗[ℂ] H →ₐ[K] R), ∀ x : H, (f * g).ofConv (1 ⊗ₜ x) =
        (toConv ((f.ofConv.restrictScalars ℂ).comp Algebra.TensorProduct.includeRight) *
          toConv ((g.ofConv.restrictScalars ℂ).comp
            Algebra.TensorProduct.includeRight)).ofConv x := by
    intro R _ _ _ _ f g x
    rw [AlgHom.convMul_apply, AlgHom.convMul_apply, TensorProduct.comul_tmul,
      Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    induction Coalgebra.comul (R := ℂ) x using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp
    | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
  have hsmc : HopfAlgebra.IsSmoothConnectedNormal K J' :=
    { isHopfIdeal := isHopfIdeal_map_includeRight ℂ J K
      smooth := smooth_quotient_map_includeRight ℂ J K
      connected := by
        let e : ((K ⊗[ℂ] H) ⧸ J') ≃+* MvPolynomial (Fin d) ℂ :=
          (quotientBaseChangeEquiv ℂ J K).toRingEquiv.trans
            ((Algebra.TensorProduct.congr eK.symm eJ).trans
              (Algebra.TensorProduct.lid ℂ _)).toRingEquiv
        exact (PrimeSpectrum.homeomorphOfRingEquiv e).symm.surjective.connectedSpace
          (Homeomorph.continuous _)
      normal := fun R _ _ g h hh b hb => by
        let _ : Algebra ℂ R := ((algebraMap K R).comp (algebraMap ℂ K)).toAlgebra
        have : IsScalarTower ℂ K R := IsScalarTower.of_algebraMap_eq fun _ => rfl
        let res : WithConv (K ⊗[ℂ] H →ₐ[K] R) →* WithConv (H →ₐ[ℂ] R) :=
          { toFun := fun f =>
              toConv ((f.ofConv.restrictScalars ℂ).comp Algebra.TensorProduct.includeRight)
            map_one' := WithConv.ofConv_injective (AlgHom.ext fun x => by
              change algebraMap K R (Coalgebra.counit ((1 : K) ⊗ₜ[ℂ] x)) =
                algebraMap ℂ R (Coalgebra.counit x)
              rw [TensorProduct.counit_tmul, IsScalarTower.algebraMap_apply ℂ K R]
              simp [Algebra.smul_def])
            map_mul' := fun f f' => WithConv.ofConv_injective (AlgHom.ext (hres R f f')) }
        refine (Ideal.map_le_iff_le_comap.2 fun x hx => ?_ :
          J' ≤ RingHom.ker (g * h * g⁻¹).val.ofConv) hb
        change (res (g * h * g⁻¹).val).ofConv x = 0
        rw [← MonoidHom.coe_coe, ← Units.coe_map, map_mul, map_mul, map_inv]
        exact hc.conj_apply_eq_zero hU hsurj hnorm _ _
          (fun y hy => hh _ (hmem y hy)) hx }
  have hunip : ∀ f : K ⊗[ℂ] H →ₐ[K] K, (∀ b ∈ J', f b = 0) →
      HopfAlgebra.IsUnipotentPoint K f := by
    intro f hf
    let g : WithConv (H →ₐ[ℂ] ℂ) := toConv ((eK.symm.toAlgHom.comp
      (f.restrictScalars ℂ)).comp Algebra.TensorProduct.includeRight)
    obtain ⟨X, hX, hXg⟩ := (hU g).1 fun x hx => by simp [g, hf _ (hmem x hx)]
    have hg := hc.exists_pow_translate_sub_one_eq_zero g
      (by rw [← hXg]; exact LinearAlgebraicGroup.isNilpotent_expUnit_sub_one (hn X hX))
    have htr : ∀ x : H, HopfAlgebra.rightTranslation K f ((1 : K) ⊗ₜ[ℂ] x) =
        (1 : K) ⊗ₜ[ℂ] translate g.ofConv x := by
      intro x
      simp only [HopfAlgebra.rightTranslation, translate, AlgHom.comp_apply,
        AlgEquiv.coe_toAlgHom, Bialgebra.comulAlgHom_apply]
      rw [TensorProduct.comul_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      induction Coalgebra.comul (R := ℂ) x using TensorProduct.induction_on with
      | zero => simp
      | tmul p q =>
        have hq : f ((1 : K) ⊗ₜ[ℂ] q) = algebraMap ℂ K (g.ofConv q) := by
          change _ = eK (eK.symm (f (Algebra.TensorProduct.includeRight q)))
          simp
        simp [hq, Algebra.smul_def]
        rw [← Algebra.smul_def, ← mul_one ((algebraMap ℂ K) (g.ofConv q)), ← Algebra.smul_def,
          TensorProduct.smul_tmul, Algebra.smul_def]
      | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
    have hpow : ∀ (k : ℕ) (x : H), (((HopfAlgebra.rightTranslation K f).toLinearMap - 1) ^ k)
        ((1 : K) ⊗ₜ[ℂ] x) = (1 : K) ⊗ₜ[ℂ] (((translate g.ofConv).toLinearMap - 1) ^ k) x := by
      intro k
      induction k with
      | zero => intro x; rfl
      | succ k ih =>
        intro x
        rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
        simp [LinearMap.sub_apply, htr, TensorProduct.tmul_sub]
    refine exists_pow_sub_one_eq_zero_of_adjoin (HopfAlgebra.rightTranslation K f)
      (s := Set.range fun x : H => (1 : K) ⊗ₜ[ℂ] x) ?_ ?_
    · refine eq_top_iff.2 fun b hb => ?_
      clear hb
      induction b using TensorProduct.induction_on with
      | zero => exact zero_mem _
      | tmul r x =>
        rw [show r ⊗ₜ[ℂ] x = r • ((1 : K) ⊗ₜ[ℂ] x) by simp [TensorProduct.smul_tmul']]
        exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self x)) _
      | add p q hp hq => exact add_mem hp hq
    · rintro _ ⟨x, rfl⟩
      obtain ⟨k, hk⟩ := hg x
      exact ⟨k, by rw [hpow, hk, TensorProduct.tmul_zero]⟩
  have hker := hH.2.2 ⟨hsmc, hunip⟩
  refine (Submodule.eq_bot_iff a).2 fun X hX => ?_
  have h1 : ∀ z : ℂ, NormedSpace.exp (z • X) = 1 := fun z => by
    obtain ⟨g, hg⟩ := LinearAlgebraicGroup.expUnit_mem_of_mem_lieAlgebra hc.isClosed_pointGroup
      (hle (a.smul_mem z hX))
    have hgU := (hU g).2 (hg ▸ ⟨_, a.smul_mem z hX, rfl⟩)
    have hg1 : g = 1 := WithConv.ofConv_injective (AlgHom.ext fun x => by
      have hx : (1 : K) ⊗ₜ[ℂ] (x - algebraMap ℂ H (Coalgebra.counit x)) ∈ J' := hker (by
        rw [RingHom.mem_ker, HopfPoint.counit_one_tmul, map_sub, Bialgebra.counit_algebraMap,
          sub_self, map_zero])
      rw [← baseChangeMk_eq_zero_iff, baseChangeMk_tmul] at hx
      have hx' : Ideal.Quotient.mk J (x - algebraMap ℂ H (Coalgebra.counit x)) = 0 :=
        Algebra.TensorProduct.includeRight_injective (algebraMap ℂ K).injective
          (hx.trans (map_zero _).symm)
      have h := hgU _ (RingHom.mem_ker.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx'))
      rw [map_sub, sub_eq_zero] at h
      rw [h, AlgHom.commutes]
      rfl)
    rw [← LinearAlgebraicGroup.val_expUnit, ← hg, hg1, map_one, Units.val_one]
  have h2 := hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)
  simp only [h1, one_mul] at h2
  exact h2.unique (hasDerivAt_const _ _)

/-- **The group of matrices of a reductive group is reductive.** -/
theorem isReductive_pointGroup (hc : IsPointMatrix c) (hH : HopfAlgebra.IsReductive ℂ H) :
    LinearAlgebraicGroup.IsReductive hc.pointGroup := by
  refine ⟨hc.isClosed_pointGroup, fun N hNle hNn hNc hNconn hNu => ?_⟩
  -- the Lie algebra of `N` consists of nilpotent matrices
  have hnil : ∀ X ∈ LinearAlgebraicGroup.lieAlgebra N, IsNilpotent X := by
    intro X hX
    refine ⟨Fintype.card ι, ?_⟩
    have hlim : Filter.Tendsto
        (fun z : ℂ => (z⁻¹ • (NormedSpace.exp (z • X) - 1)) ^ Fintype.card ι)
        (𝓝[≠] 0) (𝓝 (X ^ Fintype.card ι)) := by
      have h := (hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)).tendsto_slope
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h
      exact (continuous_pow _).continuousAt.tendsto.comp (by
        simpa [slope_fun_def, sub_zero, zero_smul, NormedSpace.exp_zero] using h)
    have h0 : ∀ z : ℂ, (z⁻¹ • (NormedSpace.exp (z • X) - 1)) ^ Fintype.card ι = 0 := by
      intro z
      have hu := hNu _ (LinearAlgebraicGroup.expUnit_mem_of_mem_lieAlgebra hNc
        ((LinearAlgebraicGroup.lieAlgebra N).smul_mem z hX))
      rw [LinearAlgebraicGroup.val_expUnit] at hu
      have hcp : (NormedSpace.exp (z • X) - 1).charpoly = Polynomial.X ^ Fintype.card ι :=
        sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hu).eq_zero
      have h0 := Matrix.aeval_self_charpoly (NormedSpace.exp (z • X) - 1)
      rw [hcp, map_pow, Polynomial.aeval_X] at h0
      rw [smul_pow, h0, smul_zero]
    simp only [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- so it is zero, as its centre is
  have hzero : ∀ X ∈ LinearAlgebraicGroup.lieAlgebra N, X = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨X, hX, hX0⟩ := hne
    have : LieRing.IsNilpotent (LinearAlgebraicGroup.lieAlgebra N) := by
      rw [LieAlgebra.isNilpotent_iff_forall (R := ℂ)]
      exact fun Y => LieSubalgebra.isNilpotent_ad_of_isNilpotent_ad _
        (LieAlgebra.ad_nilpotent_of_nilpotent (R := ℂ) (hnil Y Y.2))
    have : Nontrivial (LinearAlgebraicGroup.lieAlgebra N) :=
      ⟨⟨⟨X, hX⟩, 0, fun h => hX0 (congrArg Subtype.val h)⟩⟩
    have := LieAlgebra.non_trivial_center_of_isNilpotent
      (R := ℂ) (L := LinearAlgebraicGroup.lieAlgebra N)
    let a : Submodule ℂ (Matrix ι ι ℂ) :=
      Submodule.map (LinearAlgebraicGroup.lieAlgebra N).toSubmodule.subtype
        (LieAlgebra.center ℂ (LinearAlgebraicGroup.lieAlgebra N)).toSubmodule
    have hcomm : ∀ Z ∈ a, Z ∈ LinearAlgebraicGroup.lieAlgebra N ∧
        ∀ Y ∈ LinearAlgebraicGroup.lieAlgebra N, Commute Z Y := by
      rintro _ ⟨Z, hZ, rfl⟩
      refine ⟨Z.2, fun Y hY => ?_⟩
      have h := congrArg Subtype.val
        ((LieModule.mem_maxTrivSubmodule ℂ _ _ _).1 hZ ⟨Y, hY⟩)
      rw [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero, sub_eq_zero] at h
      exact h.symm
    have hbot : a = ⊥ := hc.eq_bot_of_forall_conj hH
      (fun Z hZ Y hY => (hcomm Z hZ).2 Y (hcomm Y hY).1) (fun Z hZ => hnil Z (hcomm Z hZ).1)
      (fun Z hZ => LinearAlgebraicGroup.lieAlgebra_le_lieAlgebra hNle (hcomm Z hZ).1)
      (fun g hg Z hZ => by
        have hconj : ∀ g ∈ hc.pointGroup, ∀ Y ∈ LinearAlgebraicGroup.lieAlgebra N,
            (g : Matrix ι ι ℂ) * Y * ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) ∈
              LinearAlgebraicGroup.lieAlgebra N := fun g hg Y hY => by
          refine LinearAlgebraicGroup.mem_lieAlgebra_of_forall_expUnit_mem fun t => ?_
          rw [← Complex.coe_smul, ← smul_mul_assoc, ← mul_smul_comm,
            LinearAlgebraicGroup.expUnit_conj]
          exact hNn g hg _ (LinearAlgebraicGroup.expUnit_mem_of_mem_lieAlgebra hNc
            ((LinearAlgebraicGroup.lieAlgebra N).smul_mem _ hY))
        refine ⟨⟨_, hconj g hg Z (hcomm Z hZ).1⟩,
          (LieModule.mem_maxTrivSubmodule ℂ _ _ _).2 fun Y => Subtype.ext ?_, rfl⟩
        have hY := hconj g⁻¹ (inv_mem hg) Y Y.2
        rw [inv_inv] at hY
        have e := ((hcomm Z hZ).2 _ hY).eq
        rw [LieSubalgebra.coe_bracket, Ring.lie_def, ZeroMemClass.coe_zero, sub_eq_zero]
        have e' := congrArg
          (fun W => (g : Matrix ι ι ℂ) * W * ((g⁻¹ : GL ι ℂ) : Matrix ι ι ℂ)) e
        simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] at e' ⊢
        exact e'.symm)
    obtain ⟨⟨Z, hZ⟩, hZ0⟩ :=
      exists_ne (0 : LieAlgebra.center ℂ (LinearAlgebraicGroup.lieAlgebra N))
    refine hZ0 (Subtype.ext (Subtype.ext ?_))
    exact (Submodule.eq_bot_iff a).1 hbot _ ⟨Z, hZ, rfl⟩
  -- so `N` is trivial
  refine (Subgroup.eq_bot_iff_forall N).2 fun u hu => Units.ext (Matrix.ext fun i j => ?_)
  refine sub_eq_zero.1 (LinearAlgebraicGroup.eq_zero_of_forall_mem_closure_exp hNc hNconn
    (f := fun g : GL ι ℂ => (g : Matrix ι ι ℂ) i j - ((1 : GL ι ℂ) : Matrix ι ι ℂ) i j)
    (Subalgebra.sub_mem _ (LinearAlgebraicGroup.entry_mem_regularFunctions ℂ i j)
      (LinearAlgebraicGroup.const_mem_regularFunctions ℂ _)) (fun g hg => ?_) hu)
  have h1 : g = 1 := by
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨X, hX, rfl⟩ := hx
      rw [hzero X hX, LinearAlgebraicGroup.expUnit_zero]
    | one => rfl
    | mul x y _ _ hx hy => rw [hx, hy, mul_one]
    | inv x _ hx => rw [hx, inv_one]
  rw [h1, sub_self]

end HopfPoint.IsPointMatrix

end
