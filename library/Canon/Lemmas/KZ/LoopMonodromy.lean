/-
The monodromy of the Knizhnik–Zamolodchikov equations along every loop of sets of points.
-/
import Canon.Lemmas.Agreement.Braid.HalfTwistExistence
import Canon.Lemmas.Agreement.Braid.Reversal
import Canon.Lemmas.SharedLemmasB.FormalMonodromy
import Canon.Lemmas.KZ.PathSeries

/-!
# The monodromy along every loop

The monodromy representation of the Knizhnik–Zamolodchikov equations is defined by the half-turns
of neighbouring points.  The braid group is the fundamental group of the space of sets of `n` points
of the plane, the generators being the half twists, and here it is shown that the representation is
the parallel transport along every smooth loop of this space, for a complex parameter and for formal
`ℏ`.

## Main results

* `KZ.exists_transportHom`: the transport as a representation of the fundamental group.
* `KZ.isFormalMonodromyRep_iff_loop`, `KZ.isMonodromyRep_iff_loop`: the monodromy along every loop.
* `KZ.exists_mulEquiv_fundamentalGroup`: the braid group as the fundamental group.
-/

open UnorderedConfigurationSpace MulOpposite
open scoped TensorProduct unitInterval ContDiff

noncomputable section

namespace KZ

variable {n : ℕ} {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

/-- The class of the loop of sets of points made by a motion of the points `1, …, n` that ends in a
permutation of them. -/
def loopClass {g : Equiv.Perm (Fin n)}
    (γ : Path (Braid.orderedBase n) (permute g (Braid.orderedBase n))) :
    FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (Braid.planeBase n) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((γ.map continuous_mk).cast rfl (mk_permute g _).symm))

/-- The transport along such a motion, read at the beginning through the permutation of the tensor
factors. -/
def loopSeries (t : 𝔤 ⊗[ℂ] 𝔤) {g : Equiv.Perm (Fin n)}
    (γ : Path (Braid.orderedBase n) (permute g (Braid.orderedBase n))) :
    PowerSeries (Module.End ℂ (⨂[ℂ]^n V)) :=
  PowerSeries.C (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) g).toLinearMap * pathSeries V t γ

section Transport

variable {V} {t : 𝔤 ⊗[ℂ] 𝔤} (ht : LieAlgebra.IsSymmInvariantTensor ℂ t)
include ht

/-- Motions with the same class have the same transport. -/
theorem loopSeries_eq {g h : Equiv.Perm (Fin n)}
    {γ : Path (Braid.orderedBase n) (permute g (Braid.orderedBase n))}
    {δ : Path (Braid.orderedBase n) (permute h (Braid.orderedBase n))}
    (hc : loopClass γ = loopClass δ) : loopSeries V t γ = loopSeries V t δ := by
  obtain ⟨φ, hφ, -⟩ := exists_monodromy_hom (Braid.orderedBase n)
  have h1 := hφ ((γ.map continuous_mk).cast rfl (mk_permute g _).symm) γ.toContinuousMap γ.source
    fun _ => rfl
  have h2 := hφ ((δ.map continuous_mk).cast rfl (mk_permute h _).symm) δ.toContinuousMap δ.source
    fun _ => rfl
  obtain rfl : g = h := permute_left_injective (Braid.orderedBase n) (γ.target.symm.trans (h1.trans
    ((congrArg (fun c => permute (φ c) _) hc).trans (h2.symm.trans δ.target))))
  have hp : γ.Homotopic δ :=
    (isCoveringMap_mk.homotopicRel_iff_comp ⟨0, .inl rfl, γ.source.trans δ.source.symm⟩).2
      (Path.Homotopic.Quotient.exact hc)
  rw [loopSeries, loopSeries, pathSeries_congr ht hp]

omit ht in
/-- Every loop of sets of points is made by a motion of the points. -/
theorem exists_loopClass_eq
    (c : FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (Braid.planeBase n)) :
    ∃ (g : Equiv.Perm (Fin n))
      (γ : Path (Braid.orderedBase n) (permute g (Braid.orderedBase n))), loopClass γ = c := by
  induction c using Path.Homotopic.Quotient.ind with
  | mk δ =>
  have cov := isCoveringMap_mk (ι := Fin n) (M := ℂ)
  let Γ := cov.liftPath δ.toContinuousMap (Braid.orderedBase n) δ.source
  have hl : ∀ s, mk (Γ s) = δ s := congrFun (cov.liftPath_lifts δ.toContinuousMap _ δ.source)
  obtain ⟨g, hg⟩ := mk_eq_mk_iff.1 (show mk (Braid.orderedBase n) = mk (Γ 1) from
    (δ.target.symm.trans (hl 1).symm))
  exact ⟨g, ⟨Γ, cov.liftPath_zero _ _ _, Subtype.ext hg⟩,
    congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hl))⟩

/-- A motion after another one. -/
theorem exists_loopClass_mul {g h : Equiv.Perm (Fin n)}
    (γ : Path (Braid.orderedBase n) (permute g (Braid.orderedBase n)))
    (δ : Path (Braid.orderedBase n) (permute h (Braid.orderedBase n))) :
    ∃ ε : Path (Braid.orderedBase n) (permute (g * h) (Braid.orderedBase n)),
      loopClass ε = loopClass γ * loopClass δ ∧
        loopSeries V t ε = loopSeries V t γ * loopSeries V t δ := by
  have hp : permute (g * h) (Braid.orderedBase n) = permute h (permute g (Braid.orderedBase n)) :=
    rfl
  refine ⟨(δ.trans (γ.map (continuous_permute h))).cast rfl hp, ?_, ?_⟩
  · refine congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (Path.ext (funext fun t => ((Path.trans_apply _ _ t).trans
        (.trans ?_ (congrArg mk (Path.trans_apply δ (γ.map (continuous_permute h)) t)).symm)).symm))
    split_ifs
    · rfl
    · exact (mk_permute h _).symm
  · have hr : (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) (g * h)).toLinearMap =
        (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) g).toLinearMap *
          (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) h).toLinearMap :=
      PiTensorProduct.ext (MultilinearMap.ext fun f => by
        simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, LinearEquiv.coe_coe,
          PiTensorProduct.reindex_tprod]
        rfl)
    have hs : pathSeries V t ((δ.trans (γ.map (continuous_permute h))).cast rfl hp) =
        pathSeries V t (γ.map (continuous_permute h)) * pathSeries V t δ := pathSeries_trans ht _ _
    rw [loopSeries, loopSeries, loopSeries, hs, hr, map_mul, mul_assoc,
      ← mul_assoc (PowerSeries.C _) (pathSeries V t _), pathSeries_map_permute ht, mul_assoc,
      mul_assoc]

/-- **The transport is a representation** of the fundamental group of the space of sets of
points. -/
theorem exists_transportHom :
    ∃ τ : FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (Braid.planeBase n) →*
        (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ,
      ∀ (g : Equiv.Perm (Fin n))
        (γ : Path (Braid.orderedBase n) (permute g (Braid.orderedBase n))),
        (τ (loopClass γ)).val = loopSeries V t γ := by
  choose g γ hγ using fun c => exists_loopClass_eq (n := n) c
  have hone : loopSeries V t (γ 1) = 1 := by
    let ε : Path (Braid.orderedBase n) (permute 1 (Braid.orderedBase n)) :=
      Path.refl (Braid.orderedBase n)
    have hε : loopSeries V t ε = 1 := by
      have h1 : (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) 1).toLinearMap = 1 :=
        congrArg (fun e : (⨂[ℂ]^n V) ≃ₗ[ℂ] ⨂[ℂ]^n V => e.toLinearMap)
          PiTensorProduct.reindex_refl
      have h2 : pathSeries V t ε = 1 := PowerSeries.ext fun m => by
        rw [pathSeries, PowerSeries.coeff_mk, show pathTransport (opLeg V t) ε = 1 from
          pathTransport_refl (isAlgFlat_opLeg ht) _]
        simp only [PowerSeries.coeff_one, apply_ite unop, unop_one, unop_zero]
      rw [loopSeries, h1, h2, map_one, one_mul]
    exact (loopSeries_eq ht ((hγ 1).trans (show 1 = loopClass ε from rfl))).trans hε
  let f : FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (Braid.planeBase n) →*
      PowerSeries (Module.End ℂ (⨂[ℂ]^n V)) :=
    { toFun := fun c => loopSeries V t (γ c)
      map_one' := hone
      map_mul' := fun c d => by
        obtain ⟨ε, h1, h2⟩ := exists_loopClass_mul (V := V) ht (γ c) (γ d)
        rw [← h2]
        exact loopSeries_eq ht ((hγ _).trans (h1.trans (by rw [hγ, hγ])).symm) }
  exact ⟨f.toHomUnits, fun g' γ' => loopSeries_eq ht (hγ _)⟩

end Transport

/-- The smooth motion `γ` of `n` distinct points starts at the points `1, …, n`, permutes them by
`g` and makes the loop `δ` of sets of points. -/
structure IsLoopMotion (δ : Path (Braid.planeBase n) (Braid.planeBase n)) (g : Equiv.Perm (Fin n))
    (γ : ℝ → Fin n → ℂ) : Prop where
  contDiff (a : Fin n) : ContDiff ℝ 2 fun s => γ s a
  injective (s : ℝ) : Function.Injective (γ s)
  zero : γ 0 = (Braid.orderedBase n).1
  one : γ 1 = (Braid.orderedBase n).1 ∘ g
  loop (s : I) : δ s = mk ⟨γ s, injective s⟩

/-- A smooth motion as a path of configurations. -/
theorem IsLoopMotion.exists_path {δ : Path (Braid.planeBase n) (Braid.planeBase n)}
    {g : Equiv.Perm (Fin n)} {γ : ℝ → Fin n → ℂ} (h : IsLoopMotion δ g γ) :
    ∃ ε : Path (Braid.orderedBase n) (permute g (Braid.orderedBase n)),
      loopClass ε = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) ∧
        ∀ s : I, (ε s).1 = γ s := by
  have hc : Continuous γ := continuous_pi fun a => (h.contDiff a).continuous
  exact ⟨⟨⟨fun s => ⟨γ s, h.injective s⟩, by fun_prop⟩, Subtype.ext h.zero, Subtype.ext h.one⟩,
    congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (Path.ext (funext fun s => (h.loop s).symm)), fun s => rfl⟩

/-- The half twist of two neighbouring points is a smooth motion. -/
theorem isLoopMotion_halfTwist (i : Fin (n - 1)) :
    IsLoopMotion (Braid.halfTwistLoop i) (Braid.BraidGroup.adjSwap n i)
      fun s => Braid.halfTwistPoints i s where
  contDiff a := by
    have he : ContDiff ℝ 2 fun s : ℝ => Complex.exp (Real.pi * s * Complex.I) :=
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp
    simp only [Braid.halfTwistPoints]
    split_ifs
    · exact contDiff_const.sub (contDiff_const.mul he)
    · exact contDiff_const.add (contDiff_const.mul he)
    · exact contDiff_const
  injective s := Braid.halfTwistPoints_injective i s
  zero := congrArg Subtype.val (Published3.BraidIntegral.turnPath i).source
  one := congrArg Subtype.val (Published3.BraidIntegral.turnPath i).target
  loop s := rfl

section Representation

variable {V} {t : 𝔤 ⊗[ℂ] 𝔤}

/-- The equations are unchanged when all points are moved by the same number. -/
theorem pathOperator_halfTwist (i : Fin (n - 1)) :
    pathOperator V t (fun s => Braid.halfTwistPoints i s) = pathOperator V t (halfTurn i) := by
  have h (s : ℝ) (k : Fin n) : Braid.halfTwistPoints i s k = halfTurn i s k + 1 := by
    rw [Braid.halfTwistPoints, halfTurn, mul_right_comm, Braid.slot, Braid.slot]
    split_ifs <;> ring
  funext s
  simp only [pathOperator, pathCoeff, h, deriv_add_const, add_sub_add_right_eq_sub]

variable [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- The formal horizontal sections along the half twists. -/
theorem isFormalHorizontal_halfTwist_iff {i : Fin (n - 1)} {G : ℕ → ℝ → ⨂[ℂ]^n V} :
    IsFormalHorizontal V t (fun s => Braid.halfTwistPoints i s) G ↔
      IsFormalHorizontal V t (halfTurn i) G := by
  simp only [IsFormalHorizontal, pathOperator_halfTwist]

omit [FiniteDimensional ℂ V] in
/-- The horizontal sections along the half twists. -/
theorem isHorizontal_halfTwist_iff {ħ : ℂ} {i : Fin (n - 1)} {G : ℝ → ⨂[ℂ]^n V} :
    IsHorizontal V ħ t (fun s => Braid.halfTwistPoints i s) G ↔
      IsHorizontal V ħ t (halfTurn i) G := by
  simp only [IsHorizontal, pathOperator_halfTwist]

variable (Φ : Braid.BraidGroup n ≃*
  FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (Braid.planeBase n))
  (hΦ : ∀ i, Φ (Braid.BraidGroup.σ i) =
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Braid.halfTwistLoop i)))
include hΦ

/-- The transport along the loops of sets of points is the formal monodromy representation. -/
theorem exists_isFormalMonodromyRep_loop (ht : LieAlgebra.IsSymmInvariantTensor ℂ t) :
    ∃ ρ : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ,
      IsFormalMonodromyRep V t n ρ ∧ ∀ δ g γ, IsLoopMotion δ g γ →
        ∃ A, IsFormalTransportSeries t γ A ∧
          (ρ (Φ.symm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)))).val =
            PowerSeries.C (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) g).toLinearMap * A := by
  obtain ⟨τ, hτ⟩ := exists_transportHom (V := V) (n := n) ht
  have key : ∀ δ g γ, IsLoopMotion δ g γ → ∃ A, IsFormalTransportSeries t γ A ∧
      (τ.comp Φ.toMonoidHom
        (Φ.symm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)))).val =
          PowerSeries.C (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) g).toLinearMap * A := by
    intro δ g γ h
    obtain ⟨ε, hε, hp⟩ := h.exists_path
    refine ⟨_, isFormalTransportSeries_pathSeries ht h.contDiff h.injective ε hp, ?_⟩
    exact (congrArg (fun c => (τ c).val) ((Φ.apply_symm_apply _).trans hε.symm)).trans (hτ g ε)
  refine ⟨_, ⟨ht, fun i => ?_⟩, key⟩
  obtain ⟨A, hA, hc⟩ := key _ _ _ (isLoopMotion_halfTwist i)
  rw [← hΦ, Φ.symm_apply_apply] at hc
  refine ⟨fun v => ?_, fun G hG h0 m => ?_⟩
  · obtain ⟨G, hG, h0⟩ := hA.1 v
    exact ⟨G, isFormalHorizontal_halfTwist_iff.1 hG, h0⟩
  · rw [hc, PowerSeries.coeff_C_mul, Module.End.mul_apply,
      hA.coeff_apply (isFormalHorizontal_halfTwist_iff.2 hG) h0]
    rfl

/-- **The formal monodromy along every loop.**  The braid group being the fundamental group of the
space of sets of `n` points, with the half twists as generators, a representation on `V^{⊗n}[[ℏ]]`
is the monodromy representation exactly when it is the parallel transport along every smooth loop of
sets of points, the end value being read through the permutation of the points. -/
theorem isFormalMonodromyRep_iff_loop
    (ρ : Braid.BraidGroup n →* (PowerSeries (Module.End ℂ (⨂[ℂ]^n V)))ˣ) :
    IsFormalMonodromyRep V t n ρ ↔ LieAlgebra.IsSymmInvariantTensor ℂ t ∧
      ∀ δ g γ, IsLoopMotion δ g γ → ∀ G, IsFormalHorizontal V t γ G → (∀ m, G (m + 1) 0 = 0) →
        ∀ m, PowerSeries.coeff m
            (ρ (Φ.symm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)))).val (G 0 0) =
          PiTensorProduct.reindex ℂ (fun _ : Fin n => V) g (G m 1) := by
  refine ⟨fun hρ => ⟨hρ.1, fun δ g γ h G hG h0 m => ?_⟩, fun h => ⟨h.1, fun i => ⟨fun v => ?_,
    fun G hG h0 m => ?_⟩⟩⟩
  · obtain ⟨ρ', hρ', hl⟩ := exists_isFormalMonodromyRep_loop (V := V) Φ hΦ hρ.1
    obtain rfl : ρ = ρ' := Braid.BraidGroup.hom_ext fun i =>
      Units.ext (PowerSeries.ext fun m => LinearMap.ext fun v => by
        obtain ⟨G, hG, rfl, h0⟩ := (hρ.2 i).1 v
        rw [(hρ.2 i).2 G hG h0 m, (hρ'.2 i).2 G hG h0 m])
    obtain ⟨A, hA, hc⟩ := hl δ g γ h
    rw [hc, PowerSeries.coeff_C_mul, Module.End.mul_apply, hA.coeff_apply hG h0]
    rfl
  · obtain ⟨A, hA, -⟩ := exists_formalTransport (V := V) h.1 (isLoopMotion_halfTwist i).contDiff
      (isLoopMotion_halfTwist i).injective
    obtain ⟨G, hG, h0⟩ := hA.1 v
    exact ⟨G, isFormalHorizontal_halfTwist_iff.1 hG, h0⟩
  · have h' := h.2 _ _ _ (isLoopMotion_halfTwist i) G (isFormalHorizontal_halfTwist_iff.2 hG) h0 m
    rwa [← hΦ, Φ.symm_apply_apply] at h'

/-- **The monodromy along every loop.**  The braid group being the fundamental group of the space of
sets of `n` points, with the half twists as generators, a representation on `V^{⊗n}` is the
monodromy representation exactly when it is the parallel transport along every smooth loop of sets
of points, the end value being read through the permutation of the points. -/
theorem isMonodromyRep_iff_loop (ħ : ℂ)
    (ρ : Braid.BraidGroup n →* (Module.End ℂ (⨂[ℂ]^n V))ˣ) :
    IsMonodromyRep V ħ t n ρ ↔ LieAlgebra.IsSymmInvariantTensor ℂ t ∧
      ∀ δ g γ, IsLoopMotion δ g γ → ∀ G, IsHorizontal V ħ t γ G →
        (ρ (Φ.symm (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)))).val (G 0) =
          PiTensorProduct.reindex ℂ (fun _ : Fin n => V) g (G 1) := by
  refine ⟨fun hρ => ⟨hρ.1, fun δ g γ h G hG => ?_⟩, fun h => ⟨h.1, fun i => ⟨fun v => ?_,
    fun G hG => ?_⟩⟩⟩
  · obtain ⟨ρ', hρ', hl⟩ := exists_isFormalMonodromyRep_loop (V := V) Φ hΦ hρ.1
    have hB : IsBraidMonodromyRep V ħ t n ρ := ⟨hρ.1, fun i => by
      simpa only [SharedLemmasB.FormalMonodromy.isParallel_braidLoop_iff] using hρ.2 i⟩
    obtain ⟨A, hA, hc⟩ := hl δ g γ h
    obtain ⟨P, hP, hAP⟩ := exists_transport (V := V) hρ.1 ħ h.contDiff h.injective
    rw [hP.2 G hG]
    refine IteratedIntegral.eq_of_forall_dual_apply_eq fun φ => ?_
    refine (SharedLemmasB.FormalMonodromy.hasSum_coeff hB hρ' _ (G 0) φ).unique ?_
    rw [hc]
    have hv := (SharedLemmasB.FormalMonodromy.isValueAt_C ħ
      (PiTensorProduct.reindex ℂ (fun _ : Fin n => V) g).toLinearMap).mul (hAP A hA)
    simpa only [entryMap_apply, LinearMap.smul_apply, map_smul, smul_eq_mul,
      Module.End.mul_apply, LinearEquiv.coe_coe] using (entryMap (G 0) φ).hasSum hv.2
  · obtain ⟨P, hP, -⟩ := exists_transport (V := V) h.1 ħ (isLoopMotion_halfTwist i).contDiff
      (isLoopMotion_halfTwist i).injective
    obtain ⟨G, hG, h0⟩ := hP.1 v
    exact ⟨G, isHorizontal_halfTwist_iff.1 hG, h0⟩
  · have h' := h.2 _ _ _ (isLoopMotion_halfTwist i) G (isHorizontal_halfTwist_iff.2 hG)
    rwa [← hΦ, Φ.symm_apply_apply] at h'

end Representation

/-- The braid group is the fundamental group of the space of sets of points, in Mathlib's order of
the product, with the half twists as generators. -/
theorem exists_mulEquiv_fundamentalGroup (n : ℕ) :
    ∃ Φ : Braid.BraidGroup n ≃*
        FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (Braid.planeBase n),
      ∀ i, Φ (Braid.BraidGroup.σ i) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Braid.halfTwistLoop i)) := by
  obtain ⟨Φ, hΦ⟩ := RefAgreement.Braid.exists_mulEquiv_halfTwistClass n
  obtain ⟨r, hr⟩ := RefAgreement.Braid.exists_σ_op n
  exact ⟨(r.trans (MulEquiv.op Φ)).trans (MulEquiv.opOp _).symm, fun i => by
    simp [hr, hΦ, Braid.halfTwistClass]⟩

end KZ

end
