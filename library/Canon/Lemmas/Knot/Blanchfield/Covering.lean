/-
The covering of the linking number of a knot, and the module on its first homology.
-/
import Canon.Knot.BlanchfieldPairing
import Canon.Lemmas.Alexander.CyclicCover
import Canon.Lemmas.Alexander.CyclicCoverModule
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Knot.Blanchfield.DeckTranslate
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.TubeChange

/-!
# The covering of the linking number of a knot

Every knot `K` of the 3-sphere has a covering of its complement in which a lift of a knot `J` of
the complement ends at the translate by `t ^ lk (K, J)` of its start: the covering of the
homomorphism of the knot group that is `1` on a positive meridian.  Its first homology, with `T`
acting through `t`, is the Alexander module of the inverse of the monodromy, so it is a finitely
generated torsion module on which `T - 1` is bijective.

## Main results

* `Knot.exists_isLinkingNumberCovering`: the covering exists.
* `IsInfiniteCyclicCovering.exists_linearEquiv_deckHomology`: the homology is the Alexander
  module of the inverse monodromy.
* `Knot.IsLinkingNumberCovering.finite_deckHomology`,
  `Knot.IsLinkingNumberCovering.isTorsion_deckHomology`,
  `Knot.IsLinkingNumberCovering.bijective_T_smul_sub`: the properties of the module.
-/

open CategoryTheory AlgebraicTopology LaurentPolynomial Metric FundamentalGroup
open scoped Manifold unitInterval

noncomputable section

namespace FundamentalGroup

/-- A homomorphism to a commutative group has the same value on a class carried along two
paths. -/
theorem map_mulEquivOfPath_eq_of_commGroup {X : Type*} [TopologicalSpace X] {A : Type*} [CommGroup A]
    {x y : X} (p q : Path x y) (φ : FundamentalGroup X y →* A) (g : FundamentalGroup X x) :
    φ (fundamentalGroupMulEquivOfPath p g) = φ (fundamentalGroupMulEquivOfPath q g) := by
  have h := congrArg (Abelianization.lift φ) (abelianization_mulEquivOfPath_eq p q g)
  rwa [Abelianization.lift_apply_of, Abelianization.lift_apply_of] at h

end FundamentalGroup

namespace Knot

/-- The knot group has a homomorphism onto the integers whose value on every knot of the
complement is the linking number. -/
theorem exists_monoidHom_eq_sphereLinkingNumber
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (x : K.complement) (ψ : FundamentalGroup K.complement x →* Multiplicative ℤ),
      Function.Surjective ψ ∧
      ∀ L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2, (∀ s, L 0 s = K 0 s) →
        ∀ (y : K.complement) (l : Path y y) (δ : Path y x),
          (∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = L 1 (2 * Real.pi * s)) →
            ψ (fundamentalGroupMulEquivOfPath δ (fromPath (Path.Homotopic.Quotient.mk l))) =
              Multiplicative.ofAdd (L.sphereLinkingNumber 0 1) := by
  obtain ⟨T, hT0, hTo, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  obtain ⟨φ, hφ, -, hφμ⟩ :=
    T.exists_monoidHom_ker_eq_commutator_sphere 0 (T.meridianLoop 0) (fun _ => rfl)
  let e : K.complement ≃ₜ ↥(Set.range (K 0))ᶜ :=
    Homeomorph.setCongr (Tube.coe_complement_knot K)
  let x : K.complement := e.symm (T.framingBase 0)
  let f : FundamentalGroup K.complement x →*
      FundamentalGroup ↥(Set.range (K 0))ᶜ (T.framingBase 0) :=
    FundamentalGroup.map (e : C(K.complement, ↥(Set.range (K 0))ᶜ)) x
  let ψ := φ.comp f
  refine ⟨x, ψ, hφ.comp (map_homeomorph_bijective e x).2, ?_⟩
  let m : Path x x := (T.meridianLoop 0).map e.symm.continuous
  have hψm : ψ (fromPath (Path.Homotopic.Quotient.mk m)) = Multiplicative.ofAdd 1 := hφμ
  let lT : Path x x := (T.parallelLoop 0).map e.symm.continuous
  intro L hL
  have hKL : L.component 0 = K := Link.ext fun i s => by
    rw [Subsingleton.elim i 0]
    exact hL s
  subst hKL
  obtain ⟨T₂, hT₂0, hT₂o, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere L isOpen_univ (Set.subset_univ _)
  let T' : Tube (L.component 0) :=
    { toFun := fun _ => T₂ 0
      contMDiff' := fun _ => T₂.contMDiff 0
      periodic' := fun _ => T₂.periodic 0
      mfderiv_injective' := fun _ => T₂.mfderiv_injective 0
      injective' := fun _ _ _ _ _ _ h => ⟨Subsingleton.elim _ _, (T₂.injective h).2⟩
      core' := fun _ => T₂.core 0 }
  have hT'0 : T'.IsZeroFramed := fun i => by
    obtain rfl := Subsingleton.elim i 0
    exact hT₂0 0
  have hT'o : T'.PreservesOrientation (Manifold.sphereOrientation 3) :=
    (Tube.preservesOrientation_sphere_iff T').2 fun _ =>
      (Tube.preservesOrientation_sphere_iff T₂).1 hT₂o 0
  let e' : (L.component 0).complement ≃ₜ ↥(Set.range (L.component 0 0))ᶜ :=
    Homeomorph.setCongr (Tube.coe_complement_knot (L.component 0))
  let m' := (T'.meridianLoop 0).map e'.symm.continuous
  let l' := (T'.parallelLoop 0).map e'.symm.continuous
  obtain ⟨γ, hγ, -⟩ := T.exists_path_meridian_parallel_of_isZeroFramed T' hTo hT'o hT0 hT'0 0
    m lT m' l' (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  intro y l δ hl
  have := (L.component 0).pathConnectedSpace_compl_range_sphere 0
  let δ₂ : Path (e' y) (T'.framingBase 0) := PathConnectedSpace.somePath _ _
  let φ₂ : FundamentalGroup ↥(Set.range (L.component 0 0))ᶜ (T'.framingBase 0) →* Multiplicative ℤ :=
    (ψ.comp (fundamentalGroupMulEquivOfPath γ).toMonoidHom).comp
      (FundamentalGroup.map
        (e'.symm : C(↥(Set.range (L.component 0 0))ᶜ, (L.component 0).complement))
        (T'.framingBase 0))
  have hφ₂ : φ₂ (fromPath (Path.Homotopic.Quotient.mk (T'.meridianLoop 0))) =
      Multiplicative.ofAdd 1 := (congrArg ψ hγ).trans hψm
  have key := T₂.monoidHom_component_eq_sphereLinkingNumber (i := 0) (j := 1) (by decide)
    ((Tube.preservesOrientation_sphere_iff T₂).1 hT₂o 0 (0, 0)) (l.map e'.continuous)
    (T'.meridianLoop 0) δ₂ hl (fun _ => rfl) φ₂ hφ₂
  rw [← key]
  show _ = ψ (fundamentalGroupMulEquivOfPath γ (FundamentalGroup.map
    (e'.symm : C(↥(Set.range (L.component 0 0))ᶜ, (L.component 0).complement))
    (T'.framingBase 0) (fundamentalGroupMulEquivOfPath δ₂
      (fromPath (Path.Homotopic.Quotient.mk (l.map e'.continuous))))))
  rw [map_fundamentalGroupMulEquivOfPath, ← fundamentalGroupMulEquivOfPath_trans]
  exact map_mulEquivOfPath_eq_of_commGroup δ ((δ₂.map e'.symm.continuous).trans γ) ψ _

/-- **Every knot of the 3-sphere has a covering of the linking number**, an infinite cyclic
covering of its complement with the covering transformation of a positive meridian. -/
theorem exists_isLinkingNumberCovering
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (E : Type) (_ : TopologicalSpace E) (p : E → K.complement) (t : E ≃ₜ E),
      IsLinkingNumberCovering K p t := by
  obtain ⟨x, ψ, hψ, hlk⟩ := exists_monoidHom_eq_sphereLinkingNumber K
  have := K.pathConnectedSpace_complement_knot
  have : LocallyPathConnectedSpace K.complement :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) K.complement
  obtain ⟨E, _, _, p, hp, e, he⟩ :=
    exists_isQuotientCoveringMap_fundamentalGroupToMulOpposite_eq (G := Multiplicative ℤ)
      ((MulOpposite.opMulEquiv (M := Multiplicative ℤ)).toMonoidHom.comp ψ)
      (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) K.complement)
  have hc : ContinuousConstSMul (Multiplicative ℤ) E := hp.toContinuousConstSMul
  let t : E ≃ₜ E := Homeomorph.smul (Multiplicative.ofAdd (1 : ℤ))
  have hpow : ∀ (n : ℤ) (a : E), (t ^ n) a = Multiplicative.ofAdd n • a := fun n a => by
    rw [Homeomorph.zpow_smul_apply, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  have hE : PathConnectedSpace E := by
    refine hp.pathConnectedSpace_of_surjective e ?_
    rw [he]
    exact (MulOpposite.opMulEquiv (M := Multiplicative ℤ)).surjective.comp hψ
  refine ⟨E, inferInstance, p, t, ⟨hp.isCoveringMap, hp.surjective, hE, fun a b => ?_,
    fun n a hn => ?_⟩, fun L hL γ hγ hpγ => ?_⟩
  · rw [eq_comm, hp.apply_eq_iff_mem_orbit]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨Multiplicative.toAdd g, (hpow _ a).trans hg⟩
    · rintro ⟨n, hn⟩
      exact ⟨Multiplicative.ofAdd n, (hpow n a).symm.trans hn⟩
  · exact Multiplicative.ofAdd.injective (hp.eq_one_of_smul_eq ((hpow n a).symm.trans hn))
  -- the lift of a closed curve ends at a translate of its start
  have hend : p (γ (2 * Real.pi)) = p (γ 0) := Subtype.ext (by
    have h1 := hpγ (2 * Real.pi)
    have h2 := L.periodic 1 0
    rw [zero_add] at h2
    rw [h1, h2, hpγ 0])
  obtain ⟨g, hg⟩ : ∃ g : Multiplicative ℤ, g • γ 0 = γ (2 * Real.pi) :=
    hp.apply_eq_iff_mem_orbit.1 hend
  let Γ : Path (e : E) (γ 0) := PathConnectedSpace.somePath _ _
  let lE : Path (γ 0) (g • γ 0) :=
    { toFun := fun s => γ (2 * Real.pi * s)
      continuous_toFun := hγ.comp (by fun_prop)
      source' := by simp
      target' := by simp [hg] }
  let Ω : Path (e : E) (g • (e : E)) :=
    Γ.trans (lE.trans (Γ.map (hp.continuous_const_smul g)).symm)
  let y : K.complement := p (γ 0)
  let d : Path x y := (Γ.map hp.continuous).cast e.2.symm rfl
  let l : Path y y := (lE.map hp.continuous).cast rfl (hp.map_smul g (e := γ 0)).symm
  let η : Path x x := d.trans (l.trans d.symm)
  have hmon : hp.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk η) e =
      ⟨g • (e : E), (hp.map_smul g (e := (e : E))).trans e.2⟩ := by
    refine hp.isCoveringMap.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Ω) ?_
    refine congrArg Quotient.mk'' (Path.ext (funext fun s => ?_))
    show p (Ω s) = η s
    simp only [Ω, η, l, d, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply,
      Path.cast_coe]
    split_ifs
    · rfl
    · rfl
    · exact hp.map_smul g
  have hψη : ψ (fromPath (Path.Homotopic.Quotient.mk η)) = g := by
    have h1 : hp.fundamentalGroupToMulOpposite e (fromPath (Path.Homotopic.Quotient.mk η)) =
        MulOpposite.op g :=
      hp.fundamentalGroupToMulOpposite_apply_eq_Iff.2 (congrArg Subtype.val hmon).symm
    rw [he] at h1
    exact MulOpposite.op_injective h1
  have hη : fromPath (Path.Homotopic.Quotient.mk η) =
      (fundamentalGroupMulEquivOfPath d).symm (fromPath (Path.Homotopic.Quotient.mk l)) := rfl
  have h2 := hlk L hL y l d.symm fun s => hpγ _
  rw [← hg, hpow, ← h2, ← hψη, hη]
  congr 2
  exact (MulEquiv.symm_apply_eq _).2 (by
    rw [← fundamentalGroupMulEquivOfPath_trans,
      fundamentalGroupMulEquivOfPath_congr ⟨(Path.Homotopy.reflSymmTrans d).symm⟩,
      fundamentalGroupMulEquivOfPath_refl])

end Knot

/-- **The homology of an infinite cyclic covering is the Alexander module.**  The first homology
of the covering, with `T` acting through `t`, is the Alexander module of the inverse of the
monodromy character. -/
theorem IsInfiniteCyclicCovering.exists_linearEquiv_deckHomology {E X : Type} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} {t : E ≃ₜ E} (h : IsInfiniteCyclicCovering p t) (e : E) :
    letI := t.zpowAddAction
    ∃ (hq : IsAddQuotientCoveringMap p ℤ)
      (hψ : Function.Surjective ⇑(Hurewicz.monodromyInt hq e)⁻¹),
      Nonempty (Alexander.Module (Hurewicz.monodromyInt hq e)⁻¹ hψ ≃ₗ[ℤ[T;T⁻¹]]
        t.homologyModule) := by
  obtain ⟨hc, hs, hE, hfib, hfree⟩ := h
  let _ := t.zpowAddAction
  have hq : IsAddQuotientCoveringMap p ℤ :=
    hc.isAddQuotientCoveringMap_zpow hs hfib fun n hn => hfree n e (by rw [hn]; rfl)
  have hψ : Function.Surjective ⇑(Hurewicz.monodromyInt hq e)⁻¹ :=
    Alexander.surjective_inv (Hurewicz.monodromyInt_surjective hq e)
  set ψ := (Hurewicz.monodromyInt hq e)⁻¹ with hψdef
  have hN : (FundamentalGroup.map ⟨p, hq.continuous⟩ e).range = ψ.ker :=
    ((Alexander.ker_inv _).trans (Hurewicz.ker_monodromyInt hq e)).symm
  let Ψ := Hurewicz.coveringHomologyEquiv (coeffEquiv.{0} ℤ) hq.toMultiplicative e ψ.ker hN
  let Φ₀ : Additive (Abelianization ψ.ker) ≃+ t.homologyModule :=
    (TensorProduct.lid ℤ (Additive (Abelianization ψ.ker))).symm.toAddEquiv.trans
      Ψ.symm.toAddEquiv
  have hΦ₀ : ∀ k : ψ.ker, Φ₀ (Additive.ofMul (Abelianization.of k)) =
      Ψ.symm ((1 : ℤ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of k)) := fun _ => rfl
  obtain ⟨γ₀, hγ₀⟩ := Hurewicz.monodromyInt_surjective hq e (Multiplicative.ofAdd 1)
  have hγ : ψ γ₀⁻¹ = Multiplicative.ofAdd 1 := by
    rw [hψdef, MonoidHom.inv_apply, map_inv, inv_inv, hγ₀]
  obtain ⟨Φ, -⟩ := LaurentPolynomial.exists_linearEquiv_of_addEquiv
    (show Alexander.Module ψ hψ ≃+ t.homologyModule from Φ₀) fun m => by
    induction m using Alexander.Module.induction_on with
    | h k =>
      rw [Alexander.T_one_smul_mk ψ hψ γ₀⁻¹ hγ k, Homeomorph.T_smul]
      change Φ₀ (Additive.ofMul (Abelianization.of _)) =
        (((singularHomologyFunctor (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
          (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hq.continuous_const_vadd 1⟩)).hom
          (Φ₀ (Additive.ofMul (Abelianization.of k)))
      rw [hΦ₀, hΦ₀]
      apply Ψ.injective
      rw [LinearEquiv.apply_symm_apply]
      have h1 := Hurewicz.coveringHomologyEquiv_vadd (coeffEquiv.{0} ℤ) hq e ψ.ker hN 1 γ₀
        ((Hurewicz.monodromyInt_eq_iff hq e γ₀ 1).1 hγ₀)
        (Ψ.symm ((1 : ℤ) ⊗ₜ[ℤ] Additive.ofMul (Abelianization.of k)))
      refine Eq.trans ?_ h1.symm
      rw [LinearEquiv.apply_symm_apply, LinearMap.baseChange_tmul]
      rfl
  exact ⟨hq, hψ, ⟨Φ⟩⟩

namespace Knot.IsLinkingNumberCovering

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {E : Type}
  [TopologicalSpace E] {p : E → K.complement} {t : E ≃ₜ E} (h : IsLinkingNumberCovering K p t)

include h

/-- The covering space is a Hausdorff space. -/
theorem t2Space : T2Space E := h.1.1.t2Space

/-- The first homology of the covering is a finitely generated module. -/
theorem finite_deckHomology : Module.Finite ℤ[T;T⁻¹] t.homologyModule := by
  have := h.1.2.2.1
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  obtain ⟨hq, hψ, ⟨Φ⟩⟩ := h.1.exists_linearEquiv_deckHomology e
  have := Alexander.Module.finite_of_knot K (p e) _ hψ
  exact Module.Finite.equiv Φ

/-- Multiplication by `T - 1` is bijective on the first homology of the covering. -/
theorem bijective_T_smul_sub :
    Function.Bijective fun x : t.homologyModule => (T 1 : ℤ[T;T⁻¹]) • x - x := by
  have := h.finite_deckHomology
  have := h.1.2.2.1
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  obtain ⟨hq, hψ, ⟨Φ⟩⟩ := h.1.exists_linearEquiv_deckHomology e
  let f : t.homologyModule →ₗ[ℤ[T;T⁻¹]] t.homologyModule :=
    (T 1 : ℤ[T;T⁻¹]) • LinearMap.id - LinearMap.id
  have hf : Function.Surjective f := fun y => by
    obtain ⟨x, hx⟩ := Alexander.Module.surjective_T_smul_sub _ hψ
      (Alexander.ker_eq_commutator_of_knot K (p e) _ hψ) (Φ.symm y)
    refine ⟨Φ x, ?_⟩
    show (T 1 : ℤ[T;T⁻¹]) • Φ x - Φ x = y
    rw [← map_smul, ← map_sub]
    exact (congrArg Φ hx).trans (Φ.apply_symm_apply y)
  exact ⟨OrzechProperty.injective_of_surjective_endomorphism f hf, hf⟩

/-- The first homology of the covering is a torsion module. -/
theorem isTorsion_deckHomology : Module.IsTorsion ℤ[T;T⁻¹] t.homologyModule := by
  have := h.finite_deckHomology
  exact Alexander.isTorsion_of_surjective h.bijective_T_smul_sub.2

end Knot.IsLinkingNumberCovering
