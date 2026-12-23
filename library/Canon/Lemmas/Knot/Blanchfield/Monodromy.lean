/-
The monodromy of the covering of the linking number, read in a chart of Euclidean 3-space.
-/
import Canon.Knot.BlanchfieldPairing
import Canon.Lemmas.Alexander.Blanchfield.OrientedPresentation
import Canon.Lemmas.Covering.InfiniteCyclic
import Canon.Lemmas.Knot.FramedTwist
import Canon.Lemmas.Knot.MeridianCircle

/-!
# The monodromy of the covering of the linking number

A covering of the complement of a knot `K` of the 3-sphere is the one of the linking number when
lifts of knots of the complement end at the powers of the covering transformation given by the
linking numbers.  In an open copy `ι` of `ℝ³` that carries a knot `k` to `K` and preserves
linking numbers, the monodromy of every loop is then the power given by the linking number with
`k`: a small circle round `k` is such a knot with linking number `1`, and the abelianised group
of the complement of `k` is cyclic.

## Main results

* `Knot.exists_circle_linkingNumber_eq_one`: a small circle round a knot of `ℝ³`.
* `Knot.IsLinkingNumberCovering.monodromy_eq_componentLinkingHom`: the monodromy.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Knot

/-- A small circle round a knot `k` of `ℝ³` makes a link with `k` of linking number `1`. -/
theorem exists_circle_linkingNumber_eq_one (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2) (c : C(Circle, EuclideanSpace ℝ (Fin 3)))
      (hc : ∀ z, c z ∉ range (k 0)),
      (∀ s, k' 0 s = k 0 s) ∧ (∀ θ, k' 1 θ = c (Circle.exp θ)) ∧ (∀ z, c z ∉ k.carrier) ∧
      k'.linkingNumber 0 1 = 1 ∧
      linkingWith ((k.contDiff 0).of_le (by simp)) (k.periodic 0) c hc = 1 := by
  set K := k 0 with hK
  have hKs : ContDiff ℝ ∞ K := k.contDiff 0
  have hinj : ∀ s t, K s = K t → ∃ j : ℤ, s - t = j * (2 * Real.pi) :=
    fun s t hst => (k.injective hst).2
  set T := deriv K 0 with hTdef
  have hT : T ≠ 0 := k.deriv_ne_zero 0 0
  obtain ⟨v, hv0, hvT⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ ⟪v, T⟫ = 0 := by
    have h2 : (ℝ ∙ T)ᗮ ≠ ⊥ := fun hbot => by
      have h3 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ T)
      rw [hbot, finrank_span_singleton hT, finrank_bot, finrank_euclideanSpace_fin] at h3
      omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
    exact ⟨v, hv0, Submodule.mem_orthogonal_singleton_iff_inner_left.1 hv⟩
  set a : EuclideanSpace ℝ (Fin 3) := ‖v‖⁻¹ • v with ha_def
  have ha : ⟪a, a⟫ = 1 := by
    rw [ha_def, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    field_simp
  have haT : ⟪a, T⟫ = 0 := by rw [ha_def, inner_smul_left, hvT, mul_zero]
  set e : EuclideanSpace ℝ (Fin 3) := ‖T‖⁻¹ • cross T a with he_def
  have hcc : ⟪cross T a, cross T a⟫ = ‖T‖ ^ 2 := by
    rw [inner_cross_cross, ha, real_inner_self_eq_norm_sq, real_inner_comm a T, haT]
    ring
  have hT0 : ‖T‖ ≠ 0 := norm_ne_zero_iff.2 hT
  have he : ⟪e, e⟫ = 1 := by
    rw [he_def, inner_smul_left, inner_smul_right, hcc]
    simp only [conj_trivial]
    field_simp
  have hae : ⟪a, e⟫ = 0 := by
    rw [he_def, inner_smul_right, real_inner_comm, inner_cross_right, mul_zero]
  have heT : ⟪e, T⟫ = 0 := by rw [he_def, inner_smul_left, inner_cross_left, mul_zero]
  have hpos : 0 < tripleProduct T a e := by
    have h1 : tripleProduct T a e = ‖T‖⁻¹ * ⟪cross T a, cross T a⟫ := by
      rw [inner_eq_three]
      simp [he_def, tripleProduct, Matrix.det_fin_three, cross]
      ring
    rw [h1, hcc]
    positivity
  obtain ⟨ε₁, hε₁, hlk⟩ := exists_pos_linkingIntegral_circle (hKs.of_le ENat.LEInfty.out) (k.periodic 0)
    hinj ha he hae haT heT hpos
  -- small circles miss the knot
  let Cset : Set (EuclideanSpace ℝ (Fin 3)) :=
    range fun θ : Circle => (θ : ℂ).re • a + (θ : ℂ).im • e
  have hCset : IsCompact Cset := isCompact_range (by fun_prop)
  have hC0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ Cset := by
    rintro ⟨θ, hθ⟩
    have h1 := congrArg (fun x => ⟪a, x⟫) hθ
    have h2 := congrArg (fun x => ⟪e, x⟫) hθ
    simp only [inner_add_right, inner_smul_right, ha, he, hae, real_inner_comm a e, inner_zero_right,
      mul_zero, mul_one, add_zero, zero_add] at h1 h2
    exact Circle.coe_ne_zero θ (Complex.ext h1 h2)
  have hCT : ∀ x ∈ Cset, ∀ r : ℝ, x = r • deriv K 0 → x = 0 := by
    rintro _ ⟨θ, rfl⟩ r hr
    have h1 := congrArg (fun x => ⟪T, x⟫) hr
    simp only [inner_add_right, inner_smul_right, real_inner_comm a T, real_inner_comm e T, haT,
      heT, mul_zero, add_zero, ← hTdef, real_inner_self_eq_norm_sq] at h1
    have hr0 : r = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h) hT0
    rw [hr, hr0, zero_smul]
  obtain ⟨ε₂, hε₂, hmiss⟩ := exists_pos_forall_add_smul_eq (hKs.of_le (by simp)) (k.periodic 0)
    hinj hT hCset hCT fun _ _ _ => Or.inr hC0
  obtain ⟨ε, hε, hεlt⟩ := exists_between (lt_min hε₁ hε₂)
  let c : C(Circle, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun z => K 0 + ε • ((z : ℂ).re • a + (z : ℂ).im • e), by fun_prop⟩
  have hcK : ∀ z, c z ∉ range K := by
    rintro z ⟨t, ht⟩
    exact hC0 ((hmiss ε hε (hεlt.trans_le (min_le_right _ _)) t _ ⟨z, rfl⟩ ht).1 ▸ ⟨z, rfl⟩)
  have hcC : ∀ z, c z ∉ k.carrier := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [Subsingleton.elim i 0] at hi
    exact hcK z hi
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun θ => K 0 + ε • (Real.cos θ • a + Real.sin θ • e)
  have hγc : ∀ θ, γ θ = c (Circle.exp θ) := fun θ => by
    simp [γ, c, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hγs : ContDiff ℝ ∞ γ := by fun_prop
  have hγd : ∀ θ, deriv γ θ ≠ 0 := by
    intro θ h
    have hd : HasDerivAt γ (ε • (-Real.sin θ • a + Real.cos θ • e)) θ :=
      ((((Real.hasDerivAt_cos θ).smul_const a).add
        ((Real.hasDerivAt_sin θ).smul_const e)).const_smul ε).const_add (K 0)
    rw [hd.deriv, smul_eq_zero] at h
    have h' := h.resolve_left hε.ne'
    have h1 := congrArg (fun x => ⟪a, x⟫) h'
    have h2 := congrArg (fun x => ⟪e, x⟫) h'
    simp only [inner_add_right, inner_smul_right, ha, he, hae, real_inner_comm a e,
      inner_zero_right, mul_zero, mul_one, add_zero, zero_add] at h1 h2
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hγinj : ∀ s t, γ s = γ t → ∃ j : ℤ, s - t = j * (2 * Real.pi) := by
    intro s t hst
    simp only [γ, add_right_inj] at hst
    have hst' := smul_right_injective _ hε.ne' hst
    have h1 := congrArg (fun x => ⟪a, x⟫) hst'
    have h2 := congrArg (fun x => ⟪e, x⟫) hst'
    simp only [inner_add_right, inner_smul_right, ha, he, hae, real_inner_comm a e,
      mul_zero, mul_one, add_zero, zero_add] at h1 h2
    obtain ⟨j, hj⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj h1 h2)
    exact ⟨j, by linarith⟩
  let k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2 :=
    { toFun := ![K, γ]
      contMDiff' := fun i => by
        fin_cases i
        · exact k.contMDiff 0
        · exact hγs.contMDiff
      periodic' := fun i => by
        fin_cases i
        · exact k.periodic 0
        · intro θ; simp [γ]
      mfderiv_ne_zero' := fun i t => by
        fin_cases i
        · exact k.mfderiv_ne_zero 0 t
        · exact Link.mfderiv_ne_zero_of_deriv_ne_zero (hγd t)
      injective' := fun i j s t hij => by
        fin_cases i <;> fin_cases j
        · exact ⟨rfl, hinj s t hij⟩
        · exact absurd ⟨s, hij.trans (hγc t)⟩ (hcK _)
        · exact absurd ⟨t, hij.symm.trans (hγc s)⟩ (hcK _)
        · exact ⟨rfl, hγinj s t hij⟩ }
  have hint : linkingIntegral K γ = 4 * Real.pi :=
    hlk ε hε (hεlt.trans_le (min_le_left _ _))
  refine ⟨k', c, hcK, fun s => rfl, hγc, hcC, ?_, ?_⟩
  · refine Link.linkingNumber_eq_of_linkingIntegral_eq k' (by decide) ?_
    show linkingIntegral K γ = _
    rw [hint]
    simp
  · have h1 := linkingWith_mul_eq ((k.contDiff 0).of_le (by simp)) (k.periodic 0)
      (hγs.of_le (by simp)) c hcK fun θ => (hγc θ).symm
    rw [hint] at h1
    exact_mod_cast mul_right_cancel₀ (by positivity : (4 * Real.pi) ≠ 0) (h1.trans (one_mul _).symm)

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **The monodromy is the linking number.**  Over an open copy `ι` of `ℝ³` that carries `k` to
`K` and keeps linking numbers, the lift of a loop of the complement of `k` from `e` ends at the
translate of `e` by the power of the covering transformation given by the linking number. -/
theorem IsLinkingNumberCovering.monodromy_eq_componentLinkingHom {E : Type} [TopologicalSpace E]
    {p : E → K.complement} {t : E ≃ₜ E} (h : IsLinkingNumberCovering K p t)
    (ι : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hιs : ContDiff ℝ ∞ (fun x => (ι x : EuclideanSpace ℝ (Fin 4))))
    (hιd : ∀ x, Function.Injective (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x))
    (hιi : Function.Injective ι) (hιk : ∀ s, ι (k 0 s) = K 0 s)
    (hιl : ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2), (∀ i s, L i s = ι (k' i s)) →
        L.sphereLinkingNumber 0 1 = k'.linkingNumber 0 1)
    (j : C(k.complement, K.complement))
    (hj : ∀ x, (j x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ι x)
    {u : k.complement} (e : p ⁻¹' {j u}) (γ : Path u u) :
    (h.1.1.monodromy (Path.Homotopic.Quotient.mk (γ.map j.continuous)) e : E) =
      (t ^ Multiplicative.toAdd (k.componentLinkingHom 0 u
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) e := by
  obtain ⟨⟨hp, hsurj, hE, hfib, hfree⟩, hlift⟩ := h
  let _ := t.zpowAddAction
  have hq : IsAddQuotientCoveringMap p ℤ := hp.isAddQuotientCoveringMap_zpow hsurj hfib
    fun n hn => hfree n e.1 (by rw [hn]; rfl)
  let M : FundamentalGroup k.complement u →* Multiplicative ℤ :=
    ((MulOpposite.opMulEquiv (M := Multiplicative ℤ)).symm.toMonoidHom.comp
      (hq.fundamentalGroupToMulOpposite e)).comp (FundamentalGroup.map j u)
  have hMspec : ∀ g : Path u u,
      (t ^ Multiplicative.toAdd (M (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk g))))
        (e : E) = hp.monodromy (Path.Homotopic.Quotient.mk (g.map j.continuous)) e :=
    fun g => hq.unop_fundamentalGroupToMulOpposite_smul
  suffices hM : ∀ g, M g = k.componentLinkingHom 0 u g by
    rw [← hM]
    exact (hMspec γ).symm
  have : PathConnectedSpace ↥(k.carrier)ᶜ := pathConnectedSpace_compl_carrier_knot k
  have hpc : PathConnectedSpace k.complement := this
  have : IsCyclic (Abelianization (FundamentalGroup k.complement u)) :=
    isCyclic_abelianization_complement_knot k u
  obtain ⟨k', c, hc, hk'0, hk'1, hcC, hlk1, hlw⟩ := exists_circle_linkingNumber_eq_one k
  let c' : C(Circle, k.complement) := ⟨fun z => ⟨c z, hcC z⟩, c.continuous.subtype_mk _⟩
  obtain ⟨δ⟩ := hpc.joined u (c' 1)
  let η : Path u u := δ.trans ((FundamentalGroup.circleLoop c').trans δ.symm)
  let g₁ : FundamentalGroup k.complement u :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c')))
  have hg₁ : FundamentalGroup.RepresentsLoop g₁ c' := ⟨δ, MulEquiv.apply_symm_apply _ _⟩
  have hg₁η : g₁ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk η) := rfl
  have hlk : k.componentLinkingHom 0 u g₁ = Multiplicative.ofAdd 1 := by
    rw [← hlw]
    exact linkingHom_eq_linkingWith _ _ (k.complementInclusion 0) hg₁ c hc fun z => rfl
  -- the knot of the complement
  let L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
    Link.ofSphereCurve (fun i s => (ι (k' i s) : EuclideanSpace ℝ (Fin 4)))
      (fun i => hιs.comp (k'.contDiff i)) (fun i s => (ι (k' i s)).2)
      (fun i s => by simp only [k'.periodic i s])
      (fun i s hz => by
        have hd := ((hιs.differentiable (by simp) (k' i s)).hasFDerivAt.comp_hasDerivAt s
          ((k'.contDiff i).differentiable (by simp) s).hasDerivAt).deriv
        rw [show (fun s => (ι (k' i s) : EuclideanSpace ℝ (Fin 4))) =
          (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) ∘ k' i from rfl, hd] at hz
        exact k'.deriv_ne_zero i s
          (hιd _ (hz.trans (map_zero _).symm)))
      fun i i' s s' hss => k'.injective (hιi (Subtype.ext hss))
  have hL : ∀ i s, L i s = ι (k' i s) := fun i s => Subtype.ext rfl
  -- the lift of the connecting path and of the circle
  let δl := hp.liftPath (δ.map j.continuous) (e : E) ((δ.map j.continuous).source.trans e.2.symm)
  have hδl : ∀ s, p (δl s) = j (δ s) := fun s =>
    congrFun (hp.liftPath_lifts _ _ ((δ.map j.continuous).source.trans e.2.symm)) s
  have hδ0 : δl 0 = e := hp.liftPath_zero ..
  let cr : C(ℝ, K.complement) := ⟨fun s => j (c' (Circle.exp s)), by fun_prop⟩
  have hcr0 : p (δl 1) = cr 0 := by
    rw [hδl]
    show j (δ 1) = j (c' (Circle.exp 0))
    rw [δ.target, Circle.exp_zero]
  obtain ⟨γl, ⟨hγl0, hγl⟩, -⟩ := hp.existsUnique_continuousMap_lifts cr 0 (δl 1) hcr0
  have hend : γl (2 * Real.pi) = t (δl 1) := by
    have h1 := hlift L (fun s => by rw [hL, hk'0, hιk]) γl γl.continuous fun s => by
      rw [hL, hk'1]
      exact (congrArg Subtype.val (congrFun hγl s)).trans (hj _)
    rw [hιl L k' hL, hlk1, zpow_one, hγl0] at h1
    exact h1
  let P₁ : Path (e : E) (δl 1) := ⟨δl, hδ0, rfl⟩
  let P₂ : Path (δl 1) (t (δl 1)) :=
    { toFun := fun s => γl (2 * Real.pi * s)
      continuous_toFun := by fun_prop
      source' := by simp [hγl0]
      target' := by simp [hend] }
  have hpt : ∀ x, p (t x) = p x := fun x => by
    have := t.apply_zpow_eq_of_apply_eq_iff hfib 1 x
    rwa [zpow_one] at this
  let Γ : Path (e : E) (t e) := P₁.trans (P₂.trans (P₁.map t.continuous).symm)
  have hM1 : M g₁ = Multiplicative.ofAdd 1 := by
    have hmon : hp.monodromy (Path.Homotopic.Quotient.mk (η.map j.continuous)) e =
        ⟨t e, (hpt e).trans e.2⟩ := by
      refine hp.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ) ?_
      refine congrArg Quotient.mk'' (Path.ext (funext fun s => ?_))
      show p (Γ s) = (η.map j.continuous) s
      simp only [Γ, η, Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply]
      split_ifs
      · exact hδl _
      · exact congrFun hγl _
      · exact (hpt _).trans (hδl _)
    have h2 := congrArg Subtype.val hmon
    rw [← hMspec η, ← hg₁η] at h2
    have h3 := hq.isCancelVAdd.right_cancel (Multiplicative.toAdd (M g₁)) 1 (e : E)
      (h2.trans (DFunLike.congr_fun (zpow_one t).symm (e : E)))
    exact Multiplicative.toAdd.injective (h3.trans (toAdd_ofAdd _).symm)
  -- both homomorphisms factor through the cyclic abelianised group
  intro g
  obtain ⟨lk, hlk'⟩ : ∃ lk : FundamentalGroup k.complement u →* Multiplicative ℤ,
      lk = k.componentLinkingHom 0 u := ⟨_, rfl⟩
  have hlks : Function.Surjective lk := fun m => ⟨g₁ ^ m.toAdd, by
    rw [map_zpow, hlk', hlk, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  have hker := MonoidHom.ker_eq_commutator_of_isCyclic_abelianization lk hlks
  rw [← hlk']
  have hrest : g * (g₁ ^ (lk g).toAdd)⁻¹ ∈ lk.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hlk', hlk, ← ofAdd_zsmul, smul_eq_mul,
      mul_one, ofAdd_toAdd, mul_inv_cancel]
  rw [hker] at hrest
  have h0 := Abelianization.commutator_subset_ker M hrest
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hM1, ← ofAdd_zsmul, smul_eq_mul, mul_one,
    ofAdd_toAdd, mul_inv_eq_one] at h0
  exact h0

end Knot
