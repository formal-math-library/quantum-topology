import Canon.Lemmas.FloerTheory.PoincareFilling.Proofs.CalibrationSign
import Canon.Lemmas.FloerAnalysis.SpinCFour.Algebra
import Canon.Lemmas.Manifold3.EightResolution.LinkHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.EightResolution.Signature
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.CupSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SingularCohomology.IntegralClasses
import Canon.Lemmas.SingularCohomology.FreeRank

/-!
# The filling of the link of the `E₈` singularity is negative definite

The sublevel of the resolution has signature `±8` and its real classes relative to the boundary
span at most eight dimensions. The dual class of the central sphere has square `-2`, as the sign
of a calibration is one. So the signature is `-8`, the form is negative definite, and the second
Betti number is at least eight.

## Main results

* `FurtherProofs.DInvariant.AlgebraicTopology.IsHomologyFinite.finrank_real_le_finrank_int`: the
  real Betti number is at most the rank of integral cohomology.
* `FurtherProofs.DInvariant.Manifold3.EightResolution.Resolution.isNegativeDefinite_and_eight_le`:
  the filling. -/

open CategoryTheory Simplicial Opposite Set Topology Module AlgebraicTopology
  FurtherProofs.DInvariant.AlgebraicTopology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

/-- The integral dual of a finitely generated abelian group is finitely generated and free. -/
theorem finite_and_free_intDual (H : Type) [AddCommGroup H] [Module ℤ H] [Module.Finite ℤ H] :
    Module.Finite ℤ (H →ₗ[ℤ] ℤ) ∧ Module.Free ℤ (H →ₗ[ℤ] ℤ) := by
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' ℤ H
  have hinj : Function.Injective (π.dualMap) := π.dualMap_injective_of_surjective hπ
  have hfin : Module.Finite ℤ (H →ₗ[ℤ] ℤ) :=
    Module.Finite.of_injective (M := H →ₗ[ℤ] ℤ) π.dualMap hinj
  have : Module.IsTorsionFree ℤ (H →ₗ[ℤ] ℤ) :=
    hinj.moduleIsTorsionFree π.dualMap fun r x => map_smul π.dualMap r x
  exact ⟨hfin, Module.free_of_finite_type_torsion_free'⟩

/-- Real cohomology in a positive degree of a space with finitely generated homology has finite
dimension, at most the rank of integral cohomology. -/
theorem IsHomologyFinite.finrank_real_le_finrank_int {X : Type} [TopologicalSpace X] {N : ℕ}
    (h : IsHomologyFinite X N) (n : ℕ) :
    Module.Finite ℝ (singularCohomologyB ℝ X ℝ (n + 1)) ∧
      finrank ℝ (singularCohomologyB ℝ X ℝ (n + 1)) ≤
        finrank ℤ (singularCohomologyB ℤ X ℤ (n + 1)) := by
  set κ := singularCohomologyB.kronecker ℤ X ℤ (n + 1)
  set K := LinearMap.ker κ
  have hK : K ≤ Submodule.torsion ℤ _ := fun c hc => by
    obtain ⟨m, hm, hmc⟩ := exists_zsmul_eq_zero_of_kronecker_eq_zero (h.1 n) hc
    exact (Submodule.mem_torsion_iff c).2 ⟨⟨m, mem_nonZeroDivisors_of_ne_zero hm⟩, hmc⟩
  have hsurj : Function.Surjective κ := fun ψ => by
    obtain ⟨φ, hφ⟩ := exists_singularCocycleEval_eq ψ
    exact ⟨Submodule.Quotient.mk φ, hφ⟩
  have hfin := h.1 (n + 1)
  obtain ⟨hD, hF⟩ := finite_and_free_intDual (((singularHomologyFunctor (ModuleCat.{0} ℤ)
    (n + 1)).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))
  let e := LinearMap.quotKerEquivOfSurjective κ hsurj
  have : Module.Finite ℤ (singularCohomologyB ℤ X ℤ (n + 1) ⧸ K) := Module.Finite.equiv e.symm
  have : Module.Free ℤ (singularCohomologyB ℤ X ℤ (n + 1) ⧸ K) := Module.Free.of_equiv e.symm
  let b := Module.finBasis ℤ (singularCohomologyB ℤ X ℤ (n + 1) ⧸ K)
  choose v hv using fun i => K.mkQ_surjective (b i)
  have hspan : Submodule.span ℝ (range fun i => intClassMap X (n + 1) (v i)) = ⊤ := by
    refine top_le_iff.1 ((span_range_intClassMap hfin).ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨x, rfl⟩
    have hmem : x - ∑ i, b.repr (K.mkQ x) i • v i ∈ K := by
      rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
      simp only [map_zsmul, hv, b.sum_repr, sub_self]
    obtain ⟨m, hm, hmx⟩ := exists_zsmul_eq_zero_of_kronecker_eq_zero (h.1 n) hmem
    have h0 : intClassMap X (n + 1) (x - ∑ i, b.repr (K.mkQ x) i • v i) = 0 := by
      have hs := congrArg (intClassMap X (n + 1)) hmx
      rw [map_zsmul, map_zero, ← Int.cast_smul_eq_zsmul ℝ] at hs
      exact (smul_eq_zero.1 hs).resolve_left (Int.cast_ne_zero.2 hm)
    rw [map_sub, map_sum, sub_eq_zero] at h0
    rw [SetLike.mem_coe, h0]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  refine ⟨Module.Finite.of_surjective (Fintype.linearCombination ℝ
    fun i => intClassMap X (n + 1) (v i)) (LinearMap.range_eq_top.1 ?_), ?_⟩
  · rw [Fintype.range_linearCombination, hspan]
  calc finrank ℝ (singularCohomologyB ℝ X ℝ (n + 1))
      = finrank ℝ (Submodule.span ℝ (range fun i => intClassMap X (n + 1) (v i))) := by
        rw [hspan, finrank_top]
    _ ≤ Fintype.card (Fin _) := finrank_range_le_card _
    _ = finrank ℤ (singularCohomologyB ℤ X ℤ (n + 1)) := by
        rw [Fintype.card_fin, finrank_quotient_eq_of_le_torsion hK]

end FurtherProofs.DInvariant.AlgebraicTopology

namespace FurtherProofs.DInvariant.Manifold3

open FurtherProofs.DInvariant

namespace EightResolution

open _root_.Manifold3.EightResolution

namespace Resolution

variable (T : Resolution)

/-- The dual class of the central sphere has square minus two on a fundamental cycle of the
sublevel. -/
theorem exists_relativeCocycle_square_neg_two
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 3) T.boundaryLink)
    (j : W.carrier → T.stage.carrier) (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hinj : Function.Injective j) (hr : range j = {x | T.stage.rho x ≤ 1})
    (ho : ∀ w : W.carrier, W.orientation.PreservesAt T.stage.orientation j w)
    (hint : ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔ T.stage.rho (j w) < 1)
    {z : singularChain W.carrier 4}
    (hz : Manifold.IsFundamentalCycle W.orientation (n := 4) z) :
    ∃ φ : relativeCocycles ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2,
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z = -2 := by
  obtain ⟨C⟩ := exists_calibration
  set n : Node := none with hn
  have hnode : IsNode T.stage.m n := T.m_eq ▸ (isNode_eightNode 0 : IsNode bound (eightNode 0))
  obtain ⟨κ, hκ0, hκv, -, hκval⟩ := T.stage.exists_coreClass n C
  let jc : C(W.carrier, T.stage.carrier) := ⟨j, hj.continuous⟩
  have hbdry : ∀ w ∈ (𝓡∂ 4).boundary W.carrier, j w ∈ (T.stage.core n)ᶜ := by
    intro w hw hcore
    have hwint : (𝓡∂ 4).IsInteriorPoint w :=
      (hint w).2 (by rw [T.stage.rho_core hnode hcore]; norm_num)
    exact Set.disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 4)
      (M := W.carrier)) hwint hw
  set z' := singularChainPush 4 jc z with hz'
  have hzbd : singularChainBoundary T.stage.carrier 4 z' ∈
      singularChainsIn T.stage.carrier (T.stage.core n)ᶜ 3 := by
    rw [hz', singularChainBoundary_singularChainPush]
    exact singularChainPush_mem_singularChainsIn 3 jc hbdry hz.2.1
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have h0 : T.stage.rho (T.stage.sphere n (Ruled.inr 0)) = 0 :=
    T.stage.rho_core hnode (mem_image_of_mem _ (Ruled.inr_mem_zeroSection.2 rfl))
  obtain ⟨w₀, hw₀⟩ : T.stage.sphere n (Ruled.inr 0) ∈ range j := by
    rw [hr, mem_ofPred_eq, h0]
    norm_num
  have hw₀int : (𝓡∂ 4).IsInteriorPoint w₀ := (hint w₀).2 (by rw [hw₀, h0]; norm_num)
  have hzloc : Manifold.IsLocalCycleAt T.stage.orientation z'
      (T.stage.sphere n (Ruled.inr 0)) := by
    rw [← hw₀]
    exact Manifold.IsLocalCycleAt.push hfin jc hw₀int (T.stage.isInteriorPoint _)
      ((hj w₀).mdifferentiableAt (by simp)) (ho w₀) (fun y hy => hinj hy) (hz.2.2 w₀ hw₀int)
  -- the sign
  let ι := T.stage.sphereMap n
  have hι : IsOpenEmbedding ι := T.stage.isOpenEmbedding_sphere n
  obtain ⟨c, hc, w, u, hu, hw⟩ := exists_homologousRel_singularChainPush (K := Ruled.zeroSection)
    hι (T.stage.isCompact_core n).isClosed z' hzbd
  have : IsManifold (𝓡∂ 4) 1 Ruled := IsManifold.of_le (n := ∞) (by simp)
  have hx₀ : (Ruled.inr 0) ∈ Ruled.zeroSection := Ruled.inr_mem_zeroSection.2 rfl
  have hint₀ : (𝓡∂ 4).IsInteriorPoint (Ruled.inr 0 : Ruled) :=
    baseStage.isInteriorPoint (Ruled.inr 0)
  have hc₀ : Manifold.IsLocalCycleAt T.stage.orientation (singularChainPush 4 ι C.c₀)
      (ι (Ruled.inr 0)) :=
    Manifold.IsLocalCycleAt.push hfin ι hint₀
      (T.stage.isInteriorPoint _)
      ((T.stage.isLocalDiffeomorph_sphere n _).mdifferentiableAt (by simp))
      (T.stage.preserves_sphere n _) (fun y hy => T.stage.injective_sphere n hy)
      C.isLocalCycleAt_c₀
  have hsub : (ι '' Ruled.zeroSection)ᶜ ⊆ (ι '' {Ruled.inr 0})ᶜ :=
    compl_subset_compl.2 (image_mono (singleton_subset_iff.2 hx₀))
  have h1 : HomologousRel (ι '' {Ruled.inr 0})ᶜ z' (singularChainPush 4 ι c) :=
    ⟨w, u, singularChainsIn_mono hsub 4 hu, hw⟩
  have h2 : HomologousRel (ι '' {Ruled.inr 0})ᶜ z' (singularChainPush 4 ι C.c₀) := by
    rw [image_singleton]
    exact Manifold.IsLocalCycleAt.homologousRel hfin (T.stage.isInteriorPoint _) hzloc hc₀
  have h3 : HomologousRel (ι '' {Ruled.inr 0})ᶜ (singularChainPush 4 ι (c - C.c₀)) 0 := by
    rw [map_sub]
    have h4 := (h1.symm.trans h2).add (HomologousRel.refl _ (-singularChainPush 4 ι C.c₀))
    simpa [sub_eq_add_neg] using h4
  have hcc₀ : HomologousRel {Ruled.inr 0}ᶜ c C.c₀ :=
    (HomologousRel.of_sub (homologousRel_compl_of_singularChainPush hι
      (by rw [image_singleton]; exact isClosed_singleton) h3)).symm
  have hw1 := C.w_eq_one hc hcc₀
  refine ⟨⟨singularCochainMap ℝ ℝ 2 jc κ, mem_relativeCochains_iff_isVanishingOn.2
    ((hκv.singularCochainMap ℝ jc).mono fun w hw => hbdry w hw), by
      change singularCoboundary ℝ W.carrier ℝ 2 _ = 0
      rw [← singularCochainMap_singularCoboundary, hκ0, map_zero]⟩, ?_⟩
  change Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
    (singularCochainMap ℝ ℝ 2 jc κ) (singularCochainMap ℝ ℝ 2 jc κ)) z = -2
  rw [← singularCochainMap_cochainCup, linearCombination_singularCochainMap_eq, ← hz',
    (hκval z' hzbd hzloc).1, hw1, mul_one]

/-- **The filling is negative definite with second Betti number at least eight.** -/
theorem isNegativeDefinite_and_eight_le (hR : T.stage.IsRankBounded)
    (W : BordismB (BordismB.ClosedOrientedManifold.empty 3) T.boundaryLink)
    (j : W.carrier → T.stage.carrier) (hj : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ j)
    (hinj : Function.Injective j) (hr : range j = {x | T.stage.rho x ≤ 1})
    (ho : ∀ w : W.carrier, W.orientation.PreservesAt T.stage.orientation j w)
    (hint : ∀ w : W.carrier, (𝓡∂ 4).IsInteriorPoint w ↔ T.stage.rho (j w) < 1) :
    FloerAnalysis.IsNegativeDefinite W.orientation ∧
      8 ≤ finrank ℤ (singularCohomologyB ℤ W.carrier ℤ 2) := by
  have hM : ∀ c : singularChain T.Link 1, singularChainBoundary T.Link 1 c = 0 →
      ∃ (n : ℤ) (d : singularChain T.Link 2), n ≠ 0 ∧ singularChainBoundary T.Link 2 d = n • c :=
    fun c hc => by
      obtain ⟨d, hd⟩ := T.exists_boundary_eq_link hc
      exact ⟨1, d, one_ne_zero, by rw [hd, one_smul]⟩
  obtain ⟨k, hk, hs⟩ := T.exists_isSignature hR W j hj hinj hr ho hint hM
  obtain ⟨z, Q₁, hz, hQ₁, hsig⟩ := Manifold.isSignature_iff_exists_sigPos_sub_sigNeg.1 hs
  let Q : QuadraticForm ℝ (relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2) := Q₁
  have hQ : ∀ φ : relativeCocycles ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2,
      Q (Submodule.Quotient.mk φ) =
        Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2 φ.1 φ.1) z := hQ₁
  obtain ⟨hfd, hle⟩ := T.finrank_relativeCohomology_le hR W j hj.continuous hinj hr hM
  rw [← BordismB.boundary_eq_range_outEnd W] at hfd hle
  obtain ⟨φ₀, hφ₀⟩ := T.exists_relativeCocycle_square_neg_two W j hj hinj hr ho hint
    (z := z) hz
  have hneg : 1 ≤ sigNeg Q := by
    set x : relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2 :=
      Submodule.Quotient.mk φ₀
    have hx : Q x = -2 := (hQ φ₀).trans hφ₀
    have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hx; norm_num at hx
    rw [← finrank_span_singleton (K := ℝ) hx0]
    refine le_sigNeg_of_negDef Q fun y hy => ?_
    obtain ⟨y, hyx⟩ := y
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hyx
    have ha : a ≠ 0 := fun h => hy (Subtype.ext (by simp [h]))
    simp only [QuadraticMap.restrict_apply, neg_apply, QuadraticMap.map_smul, hx, smul_eq_mul]
    nlinarith [mul_self_pos.2 ha]
  have hsig' : (8 : ℤ) * k = (sigPos Q : ℤ) - (sigNeg Q : ℤ) := hsig
  have hp := sigPos_le_finrank Q
  have hn : sigNeg Q ≤ finrank ℝ (relativeCohomology ℝ W.carrier ℝ
      ((𝓡∂ 4).boundary W.carrier) 2) := sigPos_le_finrank (-Q)
  obtain rfl : k = -1 := hk.resolve_left fun h => by omega
  have hdim : finrank ℝ (relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2) = 8 := by
    omega
  have hdef : ∀ x, x ≠ 0 → Q x < 0 := by
    obtain ⟨V, hV, hVneg⟩ := exists_finrank_eq_sigNeg_and_negDef Q
    have htop : V = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
    intro x hx
    have h := hVneg ⟨x, by rw [htop]; exact Submodule.mem_top⟩
      (fun h => hx (congrArg Subtype.val h))
    simp only [QuadraticMap.restrict_apply, neg_apply] at h
    linarith
  refine ⟨⟨⟨z, hz⟩, fun a ha q hq => ?_⟩, ?_⟩
  · obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨z₁, hz₁, hval⟩ := hq.eq_cupValue
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℝ)
      (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    let φR : relativeCocycles ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2 :=
      ⟨_, FloerAnalysis.realCochain_mem_relativeCocycles φ.2⟩
    have hne : (Submodule.Quotient.mk φR :
        relativeCohomology ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2) ≠ 0 := by
      intro h
      obtain ⟨χ, hχ, hχeq⟩ := (Submodule.Quotient.mk_eq_zero _).1 h
      apply ha
      refine (Submodule.Quotient.mk_eq_zero _).2 ⟨fun σ => π (χ σ), ?_, funext fun σ => ?_⟩
      · refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
        rw [mem_relativeCochains_iff_forall.1 hχ σ hσ, map_zero]
      · have hπ1 : π ((φ.1 σ : ℚ) : ℝ) = φ.1 σ := DFunLike.congr_fun hπ (φ.1 σ)
        have he := congrArg π (congrFun hχeq σ)
        simp only [singularCoboundary_apply_eq_sum, map_sum, map_zsmul] at he ⊢
        exact he.trans hπ1
    have hlt := hdef _ hne
    rw [hQ, ← FloerAnalysis.cast_cupValue φ.1 z] at hlt
    rw [← hval φ rfl]
    have e : FloerAnalysis.cupValue φ.1 z = FloerAnalysis.cupValue φ.1 z₁ :=
      FloerAnalysis.cupValue_eq_of_mk_eq hz hz₁ (φ := φ) (φ' := φ) rfl
    rw [← e]
    exact_mod_cast hlt
  · obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) W.carrier
    obtain ⟨hfinR, hrank⟩ := AlgebraicTopology.IsHomologyFinite.finrank_real_le_finrank_int hN 1
    refine le_trans ?_ hrank
    rw [← hdim]
    refine LinearMap.finrank_le_finrank_of_injective
      (f := relativeCohomology.forget ℝ W.carrier ℝ ((𝓡∂ 4).boundary W.carrier) 2)
      ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    by_contra hne
    have hlt := hdef _ hne
    obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ.1 (singularCohomologyB.mk_eq_zero_iff.1 hx)
    have hv : IsVanishingOn φ.1 ((𝓡∂ 4).boundary W.carrier) :=
      mem_relativeCochains_iff_isVanishingOn.1 φ.2.1
    have h0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 2 2
        (singularCoboundary ℝ W.carrier ℝ 1 χ) φ.1) z = 0 :=
      Manifold.IntersectionForm.linearCombination_cochainCupAux_coboundary_left
        (S := (𝓡∂ 4).boundary W.carrier) (p := 1) (q := 2) (N := 4) rfl hz.2.1 χ φ.2.2
        (hv.cochainCupAux_right (LinearMap.mul ℝ ℝ) 1 (1 + 2) χ)
    rw [show singularCoboundary ℝ W.carrier ℝ 1 χ = φ.1 from hχ] at h0
    rw [hQ, h0] at hlt
    exact lt_irrefl _ hlt

end Resolution

end EightResolution

end FurtherProofs.DInvariant.Manifold3
