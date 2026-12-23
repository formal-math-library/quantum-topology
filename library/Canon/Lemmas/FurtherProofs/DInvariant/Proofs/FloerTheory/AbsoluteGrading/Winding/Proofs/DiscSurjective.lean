import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Marking.Puncture
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Winding.Proofs.DiscFixing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Winding.Proofs.DiscReading

/-!
# Surjectivity of the reading

In positive genus every element of the stabiliser of the surface word is, up to a power of the
conjugation by the word, the reading of a diffeomorphism that fixes a given disc.

Route: the surface is charted over `ℝ²`, an automorphism is induced on the closed surface by a
diffeomorphism fixing the disc, and the reading of this one differs from it by an automorphism
trivial on the closed surface.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_reading_eq_mul_zpow`: the theorem.
-/

open Set Function Metric Topology FundamentalGroup

open FiniteTypeFoundations FurtherProofs.DInvariant.FiniteTypeFoundations
  FiniteTypeFoundations.MoritaCore FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

/-- The loops off the centre of a disc fill the space. -/
theorem surjective_map_compl_centre {N : Type*} [TopologicalSpace N] [T2Space N]
    {D : EuclideanSpace ℝ (Fin 2) → N} (hD : IsOpenEmbedding D)
    [PathConnectedSpace ↥({D 0}ᶜ : Set N)] (x : ↥({D 0}ᶜ : Set N)) (hx : (x : N) ∉ D '' ball 0 1) :
    Surjective (map (inclCentre D) x) := by
  let ι : C(↥((D '' ball 0 1)ᶜ : Set N), N) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨ι', r, hι', hr, -, -, -⟩ :=
    exists_retraction_compl_centre hD ι IsEmbedding.subtypeVal Subtype.range_coe
  have : PathConnectedSpace ↥((D '' ball 0 1)ᶜ : Set N) :=
    Surjective.pathConnectedSpace (f := r) (fun a => ⟨ι' a, hr a⟩) r.continuous
  obtain ⟨y, rfl⟩ : ∃ y, ι' y = x := ⟨⟨x, hx⟩, Subtype.ext (hι' _)⟩
  intro b
  have e : ⇑((inclCentre D).comp ι') = Subtype.val := funext hι'
  obtain ⟨a, ha⟩ := Surface.map_surjective_of_compl_disc D hD ((inclCentre D).comp ι')
    (e ▸ IsEmbedding.subtypeVal) (by rw [e, Subtype.range_coe]) y b
  exact ⟨map ι' _ a, (map_comp_apply (inclCentre D) ι' _ a).symm.trans ha⟩

/-- An automorphism fixing the surface word that is trivial on the closed surface is a power of the
conjugation by the word, in positive genus. -/
theorem mem_zpowers_relatorConj_of_trivial_mod {g : ℕ} (hg : 0 < g) (θ : wordStabilizer g)
    (hθ : ∀ u, (θ : Aut g) u * u⁻¹ ∈ Subgroup.normalClosure {Surface.surfaceRelator g}) :
    θ ∈ Subgroup.zpowers (relatorConj g) := by
  obtain rfl | hg : g = 1 ∨ 2 ≤ g := by omega
  · refine JohnsonKernel.mem_zpowers_relatorConj_of_classMatrix_eq_one ?_ ?_
    · rw [eq_top_of_twists_one _ (Subgroup.subset_closure (Or.inl rfl))
        (Subgroup.subset_closure (Or.inr rfl))]
      exact Subgroup.mem_top θ
    · have hcl : ∀ y ∈ Subgroup.normalClosure {Surface.surfaceRelator 1}, cl y = 0 := fun y hy => by
        let Φ : FreeGroup (Fin 1 ⊕ Fin 1) →* Multiplicative (Vec 1) :=
          MonoidHom.mk' (fun y => Multiplicative.ofAdd (cl y)) fun y z => by rw [cl_mul, ofAdd_add]
        have hle : Subgroup.normalClosure {Surface.surfaceRelator 1} ≤ Φ.ker :=
          Subgroup.normalClosure_le_normal (singleton_subset_iff.2
            (congrArg Multiplicative.ofAdd cl_surfaceRelator))
        exact Multiplicative.ofAdd.injective (MonoidHom.mem_ker.1 (hle hy))
      ext p a
      have h := congrFun (hcl _ (hθ (FreeGroup.of a))) p
      simp only [cl_mul, cl_inv, cl_of, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at h
      show cl ((θ : Aut 1) (FreeGroup.of a)) p = _
      rw [add_neg_eq_zero.1 h]
      simp [Matrix.one_apply, Pi.single_apply]
  · exact JohnsonKernel.mem_zpowers_relatorConj_of_trivial hg θ hθ

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {D : EuclideanSpace ℝ (Fin 2) → S} {g : ℕ}

/-- **Every automorphism is read**, up to a power of the conjugation by the surface word. -/
theorem exists_reading_eq_mul_zpow (hg : 0 < g) (hS : Surface.IsOfType S g 0 0)
    (hD : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ D) (hinj : Injective D)
    (hbij : ∀ v, Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) D v))
    {rim : C(Circle, ↥({D 0}ᶜ : Set S))} (hrim : ∀ u, (rim u : S) = D (Surface.circlePlane u))
    (E : FundamentalGroup ↥({D 0}ᶜ : Set S) (rim 1) ≃* FreeGroup (Fin g ⊕ Fin g))
    (hrel : E (FundamentalGroup.circleClass rim) = Surface.surfaceRelator g)
    (x : wordStabilizer g) :
    ∃ (s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (hs : EqOn s id (D '' closedBall 0 1)),
      s ∈ fixedSubgroup S (D '' closedBall 0 1) ∧ ∃ k : ℤ,
        reading E hrel ⟨s.toHomeomorph, mem_rimFixing_of_eqOn hrim hs⟩ = x * relatorConj g ^ k := by
  have := hS.connectedSpace
  have hoD := isOpenEmbedding_discPlane hD hinj hbij
  have := pathConnectedSpace_compl_centre (D := D) hS
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := .of_le (n := ∞) (by simp)
  -- the surface charted over the Euclidean plane
  obtain ⟨X, _, _, _, ⟨d⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace 𝓘(ℝ, ℂ)
    Complex.finrank_real_complex ∞ S
  have : IsManifold (𝓡 2) 1 X := .of_le (n := ∞) (by simp)
  have : T2Space X := d.toHomeomorph.t2Space
  obtain ⟨oS, -⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S
  let Sg : Surface.ClosedOriented X g :=
    ⟨(Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp) oS d).exists.choose,
      hS.of_homeomorph d.toHomeomorph⟩
  set L := Complex.orthonormalBasisOneI.repr
  set e : ℂ → X := fun ζ => d (D (L ζ)) with he
  have hei : Injective e := d.injective.comp (hinj.comp L.injective)
  have hL : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ L := L.toContinuousLinearEquiv.contDiff.contMDiff
  have hes : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e := d.contMDiff.comp (hD.comp hL)
  have hed : ∀ ζ, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e ζ) := fun ζ => by
    have h1 := mfderiv_comp ζ ((hD.mdifferentiable (by simp)) (L ζ))
      ((hL.mdifferentiable (by simp)) ζ)
    have h2 := mfderiv_comp ζ ((d.mdifferentiable (by simp)) _)
      (((hD.comp hL).mdifferentiable (by simp)) ζ)
    rw [show e = ⇑d ∘ (D ∘ ⇑L) from rfl, h2, h1]
    refine ((d.mfderivToContinuousLinearEquiv (by simp) _).bijective.comp ?_)
    refine (hbij _).comp ?_
    rw [mfderiv_eq_fderiv]
    show Bijective (fderiv ℝ L.toContinuousLinearEquiv ζ)
    rw [ContinuousLinearEquiv.fderiv]
    exact L.toContinuousLinearEquiv.bijective
  -- the loops of the closed surface at the image of the centre
  set ι : C(↥({D 0}ᶜ : Set S), X) := ⟨fun y => d y, d.continuous.comp continuous_subtype_val⟩
  let p : Path (ι (rim 1)) (e 0) :=
    { toFun := fun t => e ((1 - t : ℝ) : ℂ)
      continuous_toFun := hes.continuous.comp (by fun_prop)
      source' := by
        show d (D (L _)) = d (rim 1 : S)
        rw [hrim, circlePlane_eq_repr]
        simp [L]
      target' := by simp }
  set η : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup X (e 0) :=
    (fundamentalGroupMulEquivOfPath p).toMonoidHom.comp
      ((map ι (rim 1)).comp E.symm.toMonoidHom) with hη
  have hιd : ∀ a, map ι (rim 1) a =
      map (d.toHomeomorph : C(S, X)) _ (map (inclCentre D) (rim 1) a) := fun a =>
    map_comp_apply (d.toHomeomorph : C(S, X)) (inclCentre D) (rim 1) a
  have hnot : (rim 1 : S) ∉ D '' ball 0 1 := by
    rintro ⟨v, hv, e'⟩
    rw [hrim] at e'
    rw [hinj e', mem_ball_zero_iff, Surface.norm_circlePlane] at hv
    exact lt_irrefl _ hv
  have hsurj : Surjective η := fun b => by
    obtain ⟨b, rfl⟩ := (fundamentalGroupMulEquivOfPath p).surjective b
    obtain ⟨c, rfl⟩ := (map_homeomorph_bijective d.toHomeomorph _).2 b
    obtain ⟨a, rfl⟩ := surjective_map_compl_centre hoD (rim 1) hnot c
    refine ⟨E a, ?_⟩
    show fundamentalGroupMulEquivOfPath p (map ι (rim 1) (E.symm (E a))) = _
    rw [E.symm_apply_apply, hιd]
    rfl
  have hker : η.ker = Subgroup.normalClosure {Surface.surfaceRelator g} := by
    ext w
    rw [← hrel, show ({E (FundamentalGroup.circleClass rim)} : Set _) =
      E.toMonoidHom '' {FundamentalGroup.circleClass rim} from image_singleton.symm,
      ← Subgroup.map_normalClosure _ _ E.surjective, ← ker_map_compl_centre hoD hrim,
      Subgroup.mem_map_equiv, MonoidHom.mem_ker, MonoidHom.mem_ker]
    show fundamentalGroupMulEquivOfPath p (map ι (rim 1) (E.symm w)) = 1 ↔ _
    rw [MulEquiv.map_eq_one_iff, hιd]
    exact map_eq_one_iff _ (map_homeomorph_bijective d.toHomeomorph _).1
  -- the diffeomorphism
  obtain ⟨F, hFd, r, hr, hFr, hF⟩ :=
    exists_diffeo_fixing_disc Sg hg hei hes hed hsurj hker x
  let FX : X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X :=
    ⟨F.toEquiv, Surface.contMDiff_of_mem_diffeoGroup hFd,
      Surface.contMDiff_symm_of_mem_diffeoGroup hFd⟩
  let s : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S := (d.trans FX).trans d.symm
  have hFe : ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, F (d (D v)) = d (D v) := by
    intro v hv
    have := hFr (L.symm v) (mem_ball_zero_iff.2 (by
      rw [L.symm.norm_map]
      exact (mem_closedBall_zero_iff.1 hv).trans_lt hr))
    simpa [he] using this
  have hs : EqOn s id (D '' closedBall 0 1) := by
    rintro _ ⟨v, hv, rfl⟩
    show d.symm (F (d (D v))) = D v
    rw [hFe v hv, d.symm_apply_apply]
  refine ⟨s, hs, mem_fixedSubgroup_of_eqOn (p := D 0) (Filter.mem_of_superset
    (hoD.isOpenMap.image_mem_nhds (ball_mem_nhds 0 one_pos))
    (image_mono ball_subset_closedBall)) hs, ?_⟩
  set Φ : rimFixing (D 0) rim := ⟨s.toHomeomorph, mem_rimFixing_of_eqOn hrim hs⟩
  set β := reading E hrel Φ
  -- it agrees with the automorphism on the closed surface
  have hF0 : F (e 0) = e 0 := hFr 0 (mem_ball_self (by linarith))
  have hηβ : ∀ w, η ((β : Aut g) w) = η ((x : Aut g) w) := fun w => by
    let F' : C(X, X) := F
    let P : C(↥({D 0}ᶜ : Set S), ↥({D 0}ᶜ : Set S)) := ⟨punctured Φ, (punctured Φ).continuous⟩
    have h1 : F'.comp ι = ι.comp P := ContinuousMap.ext fun y => by
      show F (d y) = d (d.symm (F (d y)))
      rw [d.apply_symm_apply]
    have hx₁ : F' (ι (rim 1)) = ι (rim 1) :=
      (DFunLike.congr_fun h1 (rim 1)).trans (congrArg ι (punctured_rim Φ 1))
    have hP : P (rim 1) = rim 1 := punctured_rim Φ 1
    have hL' := DFunLike.congr_fun (mapOfEq_comp ι F' (rfl : ι (rim 1) = ι (rim 1)) hx₁ hx₁)
      (E.symm w)
    have hR := DFunLike.congr_fun (mapOfEq_comp P ι hP (rfl : ι (rim 1) = ι (rim 1))
      (congrArg ι hP)) (E.symm w)
    rw [MonoidHom.comp_apply, mapOfEq_rfl_apply] at hL' hR
    have hβ : E.symm ((β : Aut g) w) = mapOfEq P hP (E.symm w) := by
      rw [MulEquiv.symm_apply_eq, ← reading_apply E hrel Φ, E.apply_symm_apply]
    rw [← hF hF0]
    show fundamentalGroupMulEquivOfPath p (map ι (rim 1) (E.symm ((β : Aut g) w))) =
      mapOfEq F' hF0 (fundamentalGroupMulEquivOfPath p (map ι (rim 1) (E.symm w)))
    rw [hβ, hR, ← mapOfEq_congr h1 hx₁ _ _, ← hL']
    refine MoritaCore.mapOfEq_mulEquivOfPath F' hx₁ hF0 p (fun t => hFr _ ?_) _
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [t.2.2])]
    linarith [t.2.1]
  have htriv : ∀ u, ((x⁻¹ * β : wordStabilizer g) : Aut g) u * u⁻¹ ∈
      Subgroup.normalClosure {Surface.surfaceRelator g} := fun u => by
    have h : (QuotientGroup.mk ((β : Aut g) u) : _ ⧸ JohnsonKernel.wordClosure g) =
        QuotientGroup.mk ((x : Aut g) u) := by
      rw [QuotientGroup.eq, JohnsonKernel.wordClosure, ← hker, MonoidHom.mem_ker, map_mul,
        map_inv, hηβ, inv_mul_cancel]
    have h' := JohnsonKernel.mk_apply_congr x⁻¹ h
    rw [InvMemClass.coe_inv, MulAut.inv_apply_self] at h'
    show _ ∈ JohnsonKernel.wordClosure g
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      mul_inv_eq_one, Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.mul_apply]
    exact h'
  obtain ⟨j, hj⟩ := mem_zpowers_relatorConj_of_trivial_mod hg _ htriv
  exact ⟨j, by rw [show relatorConj g ^ j = x⁻¹ * β from hj, mul_inv_cancel_left]⟩

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
