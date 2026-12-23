import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.GroupHomology.TrivialRep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.MeyerCocycle.Proofs.IntersectionForm
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Algebra.MeyerChainValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.ChainHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Relations.ModelNeighbourhood
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Transport
import Canon.Lemmas.Surface.MeyerFormSignature

/-!
# The chain value of Meyer's cocycle

In a symplectic basis of a closed oriented surface the twists about a configuration act on first
homology as the transvections along a chain of classes: a homeomorphism carries the standard
configuration to the given one, and the form it pulls back is kept by the standard transvections,
so it is plus or minus the standard form.  Hence the chain value of Meyer's cocycle is `4` or `-4`.

## Main results

* `FurtherProofs.DInvariant.Surface.Wajnryb.exists_linearMap_twist`: the action of the twists.
* `FurtherProofs.DInvariant.Surface.Wajnryb.chainValue_meyerCocycle`: the chain value.
-/

open CategoryTheory AlgebraicTopology Function Module

open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherProofs.DInvariant.Surface.Wajnryb

open _root_.Surface _root_.Surface.Wajnryb

open FurtherProofs.DInvariant

open Surface.Chain

open FurtherProofs.DInvariant.Surface.Wajnryb.MeyerValue (ActsAs curveVec chainGram combo)

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ} (Sg : ClosedOriented S g) (hg : 3 ≤ g)
  {c : ℕ → Set S} {d N : Set S} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
  (hN : IsWajnrybNeighbourhood g c d N)
  {T : Fin (2 * g + 1) → HomeoMod Sg.orientation (∅ : Set S)}
  (hT : ∀ i : Fin (2 * g + 1), IsLeftDehnTwist Sg.orientation (c i) (T i))

include hg hc hN hT

/-- A homeomorphism from the standard surface carries twists of the standard configuration to
those of the configuration. -/
theorem exists_homeomorph_model :
    ∃ (D : Canon.StandardSurface.TwistPairs g) (h : Canon.HandlebodyProfile.Surface g ≃ₜ S)
      (hh : (Canon.StandardSurface.closedOriented g).orientation.HomeomorphPreserves
        Sg.orientation h),
      ∀ i ≤ 2 * g, homeoModEquiv hh (D.twist i) = T (Fin.ofNat _ i) := by
  have := Sg.isOfType.compactSpace
  obtain ⟨C, D', N₀, hN₀, hC, -⟩ :=
    Canon.StandardSurface.exists_isChainNeighbourhood_stdCurve hg
  obtain ⟨D⟩ := Canon.StandardSurface.exists_twistPairs (g := g) (by omega)
  set M := Canon.StandardSurface.closedOriented g
  have hstd := Canon.StandardSurface.isCurveChain_stdCurve (g := g) (by omega)
  set c₀ := update (Canon.StandardSurface.stdCurve g) 0 C
  have hc₀ : IsCurveChain fun i : Fin (2 * g) => c₀ (i + 1) := by
    simpa only [c₀, update_of_ne (Nat.succ_ne_zero _)] using hstd
  obtain ⟨h, hh, him, h0, -⟩ := M.exists_homeomorph_configuration Sg (by omega) hc₀ hN₀ hc hN
  refine ⟨D, h, hh, fun i hi => ?_⟩
  have hi' : ((Fin.ofNat (2 * g + 1) i : Fin (2 * g + 1)) : ℕ) = i := by
    simp [Fin.ofNat, Nat.mod_eq_of_lt (show i < 2 * g + 1 by omega)]
  have hTi : IsLeftDehnTwist Sg.orientation (c i) (T (Fin.ofNat _ i)) := by
    simpa only [hi'] using hT (Fin.ofNat _ i)
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · have ht : IsLeftDehnTwist M.orientation (c₀ 0) (D.twist 0) := by
      rw [show c₀ 0 = C from update_self _ _ _]
      exact (D.isLeftDehnTwist 0 hi).of_isotopic hC.symm
    exact (ht.transport hh).eq_of_isotopic hTi h0
  · have ht : IsLeftDehnTwist M.orientation (c₀ i) (D.twist i) := by
      rw [show c₀ i = _ from update_of_ne (by omega) _ _]
      exact D.isLeftDehnTwist i hi
    refine (ht.transport hh).eq_of_isotopic hTi ?_
    rw [him i hpos hi]
    exact .refl _

/-- **The twists on first homology.**  There are coordinates of `H₁(S; ℤ)` in which the twists of
the configuration act as the transvections along the chain. -/
theorem exists_linearMap_twist :
    ∃ L : (Fin g ⊕ Fin g → ℤ) →ₗ[ℤ] (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)),
      Surjective L ∧ ∀ i ≤ 2 * g, ∀ v,
        HomeoMod.homologyAction Sg.orientation (T (Fin.ofNat _ i)) (L v) =
          L (Surface.Chain.twist ℤ g i v) := by
  obtain ⟨D, h, hh, hE⟩ := exists_homeomorph_model Sg hg hc hN hT
  let B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
  obtain ⟨Φ, e, hΦ, he⟩ := Canon.StandardSurface.exists_homologyChart (g := g)
    (B₀ := B₀) ULift.moduleEquiv
  let F := (singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj B₀
  let L := (F.mapIso (TopCat.isoOfHomeo (X := TopCat.of _)
    (Y := TopCat.of S) h)).hom.hom.toAddMonoidHom.comp e.toAddMonoidHom
  refine ⟨⟨⟨L, map_add L⟩,
    fun m v => (map_zsmul L m v).trans (int_smul_eq_zsmul _ _ _).symm⟩, ?_, fun i hi v => ?_⟩
  · exact ((ModuleCat.epi_iff_surjective _).1
      (inferInstance : Epi (F.mapIso (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of S) h)).hom)).comp e.surjective
  · obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective (D.twist i)
    let f' : Canon.HandlebodyProfile.Surface g ≃ₜ Canon.HandlebodyProfile.Surface g := f.1
    let k : C(Canon.HandlebodyProfile.Surface g, S) := h
    let conj : C(S, S) := (homeoGroupEquiv hh f : S ≃ₜ S)
    have hk : conj.comp k = k.comp f' := ContinuousMap.ext fun z =>
      congrArg h (congrArg f' (h.symm_apply_apply z))
    have hcomm : F.map (TopCat.ofHom k) ≫ F.map (TopCat.ofHom conj) =
        F.map (TopCat.ofHom (f' : C(_, _))) ≫ F.map (TopCat.ofHom k) := by
      rw [← F.map_comp, ← F.map_comp, ← TopCat.ofHom_comp, ← TopCat.ofHom_comp, hk]
    rw [← hE i hi, ← hf]
    have h1 := congrArg (F.map (TopCat.ofHom k)).hom.toFun
      (D.map_homologyChart (B₀ := B₀) ULift.moduleEquiv hΦ he (by omega) hi hf v)
    exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomm) (e v)).trans h1

/-- **The chain value of Meyer's cocycle** in a symplectic basis is `4` or `-4`. -/
theorem chainValue_meyerCocycle
    {b : Basis (Fin g ⊕ Fin g) ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S))}
    (hb : IsSymplecticBasis Sg.orientation b) (R : Wajnryb.Relations g fun i => T (Fin.ofNat _ i))
    (hτ : HomeoMod.homologySignature Sg.orientation b ∈ groupCohomology.cocycles₂
      (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ R.chainValue (GroupHomologyTwo.cocycleOfRep (RingEquiv.refl ℤ)
      ⟨HomeoMod.homologySignature Sg.orientation b, hτ⟩) = 4 * s := by
  obtain ⟨L, hLsurj, hL⟩ := exists_linearMap_twist Sg hg hc hN hT
  have hmat := Sg.toMatrix_homologyAction_mem_symplecticGroup hb
  obtain ⟨Q, hQ, hval⟩ := hb
  -- the pulled back form is a multiple of the standard one
  have hQalt : ∀ x, Q x x = 0 := fun x => by
    have h := hQ.apply_comm x x
    norm_num at h
    omega
  have hform : ∀ i, 1 ≤ i → i ≤ 2 * g → ∀ v w, Q.compl₁₂ L L (Surface.Chain.twist ℤ g i v)
      (Surface.Chain.twist ℤ g i w) = Q.compl₁₂ L L v w := fun i _ hi v w => by
    rw [LinearMap.compl₁₂_apply, LinearMap.compl₁₂_apply, ← hL i hi, ← hL i hi,
      Sg.apply_homologyAction hQ]
  have hB := eq_smul_form (by omega) (Q.compl₁₂ L L) (fun v => hQalt (L v)) hform
  set t : ℤ := Q.compl₁₂ L L (round ℤ g 0) (across ℤ g 0)
  have hQL : ∀ v w, Q (L v) (L w) = t * form ℤ g v w := fun v w =>
    LinearMap.congr_fun₂ hB v w
  have ht : t = 1 ∨ t = -1 := by
    obtain ⟨v, hv⟩ := hLsurj (b (.inl ⟨0, by omega⟩))
    obtain ⟨w, hw⟩ := hLsurj (b (.inr ⟨0, by omega⟩))
    refine Int.eq_one_or_neg_one_of_mul_eq_one (v := form ℤ g v w) ?_
    rw [← hQL, hv, hw, hval]
    simp [Matrix.J]
  have htt : t * t = 1 := by rcases ht with ht | ht <;> rw [ht] <;> norm_num
  -- coordinates
  let crd : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of S)) → Fin g ⊕ Fin g → ℝ :=
    fun x k => (b.repr x k : ℝ)
  have hω : ∀ x y, Matrix.meyerSymplecticForm (Fin g) (crd x) (crd y) = (Q x y : ℝ) := by
    intro x y
    have hG : LinearMap.BilinForm.toMatrix b Q = -Matrix.J (Fin g) ℤ := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, hval, Matrix.neg_apply]
    have hJ : ∀ i j, (((-Matrix.J (Fin g) ℤ) i j : ℤ) : ℝ) = (-Matrix.J (Fin g) ℝ) i j := by
      rintro (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
    rw [LinearMap.BilinForm.apply_eq_dotProduct_toMatrix_mulVec b Q x y, hG,
      Matrix.meyerSymplecticForm, Matrix.toBilin'_apply']
    simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul, hJ, crd]
  let ρ := (Matrix.linearEquivHom (Fin g ⊕ Fin g)).comp (realHomologyMatrix Sg.orientation b)
  have hρ : ∀ φ x, ρ φ (crd x) = crd (HomeoMod.homologyAction Sg.orientation φ x) := by
    intro φ x
    funext k
    show (_ *ᵥ crd x) k = ((b.repr (HomeoMod.homologyAction Sg.orientation φ x) k : ℤ) : ℝ)
    rw [← LinearMap.toMatrix_mulVec_repr b b]
    exact ((Int.castRingHom ℝ).map_mulVec _ _ k).symm
  let u : ℕ → Fin g ⊕ Fin g → ℝ := fun i => crd (L (vector ℤ g i))
  have hu : ∀ i j, Matrix.meyerSymplecticForm (Fin g) (u i) (u j) =
      ((t * form ℤ g (vector ℤ g i) (vector ℤ g j) : ℤ) : ℝ) := fun i j => by
    rw [hω, hQL]
  have hact : ∀ i ≤ 2 * g, ∀ X, ρ (T (Fin.ofNat _ i)) X =
      X + ((t : ℝ) * Matrix.meyerSymplecticForm (Fin g) (u i) X) • u i := by
    intro i hi X
    suffices h : (ρ (T (Fin.ofNat _ i))).toLinearMap = LinearMap.id +
        ((t : ℝ) • Matrix.meyerSymplecticForm (Fin g) (u i)).smulRight (u i) from
      LinearMap.congr_fun h X
    refine (Pi.basisFun ℝ (Fin g ⊕ Fin g)).ext fun j => ?_
    have hj : Pi.basisFun ℝ (Fin g ⊕ Fin g) j = crd (b j) := by
      funext k
      simp [crd, Pi.single_apply, Finsupp.single_apply, eq_comm]
    obtain ⟨v, hv⟩ := hLsurj (b j)
    rw [hj, ← hv]
    show ρ (T (Fin.ofNat _ i)) (crd (L v)) =
      crd (L v) + ((t : ℝ) * Matrix.meyerSymplecticForm (Fin g) (u i) (crd (L v))) • u i
    rw [hρ, hL i hi, hω, hQL, twist_apply, map_add, map_zsmul]
    funext k
    simp only [crd, u, map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul]
    linear_combination
      -((form ℤ g (vector ℤ g i) v : ℝ) * ((b.repr (L (vector ℤ g i)) k : ℤ) : ℝ)) *
        (by exact_mod_cast htt : (t : ℝ) * t = 1)
  -- signs along the chain
  set s : ℤ := -t
  have hss : s * s = 1 := by rw [neg_mul_neg, htt]
  have hsq : ∀ n : ℕ, s ^ n * s ^ n = 1 := fun n => by rw [← mul_pow, hss, one_pow]
  refine ⟨s, by omega, R.chainValue_meyer
    (v := fun j : Fin 6 => ((s ^ (j : ℕ) : ℤ) : ℝ) • u (j + 1))
    Matrix.meyerSymplecticForm_isAlt Matrix.meyerSymplecticForm_nondegenerate ρ
    (meyerSymplecticForm_realHomologyMatrix hmat) (fun i j => ?_) (by omega) (fun i hi X => ?_)
    _ fun φ ψ => ?_⟩
  · have hi := i.isLt
    have hj := j.isLt
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hu]
    rw [← Int.cast_mul, ← Int.cast_mul, Int.cast_inj]
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · by_cases h' : (i : ℕ) + 1 = j
      · rw [chainGram, if_pos h', ← h', form_vector_succ (by omega) (by omega), pow_succ]
        linear_combination (s ^ (i : ℕ)) * (s ^ (i : ℕ)) * hss + hsq i
      · rw [chainGram, if_neg h', if_neg (by omega),
          form_vector_eq_zero (by omega) (by omega) (by omega)]
        simp
    · rw [chainGram, if_neg (by omega), if_neg (by omega), h, form_isAlt.self_eq_zero]
      simp
    · by_cases h' : (j : ℕ) + 1 = i
      · rw [chainGram, if_neg (by omega), if_pos h', ← h', ← form_isAlt.neg_eq,
          form_vector_succ (by omega) (by omega), pow_succ]
        linear_combination -((s ^ (j : ℕ)) * (s ^ (j : ℕ))) * hss - hsq j
      · rw [chainGram, if_neg (by omega), if_neg h', ← form_isAlt.neg_eq,
          form_vector_eq_zero (by omega) (by omega) (by omega)]
        simp
  · obtain ⟨r, hr, hcombo⟩ : ∃ r : ℝ, r * r = 1 ∧
        combo (fun j : Fin 6 => ((s ^ (j : ℕ) : ℤ) : ℝ) • u (j + 1)) (curveVec i) = r • u i := by
      rcases i with _ | i
      · refine ⟨1, one_mul 1, ?_⟩
        have h2 : (s : ℝ) ^ 2 = 1 := by rw [← Int.cast_pow, sq, hss, Int.cast_one]
        funext k
        simp [combo, curveVec, Fin.sum_univ_succ, h2, u, crd, vector_zero, Pi.add_apply]
      · refine ⟨((s ^ i : ℤ) : ℝ), by rw [← Int.cast_mul, ← mul_pow, hss, one_pow, Int.cast_one], ?_⟩
        have hi6 : i < 6 := by omega
        interval_cases i <;> simp [combo, curveVec, Fin.sum_univ_succ]
    rw [hcombo, hact i (by omega), map_smul, smul_eq_mul, smul_smul,
      ← Matrix.meyerSymplecticForm_isAlt.neg_eq (u i) X]
    congr 1
    congr 1
    push_cast [s]
    linear_combination -(t : ℝ) * Matrix.meyerSymplecticForm (Fin g) (u i) X * hr
  · exact meyerSignature_eq_meyerFormSig hmat _ _

end FurtherProofs.DInvariant.Surface.Wajnryb

end
