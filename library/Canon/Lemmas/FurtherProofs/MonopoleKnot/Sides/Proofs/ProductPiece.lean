/-
The product of a surface and an interval as a sutured manifold.
-/
import Canon.Bridge.Proofs.Manifold.EulerCharacteristic
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CompressionDisc
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSide
import Canon.Bridge.Proofs.Sutured.PieceBridge.OfSideBalanced
import Canon.Lemmas.GaugeAnalysis.Closure.EuclideanGluing
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.FurtherProofs.PropertyP.Flipped.Proofs.Basic
import Canon.Manifold3.MappingTorus

/-!
# Products with sutures

A closed surface is cut by the zeros of a regular function, and the Euler characteristics of the two
parts add up.  So the product of a surface and an interval, with a flip on each of its two ends as
the sign, is a balanced sutured manifold.

## Main results

* `MonopoleKnot.Sides.exists_hasEulerChar_sides`: the two parts of a closed surface.
* `MonopoleKnot.Sides.exists_product`: the sutured manifold.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff
open Sutured (SuturedManifold)

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open PropertyP Canon GaugeAnalysis.Closure

variable {S X : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  (c : (S × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ X)

/-- A function of the second factor and a function that is regular along the first one are
transverse. -/
private theorem surjective_mfderiv_product {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {f : S × ℝ → ℝ}
    (hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f) {s : S} {t : ℝ} (h1 : deriv φ t ≠ 0)
    (h2 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun s => f (s, t)) s ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun x => (φ (c.symm x).2, f (c.symm x)))
      (c (s, t))) := by
  have hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c := c.contMDiff
  have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => φ (c.symm x).2 :=
    hφ.contMDiff.comp (contMDiff_snd.comp c.symm.contMDiff)
  have h4 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => f (c.symm x) := hf.comp c.symm.contMDiff
  let D₁ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) (fun x => φ (c.symm x).2) (c (s, t))
  let D₂ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mvfderiv (𝓡 3) (fun x => f (c.symm x)) (c (s, t))
  -- along the first factor
  obtain ⟨v, hv, hv'⟩ : ∃ v, D₁ v = 0 ∧ D₂ v ≠ 0 := by
    obtain ⟨v, hv⟩ : ∃ v, (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun s => f (s, t)) s v : ℝ) ≠ 0 :=
      ContinuousLinearMap.exists_ne_zero h2
    have h5 : MDifferentiableAt (𝓡 2) (𝓡 3) (fun s => c (s, t)) s :=
      (hc.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have h6 : (fun x => φ (c.symm x).2) ∘ (fun s => c (s, t)) = fun _ => φ t :=
      funext fun s => by simp only [comp_apply, c.symm_apply_apply]
    have h7 : (fun x => f (c.symm x)) ∘ (fun s => c (s, t)) = fun s => f (s, t) :=
      funext fun s => by simp only [comp_apply, c.symm_apply_apply]
    refine ⟨mfderiv (𝓡 2) (𝓡 3) (fun s => c (s, t)) s v, ?_, ?_⟩
    · refine (mfderiv_comp_apply s (h3.mdifferentiableAt (by simp)) h5 v).symm.trans ?_
      rw [h6, mfderiv_const]
      rfl
    · refine (mfderiv_comp_apply s (h4.mdifferentiableAt (by simp)) h5 v).symm.trans_ne ?_
      rwa [h7]
  -- along the second factor
  obtain ⟨w, hw⟩ : ∃ w, D₁ w ≠ 0 := by
    have h5 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => c (s, t)) t :=
      (hc.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => c (s, t)) t (1 : ℝ), ?_⟩
    refine (mfderiv_comp_apply t (h3.mdifferentiableAt (by simp)) h5 (1 : ℝ)).symm.trans_ne ?_
    simp only [comp_def, Diffeomorph.symm_apply_apply, mfderiv_eq_fderiv]
    exact h1
  refine (surjective_mfderiv_pair_iff (h3.mdifferentiableAt (by simp))
    (h4.mdifferentiableAt (by simp))).2 fun a b =>
      ⟨(a / D₁ w) • w + ((b - a / D₁ w * D₂ w) / D₂ v) • v, ?_, ?_⟩
  · show D₁ _ = a
    rw [map_add, map_smul, map_smul, hv, smul_zero, add_zero, smul_eq_mul, div_mul_cancel₀ _ hw]
  · show D₂ _ = b
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hv']
    ring

/-- A function is regular where it is regular along a map. -/
private theorem mfderiv_ne_zero_of_comp {E H A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace A] [ChartedSpace H A]
    {κ : A → X} (hκ : ContMDiff J (𝓡 3) ∞ κ) {g : X → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    {f : A → ℝ} (he : ∀ a, g (κ a) = f a) {a : A} (h : mfderiv J 𝓘(ℝ, ℝ) f a ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g (κ a) ≠ 0 := fun h0 => h <| by
  obtain rfl : g ∘ κ = f := funext he
  rw [mfderiv_comp a (hg.mdifferentiableAt (by simp)) (hκ.mdifferentiableAt (by simp)), h0]
  rfl

/-- A function of a real variable is regular where its derivative is not zero. -/
private theorem mfderiv_ne_zero_of_hasDerivAt {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t)
    (h' : f' ≠ 0) : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t ≠ 0 := fun h0 => h' <| by
  have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f t (1 : ℝ) : ℝ) = f' := by
    rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
    exact one_smul ℝ f'
  rw [← h1, h0]
  rfl

variable [IsManifold (𝓡 2) ∞ S]

/-- The product of a closed oriented surface and the line as a three-manifold. -/
private theorem exists_productCopy [CompactSpace S] [T2Space S] (oS : Manifold.Orientation (𝓡 2) S) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X)
      (_ : IsManifold (𝓡 3) ∞ X) (_ : T2Space X) (_ : SigmaCompactSpace X)
      (_ : Manifold.Orientation (𝓡 3) X), IsOrientableManifold 3 X ∧
        Nonempty ((S × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ X) := by
  obtain ⟨X, _, _, _, ⟨c⟩⟩ := exists_euclideanCopy (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) (n := 3) (by simp)
    (S × ℝ)
  have : T2Space X := c.toHomeomorph.t2Space
  have : SigmaCompactSpace X := c.symm.toHomeomorph.isClosedEmbedding.sigmaCompactSpace
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X
  obtain ⟨oX, -⟩ := (Manifold.Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    (oS.prod Manifold3.realLine) c).exists
  exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oX,
    Bridge.isOrientableManifold_of_isOrientableB ⟨oX⟩, ⟨c⟩⟩

/-- The part of a closed surface where a function with regular zeros is not negative has an Euler
characteristic. -/
private theorem exists_hasEulerChar_nonneg [CompactSpace S] [T2Space S]
    (oS : Manifold.Orientation (𝓡 2) S) {q : S → ℝ} (hq : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ q)
    (h0 : ∀ s, q s = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) q s ≠ 0) :
    ∃ χ, HasEulerChar {s | 0 ≤ q s} χ := by
  obtain ⟨X, _, _, _, _, _, -, hX, ⟨c⟩⟩ := exists_productCopy oS
  have hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c := c.contMDiff
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ fun p : S × ℝ => q p.1 - p.2 ^ 2 :=
    (hq.comp contMDiff_fst).sub ((contDiff_id.pow 2).contMDiff.comp contMDiff_snd)
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => q (c.symm x).1 - (c.symm x).2 ^ 2 :=
    hf.comp c.symm.contMDiff
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (c.symm x).2 :=
    contMDiff_snd.comp c.symm.contMDiff
  have hκ : ∀ t, ContMDiff (𝓡 2) (𝓡 3) ∞ fun s => c (s, t) := fun t =>
    hc.comp (contMDiff_id.prodMk contMDiff_const)
  have hκ' : ∀ s, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => c (s, t) := fun s =>
    hc.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 : Chartwise.IsCompactSide fun x => q (c.symm x).1 - (c.symm x).2 ^ 2 := by
    refine ⟨hg, fun x hx => ?_, ?_⟩
    · obtain ⟨⟨s, t⟩, rfl⟩ : ∃ p, c p = x := ⟨_, c.apply_symm_apply x⟩
      rw [c.symm_apply_apply] at hx
      rcases eq_or_ne t 0 with rfl | h
      · exact mfderiv_ne_zero_of_comp (hκ 0) hg (fun s => by simp [c.symm_apply_apply])
          (h0 s (by simpa using hx))
      · exact mfderiv_ne_zero_of_comp (hκ' s) hg (f := fun t => q s - t ^ 2)
          (fun t => by rw [c.symm_apply_apply]) (mfderiv_ne_zero_of_hasDerivAt
            ((hasDerivAt_pow 2 t).const_sub (q s)) (by simpa using h))
    · obtain ⟨B, hB⟩ := (isCompact_range hq.continuous).bddAbove
      refine ((isCompact_univ.prod (isCompact_Icc (a := -√B) (b := √B))).image
        c.continuous).of_isClosed_subset (isClosed_le continuous_const hg.continuous) fun x hx =>
          ⟨c.symm x, ⟨mem_univ _, abs_le.1 (Real.abs_le_sqrt ?_)⟩, c.apply_symm_apply x⟩
      have h1 : 0 ≤ q (c.symm x).1 - (c.symm x).2 ^ 2 := hx
      linarith [hB (mem_range_self (c.symm x).1)]
  have hL : {x | x ∈ univ ∧ 0 ≤ q (c.symm x).1 - (c.symm x).2 ^ 2 ∧ (c.symm x).2 = 0} =
      (fun s => c (s, 0)) '' {s | 0 ≤ q s} := by
    ext x
    obtain ⟨⟨s, t⟩, rfl⟩ : ∃ p, c p = x := ⟨_, c.apply_symm_apply x⟩
    simp only [mem_ofPred_eq, c.symm_apply_apply, mem_image]
    aesop
  have hi : IsEmbedding fun s => c (s, 0) :=
    c.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  obtain ⟨-, χ, hχ, -⟩ := exists_hasEulerChar_levelPart hX h1 ht isOpen_univ hL.symm
    ((isClosed_le continuous_const hq.continuous).isCompact.image hi.continuous) (by
      rintro _ ⟨s, -, rfl⟩
      exact mfderiv_ne_zero_of_comp (hκ' s) ht (f := id)
        (fun t => by rw [c.symm_apply_apply, id]) (mfderiv_ne_zero_of_hasDerivAt (hasDerivAt_id 0)
          one_ne_zero)) (by
      rintro _ ⟨s, -, rfl⟩ hs
      rw [c.symm_apply_apply] at hs
      refine surjective_mfderiv_product c (φ := id) contDiff_id hf (by simp) ?_
      rw [show (fun s => q (s, (0 : ℝ)).1 - (s, (0 : ℝ)).2 ^ 2) = q from funext fun s => by simp]
      exact h0 s (by simpa using hs))
  exact ⟨χ, hχ.of_homeomorph (hi.homeomorphImage _).symm⟩

/-- **A closed surface is cut** along the zeros of a regular function: the Euler characteristics of
the two sides add up. -/
theorem exists_hasEulerChar_sides [CompactSpace S] [T2Space S] (oS : Manifold.Orientation (𝓡 2) S)
    {q : S → ℝ} (hq : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ q)
    (h0 : ∀ s, q s = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) q s ≠ 0) :
    ∃ a b : ℤ, HasEulerChar {s | q s ≤ 0} a ∧ HasEulerChar {s | 0 ≤ q s} b ∧
      HasEulerChar S (a + b) := by
  obtain ⟨b, hb⟩ := exists_hasEulerChar_nonneg oS hq h0
  obtain ⟨a, ha⟩ := exists_hasEulerChar_nonneg oS (q := -q) hq.neg fun s hs h =>
    h0 s (neg_eq_zero.1 hs) (neg_eq_zero.1 (mfderiv_neg.symm.trans h))
  replace ha : HasEulerChar {s | q s ≤ 0} a :=
    ha.of_homeomorph (Homeomorph.setCongr (Set.ext fun s => neg_nonneg (a := q s)))
  refine ⟨a, b, ha, hb, ?_⟩
  obtain ⟨X, _, _, _, _, _, -, -, ⟨c⟩⟩ := exists_productCopy oS
  let ι : S → X := fun s => c (s, 0)
  have hi : IsEmbedding ι := c.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft 0)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (c.symm x).2 :=
    contMDiff_snd.comp c.symm.contMDiff
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => q (c.symm x).1 :=
    hq.comp (contMDiff_fst.comp c.symm.contMDiff)
  have hcl : ∀ {A : Set S}, IsClosed A → IsClosed (ι '' A) := fun hA =>
    (hA.isCompact.image hi.continuous).isClosed
  have hsplit : Sutured.IsLevelSplit (ι '' univ) (ι '' {s | q s ≤ 0}) (ι '' {s | 0 ≤ q s}) univ
      (fun x => (c.symm x).2) fun x => q (c.symm x).1 := by
    refine ⟨isOpen_univ, hG, hs, isCompact_univ.image hi.continuous,
      hcl (isClosed_le hq.continuous continuous_const),
      hcl (isClosed_le continuous_const hq.continuous), ?_, subset_univ _, fun x _ => ?_, ?_, ?_,
      ?_⟩
    · rw [← image_union]
      exact congrArg _ (eq_univ_of_forall fun s => le_total (q s) 0)
    · obtain ⟨⟨s, t⟩, rfl⟩ : ∃ p, c p = x := ⟨_, c.apply_symm_apply x⟩
      rw [c.symm_apply_apply]
      exact ⟨fun ⟨s', _, h⟩ => (Prod.mk.inj (c.injective h)).2.symm,
        fun h => ⟨s, mem_univ s, congrArg (fun t => c (s, t)) (h : t = 0).symm⟩⟩
    · rintro _ - ⟨s, -, rfl⟩
      rw [hi.injective.mem_set_image, c.symm_apply_apply]
      rfl
    · rintro _ - ⟨s, -, rfl⟩
      rw [hi.injective.mem_set_image, c.symm_apply_apply]
      rfl
    · rintro _ ⟨⟨s, h1, rfl⟩, h2⟩
      rw [hi.injective.mem_set_image] at h2
      exact surjective_mfderiv_swap_pair (hs.mdifferentiableAt (by simp))
        (hG.mdifferentiableAt (by simp)) (surjective_mfderiv_product c (φ := id) contDiff_id
          (f := fun p => q p.1) (hq.comp contMDiff_fst) (by simp) (h0 s (le_antisymm h1 h2)))
  exact (hsplit.hasEulerChar (ha.of_homeomorph (hi.homeomorphImage _))
    (hb.of_homeomorph (hi.homeomorphImage _))).of_homeomorph
      ((hi.homeomorphImage univ).symm.trans (Homeomorph.Set.univ S))

/-- Regular zeros on a compact surface have a neighbourhood of regular points. -/
private theorem exists_pos_regular [CompactSpace S] {q : S → ℝ}
    (hq : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ q)
    (h0 : ∀ s, q s = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) q s ≠ 0) :
    ∃ ε > 0, ∀ s, |q s| ≤ ε → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) q s ≠ 0 := by
  have hK : IsCompact {s | mfderiv (𝓡 2) 𝓘(ℝ, ℝ) q s ≠ 0}ᶜ :=
    (Manifold.isOpen_setOf_mfderiv_ne_zero hq).isClosed_compl.isCompact
  obtain ⟨a, ha, h⟩ := hK.exists_forall_le' (f := fun s => |q s|) (a := 0)
    hq.continuous.abs.continuousOn fun s hs => abs_pos.2 fun h => hs (h0 s h)
  refine ⟨a / 2, half_pos ha, fun s hs h1 => ?_⟩
  linarith [h s (not_not.2 h1)]

/-- **The product of a surface and an interval** is a sutured manifold with the sign `q` on the one
end and `-q'` on the other. -/
theorem exists_product [CompactSpace S] [T2Space S] [ConnectedSpace S]
    (oS : Manifold.Orientation (𝓡 2) S) {q q' : S → ℝ} (hq : IsFlip q) (hq' : IsFlip q') :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : CompactSpace M) (_ : T2Space M)
      (o : Manifold.Orientation (𝓡∂ 3) M) (γ : SuturedManifold o) (X : Type)
      (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X)
      (_ : IsManifold (𝓡 3) ∞ X) (_ : T2Space X) (_ : SigmaCompactSpace X)
      (oX : Manifold.Orientation (𝓡 3) X) (h s : X → ℝ) (e : M → X)
      (c : (S × ℝ) ≃ₘ^∞⟮(𝓡 2).prod 𝓘(ℝ, ℝ), 𝓡 3⟯ X), γ.IsBalanced ∧ γ.IsSideCopy oX h s e ∧
        (∀ x t, h (c (x, t)) = 1 - t ^ 2) ∧
        ∃ r > 0, ∀ x, s (c (x, 1)) = r * q x ∧ s (c (x, -1)) = -(r * q' x) := by
  obtain ⟨X, _, _, _, _, _, oX, -, ⟨c⟩⟩ := exists_productCopy oS
  obtain ⟨ε, hε, h1⟩ := exists_pos_regular hq.contMDiff hq.mfderiv_ne_zero
  obtain ⟨ε', hε', h1'⟩ := exists_pos_regular hq'.contMDiff hq'.mfderiv_ne_zero
  obtain ⟨r, hr, hrε, hrε'⟩ : ∃ r > 0, 1 ≤ r * ε ∧ 1 ≤ r * ε' := by
    have h2 := lt_min hε hε'
    refine ⟨(min ε ε')⁻¹, inv_pos.2 h2, ?_, ?_⟩ <;>
      rw [← div_eq_inv_mul, one_le_div h2]
    exacts [min_le_left _ _, min_le_right _ _]
  let f : S × ℝ → ℝ := fun p => r * ((1 + p.2) / 2 * q p.1 - (1 - p.2) / 2 * q' p.1)
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f :=
    contMDiff_const.mul ((((contDiff_const.add contDiff_id).div_const 2).contMDiff.comp
      contMDiff_snd |>.mul (hq.contMDiff.comp contMDiff_fst)).sub
        (((contDiff_const.sub contDiff_id).div_const 2).contMDiff.comp contMDiff_snd |>.mul
          (hq'.contMDiff.comp contMDiff_fst)))
  have hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c := c.contMDiff
  have hκ : ∀ t, ContMDiff (𝓡 2) (𝓡 3) ∞ fun s => c (s, t) := fun t =>
    hc.comp (contMDiff_id.prodMk contMDiff_const)
  have hκ' : ∀ s, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => c (s, t) := fun s =>
    hc.comp (contMDiff_const.prodMk contMDiff_id)
  have hφ : ContDiff ℝ ∞ fun t : ℝ => 1 - t ^ 2 := contDiff_const.sub (contDiff_id.pow 2)
  have hφ' : ∀ {t : ℝ}, 1 - t ^ 2 = 0 → ∃ d ≠ 0, HasDerivAt (fun t : ℝ => 1 - t ^ 2) d t :=
    fun {t} ht => ⟨_, by rintro h; simp_all, (hasDerivAt_pow 2 t).const_sub 1⟩
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => 1 - (c.symm x).2 ^ 2 :=
    hφ.contMDiff.comp (contMDiff_snd.comp c.symm.contMDiff)
  have hh : Chartwise.IsCompactSide fun x => 1 - (c.symm x).2 ^ 2 := by
    refine ⟨hg, fun x hx => ?_, ((isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ))
      (b := 1))).image c.continuous).of_isClosed_subset (isClosed_le continuous_const
        hg.continuous) fun x hx => ⟨c.symm x, ⟨mem_univ _, abs_le.1
          ((sq_le_one_iff_abs_le_one _).1 (sub_nonneg.1 hx))⟩, c.apply_symm_apply x⟩⟩
    obtain ⟨⟨s, t⟩, rfl⟩ : ∃ p, c p = x := ⟨_, c.apply_symm_apply x⟩
    rw [c.symm_apply_apply] at hx
    obtain ⟨d, hd, h2⟩ := hφ' hx
    exact mfderiv_ne_zero_of_comp (hκ' s) hg (fun t => by rw [c.symm_apply_apply])
      (mfderiv_ne_zero_of_hasDerivAt h2 hd)
  obtain ⟨M, _, _, _, _, _, o, γ, e, he⟩ := Sutured.exists_sideCopy oX hh (hf.comp c.symm.contMDiff)
    fun y hy hy' => by
      obtain ⟨⟨s, t⟩, rfl⟩ : ∃ p, c p = y := ⟨_, c.apply_symm_apply y⟩
      rw [c.symm_apply_apply] at hy
      rw [comp_apply, c.symm_apply_apply] at hy'
      obtain ⟨d, hd, h2⟩ := hφ' hy
      refine surjective_mfderiv_product c hφ hf (h2.deriv.trans_ne hd) ?_
      have h3 : ∀ {u ε v : ℝ}, 1 ≤ r * ε → u = r * v ∨ u = -r * v → |u| ≤ 1 → |v| ≤ ε := by
        intro u ε v h4 h5 h6
        have h7 : |u| = r * |v| := by
          rcases h5 with rfl | rfl <;> simp [abs_mul, abs_of_pos hr]
        exact le_of_mul_le_mul_left (by linarith) hr
      rcases sq_eq_one_iff.1 (sub_eq_zero.1 hy).symm with rfl | rfl
      · rw [show (fun s => f (s, 1)) = r • q from funext fun s => by simp [f],
          const_smul_mfderiv (hq.contMDiff.mdifferentiableAt (by simp))]
        exact smul_ne_zero hr.ne' (h1 s (h3 hrε (.inl (by simp [f])) hy'))
      · rw [show (fun s => f (s, -1)) = -r • q' from funext fun s => by simp [f],
          const_smul_mfderiv (hq'.contMDiff.mdifferentiableAt (by simp))]
        exact smul_ne_zero (neg_ne_zero.2 hr.ne') (h1' s (h3 hrε' (.inr (by simp [f])) hy'))
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, o, γ, X,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oX, _, _, e, c,
    he.isBalanced (fun y hy => ?_) (fun y hy => ?_) ?_, he, fun x t => by rw [c.symm_apply_apply],
      r, hr, fun x => ?_⟩
  · obtain ⟨⟨s, t⟩, rfl⟩ : ∃ p, c p = y := ⟨_, c.apply_symm_apply y⟩
    rw [c.symm_apply_apply] at hy
    have h2 : IsPreconnected ((fun t => c (s, t)) '' Icc (-1) 1) :=
      isPreconnected_Icc.image _ (hκ' s).continuous.continuousOn
    refine ⟨c (s, 1), h2.subset_connectedComponentIn (mem_image_of_mem _ (abs_le.1
      ((sq_le_one_iff_abs_le_one t).1 (sub_nonneg.1 hy)))) ?_ ⟨1, by norm_num, rfl⟩, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      rw [mem_ofPred_eq, c.symm_apply_apply]
      exact sub_nonneg.2 ((sq_le_one_iff_abs_le_one t).2 (abs_le.2 ht))
    · rw [mem_ofPred_eq, c.symm_apply_apply]
      norm_num
  · obtain ⟨⟨s, t⟩, rfl⟩ : ∃ p, c p = y := ⟨_, c.apply_symm_apply y⟩
    rw [c.symm_apply_apply] at hy
    obtain ⟨s₀, hs₀⟩ : ∃ s, f (s, t) = 0 := by
      rcases sq_eq_one_iff.1 (sub_eq_zero.1 hy).symm with rfl | rfl
      · exact hq.exists_eq_zero.imp fun s hs => by simp [f, hs]
      · exact hq'.exists_eq_zero.imp fun s hs => by simp [f, hs]
    refine ⟨c (s₀, t), (isPreconnected_range (hκ t).continuous).subset_connectedComponentIn
      ⟨s, rfl⟩ ?_ ⟨s₀, rfl⟩, ?_⟩
    · rintro _ ⟨s, rfl⟩
      rwa [mem_ofPred_eq, c.symm_apply_apply]
    · rwa [mem_ofPred_eq, comp_apply, c.symm_apply_apply]
  · obtain ⟨a, b, ha, hb, hab⟩ := exists_hasEulerChar_sides oS hq.contMDiff hq.mfderiv_ne_zero
    obtain ⟨a', b', ha', hb', hab'⟩ :=
      exists_hasEulerChar_sides oS hq'.contMDiff hq'.mfderiv_ne_zero
    obtain rfl : a = 0 := by
      rw [← ha.eulerCharacteristic_eq, ← AlgebraicTopology.eulerCharacteristic_eq_other,
        hq.eulerCharacteristic_eq_zero]
    obtain rfl : a' = 0 := by
      rw [← ha'.eulerCharacteristic_eq, ← AlgebraicTopology.eulerCharacteristic_eq_other,
        hq'.eulerCharacteristic_eq_zero]
    obtain rfl : b = b' := by simpa using hab.unique hab'
    have hi : ∀ t, IsEmbedding fun s => c (s, t) := fun t =>
      c.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft t)
    have hU : ∀ {A B : Set S} {T : Set X} {a b : ℤ}, IsClosed A → IsClosed B → HasEulerChar A a →
        HasEulerChar B b → (∀ y ∈ T, 1 - (c.symm y).2 ^ 2 = 0) → (∀ s, c (s, 1) ∈ T ↔ s ∈ A) →
          (∀ s, c (s, -1) ∈ T ↔ s ∈ B) → Canon.eulerCharacteristic T = a + b := by
      intro A B T a b hA hB ha hb hT h1 h2
      obtain rfl : T = (fun s => c (s, 1)) '' A ∪ (fun s => c (s, -1)) '' B := by
        ext y
        constructor
        · intro hy
          obtain ⟨⟨s, t⟩, rfl⟩ : ∃ p, c p = y := ⟨_, c.apply_symm_apply y⟩
          have h3 := hT _ hy
          rw [c.symm_apply_apply] at h3
          rcases sq_eq_one_iff.1 (sub_eq_zero.1 h3).symm with rfl | rfl
          exacts [.inl ⟨s, (h1 s).1 hy, rfl⟩, .inr ⟨s, (h2 s).1 hy, rfl⟩]
        · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
          exacts [(h1 s).2 hs, (h2 s).2 hs]
      refine (Canon.Sutured.Piece.hasEulerChar_union_of_isCompact
        (hA.isCompact.image (hi _).continuous) (hB.isCompact.image (hi _).continuous)
        (disjoint_left.2 ?_) (ha.of_homeomorph ((hi 1).homeomorphImage A))
        (hb.of_homeomorph ((hi (-1)).homeomorphImage B))).eulerCharacteristic_eq
      rintro _ ⟨s, -, rfl⟩ ⟨s', -, h⟩
      have := (Prod.mk.inj (c.injective h)).2
      norm_num at this
    have hcl : ∀ {q : S → ℝ}, IsFlip q → IsClosed {s | q s ≤ 0} ∧ IsClosed {s | 0 ≤ q s} :=
      fun hq => ⟨isClosed_le hq.contMDiff.continuous continuous_const,
        isClosed_le continuous_const hq.contMDiff.continuous⟩
    rw [hU (hcl hq).2 (hcl hq').1 hb ha' (fun y hy => hy.1), hU (hcl hq).1 (hcl hq').2 ha hb'
      (fun y hy => hy.1), add_comm]
    all_goals
      intro s
      simp [f, c.symm_apply_apply, hr, show r * q s ≤ 0 ↔ q s ≤ 0 from
        smul_nonpos_iff_nonpos_of_pos_left hr]
  · simp [f, c.symm_apply_apply]

end FurtherProofs.MonopoleKnot.Sides
