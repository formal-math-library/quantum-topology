/-
The fundamental group of the complement of circles that bound disjoint flat discs.
-/
import Canon.Lemmas.FundamentalGroup.FreeOfSheets
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Pattern.DiscComplement
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Pattern.RingCocycle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The group of an unlink that bounds flat discs

In a simply connected space the complement of disjoint flat discs is simply connected.  So the
group of the complement of their boundary circles is free, and a loop is null-homotopic there as
soon as the word of its crossings with the discs is trivial.

## Main results

* `FurtherProofs.HaydenSundberg.IsDiscSites.isSimplyConnected_compl`: the complement of the discs.
* `FurtherProofs.HaydenSundberg.IsCrossingCocycle.bijective`: the words of loops.
-/

noncomputable section

open Set Metric Topology Function MulOpposite

namespace FurtherProofs.HaydenSundberg

/-- The complement of the flat disc in a larger open cylinder is simply connected. -/
theorem isSimplyConnected_box_diff {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    IsSimplyConnected (ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℝ) ε \ flatDisc) := by
  have hδ' : (0 : ℝ) < 1 + δ := by linarith
  let A : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    (Homeomorph.smulOfNeZero (1 + δ) hδ'.ne').prodCongr (Homeomorph.smulOfNeZero ε hε.ne')
  have hA : ∀ p, A p = ((1 + δ) • p.1, ε • p.2) := fun p => rfl
  have e : A ⁻¹' (ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℝ) ε \ flatDisc) =
      ball (0 : ℂ × ℝ) 1 \ closedBall 0 (1 + δ)⁻¹ ×ˢ {0} := by
    ext p
    simp only [flatDisc, mem_preimage, hA, mem_sdiff, mem_prod, mem_ball_zero_iff,
      mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hδ'.le, Real.norm_of_nonneg hε.le,
      mem_singleton_iff, smul_eq_zero, hε.ne', false_or, Prod.norm_def, max_lt_iff,
      mul_lt_iff_lt_one_right hδ', mul_lt_iff_lt_one_right hε]
    rw [← le_div_iff₀' hδ', one_div]
  rw [← A.isSimplyConnected_preimage, e]
  refine isSimplyConnected_ball_diff (ρ := (1 + δ)⁻¹) (by simp)
    (inv_lt_one_of_one_lt₀ (by linarith)) (fun p hp => ?_) ⟨by simp [hδ'.le], rfl⟩ ?_
  · rw [mem_closedBall_zero_iff, Prod.norm_def, (hp.2 : p.2 = 0), norm_zero]
    exact max_le (mem_closedBall_zero_iff.1 hp.1) (inv_nonneg.2 hδ'.le)
  · exact ((convex_closedBall _ _).prod (convex_singleton _)).starConvex ⟨by simp [hδ'.le], rfl⟩

variable {M ι : Type*} {κ : ι → ℂ × ℝ → M} [TopologicalSpace M] [T2Space M] [Finite ι]

namespace IsDiscSites

variable (hκ : IsDiscSites κ)
include hκ

/-- The discs have thin neighbourhoods in their sites that are disjoint from one another. -/
theorem exists_thin : ∃ δ ε : ι → ℝ, (∀ i, 0 < δ i) ∧ (∀ i, 0 < ε i) ∧
    Pairwise (onFun Disjoint fun i => κ i '' (ball (0 : ℂ) (1 + δ i) ×ˢ ball (0 : ℝ) (ε i))) := by
  obtain ⟨W, hW, hdisj⟩ := Pairwise.exists_mem_filter_basis_of_disjoint
    (fun i j hij => separatedNhds_iff_disjoint.1 <| .of_isCompact_isCompact
      (hκ.isCompact_siteDisc i) (hκ.isCompact_siteDisc j) (hκ.disjoint hij))
    fun i => hasBasis_nhdsSet _
  have key : ∀ i, ∃ δ ε : ℝ, 0 < δ ∧ 0 < ε ∧
      ball (0 : ℂ) (1 + δ) ×ˢ ball (0 : ℝ) ε ⊆ κ i ⁻¹' W i := fun i => by
    obtain ⟨u, v, hu, hv, hu', hv', huv⟩ := generalized_tube_lemma (isCompact_closedBall (0 : ℂ) 1)
      (isCompact_singleton (x := (0 : ℝ))) ((hW i).1.preimage (hκ.isOpenEmbedding i).continuous)
      (image_subset_iff.1 (hW i).2)
    obtain ⟨δ, hδ, h1⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open hu hu'
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 hv 0 (hv' rfl)
    refine ⟨δ, ε, hδ, hε, (prod_mono ?_ h2).trans huv⟩
    rwa [thickening_closedBall hδ zero_le_one, add_comm] at h1
  choose δ ε hδ hε h using key
  exact ⟨δ, ε, hδ, hε, fun i j hij => (hdisj hij).mono (image_subset_iff.2 (h i))
    (image_subset_iff.2 (h j))⟩

/-- **The complement of disjoint flat discs** in a simply connected space is simply connected. -/
theorem isSimplyConnected_compl [SimplyConnectedSpace M] :
    IsSimplyConnected (⋃ i, siteDisc κ i)ᶜ := by
  obtain ⟨δ, ε, hδ, hε, hdisj⟩ := hκ.exists_thin
  have hsub : ∀ i, flatDisc ⊆ ball (0 : ℂ) (1 + δ i) ×ˢ ball (0 : ℝ) (ε i) := fun i =>
    prod_mono (closedBall_subset_ball (by linarith [hδ i])) (by simp [hε i])
  refine isSimplyConnected_compl_iUnion
    (B := fun i => κ i '' (ball (0 : ℂ) (1 + δ i) ×ˢ ball (0 : ℝ) (ε i)))
    (fun i => (hκ.isCompact_siteDisc i).isClosed)
    (fun i => (hκ.isOpenEmbedding i).isOpenMap _ (isOpen_ball.prod isOpen_ball))
    (fun i => image_mono (hsub i)) (fun i j hij => (hdisj hij).mono_right (image_mono (hsub j)))
    (fun i => ((convex_ball _ _).isPathConnected ⟨0, by simpa using by linarith [hδ i]⟩ |>.prod
      ((convex_ball _ _).isPathConnected ⟨0, by simp [hε i]⟩)).image
        (hκ.isOpenEmbedding i).continuous) fun i => ?_
  rw [siteDisc, ← image_sdiff (hκ.isOpenEmbedding i).injective,
    (hκ.isOpenEmbedding i).isEmbedding.isSimplyConnected_image]
  exact isSimplyConnected_box_diff (hδ i) (hε i)

end IsDiscSites

/-- A loop is null-homotopic when a conjugate loop is. -/
theorem homotopic_refl_of_conj {X : Type*} [TopologicalSpace X] {x y : X} (γ : Path x y)
    {l : Path y y} (h : (γ.trans (l.trans γ.symm)).Homotopic (Path.refl x)) :
    l.Homotopic (Path.refl y) := by
  rw [← Path.Homotopic.Quotient.eq] at h ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h ⊢
  have h' := congrArg (fun c => ((Path.Homotopic.Quotient.mk γ).symm.trans c).trans
    (Path.Homotopic.Quotient.mk γ)) h
  simpa only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.trans_assoc _ (Path.Homotopic.Quotient.mk γ).symm] using h'

/-- The homomorphism of the free group that reverses words. -/
def revHom (ι : Type*) : FreeGroup ι →* (FreeGroup ι)ᵐᵒᵖ := FreeGroup.lift fun i => op (.of i)

/-- In a simply connected space there is a point off the circles of the sites such that every word
is the word of a loop there, and a loop there with the trivial word is null-homotopic. -/
theorem IsCrossingCocycle.exists_base [SimplyConnectedSpace M] (hκ : IsDiscSites κ)
    {Ψ : ∀ a b : M, Path a b → FreeGroup ι} (hΨ : IsCrossingCocycle κ FreeGroup.of Ψ) :
    ∃ y₀, (∀ y ∈ (twistCircles κ)ᶜ, JoinedIn (twistCircles κ)ᶜ y₀ y) ∧
      (∀ (l : Path y₀ y₀) (hl : ∀ t, l t ∈ (twistCircles κ)ᶜ), Ψ _ _ l = 1 →
        (l.subtypeMk hl).Homotopic (Path.refl _)) ∧
      ∀ w, ∃ l : Path y₀ y₀, (∀ t, l t ∈ (twistCircles κ)ᶜ) ∧ Ψ _ _ l = w := by
  obtain ⟨δ, ε, hδ, hε, hdisj⟩ := hκ.exists_thin
  have hemb := hκ.isOpenEmbedding
  have himg : ∀ (i : ι) {A : Set ℂ} {B : Set ℝ}, Convex ℝ A → Convex ℝ B → A.Nonempty →
      B.Nonempty → IsSimplyConnected (κ i '' (A ×ˢ B)) := fun i A B hA hB hA' hB' => by
    rw [(hemb i).isEmbedding.isSimplyConnected_image]
    have := (hA.prod hB).contractibleSpace (hA'.prod hB')
    exact SimplyConnectedSpace.ofContractible _
  set Y₀ : Set M := (⋃ i, siteDisc κ i)ᶜ
  have hY₀sc : IsSimplyConnected Y₀ := hκ.isSimplyConnected_compl
  have hY₀ : IsOpen Y₀ := by
    simpa [Y₀] using (hκ.isClosed_biUnion_siteDisc univ).isOpen_compl
  set O : ι → Set M := fun i => κ i '' (ball 0 1 ×ˢ ball 0 (ε i))
  set Sm : ι → Set M := fun i => κ i '' (ball 0 1 ×ˢ Ioo (-ε i) 0)
  set Sp : ι → Set M := fun i => κ i '' (ball 0 1 ×ˢ Ioo 0 (ε i))
  have hO : ∀ i, IsOpen (O i) := fun i => (hemb i).isOpenMap _ (isOpen_ball.prod isOpen_ball)
  have hSm : ∀ i, IsOpen (Sm i) := fun i => (hemb i).isOpenMap _ (isOpen_ball.prod isOpen_Ioo)
  have hSp : ∀ i, IsOpen (Sp i) := fun i => (hemb i).isOpenMap _ (isOpen_ball.prod isOpen_Ioo)
  have hOthin : ∀ i, O i ⊆ κ i '' (ball (0 : ℂ) (1 + δ i) ×ˢ ball (0 : ℝ) (ε i)) := fun i =>
    image_mono (prod_mono_left (ball_subset_ball (by linarith [hδ i])))
  have hDthin : ∀ i, siteDisc κ i ⊆ κ i '' (ball (0 : ℂ) (1 + δ i) ×ˢ ball (0 : ℝ) (ε i)) :=
    fun i => image_mono (prod_mono (closedBall_subset_ball (by linarith [hδ i])) (by simp [hε i]))
  have hOD : ∀ i j, i ≠ j → Disjoint (O i) (siteDisc κ j) := fun i j hij =>
    (hdisj hij).mono (hOthin i) (hDthin j)
  have hOdisj : ∀ i j, i ≠ j → Disjoint (O i) (O j) := fun i j hij =>
    (hdisj hij).mono (hOthin i) (hOthin j)
  have hne : (ball (0 : ℂ) 1).Nonempty := ⟨0, by simp⟩
  have hneg : ∀ i, -ε i < 0 := fun i => neg_neg_of_pos (hε i)
  have hY₀O : ∀ i p, κ i p ∈ O i → (κ i p ∈ Y₀ ↔ p.2 ≠ 0) := fun i p hp => by
    refine ⟨fun h hp0 => h (mem_iUnion.2 ⟨i, p, ⟨?_, hp0⟩, rfl⟩), fun h h' => ?_⟩
    · exact ball_subset_closedBall (((hemb i).injective.mem_set_image.1 hp).1)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
      by_cases hij : i = j
      · subst hij
        exact h ((hemb i).injective.mem_set_image.1 hj).2
      · exact disjoint_left.1 (hOD i j hij) hp hj
  have hside : ∀ i, O i ∩ Y₀ = Sm i ∪ Sp i := fun i => by
    ext x
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h⟩
      have hp' := abs_lt.1 (mem_ball_zero_iff.1 hp.2)
      exact ((hY₀O i p ⟨p, hp, rfl⟩).1 h).lt_or_gt.imp (fun h => ⟨p, ⟨hp.1, hp'.1, h⟩, rfl⟩)
        fun h => ⟨p, ⟨hp.1, h, hp'.2⟩, rfl⟩
    · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · have h : κ i p ∈ O i := ⟨p, ⟨hp.1, mem_ball_zero_iff.2 (abs_lt.2
          ⟨hp.2.1, hp.2.2.trans (hε i)⟩)⟩, rfl⟩
        exact ⟨h, (hY₀O i p h).2 hp.2.2.ne⟩
      · have h : κ i p ∈ O i := ⟨p, ⟨hp.1, mem_ball_zero_iff.2 (abs_lt.2
          ⟨(hneg i).trans hp.2.1, hp.2.2⟩)⟩, rfl⟩
        exact ⟨h, (hY₀O i p h).2 hp.2.1.ne'⟩
  have hSdisj : ∀ i, Disjoint (Sm i) (Sp i) := fun i => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ h
    exact hp.2.2.not_gt ((hemb i).injective.mem_set_image.1 h).2.1
  have hOreg : ∀ i, O i ⊆ crossingRegion κ i := fun i x hx =>
    ⟨image_mono (prod_mono_right (subset_univ _)) hx, fun h => by
      obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hOD i j (Ne.symm hj)) hx hj'⟩
  have hcov : Y₀ ∪ ⋃ i, O i = (twistCircles κ)ᶜ := by
    refine Subset.antisymm (union_subset (compl_subset_compl.2 twistCircles_subset)
      (iUnion_subset fun i => (hOreg i).trans ?_)) fun x hx => ?_
    · rw [hκ.compl_twistCircles_eq]
      exact subset_iUnion (fun i : Option ι => i.elim (⋃ i, siteDisc κ i)ᶜ (crossingRegion κ))
        (some i)
    · by_cases h : x ∈ Y₀
      · exact Or.inl h
      · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 h)
        exact Or.inr (mem_iUnion.2 ⟨i, p, ⟨fst_mem_ball_of_mem_flatDisc hp fun h =>
          hx (mem_iUnion.2 ⟨i, p, h, rfl⟩), by rw [hp.2]; exact mem_ball_self (hε i)⟩, rfl⟩)
  obtain ⟨y₀, hy₀⟩ := hY₀sc.nonempty
  obtain ⟨ψ, Ψ', h1, h2, h3, h4, h5⟩ := FundamentalGroup.exists_mulEquiv_cocycle_of_sheets hY₀ hO
    hY₀sc (fun i => himg i (convex_ball _ _) (convex_ball _ _) hne ⟨0, by simp [hε i]⟩) hOdisj hSm
    hSp hside hSdisj
    (fun i => (himg i (convex_ball _ _) (convex_Ioo _ _) hne
      (nonempty_Ioo.2 (hneg i))).isPathConnected)
    (fun i => (himg i (convex_ball _ _) (convex_Ioo _ _) hne
      (nonempty_Ioo.2 (hε i))).isPathConnected) hy₀
  -- the two functions on paths agree up to the order of the letters
  have hcmp : ∀ {a b : M} (p : Path a b), (∀ t, p t ∈ Y₀ ∪ ⋃ i, O i) →
      Ψ' _ _ p = revHom ι (Ψ _ _ p) := by
    have hR : VanKampen.IsCocycleOn (Y₀ ∪ ⋃ i, O i) fun a b p => revHom ι (Ψ a b p) := by
      rw [hcov]
      exact ⟨fun p q hp hq => (congrArg _ (hΨ.isCocycleOn.1 p q hp hq)).trans (map_mul _ _ _),
        fun p q hp hq hpq => congrArg _ (hΨ.isCocycleOn.2 p q hp hq hpq)⟩
    have hΨ' : VanKampen.IsCocycleOn (Y₀ ∪ ⋃ i, O i) Ψ' := ⟨h1, h2⟩
    intro a b p hp
    refine hΨ'.eq_of_forall_mem (W := fun i : Option ι => i.elim Y₀ O)
      (fun i => by cases i with | none => exact hY₀ | some i => exact hO i) hR
      (union_subset (subset_iUnion (fun i : Option ι => i.elim Y₀ O) none)
        (iUnion_subset fun i => subset_iUnion (fun i : Option ι => i.elim Y₀ O) (some i))) ?_ p hp
    rintro (_ | i) a b p - hp
    · rw [h3 p hp, hΨ.eq_one p hp, map_one]
    · have hlab : ∀ x ∈ O i, FundamentalGroup.sideValue Sp x = sideLabel κ FreeGroup.of i x ∧
          revHom ι (sideLabel κ FreeGroup.of i x) = op (sideLabel κ FreeGroup.of i x) := by
        rintro _ ⟨q, hq, rfl⟩
        have hq' := abs_lt.1 (mem_ball_zero_iff.1 hq.2)
        rw [hκ.sideLabel_apply]
        split_ifs with h0
        · refine ⟨FundamentalGroup.sideValue_of_mem (i := i) (fun j k z hj hk => ?_)
            ⟨q, ⟨hq.1, h0, hq'.2⟩, rfl⟩, FreeGroup.lift_apply_of⟩
          by_contra hjk
          exact disjoint_left.1 (hOdisj j k hjk) ((hside j).symm ▸ Or.inr hj : z ∈ O j ∩ Y₀).1
            ((hside k).symm ▸ Or.inr hk : z ∈ O k ∩ Y₀).1
        · refine ⟨FundamentalGroup.sideValue_of_forall_notMem fun j hj => ?_, by simp⟩
          by_cases hij : i = j
          · subst hij
            exact h0 ((hemb i).injective.mem_set_image.1 hj).2.1
          · exact disjoint_left.1 (hOdisj i j hij) ⟨q, hq, rfl⟩
              ((hside j).symm ▸ Or.inr hj : κ i q ∈ O j ∩ Y₀).1
      have ha := hlab a (by simpa using hp 0)
      have hb := hlab b (by simpa using hp 1)
      rw [h4 i p hp, hΨ.eq_sideLabel i p fun t => hOreg i (hp t), map_mul, map_inv, ha.1, hb.1,
        ha.2, hb.2]
      rfl
  have hrev : ∀ w : FreeGroup ι, revHom ι (revHom ι w).unop = op w := fun w => by
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of i => simp [revHom]
    | inv_of i _ => simp [revHom]
    | mul v w hv hw => rw [map_mul, unop_mul, map_mul, hv, hw, op_mul]
  rw [← hcov]
  refine ⟨y₀, fun y hy => ?_, fun l hl h => ?_, fun w => ?_⟩
  · rcases hy with hy | hy
    · exact (hY₀sc.isPathConnected.joinedIn _ hy₀ _ hy).mono subset_union_left
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
      have hpc : IsPathConnected (O i) := (himg i (convex_ball _ _) (convex_ball _ _) hne
        ⟨0, by simp [hε i]⟩).isPathConnected
      have hz : κ i (0, ε i / 2) ∈ O i ∩ Y₀ := (hside i).symm ▸ Or.inr
        ⟨_, ⟨by simp, half_pos (hε i), half_lt_self (hε i)⟩, rfl⟩
      exact ((hY₀sc.isPathConnected.joinedIn _ hy₀ _ hz.2).mono subset_union_left).trans
        ((hpc.joinedIn _ hz.1 _ hi).mono ((subset_iUnion O i).trans subset_union_right))
  · have h6 := h5 l hl
    rw [hcmp l hl, h, map_one, unop_one] at h6
    exact Path.Homotopic.Quotient.eq.1 (ψ.map_eq_one_iff.1 h6)
  · obtain ⟨g, hg⟩ := ψ.surjective (revHom ι w).unop
    induction g using Quotient.inductionOn with | _ l =>
    have hl : ∀ t, (l.map continuous_subtype_val) t ∈ Y₀ ∪ ⋃ i, O i := fun t => (l t).2
    refine ⟨l.map continuous_subtype_val, hl, ?_⟩
    have h6 := (h5 _ hl).symm.trans hg
    rw [hcmp _ hl] at h6
    have h7 := congrArg (fun v => (revHom ι v).unop) h6
    simpa only [hrev, unop_op] using h7

/-- **Words of loops.**  The group of the complement of the circles is free: the crossings with the
discs give an isomorphism to the free group. -/
theorem IsCrossingCocycle.bijective [SimplyConnectedSpace M] (hκ : IsDiscSites κ)
    {Ψ : ∀ a b : M, Path a b → FreeGroup ι} (hΨ : IsCrossingCocycle κ FreeGroup.of Ψ)
    {y : ↥(twistCircles κ)ᶜ} {F : FundamentalGroup ↥(twistCircles κ)ᶜ y →* FreeGroup ι}
    (hF : ∀ l : Path y y, F (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
      (Ψ _ _ (l.map continuous_subtype_val))⁻¹) : Bijective F := by
  obtain ⟨y₀, hjoin, hinj, hsurj⟩ := hΨ.exists_base hκ
  obtain ⟨γ, hγ⟩ := hjoin y y.2
  have hγ' := Path.symm_mem hγ
  have hinv : Ψ _ _ γ.symm = (Ψ _ _ γ)⁻¹ := hΨ.isCocycleOn.symm γ hγ
  constructor
  · refine (injective_iff_map_eq_one F).2 fun g hg => ?_
    induction g using Quotient.inductionOn with | _ l =>
    have hl : ∀ t, (l.map continuous_subtype_val) t ∈ (twistCircles κ)ᶜ := fun t => (l t).2
    have h := inv_eq_one.1 ((hF l).symm.trans hg)
    refine Quotient.sound (homotopic_refl_of_conj (γ.subtypeMk hγ) ?_)
    have hconj := hinj (γ.trans ((l.map continuous_subtype_val).trans γ.symm))
      (Path.trans_mem hγ (Path.trans_mem hl hγ')) (by
        rw [hΨ.isCocycleOn.1 _ _ hγ (Path.trans_mem hl hγ'), hΨ.isCocycleOn.1 _ _ hl hγ', h,
          one_mul, hinv, mul_inv_cancel])
    rwa [Path.subtypeMk_trans _ _ hγ (Path.trans_mem hl hγ'), Path.subtypeMk_trans _ _ hl hγ']
      at hconj
  · intro w
    obtain ⟨l, hl, hw⟩ := hsurj (Ψ _ _ γ * w⁻¹ * (Ψ _ _ γ)⁻¹)
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ((γ.symm.trans (l.trans γ)).subtypeMk (Path.trans_mem hγ' (Path.trans_mem hl hγ)))),
      (hF _).trans ?_⟩
    have h1 := hΨ.isCocycleOn.1 _ _ hγ' (Path.trans_mem hl hγ)
    have h2 := hΨ.isCocycleOn.1 _ _ hl hγ
    show (Ψ _ _ (γ.symm.trans (l.trans γ)))⁻¹ = w
    rw [h1, h2, hw, hinv]
    group

end FurtherProofs.HaydenSundberg

end
