/-
One more point of a family of classes, forgotten again.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.CutOffs
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Dilaton
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Dilaton

/-!
# A new point on a curve with a node

The families considered carry an index of a basis vector and a power of `ψ` at every point.  A
series inserted at one more point, which is then forgotten, gives a new family.  On a curve with a
node the new point lies on one of the sides, so this operation is a derivation for gluing.

## Main definitions

* `FurtherTheory.Tail.IndexedFamily M r`: the families.
* `FurtherTheory.Tail.tail M u`: a series at one more point, which is forgotten.
* `FurtherTheory.Tail.node M E`, `FurtherTheory.Tail.loop M E`: the two push-forwards from nodes.

## Main results

* `FurtherTheory.Tail.tail_node`, `FurtherTheory.Tail.tail_loop`: the laws at a node.
-/

open AlgebraicTopology Finset ModuliIntersectionData StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon

noncomputable section

namespace FurtherTheory.Tail

variable (M : ModuliIntersectionData.{1}) (r : ℕ)

/-- Classes with a power of `ψ` and the index of a basis vector at every point. -/
abbrev IndexedFamily : Type _ :=
  ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)

variable {r}

/-- A series `u` times `ψ` at one more point, which is forgotten. -/
def tail (u : ℕ × Fin r → ℂ) : IndexedFamily M r →ₗ[ℂ] IndexedFamily M r where
  toFun X g n p :=
    if h : 2 < 2 * g + n then
      pushMap (M.forget h) (M.integral g (n + 1)) (M.integral g n) (M.psiClass (Fin.last n) *
        ∑ x ∈ range (3 * g + n) ×ˢ univ, u x • X g (n + 1) (Fin.snoc p x))
    else 0
  map_add' X Y := by
    funext g n p
    by_cases h : 2 < 2 * g + n <;> simp [h, mul_add, Finset.sum_add_distrib]
  map_smul' t X := by
    funext g n p
    by_cases h : 2 < 2 * g + n
    · simp only [h, ↓reduceDIte, Pi.smul_apply, RingHom.id_apply, smul_comm _ t, ← Finset.smul_sum,
        mul_smul_comm, map_smul]
    · simp [h]

variable {M}

section

variable (C : GluingCalculus M) (H : IntersectionFacts M)

include C H

/-- Powers above the dimension vanish. -/
theorem eq_zero_of_le {X : IndexedFamily M r} (hX : IsVertexClass X) {g n : ℕ}
    (h : 2 < 2 * g + n) (j : Fin n) (p : Fin n → ℕ × Fin r) (hp : 3 * g + n - 2 ≤ (p j).1) :
    X g n p = 0 := by
  have e := C.graphCoeff_eq_zero_of_le H (E := fun _ _ => 0) hX (fun _ _ => rfl) 0 h j p hp
  rwa [graphCoeff_zero] at e

end

variable (hM : M.IsDeligneMumford) {X Y : IndexedFamily M r} (hX : IsVertexClass X)
  (hY : IsVertexClass Y) (u : ℕ × Fin r → ℂ)

include hM hX

/-- The defining property, with any bound from the dimension on. -/
theorem isPushforward_tail {g n K : ℕ} (h : 2 < 2 * g + n) (hK : 3 * g + n - 1 ≤ K)
    (p : Fin n → ℕ × Fin r) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) * ∑ x ∈ range K ×ˢ univ, u x • X g (n + 1) (Fin.snoc p x))
      (tail M u X g n p) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have hsum : ∀ L, 3 * g + n - 1 ≤ L →
      ∑ x ∈ range L ×ˢ univ, u x • X g (n + 1) (Fin.snoc p x) =
        ∑ x ∈ range (3 * g + n - 1) ×ˢ univ, u x • X g (n + 1) (Fin.snoc p x) := fun L hL => by
    refine (Finset.sum_subset (Finset.product_subset_product_left
      (Finset.range_subset_range.2 hL)) fun x _ hx => ?_).symm
    rw [eq_zero_of_le C H hX (by omega) (Fin.last n) _ (by simp at hx ⊢; omega), smul_zero]
  have e : tail M u X g n p = pushMap (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) *
        ∑ x ∈ range (3 * g + n) ×ˢ univ, u x • X g (n + 1) (Fin.snoc p x)) := dif_pos h
  rw [e, hsum K hK, hsum (3 * g + n) (by omega)]
  exact isPushforward_pushMap (exists_linearPush hM h _ _) _

/-- The new family is one of the same kind. -/
theorem isVertexClass_tail : IsVertexClass (tail M u X) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have hR := relabelFacts_of_isDeligneMumford hM
  refine ⟨⟨fun g n h p => ?_, fun g n h σ p => ?_⟩, fun g n h j p => ?_⟩
  · refine isEvenClass_of_isPushforward H h (fun q hq x hx => H.toIntegralFacts.eq_zero
      (by omega) hx (by rintro rfl; exact (Nat.not_odd_iff_even.2 (even_two_mul _)) hq)) ?_
      (isPushforward_tail hM hX u h le_rfl p)
    exact (isEvenClass_of_isPureDegree even_two ⟨M.psi _, rfl⟩).mul (IsEvenClass.sum fun x _ =>
      (hX.isEvenClass g (n + 1) (by omega) _).smul _)
  · have h1 := IsPushforward.comp_of_integral_eq
      (hR.integral_relabel g (n + 1) (by omega) (extendPerm σ))
      (IsPushforward.pullback_of_inverse (relabel_comp_inv σ) (hR.integral_relabel g n h σ)
        (isPushforward_tail hM hX u h le_rfl p))
    have e : ((M.relabel (g := g) σ⁻¹).hom.comp (M.forget h)).comp
        (M.relabel (g := g) (extendPerm σ)).hom = M.forget h := by
      rw [ContinuousMap.comp_assoc, hR.forget_relabel, ← ContinuousMap.comp_assoc,
        relabel_comp_inv, ContinuousMap.id_comp]
    rw [e, map_mul, map_sum, C.relabel g (n + 1) (by omega), ← extendPerm_symm,
      extendPerm_last] at h1
    refine IsPushforward.unique (H.eq_zero_of_integral_mul g n h) h1 ?_
    refine Eq.mp ?_ (isPushforward_tail hM hX u h le_rfl (p ∘ σ))
    congr 2
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, hX.relabel g (n + 1) (by omega), snoc_comp_extendPerm]
  · have := subsingleton_space_zero_three hM
    obtain ⟨pt⟩ := nonempty_space_zero_three hM
    have key : ComplexCohomology.pullback (M.forget h) (M.psiClass j) * (M.psiClass (Fin.last n) *
          ∑ x ∈ range (3 * g + n - 1) ×ˢ univ, u x • X g (n + 1) (Fin.snoc p x)) =
        M.psiClass (Fin.last n) * ∑ x ∈ range (3 * g + n - 1) ×ˢ univ, u x •
          X g (n + 1) (Fin.snoc (Function.update p j ((p j).1 + 1, (p j).2)) x) := by
      rw [← mul_assoc, ← psiClass_castSucc_mul_last hM C.toPsiGluingFacts
        (forgetFacts_of_isDeligneMumford hM) pt (fun g n h a => eq_zero_of_integral_mul hM h) h j,
        (commute_psiClass M _ _).eq, mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_smul_comm, hX.psiClass_mul g (n + 1) (by omega), Fin.snoc_castSucc, Fin.snoc_update]
    have h1 := IsPushforward.projection_of_even (isPushforward_tail hM hX u h le_rfl p) even_two
      (M.psi j)
    exact IsPushforward.unique (H.eq_zero_of_integral_mul g n h) (key ▸ h1)
      (isPushforward_tail hM hX u h le_rfl _)

omit hM hX

section Node

variable (M) (E : ℕ × Fin r → ℕ × Fin r → ℂ)

/-- Two families on the sides of a node, contracted there with `E`. -/
def cross (K : ℕ) (X Y : IndexedFamily M r) {n : ℕ} (p : Fin n → ℕ × Fin r) (g₁ n₁ g₂ n₂ : ℕ)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :=
  pairSum K E fun x y => pairClass (X g₁ (n₁ + 1) (Fin.snoc (fun i => p (e (.inl i))) x))
    (Y g₂ (n₂ + 1) (Fin.snoc (fun i => p (e (.inr i))) y))

variable {M} {E}

/-- A cross term is natural in the labels of the sides. -/
theorem cross_sumCongr {K : ℕ} (hX : IsVertexClass X) (hY : IsVertexClass Y) {n : ℕ}
    (p : Fin n → ℕ × Fin r) {g₁ n₁ g₂ n₂ : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (σ₁ : Equiv.Perm (Fin n₁))
    (σ₂ : Equiv.Perm (Fin n₂)) :
    cross M E K X Y p g₁ n₁ g₂ n₂ ((σ₁.sumCongr σ₂).trans e) = ComplexCohomology.pullback
      ((M.relabel (g := g₁) (extendPerm σ₁)).hom.prodMap (M.relabel (g := g₂) (extendPerm σ₂)).hom)
      (cross M E K X Y p g₁ n₁ g₂ n₂ e) := by
  rw [cross, cross, map_pairSum]
  refine pairSum_congr K E fun x y => ?_
  rw [pullback_prodMap_pairClass, hX.relabel _ _ h₁, hY.relabel _ _ h₂, snoc_comp_extendPerm,
    snoc_comp_extendPerm]
  rfl

/-- Exchanging the sides of a cross term. -/
theorem cross_swap {K : ℕ} (hE : ∀ x y, E x y = E y x) (hX : IsVertexClass X) {n : ℕ}
    (p : Fin n → ℕ × Fin r) {g₁ n₁ g₂ n₂ : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) :
    cross M E K Y X p g₂ n₂ g₁ n₁ ((Equiv.sumComm _ _).trans e) =
      ComplexCohomology.pullback ContinuousMap.prodSwap (cross M E K X Y p g₁ n₁ g₂ n₂ e) := by
  rw [cross, cross, map_pairSum, ← pairSum_swap K E hE]
  refine pairSum_congr K E fun x y => ?_
  rw [pullback_prodSwap_pairClass (hX.isEvenClass _ _ h₁ _)]
  rfl

/-- The two cross terms of two families together are natural and symmetric. -/
theorem isPairFamily_cross {K g : ℕ} (hE : ∀ x y, E x y = E y x) (hX : IsVertexClass X)
    (hY : IsVertexClass Y) {n : ℕ} (p : Fin n → ℕ × Fin r) :
    IsPairFamily M (g := g) fun g₁ n₁ g₂ n₂ _ e =>
      cross M E K X Y p g₁ n₁ g₂ n₂ e + cross M E K Y X p g₁ n₁ g₂ n₂ e where
  sumCongr g₁ n₁ g₂ n₂ _ e h₁ h₂ σ₁ σ₂ := by
    rw [map_add, cross_sumCongr hX hY p e h₁ h₂, cross_sumCongr hY hX p e h₁ h₂]
  swap g₁ n₁ g₂ n₂ _ _ e h₁ h₂ := by
    rw [map_add, cross_swap hE hY p e h₁, cross_swap hE hX p e h₁]
    exact add_comm _ _

include hM hX hY

omit hX in
/-- The class with the new point in the last place but one. -/
theorem pullback_swap_psiClass_mul {g n : ℕ} (K : ℕ) (h : 2 < 2 * g + (n + 1))
    (q : Fin n → ℕ × Fin r) (y : ℕ × Fin r) :
    ComplexCohomology.pullback
        (M.relabel (g := g) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom
        (M.psiClass (Fin.last n).castSucc * ∑ x ∈ range K ×ˢ univ, u x •
          Y g (n + 2) (Fin.snoc (Fin.snoc q x : Fin (n + 1) → ℕ × Fin r) y)) =
      M.psiClass (Fin.last (n + 1)) * ∑ x ∈ range K ×ˢ univ, u x •
        Y g (n + 1 + 1) (Fin.snoc (Fin.snoc q y : Fin (n + 1) → ℕ × Fin r) x) := by
  rw [map_mul, map_sum, (gluingCalculus_of_isDeligneMumford hM).relabel g (n + 2) (by omega),
    Equiv.symm_swap, Equiv.swap_apply_left]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
  rw [map_smul, hY.relabel g (n + 2) (by omega), snoc_snoc_comp_swap]

/-- One labelled node, the new point on the second side. -/
theorem isPushforward_forget_labelPush {g n g₁ n₁ g₂ n₂ K : ℕ} (L : ℕ) (hg : g₁ + g₂ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h : 2 < 2 * g + n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (p : Fin n → ℕ × Fin r) (hK : 3 * g + n - 1 ≤ K) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) * ∑ x ∈ range K ×ˢ univ, u x • labelPush M hg (addPoint e)
        (cross M E L X Y (Fin.snoc p x) g₁ n₁ g₂ (n₂ + 1) (addPoint e)))
      (labelPush M hg e (cross M E L X (tail M u Y) p g₁ n₁ g₂ n₂ e)) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have hG := forgetGlueFacts_of_isDeligneMumford hM
  have hn := card_labels e
  have h₂' : 2 < 2 * g₂ + (n₂ + 1 + 1) := by omega
  let Q : ℕ × Fin r → ℕ × Fin r → ℕ × Fin r →
      ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1 + 1)) := fun x v w => pairClass
    (X g₁ (n₁ + 1) (Fin.snoc (fun i => p (e (.inl i))) v))
    (Y g₂ (n₂ + 1 + 1)
      (Fin.snoc (Fin.snoc (fun i => p (e (.inr i))) x : Fin (n₂ + 1) → ℕ × Fin r) w))
  have hQ : ∀ x, cross M E L X Y (Fin.snoc p x) g₁ n₁ g₂ (n₂ + 1) (addPoint e) =
      pairSum L E (Q x) := fun x => by
    rw [cross]
    refine pairSum_congr L E fun v w => ?_
    rw [snoc_addPoint_inr, snoc_addPoint_inl]
  have hlast : Fin.last n = addPoint e (.inr (Fin.last n₂)) := by
    rw [show Fin.last n₂ = Fin.natAdd n₂ (0 : Fin 1) from Fin.ext rfl, addPoint_inr_natAdd]
    exact Fin.ext rfl
  simp only [hQ]
  simp only [← map_smul (labelPush M hg (addPoint e))]
  rw [← map_sum, C.psiClass_mul_labelPush H hg (addPoint e) h₁ h₂', hlast,
    C.pullback_labelGlue_psiClass_inr hg (addPoint e) h₁ h₂']
  refine IsPushforward.descend
    (GluingCalculus.forget_comp_labelGlue_addPoint hG hg e h h₁ h₂)
    (C.pairIntegral_relabel g₁ (n₁ + 1) g₂ (n₂ + 1 + 1) h₁ h₂' _ _)
    (C.isPushforward_labelPush hg (addPoint e) h₁ h₂' _) ?_
  refine IsPushforward.comp ?_ (C.isPushforward_labelPush hg e h₁ h₂ _)
  have hleft : ∀ x : ℕ × Fin r,
      ComplexCohomology.pullback (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) ×
          M.space g₂ (n₂ + 1 + 1), M.space g₂ (n₂ + 1 + 1)))
        (M.psiClass (Fin.last n₂).castSucc) * pairSum L E (Q x) =
      pairSum L E fun v w => pairClass
        (X g₁ (n₁ + 1) (Fin.snoc (fun i => p (e (.inl i))) v))
        (M.psiClass (Fin.last n₂).castSucc * Y g₂ (n₂ + 1 + 1)
          (Fin.snoc (Fin.snoc (fun i => p (e (.inr i))) x : Fin (n₂ + 1) → ℕ × Fin r) w)) :=
    fun x => by
      rw [← LinearMap.mulLeft_apply (R := ℂ), map_pairSum]
      refine pairSum_congr L E fun v w => ?_
      rw [LinearMap.mulLeft_apply]
      exact pullSnd_mul_pairClass (hX.isEvenClass _ _ h₁ _) _ _
  rw [Finset.mul_sum]
  simp only [mul_smul_comm, hleft]
  simp only [cross, ← pairSum_smul, ← pairSum_sum, map_pairSum]
  refine IsPushforward.sum fun v _ => IsPushforward.sum fun w _ => IsPushforward.smul _ ?_
  have hlin' : ∀ (A : ComplexCohomology (M.space g₁ (n₁ + 1)))
      (f : ℕ × Fin r → ComplexCohomology (M.space g₂ (n₂ + 1 + 1))),
      ∑ x ∈ range K ×ˢ univ, u x • pairClass A (M.psiClass (Fin.last n₂).castSucc * f x) =
        pairClass A (M.psiClass (Fin.last n₂).castSucc *
          ∑ x ∈ range K ×ˢ univ, u x • f x) :=
    fun A f => by
      simp only [pairClass, Finset.mul_sum, map_sum, mul_smul_comm, map_smul]
  have hid : ∀ x : ComplexCohomology (M.space g₁ (n₁ + 1)), ComplexCohomology.pullback
      (TopCat.Hom.hom (CategoryTheory.CategoryStruct.id (M.space g₁ (n₁ + 1)))) x = x :=
    fun x => AlgHom.congr_fun (singularCohomologyRingMap_id ℂ) x
  beta_reduce
  rw [hlin' _ fun x => Y g₂ (n₂ + 1 + 1) (Fin.snoc (Fin.snoc _ x : Fin (n₂ + 1) → ℕ × Fin r) w),
    pullback_prodMap_pairClass, M.relabel_one, pullback_swap_psiClass_mul hM hY u K h₂ _ w, hid]
  exact hG.pairClass g₁ (n₁ + 1) g₂ (n₂ + 1) h₁ h₂ _ _ _
    (isPushforward_tail hM hY u h₂ (by omega) _)

/-- **Any labels of the sides of a split.** -/
theorem labelPush_cross {g n g₁ n₁ g₂ n₂ : ℕ} (K : ℕ) (hg : g₁ + g₂ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (p : Fin n → ℕ × Fin r) :
    labelPush M hg e (cross M E K X Y p g₁ n₁ g₂ n₂ e) =
      splitPush M (Split.ofLabel hg e h₁ h₂) (cross M E K X Y p g₁
        (Split.ofLabel hg e h₁ h₂).legs.card g₂ (Split.ofLabel hg e h₁ h₂).legsᶜ.card
        (splitLabel (Split.ofLabel hg e h₁ h₂))) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  suffices key : ∀ a b (e' : Fin a ⊕ Fin b ≃ Fin n), a = n₁ → b = n₂ →
      (∀ i, ∃ j, e' (.inl i) = e (.inl j)) → 2 < 2 * g₁ + (a + 1) → 2 < 2 * g₂ + (b + 1) →
      labelPush M hg e' (cross M E K X Y p g₁ a g₂ b e') =
        labelPush M hg e (cross M E K X Y p g₁ n₁ g₂ n₂ e) by
    rw [splitPush_eq_labelPush]
    refine (key _ _ _ ?_ ?_ ?_ (Split.ofLabel hg e h₁ h₂).stable_fst
      (Split.ofLabel hg e h₁ h₂).stable_snd).symm
    · simp [Split.ofLabel]
    · have := card_labels e
      rw [Finset.card_compl, Split.ofLabel, Finset.card_map, Finset.card_univ, Fintype.card_fin,
        Fintype.card_fin]
      omega
    · intro i
      have hmem : splitLabel (Split.ofLabel hg e h₁ h₂) (.inl i) ∈
          (Split.ofLabel hg e h₁ h₂).legs := Finset.orderEmbOfFin_mem _ rfl i
      simp only [Split.ofLabel, Finset.mem_map, Finset.mem_univ, true_and] at hmem
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, hj.symm⟩
  rintro a b e' rfl rfl hmem ha hb
  obtain ⟨σ₁, σ₂, rfl⟩ := exists_sumCongr_trans e' e hmem
  rw [cross_sumCongr hX hY p e h₁ h₂, C.labelPush_sumCongr H hg e h₁ h₂]

/-- **The order of the sides does not matter** in the sum over the separating nodes. -/
theorem sum_splitPush_cross_comm (hE : ∀ x y, E x y = E y x) {g n : ℕ} (K : ℕ)
    (p : Fin n → ℕ × Fin r) :
    ∑ s : Split g n, splitPush M s
        (cross M E K X Y p s.genusFst s.legs.card s.genusSnd s.legsᶜ.card (splitLabel s)) =
      ∑ s : Split g n, splitPush M s
        (cross M E K Y X p s.genusFst s.legs.card s.genusSnd s.legsᶜ.card (splitLabel s)) := by
  classical
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have hg' : ∀ s : Split g n, s.genusSnd + s.genusFst = g := fun s => by
    have := s.genus_eq; omega
  let φ : Split g n → Split g n := fun s =>
    Split.ofLabel (hg' s) ((Equiv.sumComm _ _).trans (splitLabel s)) s.stable_snd s.stable_fst
  have hφ : Function.Bijective φ := by
    refine Finite.injective_iff_bijective.1 fun s t hst => ?_
    have hg₂ : s.genusSnd = t.genusSnd := congrArg Split.genusFst hst
    refine Split.ext' (by have := s.genus_eq; have := t.genus_eq; omega) fun i => ?_
    have hi := Finset.ext_iff.1 (congrArg Split.legs hst) i
    simp only [φ, Split.mem_legs_ofLabel, isLeft_sumComm_trans_symm, Bool.not_eq_true',
      ← Bool.not_eq_true, not_iff_not, isLeft_splitLabel_symm] at hi
    exact hi
  refine (Fintype.sum_bijective φ hφ _ _ fun s => ?_).symm
  refine Eq.trans ?_ (labelPush_cross hM hX hY K (hg' s) _ s.stable_snd s.stable_fst p)
  rw [cross_swap hE hY p _ s.stable_fst, C.labelPush_swap H _ _ _ s.stable_fst s.stable_snd,
    splitPush_eq_labelPush]

omit hM hX hY

/-- With a larger bound on the powers of `ψ`. -/
theorem cross_eq_of_le (C : GluingCalculus M) (H : IntersectionFacts M) (hX : IsVertexClass X)
    (hY : IsVertexClass Y) {K L n g₁ n₁ g₂ n₂ : ℕ} (hKL : K ≤ L) (p : Fin n → ℕ × Fin r)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (hK₁ : 3 * g₁ + (n₁ + 1) - 2 ≤ K) (hK₂ : 3 * g₂ + (n₂ + 1) - 2 ≤ K) :
    cross M E L X Y p g₁ n₁ g₂ n₂ e = cross M E K X Y p g₁ n₁ g₂ n₂ e := by
  refine pairSum_eq_of_le K E hKL fun x y hxy => ?_
  rcases hxy with hx | hy
  · rw [eq_zero_of_le C H hX h₁ (Fin.last n₁) _ (by simpa using hK₁.trans hx), pairClass, map_zero,
      zero_mul]
  · rw [eq_zero_of_le C H hY h₂ (Fin.last n₂) _ (by simpa using hK₂.trans hy), pairClass, map_zero,
      mul_zero]

variable (M) (E)

/-- The push-forward of two families from the separating nodes. -/
def node : IndexedFamily M r →ₗ[ℂ] IndexedFamily M r →ₗ[ℂ] IndexedFamily M r :=
  LinearMap.mk₂ ℂ (fun X Y g n p => if 2 < 2 * g + n then ∑ s : Split g n, splitPush M s
      (cross M E (3 * g + n) X Y p s.genusFst s.legs.card s.genusSnd s.legsᶜ.card (splitLabel s))
    else 0)
    (fun X X' Y => by
      funext g n p
      by_cases h : 2 < 2 * g + n <;>
        simp [h, cross, pairClass_add_left, pairSum_add, Finset.sum_add_distrib])
    (fun t X Y => by
      funext g n p
      by_cases h : 2 < 2 * g + n <;>
        simp [h, cross, pairClass_smul_left, pairSum_smul, Finset.smul_sum])
    (fun X Y Y' => by
      funext g n p
      by_cases h : 2 < 2 * g + n <;>
        simp [h, cross, pairClass_add_right, pairSum_add, Finset.sum_add_distrib])
    (fun t X Y => by
      funext g n p
      by_cases h : 2 < 2 * g + n <;>
        simp [h, cross, pairClass_smul_right, pairSum_smul, Finset.smul_sum])

/-- The push-forward of a family from the non-separating node. -/
def loop : IndexedFamily M r →ₗ[ℂ] IndexedFamily M r where
  toFun X g n p := if 2 < 2 * g + n then
      ∑ z : {g' : Fin g // (g' : ℕ) + 1 = g}, loopPush M z.2 (pairSum (3 * g + n) E fun x y =>
        X (z.1 : ℕ) (n + 2) (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y))
    else 0
  map_add' X Y := by
    funext g n p
    by_cases h : 2 < 2 * g + n <;> simp [h, pairSum_add, Finset.sum_add_distrib]
  map_smul' t X := by
    funext g n p
    by_cases h : 2 < 2 * g + n <;> simp [h, pairSum_smul, Finset.smul_sum]

variable {M} {E}

/-- The definition of the push-forward from the separating nodes, with any larger bound. -/
theorem node_apply (C : GluingCalculus M) (H : IntersectionFacts M) (hX : IsVertexClass X)
    (hY : IsVertexClass Y) {g n K : ℕ} (h : 2 < 2 * g + n) (hK : 3 * g + n ≤ K)
    (p : Fin n → ℕ × Fin r) :
    node M E X Y g n p = ∑ s : Split g n, splitPush M s
      (cross M E K X Y p s.genusFst s.legs.card s.genusSnd s.legsᶜ.card (splitLabel s)) := by
  refine (if_pos h).trans (Finset.sum_congr rfl fun s _ => congrArg _ ?_)
  have := s.genus_eq
  have := s.card_add_card_compl
  have := s.stable_fst
  have := s.stable_snd
  exact (cross_eq_of_le C H hX hY hK p _ s.stable_fst s.stable_snd (by omega) (by omega)).symm

/-- The definition of the push-forward from the non-separating node, with any larger bound. -/
theorem loop_apply (C : GluingCalculus M) (H : IntersectionFacts M) (hX : IsVertexClass X)
    {g n K : ℕ} (h : 2 < 2 * g + n) (hK : 3 * g + n ≤ K) (p : Fin n → ℕ × Fin r) :
    loop M E X g n p = ∑ z : {g' : Fin g // (g' : ℕ) + 1 = g}, loopPush M z.2
      (pairSum K E fun x y =>
        X (z.1 : ℕ) (n + 2) (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y)) := by
  refine (if_pos h).trans (Finset.sum_congr rfl fun z _ => congrArg _ ?_)
  have := z.2
  refine (pairSum_eq_of_le _ E hK fun x y hxy => ?_).symm
  rcases hxy with hx | hy
  · exact eq_zero_of_le C H hX (by omega) (Fin.last n).castSucc _ (by simp; omega)
  · exact eq_zero_of_le C H hX (by omega) (Fin.last (n + 1)) _ (by simp; omega)

include hM hX hY

/-- The order of the families does not matter. -/
theorem node_comm (hE : ∀ x y, E x y = E y x) : node M E X Y = node M E Y X := by
  funext g n p
  by_cases h : 2 < 2 * g + n
  · simpa [node, h] using sum_splitPush_cross_comm hM hX hY hE (3 * g + n) p
  · simp [node, h]

/-- The push-forward from the separating nodes, with one more point on either side. -/
theorem node_succ (hE : ∀ x y, E x y = E y x) {g n K : ℕ} (h : 2 < 2 * g + n)
    (hK : 3 * g + n + 1 ≤ K) (q : Fin (n + 1) → ℕ × Fin r) :
    node M E X Y g (n + 1) q = ∑ t : LegSplit g n 0 1, labelPush M t.genus_eq (addPoint t.label)
      (cross M E K X Y q t.genusFst t.legs.card t.genusSnd (t.legsᶜ.card + 1) (addPoint t.label) +
        cross M E K Y X q t.genusFst t.legs.card t.genusSnd (t.legsᶜ.card + 1)
          (addPoint t.label)) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have h1 := C.sum_splitPush_addOne H (isPairFamily_cross (K := K) (g := g) hE hX hY q)
  simp only [map_add, Finset.sum_add_distrib] at h1 ⊢
  rw [← sum_splitPush_cross_comm hM hX hY hE, ← two_smul ℂ,
    ← node_apply C H hX hY (by omega) (by omega)] at h1
  exact smul_right_injective _ two_ne_zero h1

omit hX hY in
/-- The definition of `tail`, for any family. -/
theorem isPushforward_tail_self (X : IndexedFamily M r) {g n : ℕ} (h : 2 < 2 * g + n)
    (p : Fin n → ℕ × Fin r) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) *
        ∑ x ∈ range (3 * g + n) ×ˢ univ, u x • X g (n + 1) (Fin.snoc p x))
      (tail M u X g n p) := by
  have e : tail M u X g n p = pushMap (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) *
        ∑ x ∈ range (3 * g + n) ×ˢ univ, u x • X g (n + 1) (Fin.snoc p x)) := dif_pos h
  rw [e]
  exact isPushforward_pushMap (exists_linearPush hM h _ _) _

/-- The new point on the second side of any separating node. -/
theorem isPushforward_forget_sum_labelPush {g n K L : ℕ} (h : 2 < 2 * g + n)
    (hK : 3 * g + n - 1 ≤ K) (p : Fin n → ℕ × Fin r) :
    IsPushforward (M.forget h) (M.integral g (n + 1)) (M.integral g n)
      (M.psiClass (Fin.last n) * ∑ x ∈ range K ×ˢ univ, u x •
        ∑ t : LegSplit g n 0 1, labelPush M t.genus_eq (addPoint t.label)
          (cross M E L X Y (Fin.snoc p x) t.genusFst t.legs.card t.genusSnd (t.legsᶜ.card + 1)
            (addPoint t.label)))
      (∑ s : Split g n, splitPush M s (cross M E L X (tail M u Y) p s.genusFst s.legs.card
        s.genusSnd s.legsᶜ.card (splitLabel s))) := by
  classical
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  let T := {t : LegSplit g n 0 1 // 2 < 2 * t.genusSnd + (t.legsᶜ.card + 1)}
  let ι : T ≃ Split g n :=
    { toFun := fun t => ⟨t.1.genusFst, t.1.genusSnd, t.1.legs, t.1.genus_eq, t.1.stable_fst, t.2⟩
      invFun := fun s => ⟨⟨s.genusFst, s.genusSnd, s.legs, s.genus_eq, s.stable_fst,
        by have := s.stable_snd; omega⟩, s.stable_snd⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← ι.sum_comp]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  rw [← Finset.sum_subset
    (Finset.subset_univ (univ.filter fun t : LegSplit g n 0 1 =>
      2 < 2 * t.genusSnd + (t.legsᶜ.card + 1)))
    fun t _ ht => by
      simp only [← map_smul, ← map_sum]
      exact C.psiClass_mul_labelPush_eq_zero H t.genus_eq t.label t.stable_fst t.stable_snd
        (by simpa using ht) _]
  rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  refine IsPushforward.sum fun t _ => ?_
  have hl : splitLabel (ι t) = t.1.label := Equiv.ext fun i => by
    rcases i with i | i <;> simp [splitLabel, Split.label, LegSplit.label, ι]
  rw [splitPush_eq_labelPush, hl]
  exact isPushforward_forget_labelPush hM hX hY u L t.1.genus_eq t.1.label h t.1.stable_fst t.2 p hK

/-- **A new point on a curve with a separating node** lies on one of the sides. -/
theorem tail_node (hE : ∀ x y, E x y = E y x) :
    tail M u (node M E X Y) = node M E (tail M u X) Y + node M E X (tail M u Y) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have hX' := isVertexClass_tail hM hX u
  have hY' := isVertexClass_tail hM hY u
  funext g n p
  by_cases h : 2 < 2 * g + n
  · refine IsPushforward.unique (H.eq_zero_of_integral_mul g n h)
      (isPushforward_tail_self hM u (node M E X Y) h p) ?_
    rw [node_comm hM hX' hY hE, add_comm (node M E Y (tail M u X))]
    simp only [Pi.add_apply, node_apply C H hX hY' h (Nat.le_succ (3 * g + n)),
      node_apply C H hY hX' h (Nat.le_succ (3 * g + n)), node_succ hM hX hY hE h le_rfl, map_add,
      Finset.sum_add_distrib, smul_add, mul_add]
    exact IsPushforward.add (isPushforward_forget_sum_labelPush hM hX hY u h (by omega) p)
      (isPushforward_forget_sum_labelPush hM hY hX u h (by omega) p)
  · simp [node, tail, h]

omit hY in
/-- **A new point on a curve with a non-separating node.** -/
theorem tail_loop : tail M u (loop M E X) = loop M E (tail M u X) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have hG := forgetGlueFacts_of_isDeligneMumford hM
  have hX' := isVertexClass_tail hM hX u
  funext g n p
  by_cases h : 2 < 2 * g + n
  · refine IsPushforward.unique (H.eq_zero_of_integral_mul g n h)
      (isPushforward_tail_self hM u (loop M E X) h p) ?_
    simp only [loop_apply C H hX' h (Nat.le_succ (3 * g + n)),
      loop_apply C H hX (show 2 < 2 * g + (n + 1) by omega) (le_refl (3 * g + n + 1))]
    simp only [Finset.smul_sum]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine IsPushforward.sum fun z _ => ?_
    have hz := z.2
    have hs : 2 < 2 * (z.1 : ℕ) + (n + 2) := by omega
    have hs' : 2 < 2 * (z.1 : ℕ) + (n + 1 + 2) := by omega
    simp only [← map_smul (loopPush M hz)]
    rw [← map_sum, C.psiClass_mul_loopPush H hz hs']
    refine IsPushforward.descend (hG.glueNonsep g z.1 n hz h hs)
      (C.integral_relabel z.1 (n + 3) hs' _) (C.isPushforward_loopPush hz hs' _) ?_
    refine IsPushforward.comp ?_ (C.isPushforward_loopPush hz hs _)
    rw [Finset.mul_sum]
    simp only [← LinearMap.mulLeft_apply (R := ℂ)]
    simp only [LinearMap.mulLeft_apply, ← pairSum_smul, ← pairSum_sum, map_pairSum]
    refine IsPushforward.sum fun a _ => IsPushforward.sum fun b _ => IsPushforward.smul _ ?_
    have hd : ComplexCohomology.pullback (M.relabel (g := z.1)
          (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))).hom
        (∑ x ∈ range (3 * g + n) ×ˢ univ, u x • (M.psiClass (Fin.last n).castSucc.castSucc *
          X z.1 (n + 1 + 2) (Fin.snoc (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) a :
            Fin (n + 2) → ℕ × Fin r) b))) =
        M.psiClass (Fin.last (n + 2)) * ∑ x ∈ range (3 * g + n) ×ˢ univ, u x •
          X z.1 (n + 2 + 1) (Fin.snoc (Fin.snoc (Fin.snoc p a : Fin (n + 1) → ℕ × Fin r) b :
            Fin (n + 2) → ℕ × Fin r) x) := by
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul, map_mul, C.relabel z.1 (n + 3) hs', hX.relabel z.1 (n + 3) hs',
        snoc_snoc_snoc_comp_cycleIcc, mul_smul_comm]
      refine congrArg (fun i => u x • (M.psiClass i * _)) ?_
      rw [Equiv.symm_apply_eq, Fin.cycleIcc_of_last (Fin.le_last _)]
    simp only [mul_smul_comm, hd]
    exact isPushforward_tail hM hX u hs (by omega) _
  · simp [loop, tail, h]

end Node

end FurtherTheory.Tail
