/-
The class of four points on a pair of spheres.
-/
import Canon.Lemmas.FurtherTheory.UnitalCohFT.FourPointClass

/-!
# The class of four points on a pair of spheres

Let `u` be an augmentation of the algebra and `f` a derivation along it.  If the class `p` is
symmetric and vanishes at the pairs of spheres with two marked points each, then on two glued
spheres the four points are on one of them, and the node carries the product of the vectors on the
other.

## Main definitions

* `FurtherTheory.CohFT.Splits`: this formula for the restriction to a pair of spheres.

## Main results

* `splits_of_two_le`: the formula holds.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon
open Finset

noncomputable section

namespace FurtherTheory.CohFT

variable {A : Type} [CommRing A] [Algebra ℂ A] {u f : A →ₗ[ℂ] ℂ}

/-- Multilinear maps agree if they do where a vector is the unit and where all vectors have
augmentation zero. -/
theorem multilinearMap_ext_of_unit {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
    [Module ℂ W] (hu : u 1 = 1) {F G : MultilinearMap ℂ (fun _ : ι => A) W}
    (h1 : ∀ v j, v j = 1 → F v = G v) (h0 : ∀ v, (∀ j, u (v j) = 0) → F v = G v) : F = G := by
  suffices h : ∀ (s : Finset ι) v, (∀ j ∉ s, u (v j) = 0) → F v = G v from
    MultilinearMap.ext fun v => h univ v fun j hj => absurd (mem_univ j) hj
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun v hv => h0 v fun j => hv j (notMem_empty j)
  | insert j s hj ih =>
    intro v hv
    have hs : ∀ F : MultilinearMap ℂ (fun _ : ι => A) W, F v =
        u (v j) • F (Function.update v j 1) + F (Function.update v j (v j - u (v j) • 1)) :=
      fun F => by
        rw [← F.map_update_smul, ← F.map_update_add, add_sub_cancel, Function.update_eq_self]
    rw [hs F, hs G, h1 _ j (Function.update_self ..), ih _ fun k hk => ?_]
    rcases eq_or_ne k j with rfl | hkj
    · rw [Function.update_self, map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]
    · rw [Function.update_of_ne hkj]
      exact hv k fun h => (mem_insert.1 h).elim hkj hk

/-- The product of the last vectors in the last place of a multilinear map. -/
def lastProd {W : Type*} [AddCommGroup W] [Module ℂ W] {a : ℕ}
    (Φ : MultilinearMap ℂ (fun _ : Fin (a + 1) => A) W) (b : ℕ) :
    MultilinearMap ℂ (fun _ : Fin a ⊕ Fin b => A) W :=
  (TensorProduct.lift LinearMap.id).compMultilinearMap
    (Φ.curryRight.domCoprod (MultilinearMap.mkPiAlgebra ℂ (Fin b) A))

/-- The value of `lastProd`. -/
theorem lastProd_apply {W : Type*} [AddCommGroup W] [Module ℂ W] {a : ℕ}
    (Φ : MultilinearMap ℂ (fun _ : Fin (a + 1) => A) W) (b : ℕ) (w : Fin a ⊕ Fin b → A) :
    lastProd Φ b w = Φ (Fin.snoc (w ∘ Sum.inl) (∏ i, w (Sum.inr i))) := by
  simp [lastProd]
  rfl

variable {M : ModuliIntersectionData.{1}} (u f) (p : ComplexCohomology (M.space 0 4))

/-- On two glued spheres the four points are on one of them. -/
def Splits {n₁ n₂ n : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (w : Fin n₁ ⊕ Fin n₂ → A) : Prop :=
  ComplexCohomology.pullback (labelGlue M (Nat.add_zero 0) e)
      (fourPointClass M u f p n (w ∘ e.symm)) =
    ComplexCohomology.pullback
        (ContinuousMap.fst : C(M.space 0 (n₁ + 1) × M.space 0 (n₂ + 1), M.space 0 (n₁ + 1)))
        (fourPointClass M u f p (n₁ + 1) (Fin.snoc (w ∘ Sum.inl) (∏ i, w (Sum.inr i)))) +
      ComplexCohomology.pullback
        (ContinuousMap.snd : C(M.space 0 (n₁ + 1) × M.space 0 (n₂ + 1), M.space 0 (n₂ + 1)))
        (fourPointClass M u f p (n₂ + 1) (Fin.snoc (w ∘ Sum.inr) (∏ i, w (Sum.inl i))))

variable {u f p} (hM : M.IsDeligneMumford)
  (hp : ∀ σ : Equiv.Perm (Fin 4), ComplexCohomology.pullback (M.relabel (g := 0) σ).hom p = p)
  {n₁ n₂ n : ℕ} {e : Fin n₁ ⊕ Fin n₂ ≃ Fin n} {w : Fin n₁ ⊕ Fin n₂ → A}

include hM hp

/-- The labels do not matter. -/
theorem Splits.trans (h : Splits u f p e w) (e' : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    Splits u f p e' w := by
  have h' := relabel_comp_labelGlue M (Nat.add_zero 0) e (e.symm.trans e')
  rw [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans] at h'
  rw [Splits, ← h', ← singularCohomologyRingMap_map, pullback_relabel_fourPointClass hM hp]
  refine Eq.trans ?_ h
  congr 2
  funext i
  simp

omit hM hp in
/-- The spheres may be exchanged. -/
theorem Splits.swap (h : Splits u f p e w) :
    Splits u f p ((Equiv.sumComm _ _).trans e) (w ∘ Sum.swap) := by
  have h' := congrArg (ComplexCohomology.pullback (ContinuousMap.prodSwap :
    C(M.space 0 (n₂ + 1) × M.space 0 (n₁ + 1), M.space 0 (n₁ + 1) × M.space 0 (n₂ + 1)))) h
  rw [singularCohomologyRingMap_map, ← labelGlue_swap M _ (Nat.add_zero 0), map_add,
    singularCohomologyRingMap_map, singularCohomologyRingMap_map] at h'
  refine Eq.trans ?_ (h'.trans (add_comm _ _))
  congr 2
  funext i
  simp

/-- The points of the spheres may be permuted. -/
theorem Splits.perm (h : Splits u f p e w) (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) :
    Splits u f p ((σ₁.sumCongr σ₂).trans e) (w ∘ σ₁.sumCongr σ₂) := by
  have hs : ∀ {X : Type 1} [TopologicalSpace X] {k : ℕ} (q : C(X, M.space 0 (k + 1)))
      (v : Fin k → A) (σ : Equiv.Perm (Fin k)) (x : A),
      ComplexCohomology.pullback ((M.relabel (g := 0) (extendPerm σ)).hom.comp q)
          (fourPointClass M u f p (k + 1) (Fin.snoc v x)) =
        ComplexCohomology.pullback q (fourPointClass M u f p (k + 1) (Fin.snoc (v ∘ σ) x)) :=
    fun q v σ x => by
      rw [← singularCohomologyRingMap_map, pullback_relabel_fourPointClass hM hp]
      refine congrArg (fun y => ComplexCohomology.pullback q (fourPointClass M u f p _ y))
        (funext fun i => ?_)
      cases i using Fin.lastCases <;> simp [extendPerm_last, extendPerm_castSucc]
  have h' := congrArg (ComplexCohomology.pullback ((M.relabel (g := 0) (extendPerm σ₁)).hom.prodMap
    (M.relabel (g := 0) (extendPerm σ₂)).hom)) h
  rw [singularCohomologyRingMap_map, ← labelGlue_sumCongr M _, map_add,
    singularCohomologyRingMap_map, singularCohomologyRingMap_map,
    show (ContinuousMap.fst : C(M.space 0 (n₁ + 1) × M.space 0 (n₂ + 1), M.space 0 (n₁ + 1))).comp
      ((M.relabel (g := 0) (extendPerm σ₁)).hom.prodMap (M.relabel (g := 0) (extendPerm σ₂)).hom) =
      (M.relabel (g := 0) (extendPerm σ₁)).hom.comp ContinuousMap.fst from rfl,
    show (ContinuousMap.snd : C(M.space 0 (n₁ + 1) × M.space 0 (n₂ + 1), M.space 0 (n₂ + 1))).comp
      ((M.relabel (g := 0) (extendPerm σ₁)).hom.prodMap (M.relabel (g := 0) (extendPerm σ₂)).hom) =
      (M.relabel (g := 0) (extendPerm σ₂)).hom.comp ContinuousMap.snd from rfl,
    hs, hs, ← Equiv.prod_comp σ₁, ← Equiv.prod_comp σ₂] at h'
  refine Eq.trans ?_ h'
  congr 2
  funext i
  simp

/-- A new point with the unit on the second sphere. -/
theorem splits_of_last (hu : u 1 = 1) (hf : f 1 = 0) (hn₁ : 2 ≤ n₁) {m : ℕ} (hm : 1 ≤ m)
    (h' : n₁ + m = n) (h'' : n₁ + (m + 1) = n + 1)
    (ih : 2 ≤ m → ∀ w : Fin n₁ ⊕ Fin m → A, Splits u f p (blockLabel h') w)
    {w : Fin n₁ ⊕ Fin (m + 1) → A} (hw : w (Sum.inr (Fin.last m)) = 1) :
    Splits u f p (blockLabel h'') w := by
  let w₀ : Fin n₁ ⊕ Fin m → A := Sum.elim (w ∘ Sum.inl) fun i => w (Sum.inr i.castSucc)
  have hn : 2 < 2 * 0 + n := by omega
  have hl : ∀ i, blockLabel h'' (Sum.inl i) = (blockLabel h' (Sum.inl i)).castSucc := fun i =>
    Fin.ext (by simp [blockLabel])
  have hr : ∀ i : Fin m, blockLabel h'' (Sum.inr i.castSucc) =
      (blockLabel h' (Sum.inr i)).castSucc := fun i => Fin.ext (by simp [blockLabel])
  have hs : w ∘ (blockLabel h'').symm = Fin.snoc (w₀ ∘ (blockLabel h').symm) 1 := by
    rw [Equiv.comp_symm_eq]
    funext i
    rcases i with i | i
    · simp [hl, w₀]
    · cases i using Fin.lastCases with
      | cast i => simp [hr, w₀]
      | last =>
        rw [Function.comp_apply, show blockLabel h'' (Sum.inr (Fin.last m)) = Fin.last n from
          Fin.ext (by simp [blockLabel]; omega), Fin.snoc_last, hw]
  rw [Splits, hs, fourPointClass_snoc_one hM hu hf hn, singularCohomologyRingMap_map]
  rcases hm.eq_or_lt with rfl | hm'
  · subst h'
    have : (M.forget hn).comp (labelGlue M (Nat.add_zero 0) (blockLabel h'')) =
        ContinuousMap.fst := by
      rw [labelGlue_blockLabel]
      exact ContinuousMap.ext fun x => forget_glueSphere_apply hM hn x.2 x.1
    have hw₀ : w₀ ∘ (blockLabel (rfl : n₁ + 1 = n₁ + 1)).symm =
        Fin.snoc (w ∘ Sum.inl) (∏ i, w (Sum.inr i)) := by
      rw [Equiv.comp_symm_eq, Fin.prod_univ_castSucc, hw, mul_one, Fin.prod_univ_one]
      funext i
      rcases i with i | i
      · rw [Function.comp_apply, show blockLabel rfl (Sum.inl i) = i.castSucc from
          Fin.ext (by simp [blockLabel]), Fin.snoc_castSucc]
        rfl
      · rw [Function.comp_apply, show blockLabel rfl (Sum.inr i) = Fin.last n₁ from
          Fin.ext (by simp [blockLabel]), Fin.snoc_last, Subsingleton.elim i 0]
        rfl
    rw [this, fourPointClass_of_lt _ _ _ (show 1 + 1 + 1 < 4 by norm_num), _root_.zero_apply,
      map_zero, add_zero, hw₀]
  · have : (M.forget hn).comp (labelGlue M (Nat.add_zero 0) (blockLabel h'')) =
        (labelGlue M (Nat.add_zero 0) (blockLabel h')).comp
          ((ContinuousMap.id _).prodMap (forgetPenultimate M (by omega))) := by
      rw [labelGlue_blockLabel, labelGlue_blockLabel]
      exact ContinuousMap.ext fun x => forget_glueSep_right M hM _ h' h'' hn _ x.1 x.2
    have hb : w ∘ Sum.inr = Fin.snoc (w₀ ∘ Sum.inr) 1 := by
      funext i
      cases i using Fin.lastCases <;> simp [hw, w₀]
    rw [this, ← singularCohomologyRingMap_map, ih hm' w₀, map_add, singularCohomologyRingMap_map,
      singularCohomologyRingMap_map, Fin.prod_univ_castSucc, hw, mul_one]
    refine congrArg₂ _ rfl ?_
    rw [hb, ← snoc_snoc_comp_swap, ← pullback_relabel_fourPointClass hM hp,
      fourPointClass_snoc_one hM hu hf (by omega), singularCohomologyRingMap_map,
      singularCohomologyRingMap_map]
    rfl

omit hM hp in
/-- A product of two vectors of augmentation zero is killed by the augmentation and by its
derivation. -/
theorem apply_prod_eq_zero (hu : ∀ a b, u (a * b) = u a * u b)
    (hf : ∀ a b, f (a * b) = f a * u b + u a * f b) {m : ℕ} (hm : 2 ≤ m) {v : Fin m → A}
    (hv : ∀ i, u (v i) = 0) : u (∏ i, v i) = 0 ∧ f (∏ i, v i) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, hf, hu, hu, hv, hv]
  simp

/-- **On two glued spheres the four points are on one of them.** -/
theorem splits_of_two_le (hu1 : u 1 = 1) (hu : ∀ a b, u (a * b) = u a * u b)
    (hf : ∀ a b, f (a * b) = f a * u b + u a * f b)
    (hp0 : ∀ e : Fin 2 ⊕ Fin 2 ≃ Fin 4,
      ComplexCohomology.pullback (labelGlue M (Nat.add_zero 0) e) p = 0)
    (h₁ : 2 ≤ n₁) (h₂ : 2 ≤ n₂) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (w : Fin n₁ ⊕ Fin n₂ → A) :
    Splits u f p e w := by
  have hf1 : f 1 = 0 := by simpa [hu1] using hf 1 1
  induction n generalizing n₁ n₂ with
  | zero => exact absurd (card_labels e) (by omega)
  | succ n ih =>
    have hlast : ∀ {n₁ m : ℕ} (h₁ : 2 ≤ n₁) (h₂ : 2 ≤ m + 1)
        (e : Fin n₁ ⊕ Fin (m + 1) ≃ Fin (n + 1)) {w : Fin n₁ ⊕ Fin (m + 1) → A},
        w (Sum.inr (Fin.last m)) = 1 → Splits u f p e w := fun h₁ h₂ e w hw =>
      (splits_of_last hM hp hu1 hf1 h₁ (by omega) (by have := card_labels e; omega)
        (card_labels e) (fun hm w => ih h₁ hm _ w) hw).trans hM hp e
    have hright : ∀ {n₁ n₂ : ℕ} (h₁ : 2 ≤ n₁) (h₂ : 2 ≤ n₂) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin (n + 1))
        {w : Fin n₁ ⊕ Fin n₂ → A} (k : Fin n₂), w (Sum.inr k) = 1 → Splits u f p e w := by
      intro n₁ n₂ h₁ h₂ e w k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₂ ≠ 0)
      have h := (hlast h₁ h₂ e (w := w ∘ (Equiv.sumCongr 1 (Equiv.swap k (Fin.last m))))
        (by simpa using hk)).perm hM hp 1 (Equiv.swap k (Fin.last m))
      convert h.trans hM hp e using 1
      funext i
      rcases i with i | i <;> simp
    let F := (ComplexCohomology.pullback
      (labelGlue M (Nat.add_zero 0) e)).toLinearMap.compMultilinearMap
        ((fourPointClass M u f p (n + 1)).domDomCongr e.symm)
    let G := (ComplexCohomology.pullback
        (ContinuousMap.fst : C(M.space 0 (n₁ + 1) × M.space 0 (n₂ + 1),
          M.space 0 (n₁ + 1)))).toLinearMap.compMultilinearMap
            (lastProd (fourPointClass M u f p (n₁ + 1)) n₂) +
      (ComplexCohomology.pullback
        (ContinuousMap.snd : C(M.space 0 (n₁ + 1) × M.space 0 (n₂ + 1),
          M.space 0 (n₂ + 1)))).toLinearMap.compMultilinearMap
            ((lastProd (fourPointClass M u f p (n₂ + 1)) n₁).domDomCongr (Equiv.sumComm _ _))
    have hFG : ∀ w, F w = G w ↔ Splits u f p e w := fun w => by
      simp only [F, G, Splits, _root_.add_apply, LinearMap.compMultilinearMap_apply,
        lastProd_apply, MultilinearMap.domDomCongr_apply]
      rfl
    refine (hFG w).1 (DFunLike.congr_fun (multilinearMap_ext_of_unit hu1 (fun w j hj => ?_)
      fun w hw => ?_) w)
    · rw [hFG]
      rcases j with j | j
      · convert ((hright h₂ h₁ ((Equiv.sumComm _ _).trans e) (w := w ∘ Sum.swap) j hj).swap).trans
          hM hp e using 1
        funext i
        simp
      · exact hright h₁ h₂ e j hj
    · have h0 : ∀ {a b : ℕ} (v : Fin a → A) (v' : Fin b → A), 2 ≤ b → (∀ i, u (v' i) = 0) →
          fourPointClass M u f p (a + 1) (Fin.snoc v (∏ i, v' i)) = 0 := fun v v' hb hv =>
        fourPointClass_eq_zero (i := Fin.last _)
          ((congrArg u (Fin.snoc_last _ _)).trans (apply_prod_eq_zero hu hf hb hv).1)
          ((congrArg f (Fin.snoc_last _ _)).trans (apply_prod_eq_zero hu hf hb hv).2)
      rw [hFG, Splits, h0 _ _ h₂ fun i => hw _, h0 _ _ h₁ fun i => hw _, map_zero, map_zero,
        add_zero]
      have hc := card_labels e
      rcases (show 4 ≤ n + 1 by omega).eq_or_lt with h4 | h4
      · obtain ⟨rfl, rfl, rfl⟩ : n = 3 ∧ n₁ = 2 ∧ n₂ = 2 := by omega
        rw [fourPointClass_four, map_smul, hp0, smul_zero]
      · rw [fourPointClass_eq_zero_of_lt h4 (v := w ∘ e.symm) fun i => hw _, map_zero]

end FurtherTheory.CohFT
