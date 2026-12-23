/-
The class of the curves with a node.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly

/-!
# The class of the curves with a node

The boundary of the Deligne–Mumford spaces, each node counted once, gives a class of degree two.
Along a gluing map it pulls back to the boundary classes of the pieces less the cotangent line
classes at the node, whose sum is minus the normal class.

## Main definitions

* `FurtherTheory.nodeClass M g n`: half of the push-forwards of one along all gluings of one node.

## Main results

* `pullback_relabel_nodeClass`, `pullback_glueSep_nodeClass`, `pullback_glueNonsep_nodeClass`,
  `pullback_forget_nodeClass`.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace FurtherTheory

variable (M : ModuliIntersectionData.{1}) {g n g₁ n₁ g₂ n₂ : ℕ}

/-- The class of the curves with a node. -/
def nodeClass (g n : ℕ) : ComplexCohomology (M.space g n) :=
  boundaryPush M g n (fun _ => 1) fun _ => 1

/-- The class one on all curves with a separating node. -/
theorem isPairFamily_one : IsPairFamily M (g := g) (n := n) fun _ _ _ _ _ _ => 1 :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ => (map_one _).symm, fun _ _ _ _ _ _ _ _ _ => (map_one _).symm⟩

variable {M} (hM : M.IsDeligneMumford)
include hM

/-- The class of the curves with a node does not see the labels. -/
theorem pullback_relabel_nodeClass (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)) :
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (nodeClass M g n) = nodeClass M g n := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  rw [nodeClass, boundaryPush, map_smul, map_add, map_sum, map_sum]
  refine congrArg _ (congrArg₂ (· + ·) ?_ ?_)
  · let φ : Split g n → Split g n := fun s =>
      Split.ofLabel s.genus_eq ((splitLabel s).trans σ.symm) s.stable_fst s.stable_snd
    have hφ : Function.Bijective φ := by
      refine (Finite.injective_iff_bijective).1 fun s t hst => ?_
      have hlegs := congrArg Split.legs hst
      simp only [φ, Split.legs_ofLabel_trans, Split.ofLabel_splitLabel] at hlegs
      exact Split.ext (congrArg Split.genusFst hst :) (congrArg Split.genusSnd hst :)
        (Finset.map_injective _ hlegs)
    refine Fintype.sum_bijective φ hφ _ _ fun s => ?_
    rw [splitPush_eq_labelPush, C.pullback_relabel_labelPush H s.genus_eq _ s.stable_fst
      s.stable_snd]
    exact C.labelPush_eq_splitPush H (isPairFamily_one M) s.genus_eq
      ((splitLabel s).trans σ.symm) s.stable_fst s.stable_snd
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [C.pullback_relabel_loopPush H z.2 (by have := z.2; omega), map_one]

/-- **The class at a non-separating node.** -/
theorem pullback_glueNonsep_nodeClass {g' : ℕ} (h : g' + 1 = g) (hn : 1 ≤ n) :
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (nodeClass M g n) =
      nodeClass M g' (n + 2) -
        (M.psiClass (Fin.last n).castSucc + M.psiClass (Fin.last (n + 1))) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have hs : 2 < 2 * g' + (n + 2) := by omega
  have hsep : ∀ s : Split g n, ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom
      (splitPush M s 1) =
        (∑ z : {z : Fin s.genusFst // (z : ℕ) + 1 = s.genusFst},
          labelPush M (show (z.1 : ℕ) + s.genusSnd = g' by
            have := z.2; have := s.genus_eq; omega) (addPairLeft (splitLabel s)) 1) +
        ∑ z : {z : Fin s.genusSnd // (z : ℕ) + 1 = s.genusSnd},
          labelPush M (show s.genusFst + (z.1 : ℕ) = g' by
            have := z.2; have := s.genus_eq; omega) (addPairRight (splitLabel s)) 1 := fun s => by
    rw [splitPush_eq_labelPush, C.glueNonsep_labelPush g g' n h _ _ _ _ s.genus_eq (splitLabel s)
      s.stable_fst s.stable_snd]
    simp only [map_one]
  have hloop := C.glueNonsep_loopPush g g' n h hn hs 1 (map_one _)
  simp only [map_one, mul_one] at hloop
  rw [nodeClass, nodeClass, boundaryPush, boundaryPush, map_smul, map_add, map_sum, map_sum,
    Finset.sum_congr rfl fun s _ => hsep s, Fintype.sum_eq_single ⟨⟨g', by omega⟩, h⟩
      (fun x hx => absurd (Subtype.ext (Fin.ext (by have := x.2; simp; omega))) hx), hloop,
    C.sum_splitPush_addTwo H (isPairFamily_one M) h]
  module

/-- **The class at a separating node.** -/
theorem pullback_glueSep_nodeClass (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    ComplexCohomology.pullback (M.glueSep h h').hom (nodeClass M g n) =
      pullFst (nodeClass M g₁ (n₁ + 1) - M.psiClass (Fin.last n₁)) +
        pullSnd (nodeClass M g₂ (n₂ + 1) - M.psiClass (Fin.last n₂)) := by
  subst h h'
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have hsep := C.glueSep_labelPush g₁ n₁ g₂ n₂ h₁ h₂ _ (isPairFamily_one M) Unit
    (fun _ => {()}) (fun _ _ => 1) (fun _ _ => 1) (fun _ => {()}) (fun _ _ => 1) (fun _ _ => 1)
    (fun t => by simp) fun t => by simp
  have hloop : ∑ x : {x : Fin (g₁ + g₂) // (x : ℕ) + 1 = g₁ + g₂}, ComplexCohomology.pullback
      (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)).hom
      (loopPush M x.2 (1 : ComplexCohomology (M.space (x.1 : ℕ) (n₁ + n₂ + 2)))) =
      pullFst (∑ z : {z : Fin g₁ // (z : ℕ) + 1 = g₁}, loopPush M (n := n₁ + 1) z.2 1) +
        pullSnd (∑ z : {z : Fin g₂ // (z : ℕ) + 1 = g₂}, loopPush M (n := n₂ + 1) z.2 1) := by
    by_cases h0 : g₁ + g₂ = 0
    · rw [Finset.sum_eq_zero fun x _ => (by have := x.2; omega : False).elim,
        Finset.sum_eq_zero fun x _ => (by have := x.2; omega : False).elim,
        Finset.sum_eq_zero fun x _ => (by have := x.2; omega : False).elim, map_zero, map_zero,
        add_zero]
    · obtain ⟨g', hg'⟩ : ∃ g', g' + 1 = g₁ + g₂ := ⟨g₁ + g₂ - 1, by omega⟩
      have := C.glueSep_loopPush g' g₁ n₁ g₂ n₂ hg' h₁ h₂ 1 (map_one _) Unit
        (fun _ => {()}) (fun _ _ => 1) (fun _ _ => 1) (fun _ => {()}) (fun _ _ => 1) (fun _ _ => 1)
        (fun t => by simp) fun t => by simp
      rw [Fintype.sum_eq_single ⟨⟨g', by omega⟩, hg'⟩
        (fun x hx => absurd (Subtype.ext (Fin.ext (by have := x.2; simp; omega))) hx)]
      simpa using this
  have h₁' := C.sum_splitPush_addOne H (isPairFamily_one M (g := g₁) (n := n₁ + 1))
  have h₂' := C.sum_splitPush_addOne H (isPairFamily_one M (g := g₂) (n := n₂ + 1))
  rw [nodeClass, nodeClass, nodeClass, boundaryPush, boundaryPush, boundaryPush, map_smul, map_add,
    hsep, map_sum, hloop, h₁', h₂']
  have hf : ContinuousMap.fst = (⟨Prod.fst, continuous_fst⟩ :
    C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1))) := rfl
  have hg : ContinuousMap.snd = (⟨Prod.snd, continuous_snd⟩ :
    C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1))) := rfl
  simp only [Finset.sum_singleton, map_one, mul_one, one_mul, map_smul, map_add, map_sub, map_sum,
    smul_add, hf, hg]
  module

/-- Forgetting a point of the push-forward of one along a separating gluing. -/
theorem pullback_forget_labelPush_blockLabel (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (h : 2 < 2 * (g₁ + g₂) + (n₁ + n₂)) :
    ComplexCohomology.pullback (M.forget h)
        (labelPush M rfl (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)) 1) =
      labelPush M (add_comm g₂ g₁) (newPointLabel rfl) 1 +
        labelPush M rfl (addPoint (blockLabel (rfl : n₁ + n₂ = n₁ + n₂))) 1 := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have hB := forgetSepBaseChange_of_sectionBaseChange hM (sectionBaseChange_of_isDeligneMumford hM)
    (forgetFacts_of_isDeligneMumford hM)
  refine pullback_forget_eq_add hM hB h h₁ h₂ (y := 1) ?_ ?_ ?_
  · rw [← labelGlue_blockLabel]
    exact C.isPushforward_labelPush rfl _ h₁ h₂ 1
  · intro γ
    have hp := C.isPushforward_labelPush (add_comm g₂ g₁) (newPointLabel rfl) h₂ (by omega) 1 γ
    have hr := C.pairIntegral_relabel g₂ (n₂ + 1) g₁ (n₁ + 2) h₂ (by omega) 1
      (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))
      (ComplexCohomology.pullback ContinuousMap.prodSwap
        (ComplexCohomology.pullback (glueSepLeft M rfl rfl) γ))
    rw [C.pairIntegral_swap g₂ (n₂ + 1) g₁ (n₁ + 2) h₂ (by omega), M.relabel_one,
      singularCohomologyRingMap_map, singularCohomologyRingMap_map] at hr
    rw [hp, map_one, one_mul, one_mul, ← hr, labelGlue_newPointLabel rfl]
    rfl
  · intro γ
    have hp := C.isPushforward_labelPush rfl (addPoint (blockLabel (rfl : n₁ + n₂ = n₁ + n₂))) h₁
      (by omega) 1 γ
    have hr := C.pairIntegral_relabel g₁ (n₁ + 1) g₂ (n₂ + 2) h₁ (by omega) 1
      (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))
      (ComplexCohomology.pullback (M.glueSep (g₁ := g₁) (n₁ := n₁) (g₂ := g₂) (n₂ := n₂ + 1) rfl
        (rfl : n₁ + (n₂ + 1) = n₁ + n₂ + 1)).hom γ)
    rw [M.relabel_one, singularCohomologyRingMap_map] at hr
    have e : addPoint (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)) =
        blockLabel (rfl : n₁ + (n₂ + 1) = n₁ + n₂ + 1) := Equiv.ext fun x => by
      rcases x with i | i
      · simp [addPoint, blockLabel]; rfl
      · induction i using Fin.lastCases with
        | last => exact (addPoint_inr_last _).trans (Fin.ext (by simp [blockLabel]))
        | cast j => exact (addPoint_inr_castSucc _ _).trans (Fin.ext (by simp [blockLabel]))
    rw [hp, map_one, one_mul, one_mul, e, labelGlue_blockLabel]
    exact hr.symm

omit hM in
/-- Adding a point commutes with relabelling. -/
theorem addPoint_trans (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (σ : Equiv.Perm (Fin n)) :
    addPoint (e.trans σ) = (addPoint e).trans (extendPerm σ) := Equiv.ext fun x => by
  rcases x with i | i
  · rw [addPoint_inl_apply, Equiv.trans_apply, Equiv.trans_apply, addPoint_inl_apply,
      extendPerm_castSucc]
  · induction i using Fin.lastCases with
    | last => rw [addPoint_inr_last, Equiv.trans_apply, addPoint_inr_last, extendPerm_last]
    | cast j => rw [addPoint_inr_castSucc, Equiv.trans_apply, Equiv.trans_apply,
        addPoint_inr_castSucc, extendPerm_castSucc]

/-- **Forgetting a point after a separating gluing**: the point was on one of the two sides. -/
theorem pullback_forget_labelPush (hg : g₁ + g₂ = g) (hg' : g₂ + g₁ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (h : 2 < 2 * g + n) :
    ComplexCohomology.pullback (M.forget h) (labelPush M hg e 1) =
      labelPush M hg' (addPoint ((Equiv.sumComm _ _).trans e)) 1 +
        labelPush M hg (addPoint e) 1 := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  obtain rfl := card_labels e
  subst hg
  have he : (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)).trans (labelPerm e)⁻¹.symm = e := by
    rw [← Equiv.Perm.inv_def, inv_inv]
    exact Equiv.ext fun x => by simp [labelPerm, blockLabel]
  have h0 := C.pullback_relabel_labelPush H rfl (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)) h₁ h₂
    (labelPerm e)⁻¹ 1
  rw [he] at h0
  rw [← h0, singularCohomologyRingMap_map, ← forget_comp_relabel_extendPerm hM,
    ← singularCohomologyRingMap_map, pullback_forget_labelPush_blockLabel hM h₁ h₂ h, map_add,
    C.pullback_relabel_labelPush H _ _ h₂ (by omega),
    C.pullback_relabel_labelPush H _ _ h₁ (by omega),
    newPointLabel, ← extendPerm_symm, ← addPoint_trans, ← addPoint_trans, Equiv.trans_assoc, he]

/-- Integration over the product with the point. -/
theorem pairIntegral_zero_three (h : 2 < 2 * g + n) (pt : M.space 0 3)
    (x : ComplexCohomology (M.space g n × M.space 0 3)) :
    pairIntegral M g n 0 3 x = M.integral g n (ComplexCohomology.pullback
      (⟨fun y => (y, pt), by fun_prop⟩ : C(M.space g n, M.space g n × M.space 0 3)) x) := by
  have := subsingleton_space_zero_three hM
  refine LinearMap.congr_fun (f := pairIntegral M g n 0 3) (g := (M.integral g n).comp
    (ComplexCohomology.pullback
      (⟨fun y => (y, pt), by fun_prop⟩ : C(M.space g n, M.space g n × M.space 0 3))).toLinearMap)
    (linearMap_ext_cross (finiteDimensional_cohomology_space hM h) fun p q a b => ?_) x
  rw [pairIntegral_cross hM, eq_valueAt_smul_one pt (ComplexCohomology.of q b),
    LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  simp only [map_smul, map_one, mul_smul_comm, mul_one,
    (integralFacts_of_isDeligneMumford hM).integral_one, singularCohomologyRingMap_map]
  exact congrArg _ (congrArg _ (DFunLike.congr_fun
    (singularCohomologyRingMap_id ℂ (X := M.space g n)) _).symm)

/-- **The class of a section** is the push-forward of one from the curves with a sphere that has
this point and the new one. -/
theorem labelPush_addPoint_eq_sectionClass {m : ℕ} (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1))
    (pt : M.space 0 3) {D : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D) :
    labelPush M (add_zero g) (addPoint ((blockLabel (rfl : m + 1 = m + 1)).trans
      (Equiv.swap i (Fin.last m)))) 1 = D := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  set e := (blockLabel (rfl : m + 1 = m + 1)).trans (Equiv.swap i (Fin.last m)) with he
  have hp : labelPerm e = Equiv.swap i (Fin.last m) := by
    rw [he]
    exact Equiv.ext fun x => by simp [labelPerm, blockLabel]
  have hsec : sectionMap M i pt = (labelGlue M (add_zero g) (addPoint e)).comp
      ((⟨fun y => (y, pt), by fun_prop⟩ :
          C(M.space g (m + 1), M.space g (m + 1) × M.space 0 3)).comp
        (M.relabel (g := g) (Equiv.swap i (Fin.last m))).hom) := by
    rw [sectionMap_eq, labelGlue, labelPerm_addPoint, hp]
    rfl
  refine StableMappingClass.IsPushforward.unique
    (H.eq_zero_of_integral_mul g (m + 1 + 1) (by omega))
    (C.isPushforward_labelPush (add_zero g) (addPoint e) h (by omega) 1) fun γ => ?_
  have hr := C.integral_relabel g (m + 1) h (Equiv.swap i (Fin.last m))
    (ComplexCohomology.pullback (⟨fun y => (y, pt), by fun_prop⟩ :
      C(M.space g (m + 1), M.space g (m + 1) × M.space 0 3))
        (ComplexCohomology.pullback (labelGlue M (add_zero g) (addPoint e)) γ))
  rw [← pairIntegral_zero_three hM h pt, singularCohomologyRingMap_map,
    singularCohomologyRingMap_map] at hr
  rw [hD, one_mul, one_mul, hsec, ← hr]

/-- Forgetting a point after a non-separating gluing. -/
theorem pullback_forget_loopPush {g' : ℕ} (hg : g' + 1 = g) (h : 2 < 2 * g + n) :
    ComplexCohomology.pullback (M.forget h) (loopPush M (n := n) hg 1) =
      loopPush M (n := n + 1) hg 1 := by
  have hs : 2 < 2 * g' + (n + 2) := by omega
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have h1 := isPushforward_pullback_forget_glueNonsep hM (gluingBaseChange_of_isDeligneMumford hM)
    hg h hs (C.isPushforward_loopPush hg hs 1)
  have h2 := IsPushforward.comp_of_integral_eq (C.integral_relabel g' (n + 3) (by omega)
    (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))))
    (C.isPushforward_loopPush (n := n + 1) hg (by omega) 1)
  rw [map_one] at h1 h2
  exact StableMappingClass.IsPushforward.unique
    (H.eq_zero_of_integral_mul g (n + 1) (by omega)) h1 h2

/-- The push-forwards of one with the new point on the second side. -/
theorem labelPush_addPoint_eq_splitPush (hg : g₁ + g₂ = g) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1 + 1)) {s : Split g (n + 1)}
    (hs : s.genusFst = g₁) (hl : ∀ i, i ∈ s.legs ↔ ((addPoint e).symm i).isLeft) :
    labelPush M hg (addPoint e) 1 = splitPush M s 1 := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  obtain rfl : s = Split.ofLabel hg (addPoint e) h₁ h₂ := Split.ext' hs fun i => by
    rw [hl, Split.mem_legs_ofLabel]
  exact C.labelPush_eq_splitPush H (isPairFamily_one M) hg (addPoint e) h₁ h₂

/-- The curves whose new point lies on a sphere with one old point and the node. -/
theorem sum_labelPush_addPoint_sphere (h : 2 < 2 * g + n) :
    ∑ t : {t : LegSplit g n 0 1 // ¬ 2 < 2 * t.genusSnd + (t.legsᶜ.card + 1)},
        labelPush M t.1.genus_eq (addPoint t.1.label) 1 =
      ∑ i : Fin n, (M.psiClass i.castSucc - ComplexCohomology.pullback (M.forget h)
        (M.psiClass i)) := by
  classical
  obtain _ | m := n
  · rw [Fin.sum_univ_zero]
    refine Finset.sum_eq_zero fun t _ => ?_
    have h1 := t.1.stable_snd
    have h2 := t.2
    have h3 := Finset.card_le_univ t.1.legsᶜ
    rw [Fintype.card_fin] at h3
    omega
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  let j : Fin (m + 1) → {t : LegSplit g (m + 1) 0 1 // ¬ 2 < 2 * t.genusSnd + (t.legsᶜ.card + 1)} :=
    fun i => ⟨⟨g, 0, {i}ᶜ, add_zero g, by simp [Finset.card_compl]; omega, by simp⟩, by simp⟩
  have hj : Function.Bijective j := by
    refine ⟨fun a b hab => ?_, fun t => ?_⟩
    · simpa [j] using hab
    · have h1 := t.1.stable_snd
      have h2 := t.2
      have h3 := t.1.genus_eq
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (show t.1.legsᶜ.card = 1 by omega)
      refine ⟨i, Subtype.ext (LegSplit.ext ?_ ?_ ?_)⟩
      · show g = _
        omega
      · show 0 = _
        omega
      · show {i}ᶜ = _
        rw [← hi, compl_compl]
  refine (Fintype.sum_bijective j hj _ _ fun i => ?_).symm
  obtain ⟨D, hD, -⟩ := exists_sectionClass hM h i pt
  rw [(forgetFacts_of_isDeligneMumford hM).psiClass_castSucc g m h i pt D hD, add_sub_cancel_left,
    ← labelPush_addPoint_eq_sectionClass hM h i pt hD]
  set e := (blockLabel (rfl : m + 1 = m + 1)).trans (Equiv.swap i (Fin.last m)) with he
  have key : ∀ k : Fin (m + 1), (e.symm k).isLeft = true ↔ k ≠ i := fun k => by
    obtain ⟨l | l, rfl⟩ := e.surjective k
    · rw [Equiv.symm_apply_apply]
      simp only [Sum.isLeft_inl, true_iff, ne_eq, he, Equiv.trans_apply]
      intro hl
      have := (Equiv.swap i (Fin.last m)).injective (hl.trans (Equiv.swap_apply_right _ _).symm)
      have := congrArg Fin.val this
      simp [blockLabel] at this
      omega
    · rw [Equiv.symm_apply_apply]
      simp only [Sum.isLeft_inr, Bool.false_eq_true, false_iff, ne_eq, not_not, he,
        Equiv.trans_apply]
      rw [show blockLabel (rfl : m + 1 = m + 1) (.inr l) = Fin.last m from
        Fin.ext (by simp [blockLabel]), Equiv.swap_apply_right]
  have hs : ∀ k, k ∈ (Split.ofLabel (add_zero g) (addPoint e) h (by omega)).legs ↔
      ((addPoint (j i).1.label).symm k).isLeft := fun k => by
    rw [Split.mem_legs_ofLabel, isLeft_addPoint_symm, isLeft_addPoint_symm]
    refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · rw [Fin.addCases_left, Fin.addCases_left, key, LegSplit.isLeft_label_symm]
      simp [j]
    · rw [Fin.addCases_right, Fin.addCases_right]
  rw [labelPush_addPoint_eq_splitPush hM (add_zero g) e h (by omega) rfl
    fun k => Split.mem_legs_ofLabel _ _ _ _ k]
  exact (labelPush_addPoint_eq_splitPush hM _ _ (j i).1.stable_fst (j i).1.stable_snd rfl hs).symm

/-- **The class of the curves with a node after forgetting a point.** -/
theorem pullback_forget_nodeClass (h : 2 < 2 * g + n) :
    ComplexCohomology.pullback (M.forget h) (nodeClass M g n - ∑ i, M.psiClass i) =
      nodeClass M g (n + 1) - ∑ i : Fin n, M.psiClass i.castSucc := by
  classical
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  obtain ⟨pt⟩ := nonempty_space_zero_three hM
  let T : LegSplit g n 0 1 → ComplexCohomology (M.space g (n + 1)) := fun t =>
    labelPush M t.genus_eq (addPoint t.label) 1
  let S : Split g n → ComplexCohomology (M.space g (n + 1)) := fun s =>
    labelPush M s.genus_eq (addPoint (splitLabel s)) 1
  -- the new point on a side which stays stable
  let ι : {t : LegSplit g n 0 1 // 2 < 2 * t.genusSnd + (t.legsᶜ.card + 1)} ≃ Split g n :=
    { toFun := fun t => ⟨t.1.genusFst, t.1.genusSnd, t.1.legs, t.1.genus_eq, t.1.stable_fst, t.2⟩
      invFun := fun s => ⟨⟨s.genusFst, s.genusSnd, s.legs, s.genus_eq, s.stable_fst,
        by have := s.stable_snd; omega⟩, s.stable_snd⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : ∑ t : {t : LegSplit g n 0 1 // 2 < 2 * t.genusSnd + (t.legsᶜ.card + 1)}, T t.1 =
      ∑ s, S s := by
    rw [← ι.sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hl : splitLabel (ι t) = t.1.label := Equiv.ext fun i => by
      rcases i with i | i <;> simp [splitLabel, Split.label, LegSplit.label, ι]
    show T t.1 = labelPush M _ (addPoint (splitLabel (ι t))) 1
    rw [hl]
  have h2 := sum_labelPush_addPoint_sphere hM h
  have h3 : ∀ s : Split g n, ComplexCohomology.pullback (M.forget h) (splitPush M s 1) =
      S s.swap + S s := fun s => by
    have hg : s.genusSnd + s.genusFst = g := by rw [add_comm, s.genus_eq]
    have hl : ∀ k, k ∈ (Split.ofLabel hg (addPoint ((Equiv.sumComm _ _).trans (splitLabel s)))
        s.stable_snd (by have := s.stable_fst; omega)).legs ↔
        ((addPoint (splitLabel s.swap)).symm k).isLeft := fun k => by
      rw [Split.mem_legs_ofLabel, isLeft_addPoint_symm, isLeft_addPoint_symm]
      refine Fin.addCases (fun l => ?_) (fun l => ?_) k
      · rw [Fin.addCases_left, Fin.addCases_left, isLeft_sumComm_trans_symm, Bool.not_eq_true',
          ← Bool.not_eq_true, isLeft_splitLabel_symm, isLeft_splitLabel_symm, Split.swap,
          Finset.mem_compl]
      · rw [Fin.addCases_right, Fin.addCases_right]
    rw [splitPush_eq_labelPush, pullback_forget_labelPush hM s.genus_eq hg (splitLabel s)
      s.stable_fst s.stable_snd h]
    refine congrArg (· + S s) ?_
    rw [labelPush_addPoint_eq_splitPush hM hg _ s.stable_snd (by have := s.stable_fst; omega) rfl
      fun k => Split.mem_legs_ofLabel _ _ _ _ k]
    exact (labelPush_addPoint_eq_splitPush hM _ _ s.swap.stable_fst
      (by have := s.swap.stable_snd; omega) rfl hl).symm
  have h4 : ∑ s : Split g n, S s.swap = ∑ s, S s :=
    Function.Involutive.bijective (f := Split.swap) Split.swap_swap |>.sum_comp S
  have h5 := C.sum_splitPush_addOne H (isPairFamily_one M (g := g) (n := n + 1))
  rw [← Fintype.sum_subtype_add_sum_subtype (fun t : LegSplit g n 0 1 =>
    2 < 2 * t.genusSnd + (t.legsᶜ.card + 1)), h1, h2] at h5
  have h6 : ∑ z : {z : Fin g // (z : ℕ) + 1 = g}, ComplexCohomology.pullback (M.forget h)
      (loopPush M (n := n) z.2 1) = ∑ z : {z : Fin g // (z : ℕ) + 1 = g},
        loopPush M (n := n + 1) z.2 1 :=
    Finset.sum_congr rfl fun z _ => pullback_forget_loopPush hM z.2 h
  rw [nodeClass, nodeClass, boundaryPush, boundaryPush, h5, map_sub, map_smul, map_add, map_sum,
    map_sum, map_sum, Finset.sum_congr rfl fun s _ => h3 s, Finset.sum_add_distrib, h4,
    h6, Finset.sum_sub_distrib]
  module

end FurtherTheory
