import Canon.Lemmas.Lie.SimpleInvariantForm
import Canon.Lemmas.Lie.TrigonometricRMatrix.InvariantFormRoots
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopLabels
import Canon.Lemmas.Lie.TrigonometricRMatrix.LoopThreshold

/-!
# The triple of a framed family with standard levels

The partner of a root vector of a label is zero or a root vector of a label of the same degree: if
it were one of a decomposable root, then by the opposite pair the label would decompose. The
labels with a nonzero partner and their images form a triple; it preserves the products as the
elements of the Cartan subalgebra form pairs, and it is nilpotent as the family is unipotent on
`one`.

## Main results

* `LieAlgebra.BelavinDrinfeld.IsLevelFrame.exists_triple`: the triple.
-/

noncomputable section

open Module Module.End LieModule
open LieAlgebra.IsKilling

namespace LieAlgebra.BelavinDrinfeld

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsSimple ℂ g]
  {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra] {b : (rootSystem H).Base} {θ : H.root}
  {hθ : ∀ β : H.root, b.height β ≤ b.height θ}
  {N : ℕ} {V : ℤ → Submodule ℂ g} {F : ℤ → Module.End ℂ g} {deg : H.root → ℤ}
  {B : LinearMap.BilinForm ℂ g} {E F' : Option b.support → g}

theorem mem_rootSpace_labelIndex {o : Option b.support} {x : g}
    (hx : x ∈ rootSpace H (extendedSimpleRoot b θ hθ o)) :
    x ∈ rootSpace H (labelIndex b θ o).1 := by
  rwa [← root_labelIndex] at hx

/-- The degree of a label is the one of its least level. -/
theorem IsLevelFrame.mem_one_label (hθ : ∀ β : H.root, b.height β ≤ b.height θ)
    (hL : IsLevelFrame H N V F deg (startLevel b)) {o : Option b.support} {x : g}
    (hx : x ∈ rootSpace H (extendedSimpleRoot b θ hθ o)) :
    x ∈ loopOne V F (labelDegree b θ N deg o) := by
  rw [(startLevel_labelIndex (N := N) (deg := deg) hθ o).2 hL.exists_eq]
  exact hL.rootSpace_le_one le_rfl (mem_rootSpace_labelIndex hx)

theorem rootVector_ne_zero
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      F' o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F' o) = 1)
    (o : Option b.support) : E o ≠ 0 := fun h ↦ by
  have := (hEF o).2.2
  rw [h, map_zero, LinearMap.zero_apply] at this
  exact zero_ne_one this

variable (hθ)
  (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
    F' o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F' o) = 1)
include hθ hEF

/-- The partner of a root vector of a label. -/
theorem IsLevelFrame.label_partner (hL : IsLevelFrame H N V F deg (startLevel b))
    (hF : IsLoopCayley (killingForm ℂ g) N V F) (o : Option b.support) :
    IsLoopPair V F (labelDegree b θ N deg o) (E o) 0 ∨
      ∃ p, labelDegree b θ N deg p = labelDegree b θ N deg o ∧
        IsLoopPair V F 0 ((cartanEquivDual H).symm (extendedSimpleRoot b θ hθ o) : g)
          ((cartanEquivDual H).symm (extendedSimpleRoot b θ hθ p) : g) ∧
        ∃ s : ℂ, s ≠ 0 ∧ IsLoopPair V F (labelDegree b θ N deg o) (E o) (s • E p) := by
  let := (rootSystem H).indexNeg
  have hdeg := hL.exists_eq
  obtain ⟨-, hlab⟩ := startLevel_labelIndex (N := N) (deg := deg) hθ o
  rw [hlab hdeg]
  set α := labelIndex b θ o with hα
  obtain ⟨v, hp, hv1, hv⟩ :=
    hL.exists_partner hF le_rfl (mem_rootSpace_labelIndex (hEF o).1)
  rcases hv with hv | ⟨-, β, hvβ, hdeq, hH⟩
  · exact Or.inl (hv ▸ hp)
  by_cases hv0 : v = 0
  · exact Or.inl (hv0 ▸ hp)
  obtain ⟨p, rfl⟩ : ∃ p, β = labelIndex b θ p := by
    by_contra! hne
    obtain ⟨γ, l, hsum, hlev⟩ := exists_level_decomposition hθ hne
    obtain ⟨w, hw, hvw⟩ := exists_mem_rootSpace_neg_killingForm_eq_one hvβ hv0
    have hw' : w ∈ rootSpace H (-β).1 := by
      rwa [show ((-β).1 : H → ℂ) = -(β.1 : H → ℂ) from
        congrArg DFunLike.coe (BelavinDrinfeldTriple.root_neg β)]
    obtain ⟨z, hz, hz0', -, hzw, hform⟩ := hL.exists_reverse hF (α' := -α) (β' := -β)
      (BelavinDrinfeldTriple.root_neg α) (BelavinDrinfeldTriple.root_neg β)
      (mem_rootSpace_labelIndex (hEF o).1) hvβ hv1 hp hw' (by rw [hvw]; exact one_ne_zero)
    have hz0 : z ≠ 0 := fun e ↦ one_ne_zero (α := ℂ) (by rw [← hvw, ← hform, e, map_zero])
    have hq : ∀ x : H.root, 1 - startLevel b (-x) = startLevel b x := fun x ↦ by
      rw [startLevel_neg b (BelavinDrinfeldTriple.root_neg x)]; omega
    have hn : -deg (-β) + N * (1 - startLevel b (-β)) = deg α + N * startLevel b α := by
      rw [hq, hL.deg_neg (BelavinDrinfeldTriple.root_neg β), neg_neg]
      exact hdeq.symm
    have hp' : IsLoopPair (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n))
        (deg α + N * startLevel b α) w z := by
      simpa using IsLoopPair.dual_iff.mpr hzw
    have hz1 : z ∈ loopOne (fun n ↦ V (-n)) (fun n ↦ 1 - F (-n))
        (deg α + N * startLevel b α) := by
      rwa [loopOne, IsLoopCayley.eigen_dual, sub_self]
    rw [← hn] at hp' hz1
    obtain ⟨a, c, hac, hda, hdc⟩ := (hL.dual hF).exists_split hF.dual
      (α := -γ) (β := -labelIndex b θ l) (γ := -β) (δ := -α)
      (by rw [BelavinDrinfeldTriple.root_neg, BelavinDrinfeldTriple.root_neg,
        BelavinDrinfeldTriple.root_neg, hsum, neg_add])
      (by simp only [hq]; exact hlev) hw' hz hz1 hp' hz0
    have hlab' : (rootSystem H).root α = (rootSystem H).root (-a) + (rootSystem H).root (-c) := by
      rw [BelavinDrinfeldTriple.root_neg, BelavinDrinfeldTriple.root_neg, ← neg_add, ← hac,
        BelavinDrinfeldTriple.root_neg, neg_neg]
    refine label_ne_add hθ (o := o) hlab' ?_
    rw [hq, hL.deg_neg (BelavinDrinfeldTriple.root_neg γ), neg_neg] at hda
    rw [hq, hL.deg_neg (BelavinDrinfeldTriple.root_neg (labelIndex b θ l)), neg_neg] at hdc
    have h1 := hL.deg_add hsum
    have h2 := hL.deg_add hlab'
    rw [hL.deg_neg (BelavinDrinfeldTriple.root_neg a),
      hL.deg_neg (BelavinDrinfeldTriple.root_neg c)] at h2
    have hlev' : (N : ℤ) * startLevel b β =
        N * startLevel b γ + N * startLevel b (labelIndex b θ l) := by rw [hlev, mul_add]
    have hN : (N : ℤ) ≠ 0 := by exact_mod_cast hF.grading.ne_zero
    refine mul_left_cancel₀ hN ?_
    rw [startLevel_neg b (BelavinDrinfeldTriple.root_neg a),
      startLevel_neg b (BelavinDrinfeldTriple.root_neg c), mul_add]
    linarith
  obtain ⟨s, hs⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root _)
    (mem_rootSpace_labelIndex (hEF p).1) (rootVector_ne_zero hEF p) hvβ
  refine Or.inr ⟨p, ?_, ?_, s, fun h ↦ hv0 (by rw [← hs, h, zero_smul]), hs ▸ hp⟩
  · rw [(startLevel_labelIndex (N := N) (deg := deg) hθ p).2 hdeg]
    exact hdeq.symm
  · simpa only [root_labelIndex (hθ := hθ), hα] using hH

/-- A framed family with standard levels has a triple: the labels with a nonzero partner and the
labels of their partners. -/
theorem IsLevelFrame.exists_triple (hL : IsLevelFrame H N V F deg (startLevel b))
    (hF : IsLoopCayley (killingForm ℂ g) N V F) (hB : B.Nondegenerate)
    (hB_inv : B.lieInvariant g) :
    ∃ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) (s : T.source → ℂ),
      (∀ γ : T.source, s γ ≠ 0 ∧
        labelDegree b θ N deg (T.map γ) = labelDegree b θ N deg γ ∧
        IsLoopPair V F (labelDegree b θ N deg γ) (E γ) (s γ • E (T.map γ)) ∧
        IsLoopPair V F 0 ((cartanEquivDual H).symm (extendedSimpleRoot b θ hθ γ) : g)
          ((cartanEquivDual H).symm (extendedSimpleRoot b θ hθ (T.map γ)) : g)) ∧
      ∀ o ∉ T.source, IsLoopPair V F (labelDegree b θ N deg o) (E o) 0 := by
  classical
  set D := labelDegree b θ N deg with hD
  set t : Option b.support → g :=
    fun o ↦ ((cartanEquivDual H).symm (extendedSimpleRoot b θ hθ o) : g) with ht
  have hκ : ∀ o p, killingForm ℂ g (t o) (t p) = (rootSystem H).root (labelIndex b θ o)
      ((cartanEquivDual H).symm ((rootSystem H).root (labelIndex b θ p))) := fun o p ↦ by
    simp only [root_labelIndex (hθ := hθ), t, killingForm_cartanEquivDual_symm]
  let R : Option b.support → Option b.support → Prop := fun o p ↦
    D p = D o ∧ IsLoopPair V F 0 (t o) (t p) ∧
      ∃ s : ℂ, s ≠ 0 ∧ IsLoopPair V F (D o) (E o) (s • E p)
  have huniq : ∀ {o p o' p' : Option b.support}, R o p → R o' p' → (o = o' ↔ p = p') := by
    intro o p o' p' h h'
    have e1 := h.2.1.form hF (by rw [neg_zero]; exact h.2.1)
    have e2 := h.2.1.form hF (by rw [neg_zero]; exact h'.2.1)
    have e3 := h'.2.1.form hF (by rw [neg_zero]; exact h'.2.1)
    have e4 := h'.2.1.form hF (by rw [neg_zero]; exact h.2.1)
    simp only [hκ] at e1 e2 e3 e4
    constructor <;> intro he <;> subst he
    · refine extendedSimpleRoot_injective hθ ?_
      rw [← root_labelIndex, ← root_labelIndex,
        root_eq_of_inner_eq (e4.symm.trans e1) (e2.symm.trans e3)]
    · refine extendedSimpleRoot_injective hθ ?_
      rw [← root_labelIndex, ← root_labelIndex,
        root_eq_of_inner_eq (e4.trans e1.symm) (e2.trans e3.symm)]
  let S : Finset (Option b.support) := Finset.univ.filter fun o ↦ ∃ p, R o p
  have hS : ∀ o : S, ∃ p, R o p := fun o ↦ (Finset.mem_filter.mp o.2).2
  choose f hf using hS
  let S' : Finset (Option b.support) := Finset.univ.image f
  let f' : S → S' := fun o ↦ ⟨f o, Finset.mem_image_of_mem f (Finset.mem_univ o)⟩
  have hbij : Function.Bijective f' :=
    ⟨fun o o' h ↦ Subtype.ext ((huniq (hf o) (hf o')).mpr (congrArg Subtype.val h)),
      fun ⟨p, hp⟩ ↦ by
      obtain ⟨o, -, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨o, rfl⟩⟩
  choose s hs0 hs using fun o : S ↦ (hf o).2.2
  -- every orbit leaves the first set
  have hnil : ∀ γ : S, ∃ (k : ℕ) (c : Fin (k + 1) → S), c 0 = γ ∧
      (∀ j : Fin k, (f (c j.castSucc) : Option b.support) = c j.succ) ∧
        (f (c (Fin.last k)) : Option b.support) ∉ S := by
    intro γ
    by_contra hbad
    let bad : S → Prop := fun δ ↦ ¬∃ (k : ℕ) (c : Fin (k + 1) → S), c 0 = δ ∧
      (∀ j : Fin k, (f (c j.castSucc) : Option b.support) = c j.succ) ∧
        (f (c (Fin.last k)) : Option b.support) ∉ S
    have hstep : ∀ δ, bad δ → ∃ h : f δ ∈ S, bad ⟨f δ, h⟩ := by
      intro δ hδ
      have h : f δ ∈ S := by
        by_contra h
        exact hδ ⟨0, fun _ ↦ δ, rfl, fun j ↦ j.elim0, h⟩
      refine ⟨h, ?_⟩
      rintro ⟨k, c, hc0, hc, hl⟩
      refine hδ ⟨k + 1, Fin.cons δ c, rfl, fun j ↦ ?_, by simpa [← Fin.succ_last] using hl⟩
      induction j using Fin.cases with
      | zero => simp [hc0]
      | succ i => simpa [Fin.castSucc_succ] using hc i
    set n := D γ
    have hkey : ∀ k : ℕ, ∃ δ : S, bad δ ∧ D δ = n ∧ ∃ a : ℂ, a ≠ 0 ∧
        ∃ z ∈ loopOne V F n, ((F n - 1) ^ k) z = a • E δ := by
      intro k
      induction k with
      | zero => exact ⟨γ, hbad, rfl, 1, one_ne_zero, E γ, hL.mem_one_label hθ (hEF γ).1, by simp⟩
      | succ k ih =>
        obtain ⟨δ, hδ, hδn, a, ha, z, hz, hzk⟩ := ih
        obtain ⟨hmem, hbad'⟩ := hstep δ hδ
        obtain ⟨z', hz', rfl⟩ := hF.exists_map_eq_of_mem_one hz
        refine ⟨⟨f δ, hmem⟩, hbad', (hf δ).1.trans hδn, a * s δ, mul_ne_zero ha (hs0 δ), z', hz',
          ?_⟩
        have hpow : ∀ i : ℕ, ((F n - 1) ^ i) z' ∈ loopOne V F n := by
          intro i
          induction i with
          | zero => exact hz'
          | succ i ihi =>
            rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply]
            exact sub_mem (hF.map_mem_eigen ihi) ihi
        have hcomm : F n (((F n - 1) ^ k) z') = a • E δ := by
          rw [← Module.End.mul_apply,
            ((Commute.refl (F n)).sub_right (Commute.one_right _) |>.pow_right k).eq,
            Module.End.mul_apply, hzk]
        have hp : IsLoopPair V F n (a • E δ) (((F n - 1) ^ (k + 1)) z') := by
          rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, Module.End.one_apply, hcomm,
            IsLoopPair, sub_sub_cancel]
          exact ⟨(hpow k).1, hcomm⟩
        rw [mul_smul]
        exact IsLoopPair.unique (hpow _) (Submodule.smul_mem _ a (Submodule.smul_mem _ _
          (((hf δ).1.trans hδn) ▸ hL.mem_one_label hθ (hEF (f δ)).1)))
          hp (hδn ▸ (hs δ).smul a)
    obtain ⟨δ, -, -, a, ha, z, hz, hzk⟩ := hkey (finrank ℂ g)
    have h1 := hz.2
    rw [maxGenEigenspace_eq_genEigenspace_finrank, SetLike.mem_coe, mem_genEigenspace_nat,
      LinearMap.mem_ker,
      one_smul, hzk] at h1
    exact smul_ne_zero ha (rootVector_ne_zero hEF δ) h1
  obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
  have hΦ : ∀ o p, H.dualForm B (extendedSimpleRoot b θ hθ o) (extendedSimpleRoot b θ hθ p) =
      c⁻¹ * killingForm ℂ g (t o) (t p) := by
    intro o p
    rw [dualForm_eq_apply_formDual hB hB_inv (extendedSimpleRoot b θ hθ o)
      (t := c⁻¹ • (cartanEquivDual H).symm (extendedSimpleRoot b θ hθ p)) fun z ↦ ?_]
    · rw [map_smul, smul_eq_mul]
      exact congrArg _ (killingForm_cartanEquivDual_symm _ _).symm
    · rw [hBκ, SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul,
        killingForm_cartanEquivDual_symm, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  refine ⟨⟨S, S', Equiv.ofBijective f' hbij, fun γ δ ↦ ?_, hnil⟩, s,
    fun γ ↦ ⟨hs0 γ, (hf γ).1, hs γ, (hf γ).2.1⟩, fun o ho ↦ ?_⟩
  · change H.dualForm B (extendedSimpleRoot b θ hθ (f γ)) (extendedSimpleRoot b θ hθ (f δ)) = _
    rw [hΦ, hΦ, (hf γ).2.1.form hF (by rw [neg_zero]; exact (hf δ).2.1)]
  · refine (hL.label_partner hθ hEF hF o).resolve_right fun h ↦ ho ?_
    obtain ⟨p, hp⟩ := h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hp⟩

end LieAlgebra.BelavinDrinfeld

end
