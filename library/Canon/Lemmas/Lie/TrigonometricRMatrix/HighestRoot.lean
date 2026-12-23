import Canon.Lemmas.Lie.ClassicalRMatrix.TripleRoots
import Canon.Lemmas.Lie.StandardParabolic
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis
import Mathlib.Algebra.Lie.Weights.IsSimple

/-!
# The root of greatest height of a simple Lie algebra

Let `β` be a root of a simple Lie algebra to which no simple root can be added. The images of a
root vector of `β` under the words in the negative simple root vectors span an ideal, hence every
root is `β` minus a sum of simple roots. So a root of greatest height dominates every root in
each coordinate, every coordinate of it is positive, and a simple root can be added to every
other positive root.

## Main definitions

* `LieAlgebra.IsKilling.rootCoef`: the integral coordinates of a root in the simple roots.

## Main results

* `LieAlgebra.IsKilling.rootCoef_le_of_maximal`: a maximal root dominates all roots.
* `LieAlgebra.IsKilling.exists_add_simple`: a simple root can be added to other positive roots.
-/

noncomputable section

open Module LieModule

namespace LieAlgebra.IsKilling

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra]
  [IsTriangularizable K H g] (base : (rootSystem H).Base)

/-- The integral coordinates of a root in the simple roots. -/
def rootCoef (β : H.root) (γ : base.support) : ℤ :=
  (BelavinDrinfeldTriple.exists_int_repr (base := base) β γ).choose

theorem rootCoef_cast (β : H.root) (γ : base.support) :
    (rootCoef base β γ : K) = base.toWeightBasis.repr ((rootSystem H).root β) γ :=
  (BelavinDrinfeldTriple.exists_int_repr (base := base) β γ).choose_spec.symm

theorem root_eq_sum_rootCoef (β : H.root) :
    (rootSystem H).root β = ∑ γ, (rootCoef base β γ : K) • (rootSystem H).root γ.1 := by
  conv_lhs => rw [← base.toWeightBasis.sum_repr ((rootSystem H).root β)]
  simp only [rootCoef_cast, RootPairing.Base.toWeightBasis_apply]

theorem apply_eq_sum_rootCoef (β : H.root) (h : H) :
    β.1 h = ∑ γ, (rootCoef base β γ : K) * γ.1.1 h := by
  have := LinearMap.congr_fun (root_eq_sum_rootCoef base β) h
  simpa using this

theorem rootCoef_neg {α β : H.root} (h : (rootSystem H).root β = -(rootSystem H).root α)
    (i : base.support) : rootCoef base β i = -rootCoef base α i := by
  refine Int.cast_injective (α := K) ?_
  rw [Int.cast_neg, rootCoef_cast, rootCoef_cast, h, map_neg, Finsupp.neg_apply]

open Classical in
theorem rootCoef_simple (i j : base.support) :
    rootCoef base i.1 j = if i = j then 1 else 0 := by
  refine Int.cast_injective (α := K) ?_
  rw [rootCoef_cast, base.toWeightBasis_repr_root, Finsupp.single_apply]
  split <;> simp

theorem height_eq_sum_rootCoef (β : H.root) : base.height β = ∑ γ, rootCoef base β γ := by
  obtain ⟨f, -, -, hf⟩ := base.exists_root_eq_sum_int β
  classical
  rw [base.height_eq_sum hf, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun γ _ ↦ Int.cast_injective (α := K) ?_
  rw [rootCoef_cast, hf, ← Finset.sum_coe_sort]
  exact ((BelavinDrinfeldTriple.repr_sum (base := base) (u := id) Function.injective_id
    (fun j ↦ f j)).1 γ).symm

theorem rootCoef_nonneg {β : H.root} (h : base.IsPos β) (γ : base.support) :
    0 ≤ rootCoef base β γ := by
  obtain ⟨n, hn⟩ := BelavinDrinfeldTriple.exists_nat_repr h γ
  have : rootCoef base β γ = (n : ℤ) :=
    Int.cast_injective (α := K) (by rw [rootCoef_cast, hn]; simp)
  omega

theorem rootCoef_nonpos {β : H.root} (h : ¬base.IsPos β) (γ : base.support) :
    rootCoef base β γ ≤ 0 := by
  let := (rootSystem H).indexNeg
  have h' := rootCoef_nonneg base ((RootPairing.Base.IsPos.or_neg base β).resolve_left h) γ
  rw [rootCoef_neg base (BelavinDrinfeldTriple.root_neg β) γ] at h'
  omega

theorem eq_of_rootCoef_eq {α β : H.root} (h : ∀ γ, rootCoef base α γ = rootCoef base β γ) :
    α = β := by
  refine (rootSystem H).root.injective ?_
  rw [root_eq_sum_rootCoef base α, root_eq_sum_rootCoef base β]
  simp [h]

variable {base}

/-- If no simple root can be added to a root, every root is that root minus a sum of simple
roots. -/
theorem rootCoef_le_of_maximal [IsSimple K g] {β : H.root}
    (hmax : ∀ i : base.support, ∀ δ : H.root,
      (rootSystem H).root δ ≠ (rootSystem H).root β + (rootSystem H).root i.1)
    (hpos : base.IsPos β) (α : H.root) (γ : base.support) :
    rootCoef base α γ ≤ rootCoef base β γ := by
  classical
  let := (rootSystem H).indexNeg
  obtain ⟨x, hx, hx0⟩ := β.1.exists_ne_zero
  choose f hf hf0 using fun i : base.support ↦ (-i.1).1.exists_ne_zero
  have hneg : ∀ i : base.support, ((-i.1).1 : H → K) = -(i.1.1 : H → K) := fun i ↦
    congrArg DFunLike.coe (BelavinDrinfeldTriple.root_neg i.1)
  let word : List base.support → g := List.foldr (fun i y ↦ ⁅f i, y⁆) x
  let wt : List base.support → H → K := fun l h ↦ β.1 h - (l.map fun i ↦ i.1.1 h).sum
  have hwt : ∀ l, word l ∈ rootSpace H (wt l) := by
    intro l
    induction l with
    | nil =>
      rw [show wt [] = (β.1 : H → K) by funext h; simp [wt]]
      exact hx
    | cons i l ih =>
      rw [show wt (i :: l) = ((-i.1).1 : H → K) + wt l by
        funext h
        simp only [wt, hneg i, Pi.add_apply, Pi.neg_apply, List.map_cons, List.sum_cons]
        ring]
      exact lie_mem_genWeightSpace_of_mem_genWeightSpace (hf i) ih
  let W : Submodule K g := Submodule.span K (Set.range word)
  have hword : ∀ l, word l ∈ W := fun l ↦ Submodule.subset_span ⟨l, rfl⟩
  have hH : ∀ (h : H) (l : List base.support), ⁅(h : g), word l⁆ ∈ W := fun h l ↦ by
    rw [show ⁅(h : g), word l⁆ = wt l h • word l from lie_eq_smul_of_mem_rootSpace (hwt l) h]
    exact W.smul_mem _ (hword l)
  have hS : ∀ y : g, (∀ l, ⁅y, word l⁆ ∈ W) → ∀ w ∈ W, ⁅y, w⁆ ∈ W := by
    intro y hy w hw
    induction hw using Submodule.span_induction with
    | mem v hv => obtain ⟨l, rfl⟩ := hv; exact hy l
    | zero => simp
    | add a c _ _ ha hc => rw [lie_add]; exact add_mem ha hc
    | smul r a _ ha => rw [lie_smul]; exact W.smul_mem r ha
  have hfW : ∀ i : base.support, ∀ y ∈ rootSpace H (-i.1).1, ∀ l, ⁅y, word l⁆ ∈ W := by
    intro i y hy l
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root (-i.1)) (hf i)
      (hf0 i) hy
    rw [smul_lie]
    exact W.smul_mem c (hword (i :: l))
  have heW : ∀ i : base.support, ∀ y ∈ rootSpace H i.1.1, ∀ l, ⁅y, word l⁆ ∈ W := by
    intro i y hy l
    induction l with
    | nil =>
      have hm : ⁅y, x⁆ ∈ rootSpace H ((i.1.1 : H → K) + (β.1 : H → K)) :=
        lie_mem_genWeightSpace_of_mem_genWeightSpace hy hx
      change ⁅y, x⁆ ∈ W
      by_contra hne
      have h0 : ⁅y, x⁆ ≠ 0 := fun h ↦ hne (by simp [h])
      have hbot : genWeightSpace g ((i.1.1 : H → K) + (β.1 : H → K)) ≠ ⊥ := fun h ↦ h0 (by
        rw [rootSpace, h] at hm; simpa using hm)
      let χ : Weight K H g := ⟨_, hbot⟩
      have hχ : χ.IsNonZero := by
        intro hz
        have hroot : (rootSystem H).root β = (rootSystem H).root (-i.1) := by
          refine LinearMap.ext fun h ↦ ?_
          have hz' := congrFun hz h
          rw [rootSystem_root_apply, rootSystem_root_apply]
          simp only [Weight.toLinear_apply]
          rw [congrFun (hneg i) h]
          simp only [χ, Weight.coe_weight_mk, Pi.add_apply, Pi.zero_apply] at hz'
          exact eq_neg_of_add_eq_zero_right hz'
        obtain rfl := (rootSystem H).root.injective hroot
        exact (RootPairing.Base.IsPos.neg_iff_not base i.1).mp hpos
          (base.isPos_of_mem_support i.2)
      refine hmax i ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩ ?_
      refine LinearMap.ext fun h ↦ ?_
      simp [χ, add_comm]
    | cons j l ih =>
      have hsplit : ⁅y, word (j :: l)⁆ = ⁅⁅y, f j⁆, word l⁆ + ⁅f j, ⁅y, word l⁆⁆ :=
        leibniz_lie y (f j) (word l)
      rw [hsplit]
      refine add_mem ?_ (hS _ (hfW j _ (hf j)) _ ih)
      have hm : ⁅y, f j⁆ ∈ rootSpace H ((i.1.1 : H → K) + ((-j.1).1 : H → K)) :=
        lie_mem_genWeightSpace_of_mem_genWeightSpace hy (hf j)
      by_cases hij : i = j
      · subst hij
        rw [hneg, add_neg_cancel] at hm
        rw [rootSpace_zero_eq] at hm
        exact hH ⟨_, hm⟩ l
      · suffices ⁅y, f j⁆ = 0 by simp [this]
        by_contra h0
        have hbot : genWeightSpace g ((i.1.1 : H → K) + ((-j.1).1 : H → K)) ≠ ⊥ := fun h ↦ h0 (by
          rw [rootSpace, h] at hm; simpa using hm)
        let χ : Weight K H g := ⟨_, hbot⟩
        have hne : (rootSystem H).root i.1 - (rootSystem H).root j.1 ∈
            Set.range (rootSystem H).root ∪ {0} := by
          by_cases hz : χ.IsZero
          · refine Or.inr (LinearMap.ext fun h ↦ ?_)
            have hz' := congrFun hz h
            simp only [χ, Weight.coe_weight_mk, Pi.add_apply, hneg, Pi.neg_apply,
              Pi.zero_apply] at hz'
            simpa [sub_eq_add_neg] using hz'
          · refine Or.inl
              ⟨⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩, LinearMap.ext fun h ↦ ?_⟩
            change (i.1.1 : H → K) h + ((-j.1).1 : H → K) h = i.1.1 h - j.1.1 h
            rw [congrFun (hneg j) h, Pi.neg_apply, sub_eq_add_neg]
        rcases hne with hr | hr
        · exact base.sub_notMem_range_root i.2 j.2 hr
        · exact hij (Subtype.ext ((rootSystem H).root.injective (sub_eq_zero.mp hr)))
  let N : LieSubalgebra K g :=
    { carrier := {y | ∀ w ∈ W, ⁅y, w⁆ ∈ W}
      add_mem' := fun ha hc w hw ↦ by rw [add_lie]; exact add_mem (ha w hw) (hc w hw)
      zero_mem' := fun w _ ↦ by simp
      smul_mem' := fun r a ha w hw ↦ by rw [smul_lie]; exact W.smul_mem r (ha w hw)
      lie_mem' := fun ha hc w hw ↦ by
        rw [lie_lie]; exact sub_mem (ha _ (hc w hw)) (hc _ (ha w hw)) }
  have hroots : ∀ δ : H.root, ∀ y ∈ rootSpace H δ.1, y ∈ N := by
    intro δ
    refine (base.induction_add δ (p := fun δ ↦ (∀ y ∈ rootSpace H δ.1, y ∈ N) ∧
      ∀ y ∈ rootSpace H (-δ).1, y ∈ N) ?_ ?_ ?_).1
    · intro i hi
      rw [← RootPairing.indexNeg_neg]
      exact ⟨hi.2, by rw [neg_neg]; exact hi.1⟩
    · exact fun i hi ↦ ⟨fun y hy ↦ hS y (heW ⟨i, hi⟩ y hy),
        fun y hy ↦ hS y (hfW ⟨i, hi⟩ y hy)⟩
    · intro i j k hk hi hj
      have key : ∀ a c d : H.root, (d.1 : H → K) = a.1 + c.1 →
          (∀ y ∈ rootSpace H a.1, y ∈ N) → (∀ y ∈ rootSpace H c.1, y ∈ N) →
          ∀ y ∈ rootSpace H d.1, y ∈ N := by
        intro a c d hd ha hc y hy
        obtain ⟨u, hu, v, hv, huv⟩ :=
          exists_lie_ne_zero_of_add (H.isNonZero_coe_root a) (β := c.1) hd
        have hmem : ⁅u, v⁆ ∈ rootSpace H d.1 := by
          rw [hd]; exact lie_mem_genWeightSpace_of_mem_genWeightSpace hu hv
        obtain ⟨r, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root d) hmem huv hy
        exact N.smul_mem r (N.lie_mem (ha u hu) (hc v hv))
      have hk' : (k.1 : H → K) = i.1 + j.1 := funext fun h ↦ by
        simpa using LinearMap.congr_fun hk h
      have hnc : ∀ a : H.root, ((-a).1 : H → K) = -(a.1 : H → K) := fun a ↦
        congrArg DFunLike.coe (BelavinDrinfeldTriple.root_neg a)
      refine ⟨key i j k hk' hi.1 (fun y hy ↦ hS y (heW ⟨j, hj⟩ y hy)),
        key (-i) (-j) (-k) ?_ hi.2 (fun y hy ↦ hS y (hfW ⟨j, hj⟩ y hy))⟩
      rw [hnc, hnc, hnc, hk', neg_add]
  have hall : ∀ y : g, y ∈ N := by
    intro y
    have hy : y ∈ ⨆ χ : Weight K H g, (rootSpace H χ).toSubmodule := by
      rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top']; trivial
    induction hy using Submodule.iSup_induction' with
    | zero => exact N.zero_mem
    | add a c _ _ ha hc => exact N.add_mem ha hc
    | mem χ a ha =>
      by_cases hχ : χ.IsZero
      · rw [hχ.eq, rootSpace_zero_eq] at ha
        exact hS a (hH ⟨a, ha⟩)
      · exact hroots ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩ a ha
  let I : LieIdeal K g := { toSubmodule := W, lie_mem := fun {y w} hw ↦ hall y w hw }
  have hI : I = ⊤ := (IsSimple.eq_bot_or_eq_top I).resolve_left fun h ↦ hx0 (by
    have : x ∈ I := hword []
    simpa [h] using this)
  obtain ⟨y, hy, hy0⟩ := (-α).1.exists_ne_zero
  have : ∃ l, killingForm K g (word l) y ≠ 0 := by
    by_contra! h
    refine hy0 ((killingForm_nondegenerate K g).2 y fun w ↦ ?_)
    have hw : w ∈ W := by
      change w ∈ I
      rw [hI]; trivial
    induction hw using Submodule.span_induction with
    | mem v hv => obtain ⟨l, rfl⟩ := hv; exact h l
    | zero => simp
    | add a c _ _ ha hc => rw [map_add, LinearMap.add_apply, ha, hc, add_zero]
    | smul r a _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  obtain ⟨l, hl⟩ := this
  have hαl : (rootSystem H).root α =
      (rootSystem H).root β - (l.map fun i ↦ (rootSystem H).root i.1).sum := by
    have hadd : ((-α).1 : H → K) + wt l = 0 := by
      by_contra hne
      refine hl (killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K g H (hwt l) hy ?_)
      rwa [add_comm]
    refine LinearMap.ext fun h ↦ ?_
    have h1 := congrFun hadd h
    have hα : ((-α).1 : H → K) h = -α.1 h :=
      LinearMap.congr_fun (BelavinDrinfeldTriple.root_neg α) h
    rw [Pi.add_apply, hα] at h1
    simp only [Pi.zero_apply, wt] at h1
    have h2 : (l.map fun i ↦ (rootSystem H).root i.1).sum h = (l.map fun i ↦ i.1.1 h).sum := by
      clear hl hadd h1
      induction l with
      | nil => simp
      | cons a t iht =>
        simp only [List.map_cons, List.sum_cons, LinearMap.add_apply, iht]
        rfl
    rw [LinearMap.sub_apply, h2]
    change α.1 h = β.1 h - _
    have h3 : -(α.1 h) + (β.1 h - (l.map fun i ↦ i.1.1 h).sum) = 0 := h1
    linear_combination -h3
  have hcast : (rootCoef base α γ : K) = rootCoef base β γ - (l.count γ : ℕ) := by
    rw [rootCoef_cast, rootCoef_cast, hαl, map_sub, Finsupp.sub_apply]
    congr 1
    clear hl hαl
    induction l with
    | nil => simp
    | cons a t iht =>
      rw [List.map_cons, List.sum_cons, map_add, Finsupp.add_apply, iht,
        base.toWeightBasis_repr_root, Finsupp.single_apply, List.count_cons]
      by_cases ha : a = γ <;> simp [ha, add_comm]
  have : rootCoef base α γ = rootCoef base β γ - (l.count γ : ℕ) :=
    Int.cast_injective (α := K) (by push_cast; exact hcast)
  omega

variable {θ : H.root} (hθ : ∀ β : H.root, base.height β ≤ base.height θ)

include hθ in
theorem isPos_of_forall_height_le : base.IsPos θ := by
  let := (rootSystem H).indexNeg
  rcases RootPairing.Base.IsPos.or_neg base θ with h | h
  · exact h
  · have := hθ (-θ)
    rw [RootPairing.Base.isPos_iff] at h ⊢
    rw [base.height_reflectionPerm_self] at *
    omega

include hθ in
theorem forall_root_ne_add_simple (i : base.support) (δ : H.root) :
    (rootSystem H).root δ ≠ (rootSystem H).root θ + (rootSystem H).root i.1 := fun h ↦ by
  have h1 := base.height_add h
  have h2 := hθ δ
  rw [base.height_one_of_mem_support i.2] at h1
  omega

variable [IsSimple K g]

include hθ in
theorem rootCoef_le_highest (α : H.root) (γ : base.support) :
    rootCoef base α γ ≤ rootCoef base θ γ :=
  rootCoef_le_of_maximal (forall_root_ne_add_simple hθ) (isPos_of_forall_height_le hθ) α γ

include hθ in
theorem one_le_rootCoef_highest (γ : base.support) : 1 ≤ rootCoef base θ γ := by
  simpa [rootCoef_simple] using rootCoef_le_highest hθ γ.1 γ

include hθ in
theorem neg_rootCoef_highest_le (α : H.root) (γ : base.support) :
    -rootCoef base θ γ ≤ rootCoef base α γ := by
  let := (rootSystem H).indexNeg
  have := rootCoef_le_highest hθ (-α) γ
  rw [rootCoef_neg base (BelavinDrinfeldTriple.root_neg α) γ] at this
  omega

include hθ in
/-- A simple root can be added to a positive root other than the greatest one. -/
theorem exists_add_simple {β : H.root} (hβ : base.IsPos β) (hne : β ≠ θ) :
    ∃ i : base.support, ∃ δ : H.root,
      (rootSystem H).root δ = (rootSystem H).root β + (rootSystem H).root i.1 := by
  by_contra! h
  exact hne (eq_of_rootCoef_eq base fun γ ↦
    le_antisymm (rootCoef_le_highest hθ β γ) (rootCoef_le_of_maximal h hβ θ γ))

end LieAlgebra.IsKilling

end
