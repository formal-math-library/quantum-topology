/-
Lifts of collars of tori to a simply connected covering.
-/
import Canon.Lemmas.EulerStructure.TorusEmbedding
import Canon.Lemmas.FundamentalGroup.Peripheral
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting

/-!
# Lifts of collars of tori

Let `p : E → M` be a simply connected quotient covering and let finitely many disjoint tori of
`M` have a collar.  The collar of each torus lifts to a copy of the plane times the interval,
which the integer translations of the plane carry to itself by elements of the deck group.  The
homomorphism so defined on `ℤ²` has as image the group of the torus.

## Main results

* `Hyperbolic.exists_collarLift`: the lifts, their translations and their groups.
-/

noncomputable section

open Set Topology Function
open scoped unitInterval
open SmoothEulerStructure (torusExp torusExp_eq_iff)

namespace Hyperbolic

variable {M E G : Type*} [TopologicalSpace M] [TopologicalSpace E] [Group G] [MulAction G E]
  {p : E → M}

/-- An integer vector as a vector of the plane. -/
abbrev intVec (m : ℤ × ℤ) : ℝ × ℝ := ((m.1 : ℝ), (m.2 : ℝ))

/-- The end of a lift of a path is its monodromy. -/
theorem monodromy_eq_of_lift (cov : IsCoveringMap p) {a b : M} (γ : Path a b) {e e' : E}
    (Γ : Path e e') (hΓ : ∀ t, p (Γ t) = γ t) :
    cov.monodromy (Path.Homotopic.Quotient.mk γ) ⟨e, by simpa using hΓ 0⟩ =
      ⟨e', by simpa using hΓ 1⟩ := by
  refine Subtype.ext ?_
  exact congr($((cov.eq_liftPath_iff' _).mpr ⟨funext hΓ, Γ.source⟩) 1).symm.trans Γ.target

variable [SimplyConnectedSpace E]

/-- **Lifts of the collars of tori.** They are injective up to the translations, and the elements
of the translations form the groups of the tori. -/
theorem exists_collarLift (hp : IsQuotientCoveringMap p G) {A : Set M} {n : ℕ}
    (T : Fin n × (Circle × Circle) ≃ₜ A) (k : C(A × I, M)) (hk : Injective k)
    (hk0 : ∀ y, k (y, 0) = (y : M)) {x : M} (e₀ : p ⁻¹' {x}) :
    ∃ (κ : Fin n → C((ℝ × ℝ) × I, E)) (α : Fin n → (Multiplicative (ℤ × ℤ) →* G)),
      (∀ j v s, p (κ j (v, s)) = k (T (j, torusExp v), s)) ∧
      (∀ j m v s, κ j (v + intVec m, s) = α j (Multiplicative.ofAdd m) • κ j (v, s)) ∧
      (∀ g i j v w s t, g • κ i (v, s) = κ j (w, t) →
        i = j ∧ s = t ∧ ∃ m, w = v + intVec m ∧ g = α i (Multiplicative.ofAdd m)) ∧
      ∀ j, ∃ (γ : Path ((T (j, torusExp 0) : A) : M) x), ∀ g : G,
        g ∈ (α j).range ↔ ∃ δ ∈ FundamentalGroup.peripheralSubgroupB A (T (j, torusExp 0)) γ,
          (hp.fundamentalGroupToMulOpposite e₀ δ).unop = g := by
  have cov := hp.isCoveringMap
  have hτ : Continuous torusExp :=
    (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).prodMk
      (Circle.exp.continuous.comp (continuous_const.mul continuous_snd))
  let F : Fin n → C((ℝ × ℝ) × I, M) := fun j =>
    ⟨fun y => k (T (j, torusExp y.1), y.2), k.continuous.comp
      ((T.continuous.comp (continuous_const.prodMk (hτ.comp continuous_fst))).prodMk
        continuous_snd)⟩
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  choose e he using fun j => hp.surjective (F j (0, 0))
  choose κ hκ _huniq using fun j => cov.existsUnique_continuousMap_lifts (F j) (0, 0) (e j) (he j)
  have hpκ : ∀ j v s, p (κ j (v, s)) = k (T (j, torusExp v), s) := fun j v s =>
    congrFun (hκ j).2 (v, s)
  have hτadd : ∀ (m : ℤ × ℤ) v, torusExp (v + intVec m) = torusExp v := fun m v =>
    ((torusExp_eq_iff v (v + intVec m)).2 ⟨m, rfl⟩).symm
  -- the translations
  have hshift : ∀ j m, ∃ g : G, ∀ v s, κ j (v + intVec m, s) = g • κ j (v, s) := fun j m => by
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1
      (show p (κ j (0 + intVec m, 0)) = p (κ j (0, 0)) by rw [hpκ, hpκ, hτadd])
    refine ⟨g, fun v s => ?_⟩
    have := hp.toContinuousConstSMul
    refine congrFun (cov.eq_of_comp_eq (g₁ := fun y : (ℝ × ℝ) × I => κ j (y.1 + intVec m, y.2))
      (g₂ := fun y => g • κ j y) (by fun_prop) ((κ j).continuous.const_smul g) ?_ (0, 0) hg.symm)
      (v, s)
    funext y
    simp only [comp_apply, hpκ, hp.map_smul, hτadd]
  choose f hf using hshift
  have hf0 : ∀ j, f j 0 = 1 := fun j => hp.isCancelSMul.right_cancel _ _ (κ j (0, 0)) (by
    rw [← hf, one_smul, show ((0 : ℝ × ℝ) + intVec 0) = 0 by simp [intVec]])
  have hfadd : ∀ j m m', f j (m + m') = f j m * f j m' := fun j m m' =>
    hp.isCancelSMul.right_cancel _ _ (κ j (0, 0)) (by
      rw [mul_smul, ← hf, ← hf, ← hf]
      congr 2
      simp [intVec, add_comm])
  let α : Fin n → (Multiplicative (ℤ × ℤ) →* G) := fun j =>
    { toFun := fun m => f j m.toAdd
      map_one' := hf0 j
      map_mul' := fun m m' => hfadd j _ _ }
  have hsep : ∀ g i j v w s t, g • κ i (v, s) = κ j (w, t) →
      i = j ∧ s = t ∧ ∃ m, w = v + intVec m ∧ g = α i (Multiplicative.ofAdd m) := by
    intro g i j v w s t h
    have h1 := congrArg p h
    rw [hp.map_smul, hpκ, hpκ] at h1
    obtain ⟨h2, rfl⟩ := Prod.mk.inj (hk h1)
    obtain ⟨rfl, h3⟩ := Prod.mk.inj (T.injective h2)
    obtain ⟨m, rfl⟩ := (torusExp_eq_iff v w).1 h3
    exact ⟨rfl, rfl, m, rfl, hp.isCancelSMul.right_cancel _ _ _ (h.trans (hf i m v s))⟩
  refine ⟨κ, α, hpκ, fun j m v s => hf j m v s, hsep, fun j => ?_⟩
  -- the group of a torus
  set a : A := T (j, torusExp 0) with ha
  have hpa : p (κ j (0, 0)) = (a : M) := by rw [hpκ, hk0]
  obtain ⟨Γ⟩ := PathConnectedSpace.joined (κ j (0, 0)) (e₀ : E)
  refine ⟨(Γ.map hp.continuous).cast hpa.symm (mem_preimage.1 e₀.2).symm, fun g => ?_⟩
  set γ := (Γ.map hp.continuous).cast hpa.symm (mem_preimage.1 e₀.2).symm with hγ
  -- a loop of the torus and the translation of its lift
  have hloop : ∀ (l : Path a a) (m : ℤ × ℤ) (L : Path (κ j (0, 0)) (κ j (0 + intVec m, 0))),
      (∀ t, p (L t) = (l t : M)) → ((hp.fundamentalGroupToMulOpposite e₀)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (γ.symm.trans ((l.map continuous_subtype_val).trans γ))))).unop =
            α j (Multiplicative.ofAdd m) := by
    intro l m L hL
    rw [← MulOpposite.op_inj, MulOpposite.op_unop, hp.fundamentalGroupToMulOpposite_apply_eq_Iff,
      MulOpposite.unop_op]
    have := hp.toContinuousConstSMul
    let Γg : Path (α j (Multiplicative.ofAdd m) • κ j (0, 0))
        (α j (Multiplicative.ofAdd m) • (e₀ : E)) :=
      Γ.map (continuous_const_smul _)
    let big : Path (e₀ : E) (α j (Multiplicative.ofAdd m) • (e₀ : E)) :=
      Γ.symm.trans (L.trans (Γg.cast (hf j m 0 0) rfl))
    have h := monodromy_eq_of_lift cov (γ.symm.trans ((l.map continuous_subtype_val).trans γ)) big
      (fun t => by
        have hh : ∀ u, p (Γg u) = γ u := fun u => hp.map_smul _
        simp only [big, Path.trans_apply]
        split_ifs
        · rfl
        · exact hL _
        · exact hh _)
    exact (congrArg Subtype.val h).symm
  constructor
  · rintro ⟨m, rfl⟩
    let l : Path a a :=
      { toFun := fun t => T (j, torusExp ((t : ℝ) • intVec m.toAdd))
        continuous_toFun := by fun_prop
        source' := by simp [ha]
        target' := by
          rw [ha, Set.Icc.coe_one, one_smul, ← zero_add (intVec m.toAdd), hτadd] }
    let L : Path (κ j (0, 0)) (κ j (0 + intVec m.toAdd, 0)) :=
      { toFun := fun t => κ j ((t : ℝ) • intVec m.toAdd, 0)
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }
    exact ⟨_, (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop A a γ _).2 ⟨l, rfl⟩,
      hloop l m.toAdd L fun t => by
        show p (κ j (_, 0)) = (T (j, _) : M)
        rw [hpκ, hk0]⟩
  · rintro ⟨δ, hδ, rfl⟩
    obtain ⟨l, rfl⟩ := (FundamentalGroup.mem_peripheralSubgroup_iff_exists_loop A a γ δ).1 hδ
    -- the loop stays in the torus and lifts to the plane
    have hj : ∀ t, (T.symm (l t)).1 = j := fun t => by
      have h1 : (T.symm (l t)).1 = (T.symm (l 0)).1 := PreconnectedSpace.constant inferInstance
        (continuous_fst.comp (T.symm.continuous.comp l.continuous))
      rw [h1, l.source, ha, T.symm_apply_apply]
    -- lift the torus coordinate of the loop to the plane
    let c : C(I, Circle × Circle) := ⟨fun t => (T.symm (l t)).2,
      continuous_snd.comp (T.symm.continuous.comp l.continuous)⟩
    obtain ⟨V, hV0, hV⟩ : ∃ V : C(I, ℝ × ℝ), V 0 = 0 ∧ ∀ t, torusExp (V t) = c t := by
      obtain ⟨V₁, hV₁, hV₁0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
        ⟨fun t => (c t).1, continuous_fst.comp c.continuous⟩ 0 (by
          show (T.symm (l 0)).2.1 = Circle.exp 0
          rw [l.source, ha, T.symm_apply_apply]; simp [torusExp])
      obtain ⟨V₂, hV₂, hV₂0⟩ := Circle.isCoveringMap_exp.exists_path_lifts
        ⟨fun t => (c t).2, continuous_snd.comp c.continuous⟩ 0 (by
          show (T.symm (l 0)).2.2 = Circle.exp 0
          rw [l.source, ha, T.symm_apply_apply]; simp [torusExp])
      refine ⟨⟨fun t => (V₁ t / (2 * Real.pi), V₂ t / (2 * Real.pi)), by fun_prop⟩,
        by simp [hV₁0, hV₂0], fun t => ?_⟩
      have h1 := congrFun hV₁ t
      have h2 := congrFun hV₂ t
      simp only [comp_apply, ContinuousMap.coe_mk] at h1 h2
      simp only [torusExp, ContinuousMap.coe_mk, mul_div_cancel₀ _ Real.two_pi_pos.ne']
      exact Prod.ext h1 h2
    obtain ⟨m, hm⟩ := (torusExp_eq_iff 0 (V 1)).1 (by
      rw [hV]; show _ = (T.symm (l 1)).2
      rw [l.target, ha, T.symm_apply_apply])
    let L : Path (κ j (0, 0)) (κ j (0 + intVec m, 0)) :=
      { toFun := fun t => κ j (V t, 0)
        continuous_toFun := by fun_prop
        source' := by rw [hV0]
        target' := by rw [hm] }
    refine ⟨Multiplicative.ofAdd m, (hloop l m L fun t => ?_).symm⟩
    show p (κ j (_, 0)) = (l t : M)
    rw [hpκ, hk0, hV]
    refine congrArg Subtype.val ?_
    rw [← hj t]
    exact T.apply_symm_apply _

end Hyperbolic

end
