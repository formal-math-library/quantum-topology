/-
How Mumford's classes pull back to the curves with a node.
-/
import Canon.Lemmas.FurtherTheory.DeligneMumford.NodeClass
import Canon.Lemmas.GromovWitten.Mumford.Class

/-!
# Mumford's classes under gluing

For odd `k` the classes `T_k` behave like the Chern characters of a bundle that does not see the
nodes: they are additive under separating gluing and pull back to themselves under non-separating
gluing.  What is used is `(ψ' + ψ'') ∑_{a+b=k-1} (-1)^a ψ'^a ψ''^b = ψ'^k + ψ''^k`.

## Main results

* `GromovWitten.pullback_relabel_mumfordClass`, `pullback_glueNonsep_mumfordClass`,
  `pullback_glueSep_mumfordClass`.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

variable {M : ModuliIntersectionData.{1}} {k g n g₁ n₁ g₂ n₂ : ℕ}

/-- Pullbacks respect the sum of the classes at the branches. -/
theorem pullback_branchSum {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (k : ℕ) (x y : ComplexCohomology Y) : ComplexCohomology.pullback f (branchSum k x y) =
      branchSum k (ComplexCohomology.pullback f x) (ComplexCohomology.pullback f y) :=
  map_branchSum _ k x y

/-- Pullbacks respect sums of powers. -/
theorem pullback_sum_pow {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {ι : Type} (s : Finset ι) (k : ℕ) (x : ι → ComplexCohomology Y) :
    ComplexCohomology.pullback f (∑ i ∈ s, x i ^ k) =
      ∑ i ∈ s, ComplexCohomology.pullback f (x i) ^ k := by
  simp only [map_sum, map_pow]

/-- The cross product of a class with `1`. -/
theorem pullFst_mul_pullSnd_one {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    (x : ComplexCohomology X) : pullFst (Y := Y) x * pullSnd (X := X) 1 = pullFst x := by
  rw [map_one, mul_one]

/-- The cross product of `1` with a class. -/
theorem pullFst_one_mul_pullSnd {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    (y : ComplexCohomology Y) : pullFst (Y := Y) 1 * pullSnd (X := X) y = pullSnd y := by
  rw [map_one, one_mul]

/-- The cotangent line class of the first branch is central. -/
theorem commute_pullFst_psiClass (x : ComplexCohomology (M.space g₁ (n₁ + 1) ×
    M.space g₂ (n₂ + 1))) : Commute (pullFst (M.psiClass (g := g₁) (Fin.last n₁))) x :=
  commute_pullback_of_even _ even_two _ x

/-- The classes at the separating nodes are natural and symmetric. -/
theorem isPairFamily_sepBranchSum (hM : M.IsDeligneMumford) (hk : Odd k) :
    IsPairFamily M (g := g) (n := n) fun g₁ n₁ g₂ n₂ _ _ => sepBranchSum M k g₁ n₁ g₂ n₂ := by
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  refine ⟨fun g₁ n₁ g₂ n₂ _ _ h₁ h₂ σ₁ σ₂ => ?_, fun g₁ n₁ g₂ n₂ _ _ _ _ _ => ?_⟩
  · rw [sepBranchSum, pullback_branchSum, pullback_prodMap_pullFst, pullback_prodMap_pullSnd,
      hψ.relabel g₁ _ h₁, hψ.relabel g₂ _ h₂, ← extendPerm_symm, ← extendPerm_symm,
      extendPerm_last, extendPerm_last]
  · have e₁ : ComplexCohomology.pullback ContinuousMap.prodSwap
        (pullFst (Y := M.space g₂ (n₂ + 1)) (M.psiClass (g := g₁) (Fin.last n₁))) =
        pullSnd (M.psiClass (g := g₁) (Fin.last n₁)) := singularCohomologyRingMap_map ℂ _ _ _
    have e₂ : ComplexCohomology.pullback ContinuousMap.prodSwap
        (pullSnd (X := M.space g₁ (n₁ + 1)) (M.psiClass (g := g₂) (Fin.last n₂))) =
        pullFst (M.psiClass (g := g₂) (Fin.last n₂)) := singularCohomologyRingMap_map ℂ _ _ _
    rw [sepBranchSum, sepBranchSum, pullback_branchSum, e₁, e₂,
      branchSum_comm hk (commute_pullFst_psiClass _)]

/-- The class at the new point beside a non-separating node. -/
theorem pullback_glueNonsepNew_psiClass (hM : M.IsDeligneMumford) {g' : ℕ} (h : g' + 1 = g) :
    ComplexCohomology.pullback (glueNonsepNew M h) (M.psiClass (Fin.last n)) =
      M.psiClass (Fin.last (n + 2)) := by
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  rw [glueNonsepNew, ← singularCohomologyRingMap_map,
    hψ.glueNonsep g g' (n + 1) h (by omega), hψ.relabel g' (n + 3) (by omega)]
  congr 1
  rw [Equiv.symm_apply_eq, Fin.cycleIcc_of_last (Fin.le_last _)]

/-- The class at the new point on the first curve, which needs the new point to be stable. -/
theorem pullback_glueSepLeft_psiClass (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (h₁ : 2 < 2 * g₁ + (n₁ + 2)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    ComplexCohomology.pullback (glueSepLeft M h h') (M.psiClass (Fin.last n)) =
      pullFst (M.psiClass (Fin.last (n₁ + 1))) := by
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  have e := hψ.glueSep_left g (n + 1) g₁ (n₁ + 1) g₂ n₂ h (by omega) (by omega) h₂ (Fin.last n₁)
  rw [glueSepLeft, ← singularCohomologyRingMap_map, ← singularCohomologyRingMap_map,
    hψ.relabel g (n + 1) (by omega), ← Equiv.Perm.inv_def, inv_inv,
    Fin.cycleIcc_of_last (Fin.le_last _), show (⟨n₁, by omega⟩ : Fin (n + 1)) =
      Fin.cast (show n₁ + 1 + n₂ = n + 1 by omega) (Fin.castAdd n₂ (Fin.last n₁)) from rfl, e]
  refine (pullback_prodMap_pullFst _ _ _).trans (congrArg _ ?_)
  rw [hψ.relabel g₁ (n₁ + 2) (by omega), Equiv.symm_swap, Equiv.swap_apply_left]

/-- The class at the new point on the second curve, which needs the new point to be stable. -/
theorem pullback_glueSepRight_psiClass (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 2)) :
    ComplexCohomology.pullback (glueSepRight M h h') (M.psiClass (Fin.last n)) =
      pullSnd (M.psiClass (Fin.last (n₂ + 1))) := by
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  have e := hψ.glueSep_right g (n + 1) g₁ n₁ g₂ (n₂ + 1) h (by omega) h₁ (by omega) (Fin.last n₂)
  rw [glueSepRight, ← singularCohomologyRingMap_map, show Fin.last n =
    Fin.cast (show n₁ + (n₂ + 1) = n + 1 by omega) (Fin.natAdd n₁ (Fin.last n₂)) from
      Fin.ext (by simp; omega), e]
  refine (pullback_prodMap_pullSnd _ _ _).trans (congrArg _ ?_)
  rw [hψ.relabel g₂ (n₂ + 2) (by omega), Equiv.symm_swap, Equiv.swap_apply_left]

variable (hM : M.IsDeligneMumford) (hk : Odd k)
include hM hk

/-- The part carried by the curves with a node does not see the labels. -/
theorem pullback_relabel_mumfordNode (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)) :
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (mumfordNode M k g n) =
      mumfordNode M k g n := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  rw [mumfordNode, boundaryPush, map_smul, map_add, map_sum, map_sum]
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
    exact C.labelPush_eq_splitPush H (isPairFamily_sepBranchSum hM hk) s.genus_eq
      ((splitLabel s).trans σ.symm) s.stable_fst s.stable_snd
  · refine Finset.sum_congr rfl fun z _ => ?_
    have hs : 2 < 2 * (z.1 : ℕ) + (n + 2) := by have := z.2; omega
    have e : ∀ i : Fin 2, (finSumFinEquiv.permCongr (σ.sumCongr (1 : Equiv.Perm (Fin 2)))).symm
        (Fin.natAdd n i) = Fin.natAdd n i := fun i => by
      rw [Equiv.symm_apply_eq]
      simp [Equiv.permCongr_apply]
    rw [C.pullback_relabel_loopPush H z.2 hs, loopBranchSum, pullback_branchSum, hψ.relabel _ _ hs,
      hψ.relabel _ _ hs]
    exact congrArg _ (congrArg₂ _ (congrArg _ (e 0)) (congrArg _ (e 1)))

/-- **The part carried by the curves with a node, at a non-separating node.** -/
theorem pullback_glueNonsep_mumfordNode {g' : ℕ} (h : g' + 1 = g) (hn : 1 ≤ n) :
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (mumfordNode M k g n) =
      mumfordNode M k g' (n + 2) -
        (M.psiClass (Fin.last n).castSucc ^ k + M.psiClass (Fin.last (n + 1)) ^ k) := by
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  have hs : 2 < 2 * g' + (n + 2) := by omega
  have hid : ∀ g n (x : ComplexCohomology (M.space g n)),
      ComplexCohomology.pullback (ContinuousMap.id _) x = x := fun g n x =>
    DFunLike.congr_fun (singularCohomologyRingMap_id ℂ (X := M.space g n)) x
  have hsep : ∀ s : Split g n, ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom
      (splitPush M s (sepBranchSum M k s.genusFst s.legs.card s.genusSnd s.legsᶜ.card)) =
        (∑ z : {z : Fin s.genusFst // (z : ℕ) + 1 = s.genusFst},
          labelPush M (show (z.1 : ℕ) + s.genusSnd = g' by
            have := z.2; have := s.genus_eq; omega) (addPairLeft (splitLabel s))
              (sepBranchSum M k z.1 (s.legs.card + 2) s.genusSnd s.legsᶜ.card)) +
        ∑ z : {z : Fin s.genusSnd // (z : ℕ) + 1 = s.genusSnd},
          labelPush M (show s.genusFst + (z.1 : ℕ) = g' by
            have := z.2; have := s.genus_eq; omega) (addPairRight (splitLabel s))
              (sepBranchSum M k s.genusFst s.legs.card z.1 (s.legsᶜ.card + 2)) := fun s => by
    rw [splitPush_eq_labelPush, C.glueNonsep_labelPush g g' n h _ _ _ _ s.genus_eq (splitLabel s)
      s.stable_fst s.stable_snd]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun z _ => congrArg _ ?_)
      (Finset.sum_congr rfl fun z _ => congrArg _ ?_)
    · rw [sepBranchSum, pullback_branchSum, pullback_prodMap_pullFst, pullback_prodMap_pullSnd,
        pullback_glueNonsepNew_psiClass hM, hid]
      rfl
    · rw [sepBranchSum, pullback_branchSum, pullback_prodMap_pullFst, pullback_prodMap_pullSnd,
        pullback_glueNonsepNew_psiClass hM, hid]
      rfl
  have hsw : ComplexCohomology.pullback
      (M.relabel (g := g') (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom
        (loopBranchSum M k g' n) = loopBranchSum M k g' n := by
    rw [loopBranchSum, pullback_branchSum, hψ.relabel _ _ hs, hψ.relabel _ _ hs, Equiv.symm_swap,
      Equiv.swap_apply_left, Equiv.swap_apply_right, branchSum_comm hk (commute_psiClass M _ _)]
  have hloop := C.glueNonsep_loopPush g g' n h hn hs _ hsw
  have h1 : ∀ z : {z : Fin g' // (z : ℕ) + 1 = g'}, ComplexCohomology.pullback
      ((M.glueNonsep (n := n + 2) z.2).hom.comp (M.relabel (g := (z.1 : ℕ)) (pairExchange n)).hom)
        (loopBranchSum M k g' n) = loopBranchSum M k z.1 (n + 2) := fun z => by
    have hz : 2 < 2 * (z.1 : ℕ) + (n + 2 + 2) := by omega
    rw [loopBranchSum, pullback_branchSum, ← singularCohomologyRingMap_map,
      ← singularCohomologyRingMap_map, hψ.glueNonsep _ _ _ z.2 hz, hψ.glueNonsep _ _ _ z.2 hz,
      hψ.relabel _ _ hz, hψ.relabel _ _ hz, pairExchange_symm_zero, pairExchange_symm_one]
    rfl
  have h2 : ∀ t : LegSplit g' n 1 1, ComplexCohomology.pullback
      ((labelGlue M t.genus_eq (splitPair t.label)).comp
          ((M.relabel (g := t.genusFst)
              (Equiv.swap (Fin.last t.legs.card).castSucc (Fin.last (t.legs.card + 1)))).hom.prodMap
            (M.relabel (g := t.genusSnd)
              (Equiv.swap (Fin.last t.legsᶜ.card).castSucc
                (Fin.last (t.legsᶜ.card + 1)))).hom)) (loopBranchSum M k g' n) =
      sepBranchSum M k t.genusFst (t.legs.card + 1) t.genusSnd (t.legsᶜ.card + 1) := fun t => by
    have h₁ := t.stable_fst
    have h₂ := t.stable_snd
    have e₁ := C.pullback_labelGlue_psiClass_inl t.genus_eq (splitPair t.label) h₁ h₂ (Fin.last _)
    have e₂ := C.pullback_labelGlue_psiClass_inr t.genus_eq (splitPair t.label) h₁ h₂ (Fin.last _)
    rw [splitPair_inl_last] at e₁
    rw [splitPair_inr_last] at e₂
    rw [loopBranchSum, pullback_branchSum, ← singularCohomologyRingMap_map,
      ← singularCohomologyRingMap_map, e₁, e₂]
    refine congrArg₂ (branchSum k) ((pullback_prodMap_pullFst _ _ _).trans (congrArg _ ?_))
      ((pullback_prodMap_pullSnd _ _ _).trans (congrArg _ ?_))
    · rw [hψ.relabel _ _ (by omega), Equiv.symm_swap, Equiv.swap_apply_left]
    · rw [hψ.relabel _ _ (by omega), Equiv.symm_swap, Equiv.swap_apply_left]
  have h3 : (M.psiClass (Fin.last n).castSucc + M.psiClass (Fin.last (n + 1))) *
      loopBranchSum M k g' n = M.psiClass (Fin.last n).castSucc ^ k +
        M.psiClass (Fin.last (n + 1)) ^ k := by
    rw [← branchSum_mul_add hk (commute_psiClass M _ _), loopBranchSum]
    exact ((commute_psiClass M _ _).add_left (commute_psiClass M _ _)).eq
  rw [mumfordNode, mumfordNode, boundaryPush, boundaryPush, map_smul, map_add, map_sum, map_sum,
    Finset.sum_congr rfl fun s _ => hsep s, Fintype.sum_eq_single ⟨⟨g', by omega⟩, h⟩
      (fun x hx => absurd (Subtype.ext (Fin.ext (by have := x.2; simp; omega))) hx), hloop,
    C.sum_splitPush_addTwo H (isPairFamily_sepBranchSum hM hk) h]
  simp only [h1, h2, h3]
  module

/-- **The part carried by the curves with a node, at a separating node.** -/
theorem pullback_glueSep_mumfordNode (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    ComplexCohomology.pullback (M.glueSep h h').hom (mumfordNode M k g n) =
      pullFst (mumfordNode M k g₁ (n₁ + 1) - M.psiClass (Fin.last n₁) ^ k) +
        pullSnd (mumfordNode M k g₂ (n₂ + 1) - M.psiClass (Fin.last n₂) ^ k) := by
  subst h h'
  have C := gluingCalculus_of_isDeligneMumford hM
  have H := intersectionFacts_of_isDeligneMumford hM
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  have hid : ∀ g n (x : ComplexCohomology (M.space g n)),
      ComplexCohomology.pullback (ContinuousMap.id _) x = x := fun g n x =>
    DFunLike.congr_fun (singularCohomologyRingMap_id ℂ (X := M.space g n)) x
  have hsep := C.glueSep_labelPush g₁ n₁ g₂ n₂ h₁ h₂ _ (isPairFamily_sepBranchSum hM hk) Unit
    (fun _ => {()})
    (fun t _ => sepBranchSum M k t.genusFst t.legs.card t.genusSnd (t.legsᶜ.card + 1))
    (fun _ _ => 1)
    (fun _ => {()}) (fun _ _ => 1)
    (fun t _ => sepBranchSum M k t.genusFst t.legs.card t.genusSnd (t.legsᶜ.card + 1))
    (fun t => by
      rw [Finset.sum_singleton, pullFst_mul_pullSnd_one, sepBranchSum, pullback_branchSum,
        sepBranchSum, pullback_branchSum, ← singularCohomologyRingMap_map,
        ← singularCohomologyRingMap_map, pullback_prodMap_pullFst, pullback_prodMap_pullSnd,
        pullback_glueSepLeft_psiClass hM rfl rfl (by have := t.stable_snd; omega) h₂, hid]
      simp only [singularCohomologyRingMap_map]
      rfl) fun t => by
      rw [Finset.sum_singleton, pullFst_one_mul_pullSnd, sepBranchSum, pullback_branchSum,
        sepBranchSum, pullback_branchSum, ← singularCohomologyRingMap_map,
        ← singularCohomologyRingMap_map, pullback_prodMap_pullFst, pullback_prodMap_pullSnd,
        pullback_glueSepRight_psiClass hM rfl rfl h₁ (by have := t.stable_snd; omega), hid]
      simp only [singularCohomologyRingMap_map]
      rfl
  have hsw : ∀ g n, 2 < 2 * g + (n + 2) → ComplexCohomology.pullback
      (M.relabel (g := g) (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom
        (loopBranchSum M k g n) = loopBranchSum M k g n := fun g n hs => by
    rw [loopBranchSum, pullback_branchSum, hψ.relabel _ _ hs, hψ.relabel _ _ hs, Equiv.symm_swap,
      Equiv.swap_apply_left, Equiv.swap_apply_right, branchSum_comm hk (commute_psiClass M _ _)]
  have hloop : ∑ x : {x : Fin (g₁ + g₂) // (x : ℕ) + 1 = g₁ + g₂}, ComplexCohomology.pullback
      (M.glueSep (g₁ := g₁) (g₂ := g₂) rfl (rfl : n₁ + n₂ = n₁ + n₂)).hom
      (loopPush M x.2 (loopBranchSum M k x.1 (n₁ + n₂))) =
      pullFst (∑ z : {z : Fin g₁ // (z : ℕ) + 1 = g₁},
        loopPush M (n := n₁ + 1) z.2 (loopBranchSum M k z.1 (n₁ + 1))) +
        pullSnd (∑ z : {z : Fin g₂ // (z : ℕ) + 1 = g₂},
          loopPush M (n := n₂ + 1) z.2 (loopBranchSum M k z.1 (n₂ + 1))) := by
    by_cases h0 : g₁ + g₂ = 0
    · rw [Finset.sum_eq_zero fun x _ => (by have := x.2; omega : False).elim,
        Finset.sum_eq_zero fun x _ => (by have := x.2; omega : False).elim,
        Finset.sum_eq_zero fun x _ => (by have := x.2; omega : False).elim, map_zero, map_zero,
        add_zero]
    · obtain ⟨g', hg'⟩ : ∃ g', g' + 1 = g₁ + g₂ := ⟨g₁ + g₂ - 1, by omega⟩
      have := C.glueSep_loopPush g' g₁ n₁ g₂ n₂ hg' h₁ h₂ (loopBranchSum M k g' (n₁ + n₂))
        (hsw _ _ (by omega)) Unit
        (fun _ => {()}) (fun z _ => loopBranchSum M k z.1 (n₁ + 1)) (fun _ _ => 1)
        (fun _ => {()}) (fun _ _ => 1) (fun z _ => loopBranchSum M k z.1 (n₂ + 1))
        (fun z => by
          have hz := z.2
          have e₁ := C.pullback_labelGlue_psiClass_inl (show (z.1 : ℕ) + g₂ = g' by omega)
            (addPairLeft (blockLabel (rfl : n₁ + n₂ = n₁ + n₂))) (by omega) h₂ (Fin.last _).castSucc
          have e₂ := C.pullback_labelGlue_psiClass_inl (show (z.1 : ℕ) + g₂ = g' by omega)
            (addPairLeft (blockLabel (rfl : n₁ + n₂ = n₁ + n₂))) (by omega) h₂ (Fin.last _)
          rw [addPairLeft_inl_castSucc_last] at e₁
          rw [addPairLeft_inl_last] at e₂
          rw [Finset.sum_singleton, pullFst_mul_pullSnd_one, loopBranchSum, pullback_branchSum,
            loopBranchSum, pullback_branchSum, ← singularCohomologyRingMap_map,
            ← singularCohomologyRingMap_map, e₁, e₂]
          refine congrArg₂ (branchSum k) ((pullback_prodMap_pullFst _ _ _).trans (congrArg _ ?_))
            ((pullback_prodMap_pullFst _ _ _).trans (congrArg _ ?_))
          · rw [hψ.relabel _ _ (by omega)]
            exact congrArg _ ((Equiv.symm_apply_eq _).1 (cycleIcc_symm_one n₁)).symm
          · rw [hψ.relabel _ _ (by omega)]
            exact congrArg _ ((Equiv.symm_apply_eq _).1 (cycleIcc_symm_two n₁)).symm) fun z => by
          have hz := z.2
          have e₁ := C.pullback_labelGlue_psiClass_inr (show g₁ + (z.1 : ℕ) = g' by omega)
            (addPairRight (blockLabel (rfl : n₁ + n₂ = n₁ + n₂))) h₁ (by omega)
            (Fin.last _).castSucc
          have e₂ := C.pullback_labelGlue_psiClass_inr (show g₁ + (z.1 : ℕ) = g' by omega)
            (addPairRight (blockLabel (rfl : n₁ + n₂ = n₁ + n₂))) h₁ (by omega) (Fin.last _)
          rw [addPairRight_inr_castSucc_last] at e₁
          rw [addPairRight_inr_last] at e₂
          rw [Finset.sum_singleton, pullFst_one_mul_pullSnd, loopBranchSum, pullback_branchSum,
            loopBranchSum, pullback_branchSum, ← singularCohomologyRingMap_map,
            ← singularCohomologyRingMap_map, e₁, e₂]
          refine congrArg₂ (branchSum k) ((pullback_prodMap_pullSnd _ _ _).trans (congrArg _ ?_))
            ((pullback_prodMap_pullSnd _ _ _).trans (congrArg _ ?_))
          · rw [hψ.relabel _ _ (by omega)]
            exact congrArg _ ((Equiv.symm_apply_eq _).1 (cycleIcc_symm_one n₂)).symm
          · rw [hψ.relabel _ _ (by omega)]
            exact congrArg _ ((Equiv.symm_apply_eq _).1 (cycleIcc_symm_two n₂)).symm
      rw [Fintype.sum_eq_single ⟨⟨g', by omega⟩, hg'⟩
        (fun x hx => absurd (Subtype.ext (Fin.ext (by have := x.2; simp; omega))) hx)]
      simpa only [Finset.sum_singleton, pullFst_mul_pullSnd_one, pullFst_one_mul_pullSnd,
        map_sum] using this
  have h₁' := C.sum_splitPush_addOne H (isPairFamily_sepBranchSum hM hk (g := g₁) (n := n₁ + 1))
  have h₂' := C.sum_splitPush_addOne H (isPairFamily_sepBranchSum hM hk (g := g₂) (n := n₂ + 1))
  have hself : (pullFst (M.psiClass (Fin.last n₁)) + pullSnd (M.psiClass (Fin.last n₂))) *
      sepBranchSum M k g₁ n₁ g₂ n₂ =
        pullFst (M.psiClass (Fin.last n₁)) ^ k + pullSnd (M.psiClass (Fin.last n₂)) ^ k := by
    rw [← branchSum_mul_add hk (commute_pullFst_psiClass _)]
    exact ((commute_pullFst_psiClass _).add_left (commute_pullback_of_even _ even_two _ _)).eq
  rw [mumfordNode, mumfordNode, mumfordNode, boundaryPush, boundaryPush, boundaryPush, map_smul,
    map_add, hsep, map_sum, hloop, h₁', h₂']
  have hf : ContinuousMap.fst = (⟨Prod.fst, continuous_fst⟩ :
    C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1))) := rfl
  have hg : ContinuousMap.snd = (⟨Prod.snd, continuous_snd⟩ :
    C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1))) := rfl
  simp only [Finset.sum_singleton, pullFst_mul_pullSnd_one, pullFst_one_mul_pullSnd, map_smul,
    map_add, map_sub, map_sum, map_pow, smul_add, hf, hg, hself]
  module

/-- **Mumford's class does not see the labels.** -/
theorem pullback_relabel_mumfordClass (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)) :
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (mumfordClass M k g n) =
      mumfordClass M k g n := by
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  rw [mumfordClass, map_add, map_sub, map_sum, pullback_relabel_mumfordNode hM hk h,
    pullback_relabel_kappaClass (fun _ _ h α => exists_isPushforward_space hM h _ _ α)
      (fun _ _ h _ => eq_zero_of_integral_mul hM h) hψ (relabelFacts_of_isDeligneMumford hM) k h,
    Finset.sum_congr rfl fun i _ => (map_pow _ _ _).trans (congrArg (· ^ k) (hψ.relabel g n h σ i)),
    Equiv.sum_comp σ.symm fun i => M.psiClass (g := g) i ^ k]

/-- **Mumford's class pulls back to itself under non-separating gluing.** -/
theorem pullback_glueNonsep_mumfordClass {g' : ℕ} (h : g' + 1 = g) (hn : 1 ≤ n) :
    ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom (mumfordClass M k g n) =
      mumfordClass M k g' (n + 2) := by
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  have hs : 2 < 2 * g' + (n + 2) := by omega
  rw [mumfordClass, map_add, map_sub, map_sum, pullback_glueNonsep_mumfordNode hM hk h hn,
    pullback_glueNonsep_kappaClass (fun _ _ h α => exists_isPushforward_space hM h _ _ α)
      (fun _ _ h _ => eq_zero_of_integral_mul hM h) hψ (gluingBaseChange_of_isDeligneMumford hM)
      k h hs, Finset.sum_congr rfl fun i _ => (map_pow _ _ _).trans
        (congrArg (· ^ k) (hψ.glueNonsep g g' n h hs i)), mumfordClass,
    Fin.sum_univ_castSucc (n := n + 1), Fin.sum_univ_castSucc (n := n)]
  abel

/-- **Mumford's class is additive under separating gluing.** -/
theorem pullback_glueSep_mumfordClass (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1)) :
    ComplexCohomology.pullback (M.glueSep h h').hom (mumfordClass M k g n) =
      pullFst (mumfordClass M k g₁ (n₁ + 1)) + pullSnd (mumfordClass M k g₂ (n₂ + 1)) := by
  have hψ := psiGluingFacts_of_isDeligneMumford hM
  subst h'
  have hs : ComplexCohomology.pullback (M.glueSep h (rfl : n₁ + n₂ = n₁ + n₂)).hom
      (∑ i, M.psiClass i ^ k) = pullFst (∑ i : Fin n₁, M.psiClass i.castSucc ^ k) +
        pullSnd (∑ i : Fin n₂, M.psiClass i.castSucc ^ k) := by
    rw [pullback_sum_pow, pullback_sum_pow, pullback_sum_pow, Fin.sum_univ_add]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i _ =>
        congrArg (· ^ k) (hψ.glueSep_left g _ g₁ n₁ g₂ n₂ h rfl h₁ h₂ i))
      (Finset.sum_congr rfl fun i _ =>
        congrArg (· ^ k) (hψ.glueSep_right g _ g₁ n₁ g₂ n₂ h rfl h₁ h₂ i))
  rw [mumfordClass, map_add, map_sub, pullback_glueSep_mumfordNode hM hk h rfl h₁ h₂,
    pullback_glueSep_kappaClass (fun _ _ h α => exists_isPushforward_space hM h _ _ α) hψ
      (gluingBaseChange_of_isDeligneMumford hM) k h rfl h₁ h₂, hs, mumfordClass, mumfordClass,
    Fin.sum_univ_castSucc (n := n₁), Fin.sum_univ_castSucc (n := n₂)]
  simp only [map_add, map_sub]
  have hf : ContinuousMap.fst = (⟨Prod.fst, continuous_fst⟩ :
    C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1))) := rfl
  have hg : ContinuousMap.snd = (⟨Prod.snd, continuous_snd⟩ :
    C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1))) := rfl
  simp only [hf, hg]
  abel

end GromovWitten
