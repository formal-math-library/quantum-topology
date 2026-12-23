/-
The operators counting the rectangles with one `X` on collapsed homology.
-/
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.Torsion.Induced

/-!
# The operators with one `X` on collapsed homology

For a set `D` of columns that is a union of components, the count of the rectangles with exactly
one `X`, in a column of `D`, is a chain map of the associated graded complex.  Its map on
collapsed homology commutes with the common variable, and two such maps commute, as follows from
the part of the square of the differential that counts two `X`s.

## Main results

* `Grid.Diagram.exists_oneXOp_isInduced`: the operator of a union of components induces a map.
* `Grid.Diagram.comp_collapsedVar_of_isInduced_oneXOp`: it commutes with the common variable.
* `Grid.Diagram.commute_of_isInduced_oneXOp`: two of them commute.
* `Grid.Diagram.comp_self_eq_zero_of_isInduced_oneXOp`: each squares to zero.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n l : ℕ} (G : Diagram n)

/-- For `D` closed under following the link, the count of the rectangles with one `X` in `D`
anticommutes with the differential of the associated graded complex. -/
theorem countOp_comp_oneXOp_add {D : Finset (Fin n)} (hD : ∀ c, c ∈ D ↔ G.next c ∈ D) :
    G.countOp (ZMod 2) ∅ 0 ∘ₗ G.oneXOp D + G.oneXOp D ∘ₗ G.countOp (ZMod 2) ∅ 0 = 0 := by
  have hsum : G.countOp (ZMod 2) ∅ 0 ∘ₗ G.oneXOp D + G.oneXOp D ∘ₗ G.countOp (ZMod 2) ∅ 0 =
      ∑ c ∈ D, (mulVar (ZMod 2) (Equiv.Perm (Fin n)) (G.O.symm (G.X c)) +
        mulVar (ZMod 2) (Equiv.Perm (Fin n)) c) := by
    refine LinearMap.ext fun z => ?_
    simp only [oneXOp, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have h := LinearMap.congr_fun (G.countOp_homotopy (k := ZMod 2) ∅ c) z
    simpa [blockedMulVar] using h
  have hperm : ∑ c ∈ D, mulVar (ZMod 2) (Equiv.Perm (Fin n)) (G.O.symm (G.X c)) =
      ∑ c ∈ D, mulVar (ZMod 2) (Equiv.Perm (Fin n)) c :=
    Finset.sum_equiv G.next.symm (fun c => by simpa using (hD (G.next.symm c)).symm)
      fun c _ => rfl
  rw [hsum, Finset.sum_add_distrib, hperm]
  refine LinearMap.ext fun z => ?_
  rw [LinearMap.add_apply, LinearMap.zero_apply]
  exact ZModModule.add_self _

/-- The count of the rectangles with one `X` in a union of components is a chain map. -/
theorem oneXOp_apply_countOp {D : Finset (Fin n)} (hD : ∀ c, c ∈ D ↔ G.next c ∈ D) (z : Gens n) :
    G.oneXOp D (G.countOp (ZMod 2) ∅ 0 z) = G.countOp (ZMod 2) ∅ 0 (G.oneXOp D z) := by
  have h := LinearMap.congr_fun (G.countOp_comp_oneXOp_add hD) z
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    ← ZModModule.sub_eq_add, sub_eq_zero] at h
  exact h.symm

/-- The count of the rectangles with one `X` in a union of components induces a map of the
collapsed homology. -/
theorem exists_oneXOp_isInduced (m : Fin (l + 1) → Fin n) {D : Finset (Fin n)}
    (hD : ∀ c, c ∈ D ↔ G.next c ∈ D) : ∃ F, IsInduced G m G m (G.oneXOp D) F :=
  (G.existsUnique_isInduced m G m _ (G.collapseRel_le_comap_oneXOp m D) fun z => by
    rw [G.oneXOp_apply_countOp hD, sub_self]
    exact zero_mem _).exists

/-- The counts with one `X` commute with the variables. -/
theorem oneXOp_comp_mulVar (D : Finset (Fin n)) (j : Fin n) :
    G.oneXOp D ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) j =
      mulVar (ZMod 2) (Equiv.Perm (Fin n)) j ∘ₗ G.oneXOp D := by
  refine LinearMap.ext fun z => ?_
  simp only [oneXOp, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun c _ =>
    (LinearMap.congr_fun (G.mulVar_comp_countOp (k := ZMod 2) ∅ (Pi.single c 1) j) z).symm

variable {G} {m : Fin (l + 1) → Fin n}

/-- The map induced by a count with one `X` commutes with the common variable. -/
theorem comp_collapsedVar_of_isInduced_oneXOp {D : Finset (Fin n)}
    {F : Module.End (ZMod 2) (G.collapsedHomology m)}
    (hF : IsInduced G m G m (G.oneXOp D) F) :
    F ∘ₗ G.collapsedVar m = G.collapsedVar m ∘ₗ F := by
  have h := hF.comp (G.isInduced_collapsedVar m)
  rw [G.oneXOp_comp_mulVar] at h
  exact h.unique ((G.isInduced_collapsedVar m).comp hF)

variable (G)

/-- The chains with the `X`s of two columns are the juxtapositions of a chain without `X` and
one with both, or of two chains with one each. -/
theorem ite_chainCond_add_pair {M : Type*} [AddMonoid M] {c c' : Fin n} (hc : c ≠ c')
    {ch₁ ch₂ : Fin n × Fin n → ℤ} (h₁ : ∀ p, ch₁ p = 0 ∨ ch₁ p = 1)
    (h₂ : ∀ p, ch₂ p = 0 ∨ ch₂ p = 1) (a : M) :
    (if G.ChainCond ∅ (Pi.single c 1 + Pi.single c' 1) (ch₁ + ch₂) then a else 0) =
      (if G.ChainCond ∅ (Pi.single c 1 + Pi.single c' 1) ch₁ ∧ G.ChainCond ∅ 0 ch₂
          then a else 0) +
        (if G.ChainCond ∅ 0 ch₁ ∧ G.ChainCond ∅ (Pi.single c 1 + Pi.single c' 1) ch₂
          then a else 0) +
        (if G.ChainCond ∅ (Pi.single c 1) ch₁ ∧ G.ChainCond ∅ (Pi.single c' 1) ch₂
          then a else 0) +
        (if G.ChainCond ∅ (Pi.single c' 1) ch₁ ∧ G.ChainCond ∅ (Pi.single c 1) ch₂
          then a else 0) := by
  have hX : ∀ (v : Fin n → ℤ) (ch : Fin n × Fin n → ℤ),
      G.ChainCond ∅ v ch ↔ (fun i => ch (i, G.X i)) = v := fun v ch => by simp [ChainCond]
  simp only [hX]
  set f : Fin n → ℤ := fun i => ch₁ (i, G.X i)
  set g : Fin n → ℤ := fun i => ch₂ (i, G.X i)
  set e : Fin n → ℤ := Pi.single c 1
  set e' : Fin n → ℤ := Pi.single c' 1
  have hec : e c = 1 := Pi.single_eq_same c 1
  have hec' : e c' = 0 := Pi.single_eq_of_ne hc.symm 1
  have he'c : e' c = 0 := Pi.single_eq_of_ne hc 1
  have he'c' : e' c' = 1 := Pi.single_eq_same c' 1
  change (if f + g = e + e' then a else 0) = _
  by_cases h : f + g = e + e'
  · have key : ∀ i, i ≠ c → i ≠ c' → f i = 0 ∧ g i = 0 := fun i hi hi' => by
      have e1 := congrFun h i
      have e2 := h₁ (i, G.X i)
      have e3 := h₂ (i, G.X i)
      simp only [Pi.add_apply, e, e', Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi'] at e1
      change (f i = 0 ∨ f i = 1) at e2
      change (g i = 0 ∨ g i = 1) at e3
      omega
    have hf : ∀ v : Fin n → ℤ, (∀ i, i ≠ c → i ≠ c' → v i = 0) →
        (f = v ↔ f c = v c ∧ f c' = v c') := fun v hv =>
      ⟨fun hv' => by simp [hv'], fun hv' => funext fun i => by
        by_cases hi : i = c
        · rw [hi, hv'.1]
        · by_cases hi' : i = c'
          · rw [hi', hv'.2]
          · rw [hv i hi hi', (key i hi hi').1]⟩
    have hg : ∀ u w : Fin n → ℤ, u + w = e + e' → (f = u ∧ g = w ↔ f = u) := fun u w huw =>
      ⟨And.left, fun hu => ⟨hu, add_left_cancel (a := u) (by rw [huw, ← h, hu])⟩⟩
    rw [if_pos h, if_congr (hg (e + e') 0 (add_zero _)) rfl rfl,
      if_congr (hg 0 (e + e') (zero_add _)) rfl rfl, if_congr (hg e e' rfl) rfl rfl,
      if_congr (hg e' e (add_comm _ _)) rfl rfl]
    have hse : ∀ i, i ≠ c → i ≠ c' → e i = 0 ∧ e' i = 0 := fun i hi hi' =>
      ⟨Pi.single_eq_of_ne hi 1, Pi.single_eq_of_ne hi' 1⟩
    rw [if_congr (hf (e + e') fun i hi hi' => by simp [hse i hi hi']) rfl rfl,
      if_congr (hf 0 fun i _ _ => rfl) rfl rfl,
      if_congr (hf e fun i hi hi' => (hse i hi hi').1) rfl rfl,
      if_congr (hf e' fun i hi hi' => (hse i hi hi').2) rfl rfl]
    have e2 : f c = 0 ∨ f c = 1 := h₁ (c, G.X c)
    have e3 : f c' = 0 ∨ f c' = 1 := h₁ (c', G.X c')
    rcases e2 with e2 | e2 <;> rcases e3 with e3 | e3 <;>
      simp [e2, e3, hec, hec', he'c, he'c']
  · have hne : ∀ u w : Fin n → ℤ, u + w = e + e' → ¬ (f = u ∧ g = w) :=
      fun u w huw hfg => h (by rw [hfg.1, hfg.2, huw])
    rw [if_neg h, if_neg (hne _ _ (add_zero _)), if_neg (hne _ _ (zero_add _)),
      if_neg (hne _ _ rfl), if_neg (hne _ _ (add_comm _ _))]
    simp

/-- **The part of the square of the differential with two `X`s.**  For two columns, the counts
with one `X` commute up to the homotopy that counts the rectangles with both. -/
theorem countOp_single_comp_single_add {c c' : Fin n} (hc : c ≠ c') :
    G.countOp (ZMod 2) ∅ 0 ∘ₗ G.countOp (ZMod 2) ∅ (Pi.single c 1 + Pi.single c' 1) +
        G.countOp (ZMod 2) ∅ (Pi.single c 1 + Pi.single c' 1) ∘ₗ G.countOp (ZMod 2) ∅ 0 +
        G.countOp (ZMod 2) ∅ (Pi.single c' 1) ∘ₗ G.countOp (ZMod 2) ∅ (Pi.single c 1) +
        G.countOp (ZMod 2) ∅ (Pi.single c 1) ∘ₗ G.countOp (ZMod 2) ∅ (Pi.single c' 1) = 0 := by
  apply Finsupp.lhom_ext
  rintro ⟨x, μ⟩ a
  rw [single_eq_smul_single_one, map_smul, LinearMap.zero_apply]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, countOp_countOp_single,
    ← Finset.sum_add_distrib]
  have key := sum_juxt_of_add_self (add_self_eq_zero_of_charTwo (k := ZMod 2))
    (fun ch z => if G.ChainCond ∅ (Pi.single c 1 + Pi.single c' 1) ch then
      Finsupp.single (z, μ + G.chainExponent ch) (1 : ZMod 2) else 0) x
  refine smul_eq_zero_of_right a (Eq.trans (Finset.sum_congr rfl fun r₁ _ =>
    Finset.sum_congr rfl fun r₂ _ => ?_) (key.trans (Finset.sum_eq_zero fun i _ => ?_)))
  · change _ = if G.ChainCond ∅ (Pi.single c 1 + Pi.single c' 1)
        (r₁.rect.chain + r₂.rect.chain) then
      Finsupp.single (r₂.tgt, μ + G.chainExponent (r₁.rect.chain + r₂.rect.chain)) (1 : ZMod 2)
      else 0
    rw [chainExponent_add (RectB.chain_eq_zero_or_eq_one _) (RectB.chain_eq_zero_or_eq_one _),
      ← add_assoc μ,
      G.ite_chainCond_add_pair hc (RectB.chain_eq_zero_or_eq_one _)
        (RectB.chain_eq_zero_or_eq_one _)]
  · have hn := G.two_le_of_column i
    have hne : ∀ j : Fin n, (Pi.single c 1 + Pi.single c' 1 : Fin n → ℤ) ≠ Pi.single j 1 := by
      intro j h
      have h1 := congrFun h c
      have h2 := congrFun h c'
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hc, add_zero, Pi.single_apply] at h1
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hc.symm, zero_add,
        Pi.single_apply] at h2
      split_ifs at h1 h2 with hj hj'
      · exact hc (hj.trans hj'.symm)
      all_goals omega
    rw [if_neg fun h => hne _ ((G.chainCond_hAnnulus hn ∅ _ i).1 h).1,
      if_neg fun h => hne _ ((G.chainCond_vAnnulus hn ∅ _ i).1 h).1, add_zero]

variable {G}

/-- **The maps induced by two counts with one `X` commute.** -/
theorem commute_of_isInduced_oneXOp {D D' : Finset (Fin n)}
    {F F' : Module.End (ZMod 2) (G.collapsedHomology m)}
    (hF : IsInduced G m G m (G.oneXOp D) F) (hF' : IsInduced G m G m (G.oneXOp D') F') :
    Commute F F' := by
  let H : Gens n →ₗ[ZMod 2] Gens n := ∑ c ∈ D, ∑ c' ∈ D',
    if c = c' then 0 else G.countOp (ZMod 2) ∅ (Pi.single c 1 + Pi.single c' 1)
  have hH : collapseRel m ≤ (collapseRel m).comap H := by
    refine collapseRel_le_comap _ fun t => ?_
    refine LinearMap.ext fun z => ?_
    simp only [H, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    split_ifs with hc
    · simp
    · exact (LinearMap.congr_fun (G.mulVar_comp_countOp (k := ZMod 2) ∅
        (Pi.single c 1 + Pi.single c' 1) (m t)) z).symm
  refine (hF.comp hF').eq_of_homotopic (hF'.comp hF) hH fun z => ?_
  suffices h : (G.oneXOp D ∘ₗ G.oneXOp D') z + (G.oneXOp D' ∘ₗ G.oneXOp D) z +
      (H (G.countOp (ZMod 2) ∅ 0 z) + G.countOp (ZMod 2) ∅ 0 (H z)) = 0 by
    rw [ZModModule.sub_eq_add, ZModModule.sub_eq_add, h]
    exact zero_mem _
  simp only [H, oneXOp, LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  rw [Finset.sum_comm (s := D') (t := D) (f := fun c c' =>
    G.countOp (ZMod 2) ∅ (Pi.single c' 1) (G.countOp (ZMod 2) ∅ (Pi.single c 1) z))]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ => ?_
  by_cases hc : c = c'
  · subst hc
    simp [ZModModule.add_self]
  · have h := LinearMap.congr_fun (G.countOp_single_comp_single_add hc) z
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
    rw [if_neg hc]
    refine Eq.trans ?_ h
    abel

variable (G)

/-- The count of the rectangles with the `X` of one column squares to zero: no annulus and no
rectangle contains an `X` twice. -/
theorem countOp_single_comp_self (c : Fin n) :
    G.countOp (ZMod 2) ∅ (Pi.single c 1) ∘ₗ G.countOp (ZMod 2) ∅ (Pi.single c 1) = 0 := by
  apply Finsupp.lhom_ext
  rintro ⟨x, μ⟩ a
  rw [single_eq_smul_single_one, map_smul, LinearMap.zero_apply, LinearMap.comp_apply,
    countOp_countOp_single]
  have key := sum_juxt_of_add_self (add_self_eq_zero_of_charTwo (k := ZMod 2))
    (fun ch z => if G.ChainCond ∅ (Pi.single c 2) ch then
      Finsupp.single (z, μ + G.chainExponent ch) (1 : ZMod 2) else 0) x
  refine smul_eq_zero_of_right a (Eq.trans (Finset.sum_congr rfl fun r₁ _ =>
    Finset.sum_congr rfl fun r₂ _ => ?_) (key.trans (Finset.sum_eq_zero fun i _ => ?_)))
  · change _ = if G.ChainCond ∅ (Pi.single c 2) (r₁.rect.chain + r₂.rect.chain) then
      Finsupp.single (r₂.tgt, μ + G.chainExponent (r₁.rect.chain + r₂.rect.chain)) (1 : ZMod 2)
      else 0
    rw [chainExponent_add (RectB.chain_eq_zero_or_eq_one _) (RectB.chain_eq_zero_or_eq_one _),
      ← add_assoc μ]
    refine if_congr ?_ rfl rfl
    simp only [ChainCond, Finset.notMem_empty, false_implies, implies_true, and_true, funext_iff,
      Pi.add_apply, Pi.single_apply, ← forall_and]
    refine forall_congr' fun i => ?_
    rcases r₁.rect.chain_eq_zero_or_eq_one (i, G.X i) with h₁ | h₁ <;>
      rcases r₂.rect.chain_eq_zero_or_eq_one (i, G.X i) with h₂ | h₂ <;>
      split_ifs <;> omega
  · have hn := G.two_le_of_column i
    have hne : ∀ j : Fin n, (Pi.single c 2 : Fin n → ℤ) ≠ Pi.single j 1 := fun j h => by
      have h1 := congrFun h c
      rw [Pi.single_eq_same, Pi.single_apply] at h1
      split_ifs at h1 <;> omega
    rw [if_neg fun h => hne _ ((G.chainCond_hAnnulus hn ∅ _ i).1 h).1,
      if_neg fun h => hne _ ((G.chainCond_vAnnulus hn ∅ _ i).1 h).1, add_zero]

/-- The count with one `X` squares to zero up to a homotopy by counts with two `X`s. -/
theorem exists_oneXOp_oneXOp_eq (D : Finset (Fin n)) :
    ∃ H : Gens n →ₗ[ZMod 2] Gens n,
      (∀ j, H ∘ₗ mulVar (ZMod 2) (Equiv.Perm (Fin n)) j =
        mulVar (ZMod 2) (Equiv.Perm (Fin n)) j ∘ₗ H) ∧
      ∀ z, G.oneXOp D (G.oneXOp D z) =
        H (G.countOp (ZMod 2) ∅ 0 z) + G.countOp (ZMod 2) ∅ 0 (H z) := by
  induction D using Finset.cons_induction with
  | empty => exact ⟨0, fun j => by simp, fun z => by simp [oneXOp]⟩
  | cons a D ha ih =>
    obtain ⟨H, hU, hH⟩ := ih
    refine ⟨H + ∑ b ∈ D, G.countOp (ZMod 2) ∅ (Pi.single a 1 + Pi.single b 1), fun j => ?_,
      fun z => ?_⟩
    · refine LinearMap.ext fun z => ?_
      simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply, map_add, map_sum]
      exact congrArg₂ _ (LinearMap.congr_fun (hU j) z) (Finset.sum_congr rfl fun b _ =>
        (LinearMap.congr_fun (G.mulVar_comp_countOp (k := ZMod 2) ∅
          (Pi.single a 1 + Pi.single b 1) j) z).symm)
    · have hab : ∀ b ∈ D,
          G.countOp (ZMod 2) ∅ (Pi.single a 1) (G.countOp (ZMod 2) ∅ (Pi.single b 1) z) +
            G.countOp (ZMod 2) ∅ (Pi.single b 1) (G.countOp (ZMod 2) ∅ (Pi.single a 1) z) =
          G.countOp (ZMod 2) ∅ (Pi.single a 1 + Pi.single b 1) (G.countOp (ZMod 2) ∅ 0 z) +
            G.countOp (ZMod 2) ∅ 0
              (G.countOp (ZMod 2) ∅ (Pi.single a 1 + Pi.single b 1) z) := fun b hb => by
        have h := LinearMap.congr_fun (G.countOp_single_comp_single_add (c := a) (c' := b)
          fun e => ha (e ▸ hb)) z
        simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply] at h
        rw [← sub_eq_zero, ZModModule.sub_eq_add]
        refine Eq.trans ?_ h
        abel
      have haa := LinearMap.congr_fun (G.countOp_single_comp_self a) z
      rw [LinearMap.comp_apply, LinearMap.zero_apply] at haa
      have h := hH z
      simp only [oneXOp, LinearMap.sum_apply, map_sum] at h
      simp only [oneXOp, Finset.sum_cons, LinearMap.add_apply, LinearMap.sum_apply, map_add,
        map_sum, Finset.sum_add_distrib, haa, zero_add, h]
      rw [add_add_add_comm (H _) _ (G.countOp (ZMod 2) ∅ 0 (H z)), ← Finset.sum_add_distrib,
        ← Finset.sum_congr rfl hab, Finset.sum_add_distrib]
      abel

variable {G}

/-- **The map induced by a count with one `X` squares to zero.** -/
theorem comp_self_eq_zero_of_isInduced_oneXOp {D : Finset (Fin n)}
    {F : Module.End (ZMod 2) (G.collapsedHomology m)}
    (hF : IsInduced G m G m (G.oneXOp D) F) : F ∘ₗ F = 0 := by
  obtain ⟨H, hU, hH⟩ := G.exists_oneXOp_oneXOp_eq D
  refine (hF.comp hF).eq_of_homotopic isInduced_zero
    (collapseRel_le_comap H fun t => hU (m t)) fun z => ?_
  rw [LinearMap.zero_apply, sub_zero, LinearMap.comp_apply, hH, sub_self]
  exact zero_mem _

end Diagram

end Grid
