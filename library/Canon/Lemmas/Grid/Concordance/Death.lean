/-
Cluster families after a death.
-/
import Canon.Lemmas.Grid.Concordance.Birth

/-!
# Deaths

A small unknot above and to the right of an `X`, with its `O`s on the rising diagonal and in
the cluster of the component of that `X`, disappears and lowers the level of a cluster family by
one.  The map is a projection of `Grid.Diagram.BlockOne.exists_insertProj`, the derivative of the
differential by the variable of the remaining new column, and a second projection.

## Main results

* `Grid.Diagram.exists_variableDerivative`: the derivative of the differential by a variable,
  for a placement with the `X` of that column in the square of its `O`.
* `Grid.Diagram.exists_familyMap_splitUnknot_true`: the death.
-/

open MonomialGenerators

namespace Grid

variable {n l : ℕ}

/-- A transversal without the added component is a transversal of the other components. -/
theorem isTransversal_map_succAbove_iff {cl : Fin (l + 1) → ℕ} (u : Fin (l + 1)) {a : Fin l}
    (h : cl (u.succAbove a) = cl u) (S : Finset (Fin l)) :
    IsTransversal cl (S.map u.succAboveEmb) ↔ IsTransversal (fun t => cl (u.succAbove t)) S := by
  have key : ∀ k, (∃! t, t ∈ S.map u.succAboveEmb ∧ cl t = k) ↔
      ∃! t, t ∈ S ∧ cl (u.succAbove t) = k := by
    intro k
    constructor
    · rintro ⟨t, ⟨ht, ht'⟩, htu⟩
      obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 ht
      exact ⟨s, ⟨hs, ht'⟩, fun s' hs' => Fin.succAbove_right_injective
        (htu _ ⟨Finset.mem_map_of_mem _ hs'.1, hs'.2⟩)⟩
    · rintro ⟨s, ⟨hs, hs'⟩, hsu⟩
      refine ⟨u.succAbove s, ⟨Finset.mem_map_of_mem _ hs, hs'⟩, fun t ht => ?_⟩
      obtain ⟨s', hs'', rfl⟩ := Finset.mem_map.1 ht.1
      exact congrArg u.succAbove (hsu s' ⟨hs'', ht.2⟩)
  constructor
  · exact fun hT i => (key _).1 (hT _)
  · intro hT i
    induction i using Fin.succAboveCases u with
    | x => rw [← h]; exact (key _).2 (hT a)
    | p i => exact (key _).2 (hT i)

namespace Diagram

/-- A count of all empty rectangles has no constant coefficient at the top state. -/
theorem rectOp_apply_topState (H : Diagram n) {k : Type*} [CommRing k] (S : EmptyRectB n → ℤˣ)
    (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    H.rectOp k S ∅ z (H.topState, 0) = 0 := by
  refine H.weightedChainOp_apply_zero_of_forall _ _ _ _ z fun r _ ht he => ?_
  exfalso
  obtain ⟨i, hi⟩ :=
    Finset.nonempty_iff_ne_empty.2 (H.rectContent_ne_empty_of_tgt_eq_topState r ht)
  have h := congrFun he i
  rw [chainExponent, (Finset.mem_filter.1 hi).2] at h
  simp at h

/-- The derivative by the variable of the column `p`, over the field with two elements. -/
noncomputable def derivVar (p : Fin n) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun g =>
    Finsupp.single (g.1, g.2 - Pi.single p 1) (g.2 p : ZMod 2)

/-- The derivative on a generator. -/
theorem derivVar_single (p : Fin n) (x : Equiv.Perm (Fin n)) (m : Fin n → ℕ) :
    derivVar p (Finsupp.single (x, m) 1) =
      Finsupp.single (x, m - Pi.single p 1) (m p : ZMod 2) := by
  rw [derivVar, Finsupp.linearCombination_single, one_smul]

/-- Twice anything is zero. -/
theorem single_add_self (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (t : ZMod 2) :
    Finsupp.single g t + Finsupp.single g t = 0 := by
  rw [← Finsupp.single_add, CharTwo.add_self_eq_zero, Finsupp.single_zero]

/-- The rule of the product for the derivative. -/
theorem derivVar_mulVar (p i : Fin n) (z : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) :
    derivVar p (mulVar (ZMod 2) _ i z) =
      mulVar (ZMod 2) _ i (derivVar p z) + if i = p then z else 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    split_ifs <;> abel
  | single g t =>
    obtain ⟨x, m⟩ := g
    rw [mulVar_single, single_eq_smul_single_one, map_smul, derivVar_single,
      single_eq_smul_single_one (x, m), map_smul (derivVar p), derivVar_single,
      Finsupp.smul_single, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, mul_one, mulVar_single]
    dsimp only
    rw [Pi.add_apply]
    rcases eq_or_ne i p with rfl | hi
    · have hexp : m + Pi.single i 1 - Pi.single i 1 = m := funext fun a => by simp
      rw [if_pos rfl, Pi.single_eq_same, hexp]
      rcases Nat.eq_zero_or_pos (m i) with hm | hm
      · simp [hm]
      · have hexp' : m - Pi.single i 1 + Pi.single i 1 = m := funext fun a => by
          rcases eq_or_ne a i with rfl | ha
          · simp
            omega
          · simp [ha]
        rw [hexp', ← Finsupp.single_add]
        congr 1
        push_cast
        ring
    · have hexp : m + Pi.single i 1 - Pi.single p 1 = m - Pi.single p 1 + Pi.single i 1 :=
        funext fun a => by
          rcases eq_or_ne a p with rfl | ha
          · simp [hi.symm]
          · simp [ha]
      rw [if_neg hi, add_zero, Pi.single_eq_of_ne hi.symm, add_zero, hexp]

/-- The count of the rectangles through the `O` of the column `p`, its variable not recorded, is
the anticommutator of the differential and the derivative by that variable. -/
theorem weightedChainOp_eq_derivVar (H : Diagram n) (p : Fin n) :
    H.weightedChainOp (ZMod 2) ∅ (fun _ => (1 : ZMod 2)) (fun r => r.chain (p, H.O p) = 1)
        (fun r => Function.update r.chain (p, H.O p) 0) =
      derivVar p ∘ₗ H.rectOp (ZMod 2) (fun _ => 1) ∅ +
        H.rectOp (ZMod 2) (fun _ => 1) ∅ ∘ₗ derivVar p := by
  refine lhom_ext_single_one fun x m => ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, derivVar_single,
    rectOp_empty_single, rectOp_empty_single, map_sum, ← Finset.sum_add_distrib,
    weightedChainOp_single]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : ((((1 : ℤˣ) : ℤ) : ZMod 2)) = 1 := by simp
  rw [h1, one_mul, mul_one, derivVar_single, chainTermOn,
    if_pos fun i hi => absurd hi (Finset.notMem_empty i), one_smul]
  set E := H.chainExponent r.rect.chain with hE
  have hEp : (E p : ℤ) = r.rect.chain (p, H.O p) := H.coe_chainExponent_chain r.rect p
  by_cases hc : r.rect.chain (p, H.O p) = 1
  · have hE1 : E p = 1 := by omega
    have hup : H.chainExponent (Function.update r.rect.chain (p, H.O p) 0) =
        E - Pi.single p 1 := funext fun i => by
      rcases eq_or_ne i p with rfl | hi
      · simp [chainExponent, hE1]
      · rw [chainExponent, Function.update_of_ne fun h => hi (congrArg Prod.fst h),
          Pi.sub_apply, Pi.single_eq_of_ne hi, Nat.sub_zero]
        rfl
    have hexp : m + E - Pi.single p 1 = m + (E - Pi.single p 1) := funext fun i => by
      rcases eq_or_ne i p with rfl | hi
      · simp [hE1]
      · simp [hi]
    rw [if_pos hc, hup, hexp, Pi.add_apply, hE1, Nat.cast_add, Nat.cast_one]
    rcases Nat.eq_zero_or_pos (m p) with hm | hm
    · simp [hm]
    · have hexp' : m - Pi.single p 1 + E = m + (E - Pi.single p 1) := funext fun i => by
        rcases eq_or_ne i p with rfl | hi
        · simp [hE1]
          omega
        · simp [hi]
      rw [hexp', ← Finsupp.single_add, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  · have hE0 : E p = 0 := by
      rcases r.rect.chain_eq_zero_or_eq_one (p, H.O p) with h | h <;> omega
    rw [if_neg hc, Pi.add_apply, hE0, add_zero]
    rcases Nat.eq_zero_or_pos (m p) with hm | hm
    · simp [hm]
    · have hexp : m + E - Pi.single p 1 = m - Pi.single p 1 + E := funext fun i => by
        rcases eq_or_ne i p with rfl | hi
        · simp [hE0]
        · simp [hi]
      rw [hexp, single_add_self]

/-- The derivative of the differential by the variable of a column `p`, for a placement of the
`X`s with that of `p` in the square of its `O`: it raises the Maslov grading by one, keeps the
level, commutes with the differential, and is the anticommutator of the differential and the
derivative by the variable. -/
theorem exists_variableDerivative (H : Diagram n) (p : Fin n) {σ : Equiv.Perm (Fin n)}
    (hσ : σ p = H.O p) :
    ∃ Φ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
        ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2),
      (∀ z, H.rectOp (ZMod 2) (fun _ => 1) ∅ (Φ z) = Φ (H.rectOp (ZMod 2) (fun _ => 1) ∅ z)) ∧
      (∀ i z, Φ (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ i (Φ z)) ∧
      ShiftsPlacement (placementDegree H.O σ) (placementDegree H.O σ) Φ 1 0 ∧
      ∀ z, Φ z = derivVar p (H.rectOp (ZMod 2) (fun _ => 1) ∅ z) +
        H.rectOp (ZMod 2) (fun _ => 1) ∅ (derivVar p z) := by
  have hid := H.weightedChainOp_eq_derivVar p
  have hdd : ∀ z, H.rectOp (ZMod 2) (fun _ => 1) ∅ (H.rectOp (ZMod 2) (fun _ => 1) ∅ z) = 0 :=
    fun z => by
      rw [← LinearMap.comp_apply,
        H.rectOp_comp_rectOp_of_isSignFunction (k := ZMod 2) (Or.inl (by decide)),
        LinearMap.zero_apply]
  refine ⟨H.weightedChainOp (ZMod 2) ∅ (fun _ => (1 : ZMod 2))
      (fun r => r.chain (p, H.O p) = 1) (fun r => Function.update r.chain (p, H.O p) 0),
    fun z => ?_,
    fun i z => by
      rw [← LinearMap.comp_apply, ← H.mulVar_comp_weightedChainOp, LinearMap.comp_apply],
    ?_,
    fun z => by rw [hid, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]⟩
  · rw [hid, LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.comp_apply,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hdd, hdd, map_zero,
      add_zero, zero_add]
  · have h01 : ∀ (r : RectB n) x, 0 ≤ r.chain x := fun r x => by
      rcases r.chain_eq_zero_or_eq_one x with h | h <;> simp [h]
    refine (H.weightedChainOp_shiftsPlacement _ _ _ σ 1 1 (fun r _ i => ?_) (fun r hr => ?_)
      fun r hr => ?_).mono (by norm_num) (by norm_num)
    · by_cases h : (i, H.O i) = (p, H.O p)
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h]
        exact h01 r _
    · rw [eq_sub_iff_add_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
        ← Finset.add_sum_erase _ (fun i => r.chain (i, H.O i)) (Finset.mem_univ p),
        Function.update_self, zero_add, add_comm, hr]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      exact Function.update_of_ne (fun h => (Finset.mem_erase.1 hi).1 (congrArg Prod.fst h)) _ _
    · calc (1 : ℤ) = r.chain (p, σ p) := by rw [hσ, hr]
        _ ≤ ∑ i, r.chain (i, σ i) :=
          Finset.single_le_sum (fun i _ => h01 r (i, σ i)) (Finset.mem_univ p)

/-- A linear map that carries every variable to a variable keeps the vanishing of all constant
coefficients. -/
theorem apply_zero_of_mulVar {N : ℕ}
    (f : ((Equiv.Perm (Fin N) × (Fin N → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2))
    (hf : ∀ i, ∃ i', ∀ z, f (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ i' (f z))
    {z : (Equiv.Perm (Fin N) × (Fin N → ℕ)) →₀ ZMod 2} (hz : ∀ y, z (y, 0) = 0)
    (y : Equiv.Perm (Fin n)) : f z (y, 0) = 0 := by
  rw [← Finsupp.sum_single z, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun g hg => ?_
  obtain ⟨x, m⟩ := g
  obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
    by_contra h
    push Not at h
    obtain rfl : m = 0 := funext h
    exact Finsupp.mem_support_iff.1 hg (hz x)
  obtain ⟨i', hi'⟩ := hf i
  have hm : m = (m - Pi.single i 1) + Pi.single i 1 := funext fun a => by
    rcases eq_or_ne a i with rfl | ha
    · simp
      omega
    · simp [ha]
  rw [show (Finsupp.single (x, m) (z (x, m)) : (Equiv.Perm (Fin N) × (Fin N → ℕ)) →₀ ZMod 2) =
    mulVar (ZMod 2) _ i (Finsupp.single (x, m - Pi.single i 1) (z (x, m))) by
      rw [mulVar_single, ← hm], hi']
  exact mulVar_apply_of_eq_zero _ _ _ rfl

/-- **The map of a death**, with the functional that gives its coefficient at the top state. -/
theorem exists_deathMap (G : Diagram n) (c : Fin n) :
    ∃ π τ : ((Equiv.Perm (Fin (n + 2)) × (Fin (n + 2) → ℕ)) →₀ ZMod 2) →ₗ[ZMod 2]
        ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ZMod 2),
      (∀ z, G.rectOp (ZMod 2) (fun _ => 1) ∅ (π z) =
        π ((G.splitUnknot c.succ (G.X c).succ true).rectOp (ZMod 2) (fun _ => 1) ∅ z)) ∧
      (∀ i z, π (mulVar (ZMod 2) _ (c.succ.succ.succAbove (c.succ.succAbove i)) z) =
        mulVar (ZMod 2) _ i (π z)) ∧
      (∀ q, q = c.succ.castSucc ∨ q = c.succ.succ → ∀ z,
        π (mulVar (ZMod 2) _ q z) = mulVar (ZMod 2) _ (G.O.symm (G.X c)) (π z)) ∧
      ShiftsPlacement
        (placementDegree (G.splitUnknot c.succ (G.X c).succ true).O
          (G.splitUnknot c.succ (G.X c).succ true).X) (placementDegree G.O G.X) π 1 (-1) ∧
      (∀ z, π z (G.topState, 0) =
        τ ((G.splitUnknot c.succ (G.X c).succ true).rectOp (ZMod 2) (fun _ => 1) ∅ z)
          (G.topState, 0)) ∧
      (∀ i z, τ (mulVar (ZMod 2) _ (c.succ.succ.succAbove (c.succ.succAbove i)) z)
        (G.topState, 0) = 0) ∧
      ∀ q, q = c.succ.castSucc ∨ q = c.succ.succ → ∀ z,
        (∀ y, (G.splitUnknot c.succ (G.X c).succ true).rectOp (ZMod 2) (fun _ => 1) ∅ z (y, 0) =
          0) →
        τ (mulVar (ZMod 2) _ q z) (G.topState, 0) =
          z ((G.splitUnknot c.succ (G.X c).succ true).topState, 0) := by
  obtain ⟨G₁, hO₁, hB₁⟩ := G.exists_blockOne c
  have hB₂ : (G.splitUnknot c.succ (G.X c).succ true).BlockOne c.succ.succ c.succ
      (G.X c).succ := by
    refine ⟨?_, ?_, Or.inl ⟨rfl, ?_⟩⟩
    · rw [← Fin.succAbove_succ_self c.succ]
      simp only [splitUnknot]
      rw [insertPoint_apply_succAbove, insertPoint_apply_self]
      exact Fin.succAbove_castSucc_self _
    · simp [splitUnknot]
    · simp [splitUnknot]
  have hO₂ : (G.splitUnknot c.succ (G.X c).succ true).O =
      insertPoint c.succ.succ (G.X c).succ.succ G₁.O := by
    rw [hO₁]
    rfl
  have hO₁p : G₁.O c.succ = (G.X c).succ := by rw [hO₁, insertPoint_apply_self]
  obtain ⟨g, hgd, hgV, hgp, hgs, hgt⟩ := hB₂.exists_insertProj hO₂
    (X := insertPoint c.succ (G.X c).succ G.X) (insertPoint_apply_self _ _ _)
    (t := (G.X c).succ.castSucc) (Or.inl rfl)
  obtain ⟨f, hfd, hfV, hfp, hfs, hft⟩ := hB₁.exists_insertProj hO₁ (X := G.X) rfl
    (t := (G.X c).succ) (Or.inr rfl)
  obtain ⟨Φ, hΦd, hΦV, hΦs, hΦ⟩ := G₁.exists_variableDerivative c.succ
    (σ := insertPoint c.succ (G.X c).succ G.X) ((insertPoint_apply_self _ _ _).trans hO₁p.symm)
  rw [G₁.O.symm_apply_eq.2 hO₁p.symm] at hgp
  have hgq : ∀ q, q = c.succ.castSucc ∨ q = c.succ.succ → ∀ z,
      g (mulVar (ZMod 2) _ q z) = mulVar (ZMod 2) _ c.succ (g z) := by
    rintro q (rfl | rfl) z
    · rw [← Fin.succAbove_succ_self c.succ, hgV]
    · rw [hgp]
  have hgany : ∀ i, ∃ i', ∀ z, g (mulVar (ZMod 2) _ i z) = mulVar (ZMod 2) _ i' (g z) := fun i => by
    rcases Fin.eq_self_or_eq_succAbove c.succ.succ i with rfl | ⟨i, rfl⟩
    · exact ⟨_, hgp⟩
    · exact ⟨i, hgV i⟩
  have hftop : ∀ i z, f (mulVar (ZMod 2) _ i z) (G.topState, 0) = 0 := fun i z => by
    induction i using Fin.succAboveCases c.succ with
    | x => rw [hfp]; exact mulVar_apply_of_eq_zero _ _ _ rfl
    | p i => rw [hfV]; exact mulVar_apply_of_eq_zero _ _ _ rfl
  refine ⟨f ∘ₗ Φ ∘ₗ g, f ∘ₗ derivVar c.succ ∘ₗ g, fun z => ?_, fun i z => ?_, fun q hq z => ?_,
    ?_, fun z => ?_, fun i z => ?_, fun q hq z hz => ?_⟩
  · simp only [LinearMap.comp_apply, hfd, hΦd, hgd]
  · simp only [LinearMap.comp_apply, hgV, hΦV, hfV]
  · simp only [LinearMap.comp_apply, hgq q hq, hΦV, hfp]
  · exact (hfs.comp (hΦs.comp hgs)).mono (by norm_num)
      (by rw [if_pos rfl, if_neg Fin.castSucc_lt_succ.ne]; norm_num)
  · simp only [LinearMap.comp_apply, hΦ, map_add, Finsupp.add_apply, ← hfd, hgd,
      rectOp_apply_topState, add_zero]
  · simp only [LinearMap.comp_apply, hgV, derivVar_mulVar, if_neg (Fin.succAbove_ne c.succ i),
      add_zero, hftop]
  · simp only [LinearMap.comp_apply, hgq q hq, derivVar_mulVar, if_true, map_add,
      Finsupp.add_apply, hftop, zero_add]
    rw [hft _ fun y => ?_, hgt z hz]
    rw [hgd]
    exact apply_zero_of_mulVar g hgany hz y

/-- **A death.**  A small unknot above and to the right of the `X` of the column `c`, with the
`O`s on the rising diagonal, in the cluster of the component of that column, disappears: a map of
families that lowers the level by one. -/
theorem exists_familyMap_splitUnknot_true (G : Diagram n) {m : Fin l → Fin n}
    {c : Fin n} {m' : Fin (l + 1) → Fin (n + 2)} {cl' : Fin (l + 1) → ℕ}
    (u : Fin (l + 1)) (a : Fin l)
    (hm : ∀ t, m' (u.succAbove t) = c.succ.succ.succAbove (c.succ.succAbove (m t)))
    (hu : m' u = c.succ.castSucc ∨ m' u = c.succ.succ) (ha : m a = G.O.symm (G.X c))
    (hcl : cl' (u.succAbove a) = cl' u) :
    ∃ Φ, IsFamilyMap (G.splitUnknot c.succ (G.X c).succ true) G m' m cl'
      (fun t => cl' (u.succAbove t)) (-1) Φ := by
  classical
  obtain ⟨π, τ, hπd, hπV, hπq, hsh, hπτ, hτV, hτq⟩ := G.exists_deathMap c
  set G₂ := G.splitUnknot c.succ (G.X c).succ true with hG₂
  set F := conjMonomial π with hF
  set s := u.succAboveEmb
  let lift : Fin (l + 1) → Fin n := fun t => Fin.insertNth (α := fun _ => Fin n) u (m a) m t
  have hls : ∀ t, lift (u.succAbove t) = m t := fun t => Fin.insertNth_apply_succAbove ..
  have hlu : lift u = m a := Fin.insertNth_apply_same ..
  have hFd : ∀ z, G.differential (ZMod 2) (fun _ => 1) (F z) =
      F (G₂.differential (ZMod 2) (fun _ => 1) z) := differential_conjMonomial hπd
  have hFV : ∀ t z, F ((MvPolynomial.X (m' t) : MvPolynomial (Fin (n + 2)) (ZMod 2)) • z) =
      (MvPolynomial.X (lift t) : MvPolynomial (Fin n) (ZMod 2)) • F z := fun t => by
    induction t using Fin.succAboveCases u with
    | x =>
      rw [hlu, ha]
      exact conjMonomial_X_smul (hπq _ hu)
    | p t => exact conjMonomial_X_smul fun z => by rw [hm, hπV, hls]
  have hnot : ∀ S : Finset (Fin l), u ∉ S.map s := fun S => by simp [s, Fin.succAbove_ne]
  let K : (Finset (Fin (l + 1)) → Equiv.Perm (Fin (n + 2)) →₀ MvPolynomial (Fin (n + 2)) (ZMod 2)) →
      Finset (Fin (l + 1)) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2) :=
    fun v U => contract u (fun S => F (v S)) U + contract (s a) (fun S => F (v S)) U
  refine ⟨fun v S => K v (S.map s), ⟨fun v v' => ?_, fun v v₀ S => ?_, fun v L hl S => ?_,
    fun v e hd S => ?_, fun v L hv S => ?_⟩⟩
  · funext S
    simp only [K, contract, Pi.add_apply]
    split_ifs
    all_goals simp only [map_add, add_zero, zero_add]
    all_goals abel
  · show G.familyDiff m (fun R => K v (R.map s)) (fun R => K v₀ (R.map s)) S =
      K (G₂.familyDiff m' v v₀) (S.map s)
    have hK : ∀ w, K w = contract u (fun T => F (w T)) + contract (s a) (fun T => F (w T)) :=
      fun _ => rfl
    rw [show m = lift ∘ s from funext fun t => (hls t).symm, ← familyDiff_map, hK v, hK v₀,
      familyDiff_add, Pi.add_apply, familyDiff_contract, familyDiff_contract, hK, Pi.add_apply,
      show (fun T => F (G₂.familyDiff m' v v₀ T)) =
        G.familyDiff lift (fun T => F (v T)) (fun T => F (v₀ T)) from
        funext fun T => map_familyDiff F hFV (fun z => (hFd z).symm) v v₀ T,
      hlu, show lift (s a) = m a from hls a]
    linear_combination (norm := abel)
      chain_add_self ((MvPolynomial.X (m a) : MvPolynomial (Fin n) (ZMod 2)) • F (v (S.map s))) +
      chain_add_self (F (v₀ (S.map s)))
  · have hmem : ∀ T : Finset (Fin (l + 1)), T.card = S.card + 1 →
        F (v T) ∈ G.totalLevel (L + -1 - S.card) := fun T hT => by
      refine conjMonomial_mem_totalLevel hsh ?_ (hl T)
      rw [hG₂, G.card_component_splitUnknot, hT]
      push_cast
      linarith
    refine add_mem ?_ ?_ <;> unfold contract <;> split_ifs with h1
    all_goals first
      | exact zero_mem _
      | exact hmem _ (by rw [Finset.card_insert_of_notMem h1, Finset.card_map])
  · have hmem : ∀ T : Finset (Fin (l + 1)), T.card = S.card + 1 →
        F (v T) ∈ G.maslovPiece (ZMod 2)
          ((numClusters (fun t => cl' (u.succAbove t)) : ℤ) + e - S.card) := fun T hT => by
      refine conjMonomial_mem_maslovPiece hsh ?_ (hd T)
      rw [show numClusters (fun t => cl' (u.succAbove t)) = numClusters cl' from
        numClusters_comp_succAbove u ⟨a, hcl⟩, hT]
      push_cast
      ring
    refine add_mem ?_ ?_ <;> unfold contract <;> split_ifs with h1
    all_goals first
      | exact zero_mem _
      | exact hmem _ (by rw [Finset.card_insert_of_notMem h1, Finset.card_map])
  · obtain ⟨w, hw⟩ : ∃ w, ∀ T, monomialEquiv (n + 2) (ZMod 2) (w T) = v T :=
      ⟨fun T => (monomialEquiv _ _).symm (v T), fun T => LinearEquiv.apply_symm_apply _ _⟩
    have hwd : ∀ T, G₂.rectOp (ZMod 2) (fun _ => 1) ∅ (w T) =
        ∑ t ∈ T, mulVar (ZMod 2) _ (m' t) (w (T.erase t)) := fun T => by
      apply (monomialEquiv (n + 2) (ZMod 2)).injective
      simp only [monomialEquiv_rectOp, map_sum, monomialEquiv_mulVar, hw, hv.differential]
    have hπtop : ∀ T, G.topCoeff (F (v T)) =
        if u ∈ T then w (T.erase u) (G₂.topState, 0) else 0 := fun T => by
      rw [hF, ← hw, conjMonomial_monomialEquiv, topCoeff_monomialEquiv, hπτ, hwd, map_sum,
        Finsupp.finsetSum_apply,
        ← Finset.sum_ite_eq' T u fun t => w (T.erase t) (G₂.topState, 0)]
      refine Finset.sum_congr rfl fun t _ => ?_
      induction t using Fin.succAboveCases u with
      | x =>
        rw [if_pos rfl]
        refine hτq _ hu _ fun y => ?_
        rw [hwd, Finsupp.finsetSum_apply]
        exact Finset.sum_eq_zero fun t _ => mulVar_apply_of_eq_zero _ _ _ rfl
      | p t => rw [if_neg (Fin.succAbove_ne u t), hm, hτV]
    have hval : G.topCoeff (K v (S.map s)) = G₂.topCoeff (v (S.map s)) := by
      rw [map_add, contract, contract, if_neg (hnot S), hπtop,
        if_pos (Finset.mem_insert_self _ _), Finset.erase_insert (hnot S), ← hw (S.map s),
        topCoeff_monomialEquiv]
      split_ifs with h1
      · rw [map_zero, add_zero]
      · rw [hπtop, if_neg, add_zero]
        simp [s, Fin.succAbove_ne, (Fin.succAbove_ne u a).symm]
    show (_ → G.topCoeff (K v (S.map s)) = 1) ∧ (_ → G.topCoeff (K v (S.map s)) = 0)
    rw [hval, ← isTransversal_map_succAbove_iff u hcl]
    exact hv.topCoeff_eq _

end Diagram

end Grid
