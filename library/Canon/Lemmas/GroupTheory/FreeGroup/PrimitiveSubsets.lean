/-
An element that replaces any letter in a basis.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.CyclicSpelling
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Perm.Basic

/-!
# Elements that replace any letter in a basis

Let an element of a free group of finite rank have exponent sum one in each letter and, put in the
place of any letter, leave a basis up to conjugation.  An automorphism that keeps the classes of
the letters makes it conjugate to a product of all letters, each once (Gordon).  In a shortest
spelling a letter that occurs most often is cut off with one other vertex, so the element lies in
a free factor of smaller rank, where induction applies.

## Main results

* `FreeGroup.exists_keepsClasses_isConj_prod_of`: the product.
-/

namespace FreeGroup

universe u

variable {α : Type u}

/-- An automorphism of a free factor of corank one extends, the last letter being conjugated. -/
theorem exists_extend [DecidableEq α] {l : α}
    (τ : FreeGroup {i // i ≠ l} ≃* FreeGroup {i // i ≠ l}) (g : FreeGroup {i // i ≠ l}) :
    ∃ s : FreeGroup α ≃* FreeGroup α,
      (∀ y, s (FreeGroup.map Subtype.val y) = FreeGroup.map Subtype.val (τ y)) ∧
        s (of l) = FreeGroup.map Subtype.val g * of l * (FreeGroup.map Subtype.val g)⁻¹ := by
  let ι : FreeGroup {i // i ≠ l} →* FreeGroup α := FreeGroup.map Subtype.val
  let ext (t : FreeGroup {i // i ≠ l} ≃* FreeGroup {i // i ≠ l}) (c : FreeGroup {i // i ≠ l}) :
      FreeGroup α →* FreeGroup α :=
    lift fun i => if h : i = l then ι c * of l * (ι c)⁻¹ else ι (t (of ⟨i, h⟩))
  have hι : ∀ t c y, ext t c (ι y) = ι (t y) := fun t c y =>
    DFunLike.congr_fun (ext_hom ((ext t c).comp ι) (ι.comp t.toMonoidHom) fun i => by
      simp [ext, ι, i.2]) y
  have hl : ∀ t c, ext t c (of l) = ι c * of l * (ι c)⁻¹ := fun t c => by simp [ext]
  have hinv : ∀ t c c', t c' * c = 1 → ∀ x, ext t c (ext t.symm c' x) = x := by
    intro t c c' hcc x
    refine DFunLike.congr_fun (ext_hom ((ext t c).comp (ext t.symm c')) (MonoidHom.id _)
      fun i => ?_) x
    show ext t c (ext t.symm c' (of i)) = of i
    by_cases hi : i = l
    · subst hi
      rw [hl, _root_.map_mul, _root_.map_mul, _root_.map_inv, hι, hl,
        eq_inv_of_mul_eq_one_left hcc, _root_.map_inv]
      group
    · simp only [ext, lift_apply_of, hi, ↓reduceDIte]
      rw [show lift (fun i => if h : i = l then ι c * of l * (ι c)⁻¹ else ι (t (of ⟨i, h⟩)))
        (ι (t.symm (of ⟨i, hi⟩))) = ι (t (t.symm (of ⟨i, hi⟩))) from hι t c _,
        t.apply_symm_apply]
      simp [ι]
  let s : FreeGroup α ≃* FreeGroup α :=
    { toFun := ext τ g
      invFun := ext τ.symm (τ.symm g)⁻¹
      left_inv := fun x => by
        simpa using hinv τ.symm (τ.symm g)⁻¹ g (mul_inv_cancel _) x
      right_inv := hinv τ g (τ.symm g)⁻¹ (by simp)
      map_mul' := _root_.map_mul _ }
  exact ⟨s, hι τ g, hl τ g⟩

/-- An automorphism that moves the last letter to a conjugate induces one of the free factor. -/
theorem exists_restrict [DecidableEq α] {l : α} (e : FreeGroup α ≃* FreeGroup α)
    (he : IsConj (e (of l)) (of l)) (π : FreeGroup α →* FreeGroup {i // i ≠ l})
    (hπl : π (of l) = 1) (hπ : ∀ i : {i // i ≠ l}, π (of i.1) = of i) :
    ∃ e' : FreeGroup {i // i ≠ l} ≃* FreeGroup {i // i ≠ l},
      ∀ i : {i // i ≠ l}, e' (of i) = π (e (of i.1)) := by
  let ι : FreeGroup {i // i ≠ l} →* FreeGroup α := FreeGroup.map Subtype.val
  have hπι : ∀ y, π (ι y) = y := fun y =>
    DFunLike.congr_fun (ext_hom (π.comp ι) (MonoidHom.id _) fun i => by simp [ι, hπ]) y
  have key : ∀ f : FreeGroup α ≃* FreeGroup α, IsConj (f (of l)) (of l) →
      ∀ x, π (f (ι (π x))) = π (f x) := fun f hf x =>
    DFunLike.congr_fun (ext_hom ((π.comp f.toMonoidHom).comp (ι.comp π))
      (π.comp f.toMonoidHom) fun i => by
      by_cases hi : i = l
      · subst hi
        obtain ⟨c, hc⟩ := isConj_iff.1 hf.symm
        simp [hπl, ← hc]
      · simp [hπ ⟨i, hi⟩, ι]) x
  have he' : IsConj (e.symm (of l)) (of l) := by
    simpa using (e.symm.toMonoidHom.map_isConj he).symm
  refine ⟨MulEquiv.mk ⟨fun y => π (e (ι y)), fun y => π (e.symm (ι y)), fun y => ?_, fun y => ?_⟩
    (fun y z => by simp), fun i => by simp [ι]⟩
  · show π (e.symm (ι (π (e (ι y))))) = y
    rw [key e.symm he', e.symm_apply_apply, hπι]
  · show π (e (ι (π (e.symm (ι y))))) = y
    rw [key e he, e.apply_symm_apply, hπι]

variable [DecidableEq α] [Fintype α]

omit [Fintype α] in
/-- The element in a free factor of corank one, off a cut of a spelling. -/
private theorem exists_of_cut {w : FreeGroup α} {n : ℕ} {x : ℕ → α × Bool}
    (h : CyclicSpelling w n x) (hsum : ∀ i, exponentSum i w = Multiplicative.ofAdd 1)
    (hbasis : ∀ l, ∃ e : FreeGroup α ≃* FreeGroup α,
      ∀ i, IsConj (e (of i)) (if i = l then w else of i))
    (ih : ∀ (l : α) (v : FreeGroup {i // i ≠ l}),
      (∀ i, exponentSum i v = Multiplicative.ofAdd 1) →
      (∀ j, ∃ e : FreeGroup {i // i ≠ l} ≃* FreeGroup {i // i ≠ l},
        ∀ i, IsConj (e (of i)) (if i = j then v else of i)) →
      ∃ σ, ∃ P : List {i // i ≠ l}, KeepsClasses σ ∧ P.Nodup ∧ (∀ i, i ∈ P) ∧
        IsConj (σ v) (P.map of).prod)
    {V : Set (α × Bool)} {lp z : α × Bool} (hzl : z.1 ≠ lp.1)
    (hlp : lp ∉ V) (hlm : (lp.1, !lp.2) ∈ V) (hzV : z ∈ V) (hz'V : (z.1, !z.2) ∉ V)
    (hstep : ∀ j, x j ∈ V ↔ ((x (j + 1)).1, !(x (j + 1)).2) ∈ V)
    (hpair : ∀ i t, i ≠ lp.1 → i ≠ z.1 → ((i, t) ∈ V ↔ (i, !t) ∈ V)) :
    ∃ σ, ∃ P : List α, KeepsClasses σ ∧ P.Nodup ∧ (∀ i, i ∈ P) ∧
      IsConj (σ w) (P.map of).prod := by
  classical
  set l := lp.1 with hl
  set q := z.1 with hq
  let xi : ℕ → α × Bool := fun j => ((x j).1, !(x j).2)
  -- the factor
  let f : α × Bool → ℤ := fun v => if v ∉ V ∧ v.1 ≠ l then signOf lp else 0
  have hf : ∀ t, f (l, t) = 0 := fun t => if_neg fun h => h.2 rfl
  let ρ := twist l f hf
  let q' : ℕ → FreeGroup α := fun j => of l ^ (if xi j ∉ V then signOf lp else 0)
  let E : ℕ → FreeGroup α := fun j => if (x j).1 = l then 1 else mk [x j]
  have hρw : IsConj (ρ w) ((List.range n).map E).prod := by
    refine (ρ.toMonoidHom.map_isConj h.isConj).trans ?_
    show IsConj (ρ _) _
    rw [map_list_prod, List.map_map]
    refine exists_conj_prod_of_telescope n _ E q' ?_ fun j _ => ?_
    · have hxi : xi n = xi 0 := by simp [xi, h.periodic.eq]
      simp only [q', hxi]
    · have hnext : q' (j + 1) = of l ^ (if x j ∉ V then signOf lp else 0) := by
        simp only [q', xi]
        rw [if_congr (not_congr (hstep j).symm) rfl rfl]
      rw [hnext, Function.comp_apply]
      show ρ (mk [x j]) = _
      by_cases hj : (x j).1 = l
      · have hfx : f (x j) = 0 := by
          rw [show x j = (l, (x j).2) from Prod.ext hj rfl]; exact hf _
        have hfxi : f ((x j).1, !(x j).2) = 0 := by rw [hj]; exact hf _
        rw [show E j = 1 from if_pos hj, twist_mk, hfx, hfxi]
        rcases eq_or_eq_not (z := lp) hj with e | e
        · have hxi : xi j ∈ V := by simpa [xi, e] using hlm
          rw [show q' j = 1 by simp [q', hxi], if_pos (e ▸ hlp), e, mk_eq_of_zpow, ← hl]
          group
        · have hxi : xi j ∉ V := by simpa [xi, e] using hlp
          rw [show q' j = of l ^ signOf lp by simp [q', hxi], if_neg (not_not.2 (e ▸ hlm)), e,
            mk_eq_of_zpow, signOf_not, ← hl]
          group
      · rw [show E j = mk [x j] from if_neg hj, twist_mk]
        simp only [f, q', xi, ne_eq, hj, not_false_eq_true, and_true]
        group
  let π : FreeGroup α →* FreeGroup {i // i ≠ l} :=
    lift fun i => if hi : i = l then 1 else of ⟨i, hi⟩
  let ι : FreeGroup {i // i ≠ l} →* FreeGroup α := FreeGroup.map Subtype.val
  have hπl : π (of l) = 1 := by simp [π]
  have hπ : ∀ i : {i // i ≠ l}, π (of i.1) = of i := fun i => by simp [π, i.2]
  have hπρ : ∀ i : {i // i ≠ l}, π (ρ (of i.1)) = of i := fun i => by
    simp [ρ, twist_of, hπl, hπ]
  set v := π (ρ w) with hv
  have hιv : IsConj (ρ w) (ι v) := by
    have hQ : ι (π ((List.range n).map E).prod) = ((List.range n).map E).prod := by
      rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ => ?_
      simp only [Function.comp_apply, E]
      split_ifs with hj
      · simp
      · rw [mk_eq_of_zpow]
        simp [hπ ⟨_, hj⟩, ι]
    have h1 := (ι.comp π).map_isConj hρw
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hQ] at h1
    exact hρw.trans h1.symm
  have hvsum : ∀ i, exponentSum i v = Multiplicative.ofAdd 1 := fun i => by
    have hιs : ∀ y, exponentSum i y = exponentSum i.1 (ι y) := fun y =>
      DFunLike.congr_fun (ext_hom (exponentSum i) ((exponentSum i.1).comp ι) fun j => by
        simp [exponentSum_of, ι, Subtype.ext_iff]) y
    rw [hιs, ← exponentSum_eq_of_isConj hιv, exponentSum_twist hf i.2, hsum]
  obtain ⟨σ', P', hσ', hP', hall', hvP⟩ := ih l v hvsum fun j => by
    obtain ⟨e, he⟩ := hbasis j.1
    have hel : IsConj ((e.trans ρ) (of l)) (of l) := by
      have := ρ.toMonoidHom.map_isConj (he l)
      rw [if_neg (Ne.symm j.2)] at this
      exact this.trans (by rw [show ρ.toMonoidHom (of l) = of l from twist_of_self hf])
    obtain ⟨e', he'⟩ := exists_restrict (e.trans ρ) hel π hπl hπ
    refine ⟨e', fun i => ?_⟩
    rw [he']
    have hc := π.map_isConj (ρ.toMonoidHom.map_isConj (he i.1))
    refine hc.trans ?_
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      exact IsConj.refl _
    · rw [if_neg fun e => hij (Subtype.ext e), if_neg hij]
      exact (IsConj.refl _).trans (by rw [show ρ.toMonoidHom (of i.1) = ρ (of i.1) from rfl, hπρ])
  -- extended to all letters
  obtain ⟨c, hc⟩ := isConj_iff.1 (hσ' ⟨q, hzl⟩).symm
  obtain ⟨s, hsι, hsl⟩ := exists_extend σ' c
  let h' : α × Bool → ℤ := fun u => if u.1 = q then f u else 0
  have hh' : ∀ t, h' (l, t) = 0 := fun t => if_neg (Ne.symm hzl)
  let μ := (twist l h' hh').symm
  have hμl : μ (of l) = of l := (MulEquiv.symm_apply_eq _).2 (twist_of_self hh').symm
  have hμ : ∀ i : α, i ≠ q → μ (of i) = of i := fun i hi => by
    refine (MulEquiv.symm_apply_eq _).2 ?_
    simp [twist_of, h', hi]
  have hsof : ∀ i : {i // i ≠ l}, s (of i.1) = ι (σ' (of i)) := fun i => by
    rw [← hsι]; simp
  let σ := (ρ.trans s).trans μ
  have hpairf : ∀ i, i ≠ l → i ≠ q → f (i, false) = f (i, true) := fun i hil hiq => by
    simp only [f]
    exact if_congr (and_congr_left' (not_congr (hpair i false hil hiq))) rfl rfl
  have hσ : KeepsClasses σ := fun i => by
    show IsConj (μ (s (ρ (of i)))) (of i)
    by_cases hil : i = l
    · rw [hil, show ρ (of l) = of l from twist_of_self hf, hsl, _root_.map_mul, _root_.map_mul,
        _root_.map_inv, hμl]
      exact isConj_iff.2 ⟨(μ (FreeGroup.map Subtype.val c))⁻¹, by group⟩
    by_cases hiq : i = q
    · rw [hiq]
      have hsq : s (of q) = ι c * of q * (ι c)⁻¹ := by
        rw [hsof ⟨q, hzl⟩, ← hc]
        simp [ι]
      have hρq : ρ (of q) = twist l h' hh' (of q) := by simp [ρ, twist_of, h']
      have : s (ρ (of q)) = ι c * ρ (of q) * (ι c)⁻¹ := by
        simp only [ρ, ι, twist_of, _root_.map_mul, _root_.map_zpow, hsl, hsq, conj_zpow]
        group
      rw [this, _root_.map_mul, _root_.map_mul, _root_.map_inv, hρq, MulEquiv.symm_apply_apply]
      exact isConj_iff.2 ⟨(μ (ι c))⁻¹, by group⟩
    · have h₁ : IsConj (ρ (of i)) (of i) := isConj_twist_of hf (hpairf i hil hiq)
      refine (μ.toMonoidHom.map_isConj (s.toMonoidHom.map_isConj h₁)).trans ?_
      show IsConj (μ (s (of i))) (of i)
      rw [hsof ⟨i, hil⟩]
      refine (μ.toMonoidHom.map_isConj (ι.map_isConj (hσ' ⟨i, hil⟩))).trans ?_
      show IsConj (μ (ι (of ⟨i, hil⟩))) (of i)
      rw [show μ (ι (of ⟨i, hil⟩)) = of i by simp [ι, hμ i hiq]]
  have hσw : IsConj (σ w) ((P'.map fun i => μ (of i.1))).prod := by
    have h₁ : IsConj (s (ρ w)) (ι (σ' v)) := by rw [← hsι]; exact s.toMonoidHom.map_isConj hιv
    refine (μ.toMonoidHom.map_isConj (h₁.trans (ι.map_isConj hvP))).trans ?_
    show IsConj (μ _) _
    rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
    exact IsConj.refl _
  obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem (hall' ⟨q, hzl⟩)
  have hnq : ∀ i : {i // i ≠ l}, i ∈ P₁ ++ P₂ → i.1 ≠ q := fun i hi hiq => by
    obtain rfl : i = ⟨q, hzl⟩ := Subtype.ext hiq
    exact (List.nodup_middle.1 hP' |> List.nodup_cons.1).1 hi
  have hP₁ : P₁.map (fun i => μ (of i.1)) = P₁.map fun i => of i.1 :=
    List.map_congr_left fun i hi => hμ _ (hnq i (List.mem_append_left _ hi))
  have hP₂ : P₂.map (fun i => μ (of i.1)) = P₂.map fun i => of i.1 :=
    List.map_congr_left fun i hi => hμ _ (hnq i (List.mem_append_right _ hi))
  rw [List.map_append, List.map_cons, hP₁, hP₂, List.prod_append, List.prod_cons] at hσw
  -- the image of the other vertex carries the letter
  have hμq : μ (of q) = of l ^ f (q, false) * of q * of l ^ (-f (q, true)) := by
    refine (MulEquiv.symm_apply_eq _).2 ?_
    rw [_root_.map_mul, _root_.map_mul, _root_.map_zpow, _root_.map_zpow, twist_of_self hh',
      twist_of]
    simp only [h', if_pos]
    group
  have hl1 := exponentSum_eq_of_isConj hσw l
  rw [exponentSum_apply hσ, hsum] at hl1
  have hzero : ∀ L : List {i // i ≠ l}, exponentSum l (L.map fun i => of i.1).prod = 1 := by
    intro L
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, _root_.map_mul, ih, exponentSum_of, if_neg i.2]
      simp
  simp only [_root_.map_mul, hzero, hμq, exponentSum_of, _root_.map_zpow, hzl, ↓reduceIte,
    one_mul, mul_one, ofAdd_zero] at hl1
  rw [← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add] at hl1
  replace hl1 := Multiplicative.ofAdd.injective hl1
  simp only [smul_eq_mul, mul_one] at hl1
  obtain ⟨P₀, hP₀, hprod⟩ : ∃ P₀ : List α, (P₀ = [l, q] ∨ P₀ = [q, l]) ∧
      μ (of q) = (P₀.map of).prod := by
    obtain ⟨zi, zt⟩ := z
    cases zt
    · have h0 : f (q, false) = 0 := if_neg fun h => h.1 hzV
      refine ⟨[q, l], .inr rfl, ?_⟩
      rw [hμq, h0, show -f (q, true) = 1 by omega]
      simp
    · have h0 : f (q, true) = 0 := if_neg fun h => h.1 hzV
      refine ⟨[l, q], .inl rfl, ?_⟩
      rw [hμq, h0, show f (q, false) = 1 by omega]
      simp
  refine ⟨σ, P₁.map Subtype.val ++ P₀ ++ P₂.map Subtype.val, hσ, ?_⟩
  have hperm : (P₁.map Subtype.val ++ P₀ ++ P₂.map Subtype.val).Perm
      (l :: (P₁ ++ ⟨q, hzl⟩ :: P₂).map Subtype.val) := by
    have h₀ : P₀.Perm [l, q] := by
      rcases hP₀ with rfl | rfl
      exacts [List.Perm.refl _, List.Perm.swap _ _ _]
    refine ((h₀.append_left _).append_right _).trans ?_
    simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
      List.nil_append]
    exact List.perm_middle
  refine ⟨hperm.nodup_iff.2 (List.nodup_cons.2 ⟨by simp [Ne.symm hzl],
    hP'.map Subtype.val_injective⟩),
    fun i => hperm.mem_iff.2 ?_, ?_⟩
  · by_cases hi : i = l
    · rw [hi]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨⟨i, hi⟩, hall' _, rfl⟩)
  · simp only [List.map_append, List.map_map, List.prod_append, Function.comp_def, ← hprod,
      mul_assoc]
    exact hσw

omit [DecidableEq α] [Fintype α] in
/-- An odd number of terms `±1` sums to an odd number. -/
theorem even_sum_sub_card {ι : Type*} (s : Finset ι) (g : ι → α × Bool) :
    Even ((∑ j ∈ s, signOf (g j)) - s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    obtain ⟨r, hr⟩ := ih
    rcases signOf_eq (g a) with e | e
    · exact ⟨r, by push_cast; omega⟩
    · exact ⟨r - 1, by push_cast; omega⟩

private theorem exists_keepsClasses_aux : ∀ (k : ℕ) (α : Type u) [DecidableEq α] [Fintype α],
    Fintype.card α = k → ∀ w : FreeGroup α,
    (∀ i, exponentSum i w = Multiplicative.ofAdd 1) →
    (∀ l, ∃ e : FreeGroup α ≃* FreeGroup α,
      ∀ i, IsConj (e (of i)) (if i = l then w else of i)) →
    ∃ σ, ∃ P : List α, KeepsClasses σ ∧ P.Nodup ∧ (∀ i, i ∈ P) ∧
      IsConj (σ w) (P.map of).prod := by
  intro k
  induction k using Nat.strong_induction_on with | _ k ih =>
  intro α _ _ hk w hsum hbasis
  classical
  by_cases hw1 : w = 1
  · refine ⟨MulEquiv.refl _, [], keepsClasses_refl, List.nodup_nil, fun i => absurd (hsum i) ?_, ?_⟩
    · simp [hw1, eq_comm (a := (1 : Multiplicative ℤ))]
    · simp [hw1]
  -- a shortest form
  let cand : Set ℕ := {N | ∃ σ, KeepsClasses σ ∧ ∃ y, IsConj (σ w) y ∧ y.norm = N}
  have hcand : cand.Nonempty := ⟨_, MulEquiv.refl _, keepsClasses_refl, w, IsConj.refl _, rfl⟩
  obtain ⟨σ₀, hσ₀, y, hy, hyn⟩ := Nat.sInf_mem hcand
  suffices ∃ σ, ∃ P : List α, KeepsClasses σ ∧ P.Nodup ∧ (∀ i, i ∈ P) ∧
      IsConj (σ y) (P.map of).prod by
    obtain ⟨σ, P, hσ, hP, hall, hc⟩ := this
    exact ⟨σ₀.trans σ, P, hσ₀.trans hσ, hP, hall, (σ.toMonoidHom.map_isConj hy).trans hc⟩
  have hy1 : y ≠ 1 := fun h => hw1 (σ₀.injective (by
    rw [_root_.map_one]; exact isConj_one_left.1 (h ▸ hy)))
  obtain ⟨n, x, hx, hn⟩ := exists_cyclicSpelling hy1
  have hmin : ∀ σ, KeepsClasses σ → ∀ v, IsConj (σ y) v → n ≤ v.norm := fun σ hσ v hv =>
    hn.trans (hyn ▸ Nat.sInf_le ⟨σ₀.trans σ, hσ₀.trans hσ, v,
      (σ.toMonoidHom.map_isConj hy).trans hv, rfl⟩)
  have hsum' : ∀ i, exponentSum i y = Multiplicative.ofAdd 1 := fun i => by
    rw [← exponentSum_eq_of_isConj hy, exponentSum_apply hσ₀, hsum]
  have hbasis' : ∀ l, ∃ e : FreeGroup α ≃* FreeGroup α,
      ∀ i, IsConj (e (of i)) (if i = l then y else of i) := fun l => by
    obtain ⟨e, he⟩ := hbasis l
    refine ⟨e.trans σ₀, fun i => (σ₀.toMonoidHom.map_isConj (he i)).trans ?_⟩
    show IsConj (σ₀ _) _
    split_ifs
    exacts [hy, hσ₀ i]
  let S : α → Finset ℕ := fun i => (Finset.range n).filter fun j => (x j).1 = i
  have hS : ∀ i, ∑ j ∈ S i, signOf (x j) = 1 := fun i => by
    rw [← hx.exponentSum_eq, hsum']; rfl
  have hodd : ∀ i, Odd (S i).card := fun i => by
    have h := even_sum_sub_card (S i) x
    rw [hS] at h
    obtain ⟨r, hr⟩ := h
    rw [← Int.odd_coe_nat]
    exact ⟨-r, by omega⟩
  have hocc : ∀ i, ∃ j < n, (x j).1 = i := fun i => by
    obtain ⟨j, hj⟩ := Finset.card_pos.1 (hodd i).pos
    exact ⟨j, by simpa [S] using hj⟩
  by_cases hsmall : ∀ i, (S i).card ≤ 1
  · -- each letter occurs once
    refine ⟨MulEquiv.refl _, (List.range n).map fun j => (x j).1, keepsClasses_refl, ?_,
      fun i => ?_, ?_⟩
    · refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range
      exact Finset.card_le_one.1 (hsmall (x a).1) a (by simpa [S] using ha) b
        (by simp [S, hab, List.mem_range.1 hb])
    · obtain ⟨j, hj, hji⟩ := hocc i
      exact List.mem_map.2 ⟨j, List.mem_range.2 hj, hji⟩
    · refine hx.isConj.trans ?_
      rw [List.map_map, List.map_congr_left (g := of ∘ fun j => (x j).1) fun j hj => ?_]
      have : S (x j).1 = {j} := Finset.eq_singleton_iff_unique_mem.2 ⟨by simpa [S] using hj,
        fun a ha => Finset.card_le_one.1 (hsmall _) a ha j (by simpa [S] using hj)⟩
      have h1 := hS (x j).1
      rw [this, Finset.sum_singleton] at h1
      rw [mk_eq_of_zpow, h1, zpow_one]
      rfl
  simp only [not_forall, not_le] at hsmall
  obtain ⟨i₀, hi₀⟩ := hsmall
  obtain ⟨l, -, hlmax⟩ := Finset.exists_max_image Finset.univ (fun i => (S i).card)
    ⟨i₀, Finset.mem_univ _⟩
  have hl2 : 2 ≤ (S l).card := (show 2 ≤ (S i₀).card by omega).trans (hlmax i₀ (Finset.mem_univ _))
  have : Nontrivial α := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    have hconst : ∀ j, x j = x 0 := fun j => by
      induction j with
      | zero => rfl
      | succ j ihj =>
        refine ((eq_or_eq_not (Subsingleton.elim _ _)).resolve_right fun e => hx.reduced j ?_).trans
          ihj
        exact e
    have h1 := hS l
    rw [Finset.sum_congr rfl fun j _ => by rw [hconst j], Finset.sum_const, nsmul_eq_mul] at h1
    rcases signOf_eq (x 0) with e | e <;> rw [e] at h1 <;> omega
  obtain ⟨e, he⟩ := hbasis' l
  obtain ⟨P, hP, A, a, b, haA, hbA, haP, hbP, hstep, hpair⟩ := hx.exists_split l e he
  -- the two ends of the letter are separated, away from the cut
  have hside : ∀ t, (l, t) ∉ P := by
    intro t ht
    have hne : ∀ v, v ∉ P ↔ v ≠ (l, t) := fun v =>
      ⟨fun h e => h (e ▸ ht), fun h hv => h (hP hv ht)⟩
    refine hx.false_of_cut hocc hmin haA hbA ((hne a).1 haP) ((hne b).1 hbP)
      (fun j h₁ h₂ => hstep j ((hne _).2 h₁) ((hne _).2 h₂))
      fun i s h₁ h₂ => hpair i s ?_ ((hne _).2 h₁) ((hne _).2 h₂)
    intro hi
    rw [hi] at h₁ h₂
    cases s <;> cases t <;> first | exact h₁ rfl | exact h₂ rfl
  have hsep : ∀ t, (l, t) ∈ A ↔ (l, !t) ∉ A := by
    intro t
    by_contra hcon
    have hsame : (l, t) ∈ A ↔ (l, !t) ∈ A := by tauto
    obtain ⟨z, hPz, haz, hbz⟩ : ∃ z, P ⊆ {z} ∧ a ≠ z ∧ b ≠ z := by
      rcases hP.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
      · by_cases hba : b = (a.1, !a.2)
        · obtain ⟨i', hi'⟩ := exists_ne a.1
          exact ⟨(i', true), Set.empty_subset _, fun e => hi' (by rw [e]),
            fun e => hi' (congrArg Prod.fst (e.symm.trans hba))⟩
        · exact ⟨(a.1, !a.2), Set.empty_subset _, fun e => by simp [Prod.ext_iff] at e, hba⟩
      · exact ⟨p, subset_rfl, fun e => haP e, fun e => hbP e⟩
    refine hx.false_of_cut hocc hmin haA hbA haz hbz
      (fun j h₁ h₂ => hstep j (fun h => h₁ (hPz h)) fun h => h₂ (hPz h))
      fun i s h₁ h₂ => ?_
    by_cases hi : i = l
    · rw [hi]
      cases s <;> cases t <;>
        first
        | exact hsame
        | exact hsame.symm
    · exact hpair i s hi (fun h => h₁ (hPz h)) fun h => h₂ (hPz h)
  rcases hP.eq_empty_or_singleton with rfl | ⟨z, rfl⟩
  · -- the side would change an odd number of times over a period
    exfalso
    have hchange : ∀ m, (((x m).1, !(x m).2) ∈ A ↔ ((x 0).1, !(x 0).2) ∈ A) ↔
        Even ((Finset.range m).filter fun j => (x j).1 = l).card := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [← hstep m (Set.notMem_empty _) (Set.notMem_empty _), Finset.range_add_one,
          Finset.filter_insert]
        by_cases hm : (x m).1 = l
        · rw [if_pos hm, Finset.card_insert_of_notMem (by simp), Nat.even_add_one, ← ihm]
          have := hsep (x m).2
          rw [← hm] at this
          simp only [Prod.mk.eta] at this
          tauto
        · rw [if_neg hm, ← ihm, hpair _ _ hm (Set.notMem_empty _) (Set.notMem_empty _)]
    have h1 := (hchange n).1 (by rw [show n = 0 + n from (zero_add n).symm, hx.periodic])
    exact Nat.not_even_iff_odd.2 (hodd l) h1
  -- the side without the inverse of the cut
  have hzl : z.1 ≠ l := fun e => hside z.2 (show (l, z.2) = z from Prod.ext e.symm rfl)
  obtain ⟨V, lp, hlp, hlm, hVz, hVz', rfl, hVstep, hVpair⟩ : ∃ V : Set (α × Bool),
      ∃ lp : α × Bool, lp ∉ V ∧ (lp.1, !lp.2) ∈ V ∧ z ∉ V ∧ (z.1, !z.2) ∉ V ∧ lp.1 = l ∧
      (∀ j, x j ≠ z → ((x (j + 1)).1, !(x (j + 1)).2) ≠ z →
        (x j ∈ V ↔ ((x (j + 1)).1, !(x (j + 1)).2) ∈ V)) ∧
      ∀ i t, i ≠ l → i ≠ z.1 → ((i, t) ∈ V ↔ (i, !t) ∈ V) := by
    set B : Set (α × Bool) := {v | v ≠ z ∧ (v ∈ A ↔ (z.1, !z.2) ∉ A)}
    have hne : ∀ t, (l, t) ≠ z := fun t e => hside t e
    obtain ⟨t, ht⟩ : ∃ t, (l, t) ∉ B := by
      by_cases h : (l, true) ∈ B
      · refine ⟨false, fun h' => ?_⟩
        have := hsep true
        simp only [Bool.not_true] at this
        exact (by tauto : ¬ ((l, true) ∈ A ↔ (l, false) ∈ A)) (h.2.trans h'.2.symm)
      · exact ⟨true, h⟩
    refine ⟨B, (l, t), ht, ⟨hne _, ?_⟩, fun h => h.1 rfl, fun h => ?_, rfl, fun j h₁ h₂ => ?_,
      fun i s hi hiz => ?_⟩
    · have h₁ := hsep t
      have h₂ : ¬ ((l, t) ∈ A ↔ (z.1, !z.2) ∉ A) := fun h => ht ⟨hne t, h⟩
      tauto
    · exact iff_not_self h.2
    · simp only [B, Set.mem_ofPred_eq, hstep j h₁ h₂]
      exact and_congr_left' (iff_of_true h₁ h₂)
    · have e₁ : (i, s) ≠ z := fun e => hiz (by rw [← e])
      have e₂ : (i, !s) ≠ z := fun e => hiz (by rw [← e])
      simp only [B, Set.mem_ofPred_eq, hpair i s hi e₁ e₂]
      exact and_congr_left' (iff_of_true e₁ e₂)
  clear hsep hside hpair hstep haA hbA haP hbP hP
  -- the move that conjugates this side by the letter
  set l := lp.1 with hl
  let xi : ℕ → α × Bool := fun j => ((x j).1, !(x j).2)
  let f : α × Bool → ℤ := fun v => if v ∈ V ∧ v.1 ≠ l then -signOf lp else 0
  have hf : ∀ t, f (l, t) = 0 := fun t => if_neg fun h => h.2 rfl
  have hfeq : ∀ i, f (i, false) = f (i, true) := fun i => by
    by_cases hil : i = l
    · simp [f, hil]
    by_cases hiz : i = z.1
    · subst hiz
      rcases eq_or_eq_not (v := (z.1, true)) (z := z) rfl with e₁ | e₁ <;>
        rcases eq_or_eq_not (v := (z.1, false)) (z := z) rfl with e₂ | e₂ <;>
        simp [f, e₁, e₂, hVz, hVz', hzl]
    · exact if_congr (and_congr_left' (hVpair i false hil hiz)) rfl rfl
  let σ := twist l f hf
  have hσ : KeepsClasses σ := fun i => isConj_twist_of hf (hfeq i)
  let a' : ℕ → ℤ := fun j => if x j ∈ V ∨ xi (j + 1) ∈ V then -signOf lp else 0
  let g : ℕ → FreeGroup α := fun j => of l ^ a' (j + n - 1)
  let E : ℕ → FreeGroup α := fun j => g j * σ (mk [x j]) * (g (j + 1))⁻¹
  let Good : ℕ → Prop := fun j =>
    (x j = z ∧ xi (j + 1) ∈ V) ∨ (xi j = z ∧ x (j + n - 1) ∈ V)
  have hnpos := hx.pos
  have hprev : ∀ j, xi (j + n - 1 + 1) = xi j := fun j => by
    simp only [xi, show j + n - 1 + 1 = j + n by omega, hx.periodic _]
  have hper : Function.Periodic a' n := fun j => by
    simp only [a', xi, show j + n + 1 = j + 1 + n by omega, hx.periodic _]
  have hg1 : ∀ j, g (j + 1) = of l ^ a' j := fun j => by
    simp only [g, show j + 1 + n - 1 = j + n by omega, hper j]
  have hnorm1 : ∀ (i : α) (t : ℤ), t = 1 ∨ t = -1 → (of i ^ t).norm = 1 := by
    rintro i t (rfl | rfl) <;> simp
  have hE : ∀ j, (E j).norm ≤ (if (x j).1 = l then 0 else 1) +
      if (x j).1 = z.1 ∧ Good j then 1 else 0 := by
    intro j
    have hpv := hprev j
    by_cases hjl : (x j).1 = l
    · rw [if_pos hjl]
      refine (Nat.le_of_eq ?_).trans (Nat.zero_le _)
      rw [norm_eq_zero]
      have hσx : σ (mk [x j]) = mk [x j] := by
        have h₁ : f (x j) = 0 := by rw [show x j = (l, (x j).2) from Prod.ext hjl rfl]; exact hf _
        have h₂ : f ((x j).1, !(x j).2) = 0 := by rw [hjl]; exact hf _
        simp [σ, twist_mk, h₁, h₂]
      have hzx : x j ≠ z := fun e => hzl (by rw [← e, hjl])
      have hzxi : xi j ≠ z := fun e => hzl (by rw [← e]; exact hjl)
      rcases eq_or_eq_not (z := lp) hjl with e | e
      · -- it leaves the other side and enters this one
        have hxi : xi j ∈ V := by simpa [xi, e] using hlm
        have ha : a' (j + n - 1) = -signOf lp := if_pos (.inr (hpv.symm ▸ hxi))
        have hb : a' j = 0 := if_neg (by
          rintro (hp | hp)
          · exact hlp (e ▸ hp)
          · exact hlp (e ▸ (hVstep j hzx fun ez => hVz (ez ▸ hp)).2 hp))
        simp only [E]
        rw [hσx, hg1, hb, show g j = of l ^ (-signOf lp) by simp only [g]; rw [ha], e,
          mk_eq_of_zpow, ← hl]
        group
      · have hxV : x j ∈ V := e ▸ hlm
        have hb : a' j = -signOf lp := if_pos (.inl hxV)
        have hxi : xi j = lp := by simp [xi, e]
        have ha : a' (j + n - 1) = 0 := if_neg (by
          rintro (hp | hp)
          · refine hlp (hxi ▸ hpv ▸ (hVstep _ (fun ez => hVz (ez ▸ hp)) ?_).1 hp)
            exact fun ez => hzxi (hpv ▸ ez)
          · exact hlp (hxi ▸ hpv ▸ hp))
        simp only [E]
        rw [hσx, hg1, hb, show g j = of l ^ (0 : ℤ) by simp only [g]; rw [ha], e, mk_eq_of_zpow,
          signOf_not, ← hl]
        group
    · rw [if_neg hjl]
      by_cases hjz : (x j).1 = z.1
      · have hσx : σ (mk [x j]) = mk [x j] := by
          rcases eq_or_eq_not hjz with e | e <;> simp [σ, twist_mk, f, e, hVz, hVz', hzl]
        have hb1 : ∀ (A : ℤ), A = -signOf lp ∨ A = 0 → (of l ^ A).norm ≤ 1 := by
          rintro A (rfl | rfl)
          · exact (hnorm1 l _ ((signOf_eq lp).symm.imp (by intro h; omega) (by intro h; omega))).le
          · simp
        have hx1 : (mk [x j]).norm = 1 := by
          rw [norm, toWord_mk, IsReduced.singleton.reduce_eq]; rfl
        rcases eq_or_eq_not hjz with e | e
        · have hxi : xi j = (z.1, !z.2) := by simp [xi, e]
          have hzz : ((z.1, !z.2) : α × Bool) ≠ z := by simp [Prod.ext_iff]
          have ha : a' (j + n - 1) = 0 := if_neg (by
            rintro (hp | hp)
            · refine hVz' (hxi ▸ hpv ▸ (hVstep _ (fun ez => hVz (ez ▸ hp)) ?_).1 hp)
              exact fun ez => hzz (hxi ▸ hpv ▸ ez)
            · exact hVz' (hxi ▸ hpv ▸ hp))
          have hg0 : g j = 1 := by simp [g, ha]
          simp only [E, hσx, hg1, hg0, one_mul]
          by_cases hgood : xi (j + 1) ∈ V
          · rw [if_pos ⟨hjz, .inl ⟨e, hgood⟩⟩, ← zpow_neg]
            refine (norm_mul_le _ _).trans (add_le_add hx1.le ?_)
            rw [zpow_neg, norm_inv_eq]
            exact hb1 _ (by by_cases h : x j ∈ V ∨ xi (j + 1) ∈ V <;> simp [a', h])
          · have : a' j = 0 := if_neg (by rintro (hp | hp); exacts [hVz (e ▸ hp), hgood hp])
            simp [this, hx1]
        · have hxi : xi j = z := by simp [xi, e]
          have hb : a' j = 0 := if_neg (by
            rintro (hp | hp)
            · exact hVz' (e ▸ hp)
            · refine hVz' (e ▸ (hVstep j ?_ fun ez => hVz (ez ▸ hp)).2 hp)
              rw [e]; simp [Prod.ext_iff])
          simp only [E, hσx, hg1, hb, zpow_zero, inv_one, mul_one]
          by_cases hgood : x (j + n - 1) ∈ V
          · rw [if_pos ⟨hjz, .inr ⟨hxi, hgood⟩⟩, add_comm (1 : ℕ)]
            refine (norm_mul_le _ _).trans (add_le_add ?_ hx1.le)
            exact hb1 _ (by by_cases h : x (j + n - 1) ∈ V ∨ xi (j + n - 1 + 1) ∈ V <;>
              simp [a', h])
          · have : g j = 1 := by
              simp only [g]
              rw [show a' (j + n - 1) = 0 from if_neg (by
                rw [hpv, hxi]; rintro (hp | hp); exacts [hgood hp, hVz hp]), zpow_zero]
            simp [this, hx1]
      · rw [if_neg fun h => hjz h.1, add_zero]
        have hne : x j ≠ z := fun e => hjz (by rw [e])
        have hne' : xi j ≠ z := fun e => hjz (show (x j).1 = z.1 by rw [← e])
        have hb : a' j = f (x j) := by
          refine if_congr ⟨fun hp => ⟨hp.elim id fun hp => ?_, hjl⟩, fun h => .inl h.1⟩ rfl rfl
          exact (hVstep j hne fun e => hVz (e ▸ hp)).2 hp
        have ha : a' (j + n - 1) = f (xi j) := by
          refine if_congr ⟨fun hp => ⟨hp.elim (fun hp => ?_) (fun hp => hpv ▸ hp), hjl⟩,
            fun h => .inr (hpv.symm ▸ h.1)⟩ rfl rfl
          exact hpv ▸ (hVstep _ (fun e => hVz (e ▸ hp))
            (show xi (j + n - 1 + 1) ≠ z by rw [hpv]; exact hne')).1 hp
        have : E j = mk [x j] := by
          simp only [E, σ, twist_mk, g, hg1, hb, ha, xi]
          group
        rw [this, norm, toWord_mk, IsReduced.singleton.reduce_eq]
        rfl
  have hgood : ∀ j < n, (x j).1 = z.1 → Good j := by
    have hle := hmin σ hσ ((List.range n).map E).prod (by
      refine (σ.toMonoidHom.map_isConj hx.isConj).trans ?_
      show IsConj (σ _) _
      rw [map_list_prod, List.map_map]
      refine exists_conj_prod_of_telescope n _ E g ?_ fun j _ => ?_
      · simp only [g, show n + n - 1 = 0 + n - 1 + n by omega, hper _]
      · simp only [E, Function.comp_apply]; group)
    have hbound := (hle.trans (norm_prod_le_sum n E)).trans (Finset.sum_le_sum fun j _ => hE j)
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_ite, Finset.sum_const_zero, zero_add,
      Finset.sum_const, smul_eq_mul, mul_one, Nat.cast_id] at hbound
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range n)
      (p := fun j => (x j).1 = l)
    rw [Finset.card_range] at hsplit
    have hsub : (Finset.range n).filter (fun j => (x j).1 = z.1 ∧ Good j) ⊆ S z.1 := fun j hj => by
      simp only [S, Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.1⟩
    have hmax := hlmax z.1 (Finset.mem_univ _)
    have heq := Finset.eq_of_subset_of_card_le hsub (by simp only [S] at hmax ⊢; omega)
    intro j hj hjz
    have hmem : j ∈ S z.1 := Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hjz⟩
    rw [← heq] at hmem
    exact (Finset.mem_filter.1 hmem).2.2
  refine exists_of_cut (V := insert z V) (lp := lp) (z := z) hx hsum' hbasis' (fun m v hv₁ hv₂ =>
    ih _ (hk ▸ Fintype.card_subtype_lt (p := fun i => i ≠ m) (x := m) (by simp)) _ rfl v hv₁ hv₂)
    hzl ?_ (Set.mem_insert_of_mem _ hlm) (Set.mem_insert _ _) ?_ (fun j => ?_) fun i t hil hiz => ?_
  · rintro (e | e)
    exacts [hzl (by rw [← e]), hlp e]
  · rintro (e | e)
    exacts [by simp [Prod.ext_iff] at e, hVz' e]
  · -- the cut now belongs to this side
    have hzz : ((z.1, !z.2) : α × Bool) ≠ z := by simp [Prod.ext_iff]
    simp only [Set.mem_insert_iff]
    by_cases h₁ : x j = z
    · refine iff_of_true (.inl h₁) (.inr ?_)
      rcases hgood (j % n) (Nat.mod_lt _ hnpos) (by rw [hx.mod_apply, h₁]) with ⟨-, hg⟩ | ⟨hg, -⟩
      · simp only [xi] at hg
        rwa [← hx.mod_apply, Nat.mod_add_mod, hx.mod_apply] at hg
      · simp only [xi, hx.mod_apply, h₁] at hg
        exact absurd hg hzz
    by_cases h₂ : ((x (j + 1)).1, !(x (j + 1)).2) = z
    · refine iff_of_true (.inr ?_) (.inl h₂)
      have hm : x ((j + 1) % n) = x (j + 1) := hx.mod_apply _
      rcases hgood ((j + 1) % n) (Nat.mod_lt _ hnpos) (by rw [hm, ← h₂]) with ⟨hg, -⟩ | ⟨-, hg⟩
      · rw [hm] at hg
        rw [hg] at h₂
        exact absurd h₂ hzz
      · have h' : ((j + 1) % n + n - 1) % n = j % n := by
          rw [Nat.add_sub_assoc hnpos, Nat.mod_add_mod, show j + 1 + (n - 1) = j + n by omega,
            Nat.add_mod_right]
        rwa [← hx.mod_apply, h', hx.mod_apply] at hg
    simp [h₁, h₂, hVstep j h₁ h₂]
  · simp only [Set.mem_insert_iff, show (i, t) ≠ z from fun e => hiz (by rw [← e]),
      show (i, !t) ≠ z from fun e => hiz (by rw [← e]), false_or]
    exact hVpair i t hil hiz

/-- **An element that replaces any letter in a basis** is a product of all letters, each once,
after an automorphism keeping their classes. -/
theorem exists_keepsClasses_isConj_prod_of {w : FreeGroup α}
    (hsum : ∀ i, exponentSum i w = Multiplicative.ofAdd 1)
    (hbasis : ∀ l, ∃ e : FreeGroup α ≃* FreeGroup α,
      ∀ i, IsConj (e (of i)) (if i = l then w else of i)) :
    ∃ σ, ∃ P : List α, KeepsClasses σ ∧ P.Nodup ∧ (∀ i, i ∈ P) ∧
      IsConj (σ w) (P.map of).prod :=
  exists_keepsClasses_aux _ α rfl w hsum hbasis

end FreeGroup
