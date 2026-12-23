import Canon.Lemmas.GroupTheory.FreeGroup.GeneratorCentraliser
import Canon.Lemmas.GroupTheory.FreeGroup.PeakReduction
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# A family whose weight is least only at permutations of the letters

Each generator many times and the products of two different generators once: an outer
automorphism that does not raise the weight of this family permutes the letters.

## Main definitions

* `FreeGroup.basisFamily`

## Main results

* `FreeGroup.exists_perm_of_weight_le`
-/

namespace FreeGroup

variable {α : Type*}

/-- If the cyclic length of `h⁻¹`-twisted products of two generators is `2`, the twist is a power
of the first times a power of the second. -/
theorem exists_zpow_mul_zpow_of_cyclicLength_le [DecidableEq α] {x y : α} (hxy : x ≠ y)
    (h : FreeGroup α) (hle : cyclicLength (of x * h * of y * h⁻¹) ≤ 2) :
    ∃ p q : ℤ, h = of x ^ p * of y ^ q := by
  induction hn : norm h using Nat.strong_induction_on generalizing h with | h n ih => ?_
  subst hn
  rcases hw : h.toWord with - | ⟨l, L⟩
  · exact ⟨0, 0, by simp [toWord_eq_nil_iff.1 hw]⟩
  have hred : IsReduced (l :: L) := hw ▸ isReduced_toWord
  have hh : h = letterVal l * mk L := by
    rw [← mk_toWord (x := h), hw, letterVal, mul_mk]; rfl
  by_cases hl : l.1 = x
  · obtain ⟨ε, hε⟩ : ∃ ε : ℤ, letterVal l = of x ^ ε := by
      rcases l with ⟨z, b | b⟩ <;> obtain rfl := hl
      · exact ⟨-1, by simp [show letterVal (z, false) = (of z)⁻¹ from rfl]⟩
      · exact ⟨1, by simp [show letterVal (z, true) = of z from rfl]⟩
    have hlt : norm (mk L) < norm h := by
      rw [norm, norm, toWord_mk, (hred.infix ⟨[l], [], by simp⟩).reduce_eq, hw]; simp
    obtain ⟨p, q, hpq⟩ := ih _ hlt (mk L) (by
      refine le_of_eq_of_le ?_ hle
      rw [hh, hε, ← cyclicLength_conj (of x ^ ε) (of x * mk L * of y * (mk L)⁻¹)]
      congr 1
      group) rfl
    exact ⟨ε + p, q, by rw [hh, hε, hpq, zpow_add, mul_assoc]⟩
  obtain ⟨M, l', hM⟩ : ∃ M l', l :: L = M ++ [l'] :=
    ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil l L)).symm⟩
  by_cases hl' : l'.1 = y
  · obtain ⟨ε, hε⟩ : ∃ ε : ℤ, letterVal l' = of y ^ ε := by
      rcases l' with ⟨z, b | b⟩ <;> obtain rfl := hl'
      · exact ⟨-1, by simp [show letterVal (z, false) = (of z)⁻¹ from rfl]⟩
      · exact ⟨1, by simp [show letterVal (z, true) = of z from rfl]⟩
    have hM' : h = mk M * letterVal l' := by
      rw [← mk_toWord (x := h), hw, hM, letterVal, mul_mk]
    have hlt : norm (mk M) < norm h := by
      rw [norm, norm, toWord_mk,
        (IsReduced.infix (hM ▸ hred : IsReduced (M ++ [l'])) ⟨[], [l'], rfl⟩).reduce_eq, hw, hM]
      simp
    obtain ⟨p, q, hpq⟩ := ih _ hlt (mk M) (by
      refine le_of_eq_of_le ?_ hle
      rw [hM', hε]
      congr 1
      group) rfl
    exact ⟨p, q + ε, by rw [hM', hε, hpq, zpow_add, mul_assoc]⟩
  exfalso
  -- otherwise nothing cancels
  have hc : IsCyclicallyReduced ((x, true) :: (l :: L) ++ (y, true) :: invRev (l :: L)) := by
    have hinv : IsReduced (invRev (l :: L)) := by
      rw [← hw, ← toWord_inv]; exact isReduced_toWord
    have hhead : (invRev (l :: L)).head? = some (flipLetter l') := by
      rw [hM]; simp [invRev, flipLetter]
    have hlast : (invRev (l :: L)).getLast? = some (flipLetter l) := by
      simp [invRev, flipLetter]
    refine ⟨?_, fun a ha b hb he => ?_⟩
    · refine List.IsChain.append (List.isChain_cons.2 ⟨fun a ha he => ?_, hred⟩)
        (List.isChain_cons.2 ⟨fun a ha he => ?_, hinv⟩) fun a ha b hb he => ?_
      · simp only [List.head?_cons, Option.mem_some_iff] at ha
        exact absurd (ha ▸ he).symm hl
      · rw [hhead, Option.mem_some_iff] at ha
        exact absurd (ha ▸ he).symm (by simpa [flipLetter] using hl')
      · rw [List.getLast?_cons_cons, hM, List.getLast?_concat, Option.mem_some_iff] at ha
        simp only [List.head?_cons, Option.mem_some_iff] at hb
        subst ha hb
        exact absurd he hl'
    · rw [List.getLast?_append, List.getLast?_cons, hlast] at ha
      simp only [Option.getD_some, Option.some_or, Option.mem_some_iff] at ha
      simp only [List.cons_append, List.head?_cons, Option.mem_some_iff] at hb
      subst a b
      exact absurd he (by simpa [flipLetter] using hl)
  have hlen : cyclicLength (of x * h * of y * h⁻¹) =
      ((x, true) :: (l :: L) ++ (y, true) :: invRev (l :: L)).length := by
    refine cyclicLength_eq_length hc (isConj_iff.2 ⟨1, ?_⟩)
    rw [← mk_toWord (x := h), hw, inv_mk, one_mul, inv_one, mul_one, of, of, mul_mk, mul_mk,
      mul_mk]
    simp
  simp only [List.length_append, List.length_cons, invRev_length] at hlen
  omega

variable [DecidableEq α]

/-- A generator has cyclic length one. -/
theorem cyclicLength_of (x : α) : cyclicLength (of x) = 1 :=
  (cyclicLength_eq_length IsCyclicallyReduced.singleton (IsConj.refl _)).trans rfl

/-- A product of two generators has cyclic length two. -/
theorem cyclicLength_of_mul_of {x y : α} : cyclicLength (of x * of y) = 2 := by
  refine (cyclicLength_eq_length (L := [(x, true), (y, true)]) ?_ ?_).trans rfl
  · exact ⟨isReduced_cons_cons.2 ⟨fun _ => rfl, IsReduced.singleton⟩, by simp⟩
  · exact IsConj.refl _

variable [Fintype α]

/-- The products of two different generators. -/
noncomputable def basisPairs (α : Type*) [DecidableEq α] [Fintype α] : List (α × α) :=
  (Finset.univ.filter fun p : α × α => p.1 ≠ p.2).toList

/-- Every generator many times, and the products of two different generators. -/
noncomputable def basisFamily (α : Type*) [DecidableEq α] [Fintype α] : List (FreeGroup α) :=
  (List.replicate (2 * (basisPairs α).length + 1)
      ((Finset.univ : Finset α).toList.map of)).flatten ++
    (basisPairs α).map fun p => of p.1 * of p.2

/-- The weight on the basis family is a multiple of the lengths of the images of the generators plus
the lengths of the images of their products in pairs. -/
theorem autWeight_basisFamily (φ : MulAut (FreeGroup α)) :
    autWeight (basisFamily α) φ =
      (2 * (basisPairs α).length + 1) * ∑ x, cyclicLength (φ (of x)) +
        ((basisPairs α).map fun p => cyclicLength (φ (of p.1 * of p.2))).sum := by
  have hrep : ∀ (k : ℕ) (W : List (FreeGroup α)),
      autWeight (List.replicate k W).flatten φ = k * autWeight W φ := by
    intro k W
    induction k with
    | zero => simp [autWeight]
    | succ k ih =>
      simp only [autWeight, List.replicate_succ, List.flatten_cons, List.map_append,
        List.sum_append] at *
      rw [ih]; ring
  have happ : ∀ V W : List (FreeGroup α),
      autWeight (V ++ W) φ = autWeight V φ + autWeight W φ := fun V W => by simp [autWeight]
  rw [basisFamily, happ, hrep]
  congr 1
  · congr 1
    rw [autWeight, List.map_map, ← Finset.sum_map_toList]
    rfl
  · simp [autWeight, List.map_map, Function.comp_def]

/-- An outer automorphism that does not raise the weight of the basis family permutes letters. -/
theorem exists_perm_of_weight_le (q : OuterAut α)
    (hq : weight (basisFamily α) q ≤ weight (basisFamily α) 1) :
    ∃ π : letterPerms α, toOuter (permAut π) = q := by
  obtain ⟨φ, rfl⟩ := QuotientGroup.mk'_surjective _ q
  rw [weight_toOuter, ← _root_.map_one toOuter, weight_toOuter, autWeight_basisFamily,
    autWeight_basisFamily] at hq
  simp only [MulAut.one_apply, cyclicLength_of, cyclicLength_of_mul_of, List.map_const',
    List.sum_replicate, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hq
  have hpos : ∀ x, 1 ≤ cyclicLength (φ (of x)) := fun x => by
    rw [Nat.one_le_iff_ne_zero, Ne, cyclicLength_eq_zero, EmbeddingLike.map_eq_one_iff]
    exact of_ne_one x
  have hone : ∀ x, cyclicLength (φ (of x)) = 1 := by
    intro x
    by_contra hx
    have h1 : Fintype.card α + 1 ≤ ∑ x, cyclicLength (φ (of x)) := by
      have := Finset.sum_lt_sum (s := Finset.univ) (fun y _ => hpos y)
        ⟨x, Finset.mem_univ x, lt_of_le_of_ne (hpos x) (Ne.symm hx)⟩
      simpa using this
    have h2 := Nat.mul_le_mul_left (2 * (basisPairs α).length + 1) h1
    rw [Nat.mul_add_one] at h2
    omega
  -- each generator goes to a conjugate of a letter
  have hletter : ∀ l : α × Bool, ∃ k, IsConj (letterVal k) (φ (letterVal l)) := by
    rintro ⟨x, b⟩
    obtain ⟨k, hk⟩ : ∃ k, cyclicWord (φ (of x)) = [k] := List.length_eq_one_iff.1 (hone x)
    have hk' : IsConj (letterVal k) (φ (of x)) := by
      have := isConj_mk_cyclicWord (φ (of x)); rwa [hk] at this
    cases b
    · refine ⟨flipLetter k, ?_⟩
      obtain ⟨c, hc⟩ := isConj_iff.1 hk'
      refine isConj_iff.2 ⟨c, ?_⟩
      rw [show ((x, false) : α × Bool) = flipLetter (x, true) from rfl, letterVal_flipLetter,
        letterVal_flipLetter, _root_.map_inv, show letterVal (x, true) = of x from rfl, ← hc]
      group
    · exact ⟨k, hk'⟩
  choose σ hσ using hletter
  have huniq : ∀ a b : α × Bool, IsConj (letterVal a) (letterVal b) → a = b := by
    intro a b h
    let f : FreeGroup α →* Multiplicative ℤ :=
      lift fun z => if z = a.1 then Multiplicative.ofAdd 1 else 1
    have hf := f.map_isConj h
    rw [isConj_iff_eq] at hf
    rcases a with ⟨u, s | s⟩ <;> rcases b with ⟨v, t | t⟩ <;>
      simp only [f, letterVal, lift_mk, List.map_cons, List.map_nil, List.prod_singleton,
        cond_true, cond_false] at hf <;>
      by_cases hvu : v = u <;>
        simp_all [← ofAdd_neg, -ofAdd_eq_one, ← ofAdd_zero]
  have hflip : ∀ l, σ (flipLetter l) = flipLetter (σ l) := by
    intro l
    refine huniq _ _ ((hσ (flipLetter l)).trans (IsConj.symm ?_))
    obtain ⟨c, hc⟩ := isConj_iff.1 (hσ l)
    refine isConj_iff.2 ⟨c, ?_⟩
    rw [letterVal_flipLetter, letterVal_flipLetter, _root_.map_inv, ← hc]
    group
  have hinj : Function.Injective σ := by
    intro a b h
    refine huniq a b ?_
    have := φ.symm.toMonoidHom.map_isConj ((hσ a).symm.trans (h ▸ hσ b))
    simpa using this
  let π : letterPerms α := ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj), hflip⟩
  refine ⟨π, ?_⟩
  -- what is left conjugates each generator
  obtain ⟨ψ, rfl⟩ : ∃ ψ, φ = permAut π * ψ := ⟨(permAut π)⁻¹ * φ, by group⟩
  have hψ : ∀ x, ∃ c, ψ (of x) = c * of x * c⁻¹ := by
    intro x
    have h := (permAut π)⁻¹.toMonoidHom.map_isConj (hσ (x, true))
    obtain ⟨c, hc⟩ := isConj_iff.1 h
    have e1 : (permAut π)⁻¹.toMonoidHom (letterVal (σ (x, true))) = of x := by
      rw [MulEquiv.coe_toMonoidHom, ← _root_.map_inv permAut, permAut_letterVal]
      show letterVal ((π : Equiv.Perm (α × Bool)).symm (σ (x, true))) = letterVal (x, true)
      rw [show σ (x, true) = (π : Equiv.Perm (α × Bool)) (x, true) from rfl,
        Equiv.symm_apply_apply]
    rw [e1] at hc
    exact ⟨c, by simpa [show letterVal (x, true) = of x from rfl] using hc.symm⟩
  choose c hc using hψ
  have hpair : ∀ x y, x ≠ y → ∃ p q : ℤ, (c x)⁻¹ * c y = of x ^ p * of y ^ q := by
    have hge : ∀ p ∈ basisPairs α,
        2 ≤ cyclicLength ((permAut π * ψ) (of p.1 * of p.2)) := by
      intro p hp
      have hp' : p.1 ≠ p.2 := by simpa [basisPairs] using hp
      let f : FreeGroup α →* Multiplicative ℤ :=
        lift fun z => if z = p.1 ∨ z = p.2 then Multiplicative.ofAdd 1 else 1
      rw [MulAut.mul_apply, cyclicLength_permAut, _root_.map_mul ψ, hc, hc]
      refine le_trans (le_of_eq ?_) (natAbs_le_cyclicLength f (fun z => by
        by_cases hz : z = p.1 ∨ z = p.2 <;> simp [f, hz]) _)
      simp [f]
    intro x y hxy
    refine exists_zpow_mul_zpow_of_cyclicLength_le hxy _ ?_
    have hmem : (x, y) ∈ basisPairs α := by simp [basisPairs, hxy]
    have hsum := List.single_le_sum
      (l := (basisPairs α).map fun p => cyclicLength ((permAut π * ψ) (of p.1 * of p.2)) - 2)
      (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨_, hmem, rfl⟩)
    have hsplit : ∀ L : List (α × α),
        (∀ p ∈ L, 2 ≤ cyclicLength ((permAut π * ψ) (of p.1 * of p.2))) →
        (L.map fun p => cyclicLength ((permAut π * ψ) (of p.1 * of p.2))).sum =
          (L.map fun p => cyclicLength ((permAut π * ψ) (of p.1 * of p.2)) - 2).sum +
            L.length * 2 := by
      intro L
      induction L with
      | nil => simp
      | cons p L ih =>
        intro h
        have := h p (by simp)
        have := ih fun q hq => h q (by simp [hq])
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        omega
    rw [hsplit _ hge, Finset.sum_congr rfl fun z _ => hone z, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_one] at hq
    have hxy' : cyclicLength ((permAut π * ψ) (of x * of y)) ≤ 2 := by
      simp only at hsum
      omega
    rw [MulAut.mul_apply, cyclicLength_permAut, _root_.map_mul ψ, hc, hc] at hxy'
    refine le_of_eq_of_le ?_ hxy'
    rw [← cyclicLength_conj (c x) (of x * ((c x)⁻¹ * c y) * of y * ((c x)⁻¹ * c y)⁻¹)]
    congr 1
    group
  -- one conjugator serves all generators
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a⟩⟩
  · refine congrArg toOuter ?_
    rw [show ψ = 1 from mulAut_ext_letters fun l => isEmptyElim l.1, mul_one]
  have hexp : ∀ y, y ≠ a → ∃ p : ℤ, ψ (of y) =
      (c a * of a ^ p) * of y * (c a * of a ^ p)⁻¹ := by
    intro y hy
    obtain ⟨p, q, hpq⟩ := hpair a y (Ne.symm hy)
    refine ⟨p, ?_⟩
    rw [hc, show c y = c a * (of a ^ p * of y ^ q) by rw [← hpq]; group]
    group
  choose! e he using hexp
  have hsame : ∀ y z, y ≠ a → z ≠ a → e y = e z := by
    intro y z hy hz
    rcases eq_or_ne y z with rfl | hyz
    · rfl
    obtain ⟨p, q, hpq⟩ := hpair y z hyz
    obtain ⟨p₁, q₁, h₁⟩ := hpair a y (Ne.symm hy)
    obtain ⟨p₂, q₂, h₂⟩ := hpair a z (Ne.symm hz)
    let f : FreeGroup α →* Multiplicative ℤ :=
      lift fun u => if u = a then Multiplicative.ofAdd 1 else 1
    have hfa : f (of a) = Multiplicative.ofAdd 1 := by simp [f]
    have hfy : ∀ u, u ≠ a → f (of u) = 1 := fun u hu => by simp [f, hu]
    -- read the exponent sum of `a` in the three twists
    have key : ∀ u (hu : u ≠ a), (f (c u)).toAdd = (f (c a)).toAdd + e u := by
      intro u hu
      have h := congrArg f (he u hu)
      obtain ⟨p', q', h'⟩ := hpair a u (Ne.symm hu)
      have hu' : ψ (of u) = c u * of u * (c u)⁻¹ := hc u
      have hcomm : Commute ((c a * of a ^ e u)⁻¹ * c u) (of u) := by
        show _ * _ = _ * _
        calc (c a * of a ^ e u)⁻¹ * c u * of u
            = (c a * of a ^ e u)⁻¹ * (c u * of u * (c u)⁻¹) * c u := by group
          _ = (c a * of a ^ e u)⁻¹ * ((c a * of a ^ e u) * of u * (c a * of a ^ e u)⁻¹) * c u := by
            rw [← hu', he u hu]
          _ = of u * ((c a * of a ^ e u)⁻¹ * c u) := by group
      obtain ⟨n, hn⟩ := exists_zpow_eq_of_commute_of hcomm
      have hcu : c u = c a * of a ^ e u * of u ^ n := by rw [← hn]; group
      rw [hcu]
      simp [hfa, hfy u hu]
    have h3 := congrArg (fun g => (f g).toAdd) hpq
    simp [hfy y hy, hfy z hz, key y hy, key z hz] at h3
    omega
  obtain ⟨p, hp⟩ : ∃ p, ∀ y, y ≠ a → e y = p := by
    by_cases hex : ∃ y, y ≠ a
    · obtain ⟨y₀, hy₀⟩ := hex
      exact ⟨e y₀, fun y hy => hsame y y₀ hy hy₀⟩
    · exact ⟨0, fun y hy => absurd ⟨y, hy⟩ hex⟩
  have hinner : ψ = MulAut.conj (c a * of a ^ p) := by
    refine mulAut_ext_letters fun l => ?_
    have key : ∀ y, ψ (of y) = MulAut.conj (c a * of a ^ p) (of y) := fun y => by
      rw [MulAut.conj_apply]
      by_cases hy : y = a
      · subst hy; rw [hc]; group
      · rw [he y hy, hp y hy]
    rcases l with ⟨y, b | b⟩
    · rw [show letterVal (y, false) = (of y)⁻¹ from rfl, _root_.map_inv, key, _root_.map_inv]
    · exact key y
  rw [hinner, _root_.map_mul toOuter, show toOuter (MulAut.conj (c a * of a ^ p)) = 1 from
    (QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩, mul_one]

end FreeGroup
