import Canon.GaussDiagram.SubdiagramMap
import Canon.Lemmas.GaussDiagram.Goussarov.Vanishing
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Fintype.EquivFin

/-!
# The Gauss diagram formula of a finite type invariant

The based Gauss diagrams are words without chords.  The coefficients of the descending algorithm
give a formal sum of based Gauss diagrams with at most `n` arrows whose pairing with the diagram
of a realization is the value of the invariant.

## Main results

* `GaussWord.Theory.exists_formula`: the formula of Goussarov's theorem, from a theory.
-/

namespace GaussWord

/-- The word of a based Gauss diagram: an arrow is named by the position of its head. -/
def wordOf (G : BasedGaussDiagram) : List Pt :=
  List.ofFn fun i => ⟨(G.headOf i : ℕ), some (G.isHead i), G.sign i⟩

variable {G : BasedGaussDiagram}

/-- The points of the word of a based Gauss diagram. -/
theorem mem_wordOf {x : Pt} :
    x ∈ wordOf G ↔ ∃ i, x = ⟨(G.headOf i : ℕ), some (G.isHead i), G.sign i⟩ := by
  simp [wordOf, List.mem_ofFn', eq_comm]

/-- The head of the arrow of a point is a head. -/
theorem isHead_headOf (G : BasedGaussDiagram) (i : Fin (2 * G.arrows)) :
    G.isHead (G.headOf i) = true := by
  unfold BasedGaussDiagram.headOf
  split
  · assumption
  · next h => simpa [G.isHead_partner] using h

/-- The arrows of the word of a based Gauss diagram are named by their heads. -/
theorem arr_wordOf (G : BasedGaussDiagram) : arr (wordOf G) = G.heads.image Fin.val := by
  ext a
  simp only [mem_arr, mem_wordOf, Finset.mem_image, BasedGaussDiagram.heads, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, -, rfl⟩
    exact ⟨G.headOf i, isHead_headOf G i, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, by simp, by simp [BasedGaussDiagram.headOf, hi]⟩

/-- The word of a based Gauss diagram has no chords. -/
theorem chd_wordOf (G : BasedGaussDiagram) : chd (wordOf G) = ∅ := by
  ext a
  simp [mem_chd, mem_wordOf]

/-- There is one head for each arrow. -/
theorem card_heads (G : BasedGaussDiagram) : G.heads.card = G.arrows := by
  have h := G.card_ends G.heads
  have hends : G.ends G.heads = Finset.univ := by
    ext i; simp [BasedGaussDiagram.mem_ends, BasedGaussDiagram.heads, isHead_headOf]
  have hf : G.heads.filter (fun i => G.isHead i = true) = G.heads :=
    Finset.filter_true_of_mem fun i hi => (Finset.mem_filter.1 hi).2
  rw [hends, hf, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The word of a based Gauss diagram is valid. -/
theorem isValid_wordOf (G : BasedGaussDiagram) : IsValid (wordOf G) := by
  intro x hx
  obtain ⟨i, rfl⟩ := mem_wordOf.1 hx
  set f : Fin (2 * G.arrows) → Pt := fun j => ⟨(G.headOf j : ℕ), some (G.isHead j), G.sign j⟩
  have hfilter : ((List.ofFn f).filter fun p => p.name = (G.headOf i : ℕ)) =
      ((List.finRange (2 * G.arrows)).filter fun j => decide (G.headOf j = G.headOf i)).map f := by
    rw [List.ofFn_eq_map, List.filter_map]
    exact congrArg _ (List.filter_congr fun j _ => by simp [f, Fin.val_inj])
  set h := G.headOf i with hh
  have hhd : G.isHead h = true := isHead_headOf G i
  have hne : G.partner h ≠ h := fun e => by
    have := G.isHead_partner h
    rw [e, hhd] at this; simp at this
  have hperm : ((List.finRange (2 * G.arrows)).filter fun j => decide (G.headOf j = h)).Perm
      [h, G.partner h] := by
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (by simp [hne.symm])).2 fun j => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · intro hj
      unfold BasedGaussDiagram.headOf at hj
      split at hj
      · exact .inl hj
      · exact .inr (by rw [← hj, G.partner_partner])
    · rintro (rfl | rfl)
      · simp [BasedGaussDiagram.headOf, hhd]
      · rw [G.headOf_partner]; simp [BasedGaussDiagram.headOf, hhd]
  have hs : G.sign (G.partner h) = G.sign h := G.sign_partner h
  rcases eq_of_perm_pair hperm with e | e
  · exact ⟨f h, f (G.partner h), by rw [wordOf, hfilter, e]; rfl, hs.symm,
      by simp [f, G.isHead_partner]⟩
  · exact ⟨f (G.partner h), f h, by rw [wordOf, hfilter, e]; rfl, hs,
      by simp [f, G.isHead_partner]⟩

/-- The word of a based Gauss diagram has one name for each arrow. -/
theorem card_names_wordOf (G : BasedGaussDiagram) : (names (wordOf G)).card = G.arrows := by
  rw [(isValid_wordOf G).card_names, arr_wordOf, chd_wordOf, Finset.card_empty, Nat.add_zero,
    Finset.card_image_of_injective _ Fin.val_injective, card_heads]

/-- A subdiagram of a based Gauss diagram has, up to the names, the word without the other
arrows. -/
theorem exists_drop_wordOf (G : BasedGaussDiagram) (S : Finset (Fin (2 * G.arrows))) :
    ∃ σ : Equiv.Perm ℕ, drop (wordOf G) ((G.heads \ S).image Fin.val) =
      (wordOf (G.restrict S)).map (rename σ) := by
  classical
  set e := (G.ends S).orderIsoOfFin (G.card_ends S) with he
  let g : ℕ → ℕ := fun j =>
    if h : j < 2 * (S.filter fun i => G.isHead i = true).card then (e ⟨j, h⟩ : ℕ) else j
  have hg : Set.InjOn g ↑(Finset.range (2 * (S.filter fun i => G.isHead i = true).card)) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [g, dif_pos ha, dif_pos hb] at hab
    simpa using e.injective (Subtype.ext (Fin.val_injective hab))
  obtain ⟨σ, hσ⟩ := exists_perm_eqOn _ g hg
  refine ⟨σ, ?_⟩
  set f : Fin (2 * G.arrows) → Pt := fun j => ⟨(G.headOf j : ℕ), some (G.isHead j), G.sign j⟩
  have hdrop : drop (wordOf G) ((G.heads \ S).image Fin.val) =
      ((List.finRange (2 * G.arrows)).filter fun j => decide (j ∈ G.ends S)).map f := by
    rw [drop, wordOf, List.ofFn_eq_map, List.filter_map]
    refine congrArg _ (List.filter_congr fun j _ => ?_)
    have hj : G.headOf j ∈ G.heads := by simp [BasedGaussDiagram.heads, isHead_headOf]
    simp [Fin.val_inj, BasedGaussDiagram.mem_ends]
    exact ⟨fun h => by_contra fun hn => h _ hj hn rfl, fun h x _ hx e' => hx (e' ▸ h)⟩
  have hsort : ((List.finRange (2 * G.arrows)).filter fun j => decide (j ∈ G.ends S)) =
      List.ofFn fun j => (e j : Fin (2 * G.arrows)) := by
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h h' => absurd h (lt_asymm h'))
      ((List.pairwise_lt_finRange _).filter _)
      (List.pairwise_ofFn.2 fun i j hij => e.strictMono hij) ?_
    refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      (List.nodup_ofFn_ofInjective fun a b h => e.injective (Subtype.ext h))).2 fun j => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, List.mem_ofFn']
    exact ⟨fun h => ⟨e.symm ⟨j, h⟩, by simp⟩, fun ⟨k, hk⟩ => hk ▸ (e k).2⟩
  rw [hdrop, hsort, List.map_ofFn, wordOf, List.map_ofFn]
  refine congrArg List.ofFn (funext fun j => ?_)
  have h1 : (G.restrict S).headOf j = if G.isHead (e j) = true then j else
      e.symm ⟨G.partner (e j), G.partner_mem_ends S (e j).2⟩ := rfl
  have hhead : ((e ((G.restrict S).headOf j) : Fin (2 * G.arrows))) = G.headOf (e j) := by
    rw [h1]
    unfold BasedGaussDiagram.headOf
    split_ifs <;> simp
  have hσ' : σ ((G.restrict S).headOf j : ℕ) = (G.headOf (e j) : ℕ) := by
    rw [hσ _ (Finset.mem_range.2 ((G.restrict S).headOf j).isLt)]
    exact (dif_pos ((G.restrict S).headOf j).isLt).trans (congrArg Fin.val hhead)
  exact congrArg (fun a => (⟨a, some (G.isHead (e j)), G.sign (e j)⟩ : Pt)) hσ'.symm

/-- There are finitely many based Gauss diagrams with at most `n` arrows. -/
theorem finite_arrows_le (n : ℕ) : {D : BasedGaussDiagram | D.arrows ≤ n}.Finite := by
  let T := Σ m : Fin (n + 1),
    (Fin (2 * m.val) → Fin (2 * m.val)) × (Fin (2 * m.val) → Bool) × (Fin (2 * m.val) → ℤˣ)
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (β := T) (fun D => ⟨⟨D.1.arrows, Nat.lt_succ_of_le D.2⟩, D.1.partner, D.1.isHead, D.1.sign⟩) ?_)
  rintro ⟨⟨a, p, h, s, _, _, _⟩, hD⟩ ⟨⟨a', p', h', s', _, _, _⟩, hD'⟩ e
  obtain ⟨e₁, e₂⟩ := Sigma.mk.inj_iff.1 e
  obtain rfl : a = a' := congrArg Fin.val e₁
  obtain ⟨rfl, rfl, rfl⟩ : p = p' ∧ h = h' ∧ s = s' := by simpa using eq_of_heq e₂
  rfl

namespace Theory

variable {A : Type*} [AddCommGroup A] (θ : Theory A)

/-- The sum of the coefficients of all subdiagrams of a based Gauss diagram. -/
theorem sum_coeff_restrict (G : BasedGaussDiagram) :
    ∑ S ∈ G.heads.powerset, θ.coeff (wordOf (G.restrict S)) = θ.ext (wordOf G) := by
  rw [← θ.sum_coeff_drop (wordOf G), arr_wordOf]
  refine Finset.sum_bij (fun S _ => (G.heads \ S).image Fin.val) (fun S _ => ?_)
    (fun S hS S' hS' h => ?_) (fun U hU => ?_) (fun S hS => ?_)
  · exact Finset.mem_powerset.2 (Finset.image_subset_image Finset.sdiff_subset)
  · rw [Finset.mem_powerset] at hS hS'
    have h' := Finset.image_injective Fin.val_injective h
    rw [← Finset.sdiff_sdiff_eq_self hS, h', Finset.sdiff_sdiff_eq_self hS']
  · obtain ⟨U', hU', rfl⟩ := Finset.subset_image_iff.1 (Finset.mem_powerset.1 hU)
    exact ⟨G.heads \ U', Finset.mem_powerset.2 Finset.sdiff_subset,
      by rw [Finset.sdiff_sdiff_eq_self hU']⟩
  · obtain ⟨σ, hσ⟩ := exists_drop_wordOf G S
    rw [hσ, θ.coeff_map_rename _ (isValid_wordOf _) σ]

end Theory

/-- **The formula of Goussarov's theorem.** An integral theory has a formal sum of based Gauss
diagrams with at most `n` arrows whose count of subdiagrams gives the value of every realization
without double points; in particular this value depends only on the Gauss diagram. -/
theorem Theory.exists_formula (θ : Theory ℤ) :
    ∃ c : BasedGaussDiagram.ZGD, (∀ B ∈ c.support, B.arrows ≤ θ.n) ∧
      ∀ (r : θ.Realization) (G : BasedGaussDiagram), θ.word r = wordOf G →
        θ.value r = c.sum fun B z =>
          z * BasedGaussDiagram.subdiagramMap (Finsupp.single G 1) B := by
  classical
  have hmem : ∀ B, θ.coeff (wordOf B) ≠ 0 → B ∈ (finite_arrows_le θ.n).toFinset := fun B hB => by
    rw [Set.Finite.mem_toFinset]
    by_contra h
    refine hB (θ.coeff_eq_zero _ (isValid_wordOf B) ?_)
    rw [card_names_wordOf]
    exact not_le.1 h
  refine ⟨Finsupp.onFinset _ (fun B => θ.coeff (wordOf B)) hmem, fun B hB => ?_, fun r G h => ?_⟩
  · have hB' : θ.coeff (wordOf B) ≠ 0 := by simpa using hB
    exact (Set.Finite.mem_toFinset (finite_arrows_le θ.n)).1 (hmem B hB')
  set c := Finsupp.onFinset _ (fun B => θ.coeff (wordOf B)) hmem with hc
  have hmap : BasedGaussDiagram.subdiagramMap (Finsupp.single G 1) =
      ∑ S ∈ G.heads.powerset, Finsupp.single (G.restrict S) (1 : ℤ) := by
    simp [BasedGaussDiagram.subdiagramMap]
  rw [← θ.ext_eq_value r (h ▸ isValid_wordOf G), h, ← θ.sum_coeff_restrict G, hmap, Finsupp.sum]
  simp only [Finsupp.finsetSum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finsupp.mem_support_iff, hc, Finsupp.onFinset_apply]
  split_ifs with h0
  · rfl
  · exact (not_not.1 h0)

end GaussWord
