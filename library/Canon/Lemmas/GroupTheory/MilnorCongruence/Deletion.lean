/-
The numbers with distinct entries when one letter is killed.
-/
import Canon.Lemmas.GroupTheory.MilnorCongruence.Quotient

/-!
# Killing one letter

Killing a letter `k` in the words does not change the coefficients at the words free of `k`. If
two families of meridians and longitudes become conjugate, member by member, after the meridian
`k` is killed, and the group so obtained has Milnor's presentation for the other meridians, the
killed words are congruent. When moreover the numbers are invariant under rotation, the entry `k`
of a sequence without repetitions can be put last, so all these numbers agree modulo their
indeterminacy. This is the algebra of Milnor's link homotopy invariance.

## Main results

* `FreeGroup.magnusCoeff_kill`: the coefficients after killing a letter.
* `FreeGroup.exists_conj_mul_mem_milnorRelations_kill`: the killed words correspond.
* `FreeGroup.milnor_congruence_of_kill`: the congruences.
-/

universe u v

open scoped List commutatorElement

namespace FreeGroup

section

variable {X : Type*}

/-- The coefficient at a nonempty word of an inverse, from the shorter ones. -/
theorem magnusCoeff_inv {v : List X} (hv : v ≠ []) (g : FreeGroup X) :
    magnusSubwordCoeff v g⁻¹ = -∑ i ∈ Finset.range v.length,
      magnusSubwordCoeff (v.take (i + 1)) g * magnusSubwordCoeff (v.drop (i + 1)) g⁻¹ := by
  have h := magnusCoeff_mul v g g⁻¹
  rw [mul_inv_cancel, magnusCoeff_one hv, Finset.sum_range_succ', List.take_zero, List.drop_zero,
    magnusCoeff_nil, one_mul] at h
  linarith

variable [DecidableEq X]

/-- The endomorphism that kills the letter `k`. -/
def kill (k : X) : FreeGroup X →* FreeGroup X :=
  lift fun x => if x = k then 1 else of x

/-- After killing `k` the coefficients at the words free of `k` are the same, the others vanish. -/
theorem magnusCoeff_kill (k : X) (g : FreeGroup X) (v : List X) :
    magnusSubwordCoeff v (kill k g) = if k ∈ v then 0 else magnusSubwordCoeff v g := by
  have hmul : ∀ a b : FreeGroup X,
      (∀ v, magnusSubwordCoeff v (kill k a) = if k ∈ v then 0 else magnusSubwordCoeff v a) →
      (∀ v, magnusSubwordCoeff v (kill k b) = if k ∈ v then 0 else magnusSubwordCoeff v b) →
      ∀ v, magnusSubwordCoeff v (kill k (a * b)) = if k ∈ v then 0 else magnusSubwordCoeff v (a * b) := by
    intro a b ha hb v
    rw [_root_.map_mul, magnusCoeff_mul, magnusCoeff_mul]
    split_ifs with hk
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [ha, hb]
      rw [← List.take_append_drop i v, List.mem_append] at hk
      rcases hk with hk | hk <;> simp [hk]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha, hb, if_neg fun h => hk (List.mem_of_mem_take h),
        if_neg fun h => hk (List.mem_of_mem_drop h)]
  have hinv : ∀ a : FreeGroup X,
      (∀ v, magnusSubwordCoeff v (kill k a) = if k ∈ v then 0 else magnusSubwordCoeff v a) →
      ∀ v, magnusSubwordCoeff v (kill k a⁻¹) = if k ∈ v then 0 else magnusSubwordCoeff v a⁻¹ := by
    intro a ha v
    suffices H : ∀ n, ∀ v : List X, v.length = n →
        magnusSubwordCoeff v (kill k a⁻¹) = if k ∈ v then 0 else magnusSubwordCoeff v a⁻¹ from H _ v rfl
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hn
      rcases eq_or_ne v [] with rfl | hv
      · simp [magnusCoeff_nil]
      rw [_root_.map_inv, magnusCoeff_inv hv, magnusCoeff_inv hv]
      have hterm : ∀ i ∈ Finset.range v.length,
          magnusSubwordCoeff (v.take (i + 1)) (kill k a) *
            magnusSubwordCoeff (v.drop (i + 1)) (kill k a)⁻¹ =
          if k ∈ v then 0 else
            magnusSubwordCoeff (v.take (i + 1)) a * magnusSubwordCoeff (v.drop (i + 1)) a⁻¹ := by
        intro i hi
        have hd : (v.drop (i + 1)).length < n := by
          rw [List.length_drop]
          have := List.length_pos_of_ne_nil hv
          omega
        rw [ha, ← _root_.map_inv, ih _ hd _ rfl]
        by_cases hk : k ∈ v
        · rw [if_pos hk]
          rw [← List.take_append_drop (i + 1) v, List.mem_append] at hk
          rcases hk with hk | hk <;> simp [hk]
        · rw [if_neg hk, if_neg fun h => hk (List.mem_of_mem_take h),
            if_neg fun h => hk (List.mem_of_mem_drop h)]
      rw [Finset.sum_congr rfl hterm]
      split_ifs <;> simp
  induction g using FreeGroup.induction_on generalizing v with
  | C1 => rcases eq_or_ne v [] with rfl | hv <;> simp [magnusCoeff_nil, magnusCoeff_one, *]
  | of x =>
    change magnusSubwordCoeff v (kill k (of x)) = if k ∈ v then 0 else magnusSubwordCoeff v (of x)
    rcases eq_or_ne v [] with rfl | hv
    · simp [magnusCoeff_nil]
    simp only [kill, lift_apply_of]
    split_ifs with hx hk hk
    · exact magnusCoeff_one hv
    · rw [magnusCoeff_one hv, magnusCoeff_of, if_neg hv, if_neg]
      rintro rfl
      exact hk (by simp [hx])
    · rw [magnusCoeff_of, if_neg hv, if_neg]
      rintro rfl
      exact hx (List.mem_singleton.1 hk).symm
    · rfl
  | inv_of x h => exact hinv _ h v
  | mul a b ha hb => exact hmul a b ha hb v

/-- The condition on `d` passes to the killed words. -/
theorem DvdSubindices.kill {d : ℤ} {w : X → FreeGroup X} {I : List X} (H : DvdSubindices d w I)
    (k : X) : DvdSubindices d (fun i => FreeGroup.kill k (w i)) I := by
  intro v i hv
  simp only [magnusCoeff_kill]
  split_ifs
  · exact dvd_zero d
  · exact H v i hv

omit [DecidableEq X] in
/-- The condition on `d` is invariant under rotation. -/
theorem DvdSubindices.of_isRotated {d : ℤ} {w : X → FreeGroup X} {I I' : List X}
    (H : DvdSubindices d w I) (h : I ~r I') : DvdSubindices d w I' := by
  rintro v i ⟨h2, K, hK, hKI, hKr⟩
  obtain ⟨K', hK', hK'K⟩ := List.exists_sublist_isRotated hK h
  refine H v i ⟨h2, K', hK', ?_, hK'K.trans hKr⟩
  rw [hK'K.perm.length_eq, h.perm.length_eq]
  exact hKI

/-- The numbers of the words are invariant under rotation modulo the indeterminacy, for the
sequences with at most `n + 1` entries. -/
def IsRotationSymmetric (w : X → FreeGroup X) (n : ℕ) : Prop :=
  ∀ (d : ℤ) (u : List X) (a j : X), u.length + 1 ≤ n → DvdSubindices d w (a :: u ++ [j]) →
    d ∣ magnusSubwordCoeff (a :: u) (w j) - magnusSubwordCoeff (u ++ [j]) (w a)

omit [DecidableEq X] in
/-- An entry of a sequence can be rotated to the end. -/
theorem IsRotationSymmetric.dvd_magnusCoeff_sub {w : X → FreeGroup X} {n : ℕ}
    (hw : IsRotationSymmetric w n) {d : ℤ} (a b : List X) (k j : X)
    (hn : a.length + b.length + 1 ≤ n) (H : DvdSubindices d w (a ++ k :: b ++ [j])) :
    d ∣ magnusSubwordCoeff (a ++ k :: b) (w j) - magnusSubwordCoeff (b ++ j :: a) (w k) := by
  induction a generalizing b j with
  | nil => simpa using hw d b k j (by simpa using hn) H
  | cons x a ih =>
    have h1 := hw d (a ++ k :: b) x j (by simp at hn ⊢; omega) H
    have H' : DvdSubindices d w (a ++ k :: (b ++ [j]) ++ [x]) := by
      refine H.of_isRotated ?_
      simpa using List.IsRotated.cons_append_singleton (a := x) (l := a ++ k :: (b ++ [j]))
    have h2 := ih (b ++ [j]) x (by simp at hn ⊢; omega) H'
    simp only [List.append_assoc, List.cons_append] at h1 h2 ⊢
    simpa using dvd_add h1 h2

/-- **Congruences from killed words.** If the numbers of two families are invariant under
rotation and the families killed at `k` correspond, then for the sequences without repetition
with at most `n + 1` entries the indeterminacies have the same divisors and the numbers agree. -/
theorem milnor_congruence_of_kill {k : X} {w w' h : X → FreeGroup X} {n : ℕ}
    (hw : IsRotationSymmetric w n) (hw' : IsRotationSymmetric w' n)
    (hrel : ∀ i, (h i * FreeGroup.kill k (w i) * (h i)⁻¹)⁻¹ *
        lift (fun x => h x * of x * (h x)⁻¹) (FreeGroup.kill k (w' i)) ∈
      milnorRelations (fun i => FreeGroup.kill k (w i)) n)
    (d : ℤ) (u : List X) (j : X) (hn : u.length ≤ n) (hnd : (u ++ [j]).Nodup) :
    (DvdSubindices d w (u ++ [j]) ↔ DvdSubindices d w' (u ++ [j])) ∧
      (DvdSubindices d w (u ++ [j]) →
        d ∣ magnusSubwordCoeff u (w' j) - magnusSubwordCoeff u (w j)) := by
  have hcong : ∀ (u : List X) (j : X), u.length ≤ n → (u ++ [j]).Nodup →
      DvdSubindices d w (u ++ [j]) → DvdSubindices d w' (u ++ [j]) →
      d ∣ magnusSubwordCoeff u (w' j) - magnusSubwordCoeff u (w j) := by
    intro u j hn hnd H H'
    have hfree : ∀ (v : List X) (i : X), v.length ≤ n → k ∉ v → DvdSubindices d w (v ++ [i]) →
        d ∣ magnusSubwordCoeff v (w' i) - magnusSubwordCoeff v (w i) := by
      intro v i hvn hkv Hv
      have := (milnor_congruence hrel v i hvn).2 (Hv.kill k)
      rwa [magnusCoeff_kill, magnusCoeff_kill, if_neg hkv, if_neg hkv] at this
    by_cases hk : k ∈ u
    · obtain ⟨a, b, rfl⟩ := List.append_of_mem hk
      have hrot : a ++ k :: b ++ [j] ~r (b ++ j :: a) ++ [k] := by
        have h0 : a ++ k :: b ++ [j] = (a ++ [k]) ++ (b ++ [j]) := by simp
        have h1 : (b ++ j :: a) ++ [k] = (b ++ [j]) ++ (a ++ [k]) := by simp
        rw [h0, h1]
        exact List.isRotated_append
      have hk' : k ∉ b ++ j :: a := by
        have := hrot.perm.nodup_iff.1 hnd
        exact fun hmem => (List.nodup_append.1 this).2.2 k hmem k (by simp) rfl
      have hlen : a.length + b.length + 1 ≤ n := by simp at hn; omega
      have h1 := hw.dvd_magnusCoeff_sub a b k j hlen H
      have h2 := hw'.dvd_magnusCoeff_sub a b k j hlen H'
      have h3 := hfree (b ++ j :: a) k (by simp at hn ⊢; omega) hk' (H.of_isRotated hrot)
      have := dvd_add (dvd_sub h2 h1) h3
      rwa [show ∀ p q r s : ℤ, p - q - (r - s) + (q - s) = p - r from
        fun p q r s => by ring] at this
    · exact hfree u j hn hk H
  suffices H : ∀ l, ∀ (u : List X) (j : X), u.length = l → l ≤ n → (u ++ [j]).Nodup →
      (DvdSubindices d w (u ++ [j]) ↔ DvdSubindices d w' (u ++ [j])) by
    have := H _ u j rfl hn hnd
    exact ⟨this, fun h0 => hcong u j hn hnd h0 (this.mp h0)⟩
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    intro u j hu hl hnd
    have hlt : ∀ {v : List X} {i : X}, IsRotatedSubindex (u ++ [j]) (v ++ [i]) →
        v.length < l ∧ (v ++ [i]).Nodup := by
      rintro v i ⟨-, K, hKs, hK, hKr⟩
      refine ⟨?_, hKr.perm.nodup_iff.1 (hKs.nodup hnd)⟩
      have := hKr.perm.length_eq
      simp at hK this
      omega
    constructor
    · intro H v i hv
      obtain ⟨hv', hvnd⟩ := hlt hv
      have Hv := H.of_isRotatedSubindex hv
      have h1 := hcong v i (hv'.le.trans hl) hvnd Hv
        ((ih _ hv' v i rfl (hv'.le.trans hl) hvnd).mp Hv)
      simpa using dvd_add h1 (H v i hv)
    · intro H v i hv
      obtain ⟨hv', hvnd⟩ := hlt hv
      have Hv := H.of_isRotatedSubindex hv
      have h1 := hcong v i (hv'.le.trans hl) hvnd
        ((ih _ hv' v i rfl (hv'.le.trans hl) hvnd).mpr Hv) Hv
      simpa using dvd_sub (H v i hv) h1

end

variable {α β : Type u} [DecidableEq α] {H : Type v} [Group H]

/-- **Killing a meridian.** In a group in which the meridian `k` is killed and which has Milnor's
presentation for the other meridians, let the second family be conjugate to the first, the pair
of the killed meridian and its longitude included. Then the killed words correspond modulo the
relations. -/
theorem exists_conj_mul_mem_milnorRelations_kill {k : α} {ι : β → α}
    {p : FreeGroup α →* FreeGroup β}
    (hι : ∀ b, p (of (ι b)) = of b) (hpk : p (of k) = 1) (hιk : ∀ i, i ≠ k → ∃ b, ι b = i)
    (hk : ∀ b, ι b ≠ k)
    {f f' : FreeGroup α →* H} {l l' g : α → H} (hfk : f (of k) = 1)
    (hab : Function.Bijective (Abelianization.map (f.comp (FreeGroup.map ι))))
    (hlift : HasTorusLifting (f.comp (FreeGroup.map ι)) (l ∘ ι))
    (hg : ∀ i, f' (of i) = g i * f (of i) * (g i)⁻¹ ∧ l' i = g i * l i * (g i)⁻¹)
    {w w' : α → FreeGroup α} {n : ℕ}
    (hl : ∀ i, (f (w i))⁻¹ * l i ∈ (⊤ : Subgroup H).lowerCentralSeries n)
    (hl' : ∀ i, (f' (w' i))⁻¹ * l' i ∈ (⊤ : Subgroup H).lowerCentralSeries n) :
    ∃ h : α → FreeGroup α, ∀ i, (h i * kill k (w i) * (h i)⁻¹)⁻¹ *
        lift (fun x => h x * of x * (h x)⁻¹) (kill k (w' i)) ∈
      milnorRelations (fun i => kill k (w i)) n := by
  let f₀ := f.comp (FreeGroup.map ι)
  have hmp : (FreeGroup.map ι).comp p = kill k := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [MonoidHom.comp_apply, kill, lift_apply_of]
    split_ifs with hi
    · rw [hi, hpk, _root_.map_one]
    · obtain ⟨b, rfl⟩ := hιk i hi
      rw [hι, map.of]
  have hfp : f₀.comp p = f := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [f₀, MonoidHom.comp_apply]
    rw [← MonoidHom.comp_apply (FreeGroup.map ι), hmp, kill, lift_apply_of]
    split_ifs with hi
    · rw [hi, hfk, _root_.map_one]
    · rfl
  choose h₀ hh₀ using fun i => exists_mk_map_eq_mk_of_bijective hab n (g i)
  let π := QuotientGroup.mk' ((⊤ : Subgroup H).lowerCentralSeries n)
  let θ := lift fun b => h₀ (ι b) * of b * (h₀ (ι b))⁻¹
  have hθ : ((π.comp f₀).comp θ).comp p = π.comp f' := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    simp only [MonoidHom.comp_apply]
    by_cases hi : i = k
    · subst hi
      rw [hpk, _root_.map_one, _root_.map_one, _root_.map_one, (hg i).1, hfk, mul_one,
        mul_inv_cancel, _root_.map_one]
    · obtain ⟨b, rfl⟩ := hιk i hi
      simp only [hι, θ, lift_apply_of, _root_.map_mul, _root_.map_inv, (hg (ι b)).1]
      rw [show π (f₀ (h₀ (ι b))) = π (g (ι b)) from hh₀ (ι b)]
      simp [f₀]
  have hfp' : ∀ x, f₀ (p x) = f x := DFunLike.congr_fun hfp
  have hl₀ : ∀ i, π (f (w i)) = π (l i) := fun i => QuotientGroup.eq.2 (hl i)
  have hl₀' : ∀ i, π (f' (w' i)) = π (l' i) := fun i => QuotientGroup.eq.2 (hl' i)
  have hmem : ∀ i, (h₀ i * p (w i) * (h₀ i)⁻¹)⁻¹ * θ (p (w' i)) ∈
      milnorRelations (fun b => p (w (ι b))) n := by
    intro i
    refine comap_lowerCentralSeries_le_milnorRelations hab hlift (fun b => ?_) ?_
    · change (f₀ (p (w (ι b))))⁻¹ * l (ι b) ∈ _
      rw [hfp']
      exact hl (ι b)
    rw [Subgroup.mem_comap, ← QuotientGroup.eq_one_iff]
    have h1 : π (f₀ (θ (p (w' i)))) = π (g i) * π (l i) * (π (g i))⁻¹ := by
      rw [← MonoidHom.comp_apply, ← MonoidHom.comp_apply, ← MonoidHom.comp_apply, hθ,
        MonoidHom.comp_apply, hl₀', (hg i).2, _root_.map_mul, _root_.map_mul, _root_.map_inv]
    change π (f₀ ((h₀ i * p (w i) * (h₀ i)⁻¹)⁻¹ * θ (p (w' i)))) = 1
    simp only [_root_.map_mul, _root_.map_inv, h1, hfp', hl₀]
    rw [show π (f₀ (h₀ i)) = π (g i) from hh₀ i, inv_mul_cancel]
  refine ⟨fun i => FreeGroup.map ι (h₀ i), fun i => ?_⟩
  have hmap : (milnorRelations (fun b => p (w (ι b))) n).map (FreeGroup.map ι) ≤
      milnorRelations (fun i => kill k (w i)) n := by
    rw [milnorRelations, Subgroup.map_sup, Subgroup.map_lowerCentralSeries]
    refine sup_le ((Subgroup.map_normalClosure_le _ _).trans ?_)
      ((Subgroup.lowerCentralSeries_mono n le_top).trans le_sup_right)
    refine (Subgroup.normalClosure_mono ?_).trans le_sup_left
    rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨ι b, by rw [map_commutatorElement, map.of, ← hmp]; rfl⟩
  have hcomm : (FreeGroup.map ι).comp θ = (lift fun x => FreeGroup.map ι (h₀ x) * of x *
      (FreeGroup.map ι (h₀ x))⁻¹).comp (FreeGroup.map ι) :=
    FreeGroup.ext_hom _ _ fun b => by simp [θ]
  have h2 := hmap (Subgroup.mem_map_of_mem _ (hmem i))
  rw [show kill k (w i) = FreeGroup.map ι (p (w i)) from (DFunLike.congr_fun hmp _).symm,
    show kill k (w' i) = FreeGroup.map ι (p (w' i)) from (DFunLike.congr_fun hmp _).symm,
    ← MonoidHom.comp_apply (lift _), ← hcomm, MonoidHom.comp_apply]
  simpa only [_root_.map_mul, _root_.map_inv] using h2

end FreeGroup
