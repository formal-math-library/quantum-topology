/-
The ends of a block of a graph manifold with a taut foliation.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.BlockFunctions
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafElliptic
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlaces
import Mathlib.Algebra.Order.Group.Action.End

/-!
# The ends of a block

The group of a block acts on the leaves of a taut foliation in the universal cover.  If the fibre
does not alternate, then all ends of the block have a common line of leaves, or at least two of them
are vertical: if there is at most one vertical end, no element moves a leaf that the fibre fixes
upwards.  So each orbit of such leaves has finitely many members between two given leaves.

## Main results

* `GraphManifold.forall_not_isVertical`: a block has not exactly one vertical end.
* `GraphManifold.IsFreeModulo.exists_isLine_or_isVertical`: a common line or two vertical ends.
-/

open Function FurtherProofs.GraphManifold.LeafOrder

universe u

namespace FurtherProofs.GraphManifold

variable {L : Type u} [PartialOrder L] [IsLeafOrder L]

/-- Finitely many points of an antichain separate two given points. -/
theorem LeafOrder.finite_separating {S : Set L} (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ a < b) (x y : L) :
    {w ∈ S | ¬ (Above w x ↔ Above w y)}.Finite := by
  induction IsLeafOrder.joined x y with
  | refl => simp
  | @tail b c _ h ih =>
    refine (ih.union (t := {w ∈ S | ¬ (Above w b ↔ Above w c)}) ?_).subset fun w hw => ?_
    · have key {w} (hw : ¬ (Above w b ↔ Above w c)) : b ≤ w ∧ w < c ∨ c ≤ w ∧ w < b := by
        by_cases hb : Above w b
        · exact .inr (le_and_lt_of_cmp h.symm (fun hc => hw (iff_of_true hb hc)) hb)
        · exact .inl (le_and_lt_of_cmp h hb (by_contra fun hc => hw (iff_of_false hb hc)))
      refine Set.Subsingleton.finite fun v hv w hw => ?_
      have hvw : Cmp v w := by
        rcases key hv.2 with h₁ | h₁ <;> rcases key hw.2 with h₂ | h₂
        exacts [cmp_of_mem_Icc ⟨h₁.1, h₁.2.le⟩ ⟨h₂.1, h₂.2.le⟩,
          absurd (h₁.1.trans_lt h₁.2) (h₂.1.trans_lt h₂.2).not_gt,
          absurd (h₁.1.trans_lt h₁.2) (h₂.1.trans_lt h₂.2).not_gt,
          cmp_of_mem_Icc ⟨h₁.1, h₁.2.le⟩ ⟨h₂.1, h₂.2.le⟩]
      exact hvw.elim (fun h => h.eq_or_lt.resolve_right (hS v hv.1 w hw.1))
        fun h => (h.eq_or_lt.resolve_right (hS w hw.1 v hv.1)).symm
    · by_cases h' : Above w x ↔ Above w b
      exacts [.inr ⟨hw.1, fun h'' => hw.2 (h'.trans h'')⟩, .inl ⟨hw.1, h'⟩]

variable {K : Type u} [Group K] {z : K} {l : List K} {ρ : K →* (L ≃o L)} {x : L}

/-- If a block has no vertical end, then no element of its group moves a point that the fibre fixes
upwards. -/
theorem not_lt_of_forall_not_isVertical (hz : ∀ g, Commute g z)
    (hfix : ∀ g x, ρ z x = x → ρ g x = x → ∃ n : ℕ, n ≠ 0 ∧ g ^ n ∈ Subgroup.zpowers z)
    (hl : Subgroup.closure (insert z {g | g ∈ l}) = ⊤) (hv : ∀ s ∈ l, ¬ IsVertical (ρ z) (ρ s))
    (g : K) (hx : ρ z x = x) : ¬ x < ρ g x := by
  have hg : ρ g ∈ Subgroup.closure (ρ '' insert z {g | g ∈ l}) := by
    rw [← MonoidHom.map_closure, hl]
    exact ⟨g, trivial, rfl⟩
  refine not_lt_of_mem_closure (h := ρ z) ?_ ?_ _ hg x hx
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨(hz s).map ρ, fun x hx => ?_⟩
    rcases hs with rfl | hs
    · rw [hx]
      exact ⟨fun h => h.ne rfl, fun h => h.ne rfl⟩
    · exact not_nested_of_not_isVertical (hv s hs) hx
  · intro g hg w hw hgw x hx hlt
    rw [← MonoidHom.map_closure] at hg
    obtain ⟨k, -, rfl⟩ := hg
    obtain ⟨n, hn, m, hm⟩ := hfix k w hw hgw
    have h₁ : (ρ k ^ n) x = x := by
      rw [← map_pow, ← hm, map_zpow]
      exact (MulAction.stabilizer (L ≃o L) x).zpow_mem hx m
    have h₂ := LeafOrder.pow_le_pow hlt.le (Nat.one_le_iff_ne_zero.2 hn)
    rw [h₁, pow_one] at h₂
    exact hlt.not_ge h₂

/-- A block has not exactly one vertical end. -/
theorem forall_not_isVertical (hz : ∀ g, Commute g z)
    (hfix : ∀ g x, ρ z x = x → ρ g x = x → ∃ n : ℕ, n ≠ 0 ∧ g ^ n ∈ Subgroup.zpowers z)
    (hl : Subgroup.closure (insert z {g | g ∈ l}) = ⊤)
    (hA : ∀ s ∈ l.prod :: l, ¬ Alternates (ρ s)) [DecidablePred fun s => IsVertical (ρ z) (ρ s)]
    (hv : (l.prod :: l).countP (fun s => IsVertical (ρ z) (ρ s)) < 2) :
    ∀ s ∈ l.prod :: l, ¬ IsVertical (ρ z) (ρ s) := by
  -- the other ends generate the group as well
  have key {r : List K} {s : K} (hr : ∀ t ∈ r, ¬ IsVertical (ρ z) (ρ t)) (hs : ¬ Alternates (ρ s))
      (hrs : Subgroup.closure (insert z {g | g ∈ r}) = ⊤) : ¬ IsVertical (ρ z) (ρ s) := by
    rintro (⟨x, hx, h | h⟩ | h)
    · exact not_lt_of_forall_not_isVertical hz hfix hrs hr s hx h
    · refine not_lt_of_forall_not_isVertical hz hfix hrs hr s⁻¹ hx ?_
      rw [map_inv]
      exact (ρ s).lt_symm_apply.2 h
    · exact hs h
  by_cases hall : ∀ s ∈ l, ¬ IsVertical (ρ z) (ρ s)
  · exact List.forall_mem_cons.2 ⟨key hall (hA _ List.mem_cons_self) hl, hall⟩
  push Not at hall
  obtain ⟨s, hs, hsv⟩ := hall
  obtain ⟨l₁, l₂, h⟩ := List.append_of_mem hs
  have hr : ∀ t ∈ l.prod :: (l₁ ++ l₂), ¬ IsVertical (ρ z) (ρ t) := by
    set p : K → Bool := fun s => IsVertical (ρ z) (ρ s) with hp
    have hl' : l.countP p = l₁.countP p + (l₂.countP p + 1) := by
      rw [h, List.countP_append, List.countP_cons_of_pos (p := p) (decide_eq_true hsv)]
    rw [List.countP_cons, hl'] at hv
    refine List.forall_mem_cons.2 ⟨fun h' => ?_, List.forall_mem_append.2 ⟨fun t ht h' => ?_,
      fun t ht h' => ?_⟩⟩
    · rw [if_pos (decide_eq_true h')] at hv
      omega
    all_goals
      have := List.countP_pos_iff (p := p) |>.2 ⟨t, ht, decide_eq_true h'⟩
      omega
  refine absurd hsv (key hr (hA s (List.mem_cons_of_mem _ hs)) (top_le_iff.1 ?_))
  set S := Subgroup.closure (insert z {g | g ∈ l.prod :: (l₁ ++ l₂)})
  have hS {t} (ht : t ∈ l.prod :: (l₁ ++ l₂)) : t ∈ S := Subgroup.subset_closure (.inr ht)
  rw [← hl, Subgroup.closure_le]
  rintro t (rfl | ht)
  · exact Subgroup.subset_closure (.inl rfl)
  rw [Set.mem_ofPred_eq, h, List.mem_append, List.mem_cons] at ht
  rcases ht with ht | rfl | ht
  · exact hS (by simp [ht])
  · have h₁ : t = l₁.prod⁻¹ * l.prod * l₂.prod⁻¹ := by simp [h, mul_assoc]
    rw [h₁]
    exact S.mul_mem (S.mul_mem (S.inv_mem (S.list_prod_mem fun t ht => hS (by simp [ht])))
      (hS List.mem_cons_self)) (S.inv_mem (S.list_prod_mem fun t ht => hS (by simp [ht])))
  · exact hS (by simp [ht])

/-- **A block without vertical ends keeps a line.** -/
theorem IsFreeModulo.exists_isLine (hK : IsFreeModulo z l) (hz : ∀ g, Commute g z)
    (hfix : ∀ g x, ρ z x = x → ρ g x = x → ∃ n : ℕ, n ≠ 0 ∧ g ^ n ∈ Subgroup.zpowers z)
    (hP : ∀ x, ρ z x = x → ρ l.prod x ≠ x) (hh : ¬ Alternates (ρ z))
    (hv : ∀ s ∈ l.prod :: l, ¬ IsVertical (ρ z) (ρ s)) :
    ∃ J, IsLine J ∧ ∀ g x, ρ g x ∈ J ↔ x ∈ J := by
  classical
  obtain ⟨J, hJ, hPJ, hzJ, hJz⟩ :=
    exists_isLine_of_not_isVertical ((hz l.prod).map ρ) hP hh (hv _ List.mem_cons_self)
  obtain ⟨y, hy⟩ := hJ.nonempty
  refine ⟨J, hJ, fun g => apply_mem_iff hJ hzJ hJz ((hz g).map ρ) hy fun w hw => ?_⟩
  let _ : MulAction K L := .compHom L ρ
  have hz' (v : MulAction.orbit K w) : ρ z v = v := by
    obtain ⟨_, g, rfl⟩ := v
    exact (DFunLike.congr_fun ((hz g).map ρ) w).symm.trans (congrArg (ρ g) hw)
  have hmap (g x) (v : MulAction.orbit K w) :
      Above ((g • v : MulAction.orbit K w) : L) (ρ g x) ↔ Above (v : L) x := above_map (ρ g)
  have hanti (a) (ha : a ∈ MulAction.orbit K w) (b) (hb : b ∈ MulAction.orbit K w) : ¬ a < b := by
    obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K (⟨a, ha⟩ : MulAction.orbit K w) ⟨b, hb⟩
    rw [show b = ρ k a from (congrArg Subtype.val hk).symm]
    exact not_lt_of_forall_not_isVertical hz hfix hK.closure_eq
      (fun s hs => hv s (List.mem_cons_of_mem _ hs)) k (hz' ⟨a, ha⟩)
  let χ (x : L) (v : MulAction.orbit K w) : ℤ := if Above (v : L) x then 1 else 0
  have hχ (x x' : L) : (χ x - χ x').HasFiniteSupport := by
    refine ((finite_separating hanti x x').preimage Subtype.val_injective.injOn).subset
      fun v hv => ⟨v.2, fun h => hv ?_⟩
    simp [χ, h]
  have hχ' {x x' : L} {v v' : MulAction.orbit K w} :
      χ x v = χ x' v' ↔ (Above (v : L) x ↔ Above (v' : L) x') := by
    simp only [χ]
    split_ifs with h₁ h₂ h₂ <;> simp [h₁, h₂]
  have hχg (g : K) (v) : χ (ρ g⁻¹ y) v = χ y (g • v) := by
    rw [← hχ'.2 (hmap g (ρ g⁻¹ y) v)]
    simp
  have hl (s) (hs : s ∈ l) : ∃ u : MulAction.orbit K w → ℤ, (∀ v, u (s • v) = u v) ∧
      (χ y - u).HasFiniteSupport := by
    obtain ⟨x, hx⟩ := exists_forall_above_iff (hv s (List.mem_cons_of_mem _ hs))
    exact ⟨χ x, fun v => hχ'.2 ((hx _ (hz' (s • v))).trans (hmap s x v)), hχ y x⟩
  have hP' (v) : χ y (l.prod • v) = χ y v := hχ'.2 <|
    (above_iff_of_mem_line hJ hJz hy ((hPJ y).2 hy) (hz' _)).trans (hmap l.prod y v)
  have h := hK.apply_smul_eq (fun v => Subtype.ext (hz' v))
    (fun g v h => hfix g v (hz' v) (congrArg Subtype.val h))
    (fun g => by simp only [← hχg]; exact hχ (ρ g⁻¹ y) y) hl hP' g⁻¹ ⟨w, MulAction.mem_orbit_self w⟩
  rw [← hχg, inv_inv] at h
  exact hχ'.1 h.symm

omit [IsLeafOrder L] in
/-- If the fibre and another element have a common fixed point, then a power of the latter is a
power of the fibre. -/
theorem exists_pow_mem_zpowers (hz : ∀ g, Commute g z) (hz1 : ∀ n : ℕ, n ≠ 0 → z ^ n ≠ 1)
    (hN : ∀ f : Lattice →* K, Injective f → ∀ x, ∃ v, ρ (f v) x ≠ x) (g : K) (x : L)
    (hx : ρ z x = x) (hgx : ρ g x = x) : ∃ n : ℕ, n ≠ 0 ∧ g ^ n ∈ Subgroup.zpowers z := by
  by_contra! h
  let f : Lattice →* K := .mk' (fun v => g ^ v.toAdd 0 * z ^ v.toAdd 1) fun v w => by
    rw [toAdd_mul, Pi.add_apply, Pi.add_apply, zpow_add, zpow_add]
    exact ((hz g).zpow_zpow _ _).mul_mul_mul_comm _ _
  have hf : Injective f := (injective_iff_map_eq_one f).2 fun v hv => by
    have h₁ : g ^ v.toAdd 0 = z ^ (-v.toAdd 1) := by
      rw [zpow_neg]
      exact eq_inv_of_mul_eq_one_left hv
    have h₂ : v.toAdd 0 = 0 := by
      by_contra h₂
      have h₃ : g ^ v.toAdd 0 ∈ Subgroup.zpowers z := ⟨_, h₁.symm⟩
      refine h _ (Int.natAbs_ne_zero.2 h₂) ?_
      rcases Int.natAbs_eq (v.toAdd 0) with h₄ | h₄ <;> rw [h₄] at h₃
      · rwa [zpow_natCast] at h₃
      · rwa [zpow_neg, inv_mem_iff, zpow_natCast] at h₃
    have h₃ : v.toAdd 1 = 0 := by
      by_contra h₃
      refine hz1 _ (Int.natAbs_ne_zero.2 h₃) (pow_natAbs_eq_one.2 ?_)
      rw [← inv_eq_one, ← zpow_neg, ← h₁, h₂, zpow_zero]
    exact Multiplicative.toAdd.injective (funext (Fin.forall_fin_two.2 ⟨h₂, h₃⟩))
  obtain ⟨v, hv⟩ := hN f hf x
  refine hv ?_
  have hmem {k : K} (hk : ρ k x = x) (n : ℤ) : ρ (k ^ n) x = x := by
    rw [map_zpow]
    exact (MulAction.stabilizer (L ≃o L) x).zpow_mem hk n
  rw [MonoidHom.mk'_apply, map_mul, RelIso.mul_apply, hmem hx, hmem hgx]

/-- **The ends of a block.** -/
theorem IsFreeModulo.exists_isLine_or_isVertical (hK : IsFreeModulo z l) (hz : ∀ g, Commute g z)
    (htor : ∀ (g : K) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1) (hz1 : z ≠ 1)
    (hlast : ∀ n : ℕ, l.prod ^ n ∈ Subgroup.zpowers z → n = 0)
    (hN : ∀ f : Lattice →* K, Injective f → ∀ x, ∃ v, ρ (f v) x ≠ x) (hh : ¬ Alternates (ρ z))
    (hA : ∀ s ∈ l.prod :: l, ¬ Alternates (ρ s)) [DecidablePred fun s => IsVertical (ρ z) (ρ s)] :
    (∃ J, IsLine J ∧ ∀ g x, ρ g x ∈ J ↔ x ∈ J) ∨
      2 ≤ (l.prod :: l).countP fun s => IsVertical (ρ z) (ρ s) := by
  have hfix := exists_pow_mem_zpowers hz (fun n hn h => hz1 (htor z n hn h)) hN
  refine or_iff_not_imp_right.2 fun hv => hK.exists_isLine hz hfix (fun x hx hPx => ?_) hh
    (forall_not_isVertical hz hfix hK.closure_eq hA (not_le.1 hv))
  obtain ⟨n, hn, h⟩ := hfix _ x hx hPx
  exact hn (hlast n h)

end FurtherProofs.GraphManifold
