/-
Shortest vanishing cycles do not touch themselves.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafPlaneLocal
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafStep

/-!
# Shortest vanishing cycles

A loop in a leaf that does not close in the leaf plane, but is a limit of loops that do, is a
*vanishing cycle*.  It is cut into small steps.  If a vanishing cycle has as few steps as possible,
then the loops close to it touch themselves only where they must: otherwise they could be cut into
two loops with fewer steps, and one of these would vanish in the limit, too.

## Main definitions

* `HasChain R n a b`: a chain of `n` steps of the relation `R` leads from `a` to `b`.
* `IsLink γ r ρ s l p q a b`: a step in the leaf plane `p` that is a limit of short paths in the
  leaf planes `q j`.
* `NoVanishing F γ r ρ s n`: no vanishing cycle has `n` steps.

## Main results

* `eventually_not_isStep`: the loops close to a shortest vanishing cycle do not touch themselves.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

/-! ### Chains -/

section Chain

variable {α : Type*} {R : α → α → Prop} {m n : ℕ} {a b c : α}

/-- A chain of `n` steps of the relation `R` leads from `a` to `b`. -/
def HasChain (R : α → α → Prop) (n : ℕ) (a b : α) : Prop :=
  ∃ x : ℕ → α, x 0 = a ∧ x n = b ∧ ∀ i < n, R (x i) (x (i + 1))

theorem HasChain.single (h : R a b) : HasChain R 1 a b :=
  ⟨fun i => if i = 0 then a else b, rfl, rfl, fun i hi => by
    obtain rfl := Nat.lt_one_iff.1 hi
    exact h⟩

theorem HasChain.trans (h : HasChain R m a b) (h' : HasChain R n b c) : HasChain R (m + n) a c := by
  obtain ⟨x, rfl, rfl, hx⟩ := h
  obtain ⟨y, hy, rfl, hy'⟩ := h'
  refine ⟨fun i => if i ≤ m then x i else y (i - m), by simp, ?_, fun i hi => ?_⟩
  · beta_reduce
    split_ifs with h
    · obtain rfl : n = 0 := by omega
      exact hy.symm
    · rw [Nat.add_sub_cancel_left]
  · beta_reduce
    rcases lt_trichotomy i m with h | rfl | h
    · rw [if_pos h.le, if_pos (by omega)]
      exact hx i h
    · rw [if_pos le_rfl, if_neg (by omega), Nat.add_sub_cancel_left, ← hy]
      exact hy' 0 (by omega)
    · rw [if_neg (by omega), if_neg (by omega), Nat.sub_add_comm h.le]
      exact hy' (i - m) (by omega)

theorem HasChain.of_fun {x : ℕ → α} {i j : ℕ} (hij : i ≤ j)
    (h : ∀ k, i ≤ k → k < j → R (x k) (x (k + 1))) : HasChain R (j - i) (x i) (x j) :=
  ⟨fun k => x (i + k), rfl, congrArg x (by omega), fun k hk => h (i + k) (by omega) (by omega)⟩

end Chain

variable {T : Type*} [MetricSpace T] {Y : Type u} [MetricSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {γ : C(T, Y)} {r ρ s v w ε : ℝ} {J : Type*} {l : Filter J} {p : ℂ → Y}
  {q : J → ℂ → Y}

/-- Limits of steps are steps. -/
theorem exists_isStep_of_tendsto [CompactSpace Y] [l.NeBot] (hS : IsCoorientation F S)
    (hε : IsBoxSize S ε) (hr : 0 < r) (hrε : r < ε) (hρ : 0 < ρ) (hvw : v < w) (hv : v ≤ 1)
    (hp : IsLeafPlane F p) (hq : ∀ j, IsLeafPlane F (q j)) {c : ℂ} {x b : J → ℂ} {y : Y}
    (hx : Tendsto (fun j => q j (x j)) l (𝓝 (p c))) (hb : Tendsto (fun j => q j (b j)) l (𝓝 y))
    (h : ∀ᶠ j in l, IsStep γ r ρ (q j) v (x j) (b j)) :
    ∃ d, p d = y ∧ IsStep γ r ρ p w c d := by
  have : (comap ((↑) : {j // IsStep γ r ρ (q j) v (x j) (b j)} → J) l).NeBot :=
    comap_coe_neBot_of_le_principal (le_principal_iff.2 h)
  choose u hu δ hδ using fun j : {j // IsStep γ r ρ (q j) v (x j) (b j)} => j.2
  have hv0 : 0 < v := by
    obtain ⟨j⟩ := (comap ((↑) : {j // IsStep γ r ρ (q j) v (x j) (b j)} → J) l).nonempty_of_neBot
    exact ((hδ j).pos hr).trans (hu j)
  obtain ⟨w', hvw', hw'⟩ := exists_between hvw
  obtain ⟨θ, hθ, H⟩ := exists_isSmallPath_of_close γ hr hρ hv0 hvw'
  obtain ⟨j, d, hd, hdj⟩ := (exists_path_of_tendsto hS hε hrε (hx.comp tendsto_comap)
    (hb.comp tendsto_comap) (δ := fun j => (δ j).map (hq j).continuous)
    (fun j => (hq j).isLeafMap.comp (δ j).continuous)
    (fun j t u' => ((hδ j t).1 u').trans_le (mul_le_of_le_one_left hr.le ((hu j).le.trans hv)))
    hθ).exists
  obtain ⟨z, e, he⟩ := hp.exists_lift (Leafwise.path d hd)
  have he' : ∀ t, p (e t) = d t := fun t => (Leafwise.of F).injective (he t)
  refine ⟨z, by simpa using he' 1, w', hw', e, H _ _ _ _ _ _ (δ j) e
    ((hδ j).mono hr (hu j).le) fun t => ⟨t, ?_⟩⟩
  rw [he']
  exact hdj t

/-! ### Vanishing cycles -/

/-- The points `a.1`, `b.1` of the leaf plane `p` are joined by a step, which is a limit of short
paths between the points `a.2 j`, `b.2 j` of the leaf planes `q j`. -/
def IsLink (γ : C(T, Y)) (r ρ s : ℝ) (l : Filter J) (p : ℂ → Y) (q : J → ℂ → Y)
    (a b : ℂ × (J → ℂ)) : Prop :=
  IsStep γ r ρ p 1 a.1 b.1 ∧ (∀ᶠ j in l, IsNear (q j) s (a.2 j) (b.2 j)) ∧
    Tendsto (fun j => q j (b.2 j)) l (𝓝 (p b.1))

/-- No vanishing cycle of the foliation `F` has `n` steps: if a chain of `n` steps in a leaf plane
is a limit of chains that close up, and if its ends have the same image, then it closes up, too. -/
def NoVanishing (F : CodimensionFoliation 3 1 Y) (γ : C(T, Y)) (r ρ s : ℝ) (n : ℕ) : Prop :=
  ∀ (J : Type) (l : Filter J) [l.NeBot] (p : ℂ → Y) (q : J → ℂ → Y), IsLeafPlane F p →
    (∀ j, IsLeafPlane F (q j)) → ∀ a b : ℂ × (J → ℂ),
      Tendsto (fun j => q j (a.2 j)) l (𝓝 (p a.1)) → HasChain (IsLink γ r ρ s l p q) n a b →
        p a.1 = p b.1 → (∀ᶠ j in l, IsNear (q j) s (a.2 j) (b.2 j)) → a.1 = b.1

theorem IsLink.mono {l' : Filter J} (hl : l' ≤ l) {a b : ℂ × (J → ℂ)}
    (h : IsLink γ r ρ s l p q a b) : IsLink γ r ρ s l' p q a b :=
  ⟨h.1, h.2.1.filter_mono hl, h.2.2.mono_left hl⟩

/-- **Shortest vanishing cycles do not touch themselves.**  Let `c` be a vanishing cycle with `m`
steps, and suppose that none has fewer steps.  Then two points of the closed chains close to it are
not joined by two steps of size less than `v < 1`, unless they are so by their places in the chain.
-/
theorem eventually_not_isStep [CompactSpace Y] (hS : IsCoorientation F S) (hε : IsBoxSize S ε)
    (hr : 0 < r) (hrε : r < ε) (hrs : r ≤ s) (hρ : 0 < ρ) (hv : v < 1) {J : Type} {l : Filter J}
    {q : J → ℂ → Y} (hp : IsLeafPlane F p) (hq : ∀ j, IsLeafPlane F (q j)) {m : ℕ}
    (hm : ∀ n < m, NoVanishing F γ r ρ s n) {c : ℕ → ℂ} {x : ℕ → J → ℂ}
    (hx : ∀ i ≤ m, Tendsto (fun j => q j (x i j)) l (𝓝 (p (c i))))
    (hc : ∀ i < m, IsLink γ r ρ s l p q (c i, x i) (c (i + 1), x (i + 1)))
    (h0 : p (c 0) = p (c m)) (hne : c 0 ≠ c m) :
    ∀ᶠ j in l, IsNear (q j) s (x 0 j) (x m j) → ∀ i ≤ m, ∀ k ≤ m, i + 3 ≤ k → k + 3 ≤ i + m →
      ∀ b, IsStep γ r ρ (q j) v (x i j) b → ¬ IsStep γ r ρ (q j) v (x k j) b := by
  have key : ∀ i ≤ m, ∀ k ≤ m, i + 3 ≤ k → k + 3 ≤ i + m → ∀ᶠ j in l,
      IsNear (q j) s (x 0 j) (x m j) →
        ∀ b, IsStep γ r ρ (q j) v (x i j) b → ¬ IsStep γ r ρ (q j) v (x k j) b := by
    intro i hi k hk hik hki
    by_contra h
    let G : Set J := {j | IsNear (q j) s (x 0 j) (x m j) ∧
      ∃ b, IsStep γ r ρ (q j) v (x i j) b ∧ IsStep γ r ρ (q j) v (x k j) b}
    have hG : (l ⊓ 𝓟 G).NeBot :=
      frequently_mem_iff_neBot.1 <| (not_eventually.1 h).mono fun j hj => by
        push Not at hj
        exact hj
    choose! b hb using fun j (hj : j ∈ G) => hj.2
    have hU : (Ultrafilter.of (l ⊓ 𝓟 G) : Filter J) ≤ l := (Ultrafilter.of_le _).trans inf_le_left
    have hUG : G ∈ (Ultrafilter.of (l ⊓ 𝓟 G) : Filter J) :=
      le_principal_iff.1 ((Ultrafilter.of_le _).trans inf_le_right)
    set U := Ultrafilter.of (l ⊓ 𝓟 G)
    -- the points where the chains touch themselves have limits in the leaf plane
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun j => q j (b j)) (by simp)
    have hy' : Tendsto (fun j => q j (b j)) U (𝓝 y) := hy
    have hbi : ∀ᶠ j in (U : Filter J), IsStep γ r ρ (q j) v (x i j) (b j) :=
      mem_of_superset hUG fun j hj => (hb j hj).1
    have hbk : ∀ᶠ j in (U : Filter J), IsStep γ r ρ (q j) v (x k j) (b j) :=
      mem_of_superset hUG fun j hj => (hb j hj).2
    obtain ⟨d, hd, hid⟩ := exists_isStep_of_tendsto hS hε hr hrε hρ hv hv.le hp hq
      ((hx i hi).mono_left hU) hy' hbi
    obtain ⟨d', hd', hkd⟩ := exists_isStep_of_tendsto hS hε hr hrε hρ hv hv.le hp hq
      ((hx k hk).mono_left hU) hy' hbk
    have hnear : ∀ {j a b}, IsStep γ r ρ (q j) v a b → IsNear (q j) s a b := fun h =>
      (h.isNear hr).mono ((mul_le_of_le_one_left hr.le hv.le).trans hrs)
    have hc' : ∀ n < m, IsLink γ r ρ s U p q (c n, x n) (c (n + 1), x (n + 1)) := fun n hn =>
      (hc n hn).mono hU
    have h1 : IsLink γ r ρ s U p q (d, b) (c i, x i) :=
      ⟨hid.symm, hbi.mono fun j h => (hnear h).symm, (hx i hi).mono_left hU⟩
    have h2 : IsLink γ r ρ s U p q (c k, x k) (d', b) :=
      ⟨hkd, hbk.mono fun j h => hnear h, by rwa [hd']⟩
    obtain rfl : d = d' := hm (1 + (k - i) + 1) (by omega) J U p q hp hq (d, b) (d', b)
      (by rwa [hd]) (((HasChain.single h1).trans (.of_fun (x := fun n => (c n, x n)) (by omega)
        fun n _ hn => hc' n (by omega))).trans (.single h2)) (hd.trans hd'.symm)
      (.of_forall fun j => .refl _ (hr.trans_le hrs) _)
    have h3 : IsLink γ r ρ s U p q (c i, x i) (d, b) :=
      ⟨hid, hbi.mono fun j h => hnear h, by rwa [hd]⟩
    have h4 : IsLink γ r ρ s U p q (d, b) (c k, x k) :=
      ⟨hkd.symm, hbk.mono fun j h => (hnear h).symm, (hx k hk).mono_left hU⟩
    exact hne (hm (i - 0 + 1 + 1 + (m - k)) (by omega) J U p q hp hq (c 0, x 0) (c m, x m)
      ((hx 0 (Nat.zero_le m)).mono_left hU) ((((HasChain.of_fun (x := fun n => (c n, x n))
        (by omega) fun n _ hn => hc' n (by omega)).trans (.single h3)).trans (.single h4)).trans
          (.of_fun (x := fun n => (c n, x n)) hk fun n _ hn => hc' n hn)) h0
            (mem_of_superset hUG fun j hj => hj.1))
  have := (eventually_all_finset (Finset.range (m + 1))).2 fun i hi =>
    (eventually_all_finset (Finset.range (m + 1))).2 fun k hk =>
      eventually_imp_distrib_left.2 fun h1 => eventually_imp_distrib_left.2 fun h2 =>
        key i (Finset.mem_range_succ_iff.1 hi) k (Finset.mem_range_succ_iff.1 hk) h1 h2
  filter_upwards [this] with j hj hn i hi k hk h1 h2
  exact hj i (Finset.mem_range_succ_iff.2 hi) k (Finset.mem_range_succ_iff.2 hk) h1 h2 hn

end FurtherProofs.GraphManifold
