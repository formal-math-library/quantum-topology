/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.AlcoveTower

/-!
# Filtrations by cells

When the strata of a filtration are made of cells, with a bijective component of the differential
for each facet, and the groups of the vertices are identified with one group by classes that
extend to the whole space, the normal form of a cellular complex identifies all cells with that
group.  A second filtration that maps injectively, with images cut out cell by cell from those
at the vertices, then has a complex of invariants as the complex of its strata.

## Main results

* `KTheory.SkeletalTower.shift`: the tower in higher degrees.
* `KTheory.SkeletalTower.IsCellDecomposition.exists_cellNormalForm`: the cells of the first
  filtration.
* `KTheory.SkeletalTower.IsCellDecomposition.exists_isCellComplex`: the complex of the second.
* `Verlinde.AlcoveComplex.eq_or_eq_of_isCell_insert`: an edge has two ends.
-/

open Verlinde.AlcoveComplex

namespace KTheory.SkeletalTower

universe u v w

variable {A : ℕ → ℕ → Type u} {S : ℕ → ℕ → Type v} [∀ p j, AddCommGroup (A p j)]
  [∀ p j, AddCommGroup (S p j)]

/-- The tower in the degrees from `c` on. -/
def shift (T : SkeletalTower A S) (c : ℕ) :
    SkeletalTower (fun p j => A p (c + j)) (fun p j => S p (c + j)) where
  inclusion p j := T.inclusion p (c + j)
  restriction p j := T.restriction p (c + j)
  boundary p j := T.boundary p (c + j)
  bijective_zero j := T.bijective_zero (c + j)
  exact_skeleton p j := T.exact_skeleton p (c + j)
  exact_below p j := T.exact_below p (c + j)
  exact_stratum p j := T.exact_stratum p (c + j)

/-- The differential of the complex of the strata squares to zero. -/
theorem differential_differential (T : SkeletalTower A S) (p j : ℕ) (x : S p (j + 2)) :
    T.differential (p + 1) j (T.differential p (j + 1) x) = 0 := by
  show T.boundary (p + 1) j
    (T.inclusion (p + 1) (j + 1) (T.boundary p (j + 1) (T.inclusion p (j + 2) x))) = 0
  rw [(T.exact_stratum p (j + 1) _).2 ⟨_, rfl⟩, map_zero]

/-- Evaluation at the only index is bijective. -/
theorem bijective_eval {U : Type*} [Subsingleton U] {F : U → Type*} (a : U) :
    Function.Bijective fun f : ∀ b, F b => f a :=
  ⟨fun f g h => funext fun b => by obtain rfl := Subsingleton.elim a b; exact h,
    fun y => ⟨fun b => Subsingleton.elim a b ▸ y, rfl⟩⟩

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {E : Finset ι → ℕ → Type w}
  [∀ P a, AddCommGroup (E P a)]

open Classical in
/-- The strata of dimension `p` are the families over the cells with `N - p` walls, and the
differential has a component for each facet only. -/
structure IsCellDecomposition (T : SkeletalTower A S) (V : Finset ι → Prop) (N : ℕ)
    (pr : ∀ p j P, S p j →+ E P j) (D : ∀ j R P, E R (j + 1) →+ E P j) : Prop where
  /-- The components determine a class. -/
  ext : ∀ {p j}, p ≤ N → ∀ x : S p j, (∀ P, V P → P.card + p = N → pr p j P x = 0) → x = 0
  /-- Every family of components occurs. -/
  exists_family : ∀ {p j}, p ≤ N → ∀ c : ∀ P, E P j,
    ∃ x : S p j, ∀ P, V P → P.card + p = N → pr p j P x = c P
  /-- The components of the differential belong to the facets. -/
  differential : ∀ {p j} x P, V P → P.card + (p + 1) = N →
    pr (p + 1) j P (T.differential p j x) =
      ∑ i ∈ Pᶜ.filter (fun i => V (insert i P)),
        D j (insert i P) P (pr p (j + 1) (insert i P) x)

variable {T : SkeletalTower A S} {V : Finset ι → Prop} {N : ℕ}
  {pr : ∀ p j P, S p j →+ E P j} {D : ∀ j R P, E R (j + 1) →+ E P j}

omit [Fintype ι] in
/-- A component at a family with one member. -/
theorem component_single {R Q P : Finset ι} {a : ℕ} (h : Q = R) (y : E R (a + 1)) :
    D a Q P (Pi.single (M := fun P => E P (a + 1)) R y Q) = D a R P y := by
  subst h
  rw [Pi.single_eq_same]

/-- **Cells from extensions by zero.**  A tower has a cell decomposition when the components give
the strata as products, every cell has a map into its stratum that is a section of its component,
and the differential of such a class has components at the cells on its boundary only. -/
theorem isCellDecomposition_of_extend {T : SkeletalTower A S}
    (hbij : ∀ {p j}, p ≤ N →
      Function.Bijective fun (x : S p j) (c : {c : Finset ι // V c ∧ c.card + p = N}) =>
        pr p j c.1 x)
    (ext : ∀ {p} j {c}, V c → c.card + p = N → E c j →+ S p j)
    (hself : ∀ {p j c} (hc : V c) (h : c.card + p = N) y, pr p j c (ext j hc h y) = y)
    (hother : ∀ {p j r c} (hr : V r) (h : r.card + p = N), V c → c.card + p = N → r ≠ c →
      ∀ y, pr p j c (ext j hr h y) = 0)
    (hdiff : ∀ {p j r c} (hr : V r) (h : r.card + p = N), V c → c.card + (p + 1) = N →
      ∀ [Decidable (c ⊆ r)] y, pr (p + 1) j c (T.differential p j (ext (j + 1) hr h y)) =
        if c ⊆ r then D j r c y else 0) :
    T.IsCellDecomposition V N pr D := by
  classical
  refine ⟨fun hp x hx => (hbij hp).1 (funext fun c => (hx c.1 c.2.1 c.2.2).trans
    (map_zero (pr _ _ c.1)).symm), fun {p j} hp f => ?_, fun {p j} x c hc hcard => ?_⟩
  · obtain ⟨x, hx⟩ := (hbij (j := j) hp).2 fun c => f c.1
    exact ⟨x, fun c hc hcard => congrFun hx ⟨c, hc, hcard⟩⟩
  have hx : x = ∑ r : {r : Finset ι // V r ∧ r.card + p = N},
      ext (j + 1) r.2.1 r.2.2 (pr p (j + 1) r.1 x) :=
    (hbij (by omega)).1 (funext fun r' => by
      simp only [map_sum]
      rw [Finset.sum_eq_single r'
        (fun r _ hne => hother r.2.1 r.2.2 r'.2.1 r'.2.2 (fun e => hne (Subtype.ext e)) _)
        (fun h => absurd (Finset.mem_univ r') h), hself])
  conv_lhs => rw [hx, map_sum, map_sum, Finset.sum_congr rfl fun r _ =>
    hdiff r.2.1 r.2.2 hc hcard _]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun i hi => ⟨insert i c, (Finset.mem_filter.1 hi).2, by
      rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 (Finset.mem_filter.1 hi).1)]
      omega⟩)
    (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.subset_insert i c⟩)
    (fun a ha b hb h => ?_) (fun r hr => ?_) (fun i hi => rfl)
  · have h' : insert a c = insert b c := congrArg Subtype.val h
    have : a ∈ insert b c := h' ▸ Finset.mem_insert_self a c
    exact (Finset.mem_insert.1 this).resolve_right
      (Finset.mem_compl.1 (Finset.mem_filter.1 ha).1)
  · have hcr := (Finset.mem_filter.1 hr).2
    obtain ⟨i, hi, he⟩ : ∃ i ∉ c, insert i c = r.1 := by
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (show (r.1 \ c).card = 1 by
        rw [Finset.card_sdiff_of_subset hcr]
        have := r.2.2
        omega)
      refine ⟨i, (Finset.mem_sdiff.1 (hi ▸ Finset.mem_singleton_self i : i ∈ r.1 \ c)).2, ?_⟩
      rw [Finset.insert_eq, ← hi, Finset.sdiff_union_of_subset hcr]
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_compl.2 hi, he ▸ r.2.1⟩, Subtype.ext he⟩

namespace IsCellDecomposition

/-- The components of the differential square to zero. -/
theorem square (hT : T.IsCellDecomposition V N pr D) (hV : IsFaceSystem V N) {P : Finset ι}
    {i j : ι} (hi : i ∉ P) (hj : j ∉ P) (hij : i ≠ j) (hR : V (insert i (insert j P))) (b : ℕ)
    (y : E (insert i (insert j P)) (b + 2)) :
    D b (insert i P) P (D (b + 1) (insert i (insert j P)) (insert i P) y) +
      D b (insert j P) P (D (b + 1) (insert i (insert j P)) (insert j P) y) = 0 := by
  classical
  have hR' : V (insert j (insert i P)) := by rwa [Finset.insert_comm]
  have hcard : (insert i (insert j P)).card = P.card + 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hi, hij]), Finset.card_insert_of_notMem hj]
  have hle := hV.card_le hR
  obtain ⟨p, hp⟩ : ∃ p, P.card + 2 + p = N := ⟨N - (P.card + 2), by omega⟩
  obtain ⟨x, hx⟩ := hT.exists_family (p := p) (j := b + 2) (by omega)
    (Pi.single (M := fun P => E P (b + 2)) (insert i (insert j P)) y)
  have hmid : ∀ k ∈ Pᶜ.filter (fun k => V (insert k P)),
      pr (p + 1) (b + 1) (insert k P) (T.differential p (b + 1) x) =
        ∑ l ∈ (insert k P)ᶜ.filter (fun l => V (insert l (insert k P))),
          D (b + 1) (insert l (insert k P)) (insert k P)
            (Pi.single (M := fun P => E P (b + 2)) (insert i (insert j P)) y
              (insert l (insert k P))) := by
    intro k hk
    obtain ⟨hk', hVk⟩ := Finset.mem_filter.1 hk
    have hck := Finset.card_insert_of_notMem (Finset.mem_compl.1 hk')
    rw [hT.differential x _ hVk (by omega)]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨hl', hVl⟩ := Finset.mem_filter.1 hl
    rw [hx _ hVl (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hl')]; omega)]
  have hone : ∀ {k l : ι}, k ∉ P → l ∉ P → k ≠ l → V (insert l (insert k P)) →
      insert l (insert k P) = insert i (insert j P) →
      pr (p + 1) (b + 1) (insert k P) (T.differential p (b + 1) x) =
        D (b + 1) (insert i (insert j P)) (insert k P) y := by
    intro k l hk hl hkl hVkl heq
    rw [hmid k (Finset.mem_filter.2 ⟨Finset.mem_compl.2 hk, hV.antitone hVkl⟩),
      Finset.sum_eq_single l, component_single heq]
    · intro l' hl' hne
      rw [Pi.single_eq_of_ne, map_zero]
      intro e
      refine hne ?_
      have : l' ∈ insert l (insert k P) := by rw [heq, ← e]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 this with h | h
      · exact h
      · exact absurd h (Finset.mem_compl.1 (Finset.mem_filter.1 hl').1)
    · intro h
      exact (h (Finset.mem_filter.2 ⟨Finset.mem_compl.2 (by simp [hl, hkl.symm]), hVkl⟩)).elim
  have h := congrArg (pr (p + 2) b P) (T.differential_differential p b x)
  rw [map_zero, hT.differential (p := p + 1) _ P (hV.antitone (hV.antitone hR)) (by omega),
    Finset.sum_eq_add i j hij (fun k hk hne => ?_)
      (fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_compl.2 hi, hV.antitone hR'⟩)).elim)
      (fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_compl.2 hj, hV.antitone hR⟩)).elim),
    hone hi hj hij hR' (Finset.insert_comm _ _ _), hone hj hi hij.symm hR rfl] at h
  · exact h
  · rw [hmid k hk, Finset.sum_eq_zero fun l hl => ?_, map_zero]
    rw [Pi.single_eq_of_ne, map_zero]
    intro e
    have : k ∈ insert i (insert j P) := by
      rw [← e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    simp only [Finset.mem_insert] at this
    rcases this with h | h | h
    · exact hne.1 h
    · exact hne.2 h
    · exact Finset.mem_compl.1 (Finset.mem_filter.1 hk).1 h

variable {M : Type*} [AddCommGroup M] {t : ∀ P a, M →+ E P a} {s : Finset ι → ι → ℤ}
  {ε : Finset ι → ℤ}

/-- **Normal form of the cells.** -/
theorem exists_cellNormalForm (hT : T.IsCellDecomposition V N pr D) (hV : IsFaceSystem V N)
    (hs : IsSign s) (hε : ∀ P, ε P * ε P = 1)
    (sign_edge : ∀ {P : Finset ι} {a b : ι}, a ∉ P → b ∉ P → a ≠ b → V (insert a P) →
      V (insert b P) → P.card + 1 = N → s P a * ε (insert a P) = -(s P b * ε (insert b P)))
    (two_ends : ∀ {P : Finset ι} {a b i : ι}, a ∉ P → b ∉ P → a ≠ b → V (insert a P) →
      V (insert b P) → P.card + 1 = N → i ∉ P → V (insert i P) → i = a ∨ i = b)
    (ht : ∀ {P a}, V P → P.card = N → N ≤ a → Even a → Function.Bijective (t P a))
    (bijective : ∀ {P i a}, i ∉ P → V (insert i P) → Function.Bijective (D a (insert i P) P))
    (cocycle : ∀ a m, ∃ x : S 0 (a + 1),
      (∀ v, V v → v.card = N → pr 0 (a + 1) v x = t v (a + 1) m) ∧ T.differential 0 a x = 0) :
    ∃ e : ∀ P a, M →+ E P a,
      (∀ P a, V P → N ≤ a + (N - P.card) → Even (a + (N - P.card)) →
        Function.Bijective (e P a)) ∧
      (∀ P a, V P → P.card = N → N ≤ a → Even a → ∀ m, e P a m = ε P • t P a m) ∧
      ∀ P i a, i ∉ P → V (insert i P) → N ≤ a + (N - P.card) → Even (a + (N - P.card)) → ∀ m,
        D a (insert i P) P (e (insert i P) (a + 1) m) = s P i • e P a m := by
  classical
  have main : ∀ n, N ≤ n ∧ Even n → ∃ e : ∀ P, M →+ ∀ a : {a // a + N = n + P.card}, E P a,
      (∀ P, V P → Function.Bijective (e P)) ∧
      (∀ P, V P → P.card = N → ∀ m a, e P m a = ε P • t P a m) ∧
      ∀ P i, i ∉ P → V (insert i P) → ∀ m (b : ℕ) (hb : b + N = n + P.card)
        (hb' : b + 1 + N = n + (insert i P).card),
        D b (insert i P) P (e (insert i P) m ⟨b + 1, hb'⟩) = s P i • e P m ⟨b, hb⟩ := by
    rintro n ⟨hn, heven⟩
    have hsub : ∀ P : Finset ι, Subsingleton {a // a + N = n + P.card} :=
      fun P => ⟨fun a b => Subtype.ext (by have := a.2; have := b.2; omega)⟩
    let D' : ∀ R P : Finset ι, (∀ a : {a // a + N = n + R.card}, E R a) →+
        ∀ a : {a // a + N = n + P.card}, E P a := fun R P =>
      { toFun := fun x b => if h : b.1 + 1 + N = n + R.card then D b R P (x ⟨b.1 + 1, h⟩) else 0
        map_zero' := funext fun b => by
          split_ifs
          · exact map_zero _
          · rfl
        map_add' := fun x y => funext fun b => by
          simp only [Pi.add_apply]
          split_ifs
          · exact map_add _ _ _
          · exact (add_zero _).symm }
    have hD' : ∀ {R P : Finset ι} (x : ∀ a : {a // a + N = n + R.card}, E R a)
        (b : {a // a + N = n + P.card}) (h : b.1 + 1 + N = n + R.card),
        D' R P x b = D b R P (x ⟨b.1 + 1, h⟩) := fun x b h => dif_pos h
    obtain ⟨e, he₁, he₂, he₃⟩ := exists_normalForm
      (S := fun P => ∀ a : {a // a + N = n + P.card}, E P a) (D := D')
      (t := fun P => AddMonoidHom.mk' (fun m a => t P a m) fun x y => funext fun a => map_add _ x y)
      hV hs hε sign_edge
      (fun P hP hcard => by
        have ha : n + N = n + P.card := by omega
        have := hsub P
        refine (Function.Bijective.of_comp_iff' (bijective_eval
          (F := fun a : {a // a + N = n + P.card} => E P a) ⟨n, ha⟩) _).1 ?_
        exact ht hP hcard hn heven)
      (fun {P i} hi hP => by
        have hc := Finset.card_insert_of_notMem hi
        obtain ⟨a, ha⟩ : ∃ a, a + N = n + P.card := ⟨n + P.card - N, by omega⟩
        have h' : a + 1 + N = n + (insert i P).card := by omega
        have := hsub P
        have := hsub (insert i P)
        refine (Function.Bijective.of_comp_iff' (bijective_eval
          (F := fun a : {a // a + N = n + P.card} => E P a) ⟨a, ha⟩) _).1 ?_
        rw [show ((fun f : ∀ a : {a // a + N = n + P.card}, E P a => f ⟨a, ha⟩) ∘
            D' (insert i P) P) = fun x => D a (insert i P) P (x ⟨a + 1, h'⟩) from
          funext fun x => hD' x ⟨a, ha⟩ h']
        exact (bijective hi hP).comp (bijective_eval
          (F := fun a : {a // a + N = n + (insert i P).card} => E (insert i P) a) ⟨a + 1, h'⟩))
      (fun {P i j} hi hj hij hR x => funext fun b => by
        have hci := Finset.card_insert_of_notMem hi
        have hcj := Finset.card_insert_of_notMem hj
        have hcr := Finset.card_insert_of_notMem (show i ∉ insert j P by simp [hi, hij])
        have hb := b.2
        have h1 : b.1 + 1 + N = n + (insert i P).card := by omega
        have h2 : b.1 + 1 + N = n + (insert j P).card := by omega
        have h3 : b.1 + 1 + 1 + N = n + (insert i (insert j P)).card := by omega
        simp only [Pi.add_apply, Pi.zero_apply]
        rw [hD' _ b h1, hD' _ b h2, hD' x ⟨b.1 + 1, h1⟩ h3, hD' x ⟨b.1 + 1, h2⟩ h3]
        exact hT.square hV hi hj hij hR b.1 _)
      (fun {P a b} ha hb hab hPa hPb hN m => funext fun c => by
        have hca := Finset.card_insert_of_notMem ha
        have hcb := Finset.card_insert_of_notMem hb
        have hc := c.2
        simp only [Pi.add_apply, Pi.zero_apply]
        rw [hD' _ c (by omega), hD' _ c (by omega)]
        obtain ⟨x, hx, hdx⟩ := cocycle c.1 m
        have h := congrArg (pr 1 c.1 P) hdx
        rw [map_zero, hT.differential x P (hV.antitone hPa) (by omega), Finset.sum_eq_add a b hab
          (fun k hk hne => ?_)
          (fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_compl.2 ha, hPa⟩)).elim)
          (fun h => (h (Finset.mem_filter.2 ⟨Finset.mem_compl.2 hb, hPb⟩)).elim),
          hx _ hPa (by omega), hx _ hPb (by omega)] at h
        · exact h
        · obtain ⟨hk', hVk⟩ := Finset.mem_filter.1 hk
          exact absurd (two_ends ha hb hab hPa hPb hN (Finset.mem_compl.1 hk') hVk) (by
            simp only [not_or]
            exact hne))
    refine ⟨e, he₁, fun P hP hcard m a => congrFun (he₂ P hP hcard m) a,
      fun P i hi hP m b hb hb' => ?_⟩
    have := congrFun (he₃ P i hi hP m) ⟨b, hb⟩
    rwa [hD' _ ⟨b, hb⟩ hb'] at this
  choose en hen₁ hen₂ hen₃ using main
  let e : ∀ P a, M →+ E P a := fun P a =>
    if h : (N ≤ a + (N - P.card) ∧ Even (a + (N - P.card))) ∧ P.card ≤ N then
      (Pi.evalAddMonoidHom (fun b : {b // b + N = a + (N - P.card) + P.card} => E P b)
        ⟨a, by omega⟩).comp (en _ h.1 P)
    else 0
  have key : ∀ n (hn : N ≤ n ∧ Even n) P a (ha : a + N = n + P.card), P.card ≤ N → ∀ m,
      e P a m = en n hn P m ⟨a, ha⟩ := by
    intro n hn P a ha hP m
    obtain rfl : n = a + (N - P.card) := by omega
    exact DFunLike.congr_fun (dif_pos ⟨hn, hP⟩) m
  refine ⟨e, fun P a hP hN he => ?_, fun P a hP hcard hN he m => ?_,
    fun P i a hi hP hN he m => ?_⟩
  · have hle := hV.card_le hP
    have ha : a + N = a + (N - P.card) + P.card := by omega
    have : Subsingleton {b // b + N = a + (N - P.card) + P.card} :=
      ⟨fun b c => Subtype.ext (by have := b.2; have := c.2; omega)⟩
    rw [show ⇑(e P a) = (fun f => f ⟨a, ha⟩) ∘ en _ ⟨hN, he⟩ P from
      funext fun m => key _ ⟨hN, he⟩ P a ha hle m]
    exact (bijective_eval (F := fun b : {b // b + N = a + (N - P.card) + P.card} => E P b) _).comp
      (hen₁ _ ⟨hN, he⟩ P hP)
  · rw [key a ⟨hN, he⟩ P a (by omega) hcard.le m]
    exact hen₂ a ⟨hN, he⟩ P hP hcard m _
  · have hc := Finset.card_insert_of_notMem hi
    have hle := hV.card_le hP
    rw [key _ ⟨hN, he⟩ (insert i P) (a + 1) (by omega) hle,
      key _ ⟨hN, he⟩ P a (by omega) (by omega)]
    exact hen₃ _ ⟨hN, he⟩ P i hi hP m a (by omega) (by omega)

section Invariants

variable {A' : ℕ → ℕ → Type*} {S' : ℕ → ℕ → Type*} [∀ p j, AddCommGroup (A' p j)]
  [∀ p j, AddCommGroup (S' p j)] {T' : SkeletalTower A' S'} {Λ : Type*}
  {Mi : Finset ι → Submodule ℤ (Λ →₀ ℤ)} {t : ∀ P a, (Λ →₀ ℤ) →+ E P a}
  {s : Finset ι → ι → ℤ} {ε : Finset ι → ℤ} {e : ∀ P a, (Λ →₀ ℤ) →+ E P a}
  {im : ∀ _ Q : Finset ι, ∀ a, AddSubgroup (E Q a)}

omit [Fintype ι] in
/-- A subgroup is the image of a submodule by a map and by its multiple by a unit. -/
theorem map_eq_of_smul {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (Q : Submodule ℤ X)
    {f g : X →+ Y} {u : ℤ} (hu : u * u = 1) (h : ∀ x, f x = u • g x) :
    Q.toAddSubgroup.map f = Q.toAddSubgroup.map g := by
  ext y
  simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨u • x, Q.smul_mem u hx, by rw [map_zsmul, h]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨u • x, Q.smul_mem u hx, by rw [h, map_zsmul, smul_smul, hu, one_smul]⟩

omit [Fintype ι] in
/-- The images at the cells are those of the subgroups by the normal form. -/
theorem im_eq_map (hV : IsFaceSystem V N) (hs : IsSign s) (hε : ∀ P, ε P * ε P = 1)
    (he₂ : ∀ P a, V P → P.card = N → N ≤ a → Even a → ∀ m, e P a m = ε P • t P a m)
    (he₃ : ∀ P i a, i ∉ P → V (insert i P) → N ≤ a + (N - P.card) → Even (a + (N - P.card)) →
      ∀ m, D a (insert i P) P (e (insert i P) (a + 1) m) = s P i • e P a m)
    (im_facet : ∀ {P Q : Finset ι} {i : ι} {a : ℕ}, P ⊆ Q → i ∉ Q → V (insert i Q) →
      N ≤ a + (N - Q.card) → Even (a + (N - Q.card)) →
      (im P (insert i Q) (a + 1)).map (D a (insert i Q) Q) = im P Q a)
    (im_vertex : ∀ {P v : Finset ι} {a : ℕ}, P ⊆ v → V v → v.card = N → N ≤ a → Even a →
      im P v a = (Mi P).toAddSubgroup.map (t v a))
    {P : Finset ι} : ∀ (k : ℕ) (Q : Finset ι) (a : ℕ), Q.card + k = N → P ⊆ Q → V Q →
      N ≤ a + k → Even (a + k) → im P Q a = (Mi P).toAddSubgroup.map (e Q a)
  | 0, Q, a, hk, hPQ, hQ, hN, he => by
    simp only [add_zero] at hk hN he
    rw [im_vertex hPQ hQ hk hN he,
      map_eq_of_smul _ (hε Q) (he₂ Q a hQ hk hN he)]
  | k + 1, Q, a, hk, hPQ, hQ, hN, he => by
    obtain ⟨i, hi, hQi⟩ := hV.exists_facet hQ (by omega)
    have hc := Finset.card_insert_of_notMem hi
    have hN' : N ≤ a + (N - Q.card) := by omega
    have he' : Even (a + (N - Q.card)) := by rwa [show N - Q.card = k + 1 by omega]
    rw [← im_facet hPQ hi hQi hN' he', im_eq_map hV hs hε he₂ he₃ im_facet im_vertex k (insert i Q)
      (a + 1) (by omega) (hPQ.trans (Finset.subset_insert i Q)) hQi (by omega)
      (by rwa [show a + 1 + k = a + (k + 1) by omega]), AddSubgroup.map_map]
    exact map_eq_of_smul _ (hs.mul_self Q i) (he₃ Q i a hi hQi hN' he')

/-- **The complex of a filtration cut out by invariants.**  A filtration that maps injectively
to one with cells, commuting with the differentials, with image cut out cell by cell from the
subgroups `Mi P` at the vertices, has their complex as the complex of its strata in high
degrees. -/
theorem exists_isCellComplex (hT : T.IsCellDecomposition V N pr D) (hV : IsFaceSystem V N)
    (hs : IsSign s) (hε : ∀ P, ε P * ε P = 1)
    (he₁ : ∀ P a, V P → N ≤ a + (N - P.card) → Even (a + (N - P.card)) →
      Function.Bijective (e P a))
    (he₂ : ∀ P a, V P → P.card = N → N ≤ a → Even a → ∀ m, e P a m = ε P • t P a m)
    (he₃ : ∀ P i a, i ∉ P → V (insert i P) → N ≤ a + (N - P.card) → Even (a + (N - P.card)) →
      ∀ m, D a (insert i P) P (e (insert i P) (a + 1) m) = s P i • e P a m)
    (im_facet : ∀ {P Q : Finset ι} {i : ι} {a : ℕ}, P ⊆ Q → i ∉ Q → V (insert i Q) →
      N ≤ a + (N - Q.card) → Even (a + (N - Q.card)) →
      (im P (insert i Q) (a + 1)).map (D a (insert i Q) Q) = im P Q a)
    (im_vertex : ∀ {P v : Finset ι} {a : ℕ}, P ⊆ v → V v → v.card = N → N ≤ a → Even a →
      im P v a = (Mi P).toAddSubgroup.map (t v a))
    (hodd : ∀ {P a}, V P → Odd (a + (N - P.card)) → ∀ x : E P a, x = 0)
    (hbot : ∀ P, ¬V P → Mi P = ⊥) (res : ∀ p j, S' p j →+ S p j)
    (hd : ∀ {p j}, p + 1 ≤ N → ∀ x : S' p (j + 1),
      res (p + 1) j (T'.differential p j x) = T.differential p j (res p (j + 1) x))
    (hinj : ∀ {p} j, p ≤ N → Function.Injective (res p j))
    (hrange : ∀ {p j}, p ≤ N → ∀ y : S p j,
      y ∈ (res p j).range ↔ ∀ P, V P → P.card + p = N → pr p j P y ∈ im P P j)
    {c : ℕ} (hc : N ≤ c) (hce : Even c) :
    ∃ proj : ∀ p j, S' p (c + j) →+ (Finset ι → Λ →₀ ℤ),
      (T'.shift c).IsCellComplex N Mi s proj ∧
      ∀ {j}, Even (N + j) → V ∅ → ∀ x,
        e ∅ (c + j) (proj N j x ∅) = pr N (c + j) ∅ (res N (c + j) x) := by
  classical
  have hpar : ∀ {P : Finset ι} {p j}, P.card + p = N → Even (p + j) →
      N ≤ c + j + (N - P.card) ∧ Even (c + j + (N - P.card)) := fun {P p j} h he =>
    ⟨by omega, by
      rw [show c + j + (N - P.card) = c + (p + j) by omega]
      exact hce.add he⟩
  have himage : ∀ {P : Finset ι} {p j}, V P → P.card + p = N → Even (p + j) →
      im P P (c + j) = (Mi P).toAddSubgroup.map (e P (c + j)) := fun {P p j} hP h he =>
    im_eq_map hV hs hε he₂ he₃ im_facet im_vertex p P (c + j) h subset_rfl hP (by omega) (by
      rw [show c + j + p = c + (p + j) by omega]
      exact hce.add he)
  let comp : ∀ P p j, S' p (c + j) →+ (Λ →₀ ℤ) := fun P p j =>
    if h : (V P ∧ P.card + p = N) ∧ Even (p + j) then
      (AddEquiv.ofBijective _ (he₁ P (c + j) h.1.1 (hpar h.1.2 h.2).1 (hpar h.1.2 h.2).2)
        ).symm.toAddMonoidHom.comp ((pr p (c + j) P).comp (res p (c + j)))
    else 0
  let proj : ∀ p j, S' p (c + j) →+ (Finset ι → Λ →₀ ℤ) := fun p j =>
    AddMonoidHom.mk' (fun x P => comp P p j x) fun x y => funext fun P => map_add _ x y
  have hcomp : ∀ {P : Finset ι} {p j}, V P → P.card + p = N → Even (p + j) → ∀ x,
      e P (c + j) (proj p j x P) = pr p (c + j) P (res p (c + j) x) := fun {P p j} hP h he x => by
    show e P (c + j) (comp P p j x) = _
    simp only [comp, dif_pos (show (V P ∧ P.card + p = N) ∧ Even (p + j) from ⟨⟨hP, h⟩, he⟩)]
    exact (AddEquiv.ofBijective _ (he₁ P (c + j) hP (hpar h he).1 (hpar h he).2)).apply_symm_apply _
  have hzero : ∀ {P : Finset ι} {p j} x, ¬((V P ∧ P.card + p = N) ∧ Even (p + j)) →
      proj p j x P = 0 := fun {P p j} x h => by
    show comp P p j x = 0
    simp only [comp, dif_neg h, AddMonoidHom.zero_apply]
  refine ⟨proj, ⟨fun {p j} hp hpj x => hinj _ hp ?_, fun {p j} hp hpj => ?_, fun {p j} hp x P => ?_,
    fun {p j} _ x P hP => ?_, fun {p j} hp hpj f hf hfc => ?_, fun {p j} hp x => ?_⟩,
    fun {j} hNj hV0 x => hcomp hV0 (by simp) hNj x⟩
  · rw [map_zero]
    refine hT.ext hp _ fun P hP h => hodd hP ?_ _
    rw [show c + j + (N - P.card) = c + (p + j) by omega]
    exact hce.add_odd hpj
  · refine (injective_iff_map_eq_zero _).2 fun x hx => hinj _ hp ?_
    rw [map_zero]
    refine hT.ext hp _ fun P hP h => ?_
    rw [← hcomp hP h hpj x, hx]
    exact map_zero _
  · by_cases h : (V P ∧ P.card + p = N) ∧ Even (p + j)
    · obtain ⟨m, hm, hm'⟩ := AddSubgroup.mem_map.1 (himage h.1.1 h.1.2 h.2 ▸
        (hrange hp _).1 ⟨x, rfl⟩ P h.1.1 h.1.2)
      rw [← hcomp h.1.1 h.1.2 h.2 x] at hm'
      rwa [← (he₁ P (c + j) h.1.1 (hpar h.1.2 h.2).1 (hpar h.1.2 h.2).2).1 hm']
    · rw [hzero x h]
      exact zero_mem _
  · by_contra h
    exact hP (hzero x fun h' => h h'.1.2)
  · have hcell : ∀ P, f P ≠ 0 → V P := fun P h => by
      by_contra hP
      exact h (by simpa [hbot P hP] using hf P)
    obtain ⟨y, hy⟩ := hT.exists_family (p := p) (j := c + j) hp fun P => e P (c + j) (f P)
    obtain ⟨x, hx⟩ := (hrange hp y).2 fun P hP h => by
      rw [himage hP h hpj, hy P hP h]
      exact AddSubgroup.mem_map_of_mem _ (hf P)
    refine ⟨x, funext fun P => ?_⟩
    by_cases h : (V P ∧ P.card + p = N) ∧ Even (p + j)
    · refine (he₁ P (c + j) h.1.1 (hpar h.1.2 h.2).1 (hpar h.1.2 h.2).2).1 ?_
      rw [hcomp h.1.1 h.1.2 h.2 x, hx, hy P h.1.1 h.1.2]
    · rw [hzero x h]
      by_contra hne
      exact h ⟨⟨hcell P (Ne.symm hne), hfc P (Ne.symm hne)⟩, hpj⟩
  · funext P
    by_cases h : (V P ∧ P.card + (p + 1) = N) ∧ Even (p + 1 + j)
    · obtain ⟨⟨hP, hcard⟩, he⟩ := h
      have he' : Even (p + (j + 1)) := by rwa [show p + (j + 1) = p + 1 + j by omega]
      refine (he₁ P (c + j) hP (hpar hcard he).1 (hpar hcard he).2).1 ?_
      show e P (c + j) (proj (p + 1) j (T'.differential p (c + j) x) P) = _
      rw [hcomp hP hcard he, hd hp, hT.differential _ P hP hcard, coboundary, map_sum]
      refine (Finset.sum_congr rfl fun i hi => ?_).trans (Finset.sum_filter_of_ne
        (p := fun i => V (insert i P)) fun i hi hne => ?_)
      · obtain ⟨hi', hVi⟩ := Finset.mem_filter.1 hi
        have hci := Finset.card_insert_of_notMem (Finset.mem_compl.1 hi')
        show D (c + j) (insert i P) P (pr p (c + (j + 1)) (insert i P) (res p (c + (j + 1)) x)) = _
        rw [← hcomp hVi (by omega) he' x, map_zsmul]
        exact he₃ P i (c + j) (Finset.mem_compl.1 hi') hVi (hpar hcard he).1 (hpar hcard he).2 _
      · by_contra hVi
        refine hne ?_
        rw [hzero x fun h => hVi h.1.1, smul_zero, map_zero]
    · rw [hzero _ h, coboundary, Finset.sum_eq_zero fun i hi => ?_]
      rw [hzero x, smul_zero]
      rintro ⟨⟨hVi, hci⟩, he⟩
      have := Finset.card_insert_of_notMem (Finset.mem_compl.1 hi)
      exact h ⟨⟨hV.antitone hVi, by omega⟩, by rwa [show p + 1 + j = p + (j + 1) by omega]⟩

end Invariants

end IsCellDecomposition

end KTheory.SkeletalTower

namespace Verlinde.AlcoveComplex

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)]

/-- An edge of a product of simplices has two ends only. -/
theorem eq_or_eq_of_isCell_insert {P : Finset (Σ j, Option (I j))} {a b i : Σ j, Option (I j)}
    (ha : a ∉ P) (hb : b ∉ P) (hab : a ≠ b) (hPa : IsCell (insert a P))
    (hPb : IsCell (insert b P)) (hN : P.card + 1 = ∑ j, Fintype.card (I j)) (hi : i ∉ P)
    (hPi : IsCell (insert i P)) : i = a ∨ i = b := by
  classical
  by_contra h
  obtain ⟨hia, hib⟩ := not_or.1 h
  have htot : Fintype.card (Σ j, Option (I j)) = ∑ j, Fintype.card (I j) + Fintype.card J := by
    simp [Fintype.card_sigma, Finset.sum_add_distrib]
  have hcol : ∀ {u v : Σ j, Option (I j)}, u ∉ P → v ∉ P → u ≠ v →
      ¬IsCell (insert u (insert v P)) := fun {u v} hu hv huv hc => by
    have := card_add_card_le hc
    rw [Finset.card_insert_of_notMem (by simp [hu, huv]), Finset.card_insert_of_notMem hv] at this
    omega
  have hfst : ∀ {u v : Σ j, Option (I j)}, u ∉ P → v ∉ P → u ≠ v → IsCell (insert u P) →
      IsCell (insert v P) → u.1 = v.1 := fun {u v} hu hv huv hcu hcv => by
    by_contra hne
    refine hcol hu hv huv (isCell_iff.2 fun k => ?_)
    rcases eq_or_ne k u.1 with rfl | hk
    · obtain ⟨z, hz⟩ := isCell_iff.1 hcu u.1
      refine ⟨z, ?_⟩
      simp only [Finset.mem_insert, not_or] at hz ⊢
      exact ⟨hz.1, fun e => hne (congrArg Sigma.fst e :), hz.2⟩
    · obtain ⟨z, hz⟩ := isCell_iff.1 hcv k
      refine ⟨z, ?_⟩
      simp only [Finset.mem_insert, not_or] at hz ⊢
      exact ⟨fun e => hk (congrArg Sigma.fst e :), hz.1, hz.2⟩
  refine hcol ha hb hab (isCell_iff.2 fun k => ?_)
  rcases eq_or_ne k i.1 with rfl | hk
  · exact ⟨i.2, by simp [hia, hib, hi]⟩
  · obtain ⟨z, hz⟩ := isCell_iff.1 hPa k
    refine ⟨z, ?_⟩
    simp only [Finset.mem_insert, not_or] at hz ⊢
    exact ⟨hz.1, fun e => hk ((congrArg Sigma.fst e :).trans (hfst hb hi (Ne.symm hib) hPb hPi)),
      hz.2⟩

end Verlinde.AlcoveComplex
