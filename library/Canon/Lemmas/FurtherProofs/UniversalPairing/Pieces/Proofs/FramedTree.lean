/-
Exceptional fibres and framed tori of a group that acts on a tree.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Framed
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FibreTree
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The places of exceptional fibres and of framed tori

A group acts on a tree so that elements fixing one edge commute.  If no stabiliser of an edge is
cyclic, an exceptional fibre fixes exactly one vertex, and the exceptional fibres at a vertex are
those of its stabiliser.  A framed torus may fix an edge, so it has no vertex of its own.  Let some
vertices be free, such that every edge has one free end, and any two edges at another vertex have a
cyclic intersection.  Then the two classes of the torus have members at exactly one free vertex, or
at one vertex alone.  This vertex is the place of the torus, and the framed tori at a free vertex
are those of its stabiliser.

## Main definitions

* `UniversalPairing.IsFreePart`: the conditions on the free vertices.
* `UniversalPairing.IsPlace`: the place of two classes.

## Main results

* `UniversalPairing.IsExceptionalMarking.existsUnique_smul_eq`,
  `UniversalPairing.isExceptionalMarking_comp_iff`: exceptional fibres.
* `UniversalPairing.IsTorusMarking.existsUnique_isPlace`,
  `UniversalPairing.isTorusMarking_comp_iff`: framed tori.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {G H V : Type*} [Group G] [Group H] [MulAction G V] {T : SimpleGraph V}

section Elliptic

variable (hT : T.IsTree) (hadj : PreservesAdj G T) (hinv : NoInversion G T)
include hT hadj hinv

/-- **Commuting elements** that each fix a vertex fix a common one. -/
theorem exists_smul_eq_of_commute {g k : G} (hgk : Commute g k) {v w : V} (hv : g • v = v)
    (hw : k • w = w) : ∃ x : V, g • x = x ∧ k • x = x := by
  let L := Subgroup.closure {g, k}
  have hL : ∀ l ∈ L, Commute l k ∧ ∃ n : ℤ, l • v = k ^ n • v := fun l hl => by
    induction hl using Subgroup.closure_induction with
    | mem l hl =>
      rcases hl with rfl | rfl
      · exact ⟨hgk, 0, by rw [zpow_zero, one_smul, hv]⟩
      · exact ⟨.refl _, 1, by rw [zpow_one]⟩
    | one => exact ⟨.one_left k, 0, by rw [zpow_zero]⟩
    | mul a b _ _ ha hb =>
      obtain ⟨ha, m, hm⟩ := ha
      obtain ⟨hb, n, hn⟩ := hb
      refine ⟨ha.mul_left hb, n + m, ?_⟩
      rw [mul_smul, hn, smul_smul, (ha.zpow_right n).eq, mul_smul, hm, zpow_add, mul_smul]
    | inv a _ ha =>
      obtain ⟨ha, m, hm⟩ := ha
      refine ⟨ha.inv_left, -m, ?_⟩
      rw [inv_smul_eq_iff, smul_smul, (ha.zpow_right _).eq, mul_smul, hm, smul_smul, ← zpow_add,
        neg_add_cancel, zpow_zero, one_smul]
  have hdist : ∀ l ∈ L, T.dist w (l • v) = T.dist w v := fun l hl => by
    obtain ⟨-, n, hn⟩ := hL l hl
    have hn' : k ^ n • w = w := zpow_mem (mem_stabilizer_iff.2 hw) n
    rw [hn]
    conv_lhs => rw [← hn']
    exact Canon.TreePotential.dist_smul hT hadj _ _ _
  obtain ⟨x, hx⟩ := exists_fixed_of_bounded (G := L) hT (fun g _ _ h => hadj (g : G) h)
    (fun g _ _ h => hinv (g : G) h) (S := {x | ∃ l ∈ L, l • v = x})
    ⟨v, 1, one_mem L, one_smul G v⟩ (B := 2 * T.dist w v) (fun x hx y hy => by
      obtain ⟨l, hl, rfl⟩ := hx
      obtain ⟨l', hl', rfl⟩ := hy
      have := hT.connected.dist_triangle (u := l • v) (v := w) (w := l' • v)
      rw [dist_comm (u := l • v) (v := w), hdist l hl, hdist l' hl'] at this
      omega) fun g x hx => by
        obtain ⟨l, hl, rfl⟩ := hx
        exact ⟨g * l, mul_mem g.2 hl, mul_smul _ _ _⟩
  exact ⟨x, hx ⟨g, Subgroup.subset_closure (.inl rfl)⟩,
    hx ⟨k, Subgroup.subset_closure (.inr rfl)⟩⟩

/-- An element with a power that fixes a vertex fixes a vertex. -/
theorem exists_smul_eq_of_zpow {g : G} {m : ℤ} (hm : m ≠ 0) {v : V} (hv : g ^ m • v = v) :
    ∃ w : V, g • w = w := by
  have hfin : (Set.range fun n : ℤ => g ^ n • v).Finite := by
    refine ((Set.finite_Ico 0 |m|).image fun n : ℤ => g ^ n • v).subset ?_
    rintro _ ⟨n, rfl⟩
    refine ⟨n % m, ⟨Int.emod_nonneg n hm, Int.emod_lt_abs n hm⟩, ?_⟩
    change g ^ (n % m) • v = g ^ n • v
    have h : (g ^ m) ^ (n / m) • v = v := zpow_mem (mem_stabilizer_iff.2 hv) _
    conv_rhs => rw [← Int.emod_add_mul_ediv n m, zpow_add, mul_smul, zpow_mul, h]
  obtain ⟨B, hB⟩ := ((hfin.prod hfin).image fun x => T.dist x.1 x.2).bddAbove
  obtain ⟨w, hw⟩ := exists_fixed_of_bounded (G := Subgroup.zpowers g) hT
    (fun g _ _ h => hadj (g : G) h) (fun g _ _ h => hinv (g : G) h) (Set.range_nonempty _) (B := B)
    (fun x hx y hy => hB ⟨(x, y), ⟨hx, hy⟩, rfl⟩) (by
      rintro ⟨_, k, rfl⟩ _ ⟨n, rfl⟩
      exact ⟨k + n, (congrArg (· • v) (zpow_add g k n)).trans (mul_smul _ _ _)⟩)
  exact ⟨w, hw ⟨g, Subgroup.mem_zpowers g⟩⟩

end Elliptic

section Exceptional

variable {C : Set (PowerClass G)} {θ : Multiplicative ℤ →* G}

/-- The powers of a marked element. -/
theorem mem_zpowers_of_mem_range {g : G} (hg : g ∈ θ.range) :
    g ∈ Subgroup.zpowers (θ (.ofAdd 1)) := by
  obtain ⟨n, rfl⟩ := hg
  refine ⟨n.toAdd, ?_⟩
  change θ (.ofAdd 1) ^ n.toAdd = θ n
  rw [← map_zpow, ← ofAdd_zsmul]
  simp

theorem range_le_centralizer (θ : Multiplicative ℤ →* G) :
    θ.range ≤ Subgroup.centralizer {θ (.ofAdd 1)} := by
  rintro _ ⟨n, rfl⟩
  rw [Subgroup.mem_centralizer_singleton_iff, ← map_mul, ← map_mul, mul_comm]

variable (hT : IsCommutativeTree G T)
  (hE : ∀ ⦃v w : V⦄, T.Adj v w → ¬ IsCyclic ↥(stabilizer G v ⊓ stabilizer G w))
include hT hE

/-- An element that generates its centraliser fixes at most one vertex when no stabiliser of an edge
is cyclic. -/
theorem eq_of_smul_eq {g : G} {v w : V}
    (hg : ∀ k ∈ stabilizer G v, Commute k g → k ∈ Subgroup.zpowers g) (hv : g • v = v)
    (hw : g • w = w) : v = w := by
  by_contra hvw
  obtain ⟨x, hx, hxd⟩ := exists_between hT.isTree v w (i := 1)
    (hT.isTree.connected.pos_dist_of_ne hvw)
  have hadj := dist_eq_one_iff_adj.1 hxd
  have hgx := smul_eq_of_between hT.isTree hT.adj_smul hv hw hx
  have hle : stabilizer G v ⊓ stabilizer G x ≤ Subgroup.zpowers g := fun k hk =>
    hg k hk.1 (hT.commute hadj k g hk.1 hk.2 hv hgx)
  exact hE hadj (isCyclic_of_injective _ (Subgroup.inclusion_injective hle))

/-- **An exceptional fibre fixes exactly one vertex** when no stabiliser of an edge is cyclic. -/
theorem IsExceptionalMarking.existsUnique_smul_eq (hinv : NoInversion G T)
    (hθ : IsExceptionalMarking C θ) {v : V}
    (hv : (PowerClass.mk (θ (.ofAdd 1))).Meets (stabilizer G v)) :
    ∃! v : V, θ (.ofAdd 1) • v = v := by
  obtain ⟨m, hm, h⟩ := PowerClass.meets_mk.1 hv
  obtain ⟨w, hw⟩ := exists_smul_eq_of_zpow hT.isTree hT.adj_smul hinv hm h
  exact ⟨w, hw, fun x hx => eq_of_smul_eq hT hE (fun k _ hk => mem_zpowers_of_mem_range
    (hθ.centralizer_eq.le (Subgroup.mem_centralizer_singleton_iff.2 hk.eq))) hx hw⟩

/-- **The exceptional fibres of a vertex group.** -/
theorem isExceptionalMarking_comp_iff {f : H →* G} (hf : Injective f) {v : V}
    (hv : f.range = stabilizer G v) {θ : Multiplicative ℤ →* H} :
    IsExceptionalMarking C (f.comp θ) ↔ IsExceptionalMarking (PowerClass.map f ⁻¹' C) θ := by
  refine ⟨fun ⟨h1, h2⟩ => ⟨h1, (range_le_centralizer θ).antisymm' fun h hh => ?_⟩,
    fun ⟨h1, h2⟩ => ⟨h1, (range_le_centralizer _).antisymm' fun g hg => ?_⟩⟩
  · obtain ⟨n, hn⟩ := h2.le (x := f h) (by
      rw [Subgroup.mem_centralizer_singleton_iff] at hh ⊢
      exact (map_mul f _ _).symm.trans ((congrArg f hh).trans (map_mul f _ _)))
    exact ⟨n, hf hn⟩
  · -- the element fixes the same vertex
    rw [Subgroup.mem_centralizer_singleton_iff] at hg
    have hx : f (θ (.ofAdd 1)) • v = v := mem_stabilizer_iff.1 (hv ▸ ⟨_, rfl⟩)
    have hlift : ∀ k ∈ stabilizer G v, Commute k (f (θ (.ofAdd 1))) → k ∈ (f.comp θ).range := by
      intro k hk hkx
      rw [← hv] at hk
      obtain ⟨h, rfl⟩ := hk
      obtain ⟨n, rfl⟩ := h2.le (x := h) (Subgroup.mem_centralizer_singleton_iff.2 (hf (by
        rw [map_mul, map_mul]
        exact hkx)))
      exact ⟨n, rfl⟩
    refine hlift g (mem_stabilizer_iff.2 (eq_of_smul_eq hT hE
      (fun k hk hkx => mem_zpowers_of_mem_range (hlift k hk hkx)) hx ?_).symm) hg
    rw [smul_smul]
    exact (congrArg (· • v) hg.symm).trans ((mul_smul _ _ _).trans (congrArg (g • ·) hx))

end Exceptional

section Torus

variable {C : Set (PowerClass G)} {F : Set V} {c d : PowerClass G} {v : V}

variable (G) in
/-- **Free vertices**: every edge has one free end, and any two edges at another vertex have a
cyclic intersection. -/
structure IsFreePart (T : SimpleGraph V) (F : Set V) : Prop where
  /-- The set is invariant. -/
  smul_mem : ∀ (g : G), ∀ v ∈ F, g • v ∈ F
  /-- Every edge has one free end. -/
  mem_iff : ∀ ⦃v w⦄, T.Adj v w → (v ∈ F ↔ w ∉ F)
  /-- Two edges at another vertex have a cyclic intersection. -/
  isCyclic : ∀ ⦃v⦄, v ∉ F → ∀ ⦃a b⦄, T.Adj v a → T.Adj v b → a ≠ b →
    IsCyclic ↥(stabilizer G v ⊓ (stabilizer G a ⊓ stabilizer G b))

/-- Two classes of elements of infinite order that meet a cyclic group are equal. -/
theorem PowerClass.Meets.eq_of_isCyclic {K : Subgroup G} [IsCyclic K] (hc : c.Meets K)
    (hd : d.Meets K) (hc1 : c ≠ .mk 1) (hd1 : d ≠ .mk 1) : c = d := by
  obtain ⟨k, hk⟩ := IsCyclic.exists_generator (α := K)
  have key : ∀ {c : PowerClass G}, c.Meets K → c ≠ .mk 1 → c = .mk k := fun {c} h h1 => by
    obtain ⟨g, hg, rfl⟩ := h
    obtain ⟨n, hn⟩ := hk ⟨g, hg⟩
    obtain rfl : (k : G) ^ n = g := congrArg Subtype.val hn
    exact mk_zpow _ fun h0 => h1 (by rw [h0, zpow_zero])
  rw [key hc hc1, key hd hd1]

/-- **The place of two classes**: a vertex at which both have members, which is free or the only
one. -/
structure IsPlace (F : Set V) (c d : PowerClass G) (v : V) : Prop where
  left : c.Meets (stabilizer G v)
  right : d.Meets (stabilizer G v)
  mem_or_eq : v ∈ F ∨ ∀ w : V, c.Meets (stabilizer G w) → d.Meets (stabilizer G w) → w = v

/-- The action moves places. -/
theorem IsPlace.smul (hF : IsFreePart G T F) (h : IsPlace F c d v) (g : G) :
    IsPlace F (g • c) (g • d) (g • v) where
  left := (PowerClass.meets_stabilizer_smul g).2 h.left
  right := (PowerClass.meets_stabilizer_smul g).2 h.right
  mem_or_eq := h.mem_or_eq.imp (hF.smul_mem g v) fun h w hc hd => by
    rw [← smul_inv_smul g w] at hc hd ⊢
    rw [h _ ((PowerClass.meets_stabilizer_smul g).1 hc) ((PowerClass.meets_stabilizer_smul g).1 hd)]

variable (hT : T.IsTree) (hadj : PreservesAdj G T) (hF : IsFreePart G T F)
include hT hadj hF

/-- **Two classes have one place** if they have members at one vertex. -/
theorem existsUnique_isPlace (hc1 : c ≠ .mk 1) (hd1 : d ≠ .mk 1) (hcd : c ≠ d)
    (hcv : c.Meets (stabilizer G v)) (hdv : d.Meets (stabilizer G v)) :
    ∃! w : V, IsPlace F c d w := by
  by_cases hfree : ∃ w ∈ F, c.Meets (stabilizer G w) ∧ d.Meets (stabilizer G w)
  · obtain ⟨w, hw, hcw, hdw⟩ := hfree
    refine ⟨w, ⟨hcw, hdw, .inl hw⟩, fun x ⟨hcx, hdx, hx⟩ => ?_⟩
    rcases hx with hx | hx
    · by_contra hne
      obtain ⟨a, ha, had⟩ := exists_between hT w x (i := 1)
        (hT.connected.pos_dist_of_ne (Ne.symm hne))
      have hwa := dist_eq_one_iff_adj.1 had
      have haF : a ∉ F := (hF.mem_iff hwa).1 hw
      have h2 : 2 ≤ T.dist w x := by
        have e : T.dist w a + T.dist a x = T.dist w x := ha
        have := hT.connected.pos_dist_of_ne (u := a) (v := x) fun e => haF (e ▸ hx)
        omega
      obtain ⟨b, hb, hbd⟩ := exists_between hT w x h2
      have hab : T.Adj a b := dist_eq_one_iff_adj.1 (by
        rw [ha.dist_eq hT hb (by omega), had, hbd])
      have hwb : w ≠ b := fun e => by
        rw [← e, dist_self] at hbd
        omega
      have := hF.isCyclic haF hwa.symm hab hwb
      exact hcd (((hcw.of_between hT hadj hcx ha).exists_mem_inf
        (hcw.exists_mem_inf (hcw.of_between hT hadj hcx hb))).eq_of_isCyclic
        ((hdw.of_between hT hadj hdx ha).exists_mem_inf
          (hdw.exists_mem_inf (hdw.of_between hT hadj hdx hb))) hc1 hd1)
    · exact (hx w hcw hdw).symm
  · have key : ∀ w : V, c.Meets (stabilizer G w) → d.Meets (stabilizer G w) → w = v :=
      fun w hcw hdw => by
        by_contra hne
        obtain ⟨a, ha, had⟩ := exists_between hT v w (i := 1)
          (hT.connected.pos_dist_of_ne (Ne.symm hne))
        by_cases hv : v ∈ F
        · exact hfree ⟨v, hv, hcv, hdv⟩
        · exact hfree ⟨a, by_contra fun h => hv ((hF.mem_iff (dist_eq_one_iff_adj.1 had)).2 h),
            hcv.of_between hT hadj hcw ha, hdv.of_between hT hadj hdw ha⟩
    exact ⟨v, ⟨hcv, hdv, .inr key⟩, fun x hx => key x hx.left hx.right⟩

/-- What fixes two classes fixes their place. -/
theorem IsPlace.inf_le_stabilizer (hc1 : c ≠ .mk 1) (hd1 : d ≠ .mk 1) (hcd : c ≠ d)
    (h : IsPlace F c d v) : stabilizer G c ⊓ stabilizer G d ≤ stabilizer G v := fun g hg => by
  have h' := h.smul hF g
  rw [mem_stabilizer_iff.1 hg.1, mem_stabilizer_iff.1 hg.2] at h'
  exact (existsUnique_isPlace hT hadj hF hc1 hd1 hcd h.left h.right).unique h' h

variable (hC1 : .mk 1 ∉ C) {a b : ℤ}
include hC1

/-- **A framed torus has one place** when its classes have members that fix vertices. -/
theorem IsTorusMarking.existsUnique_isPlace (hinv : NoInversion G T)
    (hC : ∀ c ∈ C, ∃ v : V, c.Meets (stabilizer G v)) {τ : Multiplicative (ℤ × ℤ) →* G}
    (hτ : IsTorusMarking C τ a b) :
    ∃! v, IsPlace F (.mk (τ (.ofAdd (1, 0)))) (.mk (τ (.ofAdd (a, b)))) v := by
  obtain ⟨v, hv⟩ := hC _ hτ.left
  obtain ⟨w, hw⟩ := hC _ hτ.right
  obtain ⟨m, hm, hv⟩ := PowerClass.meets_mk.1 hv
  obtain ⟨n, hn, hw⟩ := PowerClass.meets_mk.1 hw
  obtain ⟨x, hx, hx'⟩ := exists_smul_eq_of_commute hT hadj hinv
    (((Commute.all (.ofAdd (1, 0)) (.ofAdd (a, b))).map τ).zpow_zpow m n)
    (mem_stabilizer_iff.1 hv) (mem_stabilizer_iff.1 hw)
  exact UniversalPairing.existsUnique_isPlace hT hadj hF (fun h => hC1 (h ▸ hτ.left))
    (fun h => hC1 (h ▸ hτ.right)) hτ.ne (PowerClass.meets_mk.2 ⟨m, hm, hx⟩)
    (PowerClass.meets_mk.2 ⟨n, hn, hx'⟩)

omit hT hadj hF hC1 in
/-- **The framed tori of a subgroup** that contains what keeps their classes. -/
theorem isTorusMarking_comp_iff_of_le {f : H →* G} (hf : Injective f)
    {τ : Multiplicative (ℤ × ℤ) →* H} (h : stabilizer G (PowerClass.mk (f (τ (.ofAdd (1, 0))))) ⊓
      stabilizer G (PowerClass.mk (f (τ (.ofAdd (a, b))))) ≤ f.range) :
    IsTorusMarking C (f.comp τ) a b ↔ IsTorusMarking (PowerClass.map f ⁻¹' C) τ a b := by
  have hinj := PowerClass.map_injective hf
  have hst : ∀ c : PowerClass H, stabilizer H c = (stabilizer G (c.map f)).comap f := fun c => by
    ext h
    rw [Subgroup.mem_comap, mem_stabilizer_iff, mem_stabilizer_iff, ← PowerClass.map_smul,
      hinj.eq_iff]
  refine ⟨fun h' => ⟨.of_comp h'.injective, h'.left, h'.right,
    fun e => h'.ne (congrArg (PowerClass.map f) e), ?_⟩,
    fun h' => ⟨hf.comp h'.injective, h'.left, h'.right, fun e => h'.ne (hinj e), ?_⟩⟩
  · rw [hst, hst, ← Subgroup.comap_inf]
    refine Eq.trans ?_ (congrArg (Subgroup.comap f) h'.range_eq)
    rw [MonoidHom.range_comp, Subgroup.comap_map_eq_self_of_injective hf]
  · rw [MonoidHom.range_comp, h'.range_eq, hst, hst, ← Subgroup.comap_inf]
    exact Subgroup.map_comap_eq_self h

/-- **The framed tori of a vertex group** are those whose place is the vertex. -/
theorem isTorusMarking_comp_iff {f : H →* G} (hf : Injective f) (hv : f.range = stabilizer G v)
    {τ : Multiplicative (ℤ × ℤ) →* H}
    (h : IsPlace F (.mk (f (τ (.ofAdd (1, 0))))) (.mk (f (τ (.ofAdd (a, b))))) v) :
    IsTorusMarking C (f.comp τ) a b ↔ IsTorusMarking (PowerClass.map f ⁻¹' C) τ a b := by
  have key := fun h1 h2 h3 => isTorusMarking_comp_iff_of_le (C := C) hf
    ((h.inf_le_stabilizer hT hadj hF (fun e => hC1 (e ▸ h1)) (fun e => hC1 (e ▸ h2)) h3).trans
      hv.ge)
  exact ⟨fun h' => (key h'.left h'.right h'.ne).1 h', fun h' => (key h'.left h'.right
    fun e => h'.ne (PowerClass.map_injective hf e)).2 h'⟩

end Torus

end UniversalPairing
