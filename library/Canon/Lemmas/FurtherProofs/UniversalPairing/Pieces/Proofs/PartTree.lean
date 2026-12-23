/-
Exceptional fibres and framed tori of a union that do not lie in its first part alone.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FramedTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTori

/-!
# Fibres and tori that do not lie in the first part of a union

Let a closed three-manifold be the union of two parts along a surface.  The first part is cut along
tori, and the second part with the pieces of the first one at the surface is a larger part.  The
group of the manifold acts on the tree of the surface and on the tree of these tori.  An exceptional
fibre or a framed torus lies in the first part alone, or it can be moved so that its classes live at
the second part.  In the latter case it lies in the larger part, and what fixes its classes lies
there, too.

## Main definitions

* `UniversalPairing.IsPartTree`: the two actions.
* `UniversalPairing.FixesOnly`, `UniversalPairing.IsNear`: homomorphisms that belong to one vertex
  alone, and homomorphisms near a vertex.

## Main results

* `UniversalPairing.IsPartTree.fixesOnly_or_isNear`: the two cases.
* `UniversalPairing.IsPartTree.range_le`: pieces near the second part lie in the larger part.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {G V W : Type*} [Group G] [MulAction G V] [MulAction G W] {T : SimpleGraph V}
  {F : SimpleGraph W} {a b : V} {v : W}

/-- What commutes with a member of a horizontal class has a class that lives on the same line. -/
theorem PowerClass.IsHorizontal.livesAt_of_commute (hT : T.IsTree) (hadj : PreservesAdj G T)
    {h k : G} (hh : (PowerClass.mk h).IsHorizontal V) (hk : Commute k h) {x : V}
    (hx : (PowerClass.mk h).LivesAt T x) : (PowerClass.mk k).LivesAt T x := by
  obtain ⟨γ, hγ, hv, hm⟩ := hh.exists_translation hT hadj
  obtain ⟨s, hs⟩ := hm k hk
  obtain ⟨i, rfl⟩ := (hv x).1 hx
  rcases eq_or_ne s 0 with rfl | hs0
  · exact PowerClass.Meets.livesAt ⟨k, by rw [mem_stabilizer_iff, hs, add_zero], rfl⟩
  · exact ⟨k, rfl, (hγ.between_iff hT hadj hs0 hs).2 ⟨i, rfl⟩⟩

/-- The images of horizontal classes are horizontal. -/
theorem PowerClass.IsHorizontal.smul {c : PowerClass G} (h : c.IsHorizontal V) (g : G) :
    (g • c).IsHorizontal V := fun y hy => h (g⁻¹ • y) (by
  rwa [← PowerClass.meets_stabilizer_smul g, smul_inv_smul])

section Hom

variable {Q : Type*} [Group Q]

/-- The conjugate of a homomorphism. -/
def conjHom (g : G) (θ : Q →* G) : Q →* G :=
  (MulAut.conj g).toMonoidHom.comp θ

theorem conjHom_apply (g : G) (θ : Q →* G) (q : Q) : conjHom g θ q = g * θ q * g⁻¹ :=
  rfl

theorem range_conjHom_le {g : G} {θ : Q →* G} {x : V} :
    (conjHom g θ).range ≤ stabilizer G (g • x) ↔ θ.range ≤ stabilizer G x := by
  have key : ∀ q, conjHom g θ q ∈ stabilizer G (g • x) ↔ θ q ∈ stabilizer G x := fun q => by
    rw [conjHom_apply, mem_stabilizer_iff, mem_stabilizer_iff, smul_smul, inv_mul_cancel_right,
      mul_smul, smul_left_cancel_iff]
  constructor
  · rintro h _ ⟨q, rfl⟩
    exact (key q).1 (h ⟨q, rfl⟩)
  · rintro h _ ⟨q, rfl⟩
    exact (key q).2 (h ⟨q, rfl⟩)

/-- **Homomorphisms that belong to one vertex alone**: no other vertex is fixed by the range. -/
def FixesOnly (a : V) (θ : Q →* G) : Prop :=
  ∀ x : V, θ.range ≤ stabilizer G x ↔ x = a

theorem FixesOnly.conj {θ : Q →* G} {a : V} (h : FixesOnly a θ) (g : G) :
    FixesOnly (g • a) (conjHom g θ) := fun x => by
  rw [← smul_inv_smul g x, range_conjHom_le, h, smul_left_cancel_iff]

/-- **Homomorphisms near a vertex**: the classes of two values live there, and the range fixes the
vertex or one of the classes is horizontal. -/
structure IsNear (T : SimpleGraph V) (b : V) (θ : Q →* G) (p q : Q) : Prop where
  left : (PowerClass.mk (θ p)).LivesAt T b
  right : (PowerClass.mk (θ q)).LivesAt T b
  le_or : θ.range ≤ stabilizer G b ∨ (PowerClass.mk (θ p)).IsHorizontal V ∨
    (PowerClass.mk (θ q)).IsHorizontal V

end Hom

variable (G) in
/-- **The two trees of a union.**  The group acts on the tree `T` of the surface, whose vertices are
the translates of two adjacent vertices `a` and `b`, and on the tree `F` of some tori; the vertex
`v` is a part that contains `b`. -/
structure IsPartTree (T : SimpleGraph V) (a b : V) (F : SimpleGraph W) (v : W) : Prop where
  surface : IsSurfaceTree G T
  adj : T.Adj a b
  exists_smul_eq_or (x : V) : (∃ g : G, g • a = x) ∨ ∃ g : G, g • b = x
  commutative : IsCommutativeTree G F
  not_isCyclic ⦃u w : W⦄ : F.Adj u w → ¬ IsCyclic ↥(stabilizer G u ⊓ stabilizer G w)
  stabilizer_le : stabilizer G b ≤ stabilizer G v

namespace IsPartTree

variable (hG : IsPartTree G T a b F v)
include hG

theorem tied : IsTiedTree G T :=
  hG.surface.toIsTiedTree

/-- **Horizontal fibre classes** that live at `b` are moved to such ones by the elements of the
larger part alone. -/
theorem mem_stabilizer_of_isHorizontal {c : PowerClass G} (hc : IsFibreClass c)
    (hh : c.IsHorizontal V) (hb : c.LivesAt T b) {g : G} (hg : (g • c).LivesAt T b) :
    g ∈ stabilizer G v := by
  have hT := hG.tied.isTree
  obtain ⟨x, hx, y, hy, hxy⟩ := (hG.tied.isLarge_axisFixer hc hh).1.exists_not_commute
  have key : ∀ {k}, k ∈ c.axisFixer T → k ∈ stabilizer G v ∧ k ∈ stabilizer G (g⁻¹ • v) :=
    fun {k} hk => by
      refine ⟨hG.stabilizer_le (PowerClass.mem_axisFixer.1 hk b hb), ?_⟩
      have h1 : g * k * g⁻¹ ∈ (g • c).axisFixer T := by
        rw [PowerClass.axisFixer_smul hT hG.tied.adj_smul]
        exact ⟨k, hk, rfl⟩
      have h2 : (g * k * g⁻¹) • v = v := hG.stabilizer_le (PowerClass.mem_axisFixer.1 h1 b hg)
      rw [mem_stabilizer_iff, smul_smul, ← smul_left_cancel_iff g, smul_smul, ← mul_assoc, h2,
        smul_inv_smul]
  by_contra hne
  refine hxy (commute_of_fix_two hG.commutative.isTree hG.commutative.adj_smul
    hG.commutative.commute (u := v) (x := g⁻¹ • v) (fun e => hne ?_) (key (mul_mem hx hx)).1
      (key (mul_mem hx hx)).2 (key (mul_mem hy hy)).1 (key (mul_mem hy hy)).2)
  rw [mem_stabilizer_iff]
  nth_rw 1 [e]
  exact smul_inv_smul g v

section Pair

variable {h k : G} (hhk : Commute h k) (hh : PowerClass.mk h ≠ .mk 1) (hk : PowerClass.mk k ≠ .mk 1)
  (hne : PowerClass.mk h ≠ PowerClass.mk k) {x : V} {g : G}
  (hx : (PowerClass.mk h).Meets (stabilizer G x)) (hx' : (PowerClass.mk k).Meets (stabilizer G x))
include hhk hh hk hne hx hx'

/-- Different classes with commuting members do not meet at two translates of one vertex. -/
theorem smul_eq_of_meets (hg : (PowerClass.mk h).Meets (stabilizer G (g • x)))
    (hg' : (PowerClass.mk k).Meets (stabilizer G (g • x))) : g • x = x := by
  have hT := hG.tied.isTree
  by_contra hxg
  obtain ⟨n, hn⟩ := hG.surface.even_dist g x
  have hpos := hT.connected.pos_dist_of_ne (Ne.symm hxg)
  obtain ⟨y, hy, hyd⟩ := exists_between hT x (g • x) (i := 1) hpos
  obtain ⟨z, hz, hzd⟩ := exists_between hT x (g • x) (i := 2) (by omega)
  have hyz : T.Adj y z := dist_eq_one_iff_adj.1 (by rw [hy.dist_eq hT hz (by omega), hyd, hzd])
  have hxz : x ≠ z := fun e => by
    rw [← e, dist_self] at hzd
    omega
  -- members of the two classes fix two edges at one vertex
  have key : ∀ {l : G}, PowerClass.mk l ≠ .mk 1 → (PowerClass.mk l).Meets (stabilizer G x) →
      (PowerClass.mk l).Meets (stabilizer G (g • x)) → ∃ i : ℤ, i ≠ 0 ∧ l ^ i ≠ 1 ∧
        l ^ i ∈ stabilizer G y ⊓ stabilizer G x ⊓ stabilizer G z := fun {l} hl h1 h2 => by
    obtain ⟨i, hi, h3⟩ := PowerClass.meets_mk.1 (h1.exists_mem_inf h2)
    exact ⟨i, hi, fun e => hl (by rw [← PowerClass.mk_zpow l hi, e]),
      ⟨smul_eq_of_between hT hG.tied.adj_smul h3.1 h3.2 hy, h3.1⟩,
      smul_eq_of_between hT hG.tied.adj_smul h3.1 h3.2 hz⟩
  obtain ⟨i, hi, hi1, h1⟩ := key hh hx hg
  obtain ⟨j, hj, hj1, h2⟩ := key hk hx' hg'
  rw [← PowerClass.mk_zpow h hi, ← PowerClass.mk_zpow k hj] at hne
  refine hne ?_
  have hyx : T.Adj y x := (dist_eq_one_iff_adj.1 hyd).symm
  rcases hG.surface.isTorusGroup_or hyx with hL | hL
  · exact hG.surface.mk_eq_mk hyx hyz hxz hL hi1 hj1 h1 h2
  · let K := Subgroup.closure {h ^ i, k ^ j}
    have : IsMulCommutative K := Subgroup.isMulCommutative_closure (by
      have := hhk.zpow_zpow i j
      rintro _ (rfl | rfl) _ (rfl | rfl) <;> first | rfl | exact this.eq | exact this.eq.symm)
    have hK : ∀ l ∈ K, ∀ m ∈ K, Commute l m := fun l hl m hm =>
      congrArg Subtype.val (mul_comm' (⟨l, hl⟩ : K) ⟨m, hm⟩)
    have := hL K ((Subgroup.closure_le _).2 (by
      rintro _ (rfl | rfl)
      exacts [h1.1, h2.1])) hK
    exact PowerClass.Meets.eq_of_isCyclic (K := K) ⟨_, Subgroup.subset_closure (.inl rfl), rfl⟩
      ⟨_, Subgroup.subset_closure (.inr rfl), rfl⟩ (by rwa [PowerClass.mk_zpow h hi])
      (by rwa [PowerClass.mk_zpow k hj])

end Pair

/-- **Two different classes** with commuting members that live at `b` are moved to such ones by the
elements of the larger part alone. -/
theorem mem_stabilizer_of_livesAt {h k : G} (hhk : Commute h k) (hh : IsFibreClass (PowerClass.mk h))
    (hk : IsFibreClass (PowerClass.mk k)) (hne : PowerClass.mk h ≠ PowerClass.mk k)
    (hb : (PowerClass.mk h).LivesAt T b) (hb' : (PowerClass.mk k).LivesAt T b) {g : G}
    (hg : (g • PowerClass.mk h).LivesAt T b) (hg' : (g • PowerClass.mk k).LivesAt T b) :
    g ∈ stabilizer G v := by
  by_cases h1 : (PowerClass.mk h).IsHorizontal V
  · exact hG.mem_stabilizer_of_isHorizontal hh h1 hb hg
  by_cases h2 : (PowerClass.mk k).IsHorizontal V
  · exact hG.mem_stabilizer_of_isHorizontal hk h2 hb' hg'
  have key : ∀ {c : PowerClass G}, ¬ c.IsHorizontal V → c.LivesAt T b → (g • c).LivesAt T b →
      c.Meets (stabilizer G b) ∧ c.Meets (stabilizer G (g⁻¹ • b)) := fun {c} hc hb hg => by
    obtain ⟨w, hw⟩ := not_forall_not.1 hc
    have hT := hG.tied.isTree
    have h3 := hb.meets hT hG.tied.adj_smul hw
    refine ⟨h3, (PowerClass.meets_stabilizer_smul g).1 ?_⟩
    rw [smul_inv_smul]
    exact hg.meets hT hG.tied.adj_smul ((PowerClass.meets_stabilizer_smul g).2 h3)
  obtain ⟨h3, h4⟩ := key h1 hb hg
  obtain ⟨h5, h6⟩ := key h2 hb' hg'
  exact hG.stabilizer_le (inv_smul_eq_iff.1
    (hG.smul_eq_of_meets hhk hh.ne_one hk.ne_one hne h3 h5 h4 h6)).symm

variable {Q : Type*} [CommGroup Q] {θ : Q →* G} {p q : Q}

/-- **Pieces of a union** lie in the first part alone, or near the second part, up to
conjugation. -/
theorem fixesOnly_or_isNear (h : (∃ x : V, θ.range ≤ stabilizer G x) ∨
    (PowerClass.mk (θ p)).IsHorizontal V ∨ (PowerClass.mk (θ q)).IsHorizontal V) :
    ∃ g : G, FixesOnly a (conjHom g θ) ∨ IsNear T b (conjHom g θ) p q := by
  have hT := hG.tied.isTree
  have hadj := hG.tied.adj_smul
  rcases h with ⟨x, hx⟩ | h
  · by_cases hB : ∃ g : G, (conjHom g θ).range ≤ stabilizer G b
    · obtain ⟨g, hg⟩ := hB
      exact ⟨g, .inr ⟨PowerClass.Meets.livesAt ⟨_, hg ⟨p, rfl⟩, rfl⟩,
        PowerClass.Meets.livesAt ⟨_, hg ⟨q, rfl⟩, rfl⟩, .inl hg⟩⟩
    · push Not at hB
      have key : ∀ y, θ.range ≤ stabilizer G y → ∃ g : G, g • a = y := fun y hy => by
        refine (hG.exists_smul_eq_or y).resolve_right ?_
        rintro ⟨g, rfl⟩
        refine hB g⁻¹ ((range_conjHom_le (g := g⁻¹)).2 hy |>.trans_eq ?_)
        rw [inv_smul_smul]
      obtain ⟨g, rfl⟩ := key x hx
      refine ⟨g⁻¹, .inl ?_⟩
      have h1 : FixesOnly (g • a) θ := fun y => ⟨fun hy => by_contra fun hne => ?_, fun e => e ▸ hx⟩
      · have h2 := h1.conj g⁻¹
        rwa [inv_smul_smul] at h2
      obtain ⟨z, hz, hzd⟩ := exists_between hT (g • a) y (i := 1)
        (hT.connected.pos_dist_of_ne (Ne.symm hne))
      obtain ⟨k, rfl⟩ := key z fun l hl => smul_eq_of_between hT hadj (hx hl) (hy hl) hz
      refine hG.surface.smul_ne_of_adj (dist_eq_one_iff_adj.1 hzd) (k * g⁻¹) ?_
      rw [mul_smul, inv_smul_smul]
  · have key : ∀ {p q}, (PowerClass.mk (θ p)).IsHorizontal V → ∃ g : G,
        (PowerClass.mk (conjHom g θ p)).LivesAt T b ∧ (PowerClass.mk (conjHom g θ q)).LivesAt T b ∧
          (PowerClass.mk (conjHom g θ p)).IsHorizontal V := fun {p q} h => by
      obtain ⟨g, hg⟩ : ∃ g : G, (PowerClass.mk (θ p)).LivesAt T (g • b) := by
        obtain ⟨x, hx⟩ := (PowerClass.mk (θ p)).exists_livesAt hT hadj
        rcases hG.exists_smul_eq_or x with ⟨g, rfl⟩ | ⟨g, rfl⟩
        · obtain ⟨y, -, hy, -, -, hyl, -⟩ := h.exists_adj hT hadj hx
          obtain ⟨k, rfl⟩ := (hG.exists_smul_eq_or y).resolve_left fun ⟨k, hk⟩ =>
            hG.surface.smul_ne_of_adj hy (k * g⁻¹) (by rw [mul_smul, inv_smul_smul, hk])
          exact ⟨k, hyl⟩
        · exact ⟨g, hx⟩
      have h1 := hg.smul hT hadj g⁻¹
      have h2 := (h.livesAt_of_commute hT hadj ((Commute.all q p).map θ) hg).smul hT hadj g⁻¹
      rw [inv_smul_smul] at h1 h2
      exact ⟨g⁻¹, h1, h2, h.smul g⁻¹⟩
    rcases h with h | h
    · obtain ⟨g, h1, h2, h3⟩ := key (q := q) h
      exact ⟨g, .inr ⟨h1, h2, .inr (.inl h3)⟩⟩
    · obtain ⟨g, h1, h2, h3⟩ := key (q := p) h
      exact ⟨g, .inr ⟨h2, h1, .inr (.inr h3)⟩⟩

/-- No piece lies in the first part alone and near the second part. -/
theorem not_isNear (h : FixesOnly a θ) : ¬ IsNear T b θ p q := fun h' => by
  have ha := (h a).2 rfl
  rcases h'.le_or with h' | h' | h'
  · exact hG.adj.ne ((h b).1 h').symm
  · exact h' a ⟨_, ha ⟨p, rfl⟩, rfl⟩
  · exact h' a ⟨_, ha ⟨q, rfl⟩, rfl⟩

section Near

variable (h : IsNear T b θ p q) (hp : IsFibreClass (PowerClass.mk (θ p)))
  (hq : IsFibreClass (PowerClass.mk (θ q)))
include h hp hq

/-- **Pieces near the second part** are in the larger part. -/
theorem range_le : θ.range ≤ stabilizer G v := by
  have key : ∀ x y : Q, θ x • PowerClass.mk (θ y) = PowerClass.mk (θ y) := fun x y => by
    rw [PowerClass.smul_mk, ((Commute.all x y).map θ).eq, mul_inv_cancel_right]
  rcases h.le_or with h' | h' | h'
  · exact h'.trans hG.stabilizer_le
  all_goals rintro _ ⟨x, rfl⟩
  · exact hG.mem_stabilizer_of_isHorizontal hp h' h.left ((key x p).symm ▸ h.left)
  · exact hG.mem_stabilizer_of_isHorizontal hq h' h.right ((key x q).symm ▸ h.right)

/-- Pieces near the second part with two different classes are moved to such ones by the elements of
the larger part alone. -/
theorem mem_stabilizer_of_isNear (hne : PowerClass.mk (θ p) ≠ PowerClass.mk (θ q)) {g : G}
    (hg : (g • PowerClass.mk (θ p)).LivesAt T b) (hg' : (g • PowerClass.mk (θ q)).LivesAt T b) :
    g ∈ stabilizer G v :=
  hG.mem_stabilizer_of_livesAt ((Commute.all p q).map θ) hp hq hne h.left h.right hg hg'

/-- What keeps two different classes near the second part is in the larger part. -/
theorem inf_stabilizer_le_of_isNear (hne : PowerClass.mk (θ p) ≠ PowerClass.mk (θ q)) :
    stabilizer G (PowerClass.mk (θ p)) ⊓ stabilizer G (PowerClass.mk (θ q)) ≤ stabilizer G v :=
  fun _ hg => hG.mem_stabilizer_of_isNear h hp hq hne ((mem_stabilizer_iff.1 hg.1).symm ▸ h.left)
    ((mem_stabilizer_iff.1 hg.2).symm ▸ h.right)

end Near

end IsPartTree

end UniversalPairing
