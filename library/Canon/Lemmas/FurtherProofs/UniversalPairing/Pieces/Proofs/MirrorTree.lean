/-
Surface trees from mirror images of paths.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamBranch
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTree

/-!
# Trees with mirror images

A closed three-manifold is the union of two parts along a surface, and the parts look the same near
the surface: the outer pieces of the parts, which are cut off by tori, correspond.  So a path in an
outer piece from one lifted component of the surface to another one closes up with its mirror image
in the other part.  The fundamental group acts on the tree of the surface.  An element that fixes
three edges at a vertex is in a fibre class, because it commutes with the elements that belong to
two such paths.  An element that meets fewer edges at a vertex meets as few edges at the neighbours,
so its class lives on a line and is no fibre class.

## Main definitions

* `UniversalPairing.IsMirrorTree`: the actions considered here.

## Main results

* `UniversalPairing.IsMirrorTree.isFibreClass_of_adj`: elements that fix three edges.
* `UniversalPairing.IsMirrorTree.IsThin.not_isFibreClass`: classes that meet few edges.
* `UniversalPairing.IsMirrorTree.isSurfaceTree`: trees with mirror images are surface trees.
-/

open SimpleGraph MulAction Function Canon.TreeSplitting LowDimensionalTopology.Splitting

namespace UniversalPairing

variable {G V : Type} [Group G] [MulAction G V] {T : SimpleGraph V}

variable (G T) in
/-- **A tree with mirror images**: an action on a tree as that of the fundamental group of a closed
three-manifold on the tree of a surface, whose components are tori or have larger genus.  The vertex
`v` belongs to a part of the manifold, and `out v a` is the outer piece of this part that contains
the edge from `v` to `a`. -/
structure IsMirrorTree {W : Type*} (out : V → V → W) : Prop where
  /-- The graph is a tree. -/
  isTree : T.IsTree
  /-- The group acts on it. -/
  adj_smul : PreservesAdj G T
  /-- The group keeps the two sides. -/
  even_dist (g : G) (v : V) : Even (T.dist v (g • v))
  /-- There are no elements of finite order. -/
  eq_one ⦃g : G⦄ : IsOfFinOrder g → g = 1
  /-- Fibre classes are known by a large subgroup of their stabiliser. -/
  eq_of_isLarge ⦃c d : PowerClass G⦄ : IsFibreClass c → IsFibreClass d →
    IsLarge (stabilizer G c ⊓ stabilizer G d) → c = d
  /-- Different flats meet in fibre classes. -/
  eq_of_isFlat ⦃P Q : Subgroup G⦄ : IsFlat P → IsFlat Q → ∀ ⦃l : G⦄, l ∈ P → l ∈ Q → l ≠ 1 →
    ¬ IsFibreClass (PowerClass.mk l) → P = Q
  /-- What fixes an edge has only commutative and large subgroups. -/
  isLarge ⦃a b : V⦄ : T.Adj a b → ∀ ⦃K : Subgroup G⦄, K ≤ stabilizer G a → K ≤ stabilizer G b →
    ∀ x ∈ K, ∀ y ∈ K, ¬ Commute x y → IsLarge K
  /-- The stabiliser of an edge is that of a torus, or its commutative subgroups are cyclic. -/
  isTorusGroup_or ⦃a b : V⦄ : T.Adj a b → IsTorusGroup (stabilizer G a ⊓ stabilizer G b) ∨
    ∀ H ≤ stabilizer G a ⊓ stabilizer G b, (∀ x ∈ H, ∀ y ∈ H, Commute x y) → IsCyclic H
  /-- What keeps the class of an element of an edge is commutative on the edge. -/
  commute ⦃a b : V⦄ : T.Adj a b → ∀ ⦃c : PowerClass G⦄, c ≠ .mk 1 →
    c.Meets (stabilizer G a ⊓ stabilizer G b) → ∀ x ∈ stabilizer G c, ∀ y ∈ stabilizer G c,
      x • a = a → x • b = b → y • a = a → y • b = b → Commute x y
  /-- The common elements of a torus and another edge are in one class. -/
  mk_eq_mk ⦃v a b : V⦄ : T.Adj v a → T.Adj v b → a ≠ b →
    IsTorusGroup (stabilizer G v ⊓ stabilizer G a) → ∀ ⦃x y : G⦄, x ≠ 1 → y ≠ 1 →
      x ∈ stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b →
      y ∈ stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b → PowerClass.mk x = .mk y
  /-- Paths through an outer piece close up with their mirror images. -/
  exists_mirror ⦃v a : V⦄ : T.Adj v a → ∃ m : V → G, (m a)⁻¹ • v = v ∧
    (∀ b, T.Adj v b → out v b = out v a → m b • a = b ∧
      ∀ k ∈ stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b, Commute k (m b)) ∧
    Set.InjOn (fun b => (m b)⁻¹ • v) {b | T.Adj v b ∧ out v b = out v a}
  /-- Different outer pieces are separated by a torus. -/
  exists_torus ⦃v a b : V⦄ : T.Adj v a → T.Adj v b → out v a ≠ out v b →
    ∃ L : Subgroup G, IsTorusGroup L ∧ L ≤ stabilizer G v ∧
      stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b ≤ L ∧ ∀ y ∈ L, out v (y • a) = out v a

namespace IsMirrorTree

variable {W : Type*} {out : V → V → W} (hT : IsMirrorTree G T out) {v a b x : V} {l : G}
include hT

theorem noInversion : NoInversion G T := fun g x y hxy h _ => by
  have h1 := hT.even_dist g x
  rw [h, dist_eq_one_iff_adj.2 hxy] at h1
  exact Nat.not_even_one h1

/-- A power with exponent different from `0` of an element that is not trivial is not trivial. -/
theorem zpow_ne_one (hl : l ≠ 1) {m : ℤ} (hm : m ≠ 0) : l ^ m ≠ 1 := fun h =>
  hl (hT.eq_one (isOfFinOrder_iff_zpow_eq_one.2 ⟨m, hm, h⟩))

/-- **Edges in different outer pieces**: an element of both fixes three edges in the outer piece of
one that is no torus. -/
theorem exists_near (ha : T.Adj v a) (hb : T.Adj v b) (hab : out v a ≠ out v b)
    (hL : ¬ IsTorusGroup (stabilizer G v ⊓ stabilizer G a)) (hl : l ≠ 1) (hlv : l • v = v)
    (hla : l • a = a) (hlb : l • b = b) : ∃ x y, T.Adj v x ∧ T.Adj v y ∧ a ≠ x ∧ a ≠ y ∧ x ≠ y ∧
      out v x = out v a ∧ out v y = out v a ∧ l • x = x ∧ l • y = y := by
  obtain ⟨L, hLt, hLv, hle, hout⟩ := hT.exists_torus ha hb hab
  have hlL : l ∈ L := hle ⟨⟨hlv, hla⟩, hlb⟩
  obtain ⟨y, hy, hy1, hyl⟩ := hLt.exists_mk_ne (.mk l)
  have hfree : ∀ n : ℤ, n ≠ 0 → y ^ n • a ≠ a := fun n hn e => hyl (by
    have := (hT.isTorusGroup_or ha).resolve_left hL (L ⊓ stabilizer G a)
      (inf_le_inf_right _ hLv) fun x hx y hy => hLt.commute hx.1 hy.1
    obtain ⟨⟨z, hz⟩, hgen⟩ := this
    obtain ⟨i, hi⟩ := hgen ⟨y ^ n, L.zpow_mem hy n, e⟩
    obtain ⟨j, hj⟩ := hgen ⟨l, hlL, hla⟩
    replace hi : z ^ i = y ^ n := congrArg Subtype.val hi
    replace hj : z ^ j = l := congrArg Subtype.val hj
    have hi0 : i ≠ 0 := fun h => hT.zpow_ne_one hy1 hn (by rw [← hi, h, zpow_zero])
    have hj0 : j ≠ 0 := fun h => hl (by rw [← hj, h, zpow_zero])
    rw [← PowerClass.mk_zpow y hn, ← hi, ← hj, PowerClass.mk_zpow z hi0, PowerClass.mk_zpow z hj0])
  have hadj : ∀ y ∈ L, T.Adj v (y • a) := fun y hy => by
    have := hT.adj_smul y ha
    rwa [mem_stabilizer_iff.1 (hLv hy)] at this
  have hly : ∀ y ∈ L, l • y • a = y • a := fun y hy => by
    rw [smul_smul, (hLt.commute hlL hy).eq, mul_smul, hla]
  have h1 := hfree 1 one_ne_zero
  have h2 := hfree 2 two_ne_zero
  rw [zpow_one] at h1
  rw [zpow_two, mul_smul] at h2
  refine ⟨y • a, y • y • a, hadj y hy, ?_, h1.symm, h2.symm, fun e => h1 ?_, hout y hy, ?_,
    hly y hy, ?_⟩
  · rw [smul_smul]
    exact hadj _ (mul_mem hy hy)
  · exact (smul_left_cancel y e).symm
  · rw [smul_smul]
    exact hout _ (mul_mem hy hy)
  · have := hly _ (mul_mem hy hy)
    rwa [mul_smul] at this

/-- **Three edges in an outer piece** have common elements only in fibre classes. -/
theorem isFibreClass_of_near (ha : T.Adj v a) (hb : T.Adj v b) (hx : T.Adj v x) (hab : a ≠ b)
    (hax : a ≠ x) (hbx : b ≠ x) (hb' : out v b = out v a) (hx' : out v x = out v a) (hl : l ≠ 1)
    (hlv : l • v = v) (hla : l • a = a) (hlb : l • b = b) (hlx : l • x = x) :
    IsFibreClass (PowerClass.mk l) := by
  by_contra hno
  obtain ⟨m, hma, hm, hinj⟩ := hT.exists_mirror ha
  obtain ⟨h1, h1'⟩ := hm b hb hb'
  obtain ⟨h2, h2'⟩ := hm x hx hx'
  have hmv : ∀ {b}, T.Adj v b → out v b = out v a → a ≠ b → m b • v ≠ v := fun {b} hb hb' hab e =>
    hab (hinj ⟨ha, rfl⟩ ⟨hb, hb'⟩ (hma.trans (inv_smul_eq_iff.2 e.symm).symm))
  obtain ⟨hhor, hcv, hca, hcb⟩ := PowerClass.isHorizontal_mk hT.isTree hT.adj_smul ha hb hab h1
    (hmv hb hb' hab)
  obtain ⟨hhor', -, -, -⟩ := PowerClass.isHorizontal_mk hT.isTree hT.adj_smul ha hx hax h2
    (hmv hx hx' hax)
  have hflat : ∀ {h : G}, (PowerClass.mk h).IsHorizontal V → Commute l h →
      ∃ Q : Subgroup G, IsFlat Q ∧ l ∈ Q ∧ h ∈ Q := fun {h} hh hlh => by
    obtain ⟨Q, hQ, hsQ⟩ := exists_isFlat (s := {l, h}) (by
      rintro x (rfl | rfl) y (rfl | rfl)
      exacts [.refl _, hlh, hlh.symm, .refl _]) fun z hz =>
        hh.not_mem_zpowers hl hlv z ⟨hz (.inl rfl), hz (.inr rfl)⟩
    exact ⟨Q, hQ, hsQ (.inl rfl), hsQ (.inr rfl)⟩
  obtain ⟨Q, hQ, hlQ, hbQ⟩ := hflat hhor (h1' l ⟨⟨hlv, hla⟩, hlb⟩)
  obtain ⟨Q', hQ', hlQ', hxQ⟩ := hflat hhor' (h2' l ⟨⟨hlv, hla⟩, hlx⟩)
  obtain rfl := hT.eq_of_isFlat hQ hQ' hlQ hlQ' hl hno
  -- so the second element keeps the line of the first one
  have hcx : (PowerClass.mk (m b)).LivesAt T x := by
    have := hca.smul hT.isTree hT.adj_smul (m x)
    rwa [h2, PowerClass.smul_mk, (hQ.commute hxQ hbQ).eq, mul_inv_cancel_right] at this
  obtain ⟨p, q, -, -, -, -, -, hpq⟩ := hhor.exists_adj hT.isTree hT.adj_smul hcv
  rcases hpq a ha hca with rfl | rfl <;> rcases hpq b hb hcb with rfl | rfl <;>
    rcases hpq x hx hcx with rfl | rfl <;> first | exact hab rfl | exact hax rfl | exact hbx rfl

/-- The common elements of two tori are in a fibre class. -/
theorem isFibreClass_of_tori (ha : T.Adj v a) (hb : T.Adj v b) (hab : a ≠ b)
    (hLa : IsTorusGroup (stabilizer G v ⊓ stabilizer G a))
    (hLb : IsTorusGroup (stabilizer G v ⊓ stabilizer G b)) (hl : l ≠ 1) (hlv : l • v = v)
    (hla : l • a = a) (hlb : l • b = b) : IsFibreClass (PowerClass.mk l) := by
  by_contra hno
  have hflat : ∀ {L : Subgroup G}, IsTorusGroup L → ∃ Q : Subgroup G, IsFlat Q ∧ L ≤ Q :=
    fun {L} hL => exists_isFlat (fun x hx y hy => hL.commute hx hy) fun z hz => by
      obtain ⟨x, hx, y, hy, hx1, hy1, hxy⟩ := hL.exists_ne
      obtain ⟨i, rfl⟩ := hz hx
      obtain ⟨j, rfl⟩ := hz hy
      have hne : ∀ i : ℤ, z ^ i ≠ 1 → i ≠ 0 := fun i h h0 => h (by rw [h0, zpow_zero])
      exact hxy ((PowerClass.mk_zpow z (hne i hx1)).trans (PowerClass.mk_zpow z (hne j hy1)).symm)
  obtain ⟨Q, hQ, hLQ⟩ := hflat hLa
  obtain ⟨Q', hQ', hLQ'⟩ := hflat hLb
  obtain rfl := hT.eq_of_isFlat hQ hQ' (hLQ ⟨hlv, hla⟩) (hLQ' ⟨hlv, hlb⟩) hl hno
  obtain ⟨y, hy, hy1, hyl⟩ := hLb.exists_mk_ne (.mk l)
  have hya : y • a ≠ a := fun e => hyl (hT.mk_eq_mk ha hb hab hLa hy1 hl ⟨⟨hy.1, e⟩, hy.2⟩
    ⟨⟨hlv, hla⟩, hlb⟩)
  have hya' : T.Adj v (y • a) := by
    have := hT.adj_smul y ha
    rwa [mem_stabilizer_iff.1 hy.1] at this
  obtain ⟨x, hx, z, hz, hx1, hz1, hxz⟩ := hLa.exists_ne
  have hfix : ∀ x ∈ stabilizer G v ⊓ stabilizer G a, x • y • a = y • a := fun x hx => by
    rw [smul_smul, (hQ.commute (hLQ hx) (hLQ' hy)).eq, mul_smul, hx.2]
  exact hxz (hT.mk_eq_mk ha hya' hya.symm hLa hx1 hz1 ⟨hx, hfix x hx⟩ ⟨hz, hfix z hz⟩)

/-- The common elements of edges in different outer pieces are in fibre classes. -/
theorem isFibreClass_of_out_ne (ha : T.Adj v a) (hb : T.Adj v b) (hab : out v a ≠ out v b)
    (hl : l ≠ 1) (hlv : l • v = v) (hla : l • a = a) (hlb : l • b = b) :
    IsFibreClass (PowerClass.mk l) := by
  have key : ∀ {a b : V}, T.Adj v a → T.Adj v b → out v a ≠ out v b → l • a = a → l • b = b →
      ¬ IsTorusGroup (stabilizer G v ⊓ stabilizer G a) → IsFibreClass (PowerClass.mk l) :=
    fun {a b} ha hb hab hla hlb hL => by
      obtain ⟨x, y, hx, hy, hax, hay, hxy, hx', hy', hlx, hly⟩ :=
        hT.exists_near ha hb hab hL hl hlv hla hlb
      exact hT.isFibreClass_of_near ha hx hy hax hay hxy hx' hy' hl hlv hla hlx hly
  by_cases hLa : IsTorusGroup (stabilizer G v ⊓ stabilizer G a); swap
  · exact key ha hb hab hla hlb hLa
  by_cases hLb : IsTorusGroup (stabilizer G v ⊓ stabilizer G b); swap
  · exact key hb ha hab.symm hlb hla hLb
  exact hT.isFibreClass_of_tori ha hb (fun e => hab (e ▸ rfl)) hLa hLb hl hlv hla hlb

/-- **Elements that fix three edges** at a vertex are in fibre classes. -/
theorem isFibreClass_of_adj (ha : T.Adj v a) (hb : T.Adj v b) (hx : T.Adj v x) (hab : a ≠ b)
    (hax : a ≠ x) (hbx : b ≠ x) (hl : l ≠ 1) (hlv : l • v = v) (hla : l • a = a) (hlb : l • b = b)
    (hlx : l • x = x) : IsFibreClass (PowerClass.mk l) := by
  by_cases h1 : out v b = out v a; swap
  · exact hT.isFibreClass_of_out_ne hb ha h1 hl hlv hlb hla
  by_cases h2 : out v x = out v a; swap
  · exact hT.isFibreClass_of_out_ne hx ha h2 hl hlv hlx hla
  exact hT.isFibreClass_of_near ha hb hx hab hax hbx h1 h2 hl hlv hla hlb hlx

/-- An element of a torus that fixes another edge at a vertex fixes a third one. -/
theorem exists_third (ha : T.Adj v a) (hb : T.Adj v b) (hab : a ≠ b)
    (hL : IsTorusGroup (stabilizer G v ⊓ stabilizer G a)) (hl : l ≠ 1) (hlv : l • v = v)
    (hla : l • a = a) (hlb : l • b = b) : ∃ x, T.Adj v x ∧ a ≠ x ∧ b ≠ x ∧ l • x = x := by
  obtain ⟨y, hy, hy1, hyl⟩ := hL.exists_mk_ne (.mk l)
  refine ⟨y • b, ?_, fun e => hab ?_, fun e => hyl ?_, ?_⟩
  · have := hT.adj_smul y hb
    rwa [mem_stabilizer_iff.1 hy.1] at this
  · exact smul_left_cancel y ((mem_stabilizer_iff.1 hy.2).trans e)
  · exact hT.mk_eq_mk ha hb hab hL hy1 hl ⟨hy, e.symm⟩ ⟨⟨hlv, hla⟩, hlb⟩
  · rw [smul_smul, (hL.commute ⟨hlv, hla⟩ hy).eq, mul_smul, hlb]

/-- A path through an outer piece closes up with its mirror image. -/
theorem exists_tie_of_out_eq (ha : T.Adj v a) (hb : T.Adj v b) (hab : a ≠ b)
    (hout : out v b = out v a) : ∃ h : G, h • a = b ∧ h • v ≠ v ∧
      ∀ k ∈ stabilizer G v ⊓ stabilizer G a ⊓ stabilizer G b, Commute k h := by
  obtain ⟨m, hma, hm, hinj⟩ := hT.exists_mirror ha
  exact ⟨m b, (hm b hb hout).1, fun e => hab (hinj ⟨ha, rfl⟩ ⟨hb, hout⟩
    (hma.trans (inv_smul_eq_iff.2 e.symm).symm)), (hm b hb hout).2⟩

/-- Edges with a common element whose class meets no third edge are in one outer piece. -/
theorem out_eq (ha : T.Adj v a) (hb : T.Adj v b) (hab : a ≠ b) (hl : l ≠ 1) (hlv : l • v = v)
    (hla : l • a = a) (hlb : l • b = b) (hno : ∀ x, T.Adj v x →
      (PowerClass.mk l).Meets (stabilizer G x) → x = a ∨ x = b) : out v b = out v a := by
  by_contra hne
  have key : ∀ {a b : V}, T.Adj v a → T.Adj v b → out v a ≠ out v b → a ≠ b → l • a = a →
      l • b = b → (∀ x, T.Adj v x → (PowerClass.mk l).Meets (stabilizer G x) → x = a ∨ x = b) →
        IsTorusGroup (stabilizer G v ⊓ stabilizer G a) := fun {a b} ha hb hab hne hla hlb hno => by
    by_contra hL
    obtain ⟨x, y, hx, hy, hax, hay, hxy, -, -, hlx, hly⟩ :=
      hT.exists_near ha hb hab hL hl hlv hla hlb
    have h1 := (hno x hx ⟨l, hlx, rfl⟩).resolve_left hax.symm
    have h2 := (hno y hy ⟨l, hly, rfl⟩).resolve_left hay.symm
    exact hxy (h1.trans h2.symm)
  obtain ⟨x, hx, hax, hbx, hlx⟩ := hT.exists_third ha hb hab
    (key ha hb (Ne.symm hne) hab hla hlb hno) hl hlv hla hlb
  exact (hno x hx ⟨l, hlx, rfl⟩).elim hax.symm hbx.symm

omit hT in
/-- The action keeps the kind of an edge. -/
theorem isTorusGroup_smul_iff (g : G) {a b : V} :
    IsTorusGroup (stabilizer G (g • a) ⊓ stabilizer G (g • b)) ↔
      IsTorusGroup (stabilizer G a ⊓ stabilizer G b) := by
  have key : ∀ (g : G) {a b : V}, IsTorusGroup (stabilizer G a ⊓ stabilizer G b) →
      IsTorusGroup (stabilizer G (g • a) ⊓ stabilizer G (g • b)) := fun g {a b} h => by
    have hmem : ∀ {x : G} {a : V}, x ∈ stabilizer G (g • a) ↔ g⁻¹ * x * g ∈ stabilizer G a :=
      fun {x a} => by
        simp only [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
    refine ⟨fun x hx y hy => ?_, ?_⟩
    · have := h.commute (x := g⁻¹ * x * g) ⟨hmem.1 hx.1, hmem.1 hx.2⟩ (y := g⁻¹ * y * g)
        ⟨hmem.1 hy.1, hmem.1 hy.2⟩
      simpa [mul_assoc] using this.map (MulAut.conj g).toMonoidHom
    · obtain ⟨x, hx, y, hy, hx1, hy1, hxy⟩ := h.exists_ne
      have hconj : ∀ {x : G} {a : V}, x ∈ stabilizer G a → g * x * g⁻¹ ∈ stabilizer G (g • a) :=
        fun {x a} hx => hmem.2 (by simpa [mul_assoc] using hx)
      refine ⟨g * x * g⁻¹, ⟨hconj hx.1, hconj hx.2⟩, g * y * g⁻¹, ⟨hconj hy.1, hconj hy.2⟩,
        fun e => hx1 ?_, fun e => hy1 ?_, fun e => hxy ?_⟩
      · simpa using e
      · simpa using e
      · rw [← PowerClass.smul_mk, ← PowerClass.smul_mk] at e
        exact smul_left_cancel g e
  refine ⟨fun h => ?_, key g⟩
  have := key g⁻¹ h
  rwa [inv_smul_smul, inv_smul_smul] at this

/-- **A class is thin at a vertex** when it meets at most two edges there, and no torus. -/
def IsThin (T : SimpleGraph V) (c : PowerClass G) (u : V) : Prop :=
  (∀ p q r, T.Adj u p → T.Adj u q → T.Adj u r → c.Meets (stabilizer G p) →
    c.Meets (stabilizer G q) → c.Meets (stabilizer G r) → p = q ∨ p = r ∨ q = r) ∧
  ∀ p, T.Adj u p → c.Meets (stabilizer G p) → ¬ IsTorusGroup (stabilizer G u ⊓ stabilizer G p)

/-- **Mirror images.**  A class that is thin at a vertex is thin at those neighbours which it
meets. -/
theorem IsThin.of_adj {c : PowerClass G} (hc1 : c ≠ .mk 1) (h : IsThin T c v)
    (hv : c.Meets (stabilizer G v)) (ha : T.Adj v a) (hca : c.Meets (stabilizer G a)) :
    IsThin T c a := by
  obtain ⟨m, hmv, hm, hinj⟩ := hT.exists_mirror ha.symm
  -- the mirror image of an edge
  have key : ∀ w, T.Adj a w → out a w = out a v → c.Meets (stabilizer G w) →
      T.Adj v ((m w)⁻¹ • a) ∧ c.Meets (stabilizer G ((m w)⁻¹ • a)) := fun w hw hout hcw => by
    obtain ⟨l, ⟨⟨hla, hlv⟩, hlw⟩, e⟩ := (hca.exists_mem_inf hv).exists_mem_inf hcw
    obtain ⟨h1, h2⟩ := hm w hw hout
    have h3 := hT.adj_smul (m w)⁻¹ hw.symm
    rw [inv_smul_eq_iff.2 h1.symm] at h3
    refine ⟨h3, l, ?_, e⟩
    rw [mem_stabilizer_iff, smul_smul, (h2 l ⟨⟨hla, hlv⟩, hlw⟩).inv_right.eq, mul_smul, hla]
  have hthree : ∀ p q r, T.Adj a p → T.Adj a q → T.Adj a r → out a p = out a v →
      out a q = out a v → out a r = out a v → c.Meets (stabilizer G p) →
        c.Meets (stabilizer G q) → c.Meets (stabilizer G r) → p = q ∨ p = r ∨ q = r :=
    fun p q r hp hq hr hp' hq' hr' hcp hcq hcr => by
      obtain ⟨h1, h1'⟩ := key p hp hp' hcp
      obtain ⟨h2, h2'⟩ := key q hq hq' hcq
      obtain ⟨h3, h3'⟩ := key r hr hr' hcr
      exact (h.1 _ _ _ h1 h2 h3 h1' h2' h3').imp (fun e => hinj ⟨hp, hp'⟩ ⟨hq, hq'⟩ e)
        (Or.imp (fun e => hinj ⟨hp, hp'⟩ ⟨hr, hr'⟩ e) fun e => hinj ⟨hq, hq'⟩ ⟨hr, hr'⟩ e)
  -- all edges are in one outer piece
  have hout : ∀ w, T.Adj a w → c.Meets (stabilizer G w) → out a w = out a v := fun w hw hcw => by
    by_contra hne
    obtain ⟨l, ⟨⟨hla, hlv⟩, hlw⟩, rfl⟩ := (hca.exists_mem_inf hv).exists_mem_inf hcw
    obtain ⟨x, y, hx, hy, hvx, hvy, hxy, hx', hy', hlx, hly⟩ := hT.exists_near ha.symm hw
      (Ne.symm hne) (by rw [inf_comm]; exact h.2 a ha hca) (fun e => hc1 (by rw [e])) hla hlv hlw
    rcases hthree v x y ha.symm hx hy rfl hx' hy' hv ⟨l, hlx, rfl⟩ ⟨l, hly, rfl⟩ with e | e | e
    exacts [hvx e, hvy e, hxy e]
  refine ⟨fun p q r hp hq hr hcp hcq hcr => hthree p q r hp hq hr (hout p hp hcp) (hout q hq hcq)
    (hout r hr hcr) hcp hcq hcr, fun w hw hcw hL => ?_⟩
  obtain ⟨h1, h1'⟩ := key w hw (hout w hw hcw) hcw
  refine h.2 _ h1 h1' ?_
  rw [inf_comm, ← isTorusGroup_smul_iff (m w), smul_inv_smul, (hm w hw (hout w hw hcw)).1]
  exact hL

/-- **Thin classes are no fibre classes.** -/
theorem IsThin.not_isFibreClass {c : PowerClass G} (h : IsThin T c v)
    (hv : c.Meets (stabilizer G v)) (ha : T.Adj v a) (hca : c.Meets (stabilizer G a)) :
    ¬ IsFibreClass c := fun hc => by
  have key : ∀ (n : ℕ) (x y : V), T.dist x y = n → IsThin T c x → c.Meets (stabilizer G x) →
      c.Meets (stabilizer G y) → IsThin T c y := by
    intro n
    induction n with
    | zero => exact fun x y h hx _ _ => hT.isTree.connected.dist_eq_zero_iff.1 h ▸ hx
    | succ n ih =>
      intro x y hxy hx hcx hcy
      obtain ⟨z, hz, hzd⟩ := exists_between hT.isTree x y (i := 1) (by omega)
      have hcz := hcx.of_between hT.isTree hT.adj_smul hcy hz
      have e : T.dist x z + T.dist z y = T.dist x y := hz
      exact ih z y (by omega) (IsThin.of_adj hT hc.ne_one hx hcx (dist_eq_one_iff_adj.1 hzd) hcz)
        hcz hcy
  obtain ⟨x, hx, p, hp, q, hq, r, hr, h1, h2, h3, h4, h5, h6⟩ := hc.isLarge.exists_branch hT.isTree
    hT.adj_smul (L := {u | c.Meets (stabilizer G u)})
    (fun x hx y hy z hz => PowerClass.Meets.of_between hT.isTree hT.adj_smul hx hy hz)
    (fun g hg x hx => by
      have := (PowerClass.meets_stabilizer_smul g).2 hx
      rwa [mem_stabilizer_iff.1 hg] at this) hv hca ha
    fun g hg k hk hgv hga hkv hka => hT.commute ha hc.ne_one (hv.exists_mem_inf hca) g hg k hk hgv
      hga hkv hka
  rcases (key _ v x rfl h hv hx).1 p q r h1 h2 h3 hp hq hr with e | e | e
  exacts [h4 e, h5 e, h6 e]

/-- **Trees with mirror images are surface trees.** -/
theorem isSurfaceTree : IsSurfaceTree G T where
  isTree := hT.isTree
  adj_smul := hT.adj_smul
  eq_of_isLarge := hT.eq_of_isLarge
  isLarge := hT.isLarge
  exists_tie v a b ha hb hab hK := by
    refine hT.exists_tie_of_out_eq ha hb hab ?_
    by_contra hne
    obtain ⟨L, hL, -, hle, -⟩ := hT.exists_torus ha hb (Ne.symm hne)
    obtain ⟨x, hx, y, hy, hxy⟩ := hK.exists_not_commute
    exact hxy (hL.commute (mul_mem (hle hx) (hle hx)) (mul_mem (hle hy) (hle hy)))
  noInversion := hT.noInversion
  eq_one := hT.eq_one
  eq_of_isFlat := hT.eq_of_isFlat
  isFibreClass_of_adj v a b x ha hb hx hab hax hbx l hl hlv hla hlb hlx :=
    hT.isFibreClass_of_adj ha hb hx hab hax hbx hl hlv hla hlb hlx
  isLarge_of_isFibreClass v a b ha hb hab l hlv hla hlb hno hc := by
    have hl : l ≠ 1 := fun e => hc.ne_one (by rw [e])
    have htorus : ∀ {a b : V}, T.Adj v a → T.Adj v b → a ≠ b → l • a = a → l • b = b →
        (∀ x, T.Adj v x → (PowerClass.mk l).Meets (stabilizer G x) → x = a ∨ x = b) →
          ¬ IsTorusGroup (stabilizer G v ⊓ stabilizer G a) :=
        fun {a b} ha hb hab hla hlb hno hL => by
      obtain ⟨x, hx, hax, hbx, hlx⟩ := hT.exists_third ha hb hab hL hl hlv hla hlb
      exact (hno x hx ⟨l, hlx, rfl⟩).elim hax.symm hbx.symm
    refine absurd hc (IsThin.not_isFibreClass hT (v := v) ⟨fun p q r hp hq hr hcp hcq hcr => ?_,
      fun p hp hcp => ?_⟩ ⟨l, hlv, rfl⟩ ha ⟨l, hla, rfl⟩)
    · rcases hno p hp hcp with rfl | rfl <;> rcases hno q hq hcq with rfl | rfl <;>
        rcases hno r hr hcr with rfl | rfl <;> simp
    · rcases hno p hp hcp with rfl | rfl
      · exact htorus ha hb hab hla hlb hno
      · exact htorus hb ha hab.symm hlb hla fun x hx h => (hno x hx h).symm
  exists_tie_of_mem v a b ha hb hab l hl hlv hla hlb hno :=
    hT.exists_tie_of_out_eq ha hb hab (hT.out_eq ha hb hab hl hlv hla hlb hno)
  even_dist := hT.even_dist
  isTorusGroup_or := hT.isTorusGroup_or
  mk_eq_mk := hT.mk_eq_mk
  exists_adj_of_isFibreClass v a ha hL c hc hca := by
    by_contra! hno
    have hva : c.Meets (stabilizer G v) ∧ c.Meets (stabilizer G a) := by
      obtain ⟨l, hl, e⟩ := hca
      exact ⟨⟨l, hl.1, e⟩, l, hl.2, e⟩
    have h1 : ∀ p, T.Adj v p → c.Meets (stabilizer G p) → p = a := fun p hp hcp =>
      by_contra fun hne => hno p hp hne hcp
    refine IsThin.not_isFibreClass hT (v := v) ⟨fun p q r hp hq hr hcp hcq hcr => ?_,
      fun p hp hcp => ?_⟩ hva.1 ha hva.2 hc
    · exact .inl ((h1 p hp hcp).trans (h1 q hq hcq).symm)
    · rw [h1 p hp hcp]
      exact hL

end IsMirrorTree

end UniversalPairing
