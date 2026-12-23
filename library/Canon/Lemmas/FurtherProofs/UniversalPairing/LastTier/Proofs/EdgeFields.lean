/-
Fibre classes and bare tori next to the tori of a part of a closed manifold.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.EdgeSides
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.OuterSides
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.EdgeMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.KleinMatching

/-!
# The two sides of a torus of a part

A part of a closed manifold is cut along tori.  The marks of the closed manifold next to such a
torus are those of the pieces on its two sides.  If none of them is a fibre class, then the torus
itself is a mark.  A solid piece next to the torus determines the vertex on its side.

## Main definitions

* `UniversalPairing.IsSideTree`: the tree of a part and that of a closed manifold.

## Main results

* `UniversalPairing.IsSideTree.isAtVertex_or`: the marks next to a torus.
* `UniversalPairing.IsSideMap.exists_mem_of_colour_eq_zero`: classes next to a torus.
* `UniversalPairing.IsSideTree.solid`, `UniversalPairing.IsSideTree.leaf`,
  `UniversalPairing.IsSideTree.bare`: solid pieces and bare tori.
* `UniversalPairing.IsSideTree.nearMark_smul`, `UniversalPairing.IsSideTree.torusMark_smul`: the
  marks are equivariant.
-/

open Function SimpleGraph MulAction Canon.TreeSplitting LowDimensionalTopology.Splitting

noncomputable section

namespace UniversalPairing

namespace IsSideMap

variable {G Γ V U Q : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U] [MulAction Γ Q]
  {f : G →* Γ} {T : SimpleGraph V} {R : SimpleGraph U} {u : V → V → U} {r : V → Q} {κ : U → Q}
  (h : IsSideMap f T R u r κ) (hR : IsTorusTree Γ R)
include h hR

/-- The group of a torus of a part is a torus group of the closed manifold. -/
theorem isTorusGroup_map {a b : V} (hab : T.Adj a b) :
    IsTorusGroup ((stabilizer G a ⊓ stabilizer G b).map f) := by
  obtain ⟨e⟩ := hR.edge (h.adj hab)
  exact h.stabilizer_eq hab ▸ isTorusGroup_of_mulEquiv e

variable (hV : ∀ v, IsLatticeVertex Γ R v ∨ (∃ t : Γ, IsSeifertVertex R v t) ∨ IsKleinVertex Γ R v)
include hV

/-- **The Klein vertices of a part** are Klein vertices of the closed manifold. -/
theorem isKleinVertex_side (hT : IsTorusTree G T) {v a b : V} (hv : IsKleinVertex G T v)
    (ha : T.Adj v a) (hb : T.Adj v b) (hab : a ≠ b) :
    IsKleinVertex Γ R (u v a) ∧ u v b = u v a := by
  have hadj : ∀ (x : G) {a b : V}, T.Adj a b → T.Adj (x • a) (x • b) := fun x _ _ => hT.smul_adj x
  obtain ⟨k, -, -, hall, -⟩ := hv.exists_exchange hadj ha
  have hE := h.isTorusGroup_map hR ha
  have h1 : ∀ g ∈ (stabilizer G v ⊓ stabilizer G a).map f, g • u v a = u v a ∧ g • u a v = u a v :=
    fun g hg => (h.stabilizer_eq ha).ge hg
  have h2 : ∀ g ∈ (stabilizer G v ⊓ stabilizer G a).map f,
      g • u v b = u v b ∧ g • u b v = u b v := by
    rintro _ ⟨x, hx, rfl⟩
    refine (h.stabilizer_eq hb).ge ⟨x, ⟨hx.1, ?_⟩, rfl⟩
    have h3 := hadj x hb
    rw [show x • v = v from hx.1] at h3
    refine ((hall _ h3).resolve_left fun e => hab ?_).trans ((hall b hb).resolve_left hab.symm).symm
    exact smul_left_cancel x ((show x • a = a from hx.2).trans e.symm)
  obtain ⟨n, hn, hna, hEn⟩ : ∃ n, R.Adj (u v a) n ∧ u a v ≠ n ∧
      (stabilizer G v ⊓ stabilizer G a).map f ≤ stabilizer Γ n := by
    by_cases e : u v b = u v a
    · exact ⟨u b v, e ▸ h.adj hb, fun e' => hab (h.eq_of_side_eq ha.symm hb.symm e' e.symm),
        fun g hg => (h2 g hg).2⟩
    · obtain ⟨n, hn, hbn⟩ := exists_mem_half hR.isTree e
      refine ⟨n, hn, ?_, fun g hg => (smul_eq_of_mem_half hR.isTree (fun g _ _ => hR.smul_adj g) hn
        (self_mem_half _ _) hbn (h1 g hg).1 (h2 g hg).1).2⟩
      rintro rfl
      exact notMem_half_symm hR.isTree hn (h.mem_half hR.isTree ha (h.region_side hb)) hbn
  have hK := hE.isKleinVertex hV (h.adj ha) hn hna (fun g hg => (h1 g hg).1)
    (fun g hg => (h1 g hg).2) hEn
  exact ⟨hK, h.eq_side_of_isKleinVertex hR.isTree ha hK (h.region_side hb)⟩

end IsSideMap

theorem stabilizer_prod {G V : Type*} [Group G] [MulAction G V] (d : V × V) :
    stabilizer G d = stabilizer G d.1 ⊓ stabilizer G d.2 :=
  Subgroup.ext fun _ => Prod.ext_iff

section Colours

variable {G Γ V U Q : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U] [MulAction Γ Q]
  {f : G →* Γ} {T : SimpleGraph V} {R : SimpleGraph U} {u : V → V → U} {r : V → Q} {κ : U → Q}
  (h : IsSideMap f T R u r κ) {d : V × V} (hd : T.Adj d.1 d.2)
include h hd

theorem IsSideMap.stabilizer_inf_eq :
    stabilizer Γ (u d.1 d.2) ⊓ stabilizer Γ (u d.2 d.1) = (stabilizer G d).map f := by
  rw [stabilizer_prod, h.stabilizer_eq hd]

/-- **The fibre class of a Seifert piece next to a torus** has a member in the group of the torus,
so the piece is visible. -/
theorem IsSideMap.exists_isEndFootprint {m : Mark Γ} (hm : m.IsAtVertex R (u d.1 d.2))
    (h0 : m.colour = 0) : IsEndFootprint f R u d (m.footprint f) ∧
      ∃ x ∈ stabilizer G d, x ≠ 1 ∧ x ∈ (m.footprint f).members := by
  cases m with
  | fibre c hc =>
    obtain ⟨t, ht, rfl⟩ := id hm
    obtain ⟨x, hx, rfl⟩ := (h.stabilizer_inf_eq hd).le
      ⟨ht.smul_eq, ht.smul_eq_of_adj (h.adj hd)⟩
    exact ⟨⟨.inl ⟨x, rfl⟩, _, hm, rfl⟩, x, hx, fun e => ht.ne_one (by rw [e, map_one]), rfl⟩
  | rigid => exact absurd h0 one_ne_zero
  | torus => exact hm.elim

/-- **A class next to a torus** has a member in the group of the torus. -/
theorem IsSideMap.exists_mem_of_colour_eq_zero (h0 : (nearFootprint f R u d).colour = 0) :
    ∃ x ∈ stabilizer G d, x ≠ 1 ∧ x ∈ (nearFootprint f R u d).members := by
  by_cases h1 : ∃ t, IsEndFootprint f R u d t
  · obtain ⟨t, ht⟩ := h1
    rw [ht.nearFootprint_eq] at h0 ⊢
    obtain ⟨-, m, hm, rfl⟩ := ht
    exact (h.exists_isEndFootprint hd hm ((Mark.colour_toFootprint m).symm.trans h0)).2
  by_cases h2 : ∃ t, IsEndFootprint f R u d.swap t ∧ t.colour = 0
  · rw [nearFootprint, dif_neg h1, dif_pos h2]
    obtain ⟨⟨-, m, hm, e⟩, h0⟩ := h2.choose_spec
    rw [← e] at h0 ⊢
    obtain ⟨x, hx, hx'⟩ := (h.exists_isEndFootprint hd.symm (d := d.swap) hm
      ((Mark.colour_toFootprint m).symm.trans h0)).2
    refine ⟨x, ?_, hx'⟩
    rw [stabilizer_prod] at hx ⊢
    exact hx.symm
  · rw [nearFootprint, dif_neg h1, dif_neg h2] at h0
    exact absurd (show (2 : Fin 3) = 0 from h0) (by decide)

end Colours

/-- **The tree of a part and that of a closed manifold** with this part.  All pieces of the closed
manifold next to the tori of the part are visible in the part, except those behind the leaves. -/
structure IsSideTree {G Γ V U Q W : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U]
    [MulAction Γ Q] (f : G →* Γ) (E : EdgeMarks V W) (L : Set V) (R : SimpleGraph U)
    (u : V → V → U) (r : V → Q) (κ : U → Q) : Prop where
  injective : Injective f
  /-- Visible footprints determine marks. -/
  eq_of_footprint_eq {m m' : Mark Γ} : (m.footprint f).IsVisible → m'.footprint f = m.footprint f →
    m' = m
  isSideMap : IsSideMap f E.tree R u r κ
  isTorusTree_part : IsTorusTree G E.tree
  isTorusTree : IsTorusTree Γ R
  mem_or v : IsLatticeVertex Γ R v ∨ (∃ t : Γ, IsSeifertVertex R v t) ∨ IsKleinVertex Γ R v
  not_isKleinVertex_of_adj ⦃v w⦄ : R.Adj v w → IsKleinVertex Γ R v → ¬ IsKleinVertex Γ R w
  isKleinVertex v : v ∉ E.inner ∪ E.outer → IsKleinVertex G E.tree v
  not_isKleinVertex {a b} : E.tree.Adj a b → a ∈ E.inner ∪ E.outer → ¬ IsKleinVertex Γ R (u a b)
  isVisible {a b} : E.tree.Adj a b → a ∈ (E.inner ∪ E.outer) \ L → ∀ {m : Mark Γ},
    m.IsAtVertex R (u a b) → (m.footprint f).IsVisible
  leaf_subset : L ⊆ E.outer
  mem_of_adj {a b} : E.tree.Adj a b → a ∈ L → b ∈ (E.inner ∪ E.outer) \ L

namespace IsSideTree

variable {G Γ V U Q W : Type} [Group G] [Group Γ] [MulAction G V] [MulAction Γ U] [MulAction Γ Q]
  {f : G →* Γ} {E : EdgeMarks V W} {L : Set V} {R : SimpleGraph U} {u : V → V → U} {r : V → Q}
  {κ : U → Q} (h : IsSideTree f E L R u r κ) {d e : V × V} (hde : E.IsOpposite d e)
include h hde

/-- The two sides of a torus have the same group. -/
theorem stabilizer_eq : stabilizer G e = stabilizer G d := by
  have hT := h.isTorusTree_part
  rcases hde.swap_or with rfl | ⟨h2, h3⟩
  · rw [stabilizer_prod, stabilizer_prod, inf_comm]
    rfl
  · have key : ∀ {a b : V}, E.tree.Adj a d.2 → E.tree.Adj b d.2 → a ≠ b → ∀ x : G, x • d.2 = d.2 →
        x • a = a → x • b = b := fun {a b} ha hb hab x hx hxa => by
      obtain ⟨z, -, -, hall, -⟩ := (h.isKleinVertex _ h3).exists_exchange
        (fun x _ _ => hT.smul_adj x) ha.symm
      have h4 := hT.smul_adj x hb.symm
      rw [hx] at h4
      refine ((hall _ h4).resolve_left fun e => hab ?_).trans
        ((hall b hb.symm).resolve_left hab.symm).symm
      exact smul_left_cancel x (hxa.trans e.symm)
    have he := hde.adj_right
    rw [← h2] at he
    rw [stabilizer_prod, stabilizer_prod, ← h2]
    exact le_antisymm (fun x hx => ⟨key he hde.adj_left hde.ne.symm x hx.2 hx.1, hx.2⟩)
      fun x hx => ⟨key hde.adj_left he hde.ne x hx.2 hx.1, hx.2⟩

/-- **The marks next to a torus** are those of the pieces on its two sides. -/
theorem isAtVertex_or {m : Mark Γ} (hm : m.IsNextTo ((stabilizer G d).map f)) :
    m.IsAtVertex R (u d.1 d.2) ∨ m.IsAtVertex R (u e.1 e.2) := by
  have hR := h.isTorusTree
  have hinf := h.isSideMap.stabilizer_inf_eq hde.adj_left
  have hE : IsTorusGroup ((stabilizer G d).map f) := by
    rw [stabilizer_prod]
    exact h.isSideMap.isTorusGroup_map hR hde.adj_left
  obtain ⟨x, hx, h1⟩ := hE.exists_isAtVertex hR h.mem_or h.not_isKleinVertex_of_adj
    (h.isSideMap.adj hde.adj_left) (hinf.ge.trans inf_le_left) (hinf.ge.trans inf_le_right) hm
  rcases h1 with h1 | (rfl | ⟨h1, -⟩)
  · rcases hde.swap_or with rfl | ⟨h2, h3⟩
    · obtain rfl := h1.resolve_right fun h1 => h.not_isKleinVertex hde.adj_right hde.mem_right h1.1
      exact .inr hx
    · have he := hde.adj_right.symm
      rw [← h2] at he ⊢
      obtain ⟨h4, h5⟩ := h.isSideMap.isKleinVertex_side hR h.mem_or h.isTorusTree_part
        (h.isKleinVertex _ h3) hde.adj_left.symm he hde.ne
      have hx' := (h1.resolve_left fun e => hx.not_isKleinVertex hR (e ▸ h4)).2
      obtain ⟨z, -, -, hall, -⟩ := h4.exists_exchange (fun x _ _ => hR.smul_adj x)
        (h.isSideMap.adj hde.adj_left.symm)
      refine (hall x hx').imp (fun e => by rwa [← e]) fun e => ?_
      have h6 := (hall _ (h5 ▸ h.isSideMap.adj he)).resolve_left fun e =>
        hde.ne (h.isSideMap.eq_of_side_eq hde.adj_left he.symm e.symm h5.symm)
      rwa [h6, ← e]
  · exact .inl hx
  · exact (h.not_isKleinVertex hde.adj_left hde.mem_left h1).elim

/-- **A torus without fibre classes next to it** is bare. -/
theorem isBareTorus (hd : (nearFootprint f R u d).colour ≠ 0)
    (he : (nearFootprint f R u e).colour ≠ 0) : IsBareTorus ((stabilizer G d).map f) := by
  have key : ∀ {d : V × V}, E.tree.Adj d.1 d.2 → (nearFootprint f R u d).colour ≠ 0 →
      ∀ {m : Mark Γ}, m.IsAtVertex R (u d.1 d.2) → m.colour ≠ 0 := fun hd h0 m hm h1 => h0 <| by
    rw [(h.isSideMap.exists_isEndFootprint hd hm h1).1.nearFootprint_eq]
    exact (Mark.colour_toFootprint m).trans h1
  refine ⟨?_, fun c hc hm => ?_⟩
  · rw [← h.isSideMap.stabilizer_inf_eq hde.adj_left]
    exact h.isTorusTree.isFlat h.mem_or h.not_isKleinVertex_of_adj (h.isSideMap.adj hde.adj_left)
  · rcases h.isAtVertex_or hde (m := .fibre c hc) hm with h1 | h1
    exacts [key hde.adj_left hd h1 rfl, key hde.adj_right he h1 rfl]

omit hde

/-- The piece next to a torus is visible, except behind the leaves. -/
theorem exists_isEndFootprint (hd : E.tree.Adj d.1 d.2) (hL : d.1 ∈ (E.inner ∪ E.outer) \ L) :
    ∃ m : Mark Γ, m.IsAtVertex R (u d.1 d.2) ∧ IsEndFootprint f R u d (m.footprint f) ∧
      nearFootprint f R u d = m.footprint f := by
  obtain ⟨m, hm⟩ : ∃ m : Mark Γ, m.IsAtVertex R (u d.1 d.2) := by
    rcases h.mem_or (u d.1 d.2) with h1 | ⟨t, h1⟩ | h1
    · exact ⟨.rigid _ ((h.isTorusTree.isSolidPiece_iff h.mem_or).2 ⟨_, h1, rfl⟩), h1, rfl⟩
    · exact ⟨.fibre _ h1.isFibreClass, t, h1, rfl⟩
    · exact (h.not_isKleinVertex hd hL.1 h1).elim
  have h1 : IsEndFootprint f R u d (m.footprint f) := ⟨h.isVisible hd hL hm, m, hm, rfl⟩
  exact ⟨m, hm, h1, h1.nearFootprint_eq⟩

/-- **A torus of the boundary that no fibre class meets** is next to a solid piece. -/
theorem leaf (hde : E.IsOpposite d e) (h2 : (nearFootprint f R u d).colour = 2) :
    d.1 ∈ L ∧ nearFootprint f R u d = torusFootprint d ∧ (nearFootprint f R u e).colour = 1 := by
  have key : ∀ {d : V × V} {t : Footprint G}, IsEndFootprint f R u d t → t.colour ≠ 2 := by
    rintro d _ ⟨-, m, hm, rfl⟩ h2
    cases m with
    | fibre => exact absurd (show (0 : Fin 3) = 2 from h2) (by decide)
    | rigid => exact absurd (show (1 : Fin 3) = 2 from h2) (by decide)
    | torus => exact hm
  have h1 : ¬ ∃ t, IsEndFootprint f R u d t := fun ⟨t, ht⟩ => key ht (ht.nearFootprint_eq ▸ h2)
  have hL : d.1 ∈ L := by
    by_contra hL
    obtain ⟨m, -, hm, -⟩ := h.exists_isEndFootprint hde.adj_left ⟨hde.mem_left, hL⟩
    exact h1 ⟨_, hm⟩
  have h3 : ¬ ∃ t, IsEndFootprint f R u d.swap t ∧ t.colour = 0 := fun h3 => by
    rw [nearFootprint, dif_neg h1, dif_pos h3, h3.choose_spec.2] at h2
    exact absurd h2 (by decide)
  obtain rfl := hde.swap_or.resolve_right fun h4 => h4.2 (h.mem_of_adj hde.adj_left hL).1
  obtain ⟨m, -, hm, e⟩ := h.exists_isEndFootprint (d := d.swap) hde.adj_left.symm
    (h.mem_of_adj hde.adj_left hL)
  refine ⟨hL, by rw [nearFootprint, dif_neg h1, dif_neg h3], ?_⟩
  have h4 := key hm
  have h5 : (m.footprint f).colour ≠ 0 := fun h0 => h3 ⟨_, hm, h0⟩
  rw [e]
  generalize (m.footprint f).colour = c at h4 h5
  decide +revert

/-- **A solid piece next to a torus** keeps the vertex, and its group is not commutative. -/
theorem solid (hd : E.tree.Adj d.1 d.2) (h1 : (nearFootprint f R u d).colour = 1) :
    (∀ x : G, x • nearFootprint f R u d = nearFootprint f R u d → x • d.1 = d.1) ∧
      ∃ x y : G, x • nearFootprint f R u d = nearFootprint f R u d ∧
        y • nearFootprint f R u d = nearFootprint f R u d ∧ ¬ Commute x y := by
  obtain ⟨t, ht⟩ : ∃ t, IsEndFootprint f R u d t := by
    by_contra h2
    by_cases h3 : ∃ t, IsEndFootprint f R u d.swap t ∧ t.colour = 0
    · rw [nearFootprint, dif_neg h2, dif_pos h3, h3.choose_spec.2] at h1
      exact absurd h1 (by decide)
    · rw [nearFootprint, dif_neg h2, dif_neg h3] at h1
      exact absurd (show (2 : Fin 3) = 1 from h1) (by decide)
  rw [ht.nearFootprint_eq] at h1 ⊢
  obtain ⟨hv, m, hm, rfl⟩ := ht
  cases m with
  | fibre => exact absurd (show (0 : Fin 3) = 1 from h1) (by decide)
  | torus => exact hm.elim
  | rigid K hK =>
    obtain ⟨hl, rfl⟩ := hm
    refine ⟨fun x hx => ?_, ?_⟩
    · have h2 := h.eq_of_footprint_eq hv ((Mark.footprint_map_conj f x _).trans hx)
      simp only [Mark.map, Mark.rigid.injEq] at h2
      have h3 : f x • u d.1 d.2 = u d.1 d.2 :=
        (hl.isUnsplit.existsUnique_le_stabilizer h.isTorusTree.isCommutativeTree).unique
          (h2.symm.trans (stabilizer_smul_eq_stabilizer_map_conj _ _).symm).le le_rfl
      refine h.isSideMap.smul_eq_of_region h.isTorusTree.isTree h.isTorusTree_part.isTree
        (fun x _ _ => h.isTorusTree_part.smul_adj x) hd ?_
      rw [← h.isSideMap.region_side hd, ← h.isSideMap.smul_region, h3]
    · have key : ∀ {x : G}, f x ∈ stabilizer Γ (u d.1 d.2) →
          x • (Mark.rigid _ hK).footprint f = (Mark.rigid _ hK).footprint f := fun {x} hx => by
        rw [← Mark.footprint_map_conj]
        simp only [Mark.map]
        congr 2
        exact Subgroup.mem_normalizer_iff_map_conj_eq.1 (Subgroup.le_normalizer hx)
      obtain ⟨x, hx, y, hy, hxy⟩ := hv
      exact ⟨x, y, key hx, key hy, hxy⟩

/-- **A torus that no fibre class meets** is a mark. -/
theorem bare (hde : E.IsOpposite d e) (hd : (nearFootprint f R u d).colour ≠ 0)
    (he : (nearFootprint f R u e).colour ≠ 0) : ∃ m : Mark Γ, (m.footprint f).IsVisible ∧
      m.footprint f = torusFootprint d := by
  have hP := h.isBareTorus hde hd he
  have e : ((stabilizer G d).map f).comap f = stabilizer G d :=
    Subgroup.comap_map_eq_self_of_injective h.injective _
  refine ⟨.torus _ hP, fun h0 => hP.not_isCyclic ?_, Footprint.ext rfl (congrArg SetLike.coe e) e⟩
  have h1 : stabilizer G d = ⊥ := e.symm.trans h0
  rw [h1, Subgroup.map_bot]
  exact isCyclic_of_subsingleton

/-- **The footprint next to a torus** is that of a mark. -/
theorem exists_footprint_eq (hd : E.tree.Adj d.1 d.2) (h1 : d.1 ∈ E.inner ∪ E.outer) :
    ∃ m : Mark Γ, (m.footprint f).IsVisible ∧ m.footprint f = nearFootprint f R u d := by
  by_cases h2 : ∃ t, IsEndFootprint f R u d t
  · obtain ⟨t, ht⟩ := h2
    obtain ⟨hv, m, hm, rfl⟩ := id ht
    exact ⟨m, hv, ht.nearFootprint_eq.symm⟩
  have hL : d.1 ∈ L := by
    by_contra hL
    obtain ⟨m, -, hm, -⟩ := h.exists_isEndFootprint hd ⟨h1, hL⟩
    exact h2 ⟨_, hm⟩
  by_cases h3 : ∃ t, IsEndFootprint f R u d.swap t ∧ t.colour = 0
  · obtain ⟨hv, m, -, e⟩ := h3.choose_spec.1
    exact ⟨m, e ▸ hv, by rw [nearFootprint, dif_neg h2, dif_pos h3, e]⟩
  · have hde : E.IsOpposite d d.swap :=
      ⟨hd, hd.symm, h1, (h.mem_of_adj hd hL).1, hd.ne, .inl rfl⟩
    have h4 : nearFootprint f R u d = torusFootprint d := by
      rw [nearFootprint, dif_neg h2, dif_neg h3]
    have h5 : (nearFootprint f R u d).colour = 2 := congrArg Footprint.colour h4
    rw [h4]
    exact h.bare hde (by rw [h5]; decide) (by rw [(h.leaf hde h5).2.2]; decide)

section Marks

variable {M : Set (Footprint G)} (hM : ∀ m : Mark Γ, (m.footprint f).IsVisible → m.footprint f ∈ M)
  (w : M)
include hM

theorem coe_nearMark (hd : E.tree.Adj d.1 d.2) (h1 : d.1 ∈ E.inner ∪ E.outer) :
    (nearMark f R u d w).1 = nearFootprint f R u d := by
  obtain ⟨m, hm, e⟩ := h.exists_footprint_eq hd h1
  rw [nearMark, dif_pos (e ▸ hM m hm)]

theorem coe_torusMark (hde : E.IsOpposite d e) (hd : (nearFootprint f R u d).colour ≠ 0)
    (he : (nearFootprint f R u e).colour ≠ 0) :
    (torusMark f R u d w).1 = torusFootprint d := by
  obtain ⟨m, hm, e⟩ := h.bare hde hd he
  rw [torusMark, dif_pos (e ▸ hM m hm)]

variable [MulAction G M] (hsmul : ∀ (x : G) (w : M), (x • w).1 = x • w.1)
include hsmul

theorem nearMark_smul (x : G) (hd : E.tree.Adj d.1 d.2) (h1 : d.1 ∈ E.inner ∪ E.outer)
    (h2 : x • d.1 ∈ E.inner ∪ E.outer) : nearMark f R u (x • d) w = x • nearMark f R u d w := by
  have hadj := fun (x : G) {a b : V} => h.isTorusTree_part.smul_adj x (a := a) (b := b)
  refine Subtype.ext ?_
  rw [hsmul, h.coe_nearMark hM w hd h1, h.coe_nearMark hM w (d := x • d) (hadj x hd) h2]
  exact h.isSideMap.nearFootprint_smul h.isTorusTree h.mem_or hadj hd x

theorem torusMark_smul (x : G) (hd : E.tree.Adj d.1 d.2) (h1 : d.1 ∈ E.inner ∪ E.outer)
    (h2 : x • d.1 ∈ E.inner ∪ E.outer) : torusMark f R u (x • d) w = x • torusMark f R u d w := by
  have key : ∀ (x : G) (d : V × V), torusFootprint d ∈ M → torusFootprint (x • d) ∈ M :=
    fun x d hd => by
      rw [torusFootprint_smul]
      exact hsmul x ⟨_, hd⟩ ▸ (x • (⟨_, hd⟩ : M)).2
  by_cases h3 : torusFootprint d ∈ M
  · refine Subtype.ext ?_
    rw [hsmul, torusMark, torusMark, dif_pos h3, dif_pos (key x d h3)]
    exact torusFootprint_smul x d
  · have h4 : torusFootprint (x • d) ∉ M := fun h4 => h3 (inv_smul_smul x d ▸ key x⁻¹ _ h4)
    rw [torusMark, torusMark, dif_neg h3, dif_neg h4]
    exact h.nearMark_smul hM w hsmul x hd h1 h2

end Marks

end IsSideTree

end UniversalPairing
