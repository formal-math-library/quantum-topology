import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.Realisation
import Canon.Lemmas.Links3.Proofs.GroupTheory.GraphGroups
import Canon.Published3.BassSerre.Realisation

/-!
# Realisations of a graph of groups

The proofs realise a graph of groups, with its vertex groups in one ambient group, by an action on a
graph: with an element of the acting group for every dart.  The elements for the chosen darts, one
of every edge, make this an official realisation, and every official realisation arises in this way
from exactly one of the proofs.

## Main definitions and results

* `Published3.Links.GraphRealisations.realisationEquiv`: the realisations.
-/

noncomputable section

namespace Published3.Links.GraphRealisations

open LowDimensionalTopology GraphGroups Published3.BassSerre MulAction

universe w

variable {K : Type} [Group K] {V D : Type} {Γ : GraphGroup K V D} {O : Set D}
  (hO : IsOrientation Γ O) {G : Type} [Group G] {P : Type w} [MulAction G P] {X : SimpleGraph P}

include hO in
/-- The edges of the graph are the translates of those at the chosen darts. -/
theorem adj_iff_exists (hX : ∀ (g : G) {x y : P}, X.Adj x y → X.Adj (g • x) (g • y))
    (R : Γ.Realisation G X) (x y : P) : X.Adj x y ↔ ∃ d ∈ O, ∃ g : G,
      s(x, y) = s(g • R.pos (Γ.src d), g • R.elem d • R.pos (Γ.tgt d)) := by
  constructor
  · intro h
    obtain ⟨v, g, rfl⟩ := R.pos_cover x
    have h' := hX g⁻¹ h
    rw [inv_smul_smul] at h'
    obtain ⟨d, rfl, c, hc, hd⟩ := R.dart_cover v _ h'
    have hy : y = (g * c) • R.elem d • R.pos (Γ.tgt d) := by rw [mul_smul, hd, smul_inv_smul]
    have hx : g • R.pos (Γ.src d) = (g * c) • R.pos (Γ.src d) := by rw [mul_smul, hc]
    by_cases hdO : d ∈ O
    · exact ⟨d, hdO, g * c, by rw [hx, hy]⟩
    · refine ⟨Γ.rev d, (hO d).2 hdO, g * c * R.elem d, ?_⟩
      rw [R.elem_rev, mul_smul _ (R.elem d), mul_smul _ (R.elem d), smul_inv_smul, Γ.tgt_rev,
        ← hx, ← hy, Sym2.eq_swap]
  · rintro ⟨d, -, g, h⟩
    have h' := hX g (R.adj d)
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h'
    · exact h'.symm

include hO in
/-- Different chosen darts have edges in different orbits, and no edge is turned around. -/
theorem eq_of_smul_edge (R : Γ.Realisation G X) {d d' : D} (hd : d ∈ O) (hd' : d' ∈ O) (g : G)
    (h : s(g • R.pos (Γ.src d), g • R.elem d • R.pos (Γ.tgt d)) =
      s(R.pos (Γ.src d'), R.elem d' • R.pos (Γ.tgt d'))) :
    d = d' ∧ g • R.pos (Γ.src d) = R.pos (Γ.src d') := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h3 := R.pos_inj _ _ _ h1
    exact ⟨R.dart_inj d d' g h3 (h1.trans (congrArg _ h3.symm)) h2, h1⟩
  · rw [← mul_smul] at h2
    have h3 := R.pos_inj _ _ _ h2
    have h4 := R.dart_inj (Γ.rev d) d' _ h3 (h2.trans (congrArg _ h3.symm)) (by
      rw [R.elem_rev, mul_smul, smul_inv_smul, Γ.tgt_rev, h1])
    exact absurd hd ((hO d).1 (h4 ▸ hd'))

/-- An official realisation, from one of the proofs by an action on the graph. -/
def toRealisation (hX : ∀ (g : G) {x y : P}, X.Adj x y → X.Adj (g • x) (g • y))
    (R : Γ.Realisation G X) : Realisation (graph hO) (tree Γ O) G X where
  vertex := R.pos
  γ e := R.elem e
  existsUnique_vertex x := by
    obtain ⟨v, g, rfl⟩ := R.pos_cover x
    refine ⟨v, ⟨g, rfl⟩, fun w ⟨h, hw⟩ => R.pos_inj w v (g⁻¹ * h) ?_⟩
    rw [mul_smul, inv_smul_eq_iff]
    exact hw
  adj_iff x y := (adj_iff_exists hO hX R x y).trans
    ⟨fun ⟨d, hd, h⟩ => ⟨⟨d, hd⟩, h⟩, fun ⟨e, h⟩ => ⟨e, e.2, h⟩⟩
  edge_unique e e' g h := (eq_of_smul_edge hO R e.2 e'.2 g h).imp_left Subtype.ext
  γ_eq_one e := by
    rintro ⟨v, h, he | he⟩
    · exact he ▸ R.elem_parent v h
    · rw [← inv_eq_one, ← R.elem_rev, ← he]
      exact R.elem_parent v h
  vertexIso v := (MonoidHom.ofInjective (R.incl_injective v)).trans
    (MulEquiv.subgroupCongr (R.range_incl v))
  mem_range_α e g := by
    refine Iff.trans ?_ (R.edge_iff e g)
    exact ⟨fun ⟨c, hc⟩ => hc ▸ c.2, fun h => ⟨⟨g, h⟩, rfl⟩⟩
  map_ω e c := R.tr_eq e c c.2

/-! ### From official realisations -/

section Official

variable (R : Realisation (graph hO) (tree Γ O) G X)

include hO in
/-- Every dart is a chosen one or the opposite of a chosen one. -/
theorem exists_eq_or_eq_rev (d : D) : (∃ e : O, d = e) ∨ ∃ e : O, d = Γ.rev e := by
  by_cases h : d ∈ O
  · exact .inl ⟨⟨d, h⟩, rfl⟩
  · exact .inr ⟨⟨_, (hO d).2 h⟩, (Γ.rev_rev d).symm⟩

open Classical in
/-- The element of a dart. -/
def elem (d : D) : G :=
  if h : d ∈ O then R.γ ⟨d, h⟩ else (R.γ ⟨Γ.rev d, (hO d).2 h⟩)⁻¹

/-- The element of a chosen dart. -/
theorem elem_coe (e : O) : elem hO R e = R.γ e :=
  dif_pos e.2

/-- The element of the opposite of a chosen dart. -/
theorem elem_rev_coe (e : O) : elem hO R (Γ.rev e) = (R.γ e)⁻¹ := by
  rw [elem, dif_neg fun h => (hO e).1 h e.2]
  simp only [Γ.rev_rev]

/-- The inclusion of the group of a vertex. -/
def incl (v : V) : Γ.grp v →* G :=
  (stabilizer G (R.vertex v)).subtype.comp (R.vertexIso v).toMonoidHom

/-- The inclusion depends only on the vertex and on the element of the ambient group. -/
theorem incl_congr {v v' : V} (hv : v = v') {a : Γ.grp v} {a' : Γ.grp v'} (ha : (a : K) = a') :
    incl hO R v a = incl hO R v' a' := by
  subst hv
  exact congrArg _ (Subtype.ext ha)

/-- The elements of the groups of the vertices are those of the stabilizers. -/
theorem exists_incl_eq {v : V} {g : G} (hg : g • R.vertex v = R.vertex v) :
    ∃ a, incl hO R v a = g :=
  ⟨(R.vertexIso v).symm ⟨g, hg⟩, congrArg Subtype.val ((R.vertexIso v).apply_symm_apply ⟨g, hg⟩)⟩

/-- Two vertices in one orbit are equal. -/
theorem vertex_inj {v w : V} {g : G} (h : g • R.vertex v = R.vertex w) : v = w :=
  (R.existsUnique_vertex (R.vertex w)).unique ⟨g, h⟩ ⟨1, one_smul _ _⟩

/-- The edge at the opposite of a chosen dart. -/
theorem smul_edge_rev (e : O) (g : G) :
    s(g • R.vertex (Γ.src (Γ.rev e)), g • elem hO R (Γ.rev e) • R.vertex (Γ.tgt (Γ.rev e))) =
      s((g * (R.γ e)⁻¹) • R.vertex (Γ.src e), (g * (R.γ e)⁻¹) • R.γ e • R.vertex (Γ.tgt e)) := by
  rw [elem_rev_coe, Γ.tgt_rev, mul_smul, mul_smul, inv_smul_smul, Sym2.eq_swap]

/-- The group of an edge is conjugated by the element of the edge. -/
theorem incl_tr (e : O) {a : K} (ha : a ∈ Γ.edge e) :
    incl hO R (Γ.tgt e) ⟨Γ.tr e a, Γ.tr_mem_grp ha⟩ =
      (R.γ e)⁻¹ * incl hO R (Γ.src e) ⟨a, Γ.edge_le e ha⟩ * R.γ e :=
  R.map_ω e ⟨a, ha⟩

/-- The group of an edge, run backwards, is conjugated by the inverse of the element. -/
theorem incl_tr_rev (e : O) {a : K} (ha : a ∈ Γ.edge (Γ.rev e)) :
    incl hO R (Γ.tgt (Γ.rev e)) ⟨Γ.tr (Γ.rev e) a, Γ.tr_mem_grp ha⟩ =
      R.γ e * incl hO R (Γ.tgt e) ⟨a, Γ.edge_le _ ha⟩ * (R.γ e)⁻¹ := by
  have hc : Γ.tr (Γ.rev e) a ∈ Γ.edge e := by
    have := Γ.tr_mem (Γ.rev e) a ha
    rwa [Γ.rev_rev] at this
  have h : Γ.tr e (Γ.tr (Γ.rev e) a) = a := by
    have := Γ.tr_rev (Γ.rev e) a ha
    rwa [Γ.rev_rev] at this
  rw [incl_congr hO R rfl (a := ⟨a, Γ.edge_le _ ha⟩) (a' := ⟨_, Γ.tr_mem_grp hc⟩) h.symm,
    incl_tr hO R e hc, incl_congr hO R (Γ.tgt_rev e) (a' := ⟨_, Γ.edge_le e hc⟩) rfl]
  group

/-- The elements of the group of a vertex fix the vertex. -/
theorem incl_smul {v : V} (a : Γ.grp v) : incl hO R v a • R.vertex v = R.vertex v :=
  (R.vertexIso v a).2

/-- The group of an edge fixes the chosen edge. -/
theorem mem_edge_iff (e : O) (a : Γ.grp (Γ.src e)) : (a : K) ∈ Γ.edge e ↔
    incl hO R (Γ.src e) a • R.γ e • R.vertex (Γ.tgt e) = R.γ e • R.vertex (Γ.tgt e) :=
  ⟨fun h => (R.mem_range_α e a).1 ⟨⟨a, h⟩, rfl⟩,
    fun h => ((R.mem_range_α e a).2 h).elim fun c hc => hc ▸ c.2⟩

/-- The group of an edge, run backwards, fixes the chosen edge. -/
theorem mem_edge_rev_iff (e : O) (a : Γ.grp (Γ.tgt e)) : (a : K) ∈ Γ.edge (Γ.rev e) ↔
    incl hO R (Γ.tgt e) a • (R.γ e)⁻¹ • R.vertex (Γ.src e) = (R.γ e)⁻¹ • R.vertex (Γ.src e) := by
  constructor
  · intro h
    have h1 := incl_smul hO R ⟨Γ.tr (Γ.rev e) a, Γ.tr_mem_grp h⟩
    rw [incl_tr_rev hO R e h, Γ.tgt_rev, mul_smul, mul_smul] at h1
    rw [eq_inv_smul_iff]
    exact h1
  · intro h
    obtain ⟨b, hb⟩ := exists_incl_eq hO R (v := Γ.src e)
      (g := R.γ e * incl hO R (Γ.tgt e) a * (R.γ e)⁻¹) (by
        rw [mul_smul, mul_smul, h, smul_inv_smul])
    have hbe : (b : K) ∈ Γ.edge e := (mem_edge_iff hO R e b).2 (by
      rw [hb, mul_smul, mul_smul, inv_smul_smul, incl_smul])
    have h1 := incl_tr hO R e hbe
    rw [hb] at h1
    have h2 : incl hO R (Γ.tgt e) ⟨Γ.tr e b, Γ.tr_mem_grp hbe⟩ = incl hO R (Γ.tgt e) a := by
      rw [h1]
      group
    have h3 := congrArg Subtype.val ((R.vertexIso (Γ.tgt e)).injective (Subtype.ext h2))
    exact h3 ▸ Γ.tr_mem e b hbe

/-- Different darts have edges in different orbits. -/
theorem dart_inj {d d' : D} {g : G} (h : Γ.src d = Γ.src d')
    (h1 : g • R.vertex (Γ.src d) = R.vertex (Γ.src d))
    (h2 : g • elem hO R d • R.vertex (Γ.tgt d) = elem hO R d' • R.vertex (Γ.tgt d')) : d = d' := by
  -- no element turns a chosen edge around
  have key : ∀ {e e' : O} {g : G}, Γ.src e = Γ.tgt e' →
      g • R.vertex (Γ.src e) = R.vertex (Γ.src e) →
        g • R.γ e • R.vertex (Γ.tgt e) ≠ (R.γ e')⁻¹ • R.vertex (Γ.src e') := by
    intro e e' g h h1 h2
    obtain ⟨rfl, h3⟩ := R.edge_unique e e' (R.γ e' * g) (by
      change s((R.γ e' * g) • R.vertex (Γ.src e), (R.γ e' * g) • R.γ e • R.vertex (Γ.tgt e)) =
        s(R.vertex (Γ.src e'), R.γ e' • R.vertex (Γ.tgt e'))
      rw [mul_smul, mul_smul, h1, h2, smul_inv_smul, h, Sym2.eq_swap])
    have h4 : X.Adj (R.vertex (Γ.src e)) (R.γ e • R.vertex (Γ.tgt e)) :=
      (R.adj_iff _ _).2 ⟨e, 1, by rw [one_smul, one_smul]⟩
    refine h4.ne (h3.symm.trans ?_)
    change (R.γ e * g) • R.vertex (Γ.src e) = _
    rw [mul_smul, h1, h]
  rcases exists_eq_or_eq_rev hO d with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
    rcases exists_eq_or_eq_rev hO d' with ⟨e', rfl⟩ | ⟨e', rfl⟩
  · rw [elem_coe, elem_coe] at h2
    exact congrArg _ (R.edge_unique e e' g (by
      change s(g • R.vertex (Γ.src e), g • R.γ e • R.vertex (Γ.tgt e)) =
        s(R.vertex (Γ.src e'), R.γ e' • R.vertex (Γ.tgt e'))
      rw [h1, h2, h])).1
  · rw [elem_coe, elem_rev_coe, Γ.tgt_rev] at h2
    exact (key h h1 h2).elim
  · rw [elem_coe, elem_rev_coe, Γ.tgt_rev] at h2
    refine (key h.symm (g := g⁻¹) ?_ ?_).elim
    · rw [inv_smul_eq_iff, ← h, h1]
    · rw [← h2, inv_smul_smul]
  · rw [elem_rev_coe, elem_rev_coe, Γ.tgt_rev, Γ.tgt_rev] at h2
    refine congrArg (fun e : O => Γ.rev e) (R.edge_unique e e' (R.γ e' * g * (R.γ e)⁻¹) ?_).1
    change s((R.γ e' * g * (R.γ e)⁻¹) • R.vertex (Γ.src e),
      (R.γ e' * g * (R.γ e)⁻¹) • R.γ e • R.vertex (Γ.tgt e)) =
        s(R.vertex (Γ.src e'), R.γ e' • R.vertex (Γ.tgt e'))
    rw [mul_smul, mul_smul, h2, smul_inv_smul, mul_smul, inv_smul_smul, mul_smul, h1, h]

/-- A realisation of the proofs, from an official one. -/
def ofRealisation : Γ.Realisation G X where
  pos := R.vertex
  elem := elem hO R
  incl := incl hO R
  incl_injective v := (Subgroup.subtype_injective _).comp (R.vertexIso v).injective
  range_incl v := by
    ext g
    exact ⟨fun ⟨a, ha⟩ => ha ▸ (R.vertexIso v a).2, exists_incl_eq hO R⟩
  elem_rev d := by
    rcases exists_eq_or_eq_rev hO d with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rw [elem_rev_coe, elem_coe]
    · rw [Γ.rev_rev, elem_rev_coe, elem_coe, inv_inv]
  elem_parent v h := by
    rcases exists_eq_or_eq_rev hO (Γ.parent v h) with ⟨e, he⟩ | ⟨e, he⟩
    · rw [he, elem_coe]
      exact R.γ_eq_one e ⟨v, h, .inl he⟩
    · rw [he, elem_rev_coe, inv_eq_one]
      exact R.γ_eq_one e ⟨v, h, .inr he⟩
  adj d := by
    rcases exists_eq_or_eq_rev hO d with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · refine (R.adj_iff _ _).2 ⟨e, 1, ?_⟩
      rw [elem_coe, one_smul, one_smul]
    · refine (R.adj_iff _ _).2 ⟨e, (R.γ e)⁻¹, ?_⟩
      have h := smul_edge_rev hO R e 1
      rwa [one_smul, one_smul, one_mul] at h
  edge_iff d a := by
    rcases exists_eq_or_eq_rev hO d with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rw [elem_coe]
      exact mem_edge_iff hO R e a
    · rw [elem_rev_coe, Γ.tgt_rev]
      exact mem_edge_rev_iff hO R e a
  tr_eq d a ha := by
    rcases exists_eq_or_eq_rev hO d with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · rw [elem_coe]
      exact R.map_ω e ⟨a, ha⟩
    · rw [elem_rev_coe, inv_inv]
      exact incl_tr_rev hO R e ha
  pos_inj v w g h := vertex_inj hO R h
  pos_cover x := (R.existsUnique_vertex x).exists
  dart_cover v x h := by
    obtain ⟨e, g, h⟩ := (R.adj_iff _ _).1 h
    rcases Sym2.eq_iff.1 h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · obtain rfl := vertex_inj hO R h1.symm
      exact ⟨e, rfl, g, h1.symm, by rw [elem_coe]⟩
    · rw [← mul_smul] at h1
      obtain rfl := vertex_inj hO R h1.symm
      refine ⟨Γ.rev e, rfl, g * R.γ e, h1.symm, ?_⟩
      rw [elem_rev_coe, mul_smul, smul_inv_smul, Γ.tgt_rev]
  dart_inj _ _ _ := dart_inj hO R

end Official

/-- A realisation of the proofs is given by its vertices, its elements and its inclusions. -/
theorem realisation_ext {R R' : Γ.Realisation G X} (h : R.pos = R'.pos) (h1 : R.elem = R'.elem)
    (h2 : R.incl = R'.incl) : R = R' := by
  cases R
  cases R'
  cases h
  cases h1
  cases h2
  rfl

/-- An official realisation is given by its vertices, its elements and its isomorphisms. -/
theorem official_ext {R R' : Realisation (graph hO) (tree Γ O) G X} (h : R.vertex = R'.vertex)
    (h1 : R.γ = R'.γ) (h2 : ∀ v g, (R.vertexIso v g : G) = R'.vertexIso v g) : R = R' := by
  obtain ⟨⟨v, γ, _, _, _, _⟩, i, _, _⟩ := R
  obtain ⟨⟨v', γ', _, _, _, _⟩, i', _, _⟩ := R'
  obtain rfl : v = v' := h
  obtain rfl : γ = γ' := h1
  obtain rfl : i = i' := funext fun v => MulEquiv.ext fun g => Subtype.ext (h2 v g)
  rfl

/-- **Realisations.**  For an action on a graph the realisations of a graph of groups of the proofs
are the official ones. -/
def realisationEquiv (hX : ∀ (g : G) {x y : P}, X.Adj x y → X.Adj (g • x) (g • y)) :
    Γ.Realisation G X ≃ Realisation (graph hO) (tree Γ O) G X where
  toFun := toRealisation hO hX
  invFun := ofRealisation hO
  left_inv R := realisation_ext rfl (funext fun d => by
    rcases exists_eq_or_eq_rev hO d with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact elem_coe hO _ e
    · exact (elem_rev_coe hO _ e).trans (R.elem_rev e).symm) rfl
  right_inv R := official_ext hO rfl (funext fun e => elem_coe hO R e) fun _ _ => rfl

end Published3.Links.GraphRealisations
