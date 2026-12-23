/-
Groups acting on trees with isomorphic vertex groups, inside a common overgroup.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Structure.Existence

/-!
# Assembly of an isomorphism from its vertex groups

Let groups `X` and `Y` act on trees, and let both map to a group `P`.  Suppose that elements of `P`
match the edges of the trees, so that the orbits correspond, and that each vertex group of `X` is
isomorphic to one of `Y`, by an isomorphism which is conjugation by these elements on the groups of
the edges.  Then `X` and `Y` are isomorphic, and on each vertex group the isomorphism is the given
one up to conjugation.

## Main definitions

* `UniversalPairing.IsDartMatching`: a matching of the oriented edges.
* `UniversalPairing.RespectsMatching`: isomorphisms of vertex groups given by it on the edges.

## Main results

* `UniversalPairing.IsDartMatching.exists_mulEquiv`: the isomorphism.
* `UniversalPairing.IsDartMatching.exists_mulEquiv_rel`: relative to subgroups of vertex groups.
-/

open Function MulAction LowDimensionalTopology

namespace UniversalPairing

universe u

variable {X Y : Type u} {P V V' : Type*} [Group X] [Group Y] [Group P] [MulAction X V]
  [MulAction Y V']

/-- A matching of the oriented edges of two graphs by elements of a group `P` to which both acting
groups map.  It is kept by the actions and by the change of orientation.  Every edge of `T'` is
matched with an edge of `T`, but edges of `T` may be left over: the orbits of the edges of `T'`
correspond to those of the matched edges of `T`.  Edges whose partners start at one vertex start in
one orbit, and the elements that match two given edges induce one map on the group of the edge. -/
structure IsDartMatching (i : X →* P) (j : Y →* P) (T : SimpleGraph V) (T' : SimpleGraph V')
    (r : V × V → V' × V' → P → Prop) : Prop where
  adj {d d' p} : r d d' p → T'.Adj d'.1 d'.2
  smul {d d' p} (x : X) (y : Y) : r d d' p → r (x • d) (y • d') (j y * p * (i x)⁻¹)
  swap {d d' p} : r d d' p → r d.swap d'.swap p
  exists_left {d'} : T'.Adj d'.1 d'.2 → ∃ d p, T.Adj d.1 d.2 ∧ r d d' p
  orbit_left {d e d' p q} : r d d' p → r e d' q → ∃ x : X, x • d = e
  orbit_right {d d' e' p q} : r d d' p → r d e' q → ∃ y : Y, y • d' = e'
  vertex_left {d e d' e' p q} : r d d' p → r e e' q → d'.1 = e'.1 → ∃ x : X, x • d.1 = e.1
  conj_eq {d d' p q} {x : X} : r d d' p → r d d' q → x • d = d → p * i x * p⁻¹ = q * i x * q⁻¹

/-- An isomorphism of two vertex groups respects a matching if it is, on the group of each edge at
the vertex, conjugation by an element that matches this edge. -/
def RespectsMatching (i : X →* P) (j : Y →* P) (T : SimpleGraph V)
    (r : V × V → V' × V' → P → Prop) {a : V} {a' : V'}
    (φ : stabilizer X a ≃* stabilizer Y a') : Prop :=
  ∀ b, T.Adj a b → ∃ b' p, r (a, b) (a', b') p ∧ ∀ g : stabilizer X a,
    ((g : X) • b = b ↔ (φ g : Y) • b' = b') ∧ ((g : X) • b = b → j (φ g) = p * i g * p⁻¹)

/-- In a connected graph with an edge every vertex has a neighbour. -/
theorem exists_adj_of_connected {V : Type*} {T : SimpleGraph V} (hT : T.Connected) {a b : V}
    (hab : T.Adj a b) (v : V) : ∃ w, T.Adj v w := by
  by_cases hv : v = a
  · exact ⟨b, hv ▸ hab⟩
  obtain ⟨W⟩ := hT.preconnected v a
  obtain ⟨w, hw, -⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hv W
  exact ⟨w, hw⟩

/-- A connected graph without edges has one vertex. -/
theorem subsingleton_of_connected {V : Type*} {T : SimpleGraph V} (hT : T.Connected)
    (h : ¬ ∃ a b, T.Adj a b) : Subsingleton V := by
  refine ⟨fun v w => by_contra fun hvw => ?_⟩
  obtain ⟨W⟩ := hT.preconnected v w
  obtain ⟨z, hz, -⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hvw W
  exact h ⟨v, z, hz⟩

/-- A group acting on one point is the stabiliser of this point. -/
theorem bijective_subtype_stabilizer (G : Type*) {W : Type*} [Group G] [MulAction G W]
    [Subsingleton W] (w : W) : Bijective (stabilizer G w).subtype :=
  ⟨Subtype.val_injective, fun g => ⟨⟨g, Subsingleton.elim _ _⟩, rfl⟩⟩

variable {i : X →* P} {j : Y →* P} {T : SimpleGraph V} {T' : SimpleGraph V'}
  {r : V × V → V' × V' → P → Prop}

/-- **Assembly.** Isomorphisms of the vertex groups that are given by a matching on the groups of
the edges make an isomorphism of the groups. -/
theorem IsDartMatching.exists_mulEquiv (h : IsDartMatching i j T T' r) (hj : Injective j)
    (hT : T.IsTree) (hadj : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b))
    (hinv : ∀ (g : X) ⦃a b : V⦄, T.Adj a b → g • a = b → g • b ≠ a)
    (hfin : ∃ s : Finset (V × V), ∀ a b, T.Adj a b → ∃ g : X, (g • a, g • b) ∈ s)
    (hT' : T'.IsTree) (hadj' : ∀ (g : Y) {a b : V'}, T'.Adj a b → T'.Adj (g • a) (g • b))
    (N : ∀ a a', (stabilizer X a ≃* stabilizer Y a') → Prop)
    (hN : ∀ a, ∃ a' φ, N a a' φ) (hNr : ∀ {a a' φ}, N a a' φ → RespectsMatching i j T r φ) :
    ∃ Φ : X ≃* Y, ∀ a, ∃ (x : X) (a' : V') (φ : stabilizer X (x • a) ≃* stabilizer Y a') (y : Y),
      N (x • a) a' φ ∧ ∀ g : stabilizer X (x • a), Φ g = y * φ g * y⁻¹ := by
  by_cases hne : ∃ a b, T.Adj a b
  swap
  · -- two trees with one vertex
    have hne' : ¬ ∃ a b, T'.Adj a b := fun ⟨a, b, hab⟩ => by
      obtain ⟨d, -, hd, -⟩ := h.exists_left (d' := (a, b)) hab
      exact hne ⟨_, _, hd⟩
    have := subsingleton_of_connected hT.connected hne
    have := subsingleton_of_connected hT'.connected hne'
    obtain ⟨a₀⟩ := hT.connected.nonempty
    obtain ⟨a', φ, hφ⟩ := hN a₀
    refine ⟨(MulEquiv.ofBijective _ (bijective_subtype_stabilizer X a₀)).symm.trans (φ.trans
      (MulEquiv.ofBijective _ (bijective_subtype_stabilizer Y a'))), fun a => ⟨1, ?_⟩⟩
    rw [Subsingleton.elim ((1 : X) • a) a₀]
    refine ⟨a', φ, 1, hφ, fun g => ?_⟩
    rw [one_mul, inv_one, mul_one, MulEquiv.trans_apply, show (g : X) =
      MulEquiv.ofBijective _ (bijective_subtype_stabilizer X a₀) g from rfl,
      MulEquiv.symm_apply_apply]
    rfl
  obtain ⟨n, m, Γ, ⟨R⟩⟩ := GraphGroup.exists_realisation hT hadj hinv hfin
  choose q φ hφ using fun v => hN (R.pos v)
  -- the vertex groups of the graph in the second group
  let k : ∀ v, Γ.grp v ≃* stabilizer X (R.pos v) := fun v =>
    (MonoidHom.ofInjective (R.incl_injective v)).trans (MulEquiv.subgroupCongr (R.range_incl v))
  let ρ : ∀ v, Γ.grp v →* Y := fun v =>
    (stabilizer Y (q v)).subtype.comp (((k v).trans (φ v)).toMonoidHom)
  have hρq : ∀ v a, ρ v a • q v = q v := fun v a => (φ v (k v a)).2
  choose t p ht htg using fun d => hNr (hφ (Γ.src d)) _ (R.adj d)
  -- the matched dart, seen from its other end
  have hback : ∀ d, r (R.pos (Γ.src d), R.elem d • R.pos (Γ.tgt d)) (t (Γ.rev d), q (Γ.tgt d))
      (p (Γ.rev d) * (i (R.elem d))⁻¹) := fun d => by
    have h1 := h.smul (R.elem d) 1 (h.swap (ht (Γ.rev d)))
    rw [map_one, one_mul, one_smul] at h1
    have e : R.elem d • (R.pos (Γ.tgt d), R.elem (Γ.rev d) • R.pos (Γ.tgt (Γ.rev d))).swap =
        (R.pos (Γ.src d), R.elem d • R.pos (Γ.tgt d)) := Prod.ext (by
      change R.elem d • R.elem (Γ.rev d) • R.pos (Γ.tgt (Γ.rev d)) = _
      rw [R.elem_rev, smul_inv_smul, Γ.tgt_rev]) rfl
    exact e ▸ h1
  -- the elements of the darts, inverse for opposite ones
  choose y hy using fun d => h.orbit_right (hback d) (ht d)
  let γ : Fin m → Y := fun d => if d < Γ.rev d then y d else (y (Γ.rev d))⁻¹
  have hγrev : ∀ d, γ (Γ.rev d) = (γ d)⁻¹ := fun d => by
    rcases lt_or_gt_of_ne (Γ.rev_ne d) with hd | hd
    · simp only [γ, Γ.rev_rev, if_pos hd, if_neg hd.not_gt, inv_inv]
    · simp only [γ, Γ.rev_rev, if_pos hd, if_neg hd.not_gt]
  have hγ : ∀ d, γ d • q (Γ.tgt d) = t d ∧ γ d • t (Γ.rev d) = q (Γ.src d) := fun d => by
    by_cases hd : d < Γ.rev d
    · rw [show γ d = y d from if_pos hd]
      exact ⟨congrArg Prod.snd (hy d), congrArg Prod.fst (hy d)⟩
    · rw [show γ d = (y (Γ.rev d))⁻¹ from if_neg hd, inv_smul_eq_iff, inv_smul_eq_iff]
      have h1 := hy (Γ.rev d)
      rw [Γ.rev_rev, Γ.tgt_rev] at h1
      exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm⟩
  -- the gluing is conjugation by the element of the dart
  have hglue : ∀ d a (ha : a ∈ Γ.edge d), ρ (Γ.tgt d) ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩ =
      (γ d)⁻¹ * ρ (Γ.src d) ⟨a, Γ.edge_le d ha⟩ * γ d := fun d a ha => by
    have hx := (R.edge_iff d ⟨a, Γ.edge_le d ha⟩).1 ha
    have h1 : j (ρ (Γ.src d) ⟨a, Γ.edge_le d ha⟩) = p d * i (R.incl _ ⟨a, Γ.edge_le d ha⟩) *
        (p d)⁻¹ := (htg d (k _ ⟨a, Γ.edge_le d ha⟩)).2 hx
    have h2 : j (ρ (Γ.tgt d) ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩) = p (Γ.rev d) *
        i (R.incl _ ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩) * (p (Γ.rev d))⁻¹ :=
      (htg (Γ.rev d) (k _ ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩)).2
        ((R.edge_iff (Γ.rev d) ⟨Γ.tr d a, Γ.tr_mem_grp ha⟩).1 (Γ.tr_mem d a ha))
    have h3 := h.smul 1 (γ d)⁻¹ (ht d)
    have e : (γ d)⁻¹ • (q (Γ.src d), t d) = (t (Γ.rev d), q (Γ.tgt d)) :=
      Prod.ext (inv_smul_eq_iff.2 (hγ d).2.symm) (inv_smul_eq_iff.2 (hγ d).1.symm)
    rw [one_smul, map_one, inv_one, mul_one, e] at h3
    have h4 := h.conj_eq h3 (hback d) (x := R.incl _ ⟨a, Γ.edge_le d ha⟩)
      (Prod.ext (R.incl_smul _ _) hx)
    refine hj ?_
    rw [h2, R.tr_eq d a ha, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, h1]
    rw [map_inv] at h4
    simp only [mul_inv_rev, inv_inv, mul_assoc] at h4 ⊢
    exact h4.symm
  obtain ⟨c, -, hc⟩ := Γ.exists_treeProduct γ
  have hnbr : ∀ v, ∃ b b' p, r (R.pos v, b) (q v, b') p := fun v => by
    obtain ⟨a, b, hab⟩ := hne
    obtain ⟨w, hw⟩ := exists_adj_of_connected hT.connected hab (R.pos v)
    obtain ⟨b', p, hp, -⟩ := hNr (hφ v) w hw
    exact ⟨w, b', p, hp⟩
  -- the far end of a dart in the second tree
  have hend : ∀ d, (c (Γ.src d) * γ d * (c (Γ.tgt d))⁻¹) • c (Γ.tgt d) • q (Γ.tgt d) =
      c (Γ.src d) • t d := fun d => by
    rw [mul_smul, mul_smul, inv_smul_smul, (hγ d).1]
  let R' : Γ.Realisation Y T' :=
    { pos := fun v => c v • q v
      elem := fun d => c (Γ.src d) * γ d * (c (Γ.tgt d))⁻¹
      incl := fun v => (MulAut.conj (c v)).toMonoidHom.comp (ρ v)
      incl_injective := fun v => (MulAut.conj (c v)).injective.comp
        (Subtype.val_injective.comp ((k v).trans (φ v)).injective)
      range_incl := fun v => by
        rw [stabilizer_smul_eq_stabilizer_map_conj, MonoidHom.range_comp, MonoidHom.range_comp,
          MonoidHom.range_eq_top.2 ((k v).trans (φ v)).surjective, ← MonoidHom.range_eq_map,
          Subgroup.range_subtype]
      elem_rev := fun d => by
        rw [hγrev, Γ.tgt_rev]
        group
      elem_parent := fun v hv => by
        rw [Γ.tgt_parent, hc v hv, mul_inv_cancel]
      adj := fun d => by
        rw [hend]
        exact hadj' _ (h.adj (ht d))
      edge_iff := fun d a => by
        rw [hend]
        change _ ↔ (c (Γ.src d) * ρ _ a * (c (Γ.src d))⁻¹) • c (Γ.src d) • t d = _
        rw [mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff]
        exact (R.edge_iff d a).trans (htg d (k _ a)).1
      tr_eq := fun d a ha => by
        change c (Γ.tgt d) * ρ _ _ * (c (Γ.tgt d))⁻¹ =
          _ * (c (Γ.src d) * ρ _ _ * (c (Γ.src d))⁻¹) * _
        rw [hglue d a ha]
        group
      pos_inj := fun v w g hg => by
        obtain ⟨b, b', p₁, h1⟩ := hnbr v
        obtain ⟨a, a', p₂, h2⟩ := hnbr w
        obtain ⟨x, hx⟩ := h.vertex_left (h.smul 1 ((c w)⁻¹ * g * c v) h1) h2 (by
          change ((c w)⁻¹ * g * c v) • q v = q w
          rw [mul_smul, mul_smul, hg, inv_smul_smul])
        exact R.pos_inj v w x ((congrArg (x • ·) (one_smul X (R.pos v))).symm.trans hx)
      pos_cover := fun x => by
        obtain ⟨a, b, hab⟩ := hne
        obtain ⟨v₀, b₀, p₀, h0⟩ := hnbr Γ.root
        obtain ⟨z, hz⟩ := exists_adj_of_connected hT'.connected (h.adj h0) x
        obtain ⟨⟨a, b⟩, p₁, hab, h1⟩ := h.exists_left (d' := (x, z)) hz
        obtain ⟨v, g, rfl⟩ := R.pos_cover a
        have h2 := h.smul g⁻¹ 1 h1
        rw [one_smul] at h2
        have hab' := hadj g⁻¹ hab
        rw [inv_smul_smul] at hab'
        obtain ⟨b', p₂, h3, -⟩ := hNr (hφ v) _ hab'
        obtain ⟨y, hy⟩ := h.orbit_right (show r (R.pos v, g⁻¹ • b) _ _ from h3) (by
          convert h2 using 1
          exact Prod.ext (inv_smul_smul g _).symm rfl)
        refine ⟨v, y * (c v)⁻¹, ?_⟩
        rw [mul_smul, inv_smul_smul]
        exact congrArg Prod.fst hy
      dart_cover := fun v x hx => by
        obtain ⟨b₁, b₁', p₁, h1⟩ := hnbr v
        have hx' : T'.Adj (q v) ((c v)⁻¹ • x) := by simpa using hadj' (c v)⁻¹ hx
        obtain ⟨⟨a, b⟩, p₂, hab, h2⟩ := h.exists_left (d' := (q v, (c v)⁻¹ • x)) hx'
        obtain ⟨x₀, rfl⟩ : ∃ x₀ : X, x₀ • R.pos v = a := h.vertex_left h1 h2 rfl
        have hab' : T.Adj (R.pos v) (x₀⁻¹ • b) := by simpa using hadj x₀⁻¹ hab
        obtain ⟨d, rfl, g, hg, hgb⟩ := R.dart_cover v _ hab'
        have h3 := h.smul (x₀ * g)⁻¹ 1 h2
        have e : (x₀ * g)⁻¹ • (x₀ • R.pos (Γ.src d), b) =
            (R.pos (Γ.src d), R.elem d • R.pos (Γ.tgt d)) := Prod.ext
          (by change (x₀ * g)⁻¹ • x₀ • _ = _; rw [mul_inv_rev, mul_smul, inv_smul_smul,
                inv_smul_eq_iff, hg])
          (by change (x₀ * g)⁻¹ • b = _; rw [mul_inv_rev, mul_smul, ← hgb, inv_smul_smul])
        rw [e, one_smul] at h3
        obtain ⟨y, hy⟩ := h.orbit_right (ht d) h3
        refine ⟨d, rfl, c (Γ.src d) * y * (c (Γ.src d))⁻¹, ?_, ?_⟩
        · rw [mul_smul, mul_smul, inv_smul_smul]
          exact congrArg (c (Γ.src d) • ·) (congrArg Prod.fst hy)
        · rw [hend, mul_smul, mul_smul, inv_smul_smul]
          exact (congrArg (c (Γ.src d) • ·) (congrArg Prod.snd hy)).trans (smul_inv_smul _ _)
      dart_inj := fun d d' g hd hg hgd => by
        rw [hend, hend] at hgd
        have h1 := h.smul 1 ((c (Γ.src d))⁻¹ * g * c (Γ.src d)) (ht d)
        have e : ((c (Γ.src d))⁻¹ * g * c (Γ.src d)) • (q (Γ.src d), t d) =
            (q (Γ.src d'), t d') := Prod.ext
          (by change _ • q (Γ.src d) = _; rw [mul_smul, mul_smul, hg, inv_smul_smul, hd])
          (by change _ • t d = _; rw [mul_smul, mul_smul, hgd, hd, inv_smul_smul])
        rw [e, one_smul] at h1
        obtain ⟨x, hx⟩ := h.orbit_left h1 (ht d')
        exact R.dart_inj d d' x hd ((congrArg Prod.fst hx).trans (by rw [hd]))
          (congrArg Prod.snd hx) }
  obtain ⟨Φ₁, h1, -⟩ := R.exists_mulEquiv hT hadj
  obtain ⟨Φ₂, h2, -⟩ := R'.exists_mulEquiv hT' hadj'
  refine ⟨Φ₁.symm.trans Φ₂, fun a => ?_⟩
  obtain ⟨v, g, hg⟩ := R.pos_cover a
  refine ⟨g⁻¹, ?_⟩
  rw [inv_smul_eq_iff.2 hg.symm]
  refine ⟨q v, φ v, c v, hφ v, fun x => ?_⟩
  obtain ⟨a, rfl⟩ := (k v).surjective x
  rw [MulEquiv.trans_apply, show ((k v a : X)) = Φ₁ (Γ.vert v a) from (h1 v a).symm,
    Φ₁.symm_apply_apply, h2]
  rfl

/-- **Assembly relative to subgroups.** If the isomorphisms of the vertex groups also respect given
subgroups up to conjugation, so does the isomorphism of the groups. -/
theorem IsDartMatching.exists_mulEquiv_rel (h : IsDartMatching i j T T' r) (hj : Injective j)
    (hT : T.IsTree) (hadj : ∀ (g : X) {a b : V}, T.Adj a b → T.Adj (g • a) (g • b))
    (hinv : ∀ (g : X) ⦃a b : V⦄, T.Adj a b → g • a = b → g • b ≠ a)
    (hfin : ∃ s : Finset (V × V), ∀ a b, T.Adj a b → ∃ g : X, (g • a, g • b) ∈ s)
    (hT' : T'.IsTree) (hadj' : ∀ (g : Y) {a b : V'}, T'.Adj a b → T'.Adj (g • a) (g • b))
    {ι : Type*} {L : ι → Type*} [∀ k, Group (L k)] (a : ∀ k, L k →* X)
    (b : ∀ k, L k →* Y) (v : ι → V) (hv : ∀ k c, a k c • v k = v k)
    (hφ : ∀ w, ∃ (w' : V') (φ : stabilizer X w ≃* stabilizer Y w'), RespectsMatching i j T r φ ∧
      ∀ k (x : X), x • v k = w → ∃ y : Y, ∀ c (g : stabilizer X w), (g : X) = x * a k c * x⁻¹ →
        (φ g : Y) = y * b k c * y⁻¹) :
    ∃ Φ : X ≃* Y, ∀ k, ∃ y : Y, ∀ c, Φ (a k c) = y * b k c * y⁻¹ := by
  obtain ⟨Φ, hΦ⟩ := h.exists_mulEquiv hj hT hadj hinv hfin hT' hadj' (fun w w' φ =>
    RespectsMatching i j T r φ ∧ ∀ k (x : X), x • v k = w → ∃ y : Y, ∀ c (g : stabilizer X w),
      (g : X) = x * a k c * x⁻¹ → (φ g : Y) = y * b k c * y⁻¹) hφ fun h => h.1
  refine ⟨Φ, fun k => ?_⟩
  obtain ⟨x, a', φ, y, ⟨-, h1⟩, h2⟩ := hΦ (v k)
  obtain ⟨y', hy'⟩ := h1 k x rfl
  refine ⟨(Φ x)⁻¹ * y * y', fun c => ?_⟩
  have hc : x * a k c * x⁻¹ ∈ stabilizer X (x • v k) := by
    rw [mem_stabilizer_iff, mul_smul, inv_smul_smul, mul_smul, hv]
  have h3 := h2 ⟨_, hc⟩
  rw [hy' c ⟨_, hc⟩ rfl, map_mul, map_mul, map_inv] at h3
  rw [show Φ (a k c) = (Φ x)⁻¹ * (Φ x * Φ (a k c) * (Φ x)⁻¹) * Φ x by group, h3]
  group

end UniversalPairing
