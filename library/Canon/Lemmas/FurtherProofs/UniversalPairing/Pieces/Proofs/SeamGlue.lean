/-
Equivariant maps on a union of two spaces from equivariant maps on its parts.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Blocks.Connected
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.UnionMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.ClassTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.SeamUnion

/-!
# Gluing of equivariant maps along a surface

Let a space be the union of two parts along a surface, such that the pieces of the universal cover
over the two parts are the vertices of a tree.  Natural points of the fundamental group are given,
and every point has a subtree.  The marks of a part are the points whose subtree contains the vertex
of this part.  Then the equivariant maps of the points are the pairs of equivariant maps of the
marks of the two parts that agree at the edges.

## Main definitions

* `UniversalPairing.seamPath`: a path through the first part, the surface and the second part.
* `UniversalPairing.IsMarkedUnion`: the marks of the two parts of a space.

## Main results

* `UniversalPairing.stabilizer_of_range`: the stabiliser of a piece over an embedded space.
* `UniversalPairing.exists_equivariant_glue`: gluing on a tree with two orbits of vertices.
* `UniversalPairing.IsMarkedUnion.existsUnique_spaceMap`: gluing on a union of two spaces.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB Manifold Topology FieldTheoryResults.UniversalPairing FundamentalGroup FiniteGauge
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)

noncomputable section

namespace UniversalPairing

section Range

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {f : C(Y, M)} {x₀ : M}

/-- **The stabiliser of a piece over an embedded space** is the image of its fundamental group. -/
theorem stabilizer_of_range (hf : IsEmbedding f) (y : Y) (κ : Path x₀ (f y)) :
    MulAction.stabilizer (FundamentalGroup M x₀)
        (Piece.of (W := range f) (mem_range_self y) (qmk κ)) =
      ((fundamentalGroupMulEquivOfPath κ).symm.toMonoidHom.comp
        (FundamentalGroup.map f y)).range := by
  ext g
  rw [MulAction.mem_stabilizer_iff, Piece.smul_mk_eq_iff]
  constructor
  · rintro ⟨c, rfl⟩
    obtain ⟨c, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective hf.toHomeomorph y).2 c
    refine ⟨c, ?_⟩
    induction c using Path.Homotopic.Quotient.ind with
    | mk l => rfl
  · rintro ⟨c, rfl⟩
    refine ⟨FundamentalGroup.map (hf.toHomeomorph : C(Y, range f)) y c, ?_⟩
    induction c using Path.Homotopic.Quotient.ind with
    | mk l => rfl

/-- Pieces over an embedded space do not change along its paths. -/
theorem of_range_trans {y y' : Y} (p : Quotient x₀ (f y)) (η : Path y y') :
    Piece.of (W := range f) (mem_range_self y') (p.trans (qmk (η.map f.continuous))) =
      Piece.of (mem_range_self y) p :=
  Piece.of_trans _ _ p _ fun _ => mem_range_self _

end Range

section Glue

open SimpleGraph Canon.TreeSplitting LowDimensionalTopology.Splitting

/-- **Equivariant functions from two vertices.**  Let every point of a set with an action of `Γ`
have a subtree, and let every edge of the tree be a translate of an edge from `a` to some `δ k • b`.
Then equivariant functions of the points at `a` and at `b`, which agree at these edges, come from
an equivariant function of all points. -/
theorem exists_equivariant_glue {Γ G E W V K : Type*} [Group Γ] [Group G] [MulAction Γ V]
    [MulAction Γ W] [MulAction G E] {T : SimpleGraph V} (hT : T.IsTree) (φ : Γ →* G)
    {S : W → Set V} (hne : ∀ w, (S w).Nonempty)
    (hS : ∀ w, ∀ x ∈ S w, ∀ y ∈ S w, ∀ z, Between T x y z → z ∈ S w)
    (hsmul : ∀ (γ : Γ) w, ∀ v ∈ S w, γ • v ∈ S (γ • w)) {a b : V} (hab : ∀ γ : Γ, γ • a ≠ b)
    (hV : ∀ v, (∃ γ : Γ, γ • a = v) ∨ ∃ γ : Γ, γ • b = v) (δ : K → Γ)
    (hE : ∀ v w, T.Adj v w → ∃ (γ : Γ) (k : K),
      (γ • a = v ∧ γ • δ k • b = w) ∨ (γ • a = w ∧ γ • δ k • b = v))
    {f g : W → E} (hf : ∀ γ : Γ, γ • a = a → ∀ w, a ∈ S w → f (γ • w) = φ γ • f w)
    (hg : ∀ γ : Γ, γ • b = b → ∀ w, b ∈ S w → g (γ • w) = φ γ • g w)
    (hfg : ∀ k w, a ∈ S w → δ k • b ∈ S w → f w = φ (δ k) • g ((δ k)⁻¹ • w)) :
    ∃ F : W → E, (∀ (γ : Γ) w, F (γ • w) = φ γ • F w) ∧ (∀ w, a ∈ S w → F w = f w) ∧
      ∀ w, b ∈ S w → F w = g w := by
  classical
  have hinv : ∀ (γ : Γ) w v, γ • v ∈ S w → v ∈ S (γ⁻¹ • w) := fun γ w v h => by
    have := hsmul γ⁻¹ w _ h
    rwa [inv_smul_smul] at this
  -- the function at a vertex
  let Φ : V → W → E := fun v w =>
    if h : ∃ γ : Γ, γ • a = v then φ h.choose • f (h.choose⁻¹ • w)
    else if h : ∃ γ : Γ, γ • b = v then φ h.choose • g (h.choose⁻¹ • w) else f w
  have key : ∀ {u : V} {f : W → E},
      (∀ γ : Γ, γ • u = u → ∀ w, u ∈ S w → f (γ • w) = φ γ • f w) → ∀ (γ γ' : Γ) w,
        γ • u = γ' • u → γ • u ∈ S w → φ γ • f (γ⁻¹ • w) = φ γ' • f (γ'⁻¹ • w) :=
    fun {u f} hf γ γ' w e h => by
      have e' : (γ'⁻¹ * γ) • u = u := by rw [mul_smul, e, inv_smul_smul]
      have := hf _ e' _ (hinv γ w u h)
      rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one] at this
      rw [this, smul_smul, map_mul, ← mul_assoc, map_inv, mul_inv_cancel, one_mul]
  have hΦa : ∀ (γ : Γ) w, γ • a ∈ S w → Φ (γ • a) w = φ γ • f (γ⁻¹ • w) := fun γ w h => by
    have hex : ∃ γ' : Γ, γ' • a = γ • a := ⟨γ, rfl⟩
    exact (dif_pos hex).trans (key hf _ _ w hex.choose_spec (hex.choose_spec.symm ▸ h))
  have hΦb : ∀ (γ : Γ) w, γ • b ∈ S w → Φ (γ • b) w = φ γ • g (γ⁻¹ • w) := fun γ w h => by
    have hno : ¬ ∃ γ' : Γ, γ' • a = γ • b := fun ⟨γ', e⟩ => hab (γ⁻¹ * γ') (by
      rw [mul_smul, e, inv_smul_smul])
    have hex : ∃ γ' : Γ, γ' • b = γ • b := ⟨γ, rfl⟩
    exact (dif_neg hno).trans ((dif_pos hex).trans
      (key hg _ _ w hex.choose_spec (hex.choose_spec.symm ▸ h)))
  have hedge : ∀ (γ : Γ) k w, γ • a ∈ S w → γ • δ k • b ∈ S w →
      Φ (γ • a) w = Φ (γ • δ k • b) w := fun γ k w h h' => by
    rw [hΦa γ w h, smul_smul, hΦb _ w (by rwa [← smul_smul]), hfg k _ (hinv γ w a h)
      (hinv γ w _ h'), smul_smul, map_mul, mul_inv_rev, smul_smul]
  obtain ⟨F, hF, hF'⟩ := existsUnique_glue hT hne hS Φ fun v w h z hv hw => by
    obtain ⟨γ, k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hE v w h
    · exact hedge γ k z hv hw
    · exact (hedge γ k z hw hv).symm
  have hone : ∀ v : V, (1 : Γ) • v = v := one_smul Γ
  refine ⟨F, fun γ w => ?_, fun w h => ?_, fun w h => ?_⟩
  · obtain ⟨v, hv⟩ := hne w
    rw [hF v w hv, hF _ _ (hsmul γ w v hv)]
    rcases hV v with ⟨γ', rfl⟩ | ⟨γ', rfl⟩
    · have h := hsmul γ w _ hv
      rw [smul_smul] at h ⊢
      rw [hΦa _ _ h, hΦa _ _ hv, smul_smul, map_mul, smul_smul]
      congr 2
      group
    · have h := hsmul γ w _ hv
      rw [smul_smul] at h ⊢
      rw [hΦb _ _ h, hΦb _ _ hv, smul_smul, map_mul, smul_smul]
      congr 2
      group
  · have := hΦa 1 w (by rwa [hone])
    rw [hone, map_one, one_smul, inv_one, one_smul] at this
    exact (hF a w h).trans this
  · have := hΦb 1 w (by rwa [hone])
    rw [hone, map_one, one_smul, inv_one, one_smul] at this
    exact (hF b w h).trans this

end Glue

section Space

variable {Y Y' S X : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace S]
  [TopologicalSpace X] {f : C(Y, X)} {g : C(Y', X)} {σ : C(S, Y)} {σ' : C(S, Y')}

/-- A path which leads through the first part of a space to the seam, and then through the second
part. -/
def seamPath (hσ : ∀ s, f (σ s) = g (σ' s)) {y : Y} {y' : Y'} {s : S} (p : Path y (σ s))
    (q : Path y' (σ' s)) : Path (f y) (g y') :=
  (p.map f.continuous).trans ((q.symm.map g.continuous).cast (hσ s) rfl)

/-- The transport along such a path. -/
theorem toFun_seamPath {G : Type*} [Group G] (hσ : ∀ s, f (σ s) = g (σ' s)) {y : Y} {y' : Y'}
    {s : S} (p : Path y (σ s)) (q : Path y' (σ' s)) (ρ : PathTransport X G) :
    ρ.toFun (seamPath hσ p q) = (ρ.comap f).toFun p * ((ρ.comap g).toFun q)⁻¹ := by
  have hcast : ∀ {x x' y : X} (p : Path x' y) (e : x = x'),
      ρ.toFun (p.cast e rfl) = ρ.toFun p := fun p e => by
    subst e
    rfl
  rw [seamPath, ρ.map_trans, hcast]
  exact congrArg (_ * ·) ((ρ.comap g).toFun_symm q)

variable (hσ : ∀ s, f (σ s) = g (σ' s))

/-- **Orbits of edges.**  Every edge of the graph of the seam is a translate of an edge from the
piece of the base point, in the first part, to a piece of the second part. -/
theorem exists_smul_eq_of_adj {K : Type*} {y : Y} {y' : Y'} {r : K → S}
    (hr : ∀ s, ∃ k, Joined (r k) s) (p : ∀ k, Path y (σ (r k))) (q : ∀ k, Path y' (σ' (r k)))
    (hfg : range f ∩ range g ⊆ range (f ∘ σ)) {v w}
    (h : (seamGraph (range f) (range g) (f y)).Adj (.inl v) (.inr w)) :
    ∃ (γ : FundamentalGroup X (f y)) (k : K),
      γ • Piece.of (mem_range_self y) (.refl (f y)) = v ∧
      γ • Piece.of (mem_range_self y') (qmk (seamPath hσ (p k) (q k))) = w := by
  obtain ⟨e, rfl, rfl⟩ := seamGraph_adj_inl_inr.1 h
  obtain ⟨x, hx, c, rfl⟩ := e.exists_of
  obtain ⟨s, rfl⟩ := hfg hx
  obtain ⟨k, ⟨β⟩⟩ := hr s
  let β' : Path (f (σ (r k))) (f (σ s)) := (β.map σ.continuous).map f.continuous
  let u : Path (f y) (f (σ (r k))) := (p k).map f.continuous
  let v : Path (f (σ (r k))) (g y') := ((q k).symm.map g.continuous).cast (hσ _) rfl
  have hβ : ∀ t, β' t ∈ range f ∩ range g := fun t => ⟨⟨σ (β t), rfl⟩, σ' (β t), (hσ _).symm⟩
  have hrange : ∀ {R : Set X} {x y z : X} (p : Path x y) (q : Path y z), (∀ t, p t ∈ R) →
      (∀ t, q t ∈ R) → ∀ t, (p.trans q) t ∈ R := fun {R x y z} p q hp hq t => by
    have := mem_range_self (f := p.trans q) t
    rw [Path.trans_range] at this
    rcases this with ⟨t', e⟩ | ⟨t', e⟩
    exacts [e ▸ hp t', e ▸ hq t']
  refine ⟨(FundamentalGroup.fromPath (c.trans (qmk (β'.symm.trans u.symm))))⁻¹, k, ?_, ?_⟩
  · rw [Piece.smul_of, inv_inv]
    refine (congrArg (Piece.of _) (Path.Homotopic.Quotient.trans_refl _)).trans ?_
    exact Piece.of_trans hx.1 (mem_range_self y) c _
      (hrange _ _ (fun t => (hβ _).1) fun t => mem_range_self _)
  · rw [Piece.smul_of, inv_inv]
    refine Eq.trans (congrArg (Piece.of _) ?_) (Piece.of_trans hx.2 (mem_range_self y') c
      (β'.symm.trans v) (hrange _ _ (fun t => (hβ _).2) fun t => mem_range_self _))
    change (c.trans (qmk (β'.symm.trans u.symm))).trans (qmk (u.trans v)) = _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.mk_symm]
    rw [← Path.Homotopic.Quotient.trans_assoc (qmk u).symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]

/-- **Marks of a union.**  The points `W` and `W'` of two parts of a space `X`, at base points, are
points of the fundamental group of `X`.  Every point of this group has a subtree of the tree of the
seam, and it comes from a part when its subtree contains the vertex of this part, and from the seam
when its subtree contains both ends of an edge. -/
structure IsMarkedUnion {C : Type} {K : Type*} (P : GroupPoints C) {y : Y} {y' : Y'} {r : K → S}
    (p : ∀ k, Path y (σ (r k))) (q : ∀ k, Path y' (σ' (r k))) {W W' : Type}
    [MulAction (FundamentalGroup Y y) W] [MulAction (FundamentalGroup Y' y') W'] {M : K → Type}
    (n : ∀ k, M k → W) (n' : ∀ k, M k → W') (μ : W → P.Pt (FundamentalGroup X (f y)))
    (ν : W' → P.Pt (FundamentalGroup X (g y'))) : Prop where
  injective_left : Injective μ
  injective_right : Injective ν
  left_smul (c : FundamentalGroup Y y) (w : W) :
    μ (c • w) = P.map (MulAut.conj (FundamentalGroup.map f y c)) (μ w)
  right_smul (c : FundamentalGroup Y' y') (w : W') :
    ν (c • w) = P.map (MulAut.conj (FundamentalGroup.map g y' c)) (ν w)
  map_mark (k : K) (z : M k) :
    P.map (fundamentalGroupMulEquivOfPath (seamPath hσ (p k) (q k))) (μ (n k z)) = ν (n' k z)
  exists_subtree : ∃ L : P.Pt (FundamentalGroup X (f y)) →
      Set (Piece (f y) (range f) ⊕ Piece (f y) (range g)),
    (∀ w, (L w).Nonempty) ∧
    (∀ w, ∀ u ∈ L w, ∀ v ∈ L w, ∀ x,
      LowDimensionalTopology.Splitting.Between (seamGraph (range f) (range g) (f y)) u v x → x ∈ L w) ∧
    (∀ (γ : FundamentalGroup X (f y)) w, ∀ v ∈ L w, γ • v ∈ L (P.map (MulAut.conj γ) w)) ∧
    (∀ w, .inl (Piece.of (mem_range_self y) (.refl (f y))) ∈ L w ↔ w ∈ range μ) ∧
    (∀ k w, .inr (Piece.of (mem_range_self y') (qmk (seamPath hσ (p k) (q k)))) ∈ L w ↔
      P.map (fundamentalGroupMulEquivOfPath (seamPath hσ (p k) (q k))) w ∈ range ν) ∧
    ∀ k w, .inl (Piece.of (mem_range_self y) (.refl (f y))) ∈ L w →
      .inr (Piece.of (mem_range_self y') (qmk (seamPath hσ (p k) (q k)))) ∈ L w →
        w ∈ range (μ ∘ n k)

/-- The translates of a piece. -/
theorem exists_smul_of {x₀ x : X} {R : Set X} (hx : x ∈ R) (c d : Quotient x₀ x) :
    ∃ γ : FundamentalGroup X x₀, γ • Piece.of hx c = Piece.of hx d := by
  refine ⟨(FundamentalGroup.fromPath (d.trans c.symm))⁻¹, ?_⟩
  rw [Piece.smul_of, inv_inv]
  refine congrArg (Piece.of hx) ?_
  change (d.trans c.symm).trans c = d
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- The pieces over a path connected space. -/
theorem exists_of_range [PathConnectedSpace Y] {x₀ : X} (y : Y) (v : Piece x₀ (range f)) :
    ∃ c : Quotient x₀ (f y), Piece.of (mem_range_self y) c = v := by
  obtain ⟨_, ⟨y₁, rfl⟩, c, rfl⟩ := v.exists_of
  exact ⟨_, of_range_trans c (PathConnectedSpace.somePath y₁ y)⟩

namespace IsMarkedUnion

variable {C : Type} {K : Type*} {P : GroupPoints C} {y : Y} {y' : Y'} {r : K → S}
  {p : ∀ k, Path y (σ (r k))} {q : ∀ k, Path y' (σ' (r k))} {W W' : Type}
  [MulAction (FundamentalGroup Y y) W] [MulAction (FundamentalGroup Y' y') W'] {M : K → Type}
  {n : ∀ k, M k → W} {n' : ∀ k, M k → W'} {μ : W → P.Pt (FundamentalGroup X (f y))}
  {ν : W' → P.Pt (FundamentalGroup X (g y'))} {G E : Type} [Group G] [MulAction G E] {c : E → C}
  {ρ : PathTransport X G}

/-- An equivariant map is known from its values at the marks of the two parts. -/
theorem ext [PathConnectedSpace X] [PathConnectedSpace Y] [PathConnectedSpace Y'] [Nonempty K]
    (H : IsMarkedUnion hσ P p q n n' μ ν) {F F' : P.SpaceMap c ρ}
    (h : ∀ w, F.toFun (f y) (μ w) = F'.toFun (f y) (μ w))
    (h' : ∀ w, F.toFun (g y') (ν w) = F'.toFun (g y') (ν w)) : F = F' := by
  obtain ⟨L, hne, -, hsmul, hl, hr, -⟩ := H.exists_subtree
  obtain ⟨k⟩ := ‹Nonempty K›
  refine GroupPoints.SpaceMap.ext_of_basePoint (f y) (funext fun w => ?_)
  -- it suffices to look at a translate
  suffices key : ∃ γ : FundamentalGroup X (f y),
      F.toFun (f y) (P.map (MulAut.conj γ) w) = F'.toFun (f y) (P.map (MulAut.conj γ) w) by
    obtain ⟨γ, hγ⟩ := key
    rw [F.map_conj, F'.map_conj] at hγ
    exact MulAction.injective _ hγ
  obtain ⟨v, hv⟩ := hne w
  rcases v with v | v
  · obtain ⟨d, rfl⟩ := exists_of_range y v
    obtain ⟨γ, hγ⟩ := exists_smul_of (mem_range_self y) d (.refl (f y))
    have := hsmul γ w _ hv
    rw [Sum.smul_inl, hγ] at this
    obtain ⟨u, hu⟩ := (hl _).1 this
    exact ⟨γ, by rw [← hu, h]⟩
  · obtain ⟨d, rfl⟩ := exists_of_range y' v
    obtain ⟨γ, hγ⟩ := exists_smul_of (mem_range_self y') d (qmk (seamPath hσ (p k) (q k)))
    have := hsmul γ w _ hv
    rw [Sum.smul_inr, hγ] at this
    obtain ⟨u, hu⟩ := (hr k _).1 this
    refine ⟨γ, ?_⟩
    have e := h' u
    rw [hu, F.map_path, F'.map_path] at e
    exact MulAction.injective _ e

/-- **Gluing of equivariant maps.**  Equivariant maps of the marks of the two parts which agree on
the seam come from an equivariant map of the points of the group of the union. -/
theorem exists_spaceMap [PathConnectedSpace X] [PathConnectedSpace Y] [PathConnectedSpace Y']
    [Nonempty K] (H : IsMarkedUnion hσ P p q n n' μ ν)
    (hT : (seamGraph (range f) (range g) (f y)).IsTree) (hf : IsEmbedding f) (hg : IsEmbedding g)
    (hfg : range f ∩ range g ⊆ range (f ∘ σ)) (hr : ∀ s, ∃ k, Joined (r k) s)
    (hc : ∀ (u : G) e, c (u • e) = c e) {φ : W → E} {ψ : W' → E}
    (hφ : ∀ x w, φ (x • w) = (ρ.comap f).holonomyHom y x • φ w)
    (hψ : ∀ x w, ψ (x • w) = (ρ.comap g).holonomyHom y' x • ψ w)
    (hφc : ∀ w, c (φ w) = P.col (μ w)) (hψc : ∀ w, c (ψ w) = P.col (ν w))
    (hφψ : ∀ k z, ((ρ.comap f).toFun (p k))⁻¹ • φ (n k z) =
      ((ρ.comap g).toFun (q k))⁻¹ • ψ (n' k z)) :
    ∃ F : P.SpaceMap c ρ, (∀ w, F.toFun (f y) (μ w) = φ w) ∧ ∀ w, F.toFun (g y') (ν w) = ψ w := by
  classical
  obtain ⟨L, hne, hconv, hsmul, hl, hr', hedge⟩ := H.exists_subtree
  obtain ⟨k₀⟩ := ‹Nonempty K›
  let κ : ∀ k, Path (f y) (g y') := fun k => seamPath hσ (p k) (q k)
  let _ : MulAction (FundamentalGroup X (f y)) (P.Pt (FundamentalGroup X (f y))) :=
    { smul γ w := P.map (MulAut.conj γ) w
      one_smul w := by
        change P.map (MulAut.conj 1) w = w
        rw [map_one]
        exact P.map_refl w
      mul_smul γ γ' w := by
        change P.map (MulAut.conj (γ * γ')) w = P.map (MulAut.conj γ) (P.map (MulAut.conj γ') w)
        rw [← P.map_trans, map_mul]
        rfl }
  -- the two vertices and the edges
  let a : Piece (f y) (range f) ⊕ Piece (f y) (range g) :=
    .inl (Piece.of (mem_range_self y) (.refl (f y)))
  let b : K → Piece (f y) (range f) ⊕ Piece (f y) (range g) := fun k =>
    .inr (Piece.of (mem_range_self y') (qmk (κ k)))
  let ε : K → FundamentalGroup X (f y) := fun k =>
    FundamentalGroup.fromPath (qmk ((κ k).trans (κ k₀).symm))
  have hκ : ∀ k, ((κ k).trans (κ k₀).symm).trans (κ k₀) |>.Homotopic (κ k) := fun k => by
    refine Path.Homotopic.Quotient.exact ?_
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  have hε : ∀ k, (ε k)⁻¹ • b k₀ = b k := fun k => by
    refine congrArg Sum.inr ((Piece.smul_of _ _ _).trans (congrArg (Piece.of _) ?_))
    rw [inv_inv]
    exact _root_.Quotient.sound (hκ k)
  have hab : ∀ γ : FundamentalGroup X (f y), γ • a ≠ b k₀ := fun γ h => Sum.inl_ne_inr h
  have hV : ∀ v, (∃ γ : FundamentalGroup X (f y), γ • a = v) ∨
      ∃ γ : FundamentalGroup X (f y), γ • b k₀ = v := by
    rintro (v | v)
    · obtain ⟨d, rfl⟩ := exists_of_range y v
      obtain ⟨γ, h⟩ := exists_smul_of (mem_range_self y) (.refl (f y)) d
      exact .inl ⟨γ, congrArg Sum.inl h⟩
    · obtain ⟨d, rfl⟩ := exists_of_range y' v
      obtain ⟨γ, h⟩ := exists_smul_of (mem_range_self y') (qmk (κ k₀)) d
      exact .inr ⟨γ, congrArg Sum.inr h⟩
  have hE' : ∀ v w, (seamGraph (range f) (range g) (f y)).Adj v w →
      ∃ (γ : FundamentalGroup X (f y)) (k : K),
        (γ • a = v ∧ γ • (ε k)⁻¹ • b k₀ = w) ∨ (γ • a = w ∧ γ • (ε k)⁻¹ • b k₀ = v) := by
    rintro (v | v) (w | w) h
    · exact absurd h not_seamGraph_adj_inl_inl
    · obtain ⟨γ, k, h1, h2⟩ := exists_smul_eq_of_adj hσ hr p q hfg h
      exact ⟨γ, k, .inl ⟨congrArg Sum.inl h1,
        (congrArg (γ • ·) (hε k)).trans (congrArg Sum.inr h2)⟩⟩
    · obtain ⟨γ, k, h1, h2⟩ := exists_smul_eq_of_adj hσ hr p q hfg h.symm
      exact ⟨γ, k, .inr ⟨congrArg Sum.inl h1,
        (congrArg (γ • ·) (hε k)).trans (congrArg Sum.inr h2)⟩⟩
    · exact absurd h not_seamGraph_adj_inr_inr
  have hE : ∀ w : P.Pt (FundamentalGroup X (f y)), Nonempty E := fun w => by
    obtain ⟨v, hv⟩ := hne w
    rcases hV v with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
    · have h := hsmul γ⁻¹ w _ hv
      rw [inv_smul_smul] at h
      obtain ⟨u, -⟩ := (hl _).1 h
      exact ⟨φ u⟩
    · have h := hsmul γ⁻¹ w _ hv
      rw [inv_smul_smul] at h
      obtain ⟨u, -⟩ := (hr' k₀ _).1 h
      exact ⟨ψ u⟩
  let φ' : P.Pt (FundamentalGroup X (f y)) → E := fun w =>
    if h : ∃ u, μ u = w then φ h.choose else (hE w).some
  let ψ' : P.Pt (FundamentalGroup X (f y)) → E := fun w =>
    if h : ∃ u, ν u = P.map (fundamentalGroupMulEquivOfPath (κ k₀)) w then
      ρ.toFun (κ k₀) • ψ h.choose else (hE w).some
  have hφ' : ∀ u, φ' (μ u) = φ u := fun u => by
    have hex : ∃ u', μ u' = μ u := ⟨u, rfl⟩
    exact (dif_pos hex).trans (congrArg φ (H.injective_left hex.choose_spec))
  have hψ' : ∀ w u, ν u = P.map (fundamentalGroupMulEquivOfPath (κ k₀)) w →
      ψ' w = ρ.toFun (κ k₀) • ψ u := fun w u h => by
    have hex : ∃ u, ν u = P.map (fundamentalGroupMulEquivOfPath (κ k₀)) w := ⟨u, h⟩
    exact (dif_pos hex).trans (congrArg (fun u => _ • ψ u)
      (H.injective_right (hex.choose_spec.trans h.symm)))
  have hhol : ∀ {Z : Type} [TopologicalSpace Z] (i : C(Z, X)) (z : Z) (x : FundamentalGroup Z z),
      (ρ.comap i).holonomyHom z x = ρ.holonomyHom (i z) (FundamentalGroup.map i z x) :=
    fun i z x => by
      induction x using Path.Homotopic.Quotient.ind with
      | mk l => rfl
  have hf' : ∀ γ : FundamentalGroup X (f y), γ • a = a → ∀ w, a ∈ L w →
      φ' (γ • w) = ρ.holonomyHom (f y) γ • φ' w := by
    intro γ hγ w hw
    obtain ⟨u, rfl⟩ := (hl w).1 hw
    have h : γ ∈ MulAction.stabilizer (FundamentalGroup X (f y))
        (Piece.of (W := range f) (mem_range_self y) (qmk (.refl (f y)))) := Sum.inl_injective hγ
    rw [stabilizer_of_range hf, mulEquivOfPath_refl] at h
    obtain ⟨x, rfl⟩ := h
    change φ' (P.map (MulAut.conj (FundamentalGroup.map f y x)) (μ u)) =
      ρ.holonomyHom (f y) (FundamentalGroup.map f y x) • _
    rw [← H.left_smul, hφ', hφ', hφ, hhol]
  have hg' : ∀ γ : FundamentalGroup X (f y), γ • b k₀ = b k₀ → ∀ w, b k₀ ∈ L w →
      ψ' (γ • w) = ρ.holonomyHom (f y) γ • ψ' w := by
    intro γ hγ w hw
    obtain ⟨u, hu⟩ := (hr' k₀ w).1 hw
    have h : γ ∈ MulAction.stabilizer (FundamentalGroup X (f y))
        (Piece.of (W := range g) (mem_range_self y') (qmk (κ k₀))) := Sum.inr_injective hγ
    rw [stabilizer_of_range hg] at h
    obtain ⟨x, rfl⟩ := h
    let z := (fundamentalGroupMulEquivOfPath (κ k₀)).symm (FundamentalGroup.map g y' x)
    have hz : fundamentalGroupMulEquivOfPath (κ k₀) z = FundamentalGroup.map g y' x :=
      MulEquiv.apply_symm_apply _ _
    have h1 : ν (x • u) = P.map (fundamentalGroupMulEquivOfPath (κ k₀))
        (P.map (MulAut.conj z) w) := by
      rw [H.right_smul, hu, ← P.map_trans, ← P.map_trans, ← hz]
      refine congrArg (P.map · w) (MulEquiv.ext fun t => ?_)
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulAut.conj_apply, MulAut.conj_apply, map_mul,
        map_mul, map_inv]
    change ψ' (P.map (MulAut.conj z) w) = ρ.holonomyHom (f y) z • _
    rw [hψ' _ _ h1, hψ' _ _ hu, hψ, hhol, ← hz, holonomyHom_mulEquivOfPath, smul_smul, smul_smul]
    congr 1
    group
  have hfg' : ∀ k w, a ∈ L w → (ε k)⁻¹ • b k₀ ∈ L w →
      φ' w = ρ.holonomyHom (f y) (ε k)⁻¹ • ψ' (((ε k)⁻¹)⁻¹ • w) := by
    intro k w hw hw'
    rw [hε] at hw'
    obtain ⟨z, rfl⟩ := hedge k w hw hw'
    have h1 : ν (n' k z) = P.map (fundamentalGroupMulEquivOfPath (κ k₀))
        (P.map (MulAut.conj (ε k)) (μ (n k z))) := by
      rw [← P.map_trans, ← mulEquivOfPath_self, ← mulEquivOfPath_trans, mulEquivOfPath_congr (hκ k)]
      exact (H.map_mark k z).symm
    rw [inv_inv]
    change φ' (μ (n k z)) = _ • ψ' (P.map (MulAut.conj (ε k)) (μ (n k z)))
    have h2 := hφψ k z
    rw [inv_smul_eq_iff, smul_smul, ← toFun_seamPath hσ] at h2
    rw [hφ', hψ' _ _ h1, smul_smul, h2, map_inv, ρ.holonomyHom_mk, inv_inv, ρ.map_trans,
      ρ.toFun_symm, inv_mul_cancel_right]
  obtain ⟨F₀, hF₀, hF₁, hF₂⟩ := exists_equivariant_glue hT (ρ.holonomyHom (f y)) hne hconv hsmul
    hab hV (fun k => (ε k)⁻¹) hE' hf' hg' hfg'
  have hcol : ∀ w, c (F₀ w) = P.col w := fun w => by
    suffices ∃ γ : FundamentalGroup X (f y), c (F₀ (γ • w)) = P.col (P.map (MulAut.conj γ) w) by
      obtain ⟨γ, h⟩ := this
      rwa [hF₀, hc, P.col_map] at h
    obtain ⟨v, hv⟩ := hne w
    rcases hV v with ⟨γ, rfl⟩ | ⟨γ, rfl⟩
    · have h := hsmul γ⁻¹ w _ hv
      rw [inv_smul_smul] at h
      obtain ⟨u, hu⟩ := (hl _).1 h
      refine ⟨γ⁻¹, ?_⟩
      rw [← hu, ← hφc, ← hφ', hu]
      exact congrArg c (hF₁ _ h)
    · have h := hsmul γ⁻¹ w _ hv
      rw [inv_smul_smul] at h
      obtain ⟨u, hu⟩ := (hr' k₀ _).1 h
      refine ⟨γ⁻¹, (congrArg c ((hF₂ _ h).trans (hψ' _ u hu))).trans ?_⟩
      rw [hc, hψc, hu, P.col_map]
  obtain ⟨F, hF⟩ := GroupPoints.SpaceMap.exists_toFun_eq (f y) F₀ hF₀ hcol hc
  refine ⟨F, fun w => ?_, fun w => ?_⟩
  · rw [hF, hF₁ _ ((hl _).2 ⟨w, rfl⟩), hφ']
  · obtain ⟨u, hu⟩ := (P.equiv (fundamentalGroupMulEquivOfPath (κ k₀))).surjective (ν w)
    change P.map _ u = _ at hu
    rw [← hu, F.map_path, hF, hF₂ _ ((hr' k₀ u).2 ⟨w, hu.symm⟩), hψ' u w hu.symm, inv_smul_smul]

/-- **Gluing on a union.**  The equivariant maps of the points of the group of a union are the pairs
of equivariant maps of the marks of its parts that agree on the seam. -/
theorem existsUnique_spaceMap [PathConnectedSpace X] [PathConnectedSpace Y] [PathConnectedSpace Y']
    [Nonempty K] (H : IsMarkedUnion hσ P p q n n' μ ν)
    (hT : (seamGraph (range f) (range g) (f y)).IsTree) (hf : IsEmbedding f) (hg : IsEmbedding g)
    (hfg : range f ∩ range g ⊆ range (f ∘ σ)) (hr : ∀ s, ∃ k, Joined (r k) s)
    (hc : ∀ (u : G) e, c (u • e) = c e) {φ : W → E} {ψ : W' → E}
    (hφ : ∀ x w, φ (x • w) = (ρ.comap f).holonomyHom y x • φ w)
    (hψ : ∀ x w, ψ (x • w) = (ρ.comap g).holonomyHom y' x • ψ w)
    (hφc : ∀ w, c (φ w) = P.col (μ w)) (hψc : ∀ w, c (ψ w) = P.col (ν w))
    (hφψ : ∀ k z, ((ρ.comap f).toFun (p k))⁻¹ • φ (n k z) =
      ((ρ.comap g).toFun (q k))⁻¹ • ψ (n' k z)) :
    ∃! F : P.SpaceMap c ρ, (∀ w, F.toFun (f y) (μ w) = φ w) ∧ ∀ w, F.toFun (g y') (ν w) = ψ w := by
  obtain ⟨F, hF, hF'⟩ := H.exists_spaceMap hσ hT hf hg hfg hr hc hφ hψ hφc hψc hφψ
  exact ⟨F, ⟨hF, hF'⟩, fun F' h => H.ext hσ (fun w => (h.1 w).trans (hF w).symm) fun w =>
    (h.2 w).trans (hF' w).symm⟩

end IsMarkedUnion

end Space

/-- **Gluing of equivariant maps on a union of two manifolds** with the same boundary. -/
theorem IsMarkedUnion.existsUnique_union {m : ℕ} {S : ClosedOrientedManifold m}
    {A B : SigmaManifold S} {a : EuclideanHalfSpace 1 × S.carrier → A.carrier}
    {b : EuclideanHalfSpace 1 × S.carrier → B.carrier} {X : ClosedOrientedManifold (m + 1)}
    {i : A.carrier → X.carrier} {j : B.carrier → X.carrier} [Nonempty S.carrier]
    [ConnectedSpace A.carrier] [ConnectedSpace B.carrier] (h : A.IsUnionAlong B a b X i j)
    {hσ : ∀ s, unionLeft h (boundaryInclusion A s) = unionRight h (boundaryInclusion B s)}
    {C R : Type} {M : ConnectedComponents S.carrier → Type}
    {s t : R → ConnectedComponents S.carrier}
    {P : GroupPoints C} {W : BasedMarks A C M s t} {W' : BasedMarks B C M s t}
    {μ : W.Pt → P.Pt (FundamentalGroup X.carrier (unionLeft h W.base))}
    {ν : W'.Pt → P.Pt (FundamentalGroup X.carrier (unionRight h W'.base))}
    (H : IsMarkedUnion hσ P W.arc W'.arc W.mark W'.mark μ ν) (hμ : ∀ w, P.col (μ w) = W.col w)
    (hν : ∀ w, P.col (ν w) = W'.col w) {G E : Type} [Group G] [MulAction G E] {c : E → C}
    (hc : ∀ (g : G) e, c (g • e) = c e) (ρ : PathTransport X.carrier G)
    (f : W.MapOver c ((ρ.comap (unionLeft h)).holonomyHom W.base))
    (g : W'.MapOver c ((ρ.comap (unionRight h)).holonomyHom W'.base))
    (hfg : ∀ k z, ((ρ.comap (unionLeft h)).toFun (W.arc k))⁻¹ • f.1 (W.mark k z) =
      ((ρ.comap (unionRight h)).toFun (W'.arc k))⁻¹ • g.1 (W'.mark k z)) :
    ∃! F : P.SpaceMap c ρ, (∀ w, F.toFun _ (μ w) = f.1 w) ∧ ∀ w, F.toFun _ (ν w) = g.1 w := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) A.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (m + 1)) B.carrier
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 m) S.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (m + 1))) X.carrier
  have : PathConnectedSpace A.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace B.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : ConnectedSpace X.carrier := connectedSpace_union ⟨a, b, i, j, h⟩
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : Nonempty (ConnectedComponents S.carrier) := ‹Nonempty S.carrier›.map (↑)
  refine H.existsUnique_spaceMap hσ (isTree_union h _)
    (h.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.1).isEmbedding
    (h.2.2.2.1.continuous.isClosedEmbedding h.2.2.2.2.2.1).isEmbedding ?_ (fun s => ?_) hc f.2.1
    g.2.1 (fun w => (f.2.2 w).trans (hμ w).symm) (fun w => (g.2.2 w).trans (hν w).symm) hfg
  · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    obtain ⟨s, rfl, -⟩ := (h.2.2.2.2.2.2.2.1 _ _).1 hy.symm
    exact ⟨s, rfl⟩
  · exact ⟨s, (connectedComponent_eq_iff_joined _ _).1
      (ConnectedComponents.coe_eq_coe.1 (Quotient.out_eq (s : ConnectedComponents S.carrier)))⟩

end UniversalPairing
