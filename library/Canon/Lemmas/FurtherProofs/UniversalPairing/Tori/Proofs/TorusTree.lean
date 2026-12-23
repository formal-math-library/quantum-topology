/-
Hyperbolic vertices of a tree of tori have separated edges.
-/
import Canon.Bridge.Proofs.Manifold3.ResiduallyFinite.VirtuallyBoundary
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.NodeQuotients
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.Proofs.HyperbolicNode
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.EdgeSeparation
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusTree.Kinds

/-!
# Hyperbolic vertices of a tree of tori

In a tree of tori there are finitely many orbits of vertices and, at each vertex, finitely many
orbits of edges.  So a vertex has separated edges if its group is a retract of the group of an
oriented hyperbolic 3-manifold of finite volume, no element other than one fixes two of its edges,
and all vertices have finite quotients that see the edges modulo powers.

## Main definitions

* `UniversalPairing.IsCuspedRetract`: the property of the group of the vertex.

## Main results

* `UniversalPairing.IsTorusTree.eventually_isPowerSubgroup`: the quotients at a leaf.
* `UniversalPairing.IsTorusTree.hasSeparatedEdges`
-/

open Function Hyperbolic Hyperbolic.CompleteStructure MulAction

namespace UniversalPairing

/-- The group `H` is a retract of the group of a complete oriented hyperbolic 3-manifold of finite
volume, and in its action on `P` no element other than one fixes two elements. -/
structure IsCuspedRetract (H P : Type*) [Group H] [MulAction H P] : Prop where
  exists_retract : ∃ (Y : Type) (_ : TopologicalSpace Y) (S : CompleteStructure Y) (i : H →* S.Γ)
    (r : S.Γ →* H), Group.FG S.Γ ∧ S.Γ ≤ orientationPreserving ∧ S.volume < ⊤ ∧ ∀ h, r (i h) = h
  eq_one ⦃w w' : P⦄ (hw : w ≠ w') (h : H) : h • w = w → h • w' = w' → h = 1

/-- Retracts inherit this property, if the inclusion respects the stabilisers. -/
theorem IsCuspedRetract.of_retract {H P H' P' : Type*} [Group H] [MulAction H P] [Group H']
    [MulAction H' P'] (h : IsCuspedRetract H' P') {i : H →* H'} {r : H' →* H}
    (hri : ∀ h, r (i h) = h) {f : P → P'} (hf : Injective f)
    (hi : ∀ w, ∀ h ∈ stabilizer H w, i h ∈ stabilizer H' (f w)) : IsCuspedRetract H P := by
  obtain ⟨Y, _, S, i', r', hfg, hΓ, hvol, hri'⟩ := h.exists_retract
  refine ⟨⟨Y, _, S, i'.comp i, r.comp r', hfg, hΓ, hvol, fun h => by simp [hri', hri]⟩,
    fun w w' hw g hg hg' => ?_⟩
  rw [← hri g, h.eq_one (hf.ne hw) (i g) (hi w g hg) (hi w' g hg'), map_one]

variable {G α : Type*} [Group G] [MulAction G α] {T : SimpleGraph α}

/-- A tree of tori has finitely many orbits of vertices. -/
theorem IsTorusTree.finite_orbits (hT : IsTorusTree G T) : Finite (orbitRel.Quotient G α) := by
  obtain ⟨s, hs⟩ := hT.finite_edges
  by_cases hne : ∃ a b, T.Adj a b
  · obtain ⟨a, b, hab⟩ := hne
    refine Finite.of_surjective (fun q : s => (Quotient.mk'' q.1.1 : orbitRel.Quotient G α))
      fun v => ?_
    induction v using Quotient.inductionOn' with | h v => ?_
    obtain ⟨w, hw⟩ := exists_adj_of_connected hT.isTree.connected hab v
    obtain ⟨g, hg⟩ := hs v w hw
    exact ⟨⟨_, hg⟩, Quotient.sound' ⟨g, rfl⟩⟩
  · have := subsingleton_of_connected hT.isTree.connected hne
    exact Finite.of_surjective (Quotient.mk'' : α → orbitRel.Quotient G α) Quotient.mk''_surjective

/-- In a tree of tori there are finitely many edges at a vertex, up to its stabiliser. -/
theorem IsTorusTree.exists_finite_edges (hT : IsTorusTree G T) (a : α) :
    ∃ B : Set α, B.Finite ∧ ∀ b, T.Adj a b → ∃ g : G, g • a = a ∧ g • b ∈ B := by
  classical
  obtain ⟨s, hs⟩ := hT.finite_edges
  let c : α × α → α := fun q => if h : ∃ b, ∃ g : G, (g • a, g • b) = q then h.choose else a
  refine ⟨c '' s, s.finite_toSet.image c, fun b hb => ?_⟩
  obtain ⟨g, hg⟩ := hs a b hb
  have h : ∃ b', ∃ g' : G, (g' • a, g' • b') = (g • a, g • b) := ⟨b, g, rfl⟩
  obtain ⟨g', hg'⟩ := h.choose_spec
  rw [Prod.mk.injEq] at hg'
  refine ⟨g'⁻¹ * g, by rw [mul_smul, ← hg'.1, inv_smul_smul], ⟨_, hg, ?_⟩⟩
  exact (dif_pos h).trans ((eq_inv_smul_iff.2 hg'.2).trans (mul_smul _ _ _).symm)

/-- The group of a leaf of a tree of tori is free abelian, and the quotients modulo powers see its
edge. -/
theorem IsTorusTree.eventually_isPowerSubgroup (hT : IsTorusTree G T) {a b : α} (hab : T.Adj a b)
    (ha : ∀ c, T.Adj a c → c = b) :
    ∀ᶠ n in Nat.primePairs, ∃ K, IsPowerSubgroup T (⊤ : Subgroup G) n a K := by
  have hb : ∀ g ∈ stabilizer G a, g • b = b := fun g hg => ha _ (by
    have h := hT.smul_adj g hab
    rwa [hg] at h)
  obtain ⟨e⟩ := hT.edge hab
  have hst : stabilizer G a ⊓ stabilizer G b = stabilizer G a := inf_eq_left.2 hb
  refine UniversalPairing.eventually_isPowerSubgroup (H := stabilizer G a) (P := Unit)
    (stabilizer G a).subtype_injective (Subgroup.range_subtype _) (f := fun _ => b)
    (fun _ _ _ => rfl) (fun c hc => ⟨⟨⟩, (ha c hc).symm⟩) (fun h _ => (hb h h.2).symm) ?_
  exact Group.hasPairPowerQuotients_of_normal_eq ⊤
    ((Subgroup.topEquiv.trans (MulEquiv.subgroupCongr hst).symm).trans e)
    fun _ => eq_top_iff.2 fun _ _ => rfl

/-- **Hyperbolic vertices have separated edges.**  The group `H` of the vertex acts on a set that
corresponds to its edges. -/
theorem IsTorusTree.hasSeparatedEdges [Group.FG G] (hT : IsTorusTree G T)
    (hpow : ∀ a : α, ∀ᶠ n in Nat.primePairs, ∃ K, IsPowerSubgroup T (⊤ : Subgroup G) n a K) {a : α}
    {H P : Type*} [Group H] [MulAction H P] (h : IsCuspedRetract H P) {ψ : H →* G}
    (hψ : Injective ψ) (hr : ψ.range = stabilizer G a) {f : P → α} (hf : Injective f)
    (hsurj : ∀ b, T.Adj a b → ∃ w, f w = b) (hsmul : ∀ h w, f (h • w) = ψ h • f w) :
    HasSeparatedEdges G T a := by
  have := hT.finite_orbits
  obtain ⟨Y, _, S, i, r, _, hΓ, hvol, hri⟩ := h.exists_retract
  let e : H ≃* stabilizer G a := (MonoidHom.ofInjective hψ).trans (MulEquiv.subgroupCongr hr)
  have hfix : ∀ b b', T.Adj a b → T.Adj a b' → b ≠ b' → ∀ g : G, g • a = a → g • b = b →
      g • b' = b' → g = 1 := fun b b' hb hb' hbb' g hg hgb hgb' => by
    obtain ⟨w, rfl⟩ := hsurj b hb
    obtain ⟨w', rfl⟩ := hsurj b' hb'
    obtain ⟨g, rfl⟩ : g ∈ ψ.range := hr ▸ hg
    rw [← hsmul] at hgb hgb'
    rw [h.eq_one (ne_of_apply_ne f hbb') g (hf hgb) (hf hgb'), map_one]
  refine hasSeparatedEdges_of_retract hT.isTree (fun g _ _ h => hT.smul_adj g h)
    (fun g _ _ h => hT.smul_ne g h) hT.exists_finite_edges hpow hΓ hvol
    (i := i.comp e.symm.toMonoidHom) (r := e.toMonoidHom.comp r) (fun u => by simp [hri])
    (fun b hb => hT.edge hb) fun b b' hb hb' hbb' x hx hx1 x' hx' hx'1 h => ?_
  have hxb : x • b = b := hx.2
  have hx'a : x' • a = a := hx'.1
  have hx'b : x' • b = b := by
    by_contra hne
    have hadj := hT.smul_adj x' hb
    rw [hx'a] at hadj
    exact hx1 (hfix b (x' • b) hb hadj (Ne.symm hne) x hx.1 hxb
      (by rw [← mul_smul, ← h.eq, mul_smul, hxb]))
  exact hx'1 (hfix b b' hb hb' hbb' x' hx'a hx'b hx'.2)

section Completion

variable {X Y : Type} [Group X] [Group Y] [MulAction Y α] {j : Y →* permLimit X} {a b : α}

theorem IsTorusTree.commute (hT : IsTorusTree Y T) (hab : T.Adj a b) {x y : Y}
    (hx : x • (a, b) = (a, b)) (hy : y • (a, b) = (a, b)) : Commute x y := by
  obtain ⟨e⟩ := hT.edge hab
  have h : (⟨x, mem_inf_stabilizer.2 hx⟩ : ↥(stabilizer Y a ⊓ stabilizer Y b)) *
      ⟨y, mem_inf_stabilizer.2 hy⟩ = ⟨y, mem_inf_stabilizer.2 hy⟩ * ⟨x, mem_inf_stabilizer.2 hx⟩ :=
    e.injective (by rw [e.map_mul, e.map_mul, mul_comm])
  exact congrArg Subtype.val h

/-- In a tree of tori it is enough to separate single elements of the groups of the edges. -/
theorem IsTorusTree.separatesEdges (hT : IsTorusTree Y T) (hj : IsCompletionMap j)
    (h : HasSeparatedEdges Y T a) : SeparatesEdges j T a := by
  refine (h.separatesEdges (fun b hb => ?_) fun b hb x y hx hy =>
    hT.commute hb hx hy).of_isCompletionMap hj
  obtain ⟨e⟩ := hT.edge hb
  have : Nontrivial ↥(stabilizer Y a ⊓ stabilizer Y b) := e.toEquiv.nontrivial
  obtain ⟨x, hx⟩ := exists_ne (1 : ↥(stabilizer Y a ⊓ stabilizer Y b))
  exact ⟨x, mem_inf_stabilizer.1 x.2, fun h => hx (Subtype.ext h)⟩

/-- At a leaf there is nothing to separate. -/
theorem IsTorusTree.separatesEdges_of_leaf (hT : IsTorusTree Y T) (hab : T.Adj a b)
    (ha : ∀ c, T.Adj a c → c = b) : SeparatesEdges j T a :=
  have hb : ∀ g : Y, g • a = a → g • (a, b) = (a, b) := fun g hg => Prod.ext hg <| ha _ (by
    have h := hT.smul_adj g hab
    rwa [hg] at h)
  separatesEdges_of_forall_commute (fun c d hc hd => (ha c hc).trans (ha d hd).symm)
    fun x y hx hy => hT.commute hab (hb x hx) (hb y hy)

end Completion

end UniversalPairing
