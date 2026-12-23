/-
The tree of a cut of a part of a space, in the tree of the same cut of the space.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.PartModel

/-!
# Cuts of a part of a space

A space contains a part, in which a surface with a collar is given.  The fundamental group of the
part injects in that of the space.  Then the surface cuts the space, too, and the tree of the cut of
the part is a subtree of the tree of the cut of the space.  Every edge of the larger tree is a
translate of an edge of the subtree, and its group is that of the surface in the part.

## Main definitions

* `UniversalPairing.pushedCut`: the surface as a cut of the space.

## Main results

* `UniversalPairing.injective_of_forall_adj`: maps of trees that are injective at each vertex.
* `UniversalPairing.exists_pushedTree`: the two trees.
-/

noncomputable section

open Function MulAction Set Topology
open Canon (Piece TwoSidedCut quotient_map_trans quotient_trans_cast_right)
open Path.Homotopic.Quotient renaming mk → qmk

namespace UniversalPairing

/-- A map of trees that is injective on the neighbours of each vertex is injective. -/
theorem injective_of_forall_adj {V V' : Type*} {T : SimpleGraph V} {T' : SimpleGraph V'}
    (hT : T.Connected) (hT' : T'.IsAcyclic) (f : T →g T')
    (hf : ∀ {x a b}, T.Adj x a → T.Adj x b → f a = f b → a = b) : Injective f := by
  have key : ∀ {v w : V} (p : T.Walk v w), p.IsPath → (p.map f).IsPath := fun p => by
    induction p with
    | nil => exact fun _ => .nil
    | @cons u v w h p ih =>
      intro hp
      rw [SimpleGraph.Walk.cons_isPath_iff] at hp
      rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.cons_isPath_iff]
      refine ⟨ih hp.1, fun hu => ?_⟩
      have h1 := hT'.eq_snd_of_adj_start (ih hp.1) (f.map_adj h.symm) hu
      cases p with
      | nil => exact (f.map_adj h).ne (by simpa using hu)
      | cons h' p =>
        rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.snd_cons] at h1
        have h2 := hf h.symm h' h1
        exact hp.2 (by simp [h2])
  intro v w h
  obtain ⟨p, hp⟩ := (hT v w).exists_isPath
  have h1 := key p hp
  cases p with
  | nil => rfl
  | cons h' p =>
    rw [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.cons_isPath_iff] at h1
    refine (h1.2 ?_).elim
    rw [h]
    exact SimpleGraph.Walk.end_mem_support _

variable {N M : Type} [TopologicalSpace N] [TopologicalSpace M] {f : C(N, M)}
  (hf : IsEmbedding f) (C : TwoSidedCut N) (ho : IsOpenEmbedding (f ∘ C.collar))

/-- **The surface of a cut of a part of a space**, as a cut of the space. -/
def pushedCut : TwoSidedCut M where
  surface := f '' C.surface
  collar p := f (C.collar ((hf.homeomorphImage C.surface).symm p.1, p.2))
  isCompact := C.isCompact.image f.continuous
  isOpenEmbedding := ho.comp
    ((hf.homeomorphImage C.surface).symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding
  collar_zero s := (congrArg f (C.collar_zero _)).trans
    (congrArg Subtype.val ((hf.homeomorphImage C.surface).apply_symm_apply s))

theorem pushedCut_collar (s : C.surface) (t : ℝ) :
    (pushedCut hf C ho).collar (⟨f s, mem_image_of_mem f s.2⟩, t) = f (C.collar (s, t)) :=
  congrArg (fun s => f (C.collar (s, t))) ((hf.homeomorphImage C.surface).symm_apply_apply s)

theorem mapsTo_compl_pushedCut : MapsTo f C.surfaceᶜ (pushedCut hf C ho).surfaceᶜ :=
  fun _ hx h => hx (hf.injective.mem_set_image.1 h)

variable {y₀ : N} {x₀ : M} (γ : Path x₀ (f y₀))

/-- The edges of the tree of a part, in the tree of the space. -/
abbrev pushedEdge : Piece y₀ C.surface → Piece x₀ (pushedCut hf C ho).surface :=
  pieceMap f γ (mapsTo_image f C.surface)

/-- The vertices of the tree of a part, in the tree of the space. -/
abbrev pushedVertex : Piece y₀ C.surfaceᶜ → Piece x₀ (pushedCut hf C ho).surfaceᶜ :=
  pieceMap f γ (mapsTo_compl_pushedCut hf C ho)

/-- The ends of an edge. -/
theorem side_pushedEdge {a : ℝ} (ha : a ≠ 0) (e : Piece y₀ C.surface) :
    (pushedCut hf C ho).side ha (pushedEdge hf C ho γ e) =
      pushedVertex hf C ho γ (C.side ha e) := by
  obtain ⟨x, hx, q, rfl⟩ := e.exists_of
  have h1 := pushedCut_collar hf C ho ⟨x, hx⟩
  have h2 : ((pushedCut hf C ho).out ⟨f x, mem_image_of_mem f hx⟩ a).cast rfl (h1 a).symm =
      (C.out ⟨x, hx⟩ a).map f := by
    rw [(pushedCut hf C ho).out_eq, C.out_eq]
    exact congrArg qmk (Path.ext (funext fun u => h1 _))
  refine (Piece.of_cast (h1 a).symm (mapsTo_compl_pushedCut hf C ho fun h =>
    ha (C.collar_mem_surface_iff.1 h)) _ _).symm.trans (congrArg (Piece.of _) ?_)
  rw [quotient_trans_cast_right, h2, quotient_map_trans, ← Path.Homotopic.Quotient.trans_assoc]

variable (hinj : ∀ a, Injective (FundamentalGroup.map f a))
include hinj

/-- Different edges of the tree of a part are different edges of the tree of the space. -/
theorem injective_pushedEdge : Injective (pushedEdge hf C ho γ) :=
  pieceMap_injective γ hf hinj _ (fun _ => hf.injective.mem_set_image.1)
    fun {_ _ _ ζ} _ _ _ hζ h => ⟨ζ, fun t => ⟨image_subset_range _ _ (hζ t), hζ t⟩, h.symm⟩

omit hinj in
/-- The group of an edge that comes from the part. -/
theorem mem_range_of_smul_pushedEdge {u : Piece y₀ C.surface} {g : FundamentalGroup M x₀}
    (h : g • pushedEdge hf C ho γ u = pushedEdge hf C ho γ u) :
    g ∈ (peripheral f γ).range := by
  have hsub : (pushedCut hf C ho).surface ⊆ range f := image_subset_range f C.surface
  have h1 : Piece.ofSubset hsub (pushedEdge hf C ho γ u) =
      Piece.of (mem_range_self y₀) (qmk γ) := by
    obtain ⟨y, hy, q, rfl⟩ := u.exists_of
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
    exact Piece.of_trans (mem_range_self y₀) (mem_range_self y) (qmk γ) (δ.map f.continuous)
      fun t => mem_range_self _
  have h2 : g • Piece.of (mem_range_self y₀) (qmk γ) = Piece.of (mem_range_self y₀) (qmk γ) := by
    rw [← h1, ← Piece.ofSubset_smul, h]
  exact (stabilizer_of_range hf y₀ γ).le h2

variable [PathConnectedSpace N]

omit hinj in
/-- Every edge of the tree of the space is a translate of one that comes from the part. -/
theorem exists_smul_pushedEdge (e : Piece x₀ (pushedCut hf C ho).surface) :
    ∃ (g : FundamentalGroup M x₀) (u : Piece y₀ C.surface), g • pushedEdge hf C ho γ u = e := by
  obtain ⟨_, ⟨y, hy, rfl⟩, q, rfl⟩ := e.exists_of
  let δ : Path y₀ y := PathConnectedSpace.somePath y₀ y
  let r : Path.Homotopic.Quotient x₀ (f y) := (qmk γ).trans ((qmk δ).map f)
  refine ⟨(FundamentalGroup.fromPath (q.trans r.symm))⁻¹, Piece.of hy (qmk δ), ?_⟩
  refine (Piece.smul_of _ _ _).trans (congrArg (Piece.of _) ?_)
  rw [inv_inv]
  change (q.trans r.symm).trans r = q
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

variable [T2Space N] [LocallyPathConnectedSpace N] [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M]
  (hN : ∀ x : N, ∃ U ∈ 𝓝 x, ∀ (a : N) (l : Path a a), range l ⊆ U → l.Homotopic (.refl a))
  (hM : ∀ x : M, ∃ U ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ U → l.Homotopic (.refl a))

include hf ho hN hM

/-- **The tree of a cut of a part of a space** is a subtree of the tree of the space that is cut
along the same surface.  Every edge of the large tree is a translate of an edge of the subtree, and
its group is that of this edge. -/
theorem exists_pushedTree (hcomm : ∀ ⦃v w⦄, (C.graph y₀).Adj v w → ∀ x y : FundamentalGroup N y₀,
      x • v = v → x • w = w → y • v = v → y • w = w → Commute x y) :
    ∃ (T : SimpleGraph (Piece x₀ (f '' C.surface)ᶜ))
      (φ : Piece y₀ C.surfaceᶜ → Piece x₀ (f '' C.surface)ᶜ),
      IsCommutativeTree (FundamentalGroup M x₀) T ∧ Injective φ ∧
      (∀ x v, φ (x • v) = peripheral f γ x • φ v) ∧
      (∀ ⦃v w⦄, (C.graph y₀).Adj v w → ∀ g : FundamentalGroup M x₀,
        g • φ v = φ v → g • φ w = φ w → g ∈ (peripheral f γ).range) ∧
      ∀ ⦃a b⦄, T.Adj a b → ∃ (g : FundamentalGroup M x₀) (v w : Piece y₀ C.surfaceᶜ),
        (C.graph y₀).Adj v w ∧ g • φ v = a ∧ g • φ w = b := by
  let D := pushedCut hf C ho
  let ψ := pushedEdge hf C ho γ
  let φ := pushedVertex hf C ho γ
  have hψ : Injective ψ := injective_pushedEdge hf C ho γ hinj
  have hψs : ∀ x e, ψ (x • e) = peripheral f γ x • ψ e := pieceMap_smul f γ _
  have hminus : ∀ e, D.minus (ψ e) = φ (C.minus e) := side_pushedEdge hf C ho γ _
  have hplus : ∀ e, D.plus (ψ e) = φ (C.plus e) := side_pushedEdge hf C ho γ _
  have hends : ∀ {g : FundamentalGroup M x₀} {e : Piece x₀ D.surface}, g • D.minus e = D.minus e →
      g • D.plus e = D.plus e → g • e = e := fun {g e} h1 h2 =>
    D.ends_injective hM ((D.minus_smul g e).trans h1) ((D.plus_smul g e).trans h2)
  have hrange : ∀ {g : FundamentalGroup M x₀} {e}, g • ψ e = ψ e →
      ∃ x, x • e = e ∧ peripheral f γ x = g := fun {g e} h => by
    obtain ⟨x, rfl⟩ := mem_range_of_smul_pushedEdge hf C ho γ h
    exact ⟨x, hψ ((hψs x e).trans h), rfl⟩
  refine ⟨D.graph x₀, φ, ⟨D.isTree_graph hM, fun g _ _ h => D.preservesAdj g h, ?_⟩, ?_,
    pieceMap_smul f γ _, ?_, ?_⟩
  · -- the group of an edge
    have key : ∀ (e : Piece x₀ D.surface) (g k : FundamentalGroup M x₀), g • e = e → k • e = e →
        Commute g k := fun e g k hg hk => by
      obtain ⟨l, u, rfl⟩ := exists_smul_pushedEdge hf C ho γ e
      obtain ⟨x, hx, hxg⟩ := hrange (g := l⁻¹ * g * l⁻¹⁻¹) (e := u) (by
        rw [inv_inv, mul_smul, mul_smul, hg, inv_smul_smul])
      obtain ⟨y, hy, hyk⟩ := hrange (g := l⁻¹ * k * l⁻¹⁻¹) (e := u) (by
        rw [inv_inv, mul_smul, mul_smul, hk, inv_smul_smul])
      have h1 := (hcomm (C.adj_ends hN u) x y (by rw [← C.minus_smul, hx])
        (by rw [← C.plus_smul, hx]) (by rw [← C.minus_smul, hy])
        (by rw [← C.plus_smul, hy])).map (peripheral f γ)
      rwa [hxg, hyk, Commute.conj_iff] at h1
    intro a b hab g k h1 h2 h3 h4
    rcases (D.graph_adj_iff hM).1 hab with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · exact key e g k (hends h1 h2) (hends h3 h4)
    · exact key e g k (hends h2 h1) (hends h4 h3)
  · have hmap : ∀ {v w}, (C.graph y₀).Adj v w → (D.graph x₀).Adj (φ v) (φ w) := fun {v w} h => by
      rcases (C.graph_adj_iff hN).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      · exact hminus e ▸ hplus e ▸ D.adj_ends hM (ψ e)
      · exact hminus e ▸ hplus e ▸ (D.adj_ends hM (ψ e)).symm
    refine injective_of_forall_adj (C.isTree_graph hN).connected (D.isTree_graph hM).isAcyclic
      ⟨φ, hmap⟩ fun {x a b} ha hb (hab : φ a = φ b) => ?_
    rcases (C.graph_adj_iff hN).1 ha with ⟨e, he, rfl⟩ | ⟨e, rfl, he⟩ <;>
      rcases (C.graph_adj_iff hN).1 hb with ⟨e', he', rfl⟩ | ⟨e', rfl, he'⟩
    · rw [hψ (D.ends_injective hM (by rw [hminus, hminus, he, he'])
        (by rw [hplus, hplus, hab]) : ψ e = ψ e')]
    · exact (D.minus_ne_plus hM (ψ e) (ψ e') ⟨by rw [hminus, hplus, he, he'],
        by rw [hplus, hminus, hab]⟩).elim
    · exact (D.minus_ne_plus hM (ψ e) (ψ e') ⟨by rw [hminus, hplus, hab],
        by rw [hplus, hminus, he, he']⟩).elim
    · rw [hψ (D.ends_injective hM (by rw [hminus, hminus, hab])
        (by rw [hplus, hplus, he, he']) : ψ e = ψ e')]
  · intro v w h g h1 h2
    have key : ∀ e, g • φ (C.minus e) = φ (C.minus e) → g • φ (C.plus e) = φ (C.plus e) →
        g ∈ (peripheral f γ).range := fun e h1 h2 =>
      mem_range_of_smul_pushedEdge hf C ho γ (hends (e := ψ e) (by rw [hminus, h1])
        (by rw [hplus, h2]))
    rcases (C.graph_adj_iff hN).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    exacts [key e h1 h2, key e h2 h1]
  · intro a b h
    have hm : ∀ g e, g • φ (C.minus e) = D.minus (g • ψ e) := fun g e =>
      (congrArg (g • ·) (hminus e)).symm.trans (D.minus_smul g _).symm
    have hp : ∀ g e, g • φ (C.plus e) = D.plus (g • ψ e) := fun g e =>
      (congrArg (g • ·) (hplus e)).symm.trans (D.plus_smul g _).symm
    rcases (D.graph_adj_iff hM).1 h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ <;>
      obtain ⟨g, u, rfl⟩ := exists_smul_pushedEdge hf C ho γ e
    · exact ⟨g, _, _, C.adj_ends hN u, hm g u, hp g u⟩
    · exact ⟨g, _, _, (C.adj_ends hN u).symm, hp g u, hm g u⟩

end UniversalPairing
