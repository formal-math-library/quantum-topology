/-
Pairs of fibre classes of a part of a union are moved by the elements of a larger part alone.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.AgreeingMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.VisibleTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.SideMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.PartTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.UnionTori

/-!
# Pairs of fibre classes of a part of a union

A closed three-manifold is the union of two parts along an incompressible surface.  Its fundamental
group acts on the tree of the surface, and a group that is larger than that of one part is the
stabiliser of a vertex of another tree, whose edges have groups that are commutative and not cyclic.
Two different fibre classes with commuting members may both be visible in the group of this part.
Then an element that carries them to two such classes belongs to the larger group.

## Main definitions

* `UniversalPairing.UnionMarks.KeepsPairs`: the subgroups that contain all such elements.

## Main results

* `UniversalPairing.IsPart.exists_isPartTree`: the two trees of a union.
* `UniversalPairing.keepsPairs_unionMarks`: the statement above.
-/

open Function Set MulAction BordismB FieldTheoryResults.UniversalPairing FundamentalGroup
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece)
open scoped Manifold

noncomputable section

namespace UniversalPairing

/-- **The two trees of a union**, for a vertex with only one other orbit of vertices. -/
theorem IsSurfaceTree.exists_isPartTree {G H V W : Type} [Group G] [Group H] [MulAction G V]
    [MulAction G W] {T : SimpleGraph V} {F : SimpleGraph W} {v : W} {f : H →* G}
    (hT : IsSurfaceTree G T) (hf : IsVertexMap F v f) {u b : V} (hub : b ≠ u)
    (h : ∀ x, (∃ g : G, g • u = x) ∨ ∃ g : G, g • b = x) (hb : stabilizer G b ≤ f.range) :
    ∃ a, IsPartTree G T a b F v := by
  obtain ⟨a, ha, -⟩ := exists_adj_between hT.isTree hub
  obtain ⟨g, rfl⟩ := (h a).resolve_right fun ⟨g, hg⟩ => hT.smul_ne_of_adj ha g hg
  refine ⟨g • u, hT, ha.symm, fun x => (h x).imp_left fun ⟨k, hk⟩ => ⟨k * g⁻¹, ?_⟩,
    hf.toIsCommutativeTree, hf.not_isCyclic, hb.trans_eq hf.range_eq⟩
  rw [mul_smul, inv_smul_smul, hk]

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {x : Bool}
  {X : ClosedOrientedManifold 3} {i : C((A x).carrier, X.carrier)} (hi : IsPart A x i)

section Part

variable [∀ x, ConnectedSpace (A x).carrier] [ConnectedSpace X.carrier]
  (hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s))
  (htree : ∀ {x y a b} {X : ClosedOrientedManifold 3} {i j},
    (A x).IsUnionAlong (A y) a b X i j → ∀ x₀,
      IsSurfaceTree (FundamentalGroup X.carrier x₀) (seamGraph (range i) (range j) x₀))
  {p : (A x).carrier} {H W : Type} [Group H] [MulAction (FundamentalGroup X.carrier (i p)) W]
  {F : SimpleGraph W} {v : W} {f : H →* FundamentalGroup X.carrier (i p)} (hf : IsVertexMap F v f)
  {k : FundamentalGroup (A x).carrier p →* H} (hk : f.comp k = FundamentalGroup.map i p)
include hi hinj htree hf hk

/-- **The two trees of a union** for one of its parts. -/
theorem IsPart.exists_isPartTree : ∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier (i p)) V)
    (T : SimpleGraph V) (a b : V), IsPartTree (FundamentalGroup X.carrier (i p)) T a b F v ∧
      stabilizer _ b = (FundamentalGroup.map i p).range := by
  have hrefl : peripheral i (Path.refl (i p)) = FundamentalGroup.map i p := by
    rw [peripheral, mulEquivOfPath_refl]
    rfl
  have hle : (FundamentalGroup.map i p).range ≤ f.range := by
    rw [← hk, MonoidHom.range_comp]
    exact Subgroup.map_le_range f _
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨y, j, ⟨a, b, h⟩ | ⟨a, b, h⟩⟩ := hi
  · have h1 := (isVertexModel_left h (hinj x) (hinj y) (.refl (i p))).range_eq
    have q : (A y).carrier := Classical.arbitrary _
    let δ : Path (i p) (unionRight h q) := PathConnectedSpace.somePath _ _
    obtain ⟨u, hu⟩ := (htree h (i p)).exists_isPartTree hf Sum.inl_ne_inr
      (fun v => (exists_smul_eq_vertex h (.refl (i p)) δ v).symm) (h1.symm.trans_le (hrefl ▸ hle))
    exact ⟨_, _, _, u, _, hu, h1.symm.trans (congrArg _ hrefl)⟩
  · have h1 := (isVertexModel_right h (hinj y) (hinj x) (.refl (i p))).range_eq
    have q : (A y).carrier := Classical.arbitrary _
    let δ : Path (i p) (unionLeft h q) := PathConnectedSpace.somePath _ _
    obtain ⟨u, hu⟩ := (htree h (i p)).exists_isPartTree hf Sum.inr_ne_inl
      (exists_smul_eq_vertex h δ (.refl (i p))) (h1.symm.trans_le (hrefl ▸ hle))
    exact ⟨_, _, _, u, _, hu, h1.symm.trans (congrArg _ hrefl)⟩

end Part

/-- **A subgroup over a part that moves its pairs of fibre classes**: it contains all elements that
carry two different fibre classes from the part, with commuting members, to marks from the part. -/
def UnionMarks.KeepsPairs {J : Type} {M : ConnectedComponents S.carrier → Type}
    {s t : J → ConnectedComponents S.carrier} {W : ∀ x, BasedMarks (A x) (Fin 3) M s t}
    (U : UnionMarks marks W) {H : Type} [Group H]
    (f : H →* FundamentalGroup X.carrier (i (W x).base)) : Prop :=
  ∀ {v w : (W x).Pt} {h k : FundamentalGroup X.carrier (i (W x).base)}, (U.mark hi v).IsFibre h →
    (U.mark hi w).IsFibre k → Commute h k → v ≠ w → ∀ {g v' w'},
      (U.mark hi v).map (MulAut.conj g) = U.mark hi v' →
      (U.mark hi w).map (MulAut.conj g) = U.mark hi w' → g ∈ f.range

variable {a : ∀ x, (A x).carrier} {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {hA : MarksAgree A}
  {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {R : Type} {s t : R → ConnectedComponents S.carrier}
  {outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)} {hglue}

/-- **Pairs of fibre classes** of a part are moved by the elements of a larger part alone. -/
theorem keepsPairs_unionMarks [∀ x, ConnectedSpace (A x).carrier] [ConnectedSpace X.carrier]
    (htree : ∀ {x y a b} {X : ClosedOrientedManifold 3} {i j},
      (A x).IsUnionAlong (A y) a b X i j → ∀ x₀,
        IsSurfaceTree (FundamentalGroup X.carrier x₀) (seamGraph (range i) (range j) x₀)) {H : Type}
    [Group H] {f : H →* FundamentalGroup X.carrier (i (a x))}
    (hf : ∃ (V : Type) (_ : MulAction (FundamentalGroup X.carrier (i (a x))) V)
      (T : SimpleGraph V) (v : V), IsVertexMap T v f)
    {k : FundamentalGroup (A x).carrier (a x) →* H}
    (hk : f.comp k = FundamentalGroup.map i (a x)) :
    (unionMarks (g := g) (hA := hA) (hinj := hinj) (hfin := hfin) (s := s) (t := t)
      (outer := outer) hglue).KeepsPairs hi f := by
  obtain ⟨_, _, F, v₀, hf⟩ := hf
  obtain ⟨_, _, T, a, b, hG, hb⟩ := hi.exists_isPartTree hinj htree hf hk
  have key : ∀ {w h}, (sideMark hA hi w).IsFibre h →
      IsFibreClass (PowerClass.mk h) ∧ (PowerClass.mk h).LivesAt T b := fun {w h} hw => by
    obtain ⟨hh, e⟩ := hw
    have h1 := w.2.1
    rw [← footprint_sideMark hA hi w, Mark.isVisible_footprint_iff (hA.injective_map hi _), e,
      ← hb] at h1
    exact ⟨hh, (hG.tied.livesAt_iff_meets_or_isLarge hh).2 h1⟩
  intro v w h k hv hw hhk hne g v' w' hv' hw'
  have h1 := (key (hv' ▸ hv.map (MulAut.conj g))).2
  have h2 := (key (hw' ▸ hw.map (MulAut.conj g))).2
  refine hf.range_eq.ge (hG.mem_stabilizer_of_livesAt hhk (key hv).1 (key hw).1 (fun e => hne ?_)
    (key hv).2 (key hw).2 h1 h2)
  obtain ⟨_, hv⟩ := hv
  obtain ⟨_, hw⟩ := hw
  refine Subtype.ext ((footprint_sideMark hA hi v).symm.trans
    (Eq.trans (congrArg _ (hv.trans (Eq.trans ?_ hw.symm))) (footprint_sideMark hA hi w)))
  congr 1

end UniversalPairing
