/-
No lattice fixes a leaf of the universal cover of a taut foliation.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Lemmas.FurtherProofs.GraphManifold.CompactLeaf
import Canon.Lemmas.FurtherProofs.GraphManifold.LatticeSurface

/-!
# Lattices and leaves of the universal cover

The fundamental group of a leaf is the stabiliser of the leaf in the universal cover, if loops in
leaves that are null-homotopic in the space are so in their leaf.  A lattice in the stabiliser makes
the leaf compact, which a taut foliation excludes.

## Main results

* `Leafwise.injective_map_component`: the fundamental group of a leaf embeds in that of the space.
* `LeafSpace.exists_smul_ne`: no free abelian group of rank two fixes a leaf.
-/

open Set Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)}

namespace Leafwise

/-- The inclusion of the leaf through `y`. -/
def component (F : CodimensionFoliation 3 1 Y) (y : Y) : C(connectedComponent (of F y), Y) :=
  ⟨fun z => (of F).symm z, continuous_of_symm.comp continuous_subtype_val⟩

/-- If loops in leaves that are null-homotopic in the space are so in their leaf, the fundamental
group of a leaf embeds in that of the space. -/
theorem injective_map_component (hN : ∀ (a : Y) (d : Path a a), IsLeafMap F d →
      d.Homotopic (.refl a) → IsLeafHomotopic F d (.refl a)) (y : Y) :
    Function.Injective (FundamentalGroup.map (component F y) ⟨of F y, mem_connectedComponent⟩) := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  induction g using Quotient.inductionOn with | _ d =>
  have h1 : IsLeafMap F (d.map (component F y).continuous) :=
    isLeafMap_map (F := F) (a := y) (b := y) (d.map continuous_subtype_val)
  obtain ⟨H, hH⟩ := hN y (d.map (component F y).continuous) h1 (Quotient.exact hg)
  have hc : Continuous (of F ∘ H) := continuous_of_comp_iff.2 ⟨H.continuous, hH⟩
  have hmem : ∀ p, of F (H p) ∈ connectedComponent (of F y) := fun p =>
    (isPreconnected_range hc).subset_connectedComponent (x := of F y)
      ⟨(0, 0), congrArg (of F) ((H.apply_zero 0).trans (d.map _).source)⟩ (mem_range_self p)
  refine Quotient.sound ⟨⟨⟨⟨fun p => ⟨of F (H p), hmem p⟩, hc.subtype_mk _⟩, fun t => ?_,
    fun t => ?_⟩, fun s t ht => ?_⟩⟩
  · exact Subtype.ext (congrArg (of F) (H.apply_zero t))
  · exact Subtype.ext (congrArg (of F) (H.apply_one t))
  · exact Subtype.ext (congrArg (of F) (H.eq_fst s ht))

end Leafwise

open FundamentalGroup in
/-- **A lattice fixes no leaf.**  In the universal cover of a compact space whose maps to the circle
have logarithms, no leaf of a taut co-oriented foliation is fixed by a free abelian group of rank
two. -/
theorem LeafSpace.exists_smul_ne [T2Space Y] [CompactSpace Y] (hS : IsCoorientation F S)
    (hF : IsTopologicallyTaut F) (hY : ∀ u : C(Y, Circle), Bruschlinsky.IsNull u)
    (hN : ∀ (a : Y) (d : Path a a), IsLeafMap F d → d.Homotopic (.refl a) →
      IsLeafHomotopic F d (.refl a)) {x : Y} {f : Lattice →* FundamentalGroup Y x}
    (hf : Function.Injective f) (l : LeafSpace F x) : ∃ v, f v • l ≠ l := by
  by_contra! hfix
  obtain ⟨⟨y, q⟩, rfl⟩ := Quot.exists_rep l
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  set κ := FundamentalGroup.map (Leafwise.component F y) ⟨Leafwise.of F y, mem_connectedComponent⟩
  have hκ : Function.Injective κ := Leafwise.injective_map_component hN y
  let g : Lattice →* FundamentalGroup Y y := (fundamentalGroupMulEquivOfPath q).toMonoidHom.comp f
  have hg : Function.Injective g := (fundamentalGroupMulEquivOfPath q).injective.comp hf
  have hmem : ∀ v, g v ∈ κ.range := fun v => by
    obtain ⟨δ, hδ, e⟩ := LeafSpace.mk_eq_mk_iff.1
      (show LeafSpace.mk F ((toPath (f v)).symm.trans (.mk q)) = LeafSpace.mk F (.mk q) from hfix v)
    have hgv : g v = fromPath (.mk δ) := by
      show (Path.Homotopic.Quotient.mk q.symm).trans ((toPath (f v)).trans (.mk q)) = .mk δ
      generalize toPath (f v) = s at e
      rw [Path.Homotopic.Quotient.mk_symm]
      generalize Path.Homotopic.Quotient.mk q = r at e ⊢
      have h1 : s.trans r = r.trans (.mk δ) := by
        conv_lhs => rw [e]
        rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
          Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
      rw [h1, ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    have hδc := (Leafwise.path δ hδ).continuous
    have hδm : ∀ t, Leafwise.of F (δ t) ∈ connectedComponent (Leafwise.of F y) := fun t =>
      (isPreconnected_range hδc).subset_connectedComponent (x := Leafwise.of F y)
        ⟨0, (Leafwise.path δ hδ).source⟩ (mem_range_self t)
    refine ⟨fromPath (.mk ⟨⟨fun t => ⟨Leafwise.of F (δ t), hδm t⟩, hδc.subtype_mk _⟩,
      Subtype.ext (Leafwise.path δ hδ).source, Subtype.ext (Leafwise.path δ hδ).target⟩), ?_⟩
    rw [hgv]
    rfl
  let g' := (MonoidHom.ofInjective hκ).symm.toMonoidHom.comp (g.codRestrict κ.range hmem)
  have hg' : Function.Injective g' := (MonoidHom.ofInjective hκ).symm.injective.comp
    fun v w h => hg (congrArg Subtype.val h)
  have ho : IsOpen (connectedComponent (Leafwise.of F y)) := isOpen_connectedComponent
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (connectedComponent (Leafwise.of F y)) :=
    inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (⟨_, ho⟩ : TopologicalSpace.Opens _))
  have : PathConnectedSpace (connectedComponent (Leafwise.of F y)) :=
    isPathConnected_iff_pathConnectedSpace.1
      (ho.isConnected_iff_isPathConnected.1 isConnected_connectedComponent)
  have : Small.{0} Y := by
    let _ := ChartedSpace.ofForallExistsChart (EuclideanSpace ℝ (Fin (3 - 1)) ×
      EuclideanSpace ℝ (Fin 1)) Y fun x => (F.exists_mem_charts x).imp fun _ h => h.2
    exact Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin (3 - 1)) ×
      EuclideanSpace ℝ (Fin 1)) Y
  have : Small.{0} (connectedComponent (Leafwise.of F y)) :=
    small_of_injective (f := Leafwise.component F y) fun a b h =>
      Subtype.ext ((Leafwise.of F).symm.injective h)
  have := compactSpace_of_injective_lattice hg'
  exact not_isCompact_of_isTopologicallyTaut hS hF hY ho ⟨_, mem_connectedComponent⟩
    (isCompact_iff_compactSpace.2 this)

end FurtherProofs.GraphManifold
