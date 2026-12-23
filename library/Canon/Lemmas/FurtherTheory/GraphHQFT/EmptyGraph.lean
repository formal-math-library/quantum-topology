/-
Coloured graphs in the empty manifold.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColouredFilling
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingComp
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Determined

/-!
# Coloured graphs in the empty manifold

## Main results

* `FurtherTheory.GraphHQFT.ColouredFilling.nonempty_joined_of_isEmpty`: a coloured graph is its
  union with one in the empty manifold.
* `FurtherTheory.GraphHQFT.IsSpanning.unitIso_of_isEmpty`: the empty graph in the empty manifold has
  the value `1` in every theory whose spaces are spanned by coloured graphs.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT FieldTheoryResults.HQFTUnique
open scoped TensorProduct Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A coloured graph is its union with one in the empty manifold. -/
theorem ColouredFilling.nonempty_joined_of_isEmpty {N N' : XManifold.{0} X x 2}
    (Q : ColouredFilling S φ N) (P : ColouredFilling S φ N') (h : IsEmpty N'.M)
    (hW : IsEmpty P.space.W) : Nonempty (Joined (unionEmptyRight N N' h) Q P Q) := by
  obtain ⟨g, hg⟩ := Q.exists_extends
  obtain ⟨g', hg'⟩ := P.exists_extends
  have hb : IsEmpty P.toXGraph.bare.W := hW
  replace hW : IsEmpty (P.withMap g').space.W := hW
  have ha : IsEmpty (Fin (P.withMap g').graph.arcs) := ⟨fun r => hW.elim (P.graph.arc r 0)⟩
  have hc : IsEmpty (Fin (P.withMap g').graph.coupons) := ⟨fun c => hW.elim (P.graph.coupon c 0)⟩
  let D₀ := cobordismUnionEmptyRight Q.toXGraph.bare P.toXGraph.bare hb
  let F : (P.withMap g').Embedding (Q.withMap g) D₀.j :=
    { isClosedEmbedding :=
        { eq_induced := Subsingleton.elim _ _
          injective := fun w => hW.elim w
          isClosed_range := (finite_range D₀.j).isClosed }
      contMDiff := fun w => hW.elim w
      isPreserving := fun w => hW.elim w
      arc := fun r => ha.elim r
      coupon := fun c => hc.elim c
      legs_eq := fun c => hc.elim c
      arc_eq := fun r => ha.elim r
      coupon_eq := fun c => hc.elim c
      map_eq := fun w => hW.elim w.1
      iso := fun {_ _} _ {_ r} => ha.elim r
      iso_left := fun {_ _ _} _ _ _ _ {_ r} => ha.elim r
      iso_right := fun {_ _} _ {_ _ r} => ha.elim r
      hom_natural := fun {_ _ c} => hc.elim c }
  exact ⟨{
    union := D₀
    target_i := fun _ => rfl
    target_j := fun m => h.elim m
    map₀ := g
    extends₀ := hg
    map₁ := g'
    extends₁ := hg'
    map := g
    embedding₀ := .refl (Q.withMap g)
    embedding₁ := F
    isCompl_arc := by
      rw [range_eq_empty F.arc]
      exact (range_id (α := Fin Q.graph.arcs)) ▸ isCompl_top_bot
    isCompl_coupon := by
      rw [range_eq_empty F.coupon]
      exact (range_id (α := Fin Q.graph.coupons)) ▸ isCompl_top_bot
    points_eq := Subset.antisymm (fun p hp => .inl ⟨p, hp, rfl⟩)
      (union_subset (fun _ ⟨_, hp, h⟩ => h ▸ hp) fun _ ⟨w, _⟩ => hW.elim w) }⟩

/-- The vectors that span the spaces of a theory `H` and are respected by disjoint unions. -/
structure IsSpanning (H : HQFT.{0} X x 2 k)
    (v : ∀ {N : XManifold.{0} X x 2}, ColouredFilling S φ N → H.space N) : Prop where
  span (N : XManifold.{0} X x 2) : Submodule.span k (range (v (N := N))) = ⊤
  union {N N' N'' : XManifold.{0} X x 2} (U : N.DisjointUnion N' N'') (P : ColouredFilling S φ N)
    (P' : ColouredFilling S φ N') (Q : ColouredFilling S φ N'') :
    ColouredFilling.Joined U P P' Q → H.tensorIso U (v Q) = v P ⊗ₜ v P'

/-- The empty graph in the empty manifold has the value `1`. -/
theorem IsSpanning.unitIso_of_isEmpty {H : HQFT.{0} X x 2 k}
    {v : ∀ {N : XManifold.{0} X x 2}, ColouredFilling S φ N → H.space N} (hv : IsSpanning H v)
    {N : XManifold.{0} X x 2} (P : ColouredFilling S φ N) (h : IsEmpty N.M)
    (hW : IsEmpty P.space.W) : H.unitIso N h (v P) = 1 := by
  have key : ∀ Q : ColouredFilling S φ N, H.unitIso N h (v P) • v Q = v Q := by
    intro Q
    let D := unionEmptyRight N N h
    obtain ⟨J⟩ := Q.nonempty_joined_of_isEmpty P h hW
    have hD := hv.union D Q P Q J
    have hu := LinearMap.congr_fun (H.tensorIso_unit_right D h (XManifold.XHomeomorph.refl N)
      fun _ => rfl) (v Q)
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, hD,
      TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul] at hu
    rw [hu, ← act_symm_apply, act_eq_refl H _ fun _ => rfl]
  have hle : (⊤ : Submodule k (H.space N)) ≤ LinearMap.eqLocus
      (H.unitIso N h (v P) • LinearMap.id) LinearMap.id := by
    rw [← hv.span N, Submodule.span_le]
    rintro _ ⟨Q, rfl⟩
    exact key Q
  have h' : H.unitIso N h (v P) • (H.unitIso N h).symm 1 = (H.unitIso N h).symm 1 :=
    hle Submodule.mem_top
  simpa using congrArg (H.unitIso N h) h'

end FurtherTheory.GraphHQFT

end
