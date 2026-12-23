/-
Diffeomorphisms homotopic to the identity do not change the classes of SLn webs.
-/
import Canon.Bridge.Proofs.Surface.PunctureNormal.SmoothClass
import Canon.Lemmas.Manifold.GlueOpenPartition
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.FurtherTheorems.SLnNaturality.DiffeomorphismLifts
import Canon.Lemmas.QuantumTrace.Components.Restrict
import Canon.Lemmas.Surface.IdealTriangulationCount

/-!
# Diffeomorphisms homotopic to the identity and classes of webs

A surface without boundary that has an ideal triangulation is a disjoint union of closed surfaces
less finitely many points, of negative Euler characteristic.  So a diffeomorphism homotopic to the
identity is smoothly isotopic to it, component by component, and it carries every web to a web of
the same class in the `SLₙ` skein algebra.

## Main results

* `FurtherTheorems.SLnNaturality.smoothIsotopicThrough_one_of_homotopic`: the smooth isotopy.
* `FurtherTheorems.SLnNaturality.mk_pushWeb_eq_of_homotopic`: the classes of webs are kept.
-/

open Set Function TopologicalSpace Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnNaturality

open Surface Skein Skein.SLnTriangle FurtherTheory.CornerGeneration

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The components of a surface without boundary that has an ideal triangulation are closed surfaces
less finitely many points, of negative Euler characteristic. -/
theorem exists_isOfType_connectedComponent [BoundarylessManifold (𝓡∂ 2) S] {F E : Type*}
    (lam : IdealTriangulation S F E) (x : S) :
    ∃ g p : ℕ, IsOfType (connectedComponent x) g 0 p ∧ 2 < 2 * g + p := by
  classical
  have hC := lam.isClopen_connectedComponent x
  let T := lam.restrictClopen hC
  have hb : ∀ e, ¬ T.IsBoundaryEdge e := fun e he => by
    obtain ⟨y, hy⟩ := T.edgeSet_nonempty e
    have h := (IdealTriangulation.forall_coe_mem_boundary_iff
      (U := ⟨connectedComponent x, hC.isOpen⟩) T e).2 he y hy
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
    exact h
  have := T.finite_faces
  have := T.finite_edges
  have := Fintype.ofFinite {f : F // lam.faceSet f ⊆ connectedComponent x}
  have := Fintype.ofFinite {e : E // lam.edgeSet e ⊆ connectedComponent x}
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : ConnectedSpace (IdealRealization T.side) := T.toHomeomorph.symm.surjective.connectedSpace
    T.toHomeomorph.symm.continuous
  obtain ⟨g, hg, -⟩ := IdealRealization.exists_isOfType T.side_le_two T.side_surjective fun p => by
    by_contra! h
    exact hb (T.side p.1 p.2) ⟨p, rfl, fun q hq => by_contra fun hne => h q hne hq⟩
  have hX := hg.of_homeomorph T.toHomeomorph
  refine ⟨g, _, hX, ?_⟩
  have h := T.card_edges_add_six_of_isOfType hX
  have : Nonempty {e : E // lam.edgeSet e ⊆ connectedComponent x} := by
    obtain ⟨f, -, -⟩ := T.exists_faceMap_eq ⟨x, mem_connectedComponent⟩
    exact ⟨T.side f 0⟩
  have := Nat.card_pos (α := {e : E // lam.edgeSet e ⊆ connectedComponent x})
  omega

/-- A homotopy from a map to the identity that keeps an open set restricts to it. -/
theorem homotopic_id_restrict {X : Type*} [TopologicalSpace X] {V : Opens X} {f : C(X, X)}
    (G : f.Homotopy (ContinuousMap.id X)) (hG : ∀ t, ∀ x ∈ V, G (t, x) ∈ V) {k : C(V, V)}
    (hk : ∀ x, (k x : X) = f x) : k.Homotopic (ContinuousMap.id V) :=
  ⟨{ toFun := fun q => ⟨G (q.1, q.2), hG q.1 q.2 q.2.2⟩
     continuous_toFun := by fun_prop
     map_zero_left := fun x => Subtype.ext ((G.apply_zero _).trans (hk x).symm)
     map_one_left := fun x => Subtype.ext (G.apply_one _) }⟩

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  [BoundarylessManifold (𝓡∂ 2) S]

/-- A diffeomorphism of a surface without boundary that preserves the orientation is in the group of
these diffeomorphisms. -/
theorem mem_diffeoGroup (Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (hΦ : o.Preserves o Φ) :
    Φ.toHomeomorph ∈ diffeoGroup o (∅ : Set S) := by
  refine ⟨⟨⟨Φ.contMDiff, Φ.symm.contMDiff, hΦ⟩, fun x hx => ?_⟩, image_empty _⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
  exact absurd hx (notMem_empty x)

/-- Smooth isotopies of the members of an open partition are the pieces of one isotopy. -/
theorem smoothIsotopicThrough_of_open_partition {ι : Type*} (V : ι → Opens S)
    (hV : ∀ x : S, ∃! i, x ∈ V i) {f g : S ≃ₜ S} {f' g' : ∀ i, V i ≃ₜ V i}
    (hf : ∀ i (x : V i), (f' i x : S) = f x) (hg : ∀ i (x : V i), (g' i x : S) = g x)
    (h : ∀ i, SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup (o.restrictOpens (V i)) (∅ : Set (V i)))
      (f' i) (g' i)) :
    SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup o (∅ : Set S)) f g := by
  choose F hF hFs hF0 hF1 using h
  choose Φ hΦo hΦ using fun t : ℝ => Manifold.exists_diffeomorph_of_open_partition o o V V hV hV
    (fun i => ⟨(F i t).toEquiv, contMDiff_of_mem_diffeoGroup (hF i t),
      contMDiff_symm_of_mem_diffeoGroup (hF i t)⟩) fun i => (hF i t).1.1.2.2
  have hval : ∀ t i (x : V i), Φ t x = (F i t x : S) := hΦ
  refine ⟨fun t => (Φ t).toHomeomorph, fun t => mem_diffeoGroup _ (hΦo t), fun ⟨t, x⟩ => ?_,
    Homeomorph.ext fun x => ?_, Homeomorph.ext fun x => ?_⟩
  · obtain ⟨i, hi, -⟩ := hV x
    have : Nonempty (V i) := ⟨⟨x, hi⟩⟩
    have hloc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (Subtype.val : V i → S) :=
      Manifold.isLocalDiffeomorph_subtype_val (V i)
    let k : S → V i := invFun Subtype.val
    have hk : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ k x := by
      refine (hloc ⟨x, hi⟩).contMDiffAt_comp_iff.1 ?_
      rw [show k ∘ Subtype.val = id from funext (leftInverse_invFun Subtype.val_injective)]
      exact contMDiffAt_id
    refine ((hloc.contMDiff.comp (hFs i)).contMDiffAt.comp (t, x)
      (contMDiffAt_fst.prodMk (hk.comp (t, x) contMDiffAt_snd))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (t, x)).eventually ((V i).isOpen.mem_nhds hi)] with q hq
    have hq' : (k q.2 : S) = q.2 := invFun_eq (f := (Subtype.val : V i → S)) ⟨⟨q.2, hq⟩, rfl⟩
    exact (congrArg (Φ q.1) hq'.symm).trans (hval q.1 i _)
  · obtain ⟨i, hi, -⟩ := hV x
    refine (hval 0 i ⟨x, hi⟩).trans ?_
    rw [hF0, hf]
  · obtain ⟨i, hi, -⟩ := hV x
    refine (hval 1 i ⟨x, hi⟩).trans ?_
    rw [hF1, hg]

variable {F E : Type*} (lam : IdealTriangulation S F E)

include lam

/-- **Homotopic to the identity implies smoothly isotopic to it**, on a surface without boundary
that has an ideal triangulation. -/
theorem smoothIsotopicThrough_one_of_homotopic (f : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (hf : o.Preserves o f)
    (hhom : (f.toHomeomorph : C(S, S)).Homotopic (ContinuousMap.id S)) :
    SmoothIsotopicThrough (𝓡∂ 2) (diffeoGroup o (∅ : Set S)) f.toHomeomorph 1 := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  obtain ⟨G⟩ := hhom
  -- the components, and the pieces of the homotopy
  let V : ConnectedComponents S → Opens S := fun c => ⟨ConnectedComponents.mk ⁻¹' {c}, by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent⟩
  have hG : ∀ (t : unitInterval) (x : S), ConnectedComponents.mk (G (t, x)) =
      ConnectedComponents.mk x := fun t x => by
    have h1 : Continuous fun t : unitInterval => ConnectedComponents.mk (G (t, x)) :=
      ConnectedComponents.continuous_coe.comp (G.continuous.comp (Continuous.prodMk_left x))
    refine ((isPreconnected_range h1).subsingleton ⟨t, rfl⟩ ⟨1, rfl⟩).trans ?_
    exact congrArg ConnectedComponents.mk (G.apply_one x)
  have hfV : ∀ c, f '' V c = V c := fun c => by
    have h0 : ∀ x, ConnectedComponents.mk (f x) = ConnectedComponents.mk x := fun x => by
      rw [← hG 0 x]
      exact congrArg ConnectedComponents.mk (G.apply_zero x).symm
    ext y
    refine ⟨?_, fun hy => ⟨f.symm y, ?_, f.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact (h0 x).trans hx
    · show ConnectedComponents.mk (f.symm y) = c
      rw [← h0, f.apply_symm_apply]
      exact hy
  choose Φ hΦ using fun c => Manifold.exists_diffeomorph_opens (V := V c) (U := V c)
    (fun x _ => f.isLocalDiffeomorph x) f.injective.injOn (hfV c)
  refine smoothIsotopicThrough_of_open_partition V (fun x => ⟨ConnectedComponents.mk x, rfl,
    fun c hc => (show ConnectedComponents.mk x = c from hc).symm⟩)
    (f' := fun c => (Φ c).toHomeomorph) (g' := fun _ => 1) hΦ (fun _ _ => rfl) fun c => ?_
  have hr : (Φ c).toHomeomorph ∈ diffeoGroup (o.restrictOpens (V c)) (∅ : Set (V c)) :=
    mem_diffeoGroup _ (Manifold.Orientation.preserves_restrictOpens_of_comp (hΦ c)
      (fun v => (Φ c).contMDiff.mdifferentiable (by simp) v)
      (fun x _ => f.contMDiff.mdifferentiable (by simp) x) fun x _ => hf x)
  have hh : ((Φ c).toHomeomorph : C(V c, V c)).Homotopic (ContinuousMap.id (V c)) :=
    homotopic_id_restrict G (fun t x hx => (hG t x).trans hx) (hΦ c)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨g, p, hgp, hlt⟩ := exists_isOfType_connectedComponent lam x
  have hV : IsOfType (V x) g 0 p :=
    hgp.of_homeomorph (Homeomorph.setCongr connectedComponents_preimage_singleton.symm)
  exact hV.mem_smoothIsotopicToOne_of_homotopic hlt (f := ⟨_, hr⟩) hh

/-- **A diffeomorphism homotopic to the identity does not change the classes of webs**, on a surface
without boundary that has an ideal triangulation. -/
theorem mk_pushWeb_eq_of_homotopic (f : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (hf : o.Preserves o f)
    (hhom : (f.toHomeomorph : C(S, S)).Homotopic (ContinuousMap.id S)) {n : ℕ}
    {R : Type*} [CommRing R] (v : Rˣ) (W : FramedWeb (𝓡∂ 2) S n) :
    StatedSLnSkein.mk o R v ((isPushMap_of_isSummand (isSummand_diffeomorph f hf)).pushWeb W) =
      StatedSLnSkein.mk o R v W := by
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := smoothIsotopicThrough_one_of_homotopic lam f hf hhom
  have hpush : ∀ u, IsPushMap (𝓡∂ 2) (𝓡∂ 2) (Prod.map (F u) (id : ℝ → ℝ)) := fun u =>
    isPushMap_of_isSummand (isSummand_diffeomorph (o := o) (o' := o) ⟨(F u).toEquiv,
      contMDiff_of_mem_diffeoGroup (hF u), contMDiff_symm_of_mem_diffeoGroup (hF u)⟩
      (hF u).1.1.2.2)
  have h := isotopic_pushWeb_of_family (I := 𝓡∂ 2) (I' := 𝓡∂ 2)
    (Ψ := fun u => Prod.map (F u) (id : ℝ → ℝ))
    ((hFs.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)) (fun u _ => hpush u) W
  rw [pushWeb_eq_self (hpush 1) (by rw [hF1]; rfl)] at h
  refine StatedSLnSkein.mk_eq_of_isotopic ?_
  convert h using 2
  rw [hF0]
  rfl

end FurtherTheorems.SLnNaturality
