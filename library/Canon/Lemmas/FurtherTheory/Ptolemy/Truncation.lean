/-
A glued space of tetrahedra less its vertices retracts onto the truncated tetrahedra.
-/
import Canon.Lemmas.FurtherTheory.Ptolemy.Pushing
import Canon.Lemmas.Ptolemy.IdealPoints
import Canon.Lemmas.Ptolemy.InteriorVertices
import Canon.Topology.Triangulation.Ideal
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.CompactOpen

/-!
# Truncation and deletion of the vertices

The truncated tetrahedra of a gluing, cut at `xₖ = 2/3`, form a subspace of the glued space.
Pushing the corners onto the truncation triangles is a deformation retraction of the complement
of the vertices onto it.

## Main definitions and results

* `FurtherTheory.truncatedPart`: the truncated tetrahedra in the glued space.
* `FurtherTheory.exists_homeomorph_glued`: it is the space glued from the truncated tetrahedra.
* `FurtherTheory.exists_deformationRetraction`: the retraction.
* `FurtherTheory.exists_homotopyEquiv_truncatedPart`: for an ideal triangulation the truncated
  part has the homotopy type of the manifold, by the map off the vertices.
-/

noncomputable section

open Set Topology TetrahedralGluing
open scoped Manifold unitInterval

universe u v

namespace FurtherTheory

variable {τ : Type v} (g : TetrahedralGluing τ)

/-- The union of the truncated tetrahedra `xₖ ≤ 2/3` in the glued space. -/
def truncatedPart : Set ↥(g.idealVerticesᶜ) :=
  g.idealMk '' {z | ∀ k, z.coord k ≤ 2 / 3}

/-- Gluing the truncated tetrahedra gives the truncated part: truncating before gluing and
afterwards agree. -/
theorem exists_homeomorph_glued {τ : Type} [Finite τ] (g : TetrahedralGluing τ) :
    let G : TruncatedTetrahedralGluing :=
      ⟨τ, inferInstance, g, fun _ _ => True, fun _ _ _ => Iff.rfl⟩
    ∃ e : G.Glued ≃ₜ ↥(truncatedPart g), ∀ p : G.Pieces,
      ((e (Quot.mk _ p)).1.1 : g.space) = Quot.mk _ ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩ := by
  intro G
  let up : G.Pieces → IdealPoint τ := fun p => ⟨⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩, fun i =>
    ((p.2.2.2 i trivial).trans_lt (by norm_num)).ne⟩
  have hup : Continuous up := (continuous_sigma fun t =>
    (@continuous_sigmaMk τ (fun _ => ↥(stdSimplex ℝ (Fin 4))) _ t).comp
      (continuous_subtype_val.subtype_mk _)).subtype_mk _
  let f : G.Glued → ↥(truncatedPart g) := Quot.lift
    (fun p => ⟨g.idealMk (up p), _, fun k => p.2.2.2 k trivial, rfl⟩)
    fun p q hpq => Subtype.ext (Subtype.ext (Quot.sound hpq))
  have hf : Continuous f :=
    continuous_quot_lift _ ((g.continuous_idealMk.comp hup).subtype_mk _)
  let down : ∀ z : IdealPoint τ, (∀ k, z.coord k ≤ 2 / 3) → G.Pieces := fun z hz =>
    ⟨z.1.1, z.coord, z.1.2.2, fun k _ => hz k⟩
  have key : ∀ z w, g.idealMk z = g.idealMk w →
      ((∀ k, z.coord k ≤ 2 / 3) ↔ ∀ k, w.coord k ≤ 2 / 3) ∧
      ∀ hz hw, (Quot.mk _ (down z hz) : G.Glued) = Quot.mk _ (down w hw) := by
    intro z w e
    refine g.idealMk_induction (R := fun z w =>
      ((∀ k, z.coord k ≤ 2 / 3) ↔ ∀ k, w.coord k ≤ 2 / 3) ∧
        ∀ hz hw, (Quot.mk _ (down z hz) : G.Glued) = Quot.mk _ (down w hw))
      (fun _ => ⟨Iff.rfl, fun _ _ => rfl⟩) (fun _ _ h => ⟨h.1.symm, fun a b => (h.2 b a).symm⟩)
      (fun _ _ _ h h' => ⟨h.1.trans h'.1, fun a c => (h.2 a (h.1.1 a)).trans (h'.2 (h.1.1 a) c)⟩) ?_ e
    rintro z w ⟨a, ha, ht, hc⟩
    exact ⟨(forall_congr' fun k => by rw [show z.coord k = w.coord _ from (hc k).symm]).trans
      (Equiv.forall_congr_right (q := fun k => w.coord k ≤ 2 / 3) _),
      fun _ _ => Quot.sound ⟨a, ha, ht, hc⟩⟩
  have hinj : Function.Injective f := fun x y => by
    induction x using Quot.ind with | mk p => ?_
    induction y using Quot.ind with | mk q => ?_
    exact fun e => (key (up p) (up q) (congrArg Subtype.val e)).2
      (fun k => p.2.2.2 k trivial) (fun k => q.2.2.2 k trivial)
  have hsurj : Function.Surjective f := by
    rintro ⟨_, z, hz, rfl⟩
    exact ⟨Quot.mk _ (down z hz), rfl⟩
  have hclosed : IsClosedMap f := fun S hS => by
    let P : Set G.Pieces := Quot.mk _ ⁻¹' S
    have hP : IsClosed P := hS.preimage continuous_quot_mk
    have hT : IsClosed {z : IdealPoint τ | ∃ hz : ∀ k, z.coord k ≤ 2 / 3, down z hz ∈ P} := by
      have : ∀ t : G.ι, CompactSpace (truncatedTetrahedron (G.truncated t)) := fun t =>
        isCompact_iff_compactSpace.1 <| (isCompact_stdSimplex ℝ (Fin 4)).inter_right <| by
          show IsClosed {x : Fin 4 → ℝ | ∀ k, G.truncated t k → x k ≤ 2 / 3}
          simp only [ofPred_forall]
          exact isClosed_iInter fun k => isClosed_iInter fun _ =>
            isClosed_le (continuous_apply k) continuous_const
      have : Finite G.ι := ‹Finite τ›
      convert hup.isClosedMap _ hP using 1
      ext z
      exact ⟨fun ⟨hz, h⟩ => ⟨down z hz, h, rfl⟩,
        by rintro ⟨p, h, rfl⟩; exact ⟨fun k => p.2.2.2 k trivial, h⟩⟩
    have : IsClosed (Subtype.val '' (f '' S)) := by
      rw [← g.isQuotientMap_idealMk.isClosed_preimage]
      convert hT using 1
      ext w
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, e⟩
        induction y using Quot.ind with | mk p => ?_
        have := key (up p) w e
        exact ⟨this.1.1 fun k => p.2.2.2 k trivial, show Quot.mk _ _ ∈ S from
          this.2 (fun k => p.2.2.2 k trivial) (this.1.1 fun k => p.2.2.2 k trivial) ▸ hy⟩
      · rintro ⟨hw, h⟩
        exact ⟨_, ⟨_, h, rfl⟩, rfl⟩
    simpa only [preimage_image_eq _ Subtype.val_injective] using
      this.preimage (continuous_subtype_val (p := (· ∈ truncatedPart g)))
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hf hclosed,
    fun p => rfl⟩

/-- The truncated part is a deformation retract of the complement of the vertices, whatever the
gluing. -/
theorem exists_deformationRetraction :
    ∃ H : C(↥(g.idealVerticesᶜ) × I, ↥(g.idealVerticesᶜ)),
      (∀ p, H (p, 0) = p) ∧ (∀ p, H (p, 1) ∈ truncatedPart g) ∧
      ∀ p ∈ truncatedPart g, ∀ s, H (p, s) = p := by
  refine ⟨pushCorners g, fun p => ?_, fun p => ?_, fun p hp s => ?_⟩
  · obtain ⟨z, rfl⟩ := g.idealMk_surjective p
    refine Subtype.ext (congrArg (Quot.mk _) (congrArg (Sigma.mk _) (Subtype.ext (funext fun i => ?_))))
    simp [pushPoint_apply z.2]
  · obtain ⟨z, rfl⟩ := g.idealMk_surjective p
    exact ⟨⟨⟨z.1.1, pushPoint z.1.2 1⟩, pushPoint_ne_one z.2 1⟩, fun k => by
      show (pushPoint z.1.2 1).1 k ≤ 2 / 3
      simpa [pushPoint_apply z.2] using (push_mem z).2 k, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := hp
    refine Subtype.ext (congrArg (Quot.mk _) (congrArg (Sigma.mk _) (Subtype.ext (funext fun i => ?_))))
    simp [pushPoint_apply z.2, push_eq_self (x := z.1.2.1) hz]
    ring

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [CompactSpace M]
  [T2Space M]

/-- For an ideal triangulation of a compact manifold the map off the vertices, restricted to the
truncated tetrahedra, is a homotopy equivalence with the manifold. -/
theorem exists_homotopyEquiv_truncatedPart (h : g.space ≃ₜ BoundaryCollapse M)
    (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M) :
    ∃ e : ContinuousMap.HomotopyEquiv ↥(truncatedPart g) M,
      e.toFun = (g.complementMap h hv.ge).comp ⟨Subtype.val, continuous_subtype_val⟩ := by
  obtain ⟨H, h0, h1, hfix⟩ := exists_deformationRetraction g
  let X := ↥(truncatedPart g)
  let j : C(X, ↥(g.idealVerticesᶜ)) := ⟨Subtype.val, continuous_subtype_val⟩
  let r : C(↥(g.idealVerticesᶜ), X) := ⟨fun p => ⟨H (p, 1), h1 p⟩, by fun_prop⟩
  let e₁ : ContinuousMap.HomotopyEquiv X ↥(g.idealVerticesᶜ) :=
    { toFun := j
      invFun := r
      left_inv := by
        rw [show r.comp j = ContinuousMap.id X from
          ContinuousMap.ext fun p => Subtype.ext (hfix p.1 p.2 1)]
      right_inv := ⟨ContinuousMap.Homotopy.symm
        { toFun := fun q => H (q.2, q.1)
          continuous_toFun := H.continuous.comp continuous_swap
          map_zero_left := h0
          map_one_left := fun _ => rfl }⟩ }
  let ι := g.complementMap h hv.ge
  have hι := g.isEmbedding_complementMap h hv.ge
  have hrange : range ι = ((𝓡∂ 3).boundary M)ᶜ := by
    rw [g.range_complementMap_eq h hv.ge]
    refine congrArg compl (Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
    · refine BoundaryCollapse.preimage_conePoints.subset ?_
      show Quot.mk _ x ∈ BoundaryCollapse.conePoints M
      exact hv ▸ ⟨_, hx, h.apply_symm_apply _⟩
    · obtain ⟨v, hv', he⟩ := hv.ge ⟨x, hx, rfl⟩
      show h.symm _ ∈ g.idealVertices
      rwa [← he, h.symm_apply_apply]
  obtain ⟨G, hG0, hG1, hGB⟩ := (exists_push_and_collar (M := M)).1
  let E := hι.toHomeomorph
  let back : C(M, ↥(g.idealVerticesᶜ)) := ⟨fun x => E.symm ⟨G (x, 1), hrange ▸ hG1 x⟩,
    E.symm.continuous.comp ((G.continuous.comp
      (continuous_id.prodMk continuous_const)).subtype_mk _)⟩
  have hback : ∀ x, ι (back x) = G (x, 1) := fun x =>
    congrArg Subtype.val (E.apply_symm_apply ⟨G (x, 1), _⟩)
  have hmem : ∀ q : I × ↥(g.idealVerticesᶜ), G (ι q.2, q.1) ∈ range ι := fun q =>
    hrange ▸ hGB _ (g.notMem_boundary_complementMap h hv.ge q.2) q.1
  let e₂ : ContinuousMap.HomotopyEquiv ↥(g.idealVerticesᶜ) M :=
    { toFun := ι
      invFun := back
      left_inv := ⟨ContinuousMap.Homotopy.symm
        { toFun := fun q => E.symm ⟨G (ι q.2, q.1), hmem q⟩
          continuous_toFun := E.symm.continuous.comp ((G.continuous.comp ((ι.continuous.comp
            continuous_snd).prodMk continuous_fst)).subtype_mk _)
          map_zero_left := fun p => hι.injective
            ((congrArg Subtype.val (E.apply_symm_apply ⟨_, hmem (0, p)⟩)).trans (hG0 _))
          map_one_left := fun p => hι.injective
            ((congrArg Subtype.val (E.apply_symm_apply ⟨_, hmem (1, p)⟩)).trans
              (hback (ι p)).symm) }⟩
      right_inv := ⟨ContinuousMap.Homotopy.symm
        { toFun := fun q => G (q.2, q.1)
          continuous_toFun := G.continuous.comp continuous_swap
          map_zero_left := hG0
          map_one_left := fun x => (hback x).symm }⟩ }
  exact ⟨e₁.trans e₂, rfl⟩

end FurtherTheory

end
