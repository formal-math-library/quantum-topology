/-
Cell systems that keep the orientation, after a reflection of components.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.CellSpace.BandTails
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarBodyCore
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.Orient
import Canon.Lemmas.LatticeConjectures.Skein.Reflection.Anchor
import Canon.Lemmas.Manifold.LocalDiffeomorphAt

/-!
# Orienting the cellulation

A straightened chart of the thickened graph keeps or turns round the orientation on each
component of the graph. Reflect the components on which it turns it round: a topological system of
the reflected curves that follows the band model near the middles of the bands is then made smooth
without moving it there, and gives a cell system of the oriented manifold.

## Main results

* `LatticeConjectures.Skein.IsTopCellSystem.exists_isCellSystem`: a topological system that is
  regular and positive at the middles of the bands gives a cell system.
* `LatticeConjectures.Skein.exists_sign`: the components where a regular chart turns the
  orientation round.
* `LatticeConjectures.Skein.exists_reflection`: the reflection after which systems are oriented.
-/

open CombinatorialMapB Set Filter Function Topology RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The band coordinates turned round, as a linear map. -/
private theorem exists_equiv_turnBand (b : Bool) : ∃ L : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ,
    Reflection.turnBand b = L := by
  cases b
  · exact ⟨ContinuousLinearEquiv.refl ℝ _, funext fun q => rfl⟩
  · exact ⟨(ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      ((ContinuousLinearEquiv.neg ℝ (M := ℝ)).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)),
      funext fun q => by simp [Reflection.turnBand]⟩

/-- Turning the band coordinates round is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_turnBand (b : Bool) (q : ℝ × ℝ × ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (Reflection.turnBand b) q := by
  obtain ⟨L, hL⟩ := exists_equiv_turnBand b
  rw [hL]
  exact L.toDiffeomorph.isLocalDiffeomorph q

/-- Turning round across reverses the orientation of space. -/
theorem preservesAt_turnBand_true (q : ℝ × ℝ × ℝ) :
    spaceManifoldOrientation.PreservesAt (-spaceManifoldOrientation) (Reflection.turnBand true)
      q := by
  refine (Manifold.Orientation.preservesAt_or_neg spaceManifoldOrientation spaceManifoldOrientation
      ?_).resolve_left
    (not_preservesAt_space_of_det3_neg ?_)
  · exact ((isLocalDiffeomorphAt_turnBand true q).mfderivToContinuousLinearEquiv
      (by simp)).bijective
  · obtain ⟨L, hL⟩ := exists_equiv_turnBand true
    rw [hL, L.fderiv]
    simp [← hL, Reflection.turnBand, det3]

/-- A positive map is a local diffeomorphism at each point of its open domain. -/
theorem IsPositiveMap.isLocalDiffeomorphAt {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {N : Set (ℝ × ℝ × ℝ)} (hg : IsPositiveMap g N) (hN : IsOpen N) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ N) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ g x :=
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hN.mem_nhds hx) fun _ hy =>
      (hg.isSpaceChart hN).contMDiffOn.contMDiffAt (hN.mem_nhds hy))
    ((hg.isSpaceChart hN).bijective_mfderiv hx)

/-- The turned middle of a band is the middle. -/
theorem turnBand_middle (b : Bool) : Reflection.turnBand b (1 / 2, 0, 0) = (1 / 2, 0, 0) := by
  cases b <;> simp [Reflection.turnBand]

/-- Turning round twice gives the coordinates back. -/
theorem turnBand_turnBand (b : Bool) (q : ℝ × ℝ × ℝ) :
    Reflection.turnBand b (Reflection.turnBand b q) = q := by
  cases b <;> simp [Reflection.turnBand]

/-- The origin lies in the core of a vertex. -/
theorem vertexOrigin_mem : (0 : ℝ × ℝ × ℝ) ∈ vertexCoreDom :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A map that is regular on the core keeps the orientation at a point of it if it does at the
middle of a band at a dart of the vertex or at the edge of the point. -/
theorem ThickGraph.preservesAt_iff_middle {G : ThickGraph Γ} {f : ℝ × ℝ × ℝ → M}
    (hf : ∀ x ∈ G.core, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ f x) (d : D)
    {w : ℝ × ℝ × ℝ} (hw : w ∈ G.vertexMap (Γ.vert d) '' vertexCoreDom ∪
      G.bandMap (Γ.edge d) '' bandCoreDom) :
    spaceManifoldOrientation.PreservesAt o f w ↔
      spaceManifoldOrientation.PreservesAt o f (G.bandMap (Γ.edge d) (1 / 2, 0, 0)) := by
  obtain ⟨S, hS, hSc, hSv, -, hSb⟩ := G.exists_isPreconnected_core d
  have hm := hSb (mem_image_of_mem _ bandMiddle_mem)
  have hw' := union_subset hSv hSb hw
  exact ⟨fun h => preservesAt_of_isPreconnected hSc (fun x hx => hf x (hS hx)) hw' h hm,
    fun h => preservesAt_of_isPreconnected hSc (fun x hx => hf x (hS hx)) hm h hw'⟩

/-- **Signs of the components**: a map that is regular on the core keeps the orientation at the
middle of every band once the bands at the marked vertices are turned round; the marks are
constant along the edges. -/
theorem exists_sign {G : ThickGraph Γ} {f : ℝ × ℝ × ℝ → M}
    (hf : ∀ x ∈ G.core, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ f x)
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ σ : V → Bool, (∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d)) ∧ ∀ e,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞
        (f ∘ G.bandMap e ∘ Reflection.turnBand (σ (Γ.vert (G.tail e)))) (1 / 2, 0, 0) ∧
      spaceManifoldOrientation.PreservesAt o
          (f ∘ G.bandMap e ∘ Reflection.turnBand (σ (Γ.vert (G.tail e))))
        (1 / 2, 0, 0) := by
  classical
  let σ : V → Bool := fun v => !decide (spaceManifoldOrientation.PreservesAt o f (G.vertexMap v 0))
  have hkey : ∀ d, spaceManifoldOrientation.PreservesAt o f (G.vertexMap (Γ.vert d) 0) ↔
      spaceManifoldOrientation.PreservesAt o f (G.bandMap (Γ.edge d) (1 / 2, 0, 0)) := fun d =>
    G.preservesAt_iff_middle hf d (Or.inl (mem_image_of_mem _ vertexOrigin_mem))
  refine ⟨σ, fun d => ?_, fun e => ?_⟩
  · simp only [σ, Bool.not_inj_iff, decide_eq_decide]
    rw [hkey, hkey, Γ.edge_flip_apply]
  · have hm := G.bandMap_mem_core (e := e) bandMiddle_mem
    have hg := (G.bandMap_positive e).isLocalDiffeomorphAt isOpen_bandDom
      (bandCoreDom_subset bandMiddle_mem)
    have hgp := ((G.bandMap_positive e).isSpaceChart isOpen_bandDom).preservesAt _
      (bandCoreDom_subset bandMiddle_mem)
    have hfg : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (f ∘ G.bandMap e)
        (1 / 2, 0, 0) := hg.comp (K := 𝓡 3) (P := M) (hf _ hm)
    refine ⟨(isLocalDiffeomorphAt_turnBand _ _).comp (K := 𝓡 3) (P := M)
      (g := f ∘ G.bandMap e) ?_, ?_⟩
    · rwa [turnBand_middle]
    · have hk := hkey (G.tail e)
      rw [G.edge_tail] at hk
      cases hσ : σ (Γ.vert (G.tail e))
      · have hp : spaceManifoldOrientation.PreservesAt o f (G.bandMap e (1 / 2, 0, 0)) :=
          hk.1 (by simpa [σ] using hσ)
        exact hp.comp hgp ((hf _ hm).mdifferentiableAt (by simp))
          (hg.mdifferentiableAt (by simp))
      · have hn : ¬ spaceManifoldOrientation.PreservesAt o f (G.bandMap e (1 / 2, 0, 0)) :=
          fun hp => by
          simp [σ, hk.2 hp] at hσ
        have hp : spaceManifoldOrientation.PreservesAt (-o) f (G.bandMap e (1 / 2, 0, 0)) :=
          (Manifold.Orientation.preservesAt_or_neg spaceManifoldOrientation o
            ((hf _ hm).mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_left hn
        have hp' : (-spaceManifoldOrientation).PreservesAt o (f ∘ G.bandMap e)
            (Reflection.turnBand true (1 / 2, 0, 0)) := by
          rw [turnBand_middle]
          exact (hp.comp hgp ((hf _ hm).mdifferentiableAt (by simp))
            (hg.mdifferentiableAt (by simp))).of_neg_right
        exact hp'.comp (preservesAt_turnBand_true _)
          (by rw [turnBand_middle]; exact hfg.mdifferentiableAt (by simp))
          ((isLocalDiffeomorphAt_turnBand true _).mdifferentiableAt (by simp))

variable [T2Space M] {P ι : Type*} [Finite P]

/-- **A topological system that is regular and positive at the middles of the bands**, and whose
kept part is joined to the core, gives a cell system with the same tubes and kept part. -/
theorem IsTopCellSystem.exists_isCellSystem {G : ThickGraph Γ}
    {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {N K Ω : Set (ℝ × ℝ × ℝ)} {j : ℝ × ℝ × ℝ → M}
    {slab : P → ℝ × ℝ × ℝ → M} {ball : ι → ℝ × ℝ × ℝ → M}
    (hs : IsTopCellSystem G tube N K Ω j slab ball) (o : Manifold.Orientation (𝓡 3) M)
    (hjoin : ∀ y ∈ Ω, ∃ S ⊆ Ω, IsPreconnected S ∧ y ∈ S ∧ (S ∩ G.core).Nonempty)
    (hreg : ∀ e, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (j ∘ G.bandMap e) (1 / 2, 0, 0))
    (hpos : ∀ e, spaceManifoldOrientation.PreservesAt o (j ∘ G.bandMap e) (1 / 2, 0, 0)) :
    ∃ chart slab' ball', IsCellSystem (ι := ι) o G tube Ω chart slab' ball' := by
  classical
  have : Finite E := Finite.of_injective G.tail fun a b h => by
    rw [← G.edge_tail a, h, G.edge_tail]
  let m : E → ℝ × ℝ × ℝ := fun e => G.bandMap e (1 / 2, 0, 0)
  have hmN : ∀ e, m e ∈ N := fun e =>
    hs.part_subset (hs.kept_subset (hs.core_subset (G.bandMap_mem_core bandMiddle_mem)))
  have hg : ∀ e, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (G.bandMap e)
      (1 / 2, 0, 0) := fun e =>
    (G.bandMap_positive e).isLocalDiffeomorphAt isOpen_bandDom (bandCoreDom_subset bandMiddle_mem)
  have hev : ∀ e, ∀ᶠ x in 𝓝 (m e),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ j x := fun e => by
    obtain ⟨Φ, hmΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_comp_right (hg e) (hreg e)
    exact eventually_of_mem (Φ.open_source.mem_nhds hmΦ) fun y hy => ⟨Φ, hy, hΦ⟩
  choose r hr hsub using fun e => Metric.nhds_basis_closedBall.mem_iff.1 (hev e)
  obtain ⟨chart, slab', ball', hR, heq⟩ := hs.exists_isRegularCellSystem
    (K₀ := ⋃ e, Metric.closedBall (m e) (r e))
    (isClosed_iUnion_of_finite fun e => Metric.isClosed_closedBall) (fun x hx => by
      obtain ⟨e, he⟩ := mem_iUnion.1 hx.2
      exact hsub e he)
  have hm : ∀ e, spaceManifoldOrientation.PreservesAt o chart (m e) := fun e => by
    have hgp := ((G.bandMap_positive e).isSpaceChart isOpen_bandDom).preservesAt _
      (bandCoreDom_subset bandMiddle_mem)
    have hcj : j =ᶠ[𝓝 (m e)] chart := by
      filter_upwards [hs.isOpen_nhd.mem_nhds (hmN e), Metric.closedBall_mem_nhds (m e) (hr e)]
        with x hxN hx
      exact (heq x ⟨hxN, mem_iUnion.2 ⟨e, hx⟩⟩).symm
    refine Manifold.Orientation.PreservesAt.of_comp_right (j := G.bandMap e)
      (w := (1 / 2, 0, 0)) hgp
      ((hpos e).congr_of_eventuallyEq
        (hcj.comp_tendsto ((hg e).contMDiffAt.continuousAt.tendsto)))
      ((hR.chart_regular _ (hs.core_subset
        (G.bandMap_mem_core bandMiddle_mem))).mdifferentiableAt (by simp))
      ((hg e).mdifferentiableAt (by simp))
  have hcore : ∀ w ∈ G.core, spaceManifoldOrientation.PreservesAt o chart w := by
    have hf : ∀ x ∈ G.core, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ chart x :=
      fun x hx => hR.chart_regular x (hs.core_subset hx)
    rintro w (hw | hw) <;> obtain ⟨i, hw⟩ := mem_iUnion.1 hw
    · refine (G.preservesAt_iff_middle hf (G.base i) (Or.inl ?_)).2 (hm _)
      rwa [G.vert_base]
    · refine (G.preservesAt_iff_middle hf (G.tail i) (Or.inr ?_)).2 (hm _)
      rwa [G.edge_tail]
  obtain ⟨ball'', h⟩ := hR.exists_isCellSystem (o := o) fun x hx => by
    obtain ⟨S, hS, hSc, hxS, w, hwS, hw⟩ := hjoin x hx
    exact preservesAt_of_isPreconnected hSc (fun y hy => hR.chart_regular y (hS hy)) hwS
      (hcore w hw) hxS
  exact ⟨chart, slab', ball'', h⟩

/-- **Orienting the cellulation**: in an oriented manifold homeomorphic to the cellulated space
some components can be reflected so that every topological system of the reflected curves, joined
to the core and laid on the band model near the middles of the bands, gives a cell system of the
oriented manifold. -/
theorem exists_reflection {D : Type u} [Fintype D] [DecidableEq D]
    {Γ : CombinatorialMapB D V E F} {L : PlaquetteCurves Γ P}
    (h : M ≃ₜ (L.cellulatedSpace : Type u)) (o : Manifold.Orientation (𝓡 3) M) {G : ThickGraph Γ}
    {tube : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {N K Ω : Set (ℝ × ℝ × ℝ)}
    {j : ℝ × ℝ × ℝ → (L.cellulatedSpace : Type u)}
    {slab : P → ℝ × ℝ × ℝ → (L.cellulatedSpace : Type u)}
    {ball : ι → ℝ × ℝ × ℝ → (L.cellulatedSpace : Type u)}
    (hs : IsTopCellSystem G tube N K Ω j slab ball) (hmid : ∀ e, ∃ top, L.mid e top ≠ 0)
    (hmodel : ∀ e, ∀ q ∈ middleBox, j (G.bandMap e q) = L.bandModel hmid G.tail e q) :
    ∃ (σ : V → Bool) (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d)),
      ∀ {ι' : Type u} {G' : ThickGraph (Reflection.map Γ σ)}
        {tube' : P → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {N' K' Ω' : Set (ℝ × ℝ × ℝ)}
        {j' : ℝ × ℝ × ℝ → ((Reflection.curves σ L hσ).cellulatedSpace : Type u)}
        {slab' : P → ℝ × ℝ × ℝ → ((Reflection.curves σ L hσ).cellulatedSpace : Type u)}
        {ball' : ι' → ℝ × ℝ × ℝ → ((Reflection.curves σ L hσ).cellulatedSpace : Type u)},
        IsTopCellSystem G' tube' N' K' Ω' j' slab' ball' →
        (∀ y ∈ Ω', ∃ S ⊆ Ω', IsPreconnected S ∧ y ∈ S ∧ (S ∩ G'.core).Nonempty) →
        (∀ e, ∀ q ∈ middleBox, j' (G'.bandMap e q) =
          (Reflection.curves σ L hσ).bandModel hmid G'.tail e q) →
        ∃ chart slab'' ball'', IsCellSystem (ι := ι') o G' tube' Ω' chart slab'' ball'' := by
  obtain ⟨Ψ, -, hΨ⟩ := exists_regularise (ι := Unit) (f := fun _ => h.symm ∘ j) (C := K)
    (K := ∅) (U := N) hs.isOpen_nhd (fun _ => (hs.map h.symm).chart_isOpenEmbedding)
    (fun i i' h => (h (Subsingleton.elim i i')).elim) hs.isCompact_part isClosed_empty
    hs.isOpen_nhd hs.part_subset Subset.rfl (fun _ x hx => hx.2.elim)
  have hreg : ∀ x ∈ G.core,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (Ψ ∘ h.symm ∘ j) x := fun x hx =>
    hΨ () x ⟨hs.part_subset (hs.kept_subset (hs.core_subset hx)),
      Or.inl (hs.kept_subset (hs.core_subset hx))⟩
  obtain ⟨σ, hσ, hband⟩ := exists_sign hreg o
  refine ⟨σ, hσ, fun {ι' G' tube' N' K' Ω' j' slab' ball'} hs' hjoin hmodel' => ?_⟩
  let Φ := Reflection.spaceHomeomorph σ L hσ
  let Θ : ((Reflection.curves σ L hσ).cellulatedSpace : Type u) ≃ₜ M :=
    (Φ.symm.trans h.symm).trans Ψ
  classical
  let r : E → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun e => if G'.tail e = G.tail e then id else bandReverse
  have he : ∀ e, (Θ ∘ j') ∘ G'.bandMap e =ᶠ[𝓝 (1 / 2, 0, 0)]
      ((Ψ ∘ h.symm ∘ j) ∘ G.bandMap e ∘ Reflection.turnBand (σ (Γ.vert (G.tail e)))) ∘ r e :=
    fun e => by
    filter_upwards [isOpen_middleBox.mem_nhds centre_mem_middleBox] with q hq
    have hm := (hmodel' e q hq).trans (PlaquetteCurves.bandModel_tail
      (L := Reflection.curves σ L hσ) (tail := G.tail) hmid G.edge_tail G'.edge_tail e hq)
    have hrq : (if G'.tail e = G.tail e then q else bandReverse q) = r e q := by
      simp only [r]; split_ifs <;> rfl
    rw [hrq] at hm
    have hr : r e q ∈ middleBox := by
      simp only [r]; split_ifs
      exacts [hq, bandReverse_mem_middleBox hq]
    have hq' := Reflection.turnBand_mem_middleBox (σ (Γ.vert (G.tail e))) hr
    have hp := Reflection.spaceHomeomorph_bandModel σ L hσ hmid G.edge_tail e hq'
    rw [turnBand_turnBand, ← hmodel e _ hq', ← hm] at hp
    simp only [Function.comp_apply, Θ, Φ, Homeomorph.trans_apply, ← hp,
      Homeomorph.symm_apply_apply]
  have hr : ∀ e, r e (1 / 2, 0, 0) = (1 / 2, 0, 0) ∧ IsPositiveMap (r e) bandDom := fun e => by
    simp only [r]
    split_ifs
    · exact ⟨rfl, contDiffOn_id, injOn_id _, fun p _ => by simp [det3]⟩
    · exact ⟨by simp [bandReverse]; norm_num, isPositiveMap_bandReverse⟩
  have hmem : ((1 / 2, 0, 0) : ℝ × ℝ × ℝ) ∈ bandDom := bandCoreDom_subset bandMiddle_mem
  refine (hs'.map Θ).exists_isCellSystem o hjoin (fun e => ?_) fun e => ?_
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq ?_ (he e).symm
    refine ((hr e).2.isLocalDiffeomorphAt isOpen_bandDom hmem).comp (K := 𝓡 3) (P := M) ?_
    rw [(hr e).1]
    exact (hband e).1
  · refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ (he e).symm
    have hd := (hr e).2.isLocalDiffeomorphAt isOpen_bandDom hmem
    refine (show spaceManifoldOrientation.PreservesAt o _ (r e (1 / 2, 0, 0)) by
        rw [(hr e).1]; exact (hband e).2).comp
      (((hr e).2.isSpaceChart isOpen_bandDom).preservesAt _ hmem) ?_
      (hd.mdifferentiableAt (by simp))
    rw [(hr e).1]
    exact (hband e).1.mdifferentiableAt (by simp)

end LatticeConjectures.Skein
