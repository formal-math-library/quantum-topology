/-
A genus one diagram with one generator from a diagram without circles.
-/
import Canon.Lemmas.FloerAnalysis.INV.SmallSurface
import Canon.Lemmas.FloerAnalysis.INV.SurfaceCopy
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Grid.Proofs.GenusZeroStabilisation

/-!
# A genus one diagram of a manifold with a genus zero diagram

A three-manifold with a diagram of genus zero with one basepoint, whose surface is smoothly
embedded, has an admissible diagram of genus one with one generator: the surface is bent in a
chart away from the basepoint, and the two circles of the bend meet once.  The bend is made in a
copy of the manifold in the lowest universe.

## Main results

* `FloerAnalysis.INV.exists_isDiagramOf_genus_one`
-/

noncomputable section

open Set Filter Metric Function Topology Canon Canon.BirthModel Bridge.Stable
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.INV

open _root_.FloerAnalysis _root_.FloerAnalysis.INV
open FurtherProofs.RationalSurgery
open BendLevel Diag FloerAnalysis.Grid

@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]

/-- A smoothly embedded sphere splitting of a copy of the manifold gives, after a bend, an
admissible diagram of genus one of the manifold with one generator. -/
theorem exists_isDiagramOf_genus_one_of_copy (o : Manifold.Orientation (𝓡 3) M)
    {N : ClosedOrientedManifold 3} [ConnectedSpace N.carrier]
    (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℝ, ℂ) ∞ S] {ι : S → N.carrier} {H₁ H₂ : Set N.carrier}
    (hH : Manifold3.IsHeegaardSplitting 0 H₁ H₂) (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    (hemb : IsEmbedding ι) (hd : ∀ p, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι p))
    (hrange : range ι = H₁ ∩ H₂) (q : S) :
    ∃ D : PointedDiagram, D.k = 1 ∧ D.genus = 1 ∧ D.IsDiagramOf o ∧ D.IsAdmissible ∧
      Nonempty (Unique D.Generator) := by
  set oN := Manifold.Orientation.ofOther N.orientation
  set w : N.carrier := ι q with hw₀
  have hwH : w ∈ H₁ ∩ H₂ := hrange ▸ mem_range_self q
  have : Nonempty S := ⟨q⟩
  obtain ⟨p, hp⟩ := exists_notMem_union_of_injOn hemb (A := {w}) (B := {w}) isClosed_singleton
    (a := fun _ => (0 : ℝ)) (b := fun _ => (0 : ℝ)) continuousOn_const
    (subsingleton_singleton.injOn _) continuousOn_const (subsingleton_singleton.injOn _)
  obtain ⟨V, ψ, hB, hoff, h0⟩ := exists_isBendIn hH hι hemb hd hrange (F := {w})
    isClosed_singleton (p := p) fun h => hp (Or.inl h)
  have hwψ : w ∉ ψ.source := fun h => disjoint_left.1 hoff h rfl
  have hcl := closure_compl_snd hH
  have hs₀ : Manifold3.IsSmoothHeegaardSplitting 0 (closure H₂ᶜ) H₂ᶜᶜ := by
    rw [hcl, compl_compl]
    exact isSmoothHeegaardSplitting_of_isEmbedding hH hι hemb hd hrange
  have hs := hB.isSmoothHeegaardSplitting oN hs₀
  obtain ⟨X, _, _, _, _, _, oX₀, C, hC, hCi, -, h₁, h₂, hlev, htype⟩ := hB.exists_collar oN hs
  have hinter : closure V ∩ Vᶜ = frontier V := hB.closure_inter_compl
  -- the collar in the manifold
  set C' : X × ℝ → M := Φ ∘ C with hC'
  have hCd : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C' :=
    Φ.isLocalDiffeomorph_diffeomorph_comp_iff.2 hC
  have hC'i : Injective C' := Φ.injective.comp hCi
  have hl : ∀ x, level C' x = Φ (level C x) := fun _ => rfl
  have hlev' : range (level C') = Φ '' closure V ∩ Φ '' Vᶜ := by
    rw [← image_inter (f := Φ) Φ.injective, hinter, ← hlev, ← range_comp]
    rfl
  have hcemb : IsEmbedding (level C') := (Continuous.isClosedEmbedding
    (hCd.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    fun _ _ e => congrArg Prod.fst (hC'i e)).isEmbedding
  have hsplit : Manifold3.IsHeegaardSplitting 1 (Φ '' closure V) (Φ '' Vᶜ) :=
    hs.isHeegaardSplitting.image Φ.toHomeomorph
  have : ConnectedSpace X := by
    have h := hs.isHeegaardSplitting.isConnected_inter
    rw [hinter, ← hlev, ← image_univ] at h
    exact connectedSpace_iff_univ.2 ⟨h.nonempty.of_image,
      ((Continuous.isClosedEmbedding
        (hC.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
        fun _ _ e => congrArg Prod.fst (hCi e)).isEmbedding.toIsInducing.isPreconnected_image).1
          h.isPreconnected⟩
  obtain ⟨oX, hoX⟩ := exists_orientation_preserves_collar oX₀ o hCd
  -- the circles and the basepoint
  obtain ⟨a, ha, hac⟩ := hB.exists_circle hC hCi hlev (σ := 1) (i := 1) (.inl ⟨rfl, rfl⟩)
  obtain ⟨b, hb, hbc⟩ := hB.exists_circle hC hCi hlev (σ := -1) (i := 2) (.inr ⟨rfl, rfl⟩)
  obtain ⟨v, hv⟩ : w ∈ range (level C) := hlev.ge <| hinter ▸
    ⟨(hB.closure_iff_out hwψ).2 (hcl.symm ▸ hwH.1), by
      rw [mem_compl_iff, hB.mem_iff_out w hwψ, mem_compl_iff, not_not]
      exact hwH.2⟩
  have hsub : ∀ t : Set Space, ψ.symm '' t ⊆ ψ.source := fun t => by
    rintro _ ⟨x, -, rfl⟩
    exact ψ.map_target (hB.mem_target x)
  -- the complements of the circles are connected
  have : ConnectedSpace S := by
    have h := hH.isConnected_inter
    rw [← hrange, ← image_univ] at h
    exact connectedSpace_iff_univ.2
      ⟨⟨q, mem_univ q⟩, hemb.toIsInducing.isPreconnected_image.1 h.isPreconnected⟩
  have : T2Space S := hemb.t2Space
  obtain ⟨p₀, hp₀⟩ := hrange.ge h0
  have hconn : IsPreconnected (frontier H₂ᶜ \ {ψ.symm 0}) := by
    rw [frontier_compl_snd hH, ← hrange, ← hp₀]
    exact isPreconnected_range_sdiff_singleton hemb p₀
  have himg : ∀ c : Circle → X, ∀ (σ : ℝ) (i : Fin 3),
      (∀ u, level C (c u) = ψ.symm (ovalLoop σ i u)) →
        range (level C' ∘ c) = Φ '' (ψ.symm '' range (ovalLoop σ i)) := fun c σ i hc => by
    rw [← range_comp, ← range_comp]
    exact congrArg range (funext fun u => (hl (c u)).trans (congrArg Φ (hc u)))
  have hcc : ∀ t : Set Space, t ⊆ ovals →
      ∀ x ∈ (Φ '' closure V ∩ Φ '' Vᶜ) \ Φ '' (ψ.symm '' t),
        Φ w ∈ connectedComponentIn ((Φ '' closure V ∩ Φ '' Vᶜ) \ Φ '' (ψ.symm '' t)) x := by
    intro t ht x hx
    rw [← image_inter (f := Φ) Φ.injective, hinter, ← image_sdiff (f := Φ) Φ.injective] at hx ⊢
    rw [((hB.isPreconnected_frontier_sdiff hconn ht).image Φ
      Φ.continuous.continuousOn).connectedComponentIn hx]
    exact mem_image_of_mem Φ ⟨hlev ▸ ⟨v, hv⟩, fun h => hwψ (hsub t h)⟩
  have : Nonempty (Fin (1 + 1 - 1)) := ⟨⟨0, by norm_num⟩⟩
  have : Subsingleton (Fin (1 + 1 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
  have hsetA : Manifold3.circleSet (fun _ : Fin (1 + 1 - 1) => level C' ∘ a) =
      Φ '' (ψ.symm '' range (ovalLoop 1 1)) := by
    rw [Manifold3.circleSet, iUnion_const, himg a _ _ hac]
  have hsetB : Manifold3.circleSet (fun _ : Fin (1 + 1 - 1) => level C' ∘ b) =
      Φ '' (ψ.symm '' range (ovalLoop (-1) 2)) := by
    rw [Manifold3.circleSet, iUnion_const, himg b _ _ hbc]
  have hoffC : ∀ t : Set Space, Φ w ∉ Φ '' (ψ.symm '' t) := fun t h =>
    hwψ (hsub t (Φ.injective.mem_set_image.1 h))
  have hpointed : Manifold3.IsPointedHeegaardDiagram 1 1 (Φ '' closure V) (Φ '' Vᶜ)
      (fun _ : Fin (1 + 1 - 1) => level C' ∘ a) (fun _ => level C' ∘ b) (level C' ∘ ![v]) := by
    have hwv : level C' ∘ ![v] = ![Φ w] := funext fun i => by
      simp [hl, hv, Subsingleton.elim i 0]
    rw [hwv]
    refine ⟨hsplit, fun _ => hcemb.comp ha.isEmbedding, fun _ => hcemb.comp hb.isEmbedding,
      fun _ => by rw [← hlev']; exact range_comp_subset_range _ _,
      fun _ => by rw [← hlev']; exact range_comp_subset_range _ _,
      fun i j h => absurd (Subsingleton.elim i j) h, fun i j h => absurd (Subsingleton.elim i j) h,
      fun _ => ?_, fun _ => ?_, ?_, one_pos, injective_of_subsingleton _, fun i => ?_, ?_, ?_⟩
    · obtain ⟨G, hG, hGV, hG', hGc⟩ := hB.exists_lower_disc
      exact ⟨Φ ∘ G, Φ.toHomeomorph.isEmbedding.comp hG, range_comp Φ G ▸ image_mono hGV,
        fun z => Φ.injective.mem_set_image.trans (hG' z),
        fun ζ u e => congrArg Φ ((hGc ζ u e).trans (hac u).symm)⟩
    · obtain ⟨G, hG, hGV, hG', hGc⟩ := hB.exists_upper_disc
      exact ⟨Φ ∘ G, Φ.toHomeomorph.isEmbedding.comp hG, range_comp Φ G ▸ image_mono hGV,
        fun z => Φ.injective.mem_set_image.trans (hG' z),
        fun ζ u e => congrArg Φ ((hGc ζ u e).trans (hbc u).symm)⟩
    · rw [hsetA, hsetB, ← himg a _ _ hac, ← himg b _ _ hbc, ← hlev', range_comp, range_comp,
        ← image_inter hcemb.injective]
      rintro _ ⟨x, ⟨⟨s, rfl⟩, t, ht⟩, rfl⟩
      obtain ⟨c, -, hxc, hc0, hca, hcb⟩ :=
        hB.exists_axes_chart hC hCi hlev ha hb hac hbc ht.symm
      exact exists_isCrossingChart_of_axes hcemb hxc hc0 hca hcb
    · rw [Matrix.cons_val_fin_one, hsetA, hsetB]
      exact ⟨hlev' ▸ ⟨v, congrArg Φ hv⟩, fun h => h.elim (hoffC _) (hoffC _)⟩
    · intro x hx
      rw [hsetA] at hx ⊢
      exact ⟨0, hcc _ (subset_union_left.trans ovals_eq.le) x hx, fun _ _ => Subsingleton.elim _ _⟩
    · intro x hx
      rw [hsetB] at hx ⊢
      exact ⟨0, hcc _ (subset_union_right.trans ovals_eq.le) x hx,
        fun _ _ => Subsingleton.elim _ _⟩
  have hsd : IsSmoothDiagram o 1 1 oX C' (Φ '' closure V) (Φ '' Vᶜ) (fun _ => a) (fun _ => b)
      ![v] :=
    ⟨htype, hCd, hC'i, hoX, fun x t => Φ.injective.mem_set_image.trans (h₁ x t),
      fun x t => Φ.injective.mem_set_image.trans (h₂ x t), hlev', fun _ => ha, fun _ => hb,
      fun _ _ s t e => hB.exists_axes_chart hC hCi hlev ha hb hac hbc e, hpointed⟩
  have hadm : Manifold3.IsAdmissibleDiagram (Φ '' closure V ∩ Φ '' Vᶜ)
      (fun _ : Fin (1 + 1 - 1) => level C' ∘ a) (fun _ => level C' ∘ b)
      (range (level C' ∘ ![v])) := by
    refine Manifold3.isAdmissibleDiagram_of_forall_not_disjoint fun x hx => ?_
    rw [hsetA, hsetB, ← image_union, ← image_union, ovals_eq] at hx ⊢
    rw [not_disjoint_iff]
    exact ⟨Φ w, hcc _ subset_rfl x hx, 0, congrArg Φ hv⟩
  obtain ⟨S', _, _, _, _, _, _, _, oS, Ψ, hoS, -, hΨ, -⟩ :=
    exists_generic_complexStructure hsd.isOfType oX (finite_empty (α := X))
  refine ⟨hsd.toPointedDiagram hoS hΨ one_pos, rfl, rfl, hsd.isDiagramOf hoS hΨ one_pos,
    hsd.isAdmissible hoS hΨ one_pos hadm, ?_⟩
  -- one generator
  have hab : a (-1) = b (-1) := congrArg Prod.fst (hCi (a₁ := (a (-1), 0)) (a₂ := (b (-1), 0))
    ((hac _).trans ((congrArg ψ.symm ((ovalLoop_neg_one _ _).trans
      (ovalLoop_neg_one _ _).symm)).trans (hbc _).symm)))
  have : Subsingleton (Fin (hsd.toPointedDiagram hoS hΨ one_pos).d) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have hmem : (SymmetricProductSpace.mk fun _ => Ψ.symm (a (-1)) :
      SymmetricProductSpace _ (hsd.toPointedDiagram hoS hΨ one_pos).d) ∈
      HeegaardFloer.torus (range ∘ (hsd.toPointedDiagram hoS hΨ one_pos).lower) ∩
        HeegaardFloer.torus (range ∘ (hsd.toPointedDiagram hoS hΨ one_pos).upper) :=
    ⟨⟨_, fun k => ⟨-1, rfl⟩, rfl⟩, ⟨_, fun k => ⟨-1, congrArg Ψ.symm hab.symm⟩, rfl⟩⟩
  refine ⟨{ default := ⟨_, hmem⟩, uniq := ?_ }⟩
  rintro ⟨x, ⟨P, hP, rfl⟩, Q, hQ, hPQ⟩
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P Q).1 hPQ.symm
  refine Subtype.ext (congrArg SymmetricProductSpace.mk (funext fun k => ?_))
  obtain ⟨s, hs'⟩ := hP k
  obtain ⟨t, ht'⟩ := hQ k
  rw [hσ, comp_apply, Subsingleton.elim (σ k) k, ← hs'] at ht'
  have he : ovalLoop (-1) 2 t = ovalLoop 1 1 s :=
    hB.injective_symm (by rw [← hac, ← hbc]; exact congrArg (level C) (Ψ.symm.injective ht'))
  have hzero : ovalLoop 1 1 s = 0 := inter_ovalLoop.le ⟨⟨s, rfl⟩, t, he⟩
  rw [← hs']
  exact congrArg (Ψ.symm ∘ a) (injective_ovalLoop (σ := 1) (i := 1) (by norm_num) (by decide)
    (hzero.trans (ovalLoop_neg_one _ _).symm))

/-- **A diagram without circles gives a diagram of genus one with one generator.** -/
theorem exists_isDiagramOf_genus_one [CompactSpace M] [ConnectedSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {α β : Fin (0 + 1 - 1) → Circle → M}
    {w : Fin 1 → M} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    {ι : S → M} (h : HeegaardFloer.IsComplexHeegaardDiagram o 0 1 H₁ H₂ α β w ι) :
    ∃ D : PointedDiagram, D.k = 1 ∧ D.genus = 1 ∧ D.IsDiagramOf o ∧ D.IsAdmissible ∧
      Nonempty (Unique D.Generator) := by
  have : CompactSpace S := (h.complexStructure.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((h.complexStructure.isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr h.complexStructure.range_eq)).symm)).compactSpace
  obtain ⟨S₀, _, _, _, ⟨σ⟩⟩ := exists_smallSurface S
  have h₀ := isComplexHeegaardDiagram_comp σ h
  obtain ⟨N, ⟨Φ⟩⟩ := Bridge.exists_closedOrientedManifold_diffeomorph o
  have : ConnectedSpace N.carrier :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S₀
  have hι := h₀.complexStructure
  set ι' : S₀ → N.carrier := Φ.symm ∘ ι ∘ σ with hι'
  have hH : Manifold3.IsHeegaardSplitting 0 (Φ.symm '' H₁) (Φ.symm '' H₂) :=
    h.isPointed.isHeegaardSplitting.image Φ.symm.toHomeomorph
  have hd : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι' x) := fun x => by
    rw [hι', mfderiv_comp x (Φ.symm.mdifferentiable (by simp) _)
      ((hι.contMDiff.mdifferentiable (by simp)) x)]
    exact ((Φ.symm.mfderivToContinuousLinearEquiv (by simp) _).injective).comp
      (hι.injective_mfderiv x)
  have hrange : range ι' = Φ.symm '' H₁ ∩ Φ.symm '' H₂ := by
    rw [← image_inter (f := Φ.symm) Φ.symm.injective, ← hι.range_eq, hι', range_comp]
  obtain ⟨x, -⟩ := hι.range_eq.ge (h.isPointed.basepoint_mem 0).1
  exact exists_isDiagramOf_genus_one_of_copy o Φ hH (Φ.symm.contMDiff.comp hι.contMDiff)
    (Φ.symm.toHomeomorph.isEmbedding.comp hι.isEmbedding) hd hrange x

end FurtherProofs.RationalSurgery.FloerAnalysis.INV
