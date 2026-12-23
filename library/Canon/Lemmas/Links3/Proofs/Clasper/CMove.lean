import Canon.Bridge.Proofs.Clasper.Models
import Canon.Bridge.Proofs.Clasper.PureBraid.ModelChange
import Canon.Bridge.Proofs.Clasper.PureBraid.TreeWordMove
import Canon.Bridge.Proofs.Clasper.RootedSlab.BranchExists
import Canon.Bridge.Proofs.Clasper.RootedSlab.NodeStep
import Canon.Bridge.Proofs.Clasper.RootedSlab.Normalise
import Canon.Lemmas.Links3.Proofs.Clasper.PureBraidEquivalence

/-!
# Moves of links along trees

A move of some proofs, `Canon.ProperLink.IsTreeCkMove`, puts the Brunnian braid of a tree in place
of straight strands in a ball. An official `C_k`-move, `Clasper.Link.IsCMove`, is surgery along a
strict tree clasper of degree `k`, whose disk-leaves any number of strands may cross. For every
`k ≥ 1` the two kinds of moves generate, together with isotopy, the same equivalence of links.
One move of the proofs is less than one official move: it has one strand at each leaf of the tree.

## Main results

* `Published3.Links.eqvGen_isTreeCkMove_iff`: both kinds of moves generate one equivalence.
* `Published3.Links.exists_isCMove_not_isTreeCkMove`: an official move that is not one of the
  proofs.
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Links

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] {a c k : ℕ}
  {P : Fin a × Bool → M} {o : Manifold.Orientation J M} {γ γ' : Clasper.Link J M P c}

/-- An official `C_k`-move is a chain of moves of the proofs. -/
theorem isCkEquivalent_of_isCMove (h : γ.IsCMove o k γ') :
    γ.toProperLink.IsCkEquivalent o.toOther k γ'.toProperLink :=
  h.isCkEquivalent_toProperLink_of_branchPictures
    fun _ _ _ _ _ _ hC hF hfree hL _ hp =>
      Clasper.TreeSurgery.PlaceSystem.hasBranchPicture_of_join hC hF hfree hL
        (fun hA hB _ _ tw _ h1 h2 h3 => Clasper.RootedSlab.exists_node hA hB tw h1 h2 h3) hp

/-- For `k ≥ 1` the moves of the proofs connect the conversions of two official links exactly when
official `C_k`-moves connect the links. -/
theorem isCkEquivalent_toProperLink_iff (hk : 1 ≤ k) :
    γ.toProperLink.IsCkEquivalent o.toOther k γ'.toProperLink ↔ γ.CEquivalent o k γ' := by
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := Clasper.ModelBridge.exists_backModel_isCarrying
    exact Clasper.Link.cEquivalent_of_isCkEquivalent _ hψ Clasper.ModelBridge.backModel_axis
      Clasper.ModelBridge.forthModel hk h
  · intro h
    induction h with
    | rel _ _ h =>
      exact h.elim isCkEquivalent_of_isCMove fun h => .rel _ _ (.inr h.isIsotopic_toProperLink)
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The moves of the proofs keep the ends of the arcs. -/
theorem ends_eq_of_isCkEquivalent {o : Canon.ManifoldOrientation J M}
    {L L' : Canon.ProperLink J M c a} (h : L.IsCkEquivalent o k L') (i : Fin a) :
    L.arc i 0 = L'.arc i 0 ∧ L.arc i 1 = L'.arc i 1 := by
  induction h with
  | refl => exact ⟨rfl, rfl⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
  | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩
  | rel _ _ h =>
    rcases h with ⟨g, g', h₁, h₂, w, -, hr⟩ | h
    · obtain ⟨h₀, h₃⟩ : g.arc i 0 = g'.arc i 0 ∧ g.arc i 1 = g'.arc i 1 := by
        rcases hr with ⟨_, -, -, -, hag⟩ | ⟨_, -, -, -, hag⟩
        · exact ⟨(hag.2 i).2.1, (hag.2 i).2.2.1⟩
        · exact ⟨(hag.2 i).2.1.symm, (hag.2 i).2.2.1.symm⟩
      have e₁ := ends_eq_of_isIsotopic h₁ i
      have e₂ := ends_eq_of_isIsotopic h₂ i
      exact ⟨e₁.1.trans (h₀.trans e₂.1), e₁.2.trans (h₃.trans e₂.2)⟩
    · exact ends_eq_of_isIsotopic h i

/-- **`C_k`-moves.** For `k ≥ 1` two links in an oriented 3-manifold with smooth boundary are
connected by isotopies and moves of the proofs exactly when they run through the curves of two
official links of one pattern that isotopies and official `C_k`-moves connect. -/
theorem eqvGen_isTreeCkMove_iff (hJ : HasBoundaryFunctions J M) (o : Canon.ManifoldOrientation J M)
    (hk : 1 ≤ k) (L L' : Canon.ProperLink J M c a) :
    Relation.EqvGen (fun g g' => g.IsTreeCkMove o k g' ∨ g.IsIsotopic g') L L' ↔
      ∃ (P : Fin a × Bool → M) (γ γ' : Clasper.Link J M P c),
        SameCurves γ.curves L.circle L.arc ∧ SameCurves γ'.curves L'.circle L'.arc ∧
          Relation.EqvGen (fun δ δ' : Clasper.Link J M P c =>
            δ.IsCMove (Manifold.Orientation.ofOther o) k δ' ∨ δ.Equivalent δ') γ γ' := by
  have key : ∀ {P : Fin a × Bool → M} {γ γ' : Clasper.Link J M P c},
      SameCurves γ.curves L.circle L.arc → SameCurves γ'.curves L'.circle L'.arc →
        (L.IsCkEquivalent o k L' ↔ γ.CEquivalent (Manifold.Orientation.ofOther o) k γ') := by
    intro P γ γ' h h'
    rw [← isCkEquivalent_toProperLink_iff hk, Manifold.Orientation.toOther_ofOther]
    exact ⟨fun hL => .trans _ _ _ (.rel _ _ (.inr h.isIsotopic))
        (.trans _ _ _ hL (.symm _ _ (.rel _ _ (.inr h'.isIsotopic)))),
      fun hL => .trans _ _ _ (.symm _ _ (.rel _ _ (.inr h.isIsotopic)))
        (.trans _ _ _ hL (.rel _ _ (.inr h'.isIsotopic)))⟩
  refine ⟨fun hL => ?_, fun ⟨P, γ, γ', h, h', hγ⟩ => (key h h').2 hγ⟩
  obtain ⟨γ, h⟩ := exists_link_sameCurves (P := fun e => L.arc e.1 (if e.2 then 1 else 0)) hJ L
    fun i => by simp
  obtain ⟨γ', h'⟩ := exists_link_sameCurves (P := fun e => L.arc e.1 (if e.2 then 1 else 0)) hJ L'
    fun i => by
      have e := ends_eq_of_isCkEquivalent hL i
      exact ⟨by simp [e.1], by simp [e.2]⟩
  exact ⟨_, γ, γ', h, h', (key h h').1 hL⟩

/-- **The single moves differ.** An official `C_1`-move may be surgery along an edge that no strand
meets, so in space it relates the empty link to itself. The moves of the proofs change a link that
crosses a ball in at least two strands, and there is none from the empty link. -/
theorem exists_isCMove_not_isTreeCkMove :
    ∃ (o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (γ : Clasper.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (fun e : Fin 0 × Bool => e.1.elim0) 0),
      γ.IsCMove o 1 γ ∧ ∀ k, ¬γ.toProperLink.IsTreeCkMove o.toOther k γ.toProperLink := by
  let δ : Clasper.Link 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) (fun e : Fin 0 × Bool => e.1.elim0) 0 :=
    .ofLink ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
      fun j => j.elim0⟩
  have h0 : δ.carrier = ∅ := by
    rw [Clasper.Link.carrier_eq_toLink_carrier]
    exact iUnion_of_empty _
  have hδ : ∀ d : Fin 2, ∃ F : Finset ℂ, (∀ ζ ∈ F, ‖ζ‖ < 1 / 2) ∧
      ∀ p ∈ Clasper.diskLeafDomain,
        Clasper.exChart (Sum.inr (Sum.inl d)) p ∈ δ.carrier ↔ p.2 ∈ F :=
    fun d => ⟨∅, by simp, by simp [h0]⟩
  have hmove : δ.IsCMove Clasper.stdOr 1 δ :=
    ⟨Clasper.edgeTree δ.carrier hδ, δ, Clasper.isTree_edgeTree _ _, Clasper.isStrict_edgeTree _ _,
      rfl, ⟨Clasper.claspSurgery, .of_isTubeRegluing (Clasper.isSurgeryTube_edgeTree _ _)
        ⟨Clasper.claspSurgery_spec.1, Clasper.isTubeRegluing_of_t2 Clasper.claspSurgery_spec.2⟩,
        fun i => i.elim0, fun j => j.elim0⟩, .refl _⟩
  let Φ := (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℝ × ℂ) (F := EuclideanSpace ℝ (Fin 3))
    (by simp)).toDiffeomorph
  let o' : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
    .ofOther (Clasper.stdOr.toOther.comap Φ.symm (Φ.symm.contMDiff.of_le (by simp))
      fun q => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)
  have hor' : o'.Preserves Clasper.stdOr Φ.symm :=
    (o'.preserves_toOther_iff Clasper.stdOr Φ.symm).1
      (Clasper.stdOr.toOther.isOrientationPreserving_comap Φ.symm
        (Φ.symm.contMDiff.of_le (by simp))
        fun q => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)
  have hP : ∀ e : Fin 0 × Bool, Φ e.1.elim0 = e.1.elim0 := fun e => e.1.elim0
  refine ⟨o', δ.mapDiffeomorph Φ hP, hmove.mapDiffeomorph Φ hP hor'.diffeomorph_symm hor',
    fun k h => ?_⟩
  obtain ⟨g, g', -, -, w, -, hr⟩ := h
  have he : ∀ L : Canon.ProperLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0 0, L.image = ∅ := fun L => by
    simp [Canon.ProperLink.image]
  have hne : (Canon.BraidWord.geometricBraid w).Nonempty :=
    ⟨_, mem_iUnion.2 ⟨0, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩⟩⟩
  rcases hr with ⟨e, -, h, -⟩ | ⟨e, -, h, -⟩ <;>
    · rw [he, empty_inter] at h
      exact (hne.image e).ne_empty h.symm

end Published3.Links
