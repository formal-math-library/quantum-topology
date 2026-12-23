import Canon.DefectTQFT.AGS.MappingClassAction
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Surface.TorusMappingClass

/-!
# Lifts of mapping classes

The lifts of the diffeomorphisms of a surface with punctures compose, and depend on the mapping
classes alone.  On a closed surface the complement of a fat graph is compact, so the plaquette of
the cilium is filled, and the lifts are the lifts along the map of the graph.

## Main results

* `DefectTQFT.AGS.isCiliumFilled_of_compact`: the plaquette of the cilium is filled.
* `DefectTQFT.AGS.isLift_zero_iff`: lifts without marked points are lifts along the map.
* `DefectTQFT.AGS.IsLift.mul`, `DefectTQFT.AGS.IsLift.inv`: products and inverses of lifts are
  lifts.
* `DefectTQFT.AGS.isLift_iff_of_mk_eq`: lifts depend on the mapping class alone.
-/

open scoped Manifold ContDiff
open Set FundamentalGroup

namespace DefectTQFT.AGS

section Along

variable {S : Type*} [TopologicalSpace S] {n : ℕ} {P : GluingPattern n}
  {e : C(GluingPattern.Carrier.{0} P, S)} {f f' : S ≃ₜ S} {ρ ρ' : MulAut (FreeGroup (Fin n))}

/-- The identity acts by the trivial automorphism. -/
theorem isInducedAlong_one (e : C(GluingPattern.Carrier.{0} P, S)) :
    IsInducedAlong e (1 : S ≃ₜ S) 1 := by
  refine ⟨Path.refl (e (basePoint P)), fun a => ?_⟩
  rw [MulAut.one_apply]
  generalize Concat.map e rfl (graphClassHom P a) = y
  induction y using MulOpposite.rec' with | _ y =>
  apply MulOpposite.unop_injective
  show y = fundamentalGroupMulEquivOfPath (Path.refl (e (basePoint P)))
    (mapOfEq (ContinuousMap.id S) rfl y)
  rw [mapOfEq_rfl_apply]
  exact ((fundamentalGroupMulEquivOfPath_refl _).trans (map_id_apply _ _)).symm

/-- The actions on the fundamental group compose in the order of the homeomorphisms. -/
theorem IsInducedAlong.mul (h : IsInducedAlong e f ρ) (h' : IsInducedAlong e f' ρ') :
    IsInducedAlong e (f'.trans f) (ρ * ρ') := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨γ', hγ'⟩ := h'
  refine ⟨(γ'.map f.continuous).trans γ, fun a => ?_⟩
  rw [MulAut.mul_apply, hγ, hγ']
  generalize Concat.map e rfl (graphClassHom P a) = y
  induction y using MulOpposite.rec' with | _ y =>
  induction y using Path.Homotopic.Quotient.ind with | mk l => ?_
  have hmap : ∀ (φ : C(S, S)) {x : S} (q : Path x x),
      Concat.map φ rfl (Concat.mk q) = Concat.mk (q.map φ.continuous) := fun φ x q => by
    apply MulOpposite.unop_injective
    exact FundamentalGroup.mapOfEq_apply φ rfl _
  have hbc : ∀ {x z : S} (q : Path x z) (p : Path x x),
      Concat.basepointChange q (Concat.mk p) = Concat.mk (q.symm.trans (p.trans q)) := fun q p => by
    apply MulOpposite.unop_injective
    rfl
  change Concat.basepointChange γ (Concat.map (f : C(S, S)) rfl (Concat.basepointChange γ'
      (Concat.map (f' : C(S, S)) rfl (Concat.mk l)))) =
    Concat.basepointChange ((γ'.map f.continuous).trans γ)
      (Concat.map ((f'.trans f : S ≃ₜ S) : C(S, S)) rfl (Concat.mk l))
  rw [hmap, hbc, hmap, hbc, hmap]
  refine Eq.trans ?_ (hbc _ _).symm
  refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rfl

/-- The inverse homeomorphism acts by the inverse automorphism. -/
theorem IsInducedAlong.inv (h : IsInducedAlong e f ρ) : IsInducedAlong e f.symm ρ⁻¹ := by
  obtain ⟨γ, hγ⟩ := h
  have hf : ∀ x, f.symm (f x) = x := f.symm_apply_apply
  refine ⟨((γ.map f.symm.continuous).cast (hf _).symm rfl).symm, fun a => ?_⟩
  have h := hγ (ρ⁻¹ a)
  rw [MulAut.apply_inv_self] at h
  rw [h]
  generalize Concat.map e rfl (graphClassHom P (ρ⁻¹ a)) = y
  induction y using MulOpposite.rec' with | _ y =>
  induction y using Path.Homotopic.Quotient.ind with | mk l => ?_
  have hmap : ∀ (φ : C(S, S)) {x : S} (q : Path x x),
      Concat.map φ rfl (Concat.mk q) = Concat.mk (q.map φ.continuous) := fun φ x q => by
    apply MulOpposite.unop_injective
    exact FundamentalGroup.mapOfEq_apply φ rfl _
  have hbc : ∀ {x z : S} (q : Path x z) (p : Path x x),
      Concat.basepointChange q (Concat.mk p) = Concat.mk (q.symm.trans (p.trans q)) := fun q p => by
    apply MulOpposite.unop_injective
    rfl
  change Concat.mk l = Concat.basepointChange _ (Concat.map (f.symm : C(S, S)) rfl
    (Concat.basepointChange γ (Concat.map (f : C(S, S)) rfl (Concat.mk l))))
  have key : ∀ {x x' z : S} (h : x' = x) (l : Path x x) (q : Path x' x') (_ : q = l.cast h h)
      (d : Path x' z), Concat.mk l = Concat.mk ((d.cast h.symm rfl).symm.symm.trans
        ((d.symm.trans (q.trans d)).trans (d.cast h.symm rfl).symm)) := by
    rintro x _ z rfl l _ rfl d
    refine congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath ?_)
    simp only [Path.cast_rfl_rfl, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl,
      ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
  rw [hmap, hbc, hmap, hbc, Path.map_trans, Path.map_trans, ← Path.map_symm]
  exact key (hf _) l _ (Path.ext (funext fun t => hf (l t))) _

/-- Homotopic homeomorphisms act alike. -/
theorem IsInducedAlong.of_homotopy (H : (f : C(S, S)).Homotopy (f' : C(S, S)))
    (h : IsInducedAlong e f' ρ) : IsInducedAlong e f ρ := by
  obtain ⟨γ, hγ⟩ := h
  refine ⟨(H.evalAt (e (basePoint P))).trans γ, fun a => ?_⟩
  rw [hγ]
  generalize Concat.map e rfl (graphClassHom P a) = y
  induction y using MulOpposite.rec' with | _ y =>
  induction y using Path.Homotopic.Quotient.ind with | mk l => ?_
  have h1 := map_eq_mulEquivOfPath_evalAt H _ (fromPath (Path.Homotopic.Quotient.mk l))
  apply MulOpposite.unop_injective
  show fundamentalGroupMulEquivOfPath γ (mapOfEq (f' : C(S, S)) rfl _) =
    fundamentalGroupMulEquivOfPath _ (mapOfEq (f : C(S, S)) rfl _)
  rw [mapOfEq_rfl_apply, mapOfEq_rfl_apply, fundamentalGroupMulEquivOfPath_trans]
  exact congrArg _ h1

end Along

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S}

/-- **On a closed surface every plaquette of a fat graph is filled**, that of the cilium too. -/
theorem isCiliumFilled_of_compact [CompactSpace S] {n : ℕ} {P : GluingPattern n}
    (e : FatGraph P o) : IsCiliumFilled e := by
  intro x _ hx
  have hc : IsCompact (range e.toMap)ᶜ :=
    e.isFatGraphEmbedding.1.isOpen_range.isClosed_compl.isCompact
  rw [connectedComponentIn_eq_image hx]
  have : CompactSpace ↥(range e.toMap)ᶜ := isCompact_iff_compactSpace.1 hc
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

/-- Without marked points the lifts of a diffeomorphism for a fat graph are those along its map. -/
theorem isLift_zero_iff [CompactSpace S] {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (e : FatGraph (standardPattern g) o) (f : Surface.diffeoGroup o (∅ : Set S))
    (ρ : MulAut (FreeGroup (Fin (2 * g)))) :
    IsLift g 0 e f ρ ↔ IsLiftAlong g e.toMap (f : S ≃ₜ S) ρ :=
  ⟨fun h => ⟨h.2.2.1.1, h.2.2.2⟩,
    fun h => ⟨hS, isCiliumFilled_of_compact e, ⟨h.1, 1, fun j => j.elim0⟩, h.2⟩⟩

variable {g m : ℕ} {e : FatGraph (_root_.AGS.graphPattern g m) o}
  {f f' : Surface.diffeoGroup o (∅ : Set S)} {ρ ρ' : MulAut (FreeGroup (Fin (2 * g + m)))}

/-- **Lifts compose** in the order of the diffeomorphisms. -/
theorem IsLift.mul (h : IsLift g m e f ρ) (h' : IsLift g m e f' ρ') :
    IsLift g m e (f * f') (ρ * ρ') :=
  ⟨h.1, h.2.1, mul_mem h.2.2.1 h'.2.2.1, h.2.2.2.mul h'.2.2.2⟩

/-- The inverse of a lift lifts the inverse. -/
theorem IsLift.inv (h : IsLift g m e f ρ) : IsLift g m e f⁻¹ ρ⁻¹ :=
  ⟨h.1, h.2.1, inv_mem h.2.2.1, h.2.2.2.inv⟩

/-- **Lifts depend on the mapping class alone.** -/
theorem isLift_iff_of_mk_eq
    (h : (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) = QuotientGroup.mk f') :
    IsLift g m e f ρ ↔ IsLift g m e f' ρ := by
  obtain ⟨H⟩ := (Surface.Mod.mk_eq_mk_iff.1 h).homotopic
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h.of_homotopy H.symm, fun h => h.of_homotopy H⟩

end DefectTQFT.AGS
