/-
A wound system in general position for the complex structure of a placed surface.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.DiffeotopyOrientation
import Canon.Lemmas.FurtherTheory.CircleFamilies
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.CirclePosition
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.AmbientDiffeotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceRelations.Proofs.Pairs

/-!
# Wound systems in general position

The surface of a stage has a complex structure.  The upper system of an admitted pair is isotopic,
off a witness, to a system that is wound round both systems, and an isotopy that keeps the lower
circles moves its crossings with them into general position, so that only constant spheres go
through the generators of the new pair.  This pair is strongly admissible, and makes an admissible
triple with the old upper system.  All this is done inside given classes of circles.

## Main definitions

* `FurtherProofs.FloerNaturality.HasGeneralPosition A p q`: crossings are moved inside the class.

## Main results

* `FurtherProofs.FloerNaturality.exists_woundPair`: the system.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.MOV FurtherTheory.FloerNaturality
open HeegaardFloer.CurveFamily
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {A : Stage X.toClosed}
  {p q : Set (Set (Set X.carrier))} {a b : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- The crossings of a system with circles in the class `p` with one with circles in the class `q`
are moved into general position by isotopies that keep the circles of the first system and the
class of the second one. -/
def HasGeneralPosition (A : Stage X.toClosed) (p q : Set (Set (Set X.carrier))) : Prop :=
  ∀ ⦃a b : Fin A.diagram.d → Circle → A.diagram.Surface⦄, IsSystem (range A.diagram.w) a →
    IsSystem (range A.diagram.w) b → curves A a ∈ p → curves A b ∈ q →
    (Manifold3.circleSet a ∩ Manifold3.circleSet b).Finite →
    ∀ ⦃O : Set A.diagram.Surface⦄, IsOpen O →
      Manifold3.circleSet a ∩ Manifold3.circleSet b ⊆ O →
      ∃ ψ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface, IsIsotopyOn O ∅ ψ ∧
        (∀ t i, ψ t '' range (a i) = range (a i)) ∧ curves A (fun i => ψ 1 ∘ b i) ∈ q ∧
        ∀ c : Fin A.diagram.d → A.diagram.Surface, Injective c →
          (∀ k, c k ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b) →
            Diag.IsInGeneralPosition (ψ 1 ∘ c)

/-- A system wound round the circles of a vertex off a witness, in general position. -/
theorem exists_woundPair (hqp : HasWoundSystems A f s q p) (hgen : HasGeneralPosition A p q)
    (hw : A.map '' range A.diagram.w = {X.basepoint}) {g : A.IsSystemPair a b} (ha : curves A a ∈ p)
    (hb : curves A b ∈ q) (hadm : g.stage.IsAdmissibleFor X.orientation f s) :
    ∃ (c : Fin A.diagram.d → Circle → A.diagram.Surface) (g' : A.IsSystemPair a c),
      curves A c ∈ q ∧ g'.stage.IsStronglyAdmissibleFor X.orientation s ∧ Crosses b c ∧
      (∀ i j l, range (a i) ∩ range (b j) ∩ range (c l) = ∅) ∧ A.AreEquivalent b c ∧
      A.IsAdmissibleTriple f a b c (A.pairing s a b) (A.pairing s a c) ∧
      ∀ u v : ℂ → SymmetricProductSpace A.diagram.Surface A.diagram.d,
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin A.diagram.d → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin A.diagram.d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ torus (range ∘ a) ∩ torus (range ∘ c) → ∀ z, u z = u 0 := by
  have hside : IsSide A.side := hadm.1
  obtain ⟨Q, hQ, hQd, hwit⟩ := g.exists_witness hw hadm
  rw [disjoint_union_right] at hQd
  have hfam := fun {S : Set A.diagram.Surface} {c : Fin A.diagram.d → Circle → A.diagram.Surface}
    (h : IsSystem S c) => Stage.isCurveFamily_of_isSystem (A := A) h
  have hb' : IsSystem (range A.diagram.w ∪ Q) b :=
    ⟨g.upper.isSmoothEmbedding, g.upper.disjoint, fun i => disjoint_union_right.2
      ⟨g.upper.disjoint_avoid i, (hQd.2.mono_right (subset_iUnion_of_subset i subset_rfl)).symm⟩,
      g.upper.isPreconnected_compl⟩
  obtain ⟨β, hβq, hβ, hiso, hP, hβw⟩ := hqp ((finite_range A.diagram.w).union hQ)
    subset_union_left hb' hb (α := ![a, b]) (fun k => by
      fin_cases k
      exacts [⟨g.lower, .inr ha⟩, ⟨g.upper, .inl hb⟩])
    (P := Manifold3.circleSet a ∩ Manifold3.circleSet b)
    (finite_curves_inter (hfam g.lower) (hfam g.upper) g.crosses)
  have hi₀ : (a ∈ range ![a, b]) := ⟨0, rfl⟩
  have hi₁ : (b ∈ range ![a, b]) := ⟨1, rfl⟩
  have hcl : ∀ {S : Set A.diagram.Surface} {c : Fin A.diagram.d → Circle → A.diagram.Surface},
      IsSystem S c → IsClosed (Manifold3.circleSet c) := fun h => isClosed_iUnion_of_finite
    fun i => (isCompact_range (h.isSmoothEmbedding i).isEmbedding.continuous).isClosed
  have hfin : (Manifold3.circleSet a ∩ Manifold3.circleSet β).Finite :=
    finite_curves_inter (hfam g.lower) (hfam hβ) (hβw.crosses _ hi₀)
  -- the crossings with the lower circles are moved into general position
  have hS : Surface.IsOfType A.diagram.Surface A.diagram.d 0 0 := by
    have h := A.diagram.isOfType
    have e := A.d_eq_genus_add_one_sub_one
    rwa [show A.diagram.genus = A.diagram.d by omega] at h
  obtain ⟨ψ, hψ, hψa, hcq, hgp⟩ := hgen g.lower (hβ.mono subset_union_left) ha hβq hfin
    (O := (Manifold3.circleSet b ∪ (range A.diagram.w ∪ Q))ᶜ)
    ((hcl g.upper).union ((finite_range _).union hQ).isClosed).isOpen_compl
    fun x hx hx' => hx'.elim (fun h => disjoint_left.1 hP ⟨hx.1, h⟩ hx.2) fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hx.2
      exact disjoint_left.1 (hβ.disjoint_avoid i) hi h
  have hfix : ∀ t, ∀ x ∈ Manifold3.circleSet b ∪ (range A.diagram.w ∪ Q), ψ t x = x :=
    fun t x hx => hψ.eq_of_notMem t x fun h => h hx
  have hup : ∀ i, ψ 1 ∘ b i = b i := fun i => funext fun u =>
    hfix 1 _ (.inl (mem_iUnion.2 ⟨i, mem_range_self u⟩))
  have him : ∀ T ⊆ range A.diagram.w ∪ Q, ψ 1 '' T = T := fun T hT =>
    (image_congr fun x hx => hfix 1 x (.inr (hT hx))).trans (image_id' T)
  have hc : IsSystem (range A.diagram.w ∪ Q) fun i => ψ 1 ∘ β i := by
    have h := hβ.map (ψ 1)
    rwa [him _ subset_rfl] at h
  have hciso : IsSmoothCircleIsotopy (range A.diagram.w ∪ Q) b fun i => ψ 1 ∘ β i :=
    isSmoothCircleIsotopy_trans hiso (FurtherTheory.isSmoothCircleIsotopy_of_diffeotopy
      hβ.isSmoothEmbedding hβ.disjoint hβ.disjoint_avoid ψ hψ.contMDiff hψ.apply_zero
      fun t x hx => hfix t x (.inr hx))
  have hsm := fun {T : Set A.diagram.Surface} {c : Fin A.diagram.d → Circle → A.diagram.Surface}
    (h : IsSystem T c) i => (h.isSmoothEmbedding i).contMDiff
  have huc : Crosses b fun i => ψ 1 ∘ β i := by
    have h := crosses_comp (ψ 1) (hsm g.upper) (hsm hβ) (hβw.crosses _ hi₁)
    rwa [funext hup] at h
  have hlc : Crosses a fun i => ψ 1 ∘ β i := by
    have h := crosses_comp (ψ 1) (hsm g.lower) (hsm hβ) (hβw.crosses _ hi₀)
    have hl := g.lower.map (ψ 1)
    exact crosses_symm (FurtherTheory.crosses_of_range_eq hc.isSmoothEmbedding hc.disjoint
      hl.isSmoothEmbedding hl.disjoint g.lower.isSmoothEmbedding g.lower.disjoint (crosses_symm h)
      (congrArg range (funext fun i => ((range_comp _ _).trans (hψa 1 i)).symm)))
  have hadm' : Manifold3.IsAdmissibleDiagram univ b (fun i => ψ 1 ∘ β i) (range A.diagram.w) := by
    have h := (Manifold3.isAdmissibleDiagram_image_iff (ψ 1).toHomeomorph.isEmbedding).2
      (hβw.admissible _ hi₁).1
    rw [image_univ, (ψ 1).toHomeomorph.surjective.range_eq] at h
    simpa only [Diffeomorph.coe_toHomeomorph, hup, him _ subset_union_left] using h
  have g₁ : A.IsSystemPair a β := ⟨rfl, g.lower, hβ.mono subset_union_left, hβw.crosses _ hi₀,
    g.lower_bounds, g.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) hiso⟩
  have g' : A.IsSystemPair a fun i => ψ 1 ∘ β i := ⟨rfl, g.lower, hc.mono subset_union_left, hlc,
    g.lower_bounds, g.upper_bounds.of_isotopy (fun x _ => (A.map_mem x).2) hciso⟩
  obtain ⟨F, hF, hF0, hFside, hFmap⟩ := FloerTheory.exists_ambientDiffeotopy hside hψ.contMDiff
    (fun p => Manifold.contMDiffAt_symm_family hψ.contMDiff BoundarylessManifold.isInteriorPoint)
    hψ.apply_zero
  have hcar : Stage.IsCarried g₁.stage g'.stage := ⟨F 1, ψ 1,
    _root_.Manifold.IsSmoothlyIsotopicRefl.of_family hF hF0 (φ := F 1) fun _ => rfl,
    ⟨FarFloer.Signs.isOrientationPreservingOn_of_diffeotopy ψ hψ.contMDiff hψ.apply_zero 1,
      congrArg range (funext fun i => (range_comp _ _).trans (hψa 1 i)), rfl,
      him _ subset_union_left⟩, hFside 1, funext fun x => (hFmap 1 x).symm⟩
  refine ⟨_, g', hcq, hcar.isStronglyAdmissibleFor
    ⟨hside, (hβw.admissible a hi₀).1, fun m => (hβw.strong a hi₀ m).1⟩, huc, fun i j l => ?_,
    .of_isotopy subset_union_left hciso,
    hwit _ (hc.mono subset_union_left) hlc huc hciso hadm', ?_⟩
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨hxa, hxb⟩, u, rfl⟩
    have h : ψ 1 (β l u) = β l u := (ψ 1).injective (hfix 1 _ (.inl (mem_iUnion.2 ⟨j, hxb⟩)))
    rw [comp_apply, h] at hxa hxb
    exact disjoint_left.1 hP ⟨mem_iUnion.2 ⟨i, hxa⟩, mem_iUnion.2 ⟨j, hxb⟩⟩
      (mem_iUnion.2 ⟨l, mem_range_self u⟩)
  · refine Diag.forall_eq_apply_zero_of_mem_torus_inter g.lower.disjoint
      (Q := ψ 1 '' (Manifold3.circleSet a ∩ Manifold3.circleSet β)) (fun i j x hx => ?_)
      fun p hp hpQ u v hu hv huv h0 => ?_
    · obtain ⟨y, hy, hyx⟩ := (hψa 1 i).ge hx.1
      obtain ⟨t, ht⟩ := hx.2
      have hyt : y = β j t := (ψ 1).injective (hyx.trans ht.symm)
      exact ⟨y, ⟨mem_iUnion.2 ⟨i, hy⟩, mem_iUnion.2 ⟨j, hyt ▸ mem_range_self t⟩⟩, hyx⟩
    · have h := hgp ((ψ 1).symm ∘ p) ((ψ 1).symm.injective.comp hp) fun k => by
        obtain ⟨y, hy, hyp⟩ := hpQ k
        rw [comp_apply, ← hyp, (ψ 1).symm_apply_apply]
        exact hy
      rw [show ψ 1 ∘ (ψ 1).symm ∘ p = p from funext fun k => (ψ 1).apply_symm_apply (p k)] at h
      exact h.eq_apply_zero (Diag.finrank_holomorphicOneForms_of_isOfType hS) hu hv huv h0

end FurtherProofs.FloerNaturality

end
