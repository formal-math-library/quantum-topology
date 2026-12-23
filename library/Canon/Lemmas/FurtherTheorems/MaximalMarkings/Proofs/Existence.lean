/-
Every e-surface has a maximal marking.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.Existence
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Componentwise
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.Pants
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Proofs.SurfaceType
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.TorusChart
import Canon.Surface.GraphMarking.Witnesses.WithoutCuts

/-!
# Existence of maximal markings

A connected surface of negative Euler characteristic is cut into pairs of pants, a sphere with at
most two holes needs no cut, and a torus one.  So every e-surface has a maximal marking.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_isMaximal`
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory TopologicalSpace
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A marking without cuts of a surface with at most three boundary circles is maximal. -/
theorem isMaximal_of_curves_eq_empty {X : ESurface I S} {g n : ℕ} (hS : IsOfType S g n 0)
    (hn : n ≤ 3) {M : Marking X} (hM : M.curves = ∅) : IsMaximal M := by
  rintro _ ⟨x, hx, rfl⟩
  rcases M.exists_chart x hx with ⟨R, a, G, D, φ, hG, hφ, hxφ, he, hd⟩ | ⟨h, he⟩
  · obtain ⟨ha, hdj, v, hv, -⟩ := id hG
    have h := Marking.type_eq_of_isPieceChart hS ((norm_nonneg v).trans_lt hv)
      (fun z hz => (ha z hz).2) hdj (hM ▸ hφ)
    have hU := BordismPresentation.Markings.eq_connectedComponentIn_of_mem hφ.2.2.1 hxφ
    exact .inl ⟨R, a, G, D, φ, by omega, hG, hφ, hU, hU ▸ he, hU ▸ hd⟩
  · exact .inr ⟨h, he, subset_empty_iff.1 fun A hA => he ▸ ⟨M.distinguished_subset hA.1, hA.2⟩⟩

/-- An e-surface has a maximal marking when its components do. -/
theorem exists_isMaximal_of_components {X : ESurface I S}
    (h : ∀ (K : Opens S) (hK : IsClosed (K : Set S)), IsConnected (K : Set S) →
      ∃ R : Marking (part X K hK), IsMaximal R) : ∃ M : Marking X, IsMaximal M := by
  have := X.compactSpace
  have := BordismPresentation.Markings.locallyConnectedSpace I S
  let K : ConnectedComponents S → Opens S := fun κ =>
    ⟨ConnectedComponents.mk ⁻¹' {κ},
      (isOpen_discrete _).preimage ConnectedComponents.continuous_coe⟩
  have hK : ∀ κ, IsClosed (K κ : Set S) := fun κ =>
    (isClosed_discrete {κ}).preimage ConnectedComponents.continuous_coe
  have hKc : ∀ κ, IsConnected (K κ : Set S) := fun κ => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe κ
    rw [show (K x : Set S) = connectedComponent x from connectedComponents_preimage_singleton]
    exact isConnected_connectedComponent
  choose R hR using fun κ => h (K κ) (hK κ) (hKc κ)
  let C : Set (Set S) := {c | ∃ κ, ∃ d ∈ (R κ).curves, Subtype.val '' d = c}
  let P : Set S := {p | ∃ κ, ∃ q ∈ (R κ).points, (q : S) = p}
  have heq : ∀ {κ κ'} {x : K κ} {y : K κ'}, (x : S) = y → κ = κ' := fun {κ κ' x y} e =>
    x.2.symm.trans ((congrArg ConnectedComponents.mk e).trans y.2)
  have hP : ∀ κ, (Subtype.val ⁻¹' P : Set (K κ)) = (R κ).points := fun κ => by
    ext x
    refine ⟨?_, fun hx => ⟨κ, x, hx, rfl⟩⟩
    rintro ⟨κ', q, hq, e⟩
    obtain rfl := heq e
    exact Subtype.val_injective e ▸ hq
  have hu : ∀ κ, (Subtype.val ⁻¹' ⋃₀ C : Set (K κ)) = ⋃₀ (R κ).curves := fun κ => by
    ext x
    constructor
    · rintro ⟨_, ⟨κ', d, hd, rfl⟩, y, hy, e⟩
      obtain rfl := heq e
      exact ⟨d, hd, Subtype.val_injective e ▸ hy⟩
    · exact fun ⟨d, hd, hx⟩ => ⟨_, ⟨κ, d, hd, rfl⟩, mem_image_of_mem _ hx⟩
  have hC : ∀ κ, inPart (K κ) C = (R κ).curves := fun κ => by
    ext A
    refine ⟨?_, fun hA => ⟨κ, A, hA, rfl⟩⟩
    rintro ⟨κ', d, hd, e⟩
    obtain ⟨x, hx⟩ := nonempty_of_mem (R κ') (.inl hd)
    obtain ⟨y, -, hy⟩ := e ▸ mem_image_of_mem Subtype.val hx
    obtain rfl := heq hy
    exact Subtype.val_injective.image_injective e ▸ hd
  have hcut : IsCutSystem I C P :=
    { finite := by
        refine (finite_iUnion fun κ => (R κ).finite_curves.image
          fun d => (Subtype.val '' d : Set S)).subset ?_
        rintro _ ⟨κ, d, hd, rfl⟩
        exact mem_iUnion.2 ⟨κ, mem_image_of_mem _ hd⟩
      isSimpleClosedCurve := by
        rintro _ ⟨κ, d, hd, rfl⟩
        obtain ⟨γ, hγ, rfl⟩ := (R κ).isSimpleClosedCurve d hd
        exact ⟨_, Topology.IsEmbedding.subtypeVal.comp hγ, range_comp _ _⟩
      pairwise_disjoint := by
        rintro _ ⟨κ, d, hd, rfl⟩ _ ⟨κ', d', hd', rfl⟩ hne
        refine disjoint_left.2 ?_
        rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
        obtain rfl := heq e
        exact disjoint_left.1 ((R κ').pairwise_disjoint hd hd' fun e => hne (e ▸ rfl)) hx
          (Subtype.val_injective e ▸ hy)
      disjoint_boundary := by
        rintro _ ⟨κ, d, hd, rfl⟩
        refine disjoint_left.2 ?_
        rintro _ ⟨y, hy, rfl⟩ h
        exact disjoint_left.1 ((R κ).disjoint_boundary d hd) hy
          (ModelWithCorners.boundary_open.symm.subset h)
      points_subset := by
        rintro _ ⟨κ, q, hq, rfl⟩
        exact (hu κ).symm.subset ((R κ).points_subset hq)
      existsUnique_point := by
        rintro _ ⟨κ, d, hd, rfl⟩
        obtain ⟨p, ⟨hp, hpd⟩, hpu⟩ := (R κ).existsUnique_point d hd
        refine ⟨p, ⟨⟨κ, p, hp, rfl⟩, mem_image_of_mem _ hpd⟩, ?_⟩
        rintro _ ⟨hq, y, hy, rfl⟩
        exact congrArg Subtype.val (hpu y ⟨(hP κ).subset hq, hy⟩) }
  have hstar : ∀ U, ∃ G : Set (Set S) × Set (Set S), IsCutComponent I C U →
      IsStar X C P U G.1 G.2 := fun U => by
    by_cases hU : IsCutComponent I C U
    · have hUc := BordismPresentation.Markings.isConnected_of_isCutComponent hU
      obtain ⟨x, hx⟩ := hUc.nonempty
      have hUK : U ⊆ K (.mk x) := subset_of_isPreconnected (hK _) hUc.isPreconnected ⟨x, hx, rfl⟩
      obtain ⟨V, rfl⟩ : ∃ V : Set (K (.mk x)), Subtype.val '' V = U :=
        ⟨_, image_preimage_eq_of_subset (by rwa [Subtype.range_coe])⟩
      obtain ⟨y, hy, -⟩ := hx
      exact ⟨(_, _), fun _ => (isStar_image_iff (hK _) (hu _) (hC _) (hP _) ⟨y, hy⟩).2
        (hR _ V ((isCutComponent_image_iff (hK _) (hu _)).1 hU))⟩
    · exact ⟨(∅, ∅), fun h => absurd h hU⟩
  choose G hG using hstar
  obtain ⟨M, hM, -⟩ := exists_marking hcut (fun U => (G U).1) (fun U => (G U).2) hG
  exact ⟨M, hM⟩

/-- A connected surface has a maximal marking. -/
theorem exists_isMaximal_of_isOfType (X : ESurface I S) {g n : ℕ} (hS : IsOfType S g n 0) :
    ∃ M : Marking X, IsMaximal M := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ X.finrank_eq_two
  by_cases hgn : 2 < 2 * g + n
  · obtain ⟨A, -⟩ := BordismPresentation.Markings.exists_isStandard X hS hgn
    obtain ⟨N, hN, -⟩ := exists_marking_of_seams A
    exact ⟨N, hN⟩
  · obtain rfl | ⟨rfl, rfl⟩ : g = 0 ∨ g = 1 ∧ n = 0 := by omega
    · obtain ⟨M, hM, -⟩ := Marking.exists_curves_eq_empty X hS
      exact ⟨M, isMaximal_of_curves_eq_empty hS (by omega) hM⟩
    · exact exists_isMaximal_torus X hS

/-- **Every e-surface has a maximal marking.** -/
theorem exists_isMaximal (X : ESurface I S) : ∃ M : Marking X, IsMaximal M := by
  refine exists_isMaximal_of_components fun K hK hKc => ?_
  have := isConnected_iff_connectedSpace.1 hKc
  have := (part X K hK).t2Space
  have := (part X K hK).compactSpace
  obtain ⟨g, n, hT⟩ := exists_isOfType_of_compactSpace (part X K hK).orientation X.finrank_eq_two
  exact exists_isMaximal_of_isOfType _ hT

end FurtherTheorems.MaximalMarkings
