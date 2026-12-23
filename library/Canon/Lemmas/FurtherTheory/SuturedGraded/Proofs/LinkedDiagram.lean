/-
Lemmas only: a balanced sutured manifold has a diagram whose systems can be continued.
-/
import Canon.Bridge.Proofs.Sutured.AdmissibleDiagramExistence
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.LocatedBend
import Canon.Lemmas.FurtherTheory.SuturedGraded.SurfaceComponents

/-!
# Diagrams without single lower circles

Isotopies, diffeomorphisms and stabilisations keep the components of the manifold in which the
lower circles lie, and a diagram can be stabilised in each component that its surface meets.  So,
after some stabilisations, every lower circle of an admissible diagram shares its component of
the surface with another one.

## Main results

* `FurtherTheory.SuturedGraded.exists_stabilisation_in_component`: one more pair of circles.
* `FurtherTheory.SuturedGraded.exists_linkedDiagram`: the diagram.
-/

open Set Metric Filter Function Canon Canon.BirthModel
open scoped Manifold ContDiff Topology
open Sutured Sutured.Moves Sutured.EndFlow FarFloer.Sutured

noncomputable section

namespace FurtherTheory.SuturedGraded

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D E : BalancedDiagram γ}

/-- The lower circles of the first diagram are among those of the second, up to a motion inside
the components of the manifold. -/
def KeepsLower (D E : BalancedDiagram γ) (φ : Fin D.size → Fin E.size) : Prop :=
  Injective φ ∧ ∀ i, E.lowerInM (φ i) 1 ∈ connectedComponent (D.lowerInM i 1)

/-- Motions of the lower circles compose. -/
theorem KeepsLower.trans {F : BalancedDiagram γ} {φ : Fin D.size → Fin E.size}
    {ψ : Fin E.size → Fin F.size} (h : KeepsLower D E φ) (h' : KeepsLower E F ψ) :
    KeepsLower D F (ψ ∘ φ) :=
  ⟨h'.1.comp h.1, fun i => connectedComponent_eq (h.2 i) ▸ h'.2 (φ i)⟩

/-- Isotopies keep the lower circles in their components. -/
theorem keepsLower_of_isIsotopy (h : D.IsIsotopy E) : ∃ φ, KeepsLower D E φ ∧ Surjective φ := by
  obtain ⟨hsz, -, ⟨F, hF, hF0, hF1, -⟩, -⟩ := h
  refine ⟨Fin.cast hsz.symm, ⟨Fin.cast_injective _, fun i => ?_⟩,
    (finCongr hsz.symm).surjective⟩
  obtain ⟨u, hu⟩ := (hF0 i).superset (mem_range_self 1)
  obtain ⟨w, hw⟩ := (hF1 i).superset (mem_range_self 1)
  exact (isPreconnected_range (hF i)).subset_connectedComponent ⟨_, hu⟩ ⟨_, hw⟩

/-- Diffeomorphisms isotopic to the identity keep the lower circles in their components. -/
theorem keepsLower_of_areDiffeomorphic (h : D.AreDiffeomorphic E) :
    ∃ φ, KeepsLower D E φ ∧ Surjective φ := by
  obtain ⟨H, hH, h0, -, -, hsz, σ, τ, hc⟩ := h
  refine ⟨Fin.cast hsz.symm ∘ σ, ⟨(Fin.cast_injective _).comp σ.injective, fun i => ?_⟩,
    (finCongr hsz.symm).surjective.comp σ.surjective⟩
  have h1 : H 1 (D.lowerInM i 1) ∈ connectedComponent (D.lowerInM i 1) :=
    (isPreconnected_range (hH.continuous.comp (Continuous.prodMk_left (D.lowerInM i 1)))
      ).subset_connectedComponent ⟨0, h0 _⟩ (mem_range_self 1)
  have h2 : H 1 (D.lowerInM i 1) ∈ range (E.lowerInM (Fin.cast hsz.symm (σ i))) :=
    (hc i).1.subset (mem_image_of_mem _ (mem_range_self 1))
  rw [connectedComponent_eq h1]
  exact (isPreconnected_range (E.contMDiff.continuous.comp
    (E.isCurveFamily_lower.continuous _))).subset_connectedComponent h2 (mem_range_self 1)

/-- A stabilisation adds one lower circle. -/
theorem keepsLower_of_isStabilisation (h : D.IsStabilisation E) : ∃ φ, KeepsLower D E φ ∧
    (∀ i, range (E.lowerInM (φ i)) = range (D.lowerInM i)) ∧
      ∃ ν, ν ∉ range φ ∧ ∀ j, j = ν ∨ j ∈ range φ := by
  obtain ⟨hsz, B, -, -, a, e, hold, -⟩ := h
  refine ⟨fun i => Fin.cast hsz.symm (a i.castSucc), ⟨fun i j hij => ?_, fun i => ?_⟩,
    fun i => (hold i).2.2.1, Fin.cast hsz.symm (a (Fin.last _)), ?_, fun j => ?_⟩
  · exact Fin.castSucc_injective _ (a.injective (Fin.cast_injective _ hij))
  · exact (isPreconnected_range (D.contMDiff.continuous.comp
      (D.isCurveFamily_lower.continuous i))).subset_connectedComponent (mem_range_self 1)
        ((hold i).2.2.1.subset (mem_range_self 1))
  · rintro ⟨i, hi⟩
    exact (Fin.castSucc_lt_last i).ne (a.injective (Fin.cast_injective _ hi))
  · obtain ⟨k, hk⟩ := a.surjective (Fin.cast hsz j)
    have hj : j = Fin.cast hsz.symm (a k) := by rw [hk]; rfl
    rcases k.eq_castSucc_or_eq_last with ⟨i, rfl⟩ | rfl
    · exact Or.inr ⟨i, hj.symm⟩
    · exact Or.inl hj

/-- **One more lower circle in the component of a circle.** -/
theorem exists_stabilisation_in_component (hD : D.IsAdmissible) (k : Fin D.size) :
    ∃ (E : BalancedDiagram γ) (φ : Fin D.size → Fin E.size) (ν : Fin E.size), E.IsAdmissible ∧
      KeepsLower D E φ ∧ ν ∉ range φ ∧ (∀ j, j = ν ∨ j ∈ range φ) ∧
        E.lowerInM ν 1 ∈ connectedComponent (D.lowerInM k 1) := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel M
  obtain ⟨v₀, hB⟩ := D.isGradientLike.exists_isBoundaryPair D.tori_eq_empty hι
  obtain ⟨f₀, -, hU⟩ := D.isGradientLike.exists_isRelSplittingSet hB EventuallyEq.rfl
  set Z := connectedComponent (D.lowerInM k 1)
  obtain ⟨x, hx, hxk⟩ := (range_inclusion_eq_image_frontier hι D).subset
    (mem_range_self (D.lower k 1))
  obtain ⟨V, hV, hVZ⟩ := exists_isBend_inside hU.isLocallyFlat hx
    (isOpen_connectedComponent.preimage hι.isOpenEmbedding.continuous)
    (show ι x ∈ Z from hxk ▸ mem_connectedComponent)
  obtain ⟨E₁, D₁, Φ, a, -, hiso, hD₁, hdiff, hrange, hready, -, hroom⟩ :=
    exists_isBendReady_outer hι D hD hV
  obtain ⟨E, hstab, -, -, -, -, ⟨y, hy, hyc⟩, hnot⟩ := exists_bentStabilisation hready
  have hcentre : Φ.symm 0 ∈ Z := centre_mem_of_isBendReady hι hready hrange
    (fun y => (hroom y).1) isClopen_connectedComponent fun y hy => hVZ y hy
  obtain ⟨φ₁, h₁, hs₁⟩ := keepsLower_of_isIsotopy hiso
  obtain ⟨φ₂, h₂, hs₂⟩ := keepsLower_of_areDiffeomorphic hdiff
  obtain ⟨φ₃, h₃, hsame, ν, hν, hall⟩ := keepsLower_of_isStabilisation hstab
  refine ⟨E, φ₃ ∘ φ₂ ∘ φ₁, ν, hstab.isAdmissible hD₁, (h₁.trans h₂).trans h₃,
    fun ⟨i, hi⟩ => hν ⟨_, hi⟩, fun j => ?_, ?_⟩
  · refine (hall j).imp_right ?_
    rintro ⟨i, rfl⟩
    obtain ⟨i', rfl⟩ := (hs₂.comp hs₁) i
    exact ⟨i', rfl⟩
  · obtain ⟨j, u, rfl⟩ := mem_iUnion.1 hy.1
    have hj : j = ν := (hall j).resolve_right fun ⟨i, hi⟩ =>
      (hnot i).1 (hsame i ▸ hi ▸ ⟨u, hyc⟩)
    subst hj
    rw [show Z = connectedComponent (Φ.symm 0) from connectedComponent_eq hcentre]
    exact (isPreconnected_range (E.contMDiff.continuous.comp
      (E.isCurveFamily_lower.continuous j))).subset_connectedComponent ⟨u, hyc⟩ (mem_range_self 1)

/-- **Every lower circle shares its component.**  From each admissible diagram stabilisations lead
to one in which every lower circle shares its component of the surface with another. -/
theorem exists_linkedDiagram (hD : D.IsAdmissible) : ∃ E : BalancedDiagram γ, E.IsAdmissible ∧
    ∀ k, ∃ l, l ≠ k ∧ E.lower l 1 ∈ connectedComponent (E.lower k 1) := by
  let single : ∀ E : BalancedDiagram γ, Set (Fin E.size) := fun E =>
    {k | ∀ l, l ≠ k → E.lowerInM l 1 ∉ connectedComponent (E.lowerInM k 1)}
  induction h : (single D).ncard using Nat.strong_induction_on generalizing D with
  | _ n ih =>
    rcases (single D).eq_empty_or_nonempty with h0 | ⟨k, hk⟩
    · refine ⟨D, hD, fun k => ?_⟩
      have hk : k ∉ single D := h0 ▸ notMem_empty k
      simp only [single, mem_ofPred_eq, not_forall, not_not] at hk
      obtain ⟨l, hl, hlk⟩ := hk
      exact ⟨l, hl, mem_connectedComponent_of_inclusion D hlk⟩
    · obtain ⟨E, φ, ν, hE, ⟨hφ, hc⟩, hν, hall, hνk⟩ := exists_stabilisation_in_component hD k
      refine ih _ ?_ hE rfl
      have hne : ∀ i, φ i ≠ ν := fun i hi => hν ⟨i, hi⟩
      have hsub : single E ⊆ φ '' (single D \ {k}) := by
        intro j hj
        rcases hall j with rfl | ⟨i, rfl⟩
        · exact absurd (connectedComponent_eq hνk ▸ hc k) (hj (φ k) (hne k))
        · refine ⟨i, ⟨fun l hl hli => hj (φ l) (hφ.ne hl) ?_, ?_⟩, rfl⟩
          · rw [← connectedComponent_eq (hc i), connectedComponent_eq hli]
            exact hc l
          · rintro rfl
            exact hj ν (hne i).symm (connectedComponent_eq (hc i) ▸ hνk)
      calc (single E).ncard ≤ (φ '' (single D \ {k})).ncard := ncard_le_ncard hsub (toFinite _)
        _ ≤ (single D \ {k}).ncard := ncard_image_le (toFinite _)
        _ < n := h ▸ ncard_sdiff_singleton_lt_of_mem hk (toFinite _)

end FurtherTheory.SuturedGraded

end
