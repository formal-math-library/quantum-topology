/-
The groups of chosen generators pass to all admissible diagrams.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Diffeomorphism
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Moves
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.Split
import Canon.Lemmas.FloerTheory.SuturedRefined.NoCrossings
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.BendInduction
import Canon.Lemmas.FloerTheory.SuturedRefined.Stabilisation.Proofs.SplitBend

/-!
# The group of chosen generators on every diagram

Isotopies, handleslides and diffeomorphisms carry the groups of the generators with structures in
a given set, and every bend is, after an isotopy and a diffeomorphism, a split stabilisation that
keeps the classes of crossings.  So every admissible diagram of a balanced manifold has a core, and
a group of one admissible diagram is one of all of them.

## Main results

* `FurtherTheory.SuturedGraded.hasCoreIn`: cores exist.
* `FurtherTheory.SuturedGraded.HasGroupIn.transfer`: the group on every diagram.
-/

open scoped Manifold ContDiff
open Set Sutured Sutured.Moves Sutured.EndFlow HeegaardFloer SymmetricProductSpace FarFloer
open FarFloer.Sutured
open Manifold3 (circleSet)

noncomputable section

namespace FurtherTheory.SuturedGraded

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {O : Set γ.Spinc} {D D' : BalancedDiagram γ} {G : Type} [AddCommGroup G]

/-- Without circles a class of no crossings that is kept keeps the group. -/
theorem hasGroupIn_iff_of_class_empty (h : D.size = 0) (h' : D'.size = 0)
    (hclass : ∀ {s : γ.Spinc}, D.HasClassAt ∅ s → D'.HasClassAt ∅ s) :
    HasGroupIn O G D ↔ HasGroupIn O G D' := by
  refine hasGroupIn_iff_of_size_eq_zero h h' fun x y => ?_
  obtain ⟨s, hs, -⟩ := D.existsUnique_isGeneratorSpinc x
  obtain ⟨y', -, -, -, hy'⟩ := hclass (hasClassAt_empty h hs)
  obtain ⟨y₀, hy₀, -⟩ := existsUnique_generator_of_size_eq_zero h'
  obtain rfl : y' = y := (hy₀ y').trans (hy₀ y).symm
  exact mem_generatorsIn_congr hs hy'

/-- Adding the crossing keeps whether a generator is chosen when it keeps the classes. -/
theorem keepsInAcrossSplit_of_classes {e : D.Surface → D'.Surface} {c : D'.Surface}
    (hclass : ∀ (p : Fin D.size → D.Surface) (s : γ.Spinc),
      D.HasClassAt (range (D.inclusion ∘ p)) s →
        D'.HasClassAt (insert (D'.inclusion c) (range (D'.inclusion ∘ e ∘ p))) s) :
    KeepsInAcrossSplit O D D' e c := by
  intro x y hxy
  obtain ⟨s, hs, -⟩ := D.existsUnique_isGeneratorSpinc x
  obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (x : D.SymProduct)
  obtain ⟨y', q', hq', hr, hy'⟩ := hclass p s ⟨x, p, hp, rfl, hs⟩
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective (y : D'.SymProduct)
  obtain ⟨-, -, -, -, hinj⟩ := D'.exists_perm_mem_circles hq
  obtain ⟨-, -, -, -, hinj'⟩ := D'.exists_perm_mem_circles hq'
  have hrq : range q = insert c (range (e ∘ p)) := by
    refine Set.ext fun r => ?_
    rw [show r ∈ range q ↔ r ∈ points (y : D'.SymProduct) from
      hq ▸ (mem_points_mk).symm, hxy, ← hp, Multiset.mem_cons, Multiset.mem_map]
    simp [mem_points_mk]
  have hrq' : range q' = insert c (range (e ∘ p)) := by
    refine D'.isEmbedding.injective.image_injective ?_
    rw [← range_comp, hr, image_insert_eq, ← range_comp]
  obtain rfl : y' = y := Subtype.ext <| hq'.symm.trans <|
    (SmallIsotopy.mk_eq_mk_of_range_eq hinj' hinj (hrq'.trans hrq.symm)).trans hq
  exact mem_generatorsIn_congr hs hy'

/-- Diffeomorphic diagrams without circles give no crossings one class. -/
theorem hasClassAt_empty_of_areDiffeomorphic (hγ : γ.IsBalanced) (h : D.AreDiffeomorphic D')
    {s : γ.Spinc} (hs : D.HasClassAt ∅ s) : D'.HasClassAt ∅ s := by
  obtain ⟨H, hH, h0, hkeep, hS, h, σ, τ, hc⟩ := h
  simpa using hasClassAt_image (fun E E' he P s hs => hasClassAt_of_sameCurves hγ he hs) H hH h0
    (fun t => (hkeep t).2.2) hS h σ τ hc hs

section Balanced

variable (hγ : γ.IsBalanced)

include hγ

/-- **Cores exist**: the cappings around the core of a split stabilisation that a bend makes are
carried to the diagram. -/
theorem hasCoreIn (hD : D.IsAdmissible) : HasCoreIn O D := by
  intro hne hs
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel M
  obtain ⟨V, hV⟩ := exists_isBend_lowerSide hι D
  obtain ⟨E, D₁, D₂, D₂', e, W, σ, τ, c, hE, hiso, hdiff, hD₁, -, -, -, hD₂', hsplit, hW, hclass⟩ :=
    exists_split_of_bend hι D hD (fun _ _ he _ _ hs => hasClassAt_of_sameCurves hγ he hs) hV
  have hsE : 0 < E.size := hiso.1.symm ▸ hs
  obtain ⟨H, -, -, -, -, hsz, -⟩ := id hdiff
  have hs₁ : 0 < D₁.size := hsz.symm ▸ hsE
  have : Nonempty E.Surface := ⟨E.lower ⟨0, hsE⟩ 1⟩
  have : Nonempty D₁.Surface := ⟨D₁.lower ⟨0, hs₁⟩ 1⟩
  have : Nonempty D₂'.Surface := ⟨c⟩
  exact (HasCoreIn.of_carries hs₁
    (hasCoreIn_of_isSplitStabilisation hsplit hW (keepsInAcrossSplit_of_classes hclass)
      hD₁ hD₂')
    (CarriesGroupsIn.trans hsE
      (carriesGroupsIn_of_areDiffeomorphic (hasClassAt_of_sameCurves hγ) O hE hD₁ hdiff).2
      (carriesGroupsIn_of_move hγ (Or.inl hiso) hD hE).2)) hs

/-- Isotopies and handleslides keep the group. -/
theorem hasGroupIn_iff_of_move (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hm : D.IsIsotopy D' ∨ D.IsHandleslide D') : HasGroupIn O G D ↔ HasGroupIn O G D' := by
  have hsz : D'.size = D.size := hm.elim Exists.fst Exists.fst
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · have hr : range D'.inclusion = range D.inclusion :=
      hm.elim (fun h => h.2.1) fun h => h.2.1
    have hempty : ∀ {A : BalancedDiagram γ}, A.size = 0 → ∀ c : Fin A.size → Circle → A.Surface,
        A.inclusion '' circleSet c = ∅ := fun {A} hA c => by
      have : IsEmpty (Fin A.size) := by rw [hA]; infer_instance
      simp [circleSet]
    exact hasGroupIn_iff_of_class_empty hs (hsz.trans hs) fun hc =>
      hasClassAt_of_sameCurves hγ ⟨hr, (hempty (hsz.trans hs) _).trans (hempty hs _).symm,
        (hempty (hsz.trans hs) _).trans (hempty hs _).symm⟩ hc
  · have : Nonempty D.Surface := ⟨D.lower ⟨0, hs⟩ 1⟩
    have : Nonempty D'.Surface := ⟨D'.lower ⟨0, hsz.symm ▸ hs⟩ 1⟩
    obtain ⟨h₁, h₂⟩ := carriesGroupsIn_of_move (O := O) hγ hm hD hD'
    exact ⟨fun hG => hG.of_carries hs (hsz.symm ▸ hs) h₁,
      fun hG => hG.of_carries (hsz.symm ▸ hs) hs h₂⟩

/-- Diffeomorphisms keep the group. -/
theorem hasGroupIn_iff_of_areDiffeomorphic (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hd : D.AreDiffeomorphic D') : HasGroupIn O G D ↔ HasGroupIn O G D' := by
  obtain ⟨H, -, -, -, -, hsz, -⟩ := id hd
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · exact hasGroupIn_iff_of_class_empty hs (hsz.trans hs)
      (hasClassAt_empty_of_areDiffeomorphic hγ hd)
  · have : Nonempty D.Surface := ⟨D.lower ⟨0, hs⟩ 1⟩
    have : Nonempty D'.Surface := ⟨D'.lower ⟨0, hsz.symm ▸ hs⟩ 1⟩
    obtain ⟨h₁, h₂⟩ :=
      carriesGroupsIn_of_areDiffeomorphic (hasClassAt_of_sameCurves hγ) O hD hD' hd
    exact ⟨fun hG => hG.of_carries hs (hsz.symm ▸ hs) h₁,
      fun hG => hG.of_carries (hsz.symm ▸ hs) hs h₂⟩

/-- **The group on every diagram.** -/
theorem HasGroupIn.transfer (hD : D.IsAdmissible) (hG : HasGroupIn O G D)
    (hD' : D'.IsAdmissible) : HasGroupIn O G D' := by
  refine holds_of_bends (fun A B hA hB => hasGroupIn_iff_of_move hγ hA hB)
    (fun A B hA hB => hasGroupIn_iff_of_areDiffeomorphic hγ hA hB) ?_ hD hG hD'
  intro P _ _ _ _ ι hι X hX V hV
  obtain ⟨E, D₁, D₂, D₂', e, W, σ, τ, c, hE, hiso, hdiff, hD₁, hD₂, hlow, hdiff₂, hD₂', hsplit, hW,
    hclass⟩ :=
      exists_split_of_bend hι X hX (fun _ _ he _ _ hs => hasClassAt_of_sameCurves hγ he hs) hV
  refine ⟨D₂, hD₂, ?_, hlow⟩
  refine ((hasGroupIn_iff_of_move hγ hX hE (Or.inl hiso)).trans
    (hasGroupIn_iff_of_areDiffeomorphic hγ hE hD₁ hdiff)).trans
    (Iff.trans ?_ (hasGroupIn_iff_of_areDiffeomorphic hγ hD₂ hD₂' hdiff₂).symm)
  have hkeep := keepsInAcrossSplit_of_classes (O := O) hclass
  rcases Nat.eq_zero_or_pos D₁.size with hs | hs
  · exact hasGroupIn_iff_of_split_size_eq_zero hsplit hW hkeep hD₂' hs
  · have hs' : 0 < D₂'.size := (σ none).pos
    have : Nonempty D₁.Surface := ⟨D₁.lower ⟨0, hs⟩ 1⟩
    have : Nonempty D₂'.Surface := ⟨c⟩
    refine ⟨fun hX => hX.of_core hs hs' (hasCoreIn hγ hD₂') fun hK _ hK₁ => ?_,
      fun hY => hY.of_core hs' hs (hasCoreIn hγ hD₁) fun hK _ hK₁ => ?_⟩
    · obtain ⟨C, C₁, -, hC⟩ :=
        exists_cappedIn_split_partners hsplit hW hkeep hD₁ hD₂' hs hs' hK hK₁
      exact ⟨C, C₁, hC⟩
    · obtain ⟨C, C₁, hC, -⟩ :=
        exists_cappedIn_split_partners hsplit hW hkeep hD₁ hD₂' hs hs' hK₁ hK
      exact ⟨C₁, C, hC⟩

end Balanced

end FurtherTheory.SuturedGraded

end
