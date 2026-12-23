/-
The outer groups of linked diagrams transfer to all diagrams.
-/
import Canon.Lemmas.FloerTheory.SuturedCappings.Proofs.Bend
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Proofs.Linked
import Canon.Lemmas.FloerTheory.SuturedRefined.NoCrossings
import Canon.Lemmas.FloerTheory.SuturedRefined.OuterCore
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.BendInduction
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.OuterGroupTransfer
import Canon.Lemmas.FloerTheory.SuturedRefined.Proofs.SmallSizes
import Canon.Lemmas.FloerTheory.SuturedRefined.SmallIsotopy.Upper
import Canon.Lemmas.FloerTheory.SuturedRefined.Split.Proofs.OuterSplit

/-!
# The transfer of outer sums

Suppose that isotopies, handleslides and diffeomorphisms carry the outer groups of cappings, that
they keep the classes of crossings, and that every bend is, after an isotopy and a
diffeomorphism, a split stabilisation that keeps the classes of crossings.  Then every admissible
diagram has a core, the outer group passes to all admissible diagrams, and the outer sum of a
system of a linked diagram is, on every admissible diagram and for all data, the outer sum of a
system with capped signs.

## Main definitions

* `FarFloer.Sutured.HasOuterMoves`: what is used of the moves.

## Main results

* `FarFloer.Sutured.HasOuterMoves.hasOuterCore`: cores exist.
* `FarFloer.Sutured.HasOuterMoves.hasCappedOuterGroup`: the group on every diagram.
* `FarFloer.Sutured.HasOuterMoves.transfer`: the transfer of outer sums.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Sutured Sutured.Moves Sutured.EndFlow HeegaardFloer SymmetricProductSpace
open Manifold3 (circleSet)

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The moves carry outer groups of cappings and keep the classes of crossings. -/
structure HasOuterMoves (S : DecomposingSurface γ) : Prop where
  /-- The classes of crossings depend on the curves only. -/
  field : ∀ {A B : BalancedDiagram γ}, A.SameCurves B → ∀ {P : Set M} {s : γ.Spinc},
    A.HasClassAt P s → B.HasClassAt P s
  /-- Isotopies and handleslides carry in both directions. -/
  move : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
    D.IsIsotopy D' ∨ D.IsHandleslide D' → 0 < D.size →
      CarriesOuterGroups S D D' ∧ CarriesOuterGroups S D' D
  /-- Diffeomorphisms carry in both directions. -/
  diffeomorphic : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
    D.AreDiffeomorphic D' → 0 < D.size →
      CarriesOuterGroups S D D' ∧ CarriesOuterGroups S D' D
  /-- Diffeomorphic diagrams without circles give no crossings one class. -/
  diffeomorphic_zero : ∀ ⦃D D' : BalancedDiagram γ⦄, D.AreDiffeomorphic D' → D.size = 0 →
    ∀ {s : γ.Spinc}, D.HasClassAt ∅ s → D'.HasClassAt ∅ s
  /-- A bend is a split stabilisation that keeps the classes, up to an isotopy and a
  diffeomorphism. -/
  bend : ∀ {P : Type} [TopologicalSpace P] [T2Space P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {ι : P → M},
    IsInteriorModel (n := 3) ι → ∀ (X : BalancedDiagram γ), X.IsAdmissible → ∀ {V : Set P},
      Bridge.Stable.IsBend (lowerSide ι X.height) V →
        ∃ (E D₁ D₂ D₂' : BalancedDiagram γ) (e : OpenPartialHomeomorph D₁.Surface D₂'.Surface)
          (W : Set D₂'.Surface) (σ τ : Option (Fin D₁.size) ≃ Fin D₂'.size) (c : D₂'.Surface),
          E.IsAdmissible ∧ X.IsIsotopy E ∧ E.AreDiffeomorphic D₁ ∧ D₁.IsAdmissible ∧
          D₂.IsAdmissible ∧ lowerSide ι D₂.height = V ∧ D₂.AreDiffeomorphic D₂' ∧
          D₂'.IsAdmissible ∧ IsSplitStabilisation D₁ D₂' e W σ τ c ∧ IsCompact (closure W) ∧
          ∀ (p : Fin D₁.size → D₁.Surface) (s : γ.Spinc),
            D₁.HasClassAt (range (D₁.inclusion ∘ p)) s →
              D₂'.HasClassAt (insert (D₂'.inclusion c) (range (D₂'.inclusion ∘ e ∘ p))) s

variable {S : DecomposingSurface γ} {D D' : BalancedDiagram γ}

/-- Without circles a class of no crossings that is kept keeps the outer group. -/
theorem hasCappedOuterGroup_iff_of_class_empty {G : Type} [AddCommGroup G] (h : D.size = 0)
    (h' : D'.size = 0) (hclass : ∀ {s : γ.Spinc}, D.HasClassAt ∅ s → D'.HasClassAt ∅ s) :
    HasCappedOuterGroup S G D ↔ HasCappedOuterGroup S G D' := by
  refine hasCappedOuterGroup_iff_of_size_eq_zero h h' fun x y => ?_
  obtain ⟨s, hs, -⟩ := D.existsUnique_isGeneratorSpinc x
  obtain ⟨y', -, -, -, hy'⟩ := hclass (hasClassAt_empty h hs)
  obtain ⟨y₀, hy₀, -⟩ := existsUnique_generator_of_size_eq_zero h'
  obtain rfl : y' = y := (hy₀ y').trans (hy₀ y).symm
  exact mem_outerGenerators_congr hs hy'

/-- Adding the crossing keeps whether a generator is outer when it keeps the classes. -/
theorem keepsOuterAcrossSplit_of_classes {e : D.Surface → D'.Surface} {c : D'.Surface}
    (hclass : ∀ (p : Fin D.size → D.Surface) (s : γ.Spinc),
      D.HasClassAt (range (D.inclusion ∘ p)) s →
        D'.HasClassAt (insert (D'.inclusion c) (range (D'.inclusion ∘ e ∘ p))) s) :
    KeepsOuterAcrossSplit S D D' e c := by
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
  exact mem_outerGenerators_congr hs hy'

namespace HasOuterMoves

variable (h : HasOuterMoves S)

include h

/-- **Cores exist**: the cappings around the core of a split stabilisation that a bend makes are
carried to the diagram. -/
theorem hasOuterCore (hD : D.IsAdmissible) : HasOuterCore S D := by
  intro hne hs
  obtain ⟨P, _, _, _, _, ι, hι⟩ := exists_interiorModel M
  obtain ⟨V, hV⟩ := exists_isBend_lowerSide hι D
  obtain ⟨E, D₁, D₂, D₂', e, W, σ, τ, c, hE, hiso, hdiff, hD₁, -, -, -, hD₂', hsplit, hW, hclass⟩ :=
    h.bend hι D hD hV
  have hsE : 0 < E.size := hiso.1.symm ▸ hs
  obtain ⟨H, -, -, -, -, hsz, -⟩ := id hdiff
  have hs₁ : 0 < D₁.size := hsz.symm ▸ hsE
  have : Nonempty E.Surface := ⟨E.lower ⟨0, hsE⟩ 1⟩
  have : Nonempty D₁.Surface := ⟨D₁.lower ⟨0, hs₁⟩ 1⟩
  have : Nonempty D₂'.Surface := ⟨c⟩
  exact (HasOuterCore.of_carries hs₁
    (hasOuterCore_of_isSplitStabilisation hsplit hW (keepsOuterAcrossSplit_of_classes hclass)
      hD₁ hD₂')
    (CarriesOuterGroups.trans hsE (h.diffeomorphic hE hD₁ hdiff hsE).2
      (h.move hD hE (Or.inl hiso) hs).2)) hs

variable {G : Type} [AddCommGroup G]

/-- Isotopies and handleslides keep the outer group. -/
theorem iff_of_move (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hm : D.IsIsotopy D' ∨ D.IsHandleslide D') :
    HasCappedOuterGroup S G D ↔ HasCappedOuterGroup S G D' := by
  have hsz : D'.size = D.size := hm.elim Exists.fst Exists.fst
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · have hr : range D'.inclusion = range D.inclusion :=
      hm.elim (fun h => h.2.1) fun h => h.2.1
    have hempty : ∀ {A : BalancedDiagram γ}, A.size = 0 → ∀ c : Fin A.size → Circle → A.Surface,
        A.inclusion '' circleSet c = ∅ := fun {A} hA c => by
      have : IsEmpty (Fin A.size) := by rw [hA]; infer_instance
      simp [circleSet]
    exact hasCappedOuterGroup_iff_of_class_empty hs (hsz.trans hs) fun hc =>
      h.field ⟨hr, (hempty (hsz.trans hs) _).trans (hempty hs _).symm,
        (hempty (hsz.trans hs) _).trans (hempty hs _).symm⟩ hc
  · have : Nonempty D.Surface := ⟨D.lower ⟨0, hs⟩ 1⟩
    have : Nonempty D'.Surface := ⟨D'.lower ⟨0, hsz.symm ▸ hs⟩ 1⟩
    obtain ⟨h₁, h₂⟩ := h.move hD hD' hm hs
    exact ⟨fun hG => hG.of_carries hs (hsz.symm ▸ hs) h₁,
      fun hG => hG.of_carries (hsz.symm ▸ hs) hs h₂⟩

/-- Diffeomorphisms keep the outer group. -/
theorem iff_of_areDiffeomorphic (hD : D.IsAdmissible) (hD' : D'.IsAdmissible)
    (hd : D.AreDiffeomorphic D') :
    HasCappedOuterGroup S G D ↔ HasCappedOuterGroup S G D' := by
  obtain ⟨H, -, -, -, -, hsz, -⟩ := id hd
  rcases Nat.eq_zero_or_pos D.size with hs | hs
  · exact hasCappedOuterGroup_iff_of_class_empty hs (hsz.trans hs) (h.diffeomorphic_zero hd hs)
  · have : Nonempty D.Surface := ⟨D.lower ⟨0, hs⟩ 1⟩
    have : Nonempty D'.Surface := ⟨D'.lower ⟨0, hsz.symm ▸ hs⟩ 1⟩
    obtain ⟨h₁, h₂⟩ := h.diffeomorphic hD hD' hd hs
    exact ⟨fun hG => hG.of_carries hs (hsz.symm ▸ hs) h₁,
      fun hG => hG.of_carries (hsz.symm ▸ hs) hs h₂⟩

/-- **The outer group on every diagram.** -/
theorem hasCappedOuterGroup (hD : D.IsAdmissible) (hG : HasCappedOuterGroup S G D)
    (hD' : D'.IsAdmissible) : HasCappedOuterGroup S G D' := by
  refine holds_of_bends (fun A B hA hB => h.iff_of_move hA hB)
    (fun A B hA hB => h.iff_of_areDiffeomorphic hA hB) ?_ hD hG hD'
  intro P _ _ _ _ ι hι X hX V hV
  obtain ⟨E, D₁, D₂, D₂', e, W, σ, τ, c, hE, hiso, hdiff, hD₁, hD₂, hlow, hdiff₂, hD₂', hsplit, hW,
    hclass⟩ := h.bend hι X hX hV
  refine ⟨D₂, hD₂, ?_, hlow⟩
  refine ((h.iff_of_move hX hE (Or.inl hiso)).trans (h.iff_of_areDiffeomorphic hE hD₁ hdiff)).trans
    (Iff.trans ?_ (h.iff_of_areDiffeomorphic hD₂ hD₂' hdiff₂).symm)
  have hkeep := keepsOuterAcrossSplit_of_classes (S := S) hclass
  rcases Nat.eq_zero_or_pos D₁.size with hs | hs
  · exact hasCappedOuterGroup_iff_of_split_size_eq_zero hsplit hW hkeep hD₂' hs
  · have hs' : 0 < D₂'.size := (σ none).pos
    have : Nonempty D₁.Surface := ⟨D₁.lower ⟨0, hs⟩ 1⟩
    have : Nonempty D₂'.Surface := ⟨c⟩
    refine ⟨fun hX => hX.of_core hs hs' (h.hasOuterCore hD₂') fun hK _ hK₁ => ?_,
      fun hY => hY.of_core hs' hs (h.hasOuterCore hD₁) fun hK _ hK₁ => ?_⟩
    · obtain ⟨C, C₁, -, hC⟩ :=
        exists_cappedOuter_split_partners hsplit hW hkeep hD₁ hD₂' hs hs' hK hK₁
      exact ⟨C, C₁, hC⟩
    · obtain ⟨C, C₁, hC, -⟩ :=
        exists_cappedOuter_split_partners hsplit hW hkeep hD₁ hD₂' hs hs' hK₁ hK
      exact ⟨C₁, C, hC⟩

/-- **The transfer of outer sums** from the systems of a linked diagram. -/
theorem transfer (D : BalancedDiagram γ) [Nonempty D.Surface] (hD : D.IsAdmissible)
    (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)) (or : T.Orientations)
    (hlink : IsLinkedDiagram D) (D₁ : BalancedDiagram γ) [Nonempty D₁.Surface]
    (hD₁ : D₁.IsAdmissible) (T₁ : SurfaceFloerData (range ∘ D₁.lower) (range ∘ D₁.upper)) :
    ∃ or₁ : T₁.Orientations, HasCappedSigns D₁ T₁ or₁ ∧
      T.HoldsForGenericPath fun J => T₁.HoldsForGenericPath fun J₁ =>
        Nonempty (OuterSum S T J or ≃+ OuterSum S T₁ J₁ or₁) := by
  obtain ⟨G, hG, hgen, hgroup⟩ := exists_hasCappedOuterGroup_of_orientations hD
    (h.hasOuterCore hD) (fun hK => exists_isLinkedCapping D hlink hK) T or
  obtain ⟨or₁, hQ, hgen₁⟩ :=
    (h.hasCappedOuterGroup hD hgroup hD₁).exists_orientations hD₁ T₁
  refine ⟨or₁, hQ, hgen.mono fun J hJ => hgen₁.mono fun J₁ hJ₁ => ?_⟩
  have hset : ∀ E : BalancedDiagram γ,
      {x : E.Generator | ∃ s, E.IsGeneratorSpinc x s ∧ S.IsOuter s} = outerGenerators S E :=
    fun E => Set.ext fun x => ⟨fun ⟨_, hs, ho⟩ => (mem_outerGenerators_iff hs).2 ho, fun hx =>
      (E.existsUnique_isGeneratorSpinc x).exists.imp fun s hs => ⟨hs, hx s hs⟩⟩
  obtain ⟨e⟩ := nonempty_outerSum_equiv_homology S J or
  obtain ⟨e₁⟩ := nonempty_outerSum_equiv_homology S J₁ or₁
  rw [hset] at e e₁
  obtain ⟨f⟩ := hJ
  obtain ⟨f₁⟩ := hJ₁
  exact ⟨e.trans ((f.trans f₁.symm).trans e₁.symm)⟩

end HasOuterMoves

end FarFloer.Sutured

end
