/-
Changes of the star of one piece of a maximal marking.
-/
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.CirclePoints
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.FinitePieces
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Image

/-!
# Joined stars of a piece

Two stars of one piece are joined when replacing one by the other, in any maximal marking, leads to
a joined marking.  Changes in several pieces are made one after the other.

## Main definition

* `FurtherTheorems.MaximalMarkings.StarsJoined`: joined stars.

## Main results

* `FurtherTheorems.MaximalMarkings.StarsJoined.trans`, `StarsJoined.of_isotopy`
* `FurtherTheorems.MaximalMarkings.isJoined_of_starsJoined`: changes in all pieces.
-/

open scoped Manifold ContDiff
open Metric Set Surface.Planar FurtherTheory BordismPresentation.Markings
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {M N : Marking X}

/-- The markings `M` and `N` have the same cuts and points, and the same stars in all pieces other
than `U`. -/
structure AgreeOff (U : Set S) (M N : Marking X) : Prop where
  curves : M.curves = N.curves
  points : M.points = N.points
  stars : ∀ V, IsCutComponent I M.curves V → V ≠ U → seamsIn M.edges V = seamsIn N.edges V ∧
    seamsIn M.distinguished V = seamsIn N.distinguished V

omit [FiniteDimensional ℝ E] [T2Space S] in
theorem AgreeOff.symm {U : Set S} (h : AgreeOff U M N) : AgreeOff U N M :=
  ⟨h.curves.symm, h.points.symm, fun V hV hne =>
    have := h.stars V (h.curves ▸ hV) hne
    ⟨this.1.symm, this.2.symm⟩⟩

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Markings which agree off one piece have the same edges off it. -/
theorem AgreeOff.edgesAgreeOff {U : Set S} (h : AgreeOff U M N)
    (hU : IsCutComponent I M.curves U) : M.EdgesAgreeOff U N := by
  have key : ∀ V, IsCutComponent I M.curves V → V ⊆ U ∨ Disjoint V U := fun V hV =>
    (eq_or_disjoint hU hV).imp le_of_eq id
  refine edgesAgreeOff_of_stars key (h.curves ▸ key) fun V hV =>
    ⟨by rw [h.curves], fun hV' => h.stars V hV' fun e => ?_⟩
  exact (isConnected_of_isCutComponent hU).nonempty.ne_empty (disjoint_self.1 (e ▸ hV))

/-- The stars `s` and `t` of a piece `U`, each given by its edges and the distinguished ones, are
*joined* when any two maximal markings are which have the same stars elsewhere. -/
def StarsJoined (X : ESurface I S) (C : Set (Set S)) (P U : Set S)
    (s t : Set (Set S) × Set (Set S)) : Prop :=
  ∀ M N : Marking X, IsMaximal M → IsMaximal N → M.curves = C → M.points = P → AgreeOff U M N →
    (seamsIn M.edges U, seamsIn M.distinguished U) = s →
    (seamsIn N.edges U, seamsIn N.distinguished U) = t → IsJoined M N

variable {C : Set (Set S)} {P U : Set S} {s t u : Set (Set S) × Set (Set S)}

theorem StarsJoined.symm (h : StarsJoined X C P U s t) : StarsJoined X C P U t s :=
  fun M N hM hN hMC hMP hMN hs ht => isMoveRelation_isJoined.symm
    (h N M hN hM (hMN.curves ▸ hMC) (hMN.points ▸ hMP) hMN.symm ht hs)

/-- Joined stars may be passed through. -/
theorem StarsJoined.trans (ht : IsStar X C P U t.1 t.2) (h : StarsJoined X C P U s t)
    (h' : StarsJoined X C P U t u) : StarsJoined X C P U s u := by
  classical
  intro M N hM hN hMC hMP hMN hs hu
  subst hMC hMP
  obtain ⟨L, hL, hLC, hLP, hLs⟩ := exists_marking (isCutSystem M)
    (fun V => if V = U then t.1 else seamsIn M.edges V)
    (fun V => if V = U then t.2 else seamsIn M.distinguished V) fun V hV => by
      by_cases h : V = U
      · simpa [h] using ht
      · simpa [h] using hM V hV
  by_cases hU : IsCutComponent I M.curves U
  · have hLU := hLs U hU
    rw [if_pos rfl, if_pos rfl] at hLU
    have hML : AgreeOff U M L := ⟨hLC.symm, hLP.symm, fun V hV hne => by
      have := hLs V hV
      rw [if_neg hne, if_neg hne] at this
      exact ⟨this.1.symm, this.2.symm⟩⟩
    have hLN : AgreeOff U L N := ⟨hLC.trans hMN.curves, hLP.trans hMN.points, fun V hV hne => by
      have h1 := hML.stars V (hLC ▸ hV) hne
      have h2 := hMN.stars V (hLC ▸ hV) hne
      exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩⟩
    exact isMoveRelation_isJoined.trans (h M L hM hL rfl rfl hML hs (Prod.ext hLU.1 hLU.2))
      (h' L N hL hN hLC hLP hLN (Prod.ext hLU.1 hLU.2) hu)
  · obtain rfl : M = N := eq_of_stars hMN.curves hMN.points fun V hV =>
      hMN.stars V hV fun e => hU (e ▸ hV)
    exact isMoveRelation_isJoined.isotopy hM (Setoid.refl M)

/-- Only the distinguished edges may be changed. -/
theorem StarsJoined.of_eq (h : s.1 = t.1) : StarsJoined X C P U s t := by
  intro M N hM hN hMC hMP hMN hs ht
  refine isMoveRelation_isJoined.distinguished hM hN hMN.curves hMN.points ?_
  have key : ∀ {M N : Marking X}, AgreeOff U M N → seamsIn M.edges U ⊆ seamsIn N.edges U →
      M.edges ⊆ N.edges := fun {M N} hMN hU A hA => by
    obtain ⟨V, hV, hAV⟩ := exists_piece_of_mem_edges M hA
    by_cases e : V = U
    · exact (hU (e ▸ hAV)).1
    · exact ((hMN.stars V hV e).1.subset hAV).1
  have e : seamsIn M.edges U = seamsIn N.edges U :=
    (congrArg Prod.fst hs).trans (h.trans (congrArg Prod.fst ht).symm)
  exact (key hMN e.subset).antisymm (key hMN.symm e.superset)

/-- A homeomorphism which moves only points of a set keeps the set. -/
theorem image_eq_self {Y : Type*} [TopologicalSpace Y] {A : Set Y} {h : Y ≃ₜ Y}
    (hfix : ∀ x ∉ A, h x = x) : h '' A = A := by
  have : h '' Aᶜ = Aᶜ := (image_congr hfix).trans (image_id' Aᶜ)
  rw [image_compl_eq h.bijective] at this
  exact compl_injective this

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- A homeomorphism which moves only points of a piece keeps the cuts and their points. -/
theorem IsCutSystem.image_eq (hC : IsCutSystem I C P) (hU : IsCutComponent I C U) {h : S ≃ₜ S}
    (hfix : ∀ x ∉ U, h x = x) : (fun c => h '' c) '' C = C ∧ h '' P = P := by
  have hfixA : ∀ A : Set S, Disjoint A U → h '' A = A := fun A hA =>
    (image_congr fun x hx => hfix x (disjoint_left.1 hA hx)).trans (image_id' A)
  have hcut : ∀ c ∈ C, Disjoint c U := fun c hc => disjoint_right.2 fun x hx hxc =>
    (mem_region.1 (subset_region hU hx)).2 c hc hxc
  refine ⟨(image_congr fun c hc => hfixA c (hcut c hc)).trans (image_id' _),
    hfixA _ (disjoint_left.2 fun x hx => ?_)⟩
  obtain ⟨c, hc, hxc⟩ := hC.points_subset hx
  exact disjoint_left.1 (hcut c hc) hxc

/-- **Isotopies in the piece** lead to joined stars. -/
theorem StarsJoined.of_isotopy {h : homeoGroup X.orientation (∅ : Set S)} (hh : IsIsotopy h)
    (hU : IsCutComponent I C U) (hfix : ∀ x ∉ U, (h : S ≃ₜ S) x = x)
    (he : (fun A => (h : S ≃ₜ S) '' A) '' s.1 = t.1)
    (hd : (fun A => (h : S ≃ₜ S) '' A) '' s.2 = t.2) : StarsJoined X C P U s t := by
  intro M N hM hN hMC hMP hMN hs ht
  subst hMC hMP hs ht
  have hfixA : ∀ A : Set S, Disjoint A U → (h : S ≃ₜ S) '' A = A := fun A hA =>
    (image_congr fun x hx => hfix x (disjoint_left.1 hA hx)).trans (image_id' A)
  have hUU := image_eq_self hfix
  have hc : (image h M).curves = M.curves :=
    (curves_image h M).trans ((isCutSystem M).image_eq hU hfix).1
  have hp : (image h M).points = M.points :=
    (points_image h M).trans ((isCutSystem M).image_eq hU hfix).2
  -- the members of a family which meet a set made of pieces
  have hin : ∀ (F : Set (Set S)) (V : Set S), (h : S ≃ₜ S) '' V = V →
      seamsIn ((fun A => (h : S ≃ₜ S) '' A) '' F) V =
        (fun A => (h : S ≃ₜ S) '' A) '' seamsIn F V := fun F V hV => by
    ext B
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hne⟩
      beta_reduce at hne
      rw [← hV, ← image_inter (h : S ≃ₜ S).injective, image_nonempty] at hne
      exact ⟨A, ⟨hA, hne⟩, rfl⟩
    · rintro ⟨A, ⟨hA, hne⟩, rfl⟩
      refine ⟨⟨A, hA, rfl⟩, ?_⟩
      beta_reduce
      rw [← hV, ← image_inter (h : S ≃ₜ S).injective, image_nonempty]
      exact hne
  have hoff : ∀ (V : Set S), IsCutComponent I M.curves V → V ≠ U → ∀ A ∈ seamsIn M.edges V,
      (h : S ≃ₜ S) '' A = A := fun V hV hne A hA => hfixA A <| by
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro h'
    exact hne (((hM V hV).inter_nonempty_iff (isCutSystem M) hV hU hA).1 h')
  have hN : N = image h M := eq_of_stars (hMN.curves.symm.trans hc.symm)
    (hMN.points.symm.trans hp.symm) fun V hV => by
      rw [← hMN.curves] at hV
      rw [edges_image, distinguished_image]
      by_cases e : V = U
      · subst e
        rw [hin _ _ hUU, hin _ _ hUU]
        exact ⟨he.symm, hd.symm⟩
      · have hVV : (h : S ≃ₜ S) '' V = V := hfixA V ((eq_or_disjoint hU hV).resolve_left e)
        have h1 := hMN.stars V hV e
        rw [hin _ _ hVV, hin _ _ hVV, ← h1.1, ← h1.2]
        exact ⟨((image_congr (hoff V hV e)).trans (image_id' _)).symm,
          ((image_congr fun A hA => hoff V hV e A
            ⟨M.distinguished_subset hA.1, hA.2⟩).trans (image_id' _)).symm⟩
  rw [hN]
  exact hM.isJoined_image hh

/-- **Changes in all pieces.**  Maximal markings with the same cuts and points are joined if their
stars are joined in each piece. -/
theorem isJoined_of_starsJoined (hM : IsMaximal M) (hN : IsMaximal N) (hc : M.curves = N.curves)
    (hp : M.points = N.points) (h : ∀ U, IsCutComponent I M.curves U →
      StarsJoined X M.curves M.points U (seamsIn M.edges U, seamsIn M.distinguished U)
        (seamsIn N.edges U, seamsIn N.distinguished U)) : IsJoined M N := by
  classical
  have key : ∀ F : Set (Set S), F.Finite → (∀ U ∈ F, IsCutComponent I N.curves U) →
      ∀ M : Marking X, IsMaximal M → M.curves = N.curves → M.points = N.points →
      (∀ U ∈ F, StarsJoined X M.curves M.points U
        (seamsIn M.edges U, seamsIn M.distinguished U)
        (seamsIn N.edges U, seamsIn N.distinguished U)) →
      (∀ V, IsCutComponent I M.curves V → V ∉ F → seamsIn M.edges V = seamsIn N.edges V ∧
        seamsIn M.distinguished V = seamsIn N.distinguished V) → IsJoined M N := by
    intro F hF
    induction F, hF using Set.Finite.induction_on with
    | empty =>
      intro _ M hM hc hp _ h
      rw [eq_of_stars hc hp fun V hV => h V hV (notMem_empty V)]
      exact isMoveRelation_isJoined.isotopy hN (Setoid.refl N)
    | @insert U F hUF _ ih =>
      intro hF M hM hc hp hj h
      have hU : IsCutComponent I M.curves U := hc ▸ hF U (mem_insert U F)
      obtain ⟨L, hL, hLC, hLP, hLs⟩ := exists_marking (isCutSystem M)
        (fun V => if V = U then seamsIn N.edges V else seamsIn M.edges V)
        (fun V => if V = U then seamsIn N.distinguished V else seamsIn M.distinguished V)
        fun V hV => by
          by_cases e : V = U
          · simpa [e, hc, hp] using hN U (e ▸ hc ▸ hV)
          · simpa [e] using hM V hV
      have hLU : seamsIn L.edges U = seamsIn N.edges U ∧
          seamsIn L.distinguished U = seamsIn N.distinguished U := by
        simpa using hLs U hU
      have hLV : ∀ V, IsCutComponent I M.curves V → V ≠ U → seamsIn L.edges V = seamsIn M.edges V ∧
          seamsIn L.distinguished V = seamsIn M.distinguished V := fun V hV e => by
        simpa [e] using hLs V hV
      refine isMoveRelation_isJoined.trans (hj U (mem_insert U F) M L hM hL rfl rfl
        ⟨hLC.symm, hLP.symm, fun V hV e => ⟨(hLV V hV e).1.symm, (hLV V hV e).2.symm⟩⟩ rfl
        (Prod.ext hLU.1 hLU.2)) (ih (fun V hV => hF V (mem_insert_of_mem U hV)) L hL
          (hLC.trans hc) (hLP.trans hp) (fun V hV => ?_) fun V hV hVF => ?_)
      · have e : V ≠ U := fun e => hUF (e ▸ hV)
        have h1 := hLV V (hc ▸ hF V (mem_insert_of_mem U hV)) e
        rw [h1.1, h1.2, hLC, hLP]
        exact hj V (mem_insert_of_mem U hV)
      · rw [hLC] at hV
        by_cases e : V = U
        · exact e ▸ hLU
        · have h1 := hLV V hV e
          have h2 := h V hV fun h' => h'.elim e hVF
          exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  exact key {U | IsCutComponent I M.curves U} ((isCutSystem M).finite_pieces X)
    (fun U hU => hc ▸ hU) M hM hc hp h fun V hV h' => (h' hV).elim

end FurtherTheorems.MaximalMarkings
