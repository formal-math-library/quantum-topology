/-
The strip across the curves in which two sheets cross.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.CrossSum

/-!
# Strips across the crossings of two sheets

Where two transversal sheets cross, the points at which the turns are opposite and small form a
strip across the crossing curves: a component is an annulus off the edge, or a disc that meets the
edge in two segments, on each of which the turn runs from end to end.

## Main definitions

* `FurtherTheorems.ZeroSurgery.crossStrip`

## Main results

* `FurtherTheorems.ZeroSurgery.exists_crossStrip`
-/

noncomputable section

open Set Metric Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ}

/-- The points of the piece at which the turns are opposite and at most `c`. -/
def crossStrip (P : Piece N) (φ ψ : N → ℂ) (c : ℝ) : Set N :=
  {x | 0 ≤ P.height x ∧ turn (ψ x) = -turn (φ x) ∧ |turn (φ x)| ≤ c}

/-- The strip is the product of the crossing curves and an interval. -/
theorem exists_homeomorph_crossStrip {r c : ℝ} (hc : c < r)
    (e : P.crossBox φ ψ r ≃ₜ ↥(P.sheet φ ∩ P.sheet ψ) × ball (0 : ℝ × ℝ) r)
    (he : ∀ x, ((e x).2 : ℝ × ℝ) = (turn (φ x.1), turn (ψ x.1)) ∧
      (P.height x.1 = 0 ↔ P.height (e x).1.1 = 0)) :
    ∃ H : crossStrip P φ ψ c ≃ₜ ↥(P.sheet φ ∩ P.sheet ψ) × Icc (-c) c,
      ∀ x, ((H x).2 : ℝ) = turn (φ x.1) ∧ (P.height x.1 = 0 ↔ P.height (H x).1.1 = 0) := by
  have hmem (x : crossStrip P φ ψ c) : x.1 ∈ P.crossBox φ ψ r :=
    ⟨x.2.1, x.2.2.2.trans_lt hc, by rw [x.2.2.1, abs_neg]; exact x.2.2.2.trans_lt hc⟩
  have hball (t : Icc (-c) c) : ((t : ℝ), -(t : ℝ)) ∈ ball (0 : ℝ × ℝ) r := by
    rw [mem_ball_zero_iff, Prod.norm_def, norm_neg, max_self, Real.norm_eq_abs]
    exact (abs_le.2 t.2).trans_lt hc
  have hinv (q : ↥(P.sheet φ ∩ P.sheet ψ)) (t : Icc (-c) c) :
      turn (φ (e.symm (q, ⟨_, hball t⟩)).1) = t ∧ turn (ψ (e.symm (q, ⟨_, hball t⟩)).1) = -t := by
    have := (he (e.symm (q, ⟨_, hball t⟩))).1
    rw [e.apply_symm_apply] at this
    exact ⟨(Prod.ext_iff.1 this).1.symm, (Prod.ext_iff.1 this).2.symm⟩
  have hturn (x : crossStrip P φ ψ c) : (e ⟨x, hmem x⟩).2.1.1 = turn (φ x) := by
    rw [(he _).1]
  refine ⟨⟨⟨fun x => ((e ⟨x, hmem x⟩).1, ⟨turn (φ x), abs_le.1 x.2.2.2⟩), fun p =>
    ⟨e.symm (p.1, ⟨_, hball p.2⟩), (e.symm (p.1, ⟨_, hball p.2⟩)).2.1, ?_, ?_⟩, fun x => ?_,
      fun p => ?_⟩, ?_, ?_⟩, fun x => ⟨rfl, (he ⟨x, hmem x⟩).2⟩⟩
  · rw [(hinv _ _).1, (hinv _ _).2]
  · rw [(hinv _ _).1]
    exact abs_le.2 p.2.2
  · have h1 : (turn (φ x), -turn (φ x)) = ((e ⟨x, hmem x⟩).2 : ℝ × ℝ) := by
      rw [(he _).1, ← x.2.2.1]
    have h : e.symm ((e ⟨x, hmem x⟩).1, ⟨_, hball ⟨_, abs_le.1 x.2.2.2⟩⟩) = ⟨x, hmem x⟩ :=
      e.symm_apply_eq.2 (Prod.ext rfl (Subtype.ext h1))
    exact Subtype.ext (congrArg Subtype.val h :)
  · have h := e.apply_symm_apply (p.1, ⟨_, hball p.2⟩)
    exact Prod.ext (congrArg Prod.fst h :) (Subtype.ext (hinv p.1 p.2).1)
  · have he' : Continuous fun x : crossStrip P φ ψ c => e ⟨x, hmem x⟩ :=
      e.continuous.comp (continuous_subtype_val.subtype_mk _)
    refine (continuous_fst.comp he').prodMk (Continuous.subtype_mk ?_ _)
    exact (continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp he'))).congr hturn
  · refine Continuous.subtype_mk (continuous_subtype_val.comp (e.symm.continuous.comp
      (continuous_fst.prodMk (Continuous.subtype_mk ?_ _)))) _
    exact (continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_snd).neg

/-- **Components of the strip.**  They are annuli off the edge, and discs that meet the edge in two
segments across the strip. -/
theorem exists_crossStrip [T2Space N] [IsManifold (𝓡 3) ∞ N] (hp : P.IsTransversePair φ ψ) :
    ∃ r₀ > (0 : ℝ), ∀ c ∈ Ioo 0 r₀, ∀ x ∈ crossStrip P φ ψ c,
      let C := connectedComponentIn (crossStrip P φ ψ c) x
      (∃ y ∈ C, turn (φ y) = c) ∧ (HasEulerChar C 0 ∧ (∀ y ∈ C, P.height y ≠ 0) ∨
        HasEulerChar C 1 ∧ ∃ g : Bool → ℝ → N, (∀ b, Continuous (g b)) ∧
          (∀ b, ∀ t ∈ Icc (-c) c, g b t ∈ C ∧ P.height (g b t) = 0 ∧ turn (φ (g b t)) = t) ∧
          ∀ y ∈ C, P.height y = 0 → ∃! b, g b (turn (φ y)) = y) := by
  obtain ⟨r₀, hr₀, -, hbox⟩ := hp.exists_crossBox
  obtain ⟨-, e, he⟩ := hbox r₀ ⟨hr₀, le_rfl⟩
  refine ⟨r₀, hr₀, fun c hc x hx => ?_⟩
  obtain ⟨H, hH⟩ := exists_homeomorph_crossStrip hc.2 e he
  intro C
  have hcc : -c ≤ c := by linarith [hc.1]
  have : ContractibleSpace (Icc (-c) c) := (convex_Icc (-c) c).contractibleSpace ⟨c, hcc, le_rfl⟩
  set p := (H ⟨x, hx⟩).1
  have hcomp : H '' connectedComponent ⟨x, hx⟩ = connectedComponent p ×ˢ univ := by
    rw [H.isQuotientMap.image_connectedComponent (by simp [isConnected_singleton]),
      ← PreconnectedSpace.connectedComponent_eq_univ (H ⟨x, hx⟩).2, ← connectedComponent_prod]
  have hC : C = (↑) '' connectedComponent (⟨x, hx⟩ : crossStrip P φ ψ c) :=
    connectedComponentIn_eq_image hx
  have hmem {q : ↥(P.sheet φ ∩ P.sheet ψ)} (t : Icc (-c) c) :
      (H.symm (q, t) : N) ∈ C ↔ q ∈ connectedComponent p := by
    rw [hC, Subtype.val_injective.mem_set_image, ← H.injective.mem_set_image, hcomp,
      H.apply_symm_apply]
    simp
  have E : C ≃ₜ connectedComponent p × Icc (-c) c :=
    (Homeomorph.setCongr hC).trans <| (IsEmbedding.subtypeVal.homeomorphImage _).symm.trans <|
      (H.image _).trans <| (Homeomorph.setCongr hcomp).trans <|
        (Homeomorph.Set.prod _ _).trans <| (Homeomorph.refl _).prodCongr (Homeomorph.Set.univ _)
  refine ⟨⟨H.symm (p, ⟨c, hcc, le_rfl⟩), (hmem _).2 mem_connectedComponent, ?_⟩, ?_⟩
  · rw [← (hH _).1, H.apply_symm_apply]
  have : CompactSpace ↥(P.sheet φ ∩ P.sheet ψ) := isCompact_iff_compactSpace.1 hp.isCompact_inter
  have hK {y : N} (hy : y ∈ C) (hyZ : y ∈ crossStrip P φ ψ c) :
      (H ⟨y, hyZ⟩).1 ∈ connectedComponent p := by
    rw [← hmem (H ⟨y, hyZ⟩).2, Prod.mk.eta, H.symm_apply_apply]
    exact hy
  rcases hp.oneManifoldBoundary.arc_or_circle p with ⟨a, ha⟩ | ⟨⟨a⟩, ha⟩
  · have : ContractibleSpace (Icc (0 : ℝ) 1) :=
      (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
    have hχ : HasEulerChar (connectedComponent p) 1 := hasEulerChar_of_contractible.of_homeomorph a
    set g : Bool → ℝ → N := fun b t =>
      H.symm ((a (bif b then 1 else 0)).1, projIcc (-c) c hcc t)
    refine .inr ⟨hχ.prod_contractible.of_homeomorph E.symm, g, fun b => continuous_subtype_val.comp
      (H.symm.continuous.comp (continuous_const.prodMk continuous_projIcc)),
      fun b t ht => ⟨(hmem _).2 (a _).2, ?_, ?_⟩, fun y hy hy0 => ?_⟩
    · rw [(hH _).2, H.apply_symm_apply, ha]
      cases b <;> simp
    · rw [← (hH _).1, H.apply_symm_apply, projIcc_of_mem hcc ht]
    have hyZ := connectedComponentIn_subset _ _ hy
    obtain ⟨s, hs⟩ := a.surjective ⟨_, hK hy hyZ⟩
    have hkey (b : Bool) : g b (turn (φ y)) = y ↔ (bif b then 1 else 0) = s := by
      have ht : projIcc (-c) c hcc (turn (φ y)) = (H ⟨y, hyZ⟩).2 := by
        rw [← (hH ⟨y, hyZ⟩).1, projIcc_val]
      simp only [g]
      rw [ht, ← a.injective.eq_iff, hs, Subtype.ext_iff, ← Subtype.ext_iff (a2 := ⟨y, hyZ⟩),
        H.symm_apply_eq, Prod.ext_iff, and_iff_left rfl]
    simp only [hkey]
    rw [(hH ⟨y, hyZ⟩).2] at hy0
    rcases (ha s).1 (by rw [hs]; exact hy0) with h | h
    · obtain rfl : s = 0 := Subtype.ext h
      exact ⟨false, rfl, fun b hb => by cases b <;> simp_all⟩
    · obtain rfl : s = 1 := Subtype.ext h
      exact ⟨true, rfl, fun b hb => by cases b <;> simp_all⟩
  · have hχ : HasEulerChar (connectedComponent p) 0 := hasEulerChar_circle.of_homeomorph a.symm
    refine .inl ⟨hχ.prod_contractible.of_homeomorph E.symm, fun y hy => ?_⟩
    rw [Ne, (hH ⟨y, connectedComponentIn_subset _ _ hy⟩).2]
    exact (ha _ (hK hy _)).ne'

end FurtherTheorems.ZeroSurgery

end
