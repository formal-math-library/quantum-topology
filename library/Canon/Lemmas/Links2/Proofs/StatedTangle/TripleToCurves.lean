/-
A skein triple of bands comes from a Kauffman triple of framed curves.
-/
import Canon.Bridge.Proofs.Skein.Marked.SmoothingMove
import Canon.Lemmas.Links2.Proofs.StatedTangle.Standing
import Canon.Lemmas.Links2.Proofs.StatedTangle.StandingTriple
import Canon.Other.Proofs.Lemmas.Skein.StatedComponents.Relations
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Triple

/-!
# Skein triples of stated tangles are Kauffman triples of framed curves

The ball of the crossing of a skein triple of stated tangles is moved onto a column over a chart of
the surface.  The three tangles are then represented by framed curves which agree outside the column
and are a crossing and its two smoothings in it.

## Main results

* `Published2.Links.StatedTangle.exists_isStatedKauffmanTriple`.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- An isotopy which moves only points of a compact set of interior points is an interior
diffeotopy. -/
theorem isInteriorDiffeotopy_of_fixed {Ψ : ℝ → F × ℝ → F × ℝ}
    (hs : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞ fun q : ℝ × F × ℝ => Ψ q.1 q.2)
    (hb : ∀ u, Bijective (Ψ u) ∧
      ∀ x, Bijective (mfderiv thickeningModel thickeningModel (Ψ u) x))
    (hz : ∀ x, Ψ 0 x = x) {C : Set (F × ℝ)} (hC : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x.1)
    (hfix : ∀ u, ∀ x ∉ C, Ψ u x = x) : IsInteriorDiffeotopy thickeningModel Ψ where
  contMDiff := hs
  zero := funext hz
  injective u _ := (hb u).1.injective
  injective_mfderiv u _ x := ((hb u).2 x).injective
  isInteriorPoint u _ x hx := by
    have hint : ∀ y ∈ C, thickeningModel.IsInteriorPoint y := fun y hy =>
      (thickeningModel.isInteriorPoint_iff_not_isBoundaryPoint y).2 fun h =>
        ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hC y hy)
          (TangleStack.mem_boundary_prod_real_iff.1 h)
    refine ⟨hint _ (by_contra fun h => hx (hfix u x h)), hint _ (by_contra fun h => hx ?_)⟩
    exact (hb u).1.injective (hfix u _ h)

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- Framed curves which agree outside a closed column and are the models of a crossing and of its
two smoothings in it agree outside the open column. -/
theorem exists_agreesInColumn {ψ : EuclideanSpace ℝ (Fin 2) → F} {r₀ r : ℝ}
    (hψ : IsPlaneChartMap ψ) (hr : 0 < r) (h0 : 0 ≤ r₀ - r) (h1 : r₀ + r ≤ 1)
    {α : Fin 3 → Canon.Skein.StatedTangle F} {S : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)}
    (hS : Disjoint (Bundle.TotalSpace.proj '' S)
      (column (ψ ∘ Canon.Skein.planePoint) r₀ r '' closedBox))
    (h : ∀ k, (α k).support = S ∪ columnPoint ψ r₀ r '' (tripleModel k ∩ closedBox) ∧
      (α k).statedEnds = E) :
    ∃ K, IsColumn (ψ ∘ Canon.Skein.planePoint) modelBox r₀ r K ∧
      ∀ k, AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox r₀ r K E (tripleModel k) ∅
        (α k) := by
  have hsub : modelBox ⊆ closedBox := fun q hq i => (hq i).le
  -- the models agree at the sides of the box
  have hside : ∀ k, tripleModel k ∩ (closedBox \ modelBox) =
      tripleModel 0 ∩ (closedBox \ modelBox) := by
    have key : ∀ k l, tripleModel k ∩ (closedBox \ modelBox) ⊆ tripleModel l := by
      rintro k l q ⟨hq, -, hqm⟩
      have hfar : 3 / 4 < |q 0| ∨ 3 / 4 < |q 1| := by
        by_contra hn
        rw [not_or, not_lt, not_lt] at hn
        refine hqm fun i => ?_
        have h2 := (isAxialOutside_tripleModel k).1 q hq
        fin_cases i
        exacts [hn.1.trans_lt (by norm_num), hn.2.trans_lt (by norm_num),
          h2.trans_lt (by norm_num)]
      exact ((isAxialOutside_tripleModel l).2 q hfar).2
        (((isAxialOutside_tripleModel k).2 q hfar).1 hq)
    exact fun k => Subset.antisymm (fun q hq => ⟨key k 0 hq, hq.2⟩) fun q hq => ⟨key 0 k hq, hq.2⟩
  refine ⟨S ∪ columnPoint ψ r₀ r '' (tripleModel 0 ∩ (closedBox \ modelBox)),
    ⟨hr, h0, h1, ?_⟩, fun k => ⟨?_, ?_⟩⟩
  · rw [image_union, disjoint_union_left]
    refine ⟨hS.mono_right (image_mono hsub), disjoint_left.2 ?_⟩
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩ ⟨q', hq', e⟩
    exact hq.2.2 (column_injective hψ hr.ne' e ▸ hq')
  · rw [(h k).1, columnPiece_eq, union_assoc, ← image_union, ← hside k, ← inter_union_distrib_left,
      sdiff_union_of_subset hsub]
  · simp [(h k).2, columnEnds]

variable [T2Space F]

/-- **A skein triple of stated tangles is represented by a Kauffman triple** of framed curves. -/
theorem exists_isStatedKauffmanTriple (o : ManifoldOrientation (𝓡∂ 2) F)
    {T TA TB : StatedSurfaceTangle (𝓡∂ 2) F}
    (h : Skein.StatedTangle.IsSkeinTriple (Manifold.Orientation.ofOther o) T TA TB) :
    ∃ α αA αB : Canon.Skein.StatedTangle F, Represents α T ∧ Represents αA TA ∧
      Represents αB TB ∧ IsStatedKauffmanTriple o α αA αB := by
  obtain ⟨φ, n, m, c, a, σ, hc, hφ, rfl, rfl, rfl, hends, hQ, hstand, hrun⟩ :=
    exists_standing_of_isSkeinTriple h
  obtain ⟨ψ, r₀, r, Ψ, hψ, hr, h0, h1, hχ, hs, hb, hz, ⟨C, -, hC, hfix⟩, hmove⟩ :=
    exists_isotopy_ball_box (Manifold.Orientation.ofOther o) ⊤ (subset_univ _) hφ
  rw [Manifold.Orientation.toOther_ofOther] at hψ
  have hψo : IsPositivePlaneChart o (Subtype.val ∘ ψ) := hψ.pushOpens
  have hΨ : IsInteriorDiffeotopy thickeningModel Ψ := isInteriorDiffeotopy_of_fixed hs hb hz hC hfix
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hel : ∀ k x p, Sum.elim (fun i => Ψ 1 ∘ c k i) (fun j => Ψ 1 ∘ a k j) x p =
      Ψ 1 (Sum.elim (c k) (a k) x p) := fun k x p => by cases x <;> rfl
  have hball : columnBall ψ r₀ r '' standardBall = Ψ 1 '' (φ '' standardBall) := by
    rw [image_image]
    exact image_congr fun p hp => (hmove p hp).symm
  have hmem : ∀ k x s, core (fun i => Ψ 1 ∘ c k i) (fun j => Ψ 1 ∘ a k j) x s ∈
      columnBall ψ r₀ r '' standardBall ↔ core (c k) (a k) x s ∈ φ '' standardBall := by
    intro k x s
    rw [hball, core_eq_elim, core_eq_elim, hel, (hb 1).1.injective.mem_set_image]
  have hseg : ∀ k, ∀ q ∈ tripleCores k, ∀ t ∈ Icc (-1 : ℝ) 1,
      Ψ 1 (φ !₂[q 0, q 1, q 2 + t / 4]) = columnBall ψ r₀ r !₂[q 0, q 1, q 2 + t / 4] := by
    intro k q hq t ht
    refine hmove _ ?_
    obtain ⟨⟨-, hqb⟩, h2⟩ := tripleCores_subset hq
    simpa using Bigon.standing_mem_standardBall hqb (h2.trans (by norm_num)) abs_one ht
  obtain ⟨α, S, E, hS, hα⟩ := exists_represents_standing (0 : Fin 3) hψo.isPlaneChartMap hr h0 h1
    (hχ.1.2.1.continuous.comp (isPositiveEmbedding_cubeMap (by norm_num)).2.1.continuous)
    (fun k => (hc k).comp_diffeotopy hΨ h11) σ
    (fun k l => by
      rw [(hc k).bandEnds_comp_diffeotopy hΨ h11, (hc l).bandEnds_comp_diffeotopy hΨ h11]
      exact hends k l)
    (fun k q hq => ⟨(tripleCores_subset hq).1.2, (tripleCores_subset hq).2⟩)
    (fun k q hq => by
      obtain ⟨x, s, hs, e⟩ := hQ k q hq
      exact ⟨x, s, hs, fun t ht => by rw [hel, e t ht, hseg k q hq t ht]⟩)
    (fun k x s hs hx => by
      obtain ⟨q, hq, e⟩ := hstand k x s hs ((hmem k x s).1 hx)
      exact ⟨q, hq, fun t ht => by rw [hel, e t ht, hseg k q hq t ht]⟩)
    (fun k l x s hs hx hxb => by
      refine (hrun k l x s hs (fun h => hx ((hmem k x s).2 h)) fun h => hxb ?_).comp_left (Ψ 1)
      rw [core_eq_elim] at h ⊢
      rw [hel]
      exact TangleStack.mem_boundary_prod_real_iff.1 ((hΨ.apply_mem_boundary_iff h11).2
        (TangleStack.mem_boundary_prod_real_iff.2 h)))
  simp only [cubeMap_image_tripleCores] at hα
  obtain ⟨K, hK, hα'⟩ := exists_agreesInColumn hψo.isPlaneChartMap hr (by linarith) (by linarith) hS
    fun k => (hα k).2
  obtain ⟨αA, αB, hA, hB, htriple⟩ := Canon.Skein.exists_smoothings hψo hK (hα' 0)
  -- a curve which is isotopic to the one in the column represents the tangle before the move
  have hmv : ∀ k {β : Canon.Skein.StatedTangle F}, β.IsIsotopic (α k) →
      Represents β (StatedTangle.ofParam (hc k) (σ k)) := by
    intro k β hβ
    obtain ⟨γ, T', hγ, hT', hi⟩ := (hα k).1
    obtain ⟨T₁, h₁, e₁, e₂⟩ :=
      (StatedTangle.ofParam (hc k) (σ k)).exists_isotopicB_image hΨ
    have e : T₁ = StatedTangle.ofParam ((hc k).comp_diffeotopy hΨ h11) (σ k) :=
      Subtype.ext (Prod.ext (e₁.trans (TangleStack.bandSystemSet_comp _ _ _).symm)
        (e₂.trans ((hc k).bandEnds_comp_diffeotopy hΨ h11 (σ k)).symm))
    exact ⟨γ, T', hβ.trans _ _ _ hγ, hT', hi.trans (e ▸ h₁.symm)⟩
  have hQ := isProfile_cube (k := 1 / 3) (by norm_num) le_rfl
  refine ⟨α 0, αA, αB, hmv 0 (.refl _), hmv 1 ?_, hmv 2 ?_, htriple⟩
  · rw [OtherBridge.smoothingModelA_eq, smoothingModel_eq_profileModel] at hA
    exact isIsotopic_of_profiles hψo.isPlaneChartMap hK (.inl rfl) isProfile_bendExcess hQ hA
      (hα' 1)
  · rw [OtherBridge.smoothingModelB_eq, smoothingModel_eq_profileModel] at hB
    exact isIsotopic_of_profiles hψo.isPlaneChartMap hK (.inr rfl) isProfile_bendExcess hQ hB
      (hα' 2)

end Published2.Links.StatedTangle
