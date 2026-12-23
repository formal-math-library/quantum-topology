/-
The coordinates of a smooth family of positive representations in PGL₂(ℝ) are smooth.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.SmoothCell
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.SmoothFlag
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.Coordinates

/-!
# Smoothness of the coordinates in `PGL₂(ℝ)`

Along a smooth family of positive representations in `PGL₂(ℝ)` the positive maps are smooth at
every endpoint, as its image is an attracting line.  So the coordinates of the polygon and the
twist, which are logarithms of cross-ratios, are smooth.  The family may be given on a set `R`
only: the coordinates then extend smoothly.

## Main statements

* `FurtherTheory.Faithful.exists_contDiffAt_readCoord`: the coordinates of the polygon.
* `FurtherTheory.Faithful.exists_contDiffAt_twistCoord`: the twist.
-/

open Matrix FockGoncharov GarsideBaxter.DonaldsonThomas GarsideBaxter.HigherTeichmuller
open scoped ContDiff MatrixGroups Topology LinearAlgebra.Projectivization

noncomputable section

namespace FurtherTheory.Faithful

/-- Functions with finitely many components that extend smoothly extend smoothly together. -/
theorem exists_contDiffAt_pi {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {R : Set E} {z : E} {φ : E → ι → ℝ}
    (h : ∀ i, ∃ T : E → ℝ, ContDiffAt ℝ ∞ T z ∧ ∀ᶠ y in 𝓝[R] z, φ y i = T y) :
    ∃ T : E → ι → ℝ, ContDiffAt ℝ ∞ T z ∧ ∀ᶠ y in 𝓝[R] z, φ y = T y := by
  choose T hT he using h
  refine ⟨fun y i => T i y, contDiffAt_pi.2 hT, ?_⟩
  filter_upwards [Filter.eventually_all.2 he] with y hy using funext hy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E} {z : E} {r : ℕ}
  {M : PolygonModel r} {f : E → CellGroup r →* RealPGL 2} {Ψ : E → ℙ ℝ (Fin 2 → ℝ) → RealFlag 2}
  (hΨ : ∀ y, IsPositiveMapOf M.hol (f y) (Ψ y))
  (hf : ∀ γ, SmoothClassOn R {z} fun y => pglHom (f y) γ) (hz : z ∈ R)
  {C : Set SL(2, ℝ)} (hC : IsCompact C)
  (hcov : ∀ e : SL(2, ℝ), ∃ (γ : CellGroup r) (N : SL(2, ℝ)),
    (N : PSL(2, ℝ)) = M.hol γ ∧ N⁻¹ * e ∈ C)
  (htf : ∀ γ : CellGroup r, IsOfFinOrder γ → γ = 1)
include hΨ hf hz hC hcov htf

/-- The flag of a vertex is smooth. -/
theorem smoothFlagAt_vertex (j : Fin (4 * r + 6)) :
    SmoothFlagAt R z fun y => Ψ y (M.vertex j) := by
  obtain ⟨γ, hγ, ha⟩ := mem_geodesicEndpoints_iff.1 (M.vertex_mem j)
  obtain ⟨-, -, b, -, -, -, hb, -⟩ := exists_axis_of_ne_one M.isDiscreteFaithful hC hcov htf hγ
  refine smoothFlagAt_attracting (hf γ) hz fun y _ => ?_
  obtain ⟨P, -, d, hP, -, -, hd, -, hanti⟩ := (hΨ y).exists_axisClass hC hcov htf ha hb
  exact ⟨P, d, hP, hd, hanti⟩

/-- **The coordinates of the polygon are smooth.** -/
theorem exists_contDiffAt_readCoord :
    ∃ T : E → CellCoord r 2, ContDiffAt ℝ ∞ T z ∧
      ∀ᶠ y in 𝓝[R] z, readCoord (Ψ y ∘ M.vertex) (pglHom (f y)) = T y := by
  have hv := smoothFlagAt_vertex hΨ hf hz hC hcov htf
  refine exists_contDiffAt_pi ?_
  rintro (⟨-, w⟩ | ⟨e, k⟩)
  · exact isEmptyElim w
  obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.1 k.isLt)
  set q := edgeSide (r := r) (e, false)
  have hpos : ∀ y, 0 < edgeCoordinate (sideQuad (Ψ y ∘ M.vertex)
      (sideJump (fun j => pglHom (f y) (sidePairing j)) q) q) 1 := fun y =>
    edgeCoordinate_sideQuad_pos (hΨ y).isPositiveTuple_vertices (hΨ y).isPositiveTuple_sideQuad q
      one_pos one_lt_two
  have hjump : SmoothClassOn R {z} fun y =>
      sideJump (fun j => pglHom (f y) (sidePairing j)) q := by
    unfold sideJump
    rcases sideEdge q with ⟨d | j, _ | _⟩
    exacts [SmoothClassOn.const R _ 1, SmoothClassOn.const R _ 1, hf _, hf _]
  obtain ⟨T, hT, hTe⟩ := exists_contDiffAt_edgeCoordinate
    (F := fun i y => sideQuad (Ψ y ∘ M.vertex)
      (sideJump (fun j => pglHom (f y) (sidePairing j)) q) q i) (fun i => by
        fin_cases i
        exacts [hv _, hjump.inv.smul (hv _), hv _, hv _]) hz (hpos z).ne'
  refine ⟨fun y => Real.log (T y), hT.log ?_, hTe.mono fun y hy => congrArg Real.log hy⟩
  rw [← hTe.self_of_nhdsWithin hz]
  exact (hpos z).ne'

/-- **The twist is smooth.** -/
theorem exists_contDiffAt_twistCoord :
    ∃ T : E → Fin (2 - 1) → ℝ, ContDiffAt ℝ ∞ T z ∧
      ∀ᶠ y in 𝓝[R] z, twistCoord (Ψ y ∘ M.vertex) (pglHom (f y)) = T y := by
  have hv := smoothFlagAt_vertex hΨ hf hz hC hcov htf
  have key := fun y => (hΨ y).exists_conj_cellHom two_pos hC hcov htf
  have hframe : ∀ a b c : Fin (4 * r + 6), (∀ y, IsGenericTriple
      ![Ψ y (M.vertex a), Ψ y (M.vertex b), Ψ y (M.vertex c)]) → SmoothClassOn R {z} fun y =>
        projFrame ![Ψ y (M.vertex a), Ψ y (M.vertex b), Ψ y (M.vertex c)] := by
    intro a b c hgen
    have e : ∀ y, ![Ψ y (M.vertex a), Ψ y (M.vertex b), Ψ y (M.vertex c)] =
        fun i => Ψ y (M.vertex (![a, b, c] i)) := fun y => by
      funext i
      fin_cases i <;> rfl
    simp only [e] at hgen ⊢
    exact smoothClassOn_projFrame (fun i => hv _) hz fun y _ => hgen y
  have hK : ({z} : Set E) ⊆ R := Set.singleton_subset_iff.2 hz
  obtain ⟨A, hA⟩ : SmoothClassOn R {z} fun y => twistElement (Ψ y ∘ M.vertex) (pglHom (f y)) :=
    ((SmoothClassOn.eigenFrame (hframe _ _ _ fun y => (hΨ y).isGenericTriple_marked.2)
      (hf _).inv hK fun y _ => (key y).2.1).mul (hf _)).mul
      (SmoothClassOn.eigenFrame (hframe _ _ _ fun y => (hΨ y).isGenericTriple_marked.1)
        (hf _).inv hK fun y _ => (key y).1).inv
  obtain ⟨hA, he⟩ := hA z rfl
  replace he : ∀ᶠ y in 𝓝[R] z, ProjGenLinGroup.mk (A y) =
    twistElement (Ψ y ∘ M.vertex) (pglHom (f y)) := he
  refine exists_contDiffAt_pi fun k => ?_
  obtain rfl : k = 0 := Fin.ext (Nat.lt_one_iff.1 k.isLt)
  have hpos : 0 < -((A z).1 0 1 / (A z).1 1 0) := by
    obtain ⟨s, hs, hse⟩ := (key z).2.2.1
    have h1 := antiRatio_crossClass (K := ℝ) (fun a ha ham => (hs a ha ham).ne') one_pos one_lt_two
    rw [← hse, ← he.self_of_nhdsWithin hz, antiRatio_mk _ one_pos one_lt_two] at h1
    have h2 := hs 1 one_pos one_lt_two
    rw [← h1] at h2
    exact h2
  refine ⟨fun y => Real.log (-((A y).1 0 1 / (A y).1 1 0)),
    (((hA 0 1).div (hA 1 0) fun h => ?_).neg).log hpos.ne', he.mono fun y hy => ?_⟩
  · rw [h, div_zero, neg_zero] at hpos
    exact hpos.false
  · exact (congrArg (fun A => Real.log (antiRatio A 1)) hy.symm).trans
      (congrArg Real.log (antiRatio_mk _ one_pos one_lt_two))

end FurtherTheory.Faithful
