/-
A loop round a row of strands, with coefficients that do not depend on the 3-manifold.
-/
import Canon.Bridge.Proofs.Export.Skein.PlanarNegligible

/-!
# A loop round a row of strands

In coordinates of an oriented 3-manifold let a framed link run as a row of parallel strands, and
let one more component be a loop round the row.  The class of this link is the eigenvalue of the
loop times the class of the row plus a combination of the classes of links which have flat tangles
in the place of the row.  The coefficients depend on the positions of the strands alone, neither on
the 3-manifold nor on the rest of the link.

Seen from its last strand the row lies to one side of the axis of the loop, where the loop is the
sum over the states of its crossings with the strands; a state other than the row itself narrows at
some level, so its matching is not the straight one.

## Main results

* `FurtherNotions.PointAction.exists_row_coefficients`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff
open Canon (FramedLink ManifoldOrientation SkeinModule PlanarMatching)
open Canon.Skein (IsPositiveEmbedding IsPlanarTangle)
open Canon.Skein.BoxAlgebra
open Canon.Skein.LineKink (Space)
open Canon.Skein.Encircling
open Export.PlanarNegligible

universe u

namespace FurtherNotions.PointAction

/-- The tangle of a state with a turn joins the ends of the row in another way than the row. -/
theorem exists_turnMatching {k : ℕ} {δ : ℝ} {y : Fin (k + 1) → ℝ} (hy : IsRow δ y)
    (z : TurnState k) :
    ∃ (D : PlanarMatching (k + 2) (k + 2)) (c : ℕ), D ≠ PlanarMatching.id _ ∧
      IsPlanarTangle (Fin.snoc y 0) (Fin.snoc y 0) (-1) 1
        (statePlane z.1.1 δ y z.1.2 ∩ {P | P.2 ∈ Icc (-1) 1}) D c := by
  obtain ⟨l, i, T₁, T₂, D₁, D₂, c₁, c₂, hl, h₁, h₂, -, hT⟩ :=
    hy.exists_narrow_state z.1.1 z.1.2 <| by
      by_contra! h
      exact z.2 (forall_isGraphState_iff.1 h)
  have hδ := hy.pos
  obtain ⟨hl₁, hl₂⟩ := abs_lt.1 (lt_sub_iff_add_lt.2 hl)
  have hi : Injective (y ∘ i.succAbove) := hy.injective.comp Fin.succAbove_right_injective
  have h := ((h₁.stack (by linarith) (by linarith) hi (isPlanarTangle_segments hi
    (show l - δ / 8 < l + δ / 8 by linarith))).stack (by linarith) (by linarith) hi h₂)
  have hl' : {P : ℝ × ℝ | |P.2 - l| ≤ δ / 8 ∧ ∃ j, P.1 = y (i.succAbove j)} =
      ⋃ j, Canon.Skein.graphPiece (fun _ => (y ∘ i.succAbove) j) (l - δ / 8) (l + δ / 8) := by
    ext P
    refine Iff.trans (and_congr_left' (abs_le.trans ?_)) mem_segments.symm
    exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rw [hT, hl']
  exact ⟨_, _, PlanarMatching.comp_ne_id_of_lt (D₁.comp (PlanarMatching.id k)) D₂ (by omega), h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- A loop round a row of at least two strands is a combination of the row and of flat tangles with
other matchings, the same one in all 3-manifolds. -/
theorem exists_turn_coefficients {K : Type*} [CommRing K] (A : Kˣ) {k : ℕ} {x : Fin (k + 2) → ℝ}
    (hx : StrictMono x) (hxs : ∀ i, |x i| < 1 / 16) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → K) (D : ι → PlanarMatching (k + 2) (k + 2)) (c : ι → ℕ),
      (∀ i, D i ≠ PlanarMatching.id _) ∧
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
        (o : ManifoldOrientation I M) (φ : Space → M) (L₀ X : FramedLink I M),
        IsPositiveEmbedding o φ → IsPlanarOver φ L₀ (rowLines x) →
        HoldsInBox φ (offBox φ L₀) (loopedRow x {0}) X →
        ∃ L : ι → FramedLink I M, (∀ i, CarriesMatching φ L₀ x (D i) (c i) (L i)) ∧
          SkeinModule.mk o K A X = loopEigen A (k + 2) • SkeinModule.mk o K A L₀ +
            ∑ i, a i • SkeinModule.mk o K A (L i) := by
  set v := x (Fin.last _)
  obtain ⟨δ, hδ, hδs, hgap⟩ := exists_width hx
  have hb := fun i => abs_lt.1 (hxs i)
  have hy : IsRow δ fun i : Fin (k + 1) => x i.castSucc - v :=
    { pos := hδ
      small := hδs
      mem := fun j => ⟨by linarith [(hb j.castSucc).1, (hb (Fin.last _)).2],
        sub_neg.2 (hx j.castSucc_lt_last)⟩
      gap := fun i j h => by linarith [hgap _ _ (Fin.castSucc_lt_castSucc_iff.2 h)]
      below := fun j => by linarith [hgap _ _ j.castSucc_lt_last] }
  set y := fun i : Fin (k + 1) => x i.castSucc - v
  have hxy : x = fun i => (Fin.snoc y 0 : Fin (k + 2) → ℝ) i + v :=
    funext (Fin.lastCases (by simp [v]) fun i => by simp [y])
  choose D c hD hT using exists_turnMatching hy
  refine ⟨TurnState k, inferInstance, fun z => stateCoef A z.1.1 z.1.2, D, c, hD,
    fun M _ _ _ _ o φ L₀ X hφ h₀ hX => ?_⟩
  have hv : |v| ≤ 1 / 16 := (hxs _).le
  have hy4 : ∀ i, |(Fin.snoc y 0 : Fin (k + 2) → ℝ) i| ≤ 1 / 4 := fun i => by
    rw [← add_sub_cancel_right ((Fin.snoc y 0 : Fin (k + 2) → ℝ) i) v, ← congrFun hxy i]
    exact (abs_sub _ _).trans (by linarith [hxs i])
  have hrow := fun τ K => holdsInBox_rowShift_loopedRow (C := offBox φ L₀) (L := K) hφ hv hy4 τ
  rw [← hxy] at hrow
  obtain ⟨L, hL, h⟩ := hy.exists_loop_states (isPositiveEmbedding_comp_rowShift hφ hv) A
    ((hrow _ _).2 hX)
    ((hrow _ _).2 ((h₀.holdsInBox hφ.1.injective).congr (by simp [loopedRow_eq])))
  refine ⟨L, fun z => ?_, sub_eq_iff_eq_add'.1 h⟩
  have hz := (hT z).image_shiftPlane hv hy4 hy4
  rw [← hxy] at hz
  have hw : ∀ P ∈ statePlane z.1.1 δ y z.1.2 ∩ {P | P.2 ∈ Icc (-1) 1}, |P.1| ≤ 1 / 2 :=
    fun P hP => hy.abs_fst_of_mem_statePlane hP.1
  refine carriesMatching_of_holdsInBox hφ.1.injective h₀ hz ?_
    (fun i => (hxs i).trans (by norm_num)) (.of_rowShift_planarLift hφ hv
      (fun P hP => (hw P hP).trans_lt (by norm_num)) ((hL z).congr
        (inBox_planarLift_congr fun P _ hP => ⟨fun h => ⟨h, abs_le.1 hP.le⟩, fun h => h.1⟩)))
  rintro _ ⟨P, hP, rfl⟩
  exact (abs_shiftPlane_le hv P).trans_lt (by linarith [hw P hP])

/-- **A loop round a row.** In coordinates of an oriented 3-manifold a loop round a planar row is a
combination of links with flat tangles in the place of the row, one for each matching; the
coefficient of the row itself is the eigenvalue of the loop.  The coefficients are the same for all
3-manifolds.  For at most one strand the parameter is arbitrary. -/
theorem exists_row_coefficients (hE : finrank ℝ E = 3) {K : Type*} [Field K] (A : Kˣ) {n : ℕ}
    (hA : n ≤ 1 ∨ (A : K) ^ 2 + ((A⁻¹ : Kˣ) : K) ^ 2 ≠ 0) {x : Fin n → ℝ} (hx : StrictMono x)
    (hxs : ∀ i, |x i| < 1 / 16) :
    ∃ ℓ : PlanarMatching n n → K, ℓ (PlanarMatching.id n) = loopEigen A n ∧
      ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
        (o : ManifoldOrientation I M) (φ : Space → M) (X : FramedLink I M)
        (L : PlanarMatching n n → FramedLink I M), IsPositiveEmbedding o φ →
        IsPlanarOver φ (L (PlanarMatching.id n)) (rowLines x) →
        HoldsInBox φ (offBox φ (L (PlanarMatching.id n))) (loopedRow x {0}) X →
        (∀ D, CarriesMatching φ (L (PlanarMatching.id n)) x D 0 (L D)) →
        SkeinModule.mk o K A X = ∑ D, ℓ D • SkeinModule.mk o K A (L D) := by
  classical
  obtain hn | ⟨k, rfl⟩ : n ≤ 1 ∨ ∃ k, n = k + 2 := by
    obtain h | h := le_or_gt n 1
    exacts [.inl h, .inr ⟨n - 2, by omega⟩]
  · have hid : ∀ D : PlanarMatching n n, D = PlanarMatching.id n := fun D => by
      by_contra h
      obtain ⟨j, j', hj, -⟩ := PlanarMatching.exists_adjacent_of_ne_id D h
      omega
    let : Unique (PlanarMatching n n) := ⟨⟨_⟩, hid⟩
    refine ⟨fun _ => loopEigen A n, rfl, fun M _ _ _ _ o φ X L hφ h₀ hX _ => ?_⟩
    obtain ⟨ι, _, _, T, D, _, hT, h⟩ := exists_loop_expansion o A x hx hxs
    have : IsEmpty ι := ⟨fun i => (hT i).2.2 (hid _)⟩
    obtain ⟨_, -, h⟩ := h φ hφ _ X _ hX
      ((h₀.holdsInBox hφ.1.injective).congr (by simp [loopedRow_eq]))
    rw [Fintype.sum_unique]
    exact sub_eq_zero.1 (h.trans (Finset.sum_of_isEmpty _))
  · set δ := -(A : K) ^ 2 - ((A⁻¹ : Kˣ) : K) ^ 2 with hδA
    have hδ : δ ≠ 0 := fun h => hA.elim (by omega) fun hA => hA (by linear_combination -h)
    obtain ⟨ι, _, a, D, c, hD, h⟩ := exists_turn_coefficients.{u} I A hx hxs
    refine ⟨Pi.single (PlanarMatching.id _) (loopEigen A (k + 2)) +
      ∑ i, Pi.single (D i) (a i * δ ^ c i), ?_, fun M _ _ _ _ o φ X L hφ h₀ hX hL => ?_⟩
    · rw [Pi.add_apply, Pi.single_eq_same, Finset.sum_apply,
        Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (hD i).symm _, add_zero]
    obtain ⟨val, hval⟩ := exists_isPlanarValue (A := A) (o := o) hE hδA hδ hφ h₀
      (fun i => (hxs i).trans (by norm_num)) hx
    obtain ⟨Y, hY, h⟩ := h M o φ _ X hφ h₀ hX
    have hY' : ∀ i, SkeinModule.mk o K A (Y i) = δ ^ c i • SkeinModule.mk o K A (L (D i)) :=
      fun i => by rw [hval _ _ _ (hY i), hval _ _ _ (hL (D i)), pow_zero, one_smul]
    simp [h, hY', add_smul, Finset.sum_smul, Finset.sum_add_distrib, smul_smul, Pi.single_apply,
      ite_smul, Finset.sum_comm (s := Finset.univ (α := PlanarMatching (k + 2) (k + 2)))]

end FurtherNotions.PointAction

end
