/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.CancelCuts
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.MeridianRank
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.NestedSquares

/-!
# Two points are made beside a third one, and it is cancelled with its neighbour

On the sphere with marked points of a meridian, two points are made beside the point of a third
label, and this point is cancelled with its neighbour.  All this happens in a disc, so up to a
factor the third point has moved along the meridian.

## Main result

* `LevelVacua.exists_cancel_eq_smul`: the factor is a product of functions of one label each.
-/

noncomputable section

open BordismB BordismB.MarkedSurface BordismB.SphereTorus Set
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)
open scoped TensorProduct

namespace LevelVacua

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The three points of the sphere which caps a disc with two marked points. -/
theorem exists_numbering_sphere (κ : CapModel) {z₀ z₁ : E2} (h₀ : ‖z₀‖ < 1) (h₁ : ‖z₁‖ < 1)
    (h : z₀ ≠ z₁) {P : Finset E2} (hP : ∀ x, x ∈ P ↔ x = z₁ ∨ x = z₀) :
    ∃ ε : Fin 3 ≃ (κ.sphere P).points, (ε 0).1 = κ.opening z₀ ∧ (ε 1).1 = κ.opening z₁ ∧
      ε 2 = κ.point P := by
  have m₀ := mem_ball_zero_iff.2 h₀
  have m₁ := mem_ball_zero_iff.2 h₁
  have n₀ : κ.opening z₀ ≠ standardPoint 1 0 := κ.bijOn_opening.mapsTo m₀
  have n₁ : κ.opening z₁ ≠ standardPoint 1 0 := κ.bijOn_opening.mapsTo m₁
  have n : κ.opening z₀ ≠ κ.opening z₁ := fun e => h (κ.bijOn_opening.injOn m₀ m₁ e)
  let f : Fin 3 → (κ.sphere P).points :=
    ![⟨_, κ.mem_points_sphere.2 (Or.inr ⟨_, (hP _).2 (Or.inr rfl), rfl⟩)⟩,
      ⟨_, κ.mem_points_sphere.2 (Or.inr ⟨_, (hP _).2 (Or.inl rfl), rfl⟩)⟩, κ.point P]
  refine ⟨Equiv.ofBijective f ⟨fun i j hij => ?_, fun ⟨y, hy⟩ => ?_⟩, rfl, rfl, rfl⟩
  · have hij' := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j
    exacts [rfl, (n hij').elim, (n₀ hij').elim, (n hij'.symm).elim, rfl, (n₁ hij').elim,
      (n₀ hij'.symm).elim, (n₁ hij'.symm).elim, rfl]
  · rcases κ.mem_points_sphere.1 hy with rfl | ⟨x, hx, rfl⟩
    · exact ⟨2, rfl⟩
    · rcases (hP x).1 hx with rfl | rfl
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩]

/-- The points of a sphere with four marked points: one of them is set apart. -/
theorem exists_numbering_pair {t r : ℝ} (ht : t ∈ Ioo 0 1) (hr : r ∈ Ioo 0 1) (h : t ≠ r)
    {M : Finset ℝ} (hM : M = {t, r}) : ∃ w : Option (Fin 3) ≃ (meridianSphere M).points,
      ∀ k, (w k).1 = sphPt !₂[k.elim t ![0, r, 1], 1 / 2] := by
  refine exists_numbering_meridianSphere (fun k : Option (Fin 3) => k.elim t ![0, r, 1]) ?_ ?_ ?_
  · rintro (_ | i) (_ | j) e
    · rfl
    · fin_cases j
      exacts [(ht.1.ne' e).elim, (h e).elim, (ht.2.ne e).elim]
    · fin_cases i
      exacts [(ht.1.ne e).elim, (h e.symm).elim, (ht.2.ne' e).elim]
    · fin_cases i <;> fin_cases j
      exacts [rfl, (hr.1.ne e).elim, (zero_ne_one e).elim, (hr.1.ne' e).elim, rfl,
        (hr.2.ne e).elim, (one_ne_zero e).elim, (hr.2.ne' e).elim, rfl]
  · rintro (_ | i)
    · exact ⟨ht.1.le, ht.2.le⟩
    · fin_cases i
      exacts [⟨le_rfl, zero_le_one⟩, ⟨hr.1.le, hr.2.le⟩, ⟨zero_le_one, le_rfl⟩]
  · intro s
    subst hM
    constructor
    · rintro ⟨_ | i, rfl⟩
      · exact Or.inr (by simp)
      · fin_cases i
        exacts [Or.inl (Or.inl rfl), Or.inr (by simp), Or.inl (Or.inr rfl)]
    · rintro ((rfl | rfl) | h)
      · exact ⟨some 0, rfl⟩
      · exact ⟨some 2, rfl⟩
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact ⟨none, rfl⟩
        · exact ⟨some 1, (Finset.mem_singleton.1 h).symm⟩

/-- **The cuts along a square and along the large square.**  The sphere which caps the large square
is glued from the spheres which cap the two squares, and the collapses agree. -/
theorem exists_square_cuts {κ : CapModel} {φ : CapChart (meridianSphere ∅)}
    (hφ : ∀ x, φ.toFun x = sphPt (squareChart 0 1 16 x)) {a b t r : ℝ} (ha : 0 ≤ a)
    (ha' : a ≤ 1 / 3) (hb : b = a + 2 / 3) (ht : t = a + 1 / 3) (hr : r ∈ Icc (1 / 6) (5 / 6))
    (hr' : r ∉ Ioo a b)
    {M Y : Finset ℝ} (hM : M = {t, r}) {p : (meridianSphere M).points} {k : _}
    {H : ((meridianSphere M).union (κ.sphere innerPair)).Glueing (sumInl _ _ p)
      (sumInr _ _ (κ.point innerPair)) k (meridianSphere Y)}
    (hH : IsDiscCut κ a b 1 H) {P₃ : Finset E2}
    (hP₃ : ∀ x, x ∈ P₃ ↔ (x = axisPoint (a + 1 / 6) ∨ x = axisPoint (a + 1 / 2)) ∨ x = axisPoint r)
    {y : Fin 3 ≃ (meridianSphere {1 / 2}).points}
    (hy : ∀ k, (y k).1 = sphPt !₂[(![0, 1 / 2, 1] : Fin 3 → ℝ) k, 1 / 2])
    {w : Option (Fin 3) ≃ (meridianSphere M).points}
    (hw : ∀ k, (w k).1 = sphPt !₂[k.elim t ![0, r, 1], 1 / 2]) :
    ∃ (P : Finset E2) (ε : Fin 3 ≃ (κ.sphere P).points) (k₁ : _)
      (J : ((meridianSphere {1 / 2}).union (κ.sphere P)).Glueing (sumInl _ _ (y 1))
        (sumInr _ _ (κ.point P)) k₁ (meridianSphere M)) (k₂ : _)
      (K : ((κ.sphere P).union (κ.sphere innerPair)).Glueing (sumInl _ _ (ε 1))
        (sumInr _ _ (κ.point innerPair)) k₂ (κ.sphere P₃)), ε 2 = κ.point P ∧
      (∀ k, J.collapse (w k) = k.elim (Sum.inr (ε 1).1) fun k =>
        if k = 1 then Sum.inr (ε 0).1 else Sum.inl (y k).1) ∧
      K.collapse (κ.point P₃) = Sum.inl (ε 2).1 ∧
      ∀ z ∉ φ.toFun '' Metric.sphere 0 1,
        Equiv.sumAssoc _ _ _ (Sum.map J.collapse id (H.collapse z)) =
          Sum.map id K.collapse (φ.collapse κ z) := by
  subst hb ht hM
  have ht : a + 1 / 3 ∈ Icc (1 / 6 : ℝ) (5 / 6) := ⟨by linarith, by linarith⟩
  have h01 : ∀ {t : ℝ}, t ∈ Icc (1 / 6) (5 / 6) → t ∈ Ioo 0 1 := fun h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have hs : ∀ {t : ℝ}, t ∈ Icc (1 / 6) (5 / 6) → φ.toFun (axisPoint t) = sphPt !₂[t, 1 / 2] :=
    fun h => (hφ _).trans (congrArg sphPt (squareChart_axisPoint (h01 h)))
  have hne : axisPoint r ≠ axisPoint (a + 1 / 3) := fun e => by
    have := eq_of_sphPt_eq_sphPt (h01 hr).1.le (h01 hr).2.le (h01 ht).1.le (h01 ht).2.le
      ((hs hr).symm.trans ((congrArg φ.toFun e).trans (hs ht)))
    exact hr' (this ▸ ⟨by linarith, by linarith⟩)
  classical
  let P : Finset E2 := {axisPoint (a + 1 / 3), axisPoint r}
  have hP : ∀ x, x ∈ P ↔ x = axisPoint (a + 1 / 3) ∨ x = axisPoint r := by simp [P]
  obtain ⟨ε, h0, h1, h2⟩ :=
    exists_numbering_sphere κ (axisPoint_mem hr).1 (axisPoint_mem ht).1 hne hP
  obtain ⟨-, N, ψ₀, hψ₀, hc, -⟩ := hH
  obtain ⟨ψ, hψ⟩ := exists_meridianDisc (M := ∅) ha (by linarith : a < a + 2 / 3) (by linarith)
    one_pos (by simp)
  obtain ⟨k₂, K, hK, hK'⟩ := exists_nested_square κ hφ ha ha' hψ hr hr' hP hP₃ h1
  obtain ⟨k₁, J, hJ, -⟩ := exists_meridianSphereGlueing κ (M := ∅) (M₁ := {1 / 2})
    (M₂ := {a + 1 / 3, r}) le_rfl one_pos le_rfl (by norm_num) hφ (P := P) (fun x hx => by
      rcases (hP x).1 hx with rfl | rfl
      exacts [axisPoint_mem ht, axisPoint_mem hr]) (by norm_num)
    (by simp only [P, Finset.image_insert, Finset.image_singleton, Finset.empty_union,
      squareChart_axisPoint (h01 hr), squareChart_axisPoint (h01 ht)]; rfl)
    (p := y 1) ((hy 1).trans (congrArg (fun t : ℝ => sphPt !₂[t, 1 / 2]) (by norm_num)))
  have hJ₁ : ∀ {t : ℝ} (h : t ∈ Icc (1 / 6) (5 / 6)),
      J.collapse (sphPt !₂[t, 1 / 2]) = Sum.inr (κ.opening (axisPoint t)) := fun h => by
    rw [hJ, ← hs h]
    exact φ.collapse_of_lt_one κ (axisPoint_mem h).1
  have hJ₂ : ∀ {t : ℝ} (h : t = 0 ∨ t = 1),
      J.collapse (sphPt !₂[t, 1 / 2]) = Sum.inl (sphPt !₂[t, 1 / 2]) := fun h => by
    rw [hJ]
    refine φ.collapse_of_notMem κ ?_
    rintro ⟨x, hx, e⟩
    refine φ.notMem_points x hx (mem_points_meridianSphere.2 (Or.inl ?_))
    rw [e]
    exact h.imp (fun h => sphPt_of_fst_eq_zero h) fun h => sphPt_of_fst_eq_one h
  refine ⟨P, ε, k₁, J, k₂, K, h2, fun k => ?_, hK.trans ?_, fun z hz => ?_⟩
  · rw [hw]
    rcases k with _ | k
    · exact (hJ₁ ht).trans (congrArg Sum.inr h1.symm)
    fin_cases k
    · exact (hJ₂ (Or.inl rfl)).trans (congrArg Sum.inl (hy 0).symm)
    · exact (hJ₁ hr).trans (congrArg Sum.inr h0.symm)
    · exact (hJ₂ (Or.inr rfl)).trans (congrArg Sum.inl (hy 2).symm)
  · exact congrArg Sum.inl (congrArg Subtype.val h2.symm)
  · refine Eq.trans ?_ (hK' z hz)
    have e := (collapse_eq_of_carry ψ₀ ψ κ (g := id) (U := univ) (fun x => (hψ x).trans
      (hψ₀ x).symm) (fun _ => mem_univ _) (injOn_id _) (mem_univ z)).1
    rw [hJ, hc]
    exact congrArg (fun v => Equiv.sumAssoc _ _ _ (Sum.map (φ.collapse κ) id v))
      ((congrFun Sum.map_id_id _).symm.trans e.symm)

variable {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)
  {κ : CapModel} {l l' : Λ → (κ.sphere innerPair).points → Λ}

/-- **Two points are made beside a third one, and it is cancelled with its neighbour**: all
this happens in a disc, so it is a number. -/
theorem exists_cancel_eq_smul (hV : HasSymmetricUnion V)
    {p : (meridianSphere {1 / 6, 2 / 3}).points} {p' : (meridianSphere {1 / 3, 5 / 6}).points}
    {k₁ : _} {G : ((meridianSphere {1 / 2}).union (meridianSphere {1 / 2})).Glueing
      (sumInl _ _ (northPoint 0 _ _)) (sumInr _ _ (southPoint 0 _ _)) k₁
      (meridianSphere {1 / 6, 2 / 3})}
    {k₂ : _} {H : ((meridianSphere {1 / 6, 2 / 3}).union (κ.sphere innerPair)).Glueing
      (sumInl _ _ p) (sumInr _ _ (κ.point innerPair)) k₂ (meridianSphere {1 / 6, 1 / 2, 5 / 6})}
    {k₃ : _} {H' : ((meridianSphere {1 / 3, 5 / 6}).union (κ.sphere innerPair)).Glueing
      (sumInl _ _ p') (sumInr _ _ (κ.point innerPair)) k₃ (meridianSphere {1 / 6, 1 / 2, 5 / 6})}
    {k₄ : _} {G' : ((meridianSphere {1 / 2}).union (meridianSphere {1 / 2})).Glueing
      (sumInl _ _ (northPoint 0 _ _)) (sumInr _ _ (southPoint 0 _ _)) k₄
      (meridianSphere {1 / 3, 5 / 6})}
    (hG : IsParallelCut (1 / 3) G) (hH : IsDiscCut κ (1 / 3) 1 1 H)
    (hH' : IsDiscCut κ 0 (2 / 3) 1 H') (hG' : IsParallelCut (2 / 3) G')
    {b : ∀ x, V.obj (meridianLabeled {1 / 2} x (fun _ => LabelSet.one) (LabelSet.dual x))}
    (hb : ∀ x, b x ≠ 0) (t : ∀ a, V.obj (Labeled.mk _ (l a)))
    (τ : ∀ a, Module.Dual ℂ (V.obj (Labeled.mk _ (l' a)))) :
    ∃ f g h : Λ → ℂ, (∀ x, g x ≠ 0) ∧ (∀ x, h x ≠ 0) ∧
      ∀ (a x y : Λ) (m₁ : (meridianSphere {1 / 6, 2 / 3}).points → Λ)
        (m : (meridianSphere {1 / 6, 1 / 2, 5 / 6}).points → Λ)
        (m₂ : (meridianSphere {1 / 3, 5 / 6}).points → Λ)
        (h₁ : IsPairLabelling
          (A := meridianLabeled {1 / 2} x (fun _ => LabelSet.one) (LabelSet.dual x))
          (B := meridianLabeled {1 / 2} y (fun _ => a) (LabelSet.dual x))
          (Z := Labeled.mk _ m₁) G)
        (h₂ : IsPairLabelling (A := Labeled.mk _ m₁) (B := Labeled.mk _ (l a))
          (Z := Labeled.mk _ m) H)
        (h₃ : IsPairLabelling (A := Labeled.mk _ m₂) (B := Labeled.mk _ (l' a))
          (Z := Labeled.mk _ m) H')
        (h₄ : IsPairLabelling (A := meridianLabeled {1 / 2} y (fun _ => a) (LabelSet.dual x))
          (B := meridianLabeled {1 / 2} y (fun _ => LabelSet.one) (LabelSet.dual y))
          (Z := Labeled.mk _ m₂) G')
        (u : V.obj (meridianLabeled {1 / 2} y (fun _ => a) (LabelSet.dual x))),
        TensorProduct.rid ℂ _ ((τ a).lTensor _ (pairComponent V h₃
          (pairEmbedding V h₂ (pairEmbedding V h₁ (b x ⊗ₜ u) ⊗ₜ t a)))) =
          (f a * h y * g x) • pairEmbedding V h₄ (u ⊗ₜ b y) := by
  obtain ⟨y, hy⟩ := exists_numbering_meridianSphere (M := {1 / 2}) (![0, 1 / 2, 1] : Fin 3 → ℝ)
    (fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h)
    (fun i => by fin_cases i <;> norm_num) fun t => by simp [or_comm, or_left_comm, or_assoc]
  obtain ⟨w, hw⟩ := exists_numbering_pair (t := 2 / 3) (r := 1 / 6) (M := {1 / 6, 2 / 3})
    (by norm_num) (by norm_num) (by norm_num) (Finset.pair_comm _ _)
  obtain ⟨w', hw'⟩ := exists_numbering_pair (t := 1 / 3) (r := 5 / 6) (M := {1 / 3, 5 / 6})
    (by norm_num) (by norm_num) (by norm_num) rfl
  obtain ⟨φ, hφ⟩ := exists_meridianDisc (M := ∅) le_rfl one_pos le_rfl
    (by norm_num : (0 : ℝ) < 16) (by simp)
  classical
  let P₃ : Finset E2 := {axisPoint (1 / 6), axisPoint (1 / 2), axisPoint (5 / 6)}
  have hP₃ : ∀ x, x ∈ P₃ ↔ x = axisPoint (1 / 6) ∨ x = axisPoint (1 / 2) ∨ x = axisPoint (5 / 6) :=
    by simp [P₃]
  obtain ⟨P, ε, k₅, J, k₈, K, hε, hJ, hK, hc⟩ := exists_square_cuts hφ (t := 2 / 3) (r := 1 / 6)
    (P₃ := P₃) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Finset.pair_comm _ _) hH (fun x => by
      rw [hP₃, show (1 / 3 + 1 / 6 : ℝ) = 1 / 2 by norm_num,
        show (1 / 3 + 1 / 2 : ℝ) = 5 / 6 by norm_num, or_comm]) hy hw
  obtain ⟨P', ε', k₆, J', k₉, K', hε', hJ', hK', hc'⟩ := exists_square_cuts hφ (t := 1 / 3)
    (r := 5 / 6) (P₃ := P₃) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rfl hH' (fun x => by rw [hP₃, zero_add, zero_add, or_assoc]) hy hw'
  have hs₁ := squareChart_axisPoint (t := 1 / 6) (by norm_num)
  have hs₂ := squareChart_axisPoint (t := 1 / 2) (by norm_num)
  have hs₃ := squareChart_axisPoint (t := 5 / 6) (by norm_num)
  obtain ⟨k₇, J₃, hJ₃, hJs⟩ := exists_meridianSphereGlueing κ (M := ∅) (M₁ := {1 / 2})
    (M₂ := {1 / 6, 1 / 2, 5 / 6}) le_rfl one_pos le_rfl (by norm_num) hφ (P := P₃) (fun x hx => by
      rcases (hP₃ x).1 hx with rfl | rfl | rfl <;> exact axisPoint_mem (by norm_num)) (by norm_num)
    (by simp only [P₃, Finset.image_insert, Finset.image_singleton, Finset.empty_union, hs₁, hs₂,
      hs₃]; rfl)
    (p := y 1) ((hy 1).trans (congrArg (fun t : ℝ => sphPt !₂[t, 1 / 2]) (by norm_num)))
  have hy₀ : y 0 = northPoint 0 _ _ := Subtype.ext ((hy 0).trans (sphPt_of_fst_eq_zero rfl))
  have hy₂ : y 2 = southPoint 0 _ _ := Subtype.ext ((hy 2).trans (sphPt_of_fst_eq_one rfl))
  have hl {c t : ℝ} (i : Fin 3) {M : Finset ℝ} {k : _} {G : ((meridianSphere {1 / 2}).union
      (meridianSphere {1 / 2})).Glueing (sumInl _ _ (northPoint 0 _ _))
      (sumInr _ _ (southPoint 0 _ _)) k (meridianSphere M)} (hG : IsParallelCut c G) (h : c < t)
      (ht : t ≤ 1) (e : (t - c) / (1 - c) = ![0, 1 / 2, 1] i) :
      G.collapse (sphPt !₂[t, 1 / 2]) = Sum.inl (y i).1 :=
    (hG.1 t _ h ht).trans (congrArg Sum.inl ((congrArg (fun t : ℝ => sphPt !₂[t, 1 / 2]) e).trans
      (hy i).symm))
  have hr {c t : ℝ} (i : Fin 3) {M : Finset ℝ} {k : _} {G : ((meridianSphere {1 / 2}).union
      (meridianSphere {1 / 2})).Glueing (sumInl _ _ (northPoint 0 _ _))
      (sumInr _ _ (southPoint 0 _ _)) k (meridianSphere M)} (hG : IsParallelCut c G) (ht : 0 ≤ t)
      (h : t < c) (e : t / c = ![0, 1 / 2, 1] i) :
      G.collapse (sphPt !₂[t, 1 / 2]) = Sum.inr (y i).1 :=
    (hG.2.1 t _ ht h).trans (congrArg Sum.inr ((congrArg (fun t : ℝ => sphPt !₂[t, 1 / 2]) e).trans
      (hy i).symm))
  exact exists_cancel_eq_smul_of_cuts V hV (y := y) (ε := ε) (ε' := ε') (w := w) (w' := w')
    (y₀ := northPoint 0 _ _) (y₁ := y 1) (y₂ := southPoint 0 _ _) (G := G) (H := H) (H' := H')
    (G' := G') (J := J) (J' := J') (J₃ := J₃) (K := K) (K' := K') (isSphere_markedSphere _ _)
    (isSphere_markedSphere _ _) (isSphere_markedSphere _ _) (isSphere_markedSphere _ _)
    hy₀ rfl hy₂ (Subtype.ext ((hw none).trans (Eq.trans
      (congrArg (fun t : ℝ => sphPt !₂[t, 1 / 2]) (by norm_num)) hH.1.symm)))
    (Subtype.ext ((hw' none).trans (Eq.trans
      (congrArg (fun t : ℝ => sphPt !₂[t, 1 / 2]) (by norm_num)) hH'.1.symm))) rfl hε rfl hε'
    (fun k => by
      rw [hw]
      rcases k with _ | k
      · exact hl 1 hG (by norm_num) (by norm_num) (by norm_num)
      · fin_cases k
        exacts [hr 0 hG le_rfl (by norm_num) (by norm_num),
          hr 1 hG (by norm_num) (by norm_num) (by norm_num),
          hl 2 hG (by norm_num) le_rfl (div_self (by norm_num))]) hJ
    (fun k => by
      rw [hw']
      rcases k with _ | k
      · exact hr 1 hG' (by norm_num) (by norm_num) (by norm_num)
      · fin_cases k
        exacts [hr 0 hG' le_rfl (by norm_num) (by norm_num),
          hl 1 hG' (by norm_num) (by norm_num) (by norm_num),
          hl 2 hG' (by norm_num) le_rfl (div_self (by norm_num))]) hJ' hK hK'
    (fun z _ hz => (hc z (hJs ▸ hz)).trans
      (congrArg (fun v => Sum.map id K.collapse (v z)) hJ₃.symm))
    (fun z _ hz => (hc' z (hJs ▸ hz)).trans
      (congrArg (fun v => Sum.map id K'.collapse (v z)) hJ₃.symm))
    (L := fun x a z => (meridianLabeled {1 / 2} x (fun _ => a) z).label)
    (fun x a z => funext fun q => by
      obtain ⟨i, rfl⟩ := y.surjective q
      refine Eq.trans ?_ (congrArg _ (y.symm_apply_apply i)).symm
      fin_cases i
      · exact hy₀ ▸ meridianLabeled_north _ x (fun _ => a) z
      · refine meridianLabeled_of_ne _ x a z (fun h => ?_) fun h => ?_
        · exact absurd (y.injective (h.trans hy₀.symm)) (by decide)
        · exact absurd (y.injective (h.trans hy₂.symm)) (by decide)
      · exact hy₂ ▸ meridianLabeled_south _ x (fun _ => a) z) hb t τ

end LevelVacua

end
