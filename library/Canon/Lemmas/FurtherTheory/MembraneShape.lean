/-
The shape of membrane triangulations.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneLink
import Canon.Lemmas.LinkPoly.FoamEvaluation.MembraneStep
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionPieces
import Canon.Lemmas.LinkPoly.FoamEvaluation.RightHanded

/-!
# The shape of membrane triangulations

* `FurtherTheory.Membrane.exists_fan_triangle`: the fan about the centre covers the quadrilateral.
* `FurtherTheory.Membrane.middle_in_quad`: only the membrane lies in the middle plane.
* `FurtherTheory.Membrane.left_binding`, `FurtherTheory.Membrane.zip_binding`: the binding of a
  zip and the order of its three sheets.
-/

namespace FurtherTheory.Membrane

open GlFoam GlFoam.Triangulation

/-- Where the membrane is the square on `(1/2, 1/2)`, `(3/2, 3/2)` with its side at the left on a
segment of both webs, that side is a binding, thick at the upper sheet, and after this come the
membrane and the lower sheet. -/
theorem left_binding {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}
    (hP : P = ![(3 / 2, 1 / 2), (1 / 2, 1 / 2), (1 / 2, 3 / 2), (3 / 2, 3 / 2)])
    (h : IsSquareStep Γ Γ' P) {a : Fin Γ.numEdges} (hta : Γ.tail a = P 1) (hha : Γ.head a = P 2)
    {b : Fin Γ'.numEdges} (htb : Γ'.tail b = P 1) (hhb : Γ'.head b = P 2) :
    IsThick (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P))
        (rimSide Γ Γ' (Sum.inr (Sum.inl b)) 2) ∧
      (rightHandNext (membraneVertex Γ Γ' P)) (rimSide Γ Γ' (Sum.inr (Sum.inl b)) 2) =
        rimSide Γ Γ' (Sum.inr (Sum.inr ())) 1 ∧
      (rightHandNext (membraneVertex Γ Γ' P)) (rimSide Γ Γ' (Sum.inr (Sum.inr ())) 1) =
        rimSide Γ Γ' (Sum.inl a) 2 := by
  classical
  have eA := ends_rimSide (Γ' := Γ') P (Sum.inl a) 2
  have eB := ends_rimSide (Γ := Γ) P (Sum.inr (Sum.inl b)) 2
  have eM := ends_rimSide (Γ := Γ) (Γ' := Γ') P (Sum.inr (Sum.inr ())) 1
  simp only [fanCorner, fanCentre, Fin.reduceAdd, Matrix.cons_val, hta, hha, htb, hhb] at eA eB eM
  have hinj : ∀ k : Fin 4, s(P k, P (k + 1)) = s(P 1, P 2) → k = 1 := fun k hk => by
    rcases Sym2.eq_iff.1 hk with ⟨e, -⟩ | ⟨e, e'⟩
    · exact h.corner_injective e
    · have := h.corner_injective e
      subst this
      exact absurd (h.corner_injective e') (by decide)
  have hmem := mem_sidesAlong_middle h ⟨Sum.inl a, hta, hha⟩
    (i := Sum.inr (Sum.inr ())) (j := 1) rfl
  have eA3 := (ends_rimSide (Γ' := Γ') P (Sum.inl a) 2).2.2
  have eB3 := (ends_rimSide (Γ := Γ) P (Sum.inr (Sum.inl b)) 2).2.2
  have eM3 := (ends_rimSide (Γ := Γ) (Γ' := Γ') P (Sum.inr (Sum.inr ())) 1).2.2
  generalize hA : rimSide Γ Γ' (Sum.inl a) 2 = A at eA eA3
  generalize hB : rimSide Γ Γ' (Sum.inr (Sum.inl b)) 2 = B at eB eB3
  generalize hM : rimSide Γ Γ' (Sum.inr (Sum.inr ())) 1 = M at eM eM3
  have hsides : ∀ x, x ∈ sidesAlong (membraneVertex Γ Γ' P) M ↔ x = A ∨ x = B ∨ x = M := by
    intro x
    rw [← hM, hmem]
    constructor
    · rintro (⟨a', h₁, h₂, rfl⟩ | ⟨b', h₁, h₂, rfl⟩ | ⟨k, hk, rfl⟩)
      · obtain rfl : a' = a := Γ.eq_of_ends (by rw [h₁, h₂, hta, hha])
        exact .inl hA
      · obtain rfl : b' = b := Γ'.eq_of_ends (by rw [h₁, h₂, htb, hhb])
        exact .inr (.inl hB)
      · obtain rfl := hinj k hk
        exact .inr (.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact .inl ⟨a, hta, hha, hA.symm⟩
      · exact .inr (.inl ⟨b, htb, hhb, hB.symm⟩)
      · exact .inr (.inr ⟨1, rfl, rfl⟩)
  have hAB : A ≠ B ∧ A ≠ M ∧ B ≠ M :=
    ⟨fun e => by simpa using (rimSide_injective (hA.trans (e.trans hB.symm))).1,
      fun e => by simpa using (rimSide_injective (hA.trans (e.trans hM.symm))).1,
      fun e => by simpa using (rimSide_injective (hB.trans (e.trans hM.symm))).1⟩
  have hbind : ∀ x ∈ sidesAlong (membraneVertex Γ Γ' P) M, IsBinding (membraneVertex Γ Γ' P) x :=
      fun x hx => by
    have he : sidesAlong (membraneVertex Γ Γ' P) x = {A, B, M} := by
      ext y
      simp only [Finset.mem_insert, Finset.mem_singleton, ← hsides]
      rw [sidesAlong, sidesAlong, Finset.mem_filter, Finset.mem_filter,
        (Finset.mem_filter.1 hx).2]
    rw [IsBinding, he, Finset.card_insert_of_notMem (by simp [hAB.1, hAB.2.1]),
      Finset.card_pair hAB.2.2]
  have step : ∀ x ∈ sidesAlong (membraneVertex Γ Γ' P) M,
      (rightHandNext (membraneVertex Γ Γ' P)) x ∈ sidesAlong (membraneVertex Γ Γ' P) M ∧
        (rightHandNext (membraneVertex Γ Γ' P)) x ≠ x := fun x hx =>
    ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (membrane_next_of_binding h x (hbind x hx)).1.trans (Finset.mem_filter.1 hx).2⟩,
      (membrane_next_of_binding h x (hbind x hx)).2.1⟩
  have mB : B ∈ sidesAlong (membraneVertex Γ Γ' P) M := (hsides B).2 (.inr (.inl rfl))
  obtain ⟨m1, n1⟩ := step B mB
  obtain ⟨m2, n2⟩ := step _ m1
  have n3 : rightHandNext (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P) B) ≠ B :=
      fun e => by
    have := (membrane_next_of_binding h B (hbind B mB)).2.2
    rw [e] at this
    exact n1 this
  rw [hsides] at m1 m2
  have tailB : ∀ x, x = A ∨ x = M → tail (membraneVertex Γ Γ' P) x ≠
      tail (membraneVertex Γ Γ' P) B := by
    rintro x (rfl | rfl) <;> rw [eB.1] <;> first | rw [eA.1] | rw [eM.1]
    all_goals simp [hP, Prod.ext_iff]; norm_num
  have thick : IsThick (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P)) B := by
    refine ⟨hbind B mB, tailB _ ?_, tailB _ ?_⟩
    · rcases m1 with e | e | e
      exacts [.inl e, absurd e n1, .inr e]
    · rcases m2 with e | e | e
      exacts [.inl e, absurd e n3, .inr e]
  have hrh : RightHandOrder
      (tail (membraneVertex Γ Γ' P) B - head (membraneVertex Γ Γ' P) B)
      (membraneVertex Γ Γ' P B.1 (B.2 + 2) - head (membraneVertex Γ Γ' P) B)
      (membraneVertex Γ Γ' P (rightHandNext (membraneVertex Γ Γ' P) B).1
          ((rightHandNext (membraneVertex Γ Γ' P) B).2 + 2) -
        head (membraneVertex Γ Γ' P) B)
      (membraneVertex Γ Γ' P
          (rightHandNext (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P) B)).1
          ((rightHandNext (membraneVertex Γ Γ' P)
            (rightHandNext (membraneVertex Γ Γ' P) B)).2 + 2) -
        head (membraneVertex Γ Γ' P) B) := membrane_rightHandOrder h B thick
  rcases m1 with e | e | e
  · rcases m2 with e' | e' | e'
    · exact absurd (e'.trans e.symm) n2
    · exact absurd e' n3
    · exfalso
      rw [e', e, eA3, eB.1, eB.2.1, eB3, eM3] at hrh
      simp only [fanCentre, hta, hha, htb, hhb] at hrh
      simp [RightHandOrder, det3, quadCentre, hP] at hrh
      norm_num at hrh
  · exact absurd e n1
  · rcases m2 with e' | e' | e'
    · refine ⟨thick, e, ?_⟩
      rw [← e]
      exact e'
    · exact absurd e' n3
    · exact absurd (e'.trans e.symm) n2

open DrawnDiagram Witness in
/-- The two resolutions of a curl differ by a step around the inner points of the crossing. -/
theorem curl_step :
    IsSquareStep ((curl true 1 one_pos).resolution fun _ => ⟨0, by simp⟩)
      ((curl true 1 one_pos).resolution fun _ => ⟨1, by simp [leftColour, rightColour]⟩)
      ![(3 / 2, 1 / 2), (1 / 2, 1 / 2), (1 / 2, 3 / 2), (3 / 2, 3 / 2)] := by
  have hn : ![(curl true 1 one_pos).node (0 : Fin 1) 5, (curl true 1 one_pos).node (0 : Fin 1) 4,
      (curl true 1 one_pos).node (0 : Fin 1) 7, (curl true 1 one_pos).node (0 : Fin 1) 6] =
      ![(3 / 2, 1 / 2), (1 / 2, 1 / 2), (1 / 2, 3 / 2), (3 / 2, 3 / 2)] := by
    simp [node, ladderNode, ladderCentre, halfway, leftStrand, rightStrand,
      DrawnDiagram.IsPositive, det2, Prod.ext_iff]
    norm_num
  rw [← hn]
  exact DrawnDiagram.isSquareStep_resolution _
    (fun c' hc => absurd (Subsingleton.elim (α := Fin 1) c' 0) hc) rfl

/-- The web at a curl smoothed at its crossing. -/
noncomputable abbrev zipLower : PlaneWeb :=
  (Witness.curl true 1 one_pos).resolution fun _ => ⟨0, by simp⟩

open DrawnDiagram in
/-- The web at a curl with the thick edge at its crossing. -/
noncomputable abbrev zipUpper : PlaneWeb :=
  (Witness.curl true 1 one_pos).resolution fun _ => ⟨1, by simp [leftColour, rightColour]⟩

/-- The square at the crossing of the curl. -/
noncomputable abbrev zipQuad : Fin 4 → ℝ × ℝ :=
  ![(3 / 2, 1 / 2), (1 / 2, 1 / 2), (1 / 2, 3 / 2), (3 / 2, 3 / 2)]

/-- The triangles of the zip at the curl. -/
noncomputable abbrev zipVertex : Fin (membraneSize zipLower zipUpper) → Fin 3 → (ℝ × ℝ) × ℝ :=
  membraneVertex zipLower zipUpper zipQuad

open DrawnDiagram Witness in
/-- At the crossing of a curl the zip has along the middle of the thick edge a thick side of
thickness two from above to below, after which come the membrane and the lower sheet. -/
theorem zip_binding :
    ∃ t, IsThick zipVertex (rightHandNext zipVertex) t ∧
      membraneLabel zipLower zipUpper t.1 = 2 ∧
      tail zipVertex t = (((1 : ℝ) / 2, 3 / 2), 1 / 2) ∧
      head zipVertex t = (((1 : ℝ) / 2, 1 / 2), 1 / 2) ∧
      (∀ k, (zipVertex (rightHandNext zipVertex t).1 k).2 = 1 / 2) ∧
      ∃ k, (zipVertex (rightHandNext zipVertex (rightHandNext zipVertex t)).1 k).2 < 1 / 2 := by
  classical
  let D := curl true 1 one_pos
  have hn : D.node (0 : Fin 1) 4 = (1 / 2, 1 / 2) ∧ D.node (0 : Fin 1) 7 = (1 / 2, 3 / 2) := by
    simp [D, node, ladderNode, ladderCentre, halfway, leftStrand, rightStrand,
      DrawnDiagram.IsPositive, det2, Prod.ext_iff]
    norm_num
  obtain ⟨a, ha, ha', -⟩ := ResolutionPieces.exists_segment D (fun _ => ⟨0, by simp⟩)
    (.inr ((0 : Fin 1), 2))
    (by simp [D, pieceThickness, ladderLabel, rung, leftColour, rightColour])
  obtain ⟨b, hb, hb', hwb⟩ := ResolutionPieces.exists_segment D
    (fun _ => ⟨1, by simp [D, leftColour, rightColour]⟩) (.inr ((0 : Fin 1), 2))
    (by simp [D, pieceThickness, ladderLabel, rung, leftColour, rightColour])
  obtain ⟨hthick, hnext, hnext'⟩ := left_binding rfl curl_step (ha.trans hn.1) (ha'.trans hn.2)
    (hb.trans hn.1) (hb'.trans hn.2)
  refine ⟨_, hthick, ?_, ?_, ?_, ?_, ?_⟩
  · refine (membraneLabel_membraneFan (Sum.inr (Sum.inl b)) 2).trans (hwb.trans ?_)
    simp [D, pieceThickness, ladderLabel, rung, leftColour, rightColour]
  · exact (ends_rimSide _ _ _).1.trans
      (congrArg (fun p => (p, (1 / 2 : ℝ))) (hb'.trans hn.2))
  · exact (ends_rimSide _ _ _).2.1.trans
      (congrArg (fun p => (p, (1 / 2 : ℝ))) (hb.trans hn.1))
  · intro k
    rw [hnext]
    simp only [membraneVertex_membraneFan, fanCorner, fanCentre]
    fin_cases k <;> rfl
  · refine ⟨2, ?_⟩
    rw [hnext, hnext']
    simp only [membraneVertex_membraneFan, fanCentre, Matrix.cons_val]
    norm_num

variable {Γ Γ' : PlaneWeb} {P : Fin 4 → ℝ × ℝ}

/-- Two thick sides with the same ends are one. -/
theorem thick_unique (h : IsSquareStep Γ Γ' P) {s t : Fin (membraneSize Γ Γ') × Fin 3}
    (hs : IsThick (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P)) s)
    (ht : IsThick (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P)) t)
    (e₁ : tail (membraneVertex Γ Γ' P) s = tail (membraneVertex Γ Γ' P) t)
    (e₂ : head (membraneVertex Γ Γ' P) s = head (membraneVertex Γ Γ' P) t) : s = t := by
  obtain ⟨a, b, c, -, hab, hbc, hca, -, -, -, hall, g1, g2, g3, g4⟩ :=
    IsOrdered.exists_thick_side
      (show IsRightHanded (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P)) from
        membrane_isRightHanded h) ht.1
  have hta : tail (membraneVertex Γ Γ' P) a ≠ head (membraneVertex Γ Γ' P) a := fun e =>
    absurd (membraneVertex_injective h a.1 e) (by omega)
  have only : ∀ x, edge (membraneVertex Γ Γ' P) x = edge (membraneVertex Γ Γ' P) t →
      IsThick (membraneVertex Γ Γ' P) (rightHandNext (membraneVertex Γ Γ' P)) x → x = a := by
    intro x hx hx'
    rcases (hall x).1 hx with rfl | rfl | rfl
    · rfl
    · exact absurd (by rw [hbc, g3, g1]) hx'.2.1
    · exact absurd (by rw [hca, hab, g1, g3]) hx'.2.2
  rw [only s (by simp [edge, e₁, e₂]) hs, only t rfl ht]

/-- A triangle of a membrane triangulation in the middle plane lies over the quadrilateral. -/
theorem middle_in_quad (t : Fin (membraneSize Γ Γ'))
    (ht : ∀ k, (membraneVertex Γ Γ' P t k).2 = 1 / 2) (k : Fin 3) :
    (membraneVertex Γ Γ' P t k).1 ∈ convexHull ℝ (Set.range P) := by
  obtain ⟨i, j, rfl⟩ := membraneFan_surjective t
  have h2 := ht 2
  rw [membraneVertex_membraneFan] at h2 ⊢
  rcases i with e | e | u
  · simp [fanCentre] at h2
    norm_num at h2
  · simp [fanCentre] at h2
    norm_num at h2
  · fin_cases k
    · exact subset_convexHull ℝ _ ⟨j, rfl⟩
    · exact subset_convexHull ℝ _ ⟨j + 1, rfl⟩
    · exact IsSquareStep.centre_mem_convexHull

/-- The triangles about the centre of the quadrilateral cover it. -/
theorem exists_fan_triangle (h : IsSquareStep Γ Γ' P) {q : ℝ × ℝ}
    (hq : q ∈ convexHull ℝ (Set.range P)) :
    ∃ j, q ∈ convexHull ℝ (Set.range ![P j, P (j + 1), quadCentre P]) := by
  obtain ⟨σ, hσ⟩ := h.isPolygonStep.convex
  set C := quadCentre P with hC
  let f : Fin 4 → ℝ := fun j => σ * det2 (P j - C) (q - C)
  have hsum : f 0 + f 1 + f 2 + f 3 = 0 := by
    simp only [f, hC, quadCentre, det2, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_add, Prod.snd_add, smul_eq_mul]
    ring
  obtain ⟨j, hj, hj'⟩ : ∃ j, 0 ≤ f j ∧ f (j + 1) ≤ 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨j, hj⟩ : ∃ j, 0 ≤ f j := by
      by_contra hn
      push Not at hn
      linarith [hn 0, hn 1, hn 2, hn 3]
    have p₁ := hno j hj
    have p₂ := hno (j + 1) p₁.le
    have p₃ := hno (j + 1 + 1) p₂.le
    have p₄ := hno (j + 1 + 1 + 1) p₃.le
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals
      simp only [Fin.reduceAdd] at p₁ p₂ p₃ p₄
      linarith
  set T := σ * det2 (P j - C) (P (j + 1) - C) with hT
  have hTpos : 0 < T := hσ.turn j
  have hside : 0 ≤ σ * det2 (P (j + 1) - P j) (q - P j) := by
    have hlin : ConvexOn ℝ Set.univ fun y : ℝ × ℝ =>
        -(σ * det2 (P (j + 1) - P j) (y - P j)) := by
      refine ⟨convex_univ, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
      obtain rfl : b = 1 - a := by linarith
      simp only [det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    have hsub : convexHull ℝ (Set.range P) ⊆
        {y | y ∈ Set.univ ∧ -(σ * det2 (P (j + 1) - P j) (y - P j)) ≤ 0} := by
      refine convexHull_min ?_ (hlin.convex_le 0)
      rintro - ⟨k, rfl⟩
      exact ⟨trivial, neg_nonpos.2 (hσ.side j k)⟩
    exact neg_nonpos.1 (hsub hq).2
  refine ⟨j, ?_⟩
  have hα : 0 ≤ -f (j + 1) / T := div_nonneg (neg_nonneg.2 hj') hTpos.le
  have hβ : 0 ≤ f j / T := div_nonneg hj hTpos.le
  have hγ : 0 ≤ 1 - -f (j + 1) / T - f j / T := by
    have e : 1 - -f (j + 1) / T - f j / T = σ * det2 (P (j + 1) - P j) (q - P j) / T := by
      field_simp
      simp only [f, hT, det2, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [e]
    exact div_nonneg hside hTpos.le
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul hTpos.ne'
  have hq' : q = ∑ k, (![-f (j + 1) / T, f j / T, 1 - -f (j + 1) / T - f j / T] k) •
      ![P j, P (j + 1), C] k := by
    simp only [Fin.sum_univ_three, Matrix.cons_val]
    refine Prod.ext ?_ ?_ <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
      simp only [f, hT, det2, Prod.fst_sub, Prod.snd_sub]
      ring
  rw [hq']
  refine (convex_convexHull ℝ _).sum_mem (fun k _ => ?_) ?_
    fun k _ => subset_convexHull ℝ _ ⟨k, rfl⟩
  · fin_cases k
    exacts [hα, hβ, hγ]
  · simp [Fin.sum_univ_three]

end FurtherTheory.Membrane
