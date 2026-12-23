/-
The writhe of the projection of a drawn link.
-/
import Canon.Lemmas.FloerLinks.Picture.CrossingSign
import Canon.LinkPoly.FoamEvaluation.ColouredInvariant

/-!
# The writhe of a drawn link

The crossings of a drawn diagram correspond to those of the projection of the link it is drawn on,
with their signs, so the writhe of the projection is the sum of the signs of the drawn crossings.

## Main result

* `FurtherProofs.LasagnaAlgebra.writhe_eq_sum_crossingSign`.
-/

open Set GlFoam FoamCat FoamCat.DrawingCode FloerLinks.Picture
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

variable {n : ℕ} {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {P : Diagram.PlaneDiagram n}

/-- Two points of the components over one point of the projection lie over it. -/
theorem apply_eq_apply_iff_planeProj (hP : P.IsProjectionOf L) (i j : Fin n) (s t : ℝ) :
    P i s = P j t ↔ planeProj (L i s) = planeProj (L j t) := by
  rw [hP.1, hP.1]
  constructor
  · intro e
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) e
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) e
    exact Prod.ext (by simpa [Diagram.vertProj, planeProj] using e0) (by simpa [Diagram.vertProj, planeProj] using e1)
  · intro e
    simp only [planeProj, Prod.mk.injEq] at e
    ext m
    fin_cases m
    · simpa [Diagram.vertProj] using e.1
    · simpa [Diagram.vertProj] using e.2

/-- One point of the link has one velocity of its projection. -/
theorem deriv_eq_of_apply_eq {i j : Fin n} {s t : ℝ} (e : L i s = L j t) :
    deriv (P i) s = deriv (P j) t := by
  obtain ⟨rfl, k, hk⟩ := L.injective e
  have hper : (fun x => P i (x + k * (2 * Real.pi))) = P i :=
    funext fun x => (P.periodic i).int_mul k x
  rw [show s = t + k * (2 * Real.pi) by linarith]
  conv_rhs => rw [← hper, deriv_comp_add_const]

/-- **The writhe of the projection is the sum of the signs of the crossings of the drawing.** -/
theorem writhe_eq_sum_crossingSign (hd : Draws D L h) (hP : P.IsProjectionOf L) :
    P.writhe = ∑ c, D.crossingSign c := by
  classical
  obtain ⟨comp, u, H⟩ := exists_isTracing hd
  let idx : Fin D.numCrossings × Bool → Fin n := fun x => comp (D.strand x)
  let par : Fin D.numCrossings × Bool → ℝ := fun x => u (D.strand x) (H.crossParam x)
  have hpt : ∀ x, L (idx x) (par x) = H.strandPoint x := fun _ => rfl
  let f : Fin D.numCrossings → EuclideanSpace ℝ (Fin 2) := fun c => P (idx (c, true)) (par (c, true))
  have hflip : ∀ c b, P (idx (c, b)) (par (c, b)) = f c := by
    intro c b
    obtain ⟨p, hp, -⟩ := Placement.exists_crossPoint c
    rw [apply_eq_apply_iff_planeProj hP, hpt, hpt, H.planeProj_strandPoint (c, b) hp,
      H.planeProj_strandPoint (c, true) hp]
  have hne : ∀ c b, ¬ Diagram.SameParam (idx (c, b)) (idx (c, !b)) (par (c, b)) (par (c, !b)) := by
    intro c b ⟨hi, k, hk⟩
    have e : H.strandPoint (c, b) = H.strandPoint (c, !b) := by
      rw [← hpt, ← hpt, ← hi, show par (c, b) = par (c, !b) + k * (2 * Real.pi) by linarith]
      exact (L.periodic _).int_mul k _
    simpa using congrArg Prod.snd (H.strandPoint_injective e)
  have hover : ∀ c l, D.strand (c, l) = D.overEdge c → D.strand (c, !l) = D.underEdge c →
      P.IsOver (idx (c, l)) (par (c, l)) ∧ ¬ P.IsOver (idx (c, !l)) (par (c, !l)) := by
    intro c l hl hl'
    have e := (hflip c l).trans (hflip c (!l)).symm
    have ho : P.IsOver (idx (c, l)) (par (c, l)) :=
      (hP.2 _ _ _ _ e (hne c l)).2 (H.strandPoint_lt c hl hl')
    exact ⟨ho, (P.isOver_xor e (hne c l)).1 ho⟩
  have hpts : ∀ c i s, P i s = f c →
      L i s = H.strandPoint (c, true) ∨ L i s = H.strandPoint (c, false) := by
    intro c i s e
    refine eq_or_eq_of_double ⟨P, hP⟩ ((H.isDouble_strandPoint _).1)
      ((H.isDouble_strandPoint _).1) (mem_iUnion.2 ⟨i, s, rfl⟩) (H.strandPoint_ne_flip c) ?_ ?_
    · rw [← hpt, ← hpt, ← apply_eq_apply_iff_planeProj hP, hflip, hflip]
    · rw [← hpt, ← apply_eq_apply_iff_planeProj hP, hflip, e]
  have hlocal : ∀ c, P.localWrithe (f c) = D.crossingSign c := by
    intro c
    obtain ⟨l, hl, hl'⟩ : ∃ l, D.strand (c, l) = D.overEdge c ∧
        D.strand (c, !l) = D.underEdge c := by
      rcases D.strands c with ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩
      · exact ⟨true, by simp [DrawnDiagram.strand, hl], by simp [DrawnDiagram.strand, hr]⟩
      · exact ⟨false, by simp [DrawnDiagram.strand, hr], by simp [DrawnDiagram.strand, hl]⟩
    obtain ⟨ho, hu⟩ := hover c l hl hl'
    have hs := det2_pos_iff_planeDet H hP c l
    rw [show D.strand (c, l) = D.overEdge c from hl,
      show D.strand (c, !l) = D.underEdge c from hl'] at hs
    have hsign : D.IsPositive c ↔ 0 < Diagram.planeDet (deriv (P (idx (c, l))) (par (c, l)))
        (deriv (P (idx (c, !l))) (par (c, !l))) := by
      simp only [idx, par]
      rw [show D.strand (c, l) = D.overEdge c from hl,
        show D.strand (c, !l) = D.underEdge c from hl']
      exact hs
    -- every pair of branches over the crossing is the pair of the strands
    have hall : ∀ i j s t, P i s = f c → P j t = f c → P.IsOver i s → ¬ P.IsOver j t →
        deriv (P i) s = deriv (P (idx (c, l))) (par (c, l)) ∧
          deriv (P j) t = deriv (P (idx (c, !l))) (par (c, !l)) := by
      intro i j s t ei ej oi oj
      have hb : ∀ i s, P i s = f c →
          L i s = L (idx (c, l)) (par (c, l)) ∨ L i s = L (idx (c, !l)) (par (c, !l)) := by
        intro i s e
        rcases hpts c i s e with e' | e' <;> cases l <;> simp only [hpt, Bool.not_true, Bool.not_false]
        exacts [Or.inr e', Or.inl e', Or.inl e', Or.inr e']
      have hiff : ∀ {i a : Fin n} {s b : ℝ}, L i s = L a b → (P.IsOver i s ↔ P.IsOver a b) := by
        intro i a s b e
        obtain ⟨rfl, k, hk⟩ := L.injective e
        rw [show s = b + k * (2 * Real.pi) by linarith]
        have hper : Function.Periodic (fun x => P.IsOver i x) (2 * Real.pi) :=
          fun x => propext (P.isOver_periodic i x)
        exact iff_of_eq (hper.int_mul k b)
      refine ⟨deriv_eq_of_apply_eq ((hb i s ei).resolve_right fun e => hu ((hiff e).1 oi)),
        deriv_eq_of_apply_eq ((hb j t ej).resolve_left fun e => oj ((hiff e).2 ho))⟩
    unfold Diagram.PlaneDiagram.localWrithe DrawnDiagram.crossingSign
    by_cases hp : D.IsPositive c
    · rw [if_pos hp, if_pos ⟨_, _, _, _, hflip c l, hflip c (!l), ho, hu, hsign.1 hp⟩]
    · rw [if_neg hp, if_neg ?notPos, if_pos ?neg]
      case notPos =>
        rintro ⟨i, j, s, t, ei, ej, oi, oj, hpos⟩
        obtain ⟨e₁, e₂⟩ := hall i j s t ei ej oi oj
        exact hp (hsign.2 (e₁ ▸ e₂ ▸ hpos))
      case neg =>
        refine ⟨_, _, _, _, hflip c l, hflip c (!l), ho, hu,
          lt_of_le_of_ne (not_lt.1 fun h => hp (hsign.2 h)) fun h0 => ?_⟩
        have hli := P.transversal ((hflip c l).trans (hflip c (!l)).symm) (hne c l)
        rw [LinearIndependent.pair_iff] at hli
        generalize deriv (P (idx (c, l))) (par (c, l)) = a at hli h0
        generalize deriv (P (idx (c, !l))) (par (c, !l)) = b at hli h0
        simp only [Diagram.planeDet] at h0
        have h1 := hli (b 1) (-(a 1)) (by ext m; fin_cases m <;> simp <;> linarith)
        have h2 := hli (b 0) (-(a 0)) (by ext m; fin_cases m <;> simp <;> linarith)
        have ha : a = 0 := by
          ext m
          fin_cases m
          · simpa using h2.2
          · simpa using h1.2
        simpa [ha] using hli 1 0
  have hrange : P.crossings = range f := by
    ext p
    constructor
    · rintro ⟨i, j, s, t, hi, hj, hst⟩
      have hd : IsDouble L (L i s) := ⟨mem_iUnion.2 ⟨i, s, rfl⟩, L j t, mem_iUnion.2 ⟨j, t, rfl⟩,
        fun e => hst (L.injective e.symm),
        (apply_eq_apply_iff_planeProj hP _ _ _ _).1 (hj.trans hi.symm)⟩
      obtain ⟨⟨c, b⟩, hc⟩ := H.exists_eq_strandPoint hd
      refine ⟨c, ?_⟩
      rw [← hi, ← hflip c b, apply_eq_apply_iff_planeProj hP, hpt, hc]
    · rintro ⟨c, rfl⟩
      exact ⟨_, _, _, _, hflip c true, hflip c false, by simpa using hne c true⟩
  have hinj : Function.Injective f := by
    intro c c' e
    rcases hpts c' (idx (c, true)) (par (c, true)) e with e' | e' <;>
      exact congrArg Prod.fst (H.strandPoint_injective ((hpt _).symm.trans e'))
  rw [Diagram.PlaneDiagram.writhe, hrange, finsum_mem_range hinj, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun c _ => hlocal c

end FurtherProofs.LasagnaAlgebra

end
