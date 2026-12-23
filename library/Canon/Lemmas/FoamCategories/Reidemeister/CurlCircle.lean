/-
The circle of a curl put in and taken out.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.CircleSign
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstCurlMaps

/-!
# The circle of a curl

The circle of a smoothed curl meets the web of the diagram pulled straight nowhere, so the webs
have the same crossings in corresponding colourings.  Putting the circle in and taking it out with
`N - 1` dots is therefore minus the identity.

* `FoamCat.crossings_eq_of_map`: segments that do not branch add no crossing.
* `FoamCat.CurlStraightening.capMap_comp_cupMap`: the circle of a curl is minus one.
-/

open GlFoam GlFoam.DrawnDiagram LinkPoly.FoamEvaluation

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

/-- **Segments that do not branch add no crossing.**  The segments of `Γ` go into those of `Γ'`
with their ends and pigments, and at neither end of another segment of `Γ'` do two of them branch:
then both webs have the same crossings. -/
theorem crossings_eq_of_map {Γ Γ' : PlaneWeb} {N : ℕ} {γ : Fin Γ.numEdges → Finset (Fin N)}
    {γ' : Fin Γ'.numEdges → Finset (Fin N)} {a b : Fin Γ.numEdges → ℝ × ℝ}
    {a' b' : Fin Γ'.numEdges → ℝ × ℝ} (φ : Fin Γ.numEdges → Fin Γ'.numEdges)
    (ha : ∀ e, a' (φ e) = a e) (hb : ∀ e, b' (φ e) = b e) (hφ : ∀ e, γ' (φ e) = γ e)
    (hoff : ∀ e, e ∉ Set.range φ → ∀ y w,
      a' y = a' w → a' w = a' e ∨ a' w = b' e → y = w) (h : Bool) (i j : Fin N) :
    Γ'.crossings a' b' h γ' i j = Γ.crossings a b h γ i j := by
  ext p
  constructor
  · rintro ⟨x, y, w, hx, hy, hw, hi, hj, ht⟩
    have hne : y ≠ w := by
      rintro rfl
      split_ifs at ht <;> exact not_turnsLeft_self _ _ ht
    have key : ∀ e, a' e = p ∨ b' e = p → e ∈ Set.range φ := fun e he => by
      by_contra h'
      refine hne (hoff e h' y w (hy.trans hw.symm) ?_)
      rcases he with he | he
      · exact .inl (hw.trans he.symm)
      · exact .inr (hw.trans he.symm)
    obtain ⟨x, rfl⟩ := key x (.inr hx)
    obtain ⟨y, rfl⟩ := key y (.inl hy)
    obtain ⟨w, rfl⟩ := key w (.inl hw)
    simp only [hφ] at hi hj
    simp only [ha, hb] at hx hy hw ht
    exact ⟨x, y, w, hx, hy, hw, hi, hj, ht⟩
  · rintro ⟨x, y, w, hx, hy, hw, hi, hj, ht⟩
    refine ⟨φ x, φ y, φ w, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ha, hb, hφ] <;> assumption

namespace CurlStraightening

variable {E D' : DrawnDiagram} {c : Fin D'.numCrossings} {l : Bool} {N : ℕ}
  (S : GlFoam.DrawnDiagram.CurlStraightening E D' c l) {r : E.State} {R : D'.State}
  (hR : S.Agrees r R 0) (hD : ∀ e, D'.colour e = 1) (hc : D'.arcEnd (c, !l) = (c, l))
include hR hD hc

/-- A colouring of the smoothed curl has the crossings of that without the circle. -/
theorem crossings_join {γ : Fin (E.resolution r).numEdges → Finset (Fin N)}
    {γ' : Fin (D'.resolution R).numEdges → Finset (Fin N)} {a : Fin N}
    (he : D'.pieceColour R γ' = S.curlColour (E.pieceColour r γ) a) (i j : Fin N) :
    (D'.resolution R).upCrossings γ' i j = (E.resolution r).upCrossings γ i j ∧
      (D'.resolution R).downCrossings γ' i j = (E.resolution r).downCrossings γ i j := by
  have hmap : ∀ e : Fin (E.resolution r).numEdges,
      ∃ e', D'.pieceAt R e' = S.piece (E.pieceAt r e) :=
    fun e => D'.exists_pieceAt (S.thickness_piece_ne_zero hD hR (E.pieceThickness_pieceAt r e))
  choose φ hφ using hmap
  have hcol : ∀ e, γ' (φ e) = γ e := fun e => by
    rw [← D'.pieceColour_pieceAt γ' (φ e), he, hφ, S.curlColour_piece, E.pieceColour_pieceAt]
  have ht : ∀ e, D'.pieceTail (D'.pieceAt R (φ e)) = E.pieceTail (E.pieceAt r e) := fun e => by
    rw [hφ, S.tail_piece]
  have hh : ∀ e, D'.pieceHead (D'.pieceAt R (φ e)) = E.pieceHead (E.pieceAt r e) := fun e => by
    rw [hφ, S.head_piece]
  have hloop : ∀ e, e ∉ Set.range φ → ∃ k,
      D'.pieceTail (D'.pieceAt R e) = D'.loopCycle c l k ∧
      D'.pieceHead (D'.pieceAt R e) = D'.loopCycle c l (k + 1) := fun e hn => by
    by_cases hm : D'.pieceAt R e ∈ D'.bigonSide l false c c
    · obtain ⟨k, hk⟩ := List.mem_iff_get.1 hm
      exact ⟨k, congrArg D'.pieceTail hk.symm, by rw [loopCycle_succ hc, hk]⟩
    obtain ⟨x, hx⟩ := S.exists_piece R hR.2 _ (D'.pieceThickness_pieceAt R e) hm
    have hx0 : E.pieceThickness r x ≠ 0 := by
      rw [← S.thickness_piece hD r R hR.1 hR.2 x, hx]
      exact D'.pieceThickness_pieceAt R e
    obtain ⟨e₀, rfl⟩ := E.exists_pieceAt hx0
    exact absurd ⟨e₀, D'.pieceAt_injective R ((hφ e₀).trans hx)⟩ hn
  have one : ∀ y w k, D'.pieceTail (D'.pieceAt R w) = D'.loopCycle c l k →
      D'.pieceTail (D'.pieceAt R y) = D'.pieceTail (D'.pieceAt R w) → y = w :=
    fun y w k hw hy => D'.pieceAt_injective R
      ((eq_get_of_pieceTail hD hR.2 (D'.pieceThickness_pieceAt R y) (hy.trans hw)).trans
        (eq_get_of_pieceTail hD hR.2 (D'.pieceThickness_pieceAt R w) hw).symm)
  have one' : ∀ y w k, D'.pieceHead (D'.pieceAt R w) = D'.loopCycle c l k →
      D'.pieceHead (D'.pieceAt R y) = D'.pieceHead (D'.pieceAt R w) → y = w :=
    fun y w k hw hy => D'.pieceAt_injective R
      ((eq_get_of_pieceHead hD hR.2 hc (D'.pieceThickness_pieceAt R y) (hy.trans hw)).trans
        (eq_get_of_pieceHead hD hR.2 hc (D'.pieceThickness_pieceAt R w) hw).symm)
  constructor
  · refine crossings_eq_of_map φ ht hh hcol (fun e hn y w hy hw => ?_) false i j
    obtain ⟨k, hk, hk'⟩ := hloop e hn
    rcases hw with hw | hw
    exacts [one y w _ (hw.trans hk) hy, one y w _ (hw.trans hk') hy]
  · refine crossings_eq_of_map φ hh ht hcol (fun e hn y w hy hw => ?_) true i j
    obtain ⟨k, hk, hk'⟩ := hloop e hn
    rcases hw with hw | hw
    exacts [one' y w _ (hw.trans hk') hy, one' y w _ (hw.trans hk) hy]

open Classical in
/-- **The circle of a curl is minus one**: put in and taken out with `N - 1` dots it is minus the
identity. -/
theorem capMap_comp_cupMap (hN : 1 ≤ N) :
    (S.capMap N hD hR hc (N - 1)).comp (S.cupMap N hD hR hc 0) = -LinearMap.id := by
  set h0 := S.isCycleStep_loop hD hR hc l
  set A := colourBlock (SlabFoam.colourMatrix N (h0.slab (dotPower 0)))
  set B := colourBlock (SlabFoam.colourMatrix N (h0.symm.slab (dotPower (N - 1))))
  have hAB : A * B = -1 := by
    have isc : ∀ {Γ : PlaneWeb} (γ : {γ // γ ∈ Γ.colourings N}), Γ.IsColouring γ.1 :=
      fun γ => (Finset.mem_filter.1 γ.2).2
    have fE : ∀ γ : {γ // γ ∈ (E.resolution r).colourings N}, FoamBetween.IsFillable γ.1 :=
      fun γ => (E.hasIntegralSplitting_resolution N r).isFillable (isc γ)
    have fD : ∀ γ : {γ // γ ∈ (D'.resolution R).colourings N}, FoamBetween.IsFillable γ.1 :=
      fun γ => (D'.hasIntegralSplitting_resolution N R).isFillable (isc γ)
    obtain ⟨ej, hej⟩ := S.exists_join (N := N) hR hD hc
    set join := (((colouringsEquiv E N r).prodCongr (Equiv.refl (Fin N))).trans ej).trans
      (colouringsEquiv D' N R).symm with hjoin
    have join_eq : ∀ p, D'.pieceColour R (join p).1 =
        S.curlColour (E.pieceColour r p.1.1) p.2 := fun p =>
      (congrArg Subtype.val ((colouringsEquiv D' N R).apply_symm_apply
        (ej ((colouringsEquiv E N r p.1), p.2)))).trans (hej _)
    have hs : ∀ g p b, IsPigmentStep g.1 (join p).1 {b} (D'.loopCycle c l) ↔ p = (g, b) :=
      fun g p b => by
      rw [S.isPigmentStep_loop_iff hR hD hc, ← join_eq (g, b)]
      exact ⟨fun e => join.injective (Subtype.ext (D'.pieceColour_injective e)),
        fun e => e ▸ rfl⟩
    have hA : ∀ g p, A g (join p) ≠ 0 → p.1 = g := fun g p hn => by
      obtain ⟨b, hb⟩ := h0.exists_pigment_of_ne_zero _ hn
      rw [(hs g p b).1 hb]
    have hB : ∀ g p, B (join p) g ≠ 0 → p.1 = g := fun g p hn => by
      obtain ⟨b, hb⟩ := h0.symm.exists_pigment_of_ne_zero _ hn
      rw [(hs g p b).1 (isPigmentStep_rev_iff.1 hb)]
    have hterm : ∀ g a, A g (join (g, a)) * B (join (g, a)) g =
        (-1) * varFun a ^ (N - 1) / ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j := fun g a => by
      obtain ⟨y, hb, ht, hS, e₁⟩ := h0.exists_colourMatrix_eq (isc g) (isc (join (g, a)))
        (fE g) (fD _) ((hs g (g, a) a).2 rfl)
      obtain ⟨y', hb', ht', -, e₂⟩ := h0.symm.exists_colourMatrix_eq (isc (join (g, a))) (isc g)
        (fD _) (fE g) ((hs g (g, a) a).2 rfl).rev
      have ex := S.hasExits_loop hD hR hc l
      have w := transferWeight_circle h0 (S.netFlow_loop_top hR hD hc h0) ex.1 ex.2 1 1 y y' hS
        (hb'.trans ht.symm) (ht'.trans hb.symm) (hb.symm ▸ fE g) (ht.symm ▸ fD _)
        (fun i j => by rw [hb, ht]; exact (crossings_join S hR hD hc (join_eq (g, a)) i j).1)
        fun i j => by rw [hb, ht]; exact (crossings_join S hR hD hc (join_eq (g, a)) i j).2
      have hd : ∏ j ∈ Finset.univ.erase a, diagonal ℤ a j ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j hj =>
          diagonal_ne_zero (R := ℤ) (Finset.mem_erase.1 hj).1.symm
      simp only [A, B, colourBlock, Matrix.submatrix_apply]
      rw [e₁, e₂, rename_dotPower, rename_dotPower, eq_div_iff hd, pow_zero, map_one, one_mul,
        map_pow, ← varFun]
      linear_combination varFun a ^ (N - 1) * w
    ext g g'
    rw [Matrix.mul_apply, ← join.sum_comp, Fintype.sum_prod_type, Matrix.neg_apply]
    by_cases hg : g = g'
    · subst hg
      rw [Finset.sum_eq_single g (fun u _ hu => Finset.sum_eq_zero fun a _ => by
          rw [not_not.1 fun hn => hu (hA g (u, a) hn), zero_mul]) (by simp),
        Finset.sum_congr rfl fun a _ => hterm g a, Matrix.one_apply_eq]
      have e := signedSum_eq (S := (Finset.univ : Finset (Fin N)))
        (c := (-1 : RatFun (Fin N) ℤ)) (ε := fun _ => -1) (k := N - 1) (fun _ _ => rfl)
        (by simp; omega)
      rw [if_pos (by simp; omega)] at e
      exact e
    · rw [Matrix.one_apply_ne hg, neg_zero]
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun a _ => ?_
      by_contra hn
      exact hg ((hA g (u, a) (left_ne_zero_of_mul hn)).symm.trans
        (hB g' (u, a) (right_ne_zero_of_mul hn)))
  have e : HasColourBlock ((S.capMap N hD hR hc (N - 1)).comp (S.cupMap N hD hR hc 0)) (A * B) :=
    (SlabFoam.hasColourBlock_map _ _ _).comp (SlabFoam.hasColourBlock_map _ _ _)
  rw [hAB] at e
  have e' := (HasColourBlock.id (N := N) (Γ := E.resolution r)).smul (-1 : SymPoly N ℤ)
  simp only [NegMemClass.coe_neg, OneMemClass.coe_one, map_neg, map_one, neg_smul,
    one_smul] at e'
  exact e.unique e'

end CurlStraightening

end FoamCat
