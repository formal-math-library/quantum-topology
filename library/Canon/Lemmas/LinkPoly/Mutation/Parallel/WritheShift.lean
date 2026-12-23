/-
Codes of a mutant of any writhe.
-/
import Canon.Lemmas.Diagram.ConnectSumKink
import Canon.Lemmas.Diagram.CurlDiagramOf
import Canon.Lemmas.LinkPoly.Mutation.Kauffman
import Canon.Lemmas.LinkPoly.Mutation.Mutant
import Canon.Lemmas.LinkPoly.Mutation.Parallel.CableSlide

/-!
# Codes of a mutant of any writhe

A curl put on the arc through one of the four points, just outside the disc, in both codes of a
turn of a disc gives again a turn of a disc with curls at its ends, the new crossing being the new
outer end at that point.  So a knot and a Conway mutant of it have such codes of every writhe.

## Main statements

* `Diagram.PD.DiscMutation.exists_add_curl`: one curl more.
* `Knot.Link.IsMutant.exists_discMutation_writhe`: codes of a mutant of a given writhe.
-/

open scoped Manifold

namespace Diagram

namespace PD

namespace DiscMutation

variable {P P' : PD}

/-- **One curl more.**  A turn of a disc with curls at its ends, of codes of two knots, gives
another one with the writhe changed by one, in either direction. -/
theorem exists_add_curl (μ : DiscMutation P P') (hμ : μ.cutDisc.IsCurled) {o : P.Orientation}
    {o' : P'.Orientation} (hcar : μ.Carries o o')
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hP : P.IsDiagramOf o K) (hP' : P'.IsDiagramOf o' K') (pos : Bool) :
    ∃ (Q : PD) (oQ : Q.Orientation) (Q' : PD) (oQ' : Q'.Orientation) (ν : DiscMutation Q Q'),
      Q.IsDiagramOf oQ K ∧ Q'.IsDiagramOf oQ' K' ∧ ν.cutDisc.IsCurled ∧ ν.Carries oQ oQ' ∧
        Q.writhe oQ = P.writhe o + if pos then 1 else -1 := by
  obtain ⟨flip, hflip⟩ := hcar
  obtain ⟨a, ha⟩ : ∃ a, a = μ.innerEnd 0 := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = μ.dart (μ.innerEnd (μ.perm 0)) := ⟨_, rfl⟩
  have hea : P.edge a = μ.outerEnd 0 := by rw [ha, μ.edge_innerEnd]
  have hea' : P'.edge a' = μ.dart (μ.outerEnd 0) := by
    rw [ha', μ.edge_dart_innerEnd, μ.perm_perm]
  have ho' : o'.out a' = o.out a := by
    rw [← P'.edge_edge a', o'.out_edge, hea', hflip, μ.inside_outerEnd, ← hea, o.out_edge]
    cases o.out a <;> rfl
  obtain ⟨b, hb, hob⟩ : ∃ b : (Example.kinkCode pos).Dart, (b.2 = 0 ∨ b.2 = 1) ∧
      o.out a = (Example.kinkCodeOrientation pos).out b := by
    cases o.out a
    · exact ⟨(⟨0, Nat.one_pos⟩, 0), Or.inl rfl, rfl⟩
    · exact ⟨(⟨0, Nat.one_pos⟩, 1), Or.inr rfl, rfl⟩
  have hin : μ.inside a.1 = true := by rw [ha]; exact μ.inside_innerEnd 0
  have hout : μ.inside (P.edge a).1 = false := by rw [hea]; exact μ.inside_outerEnd 0
  let Q := P.connectSum a (Example.kinkCode pos) b
  let Q' := P'.connectSum a' (Example.kinkCode pos) b
  let cr : Q.Crossing ≃ Q'.Crossing :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr μ.crossing (Equiv.refl _)).trans finSumFinEquiv)
  let dt : Q.Dart ≃ Q'.Dart :=
    (sumDart P (Example.kinkCode pos)).symm.trans
      ((Equiv.sumCongr μ.dart (Equiv.refl _)).trans (sumDart P' (Example.kinkCode pos)))
  have cl : ∀ c, cr (Fin.castAdd _ c) = Fin.castAdd _ (μ.crossing c) := fun c => by
    show finSumFinEquiv (Sum.map μ.crossing id (finSumFinEquiv.symm _)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]; rfl
  have cn : ∀ c, cr (Fin.natAdd _ c) = Fin.natAdd _ c := fun c => by
    show finSumFinEquiv (Sum.map μ.crossing id (finSumFinEquiv.symm _)) = _
    rw [finSumFinEquiv_symm_apply_natAdd]; rfl
  have dl : ∀ d, dt (sumInl a b d) = sumInl a' b (μ.dart d) := fun d =>
    congrArg (fun x => sumDart P' _ (Sum.map μ.dart id x))
      ((sumDart P _).symm_apply_apply (Sum.inl d))
  have dn : ∀ d, dt (sumInr a b d) = sumInr a' b d := fun d =>
    congrArg (fun x => sumDart P' _ (Sum.map μ.dart id x))
      ((sumDart P _).symm_apply_apply (Sum.inr d))
  let ins : Q.Crossing → Bool := Fin.addCases μ.inside fun _ => false
  have il : ∀ d, ins (sumInl a b d).1 = μ.inside d.1 := fun d => Fin.addCases_left _
  have inr' : ∀ d, ins (sumInr a b d).1 = false := fun d => Fin.addCases_right _
  let oe : ZMod 4 → Q.Dart := fun k =>
    if k = 0 then sumInr a b ((Example.kinkCode pos).edge b) else sumInl a b (μ.outerEnd k)
  have hk0 : ∀ k, μ.innerEnd k = a → k = 0 := fun k h => μ.innerEnd_injective (h.trans ha)
  have hk1 : ∀ k, μ.innerEnd k ≠ P.edge a := fun k h =>
    Bool.false_ne_true (by rw [← hout, ← h, μ.inside_innerEnd k])
  have hperm : ∀ k, μ.perm k = 0 ↔ k = μ.perm 0 := fun k =>
    ⟨fun h => by rw [← h, μ.perm_perm], fun h => by rw [h, μ.perm_perm]⟩
  -- the pieces
  have hpiece : ∀ {D : PD} (x : D.Dart) (s t u v : D.Crossing),
      (s = u ∨ (s = (D.edge x).1 ∧ u = x.1)) → (t = v ∨ (t = (D.edge x).1 ∧ v = x.1)) →
      Relation.ReflTransGen (fun c c' => ∃ i, (D.edge (c, i)).1 = c') u v →
      Relation.ReflTransGen (fun c c' => ∃ i, (D.edge (c, i)).1 = c') s t := by
    intro D x s t u v hs ht h
    rcases hs with rfl | ⟨rfl, rfl⟩ <;> rcases ht with rfl | ⟨rfl, rfl⟩
    · exact h
    · exact h.tail ⟨x.2, rfl⟩
    · exact .head ⟨(D.edge x).2, congrArg Prod.fst (D.edge_edge x)⟩ h
    · exact (Relation.ReflTransGen.head ⟨(D.edge x).2, congrArg Prod.fst (D.edge_edge x)⟩ h).tail
        ⟨x.2, rfl⟩
  obtain ⟨χ, hχf, hχe, hχk⟩ := μ.exists_colouring
  let ν : DiscMutation Q Q' :=
    { crossing := cr
      dart := dt
      inside := ins
      innerEnd := fun k => sumInl a b (μ.innerEnd k)
      outerEnd := oe
      perm := μ.perm
      reverses := μ.reverses
      axis := μ.axis
      dart_fst := fun d => by
        rcases exists_sumInl_or_sumInr (a := a) (b := b) d with ⟨d, rfl⟩ | ⟨d, rfl⟩
        · exact (congrArg Prod.fst (dl d)).trans ((congrArg _ (μ.dart_fst d)).trans (cl d.1).symm)
        · exact (congrArg Prod.fst (dn d)).trans (cn d.1).symm
      dart_rot := fun d => by
        rcases exists_sumInl_or_sumInr (a := a) (b := b) d with ⟨d, rfl⟩ | ⟨d, rfl⟩
        · rw [rot_sumInl, dl, il, μ.dart_rot, dl]
          split_ifs with h
          · rfl
          · exact (rot_sumInl _).symm
        · rw [rot_sumInr, dn, inr', dn, Bool.false_and, if_neg Bool.false_ne_true]
          exact (rot_sumInr _).symm
      isOver_dart := fun d => by
        rcases exists_sumInl_or_sumInr (a := a) (b := b) d with ⟨d, rfl⟩ | ⟨d, rfl⟩
        · rw [dl, il, connectSum_isOver_sumInl, connectSum_isOver_sumInl, μ.isOver_dart]
        · rw [dn, inr', connectSum_isOver_sumInr, connectSum_isOver_sumInr, Bool.false_and,
            Bool.bne_false]
      innerEnd_injective := sumInl_injective.comp μ.innerEnd_injective
      inside_innerEnd := fun k => (il _).trans (μ.inside_innerEnd k)
      inside_outerEnd := fun k => by
        by_cases h : k = 0
        · simp only [oe, if_pos h]; exact inr' _
        · simp only [oe, if_neg h]; exact (il _).trans (μ.inside_outerEnd k)
      edge_innerEnd := fun k => by
        by_cases h : k = 0
        · simp only [oe, if_pos h]; subst h; rw [← ha]; exact connectSum_edge_sumInl_self
        · simp only [oe, if_neg h]
          rw [connectSum_edge_sumInl_of_ne (fun e => h (hk0 k e)) (hk1 k), μ.edge_innerEnd]
      edge_crossing := fun d hd => by
        rcases exists_sumInl_or_sumInr (a := a) (b := b) d with ⟨d, rfl⟩ | ⟨d, rfl⟩
        · by_cases h1 : d = a
          · exact ⟨0, Or.inl (by rw [h1, ha])⟩
          by_cases h2 : d = P.edge a
          · rw [h2, connectSum_edge_sumInl_edge, inr', il, hout] at hd
            exact absurd rfl hd
          rw [connectSum_edge_sumInl_of_ne h1 h2, il, il] at hd
          obtain ⟨k, hk⟩ := μ.edge_crossing d hd
          have h0 : k ≠ 0 := by
            rintro rfl
            rcases hk with hk | hk
            exacts [h1 (hk.trans ha.symm), h2 (hk.trans hea.symm)]
          exact ⟨k, hk.imp (fun e => by rw [e]) fun e => by simp only [oe, if_neg h0]; rw [e]⟩
        · by_cases h1 : d = b
          · rw [h1, connectSum_edge_sumInr_self, inr', il, hout] at hd
            exact absurd rfl hd
          by_cases h2 : d = (Example.kinkCode pos).edge b
          · exact ⟨0, Or.inr (by simp [oe, h2])⟩
          rw [connectSum_edge_sumInr_of_ne h1 h2, inr', inr'] at hd
          exact absurd rfl hd
      edge_dart_innerEnd := fun k => by
        rw [dl]
        by_cases h : μ.perm k = 0
        · simp only [oe, if_pos h, dn]
          rw [(hperm k).1 h, ← ha']
          exact connectSum_edge_sumInl_self
        · simp only [oe, if_neg h, dl]
          rw [connectSum_edge_sumInl_of_ne, μ.edge_dart_innerEnd]
          · rw [ha']
            exact fun e => h ((hperm k).2 (μ.innerEnd_injective (μ.dart.injective e)))
          · rw [hea']
            intro e
            have e' := congrArg (fun d => μ.inside d.1) (μ.dart.injective e)
            simp [μ.inside_innerEnd, μ.inside_outerEnd] at e'
      edge_dart := fun d hd => by
        rcases exists_sumInl_or_sumInr (a := a) (b := b) d with ⟨d, rfl⟩ | ⟨d, rfl⟩
        · by_cases h1 : d = a
          · rw [h1, connectSum_edge_sumInl_self, inr', il, hin] at hd
            exact absurd hd Bool.false_ne_true
          by_cases h2 : d = P.edge a
          · subst h2
            rw [dl, connectSum_edge_sumInl_edge, dn, hea, ← hea']
            exact connectSum_edge_sumInl_edge
          rw [connectSum_edge_sumInl_of_ne h1 h2] at hd ⊢
          rw [il, il] at hd
          rw [dl, dl, connectSum_edge_sumInl_of_ne, μ.edge_dart d hd]
          · rw [ha']
            intro e
            rw [μ.dart.injective e, μ.edge_innerEnd, μ.inside_outerEnd, μ.inside_innerEnd] at hd
            exact Bool.false_ne_true hd
          · rw [hea', ← hea]
            exact fun e => h2 (μ.dart.injective e)
        · rw [dn]
          by_cases h1 : d = b
          · subst h1
            rw [connectSum_edge_sumInr_self, connectSum_edge_sumInr_self, dl, hea', hea]
          by_cases h2 : d = (Example.kinkCode pos).edge b
          · rw [h2, connectSum_edge_sumInr_edge, inr', il, hin] at hd
            exact absurd hd (by decide)
          rw [connectSum_edge_sumInr_of_ne h1 h2, connectSum_edge_sumInr_of_ne h1 h2, dn]
      exists_colouring := by
        obtain ⟨χ', hf, he, hl, hb'⟩ :=
          exists_colouring_connectSum_kink (a := a) (b := b) hχf hχe
        refine ⟨χ', hf, he, fun k => ?_⟩
        rw [hl, ← hχk k]
        by_cases h : k = 0
        · simp only [oe, if_pos h]
          rw [hb', h, hea]
        · simp only [oe, if_neg h, hl]
      sameFace := fun k => by
        rcases μ.sameFace k with h | h
        · left
          by_cases h0 : k = 0
          · subst h0
            simp only [oe, if_pos rfl]
            refine sameCycle_connectSum_kink_edge.trans (sameCycle_connectSum_kink hb ?_)
            refine Equiv.Perm.SameCycle.trans ?_ h
            rw [← hea]
            refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
            rw [zpow_one]
            exact congrArg P.rot (P.edge_edge a)
          · simp only [oe, if_neg h0]
            exact sameCycle_connectSum_kink hb h
        · exact Or.inr fun hR => h (hpiece a _ _ _ _
            (Or.inl (Fin.addCases_left (motive := fun _ => P.Crossing) (left := id)
              (right := fun _ => a.1) (μ.innerEnd k).1).symm)
            (Or.inl (Fin.addCases_left (motive := fun _ => P.Crossing) (left := id)
              (right := fun _ => a.1) (μ.innerEnd (k + 1)).1).symm)
            (reflTransGen_of_connectSum_kink hR))
      sameFace_dart := fun k => by
        rcases μ.sameFace_dart k with h | h
        · left
          rw [dl]
          by_cases h0 : k = 0
          · subst h0
            simp only [oe, if_pos rfl, dn]
            refine sameCycle_connectSum_kink_edge.trans (sameCycle_connectSum_kink hb ?_)
            refine Equiv.Perm.SameCycle.trans ?_ h
            rw [← hea']
            refine Equiv.Perm.SameCycle.symm ⟨1, ?_⟩
            rw [zpow_one]
            exact congrArg P'.rot (P'.edge_edge a')
          · simp only [oe, if_neg h0, dl]
            exact sameCycle_connectSum_kink hb h
        · refine Or.inr fun hR => h ?_
          have hside : ∀ k, (μ.dart (μ.outerEnd k)).1 =
              Fin.addCases (motive := fun _ => P'.Crossing) id (fun _ => a'.1) (dt (oe k)).1 ∨
              ((μ.dart (μ.outerEnd k)).1 = (P'.edge a').1 ∧
                Fin.addCases (motive := fun _ => P'.Crossing) id (fun _ => a'.1) (dt (oe k)).1 =
                  a'.1) := by
            intro k
            by_cases h0 : k = 0
            · right
              refine ⟨by rw [h0, hea'], ?_⟩
              simp only [oe, if_pos h0, dn]
              exact Fin.addCases_right _
            · left
              simp only [oe, if_neg h0, dl]
              exact (Fin.addCases_left (motive := fun _ => P'.Crossing) (left := id)
                (right := fun _ => a'.1) (μ.dart (μ.outerEnd k)).1).symm
          exact hpiece a' _ _ _ _ (hside k) (hside (k + 1)) (reflTransGen_of_connectSum_kink hR)
      loops_eq := by rw [connectSum_loops, connectSum_loops, μ.loops_eq] }
  set oQ : Q.Orientation := o.connectSum (Example.kinkCodeOrientation pos) hob with hoQ
  set oQ' : Q'.Orientation :=
    o'.connectSum (Example.kinkCodeOrientation pos) (ho'.trans hob) with hoQ'
  have hE := erasesCarrying_connectSum_kink (a := a) hb o (Example.kinkCodeOrientation pos) hob
  have hE' := erasesCarrying_connectSum_kink (a := a') hb o' (Example.kinkCodeOrientation pos)
    (ho'.trans hob)
  have hd := edge_connectSum_kink (a := a) hb
  refine ⟨Q, oQ, Q', oQ', ν, hP.of_erasesCarrying_curl hd hE,
    hP'.of_erasesCarrying_curl (edge_connectSum_kink (a := a') hb) hE', ?_, ⟨flip, ?_⟩, ?_⟩
  · -- the ends are curls
    have hne : (P.edge a).1 ≠ a.1 := fun e => by
      rw [e, hin] at hout
      exact Bool.false_ne_true hout.symm
    rintro c ⟨k, hk⟩
    rcases hk with rfl | rfl
    · obtain ⟨j, hj⟩ := hμ _ ⟨k, Or.inl rfl⟩
      exact ⟨j, isCurlAt_connectSum_kink hj hne⟩
    · show Q.IsCurlAt (oe k).1
      by_cases h : k = 0
      · simp only [oe, if_pos h]
        refine ⟨2, ?_⟩
        have hc : ∀ i, ((sumInr a b ((Example.kinkCode pos).edge b)).1, i) =
            sumInr a b (⟨0, Nat.one_pos⟩, i) := fun i =>
          Prod.ext (congrArg (Fin.natAdd _) (Subsingleton.elim (α := Fin 1) _ _)) rfl
        rw [hc, hc, hd]
        rfl
      · simp only [oe, if_neg h]
        obtain ⟨j, hj⟩ := hμ _ ⟨k, Or.inr rfl⟩
        exact ⟨j, isCurlAt_connectSum_kink hj hne⟩
  · intro d
    rcases exists_sumInl_or_sumInr (a := a) (b := b) d with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · show oQ'.out (dt _) = _
      rw [dl, Orientation.connectSum_out_sumInl, Orientation.connectSum_out_sumInl,
        show ν.inside (sumInl a b d).1 = μ.inside d.1 from il d, hflip]
    · show oQ'.out (dt _) = _
      rw [dn, Orientation.connectSum_out_sumInr, Orientation.connectSum_out_sumInr,
        show ν.inside (sumInr a b d).1 = false from inr' d,
        Bool.false_and, Bool.bne_false]
  · -- the writhe
    obtain ⟨f, r, hV, hdir⟩ := hE
    show ∑ c, Q.sign oQ c = _
    rw [hV.sum_eq (Q.sign oQ), List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.sum_singleton, Q.sign_of_edge_eq_rot oQ _ hd]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ =>
      sign_eq_of_dart_eq o oQ c (f c) (r c) (hV.2.2.2.2 c) (hdir c)) ?_
    rw [connectSum_isOver_sumInr]
    cases pos <;> rfl

end DiscMutation

end PD

end Diagram

namespace Knot

namespace Link

/-- **Codes of a mutant of a given writhe.** -/
theorem IsMutant.exists_discMutation_writhe
    {L L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : L.IsMutant L')
    (w : ℤ) :
    ∃ (K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (P : Diagram.PD) (o : P.Orientation)
      (P' : Diagram.PD) (o' : P'.Orientation) (μ : Diagram.PD.DiscMutation P P'),
      L.IsotopicB K.toSphere ∧ L'.IsotopicB K'.toSphere ∧ P.IsDiagramOf o K ∧
        P'.IsDiagramOf o' K' ∧ μ.cutDisc.IsCurled ∧ μ.Carries o o' ∧ P.writhe o = w ∧
          P'.writhe o' = w := by
  obtain ⟨K, K', P, o, P', o', μ, hK, hK', hP, hP', hc, hcar⟩ := h.exists_discMutation
  suffices hs : ∀ n : ℤ, ∃ (Q : Diagram.PD) (oQ : Q.Orientation) (Q' : Diagram.PD)
      (oQ' : Q'.Orientation) (ν : Diagram.PD.DiscMutation Q Q'), Q.IsDiagramOf oQ K ∧
        Q'.IsDiagramOf oQ' K' ∧ ν.cutDisc.IsCurled ∧ ν.Carries oQ oQ' ∧
          Q.writhe oQ = P.writhe o + n by
    obtain ⟨Q, oQ, Q', oQ', ν, hQ, hQ', hνc, hν, hw⟩ := hs (w - P.writhe o)
    rw [add_sub_cancel] at hw
    exact ⟨K, K', Q, oQ, Q', oQ', ν, hK, hK', hQ, hQ', hνc, hν, hw, (ν.writhe_eq hν).trans hw⟩
  intro n
  induction n using Int.induction_on with
  | zero => exact ⟨P, o, P', o', μ, hP, hP', hc, hcar, (add_zero _).symm⟩
  | succ k ih =>
    obtain ⟨Q, oQ, Q', oQ', ν, hQ, hQ', hνc, hν, hw⟩ := ih
    obtain ⟨R, oR, R', oR', ρ, hR, hR', hρc, hρ, hwR⟩ := ν.exists_add_curl hνc hν hQ hQ' true
    exact ⟨R, oR, R', oR', ρ, hR, hR', hρc, hρ, by rw [hwR, hw, if_pos rfl, add_assoc]⟩
  | pred k ih =>
    obtain ⟨Q, oQ, Q', oQ', ν, hQ, hQ', hνc, hν, hw⟩ := ih
    obtain ⟨R, oR, R', oR', ρ, hR, hR', hρc, hρ, hwR⟩ := ν.exists_add_curl hνc hν hQ hQ' false
    exact ⟨R, oR, R', oR', ρ, hR, hR', hρc, hρ, by
      rw [hwR, hw, if_neg Bool.false_ne_true, add_assoc, sub_eq_add_neg]⟩

end Link

end Knot
