/-
The Euler characteristic of a space glued from squares.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Realise.Squares.Structure
import Canon.Lemmas.NormalSurfaces.Surface.PolygonEuler
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.Surface.PolygonSurface.HalfDisc

/-!
# The Euler characteristic of glued squares

Each square is a polygon with four sides, so the glued squares have the Euler characteristic of
a presentation: the points of corners, less two edges for each square, plus the squares.

## Main results

* `FloerTheory.BorderedUniqueness.SquareGluing.eulerCharacteristic_space`: the count.
-/

noncomputable section

open Set Metric Complex AlgebraicTopology Surface

namespace FloerTheory.BorderedUniqueness

theorem interior_square : interior square = openSquare := by
  have h : square = Icc (-(1 / 2 : ℝ)) (1 / 2) ×ℂ Icc (-(1 / 2)) (1 / 2) := by
    ext z
    simp [square, mem_reProdIm, abs_le]
  rw [h, interior_reProdIm, interior_Icc]
  ext z
  simp [openSquare, mem_reProdIm, abs_lt]

theorem convex_square : Convex ℝ square := fun x hx y hy a b ha hb hab => by
  obtain ⟨h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := hy
  rw [abs_le] at h1 h2 h3 h4
  simp only [square, mem_ofPred_eq, add_re, smul_re, add_im, smul_im, abs_le, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    nlinarith [mul_le_mul_of_nonneg_left h1.1 ha, mul_le_mul_of_nonneg_left h1.2 ha,
      mul_le_mul_of_nonneg_left h2.1 ha, mul_le_mul_of_nonneg_left h2.2 ha,
      mul_le_mul_of_nonneg_left h3.1 hb, mul_le_mul_of_nonneg_left h3.2 hb,
      mul_le_mul_of_nonneg_left h4.1 hb, mul_le_mul_of_nonneg_left h4.2 hb]

/-- The side with the number `k`. -/
def sideIndex (k : Fin 4) : ZMod 4 :=
  k

/-- A disc onto the square that runs along each side evenly. -/
theorem exists_square_disc :
    ∃ f : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧ MapsTo f (closedBall 0 1) square ∧
      InjOn f (closedBall 0 1) ∧ SurjOn f (closedBall 0 1) square ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (f z ∈ openSquare ↔ ‖z‖ < 1)) ∧
      ∀ k : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1, f (rim 4 ((k : ℕ) + t)) = sidePoint (sideIndex k) t := by
  let γ : ℝ → ℂ := fun T => if T ≤ 1 then sidePoint 0 T else if T ≤ 2 then sidePoint 1 (T - 1)
    else if T ≤ 3 then sidePoint 2 (T - 2) else sidePoint 3 (T - 3)
  have hγ : ∀ k : Fin 4, ∀ t ∈ Icc (0 : ℝ) 1, γ ((k : ℕ) + t) = sidePoint (sideIndex k) t := by
    intro k t ht
    rcases ht.1.eq_or_lt with rfl | h0
    · fin_cases k <;> norm_num [γ, sideIndex, sidePoint_one, vertex]
      all_goals rfl
    · have := ht.2
      fin_cases k <;> simp only [γ, sideIndex] <;> norm_num
      · rw [if_pos ht.2]; rfl
      · rw [if_neg (by linarith), if_pos (by linarith)]; rfl
      · rw [if_neg (by linarith), if_neg (by linarith), if_pos (by linarith)]; rfl
      · rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith)]; rfl
  have hcases : ∀ T ∈ Icc (0 : ℝ) 4, ∃ k : Fin 4, ∃ t ∈ Icc (0 : ℝ) 1, T = (k : ℕ) + t := by
    intro T hT
    rcases le_total T 1 with h | h
    · exact ⟨0, T, ⟨hT.1, h⟩, by simp⟩
    rcases le_total T 2 with h2 | h2
    · exact ⟨1, T - 1, ⟨by linarith, by linarith⟩, by simp⟩
    rcases le_total T 3 with h3 | h3
    · exact ⟨2, T - 2, ⟨by linarith, by linarith⟩, by simp⟩
    · exact ⟨3, T - 3, ⟨by linarith, by linarith [hT.2]⟩, by simp⟩
  have hc : Continuous γ := by
    have hsp := continuous_sidePoint
    refine continuous_if_le continuous_id continuous_const (hsp 0).continuousOn
      (continuous_if_le continuous_id continuous_const ((hsp 1).comp (by fun_prop)).continuousOn
        (continuous_if_le continuous_id continuous_const ((hsp 2).comp (by fun_prop)).continuousOn
          ((hsp 3).comp (by fun_prop)).continuousOn ?_).continuousOn ?_).continuousOn ?_
    · intro T hT
      have hT' : T = 3 := hT
      subst hT'
      norm_num [sidePoint_one, vertex]
    · intro T hT
      have hT' : T = 2 := hT
      subst hT'
      norm_num [sidePoint_one, vertex]
    · intro T hT
      have hT' : T = 1 := hT
      subst hT'
      norm_num [sidePoint_one, vertex]
  have hinj : InjOn γ (Ico (0 : ℝ) (4 : ℕ)) := by
    intro T hT T' hT' he
    have hT4 : T < 4 := by exact_mod_cast hT.2
    have hT4' : T' < 4 := by exact_mod_cast hT'.2
    obtain ⟨k, t, ht, rfl, ht1⟩ : ∃ k : Fin 4, ∃ t ∈ Icc (0 : ℝ) 1, T = (k : ℕ) + t ∧ t < 1 := by
      obtain ⟨k, t, ht, rfl⟩ := hcases T ⟨hT.1, hT4.le⟩
      rcases ht.2.eq_or_lt with rfl | h
      · have hk : (k : ℕ) + 1 < 4 := by exact_mod_cast hT4
        exact ⟨⟨k + 1, hk⟩, 0, by simp, by simp, zero_lt_one⟩
      · exact ⟨k, t, ht, rfl, h⟩
    obtain ⟨k', t', ht', rfl, ht1'⟩ : ∃ k : Fin 4, ∃ t ∈ Icc (0 : ℝ) 1, T' = (k : ℕ) + t ∧ t < 1 := by
      obtain ⟨k, t, ht, rfl⟩ := hcases T' ⟨hT'.1, hT4'.le⟩
      rcases ht.2.eq_or_lt with rfl | h
      · have hk : (k : ℕ) + 1 < 4 := by exact_mod_cast hT4'
        exact ⟨⟨k + 1, hk⟩, 0, by simp, by simp, zero_lt_one⟩
      · exact ⟨k, t, ht, rfl, h⟩
    rw [hγ k t ht, hγ k' t' ht'] at he
    rcases ht.1.eq_or_lt with rfl | h0
    · rcases ht'.1.eq_or_lt with rfl | h0'
      · rw [show k = k' from vertex_injective he]
      · obtain ⟨-, h⟩ := sidePoint_inj ⟨h0', ht1'⟩ ht he
        linarith
    · obtain ⟨h, rfl⟩ := sidePoint_inj ⟨h0, ht1⟩ ht' he.symm
      rw [show k' = k from h]
  have himg : γ '' Icc (0 : ℝ) (4 : ℕ) = frontier square := by
    rw [isCompact_square.isClosed.frontier_eq, interior_square]
    refine subset_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨T, hT, rfl⟩
      obtain ⟨k, t, ht, rfl⟩ := hcases T (by simpa using hT)
      rw [hγ k t ht]
      exact ⟨sidePoint_mem _ ht, sidePoint_notMem_openSquare _ _⟩
    · obtain ⟨k, t, ht, rfl⟩ := exists_sidePoint hz.1 hz.2
      obtain ⟨k, rfl⟩ : ∃ k' : Fin 4, sideIndex k' = k := ⟨k, rfl⟩
      refine ⟨(k : ℕ) + t, ?_, hγ k t ht⟩
      have hk : (k : ℕ) + 1 ≤ 4 := k.2
      have hk' : ((k : ℕ) : ℝ) + 1 ≤ 4 := by exact_mod_cast hk
      exact ⟨add_nonneg (Nat.cast_nonneg _) ht.1, by push_cast; linarith [ht.2]⟩
  have h04 : γ 0 = γ (4 : ℕ) := by
    norm_num [γ, sidePoint_one, vertex]
    rfl
  obtain ⟨f, g, hf, hfm, -, hgm, hgf, hfg, hfr, hft⟩ := exists_disc_loop (n := 4) convex_square
    isCompact_square ⟨0, by rw [interior_square]; simp [openSquare]⟩ (by norm_num)
    hc.continuousOn h04 hinj himg
  refine ⟨f, hf, hfm, fun z hz w hw h => by rw [← hgf z hz, h, hgf w hw],
    fun w hw => ⟨g w, hgm hw, hfg w hw⟩, fun z hz => ?_, fun k t ht => ?_⟩
  · rw [← interior_square, ← isCompact_square.isClosed.closure_eq,
      lt_iff_le_and_ne, and_iff_right (mem_closedBall_zero_iff.1 hz), Ne, ← hfr z hz,
      isCompact_square.isClosed.closure_eq, isCompact_square.isClosed.frontier_eq, mem_sdiff,
      not_and, not_not]
    exact ⟨fun h _ => h, fun h => h (hfm hz)⟩
  · rw [hft _ ⟨add_nonneg (Nat.cast_nonneg _) ht.1, ?_⟩, hγ k t ht]
    have hk : (k : ℕ) + 1 ≤ 4 := k.2
    have hk' : ((k : ℕ) : ℝ) + 1 ≤ 4 := by exact_mod_cast hk
    push_cast
    linarith [ht.2]

namespace SquareGluing

variable {Q : Type} [Finite Q] (S : SquareGluing Q)

/-- **The Euler characteristic of glued squares.** -/
theorem eulerCharacteristic_space :
    eulerCharacteristic S.Space =
      (Nat.card (Quotient (Equiv.Perm.SameCycle.setoid S.rot)) : ℤ) - Nat.card Q := by
  have : Fintype Q := Fintype.ofFinite Q
  classical
  obtain ⟨f, hf, hfm, hfi, hfs, hfo, hft⟩ := exists_square_disc
  let pr : ℂ → square := fun w =>
    if h : w ∈ square then ⟨w, h⟩ else ⟨0, by simp [square]⟩
  have hpr : ∀ z ∈ closedBall (0 : ℂ) 1, ((pr (f z) : square) : ℂ) = f z := fun z hz => by
    simp [pr, hfm hz]
  let φ : Q → ℂ → S.Space := fun q z => S.pt ⟨q, pr (f z)⟩
  have hside : ∀ (q : Q) (k : Fin 4) (t : Icc (0 : ℝ) 1),
      φ q (rim 4 ((k : ℕ) + t)) = S.pt (S.side (q, sideIndex k) t) := fun q k t => by
    refine congrArg S.pt (S.point_ext rfl ?_)
    rw [hpr _ (rim_mem_closedBall _ _), hft k t t.2]
    rfl
  let P : PolygonPresentation S.Space Q :=
    { sides := fun _ => 4
      two_le := fun _ => by norm_num
      map := φ
      continuousOn := fun q => by
        rw [continuousOn_iff_continuous_domRestrict]
        refine S.continuous_pt.comp (continuous_sigmaMk.comp
          ((((continuousOn_iff_continuous_domRestrict.1 hf)).subtype_mk fun z => hfm z.2).congr
            fun z => Subtype.ext (hpr z z.2).symm))
      partner := fun s => ⟨(S.pair (s.1, sideIndex s.2)).1, (S.pair (s.1, sideIndex s.2)).2⟩
      partner_partner := fun ⟨q, k⟩ => by
        simp only [sideIndex, Prod.mk.eta, S.pair_pair]
      partner_ne := fun ⟨q, k⟩ h => S.pair_ne (q, sideIndex k) (by
        obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
        exact Prod.ext h1 (eq_of_heq h2))
      flipped := fun _ => true
      glue := fun s t ht => by
        rw [hside s.1 s.2 ⟨t, ht⟩, show turnParam true t = 1 - t from if_pos rfl]
        exact ((hside _ _ (flipTime ⟨t, ht⟩)).trans (S.pt_side_pair _ _)).symm
      cover := fun x => by
        obtain ⟨⟨q, w⟩, rfl⟩ := S.surjective_pt x
        obtain ⟨z, hz, hzw⟩ := hfs w.2
        exact ⟨q, z, hz, congrArg S.pt (S.point_ext rfl ((hpr z hz).trans hzw))⟩
      interior_inj := fun q z hz q' w hw h => by
        have hz' := ball_subset_closedBall hz
        have ho : ((pr (f z) : square) : ℂ) ∈ openSquare := by
          rw [hpr z hz', hfo z hz']
          exact mem_ball_zero_iff.1 hz
        have e := (S.pt_eq_pt_inner (p := ⟨q, pr (f z)⟩) ho).1 h.symm
        have e1 : q' = q := congrArg Sigma.fst e
        refine ⟨e1, hfi hw hz' ?_⟩
        rw [← hpr w hw, ← hpr z hz']
        exact congrArg (fun p : S.Point => p.2.1) e
      side_inj := fun s t ht q' w hw h => by
        have h' : S.pt (S.side (s.1, sideIndex s.2) ⟨t, Ioo_subset_Icc_self ht⟩) =
            S.pt ⟨q', pr (f w)⟩ := (hside s.1 s.2 ⟨t, _⟩).symm.trans h.symm
        have key : ∀ (k : Fin 4) (u : Icc (0 : ℝ) 1) (q : Q),
            (⟨q', pr (f w)⟩ : S.Point) = S.side (q, sideIndex k) u →
              q' = q ∧ w = rim 4 ((k : ℕ) + u) := fun k u q e => by
          refine ⟨congrArg Sigma.fst e, hfi hw (rim_mem_closedBall _ _) ?_⟩
          rw [← hpr w hw, hft k u u.2]
          exact congrArg (fun p : S.Point => p.2.1) e
        rcases (S.pt_eq_pt_side ht).1 h' with e | e
        · exact Or.inl (key s.2 ⟨t, _⟩ s.1 e)
        · refine Or.inr ?_
          rw [show turnParam true t = 1 - t from if_pos rfl]
          exact key _ (flipTime ⟨t, Ioo_subset_Icc_self ht⟩) _ e }
  have hcar : NormalSurfaces.carrier P univ = univ := eq_univ_of_forall fun x => by
    obtain ⟨q, z, hz, h⟩ := P.cover x
    exact ⟨q, trivial, z, hz, h⟩
  have hcorner : NormalSurfaces.cornerSet P univ = {x | S.IsVertexPoint x} := by
    ext x
    constructor
    · rintro ⟨s, -, rfl⟩
      exact ⟨(s.1, sideIndex s.2), hside s.1 s.2 ⟨0, left_mem_Icc.2 zero_le_one⟩⟩
    · rintro ⟨⟨q, k⟩, rfl⟩
      exact ⟨⟨q, k⟩, trivial, hside q k ⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  have hV : {x | S.IsVertexPoint x}.ncard =
      Nat.card (Quotient (Equiv.Perm.SameCycle.setoid S.rot)) := by
    let g : Quotient (Equiv.Perm.SameCycle.setoid S.rot) → S.Space :=
      Quotient.lift (fun c => S.pt (S.vert c)) fun c c' h => S.pt_vert_eq.2 h
    have hg : Function.Injective g := fun a b => by
      induction a using Quotient.ind
      induction b using Quotient.ind
      exact fun h => Quotient.sound (S.pt_vert_eq.1 h)
    have hr : range g = {x | S.IsVertexPoint x} := by
      ext x
      constructor
      · rintro ⟨a, rfl⟩
        induction a using Quotient.ind with
        | _ c => exact ⟨c, rfl⟩
      · rintro ⟨c, rfl⟩
        exact ⟨Quotient.mk _ c, rfl⟩
    rw [← hr, ← Nat.card_coe_set_eq, Nat.card_range_of_injective hg]
  have hχ := NormalSurfaces.two_mul_eulerCharacteristic_carrier (P := P) (univ : Set Q)
  rw [eulerCharacteristic_eq_of_homeomorph
    ((Homeomorph.setCongr hcar).trans (Homeomorph.Set.univ _)), hcorner, hV] at hχ
  have h0 : {s : P.Side | s.1 ∈ (univ : Set Q) ∧ (P.partner s).1 ∉ (univ : Set Q)} = ∅ := by simp
  have h1 : {s : P.Side | s.1 ∈ (univ : Set Q)}.ncard = 4 * Nat.card Q := by
    simp only [mem_univ, ofPred_true, ncard_univ, Nat.card_eq_fintype_card]
    exact Fintype.card_sigma.trans (by simp [P, mul_comm])
  rw [h0, h1, ncard_empty, ncard_univ] at hχ
  push_cast at hχ
  linarith

end SquareGluing

end FloerTheory.BorderedUniqueness

end
