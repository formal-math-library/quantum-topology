/-
Existence of a value of Milnor's invariant.
-/
import Canon.Knot.DiscStringLink.Milnor
import Canon.Lemmas.LinkHomotopy.Parallel.Meridians
import Canon.Lemmas.LinkHomotopy.Parallel.Parallels
import Canon.Lemmas.LinkHomotopy.Relation.Algebra

/-!
# Milnor's invariant has a value

The longitude of a parallel is congruent to a word in the bottom meridians.  Turns at the start of
the parallel multiply it by powers of the meridian of its string, which makes the exponent sum of
this string zero.

## Main results

* `LinkHomotopy.exists_isZeroFramedLongitudeWord`: a longitude word at every term.
* `LinkHomotopy.exists_isMilnorInvariant`: some integer is a value of the invariant.
-/

open Set Metric
open scoped unitInterval
open DiscStringLink (cylinder complement IsSmoothStringLink puncturedDisc IsArcSystem IsMeridianHom)

noncomputable section

namespace LinkHomotopy

/-- The class of a loop of a set, a product running along its first factor first. -/
def loopClassOp {X : Type*} [TopologicalSpace X] {S : Set X} {x : X} (hx : x ∈ S) (l : Path x x)
    (hl : ∀ t, l t ∈ S) : (FundamentalGroup S ⟨x, hx⟩)ᵐᵒᵖ :=
  MulOpposite.op (VanKampen.loopClass hx l hl)

/-- Homotopic loops have the same class. -/
theorem loopClassOp_eq {X : Type*} [TopologicalSpace X] {S : Set X} {x : X} (hx : x ∈ S)
    {l l' : Path x x} (h : l.HomotopicIn S l') :
    loopClassOp hx l h.mem_left = loopClassOp hx l' h.mem_right :=
  congrArg MulOpposite.op (congrArg FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.eq.2 h.2.2))

/-- The class of a product of loops. -/
theorem loopClassOp_trans {X : Type*} [TopologicalSpace X] {S : Set X} {x : X} (hx : x ∈ S)
    {l l' : Path x x} (hl : ∀ t, l t ∈ S) (hl' : ∀ t, l' t ∈ S) :
    loopClassOp hx (l.trans l') (Path.trans_mem hl hl') =
      loopClassOp hx l hl * loopClassOp hx l' hl' := by
  rw [loopClassOp, loopClassOp, loopClassOp, ← MulOpposite.op_mul, VanKampen.loopClass,
    Path.subtypeMk_trans l l' hl hl', Path.Homotopic.Quotient.mk_trans]
  rfl

variable {n : ℕ} {p : Fin n → ℂ} {L : Fin n → ℝ → ℂ × ℝ}

/-- The two faces of the cylinder meet the string link at its end points only. -/
theorem face_mem_complement (hL : IsSmoothStringLink p L) {z : ℂ} (hz : z ∈ puncturedDisc p)
    {h : ℝ} (hh : h = 0 ∨ h = 1) : (z, h) ∈ complement L := by
  refine ⟨⟨hz.1, by rcases hh with rfl | rfl <;> norm_num⟩, fun hmem => ?_⟩
  obtain ⟨i, s, hs, e⟩ := mem_iUnion.1 hmem
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · rw [(hL.2.2.1 i).1] at e
    exact hz.2 ⟨i, congrArg Prod.fst e⟩
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · rw [(hL.2.2.1 i).2] at e
    exact hz.2 ⟨i, congrArg Prod.fst e⟩
  have := (hL.2.2.2.1 i s ⟨h0, h1⟩).2
  rw [e] at this
  rcases hh with rfl | rfl
  · exact lt_irrefl _ this.1
  · exact lt_irrefl _ this.2

/-- The wall misses the string link. -/
theorem wall_mem_complement (hL : IsSmoothStringLink p L) (hp : ∀ i, ‖p i‖ < 1) {z : ℂ}
    (hz : ‖z‖ = 1) {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) : (z, h) ∈ complement L := by
  refine ⟨⟨mem_closedBall_zero_iff.2 hz.le, hh⟩, fun hmem => ?_⟩
  obtain ⟨i, s, hs, e⟩ := mem_iUnion.1 hmem
  rcases eq_or_lt_of_le hs.1 with rfl | h0
  · rw [(hL.2.2.1 i).1] at e
    exact (hp i).ne (by rw [show p i = z from congrArg Prod.fst e, hz])
  rcases eq_or_lt_of_le hs.2 with rfl | h1
  · rw [(hL.2.2.1 i).2] at e
    exact (hp i).ne (by rw [show p i = z from congrArg Prod.fst e, hz])
  have := (hL.2.2.2.1 i s ⟨h0, h1⟩).1
  rw [e, mem_ball_zero_iff, hz] at this
  exact lt_irrefl _ this

section Turns

variable {z q : ℂ}

/-- `k` turns about `z` from `q`. -/
def turnLoop (z q : ℂ) (k : ℤ) : Path q q where
  toFun t := z + (q - z) * Circle.exp (2 * Real.pi * k * t)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp [show 2 * Real.pi * (k : ℝ) = k * (2 * Real.pi) by ring, -Circle.coe_exp]

/-- The turns stay on their circle. -/
theorem turnLoop_mem (k : ℤ) (t : I) : turnLoop z q k t ∈ sphere z ‖q - z‖ := by
  rw [mem_sphere_iff_norm]
  simp [turnLoop, -Circle.coe_exp, Circle.norm_coe]

/-- Turns add. -/
theorem turnLoop_trans (k k' : ℤ) {S : Set ℂ} (hS : sphere z ‖q - z‖ ⊆ S) :
    ((turnLoop z q k).trans (turnLoop z q k')).HomotopicIn S (turnLoop z q (k + k')) := by
  let F : I → ℝ := fun t => (k : ℝ) * min (2 * (t : ℝ)) 1 + (k' : ℝ) * max (2 * (t : ℝ) - 1) 0
  have hval : ∀ t, (turnLoop z q k).trans (turnLoop z q k') t =
      z + (q - z) * Circle.exp (2 * Real.pi * F t) := by
    intro t
    simp only [Path.trans_apply, turnLoop, Path.coe_mk_mk, F]
    split_ifs with h
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      congr 3
      exact congrArg Circle.exp (by ring)
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_one, mul_add,
        Circle.exp_add, show 2 * Real.pi * (k : ℝ) = k * (2 * Real.pi) by ring,
        Circle.exp_int_mul_two_pi, one_mul]
      congr 3
      exact congrArg Circle.exp (by ring)
  refine Path.HomotopicIn.of_homotopy
    { toFun := fun w => z + (q - z) * Circle.exp
        (2 * Real.pi * ((1 - (w.1 : ℝ)) * F w.2 + w.1 * ((k + k') * w.2)))
      continuous_toFun := by fun_prop
      map_zero_left := fun t => by simp [hval]
      map_one_left := fun t => by simp [turnLoop, mul_assoc]
      prop' := fun u t ht => by
        rcases ht with rfl | rfl
        · simp [F]
        · show _ = ((turnLoop z q k).trans (turnLoop z q k')) 1
          rw [Path.target]
          have e : (1 - (u : ℝ)) * F 1 + u * ((k + k') * ((1 : I) : ℝ)) = ((k + k' : ℤ) : ℝ) := by
            simp [F]; norm_num; ring
          show z + (q - z) * (Circle.exp (2 * Real.pi *
            ((1 - (u : ℝ)) * F 1 + u * ((k + k') * ((1 : I) : ℝ)))) : ℂ) = q
          rw [e, show 2 * Real.pi * ((k + k' : ℤ) : ℝ) = (k + k' : ℤ) * (2 * Real.pi) by ring,
            Circle.exp_int_mul_two_pi]
          simp } fun w => hS ?_
  rw [mem_sphere_iff_norm]
  show ‖z + (q - z) * (Circle.exp _ : ℂ) - z‖ = _
  simp [-Circle.coe_exp, Circle.norm_coe]

end Turns

variable {a : Fin n → C(I, ℂ)}

/-- **Every term of the lower central series has a longitude word with framing zero.** -/
theorem exists_isZeroFramedLongitudeWord (b : puncturedDisc p) (hb : ‖(b : ℂ)‖ = 1)
    (ha : IsArcSystem p b a) (hL : IsSmoothStringLink p L) (j : Fin n) (N : ℕ) :
    ∃ w, DiscStringLink.IsZeroFramedLongitudeWord p b a L N j w := by
  have hp : ∀ i, ‖p i‖ < 1 := fun i => (ha.2.1 i).2 ▸ ha.2.2.2.1 i 1 one_ne_zero
  obtain ⟨e, he⟩ := Plane.exists_isMeridianHom ha
  obtain ⟨τ, K₀, hτ1, hτ, hK₀⟩ := exists_isParallel hL ha j
  choose τs hτs using Plane.exists_isMeridianAt ha
  let ι : C(puncturedDisc p, complement L) :=
    ⟨fun z => ⟨((z : ℂ), 0), face_mem_complement hL z.2 (Or.inl rfl)⟩, by fun_prop⟩
  have hι : ∀ z, (ι z : ℂ × ℝ) = ((z : ℂ), 0) := fun z => rfl
  have harc : ∀ s : I, s ≤ τ → a j s ∈ puncturedDisc p := fun s hs =>
    Plane.arc_mem_puncturedDisc ha j fun e => hτ1 (le_antisymm le_top (e ▸ hs))
  -- the arc up to the parameter
  let A : Path (b : ℂ) (a j τ) :=
    { toFun := fun t => a j (t * τ)
      continuous_toFun := by fun_prop
      source' := by simp [(ha.2.1 j).1]
      target' := by simp }
  have hA : ∀ t, A t ∈ puncturedDisc p := fun t => harc _ (mul_le_of_le_one_left bot_le le_top)
  have hcirc : sphere (p j) ‖a j τ - p j‖ ⊆ puncturedDisc p := hτ.sphere_subset hτ.1 le_rfl
  let T : ℤ → Path (a j τ) (a j τ) := turnLoop (p j) (a j τ)
  have hT : ∀ k t, T k t ∈ puncturedDisc p := fun k t => hcirc (turnLoop_mem k t)
  -- the turns give powers of the meridian
  let φ : Multiplicative ℤ → (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ := fun k =>
    loopClassOp b.2 ((A.trans (T k.toAdd)).trans A.symm)
      (Path.trans_mem (Path.trans_mem hA (hT _)) (Path.symm_mem hA))
  have hφ : ∀ k k', φ (k * k') = φ k * φ k' := by
    intro k k'
    have hA' := Path.symm_mem hA
    have h := hT k.toAdd
    have h' := hT k'.toAdd
    rw [← loopClassOp_trans]
    refine loopClassOp_eq b.2 (Path.HomotopicIn.symm ?_)
    refine (Path.HomotopicIn.assoc (Path.trans_mem hA h) hA'
      (Path.trans_mem (Path.trans_mem hA h') hA')).trans ?_
    refine ((Path.HomotopicIn.refl (Path.trans_mem hA h)).hcomp
      ((Path.HomotopicIn.assoc hA' (Path.trans_mem hA h') hA').symm.trans
        (((Path.HomotopicIn.assoc hA' hA h').symm.trans (((Path.HomotopicIn.symm_trans hA).hcomp
          (Path.HomotopicIn.refl h')).trans (Path.HomotopicIn.refl_trans h'))).hcomp
            (Path.HomotopicIn.refl hA')))).trans ?_
    refine (Path.HomotopicIn.assoc (Path.trans_mem hA h) h' hA').symm.trans
      (Path.HomotopicIn.hcomp ?_ (Path.HomotopicIn.refl hA'))
    exact (Path.HomotopicIn.assoc hA h h').trans ((Path.HomotopicIn.refl hA).hcomp
      (turnLoop_trans _ _ hcirc))
  have hpow : ∀ k : ℤ, φ (Multiplicative.ofAdd k) = e (FreeGroup.of j) ^ k := by
    intro k
    have hx : φ (Multiplicative.ofAdd 1) = e (FreeGroup.of j) := by
      have hτ' : ∀ i, Plane.IsMeridianAt p (a i) i (Function.update τs j τ i) := fun i => by
        rcases eq_or_ne i j with rfl | h
        · rw [Function.update_self]; exact hτ
        · rw [Function.update_of_ne h]; exact hτs i
      rw [(Plane.isMeridianHom_iff ha hτ').1 he j]
      have hu : Function.update τs j τ j = τ := Function.update_self ..
      simp only [hu]
      let P := (A.trans (T 1)).trans A.symm
      have hP : ∀ t, P t ∈ puncturedDisc p :=
        Path.trans_mem (Path.trans_mem hA (hT 1)) (Path.symm_mem hA)
      let f : I → I := fun t => ⟨max (3 * (t : ℝ) / 4) (3 * (t : ℝ) / 2 - 1 / 2),
        le_max_of_le_left (by linarith [t.2.1]), max_le (by linarith [t.2.2]) (by linarith [t.2.2])⟩
      have hf : Continuous f := by fun_prop
      have hf0 : f 0 = 0 := Subtype.ext (show max _ _ = (0 : ℝ) by norm_num)
      have hf1 : f 1 = 1 := Subtype.ext (show max _ _ = (1 : ℝ) by norm_num)
      refine loopClassOp_eq b.2 (l := P) ((Path.HomotopicIn.of_homotopy
        (Path.Homotopy.reparam P f hf hf0 hf1) fun x => hP _).trans (Path.HomotopicIn.of_segment
          fun t => ?_))
      have e1 : (P.reparam f hf hf0 hf1) t = Plane.meridianPath (a j) (p j) τ (ha.2.1 j).1 t := by
        show P (f t) = DiscStringLink.meridianCurve (a j) (p j) τ t
        have t0 := t.2.1
        have t1 := t.2.2
        unfold DiscStringLink.meridianCurve
        simp only [P, Path.trans_apply]
        by_cases g2 : (t : ℝ) ≤ 2 / 3
        · have hft : (f t : ℝ) = 3 * (t : ℝ) / 4 := max_eq_left (by linarith)
          rw [dif_pos (by rw [hft]; linarith)]
          by_cases g1 : (t : ℝ) ≤ 1 / 3
          · rw [dif_pos (show 2 * (f t : ℝ) ≤ 1 / 2 by rw [hft]; linarith), if_pos g1]
            refine congrArg (a j) (Subtype.ext ?_)
            rw [projIcc_of_mem _ ⟨by nlinarith [τ.2.1], by nlinarith [τ.2.1, τ.2.2]⟩]
            show 2 * (2 * (f t : ℝ)) * τ = _
            rw [hft]; ring
          · rw [dif_neg (show ¬ 2 * (f t : ℝ) ≤ 1 / 2 by rw [hft]; linarith), if_neg g1,
              if_pos g2]
            simp only [T, turnLoop, Path.coe_mk_mk]
            congr 3
            exact congrArg Circle.exp (by rw [hft]; push_cast; ring)
        · have hft : (f t : ℝ) = 3 * (t : ℝ) / 2 - 1 / 2 := max_eq_right (by linarith)
          rw [dif_neg (by rw [hft]; linarith), if_neg (by linarith), if_neg g2, Path.symm_apply]
          refine congrArg (a j) (Subtype.ext ?_)
          rw [projIcc_of_mem _ ⟨by nlinarith [τ.2.1], by nlinarith [τ.2.1, τ.2.2]⟩]
          show (1 - (2 * (f t : ℝ) - 1)) * τ = _
          rw [hft]; ring
      rw [e1, segment_same, singleton_subset_iff]
      exact hτ.mem ha t
    let Φ : Multiplicative ℤ →* (FundamentalGroup (puncturedDisc p) b)ᵐᵒᵖ := MonoidHom.mk' φ hφ
    show Φ (Multiplicative.ofAdd k) = _
    rw [← hx, show φ (Multiplicative.ofAdd 1) = Φ (Multiplicative.ofAdd 1) from rfl,
      ← map_zpow Φ, ← ofAdd_zsmul]
    simp
  -- the longitudes
  let C : Path ((a j τ, 1) : ℂ × ℝ) ((b : ℂ), 1) :=
    { toFun := fun t => (A.symm t, 1)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let D : Path (((b : ℂ), 1) : ℂ × ℝ) ((b : ℂ), 0) :=
    { toFun := fun t => ((b : ℂ), 1 - (t : ℝ))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  let A₀ : Path (((b : ℂ), 0) : ℂ × ℝ) (a j τ, 0) :=
    (A.map (Continuous.prodMk_left (0 : ℝ)))
  have hA₀ : ∀ t, A₀ t ∈ complement L := fun t => face_mem_complement hL (hA t) (Or.inl rfl)
  have hCD : ∀ t, C.trans D t ∈ complement L :=
    Path.trans_mem (fun t => face_mem_complement hL (hA _) (Or.inr rfl)) fun t =>
      wall_mem_complement hL hp hb ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
  have hends : ∀ {K : C(I × I, ℂ × ℝ)}, IsParallel L a j τ K →
      K (1, 0) = (a j τ, 0) ∧ K (1, 1) = (a j τ, 1) := fun {K} hK => by
    obtain ⟨v, hv, hK0, hK1⟩ := hK.ends 1
    rw [show v = τ from Subtype.ext (by simpa using hv)] at hK0 hK1
    exact ⟨hK0, hK1⟩
  let B : ∀ K : C(I × I, ℂ × ℝ), IsParallel L a j τ K →
      Path ((a j τ, 0) : ℂ × ℝ) (a j τ, 1) := fun K hK =>
    { toFun := fun s => K (1, s)
      continuous_toFun := by fun_prop
      source' := (hends hK).1
      target' := (hends hK).2 }
  have hB : ∀ {K} (hK : IsParallel L a j τ K) t, B K hK t ∈ complement L := fun hK t =>
    hK.mem 1 t one_ne_zero
  let lon : ∀ K : C(I × I, ℂ × ℝ), IsParallel L a j τ K →
      Path (((b : ℂ), 0) : ℂ × ℝ) ((b : ℂ), 0) := fun K hK => (A₀.trans (B K hK)).trans (C.trans D)
  have hlon : ∀ {K} (hK : IsParallel L a j τ K) t, lon K hK t ∈ complement L := fun hK =>
    Path.trans_mem (Path.trans_mem hA₀ (hB hK)) hCD
  -- the word
  obtain ⟨w₀, hw₀⟩ := exists_inv_mul_mem_lowerCentralSeries_complement hL ha he ι hι N
    (loopClassOp (ι b).2 (lon K₀ hK₀) (hlon hK₀))
  let expSum := FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0))
  let m : ℤ := (expSum w₀).toAdd
  obtain ⟨K, hK, hKturn, hKrest⟩ := hK₀.exists_turn hL ha hτ (-m)
  -- its longitude
  have key : loopClassOp (ι b).2 (lon K hK) (hlon hK) =
      (FundamentalGroup.map ι b).op (e (FreeGroup.of j) ^ (-m)) *
        loopClassOp (ι b).2 (lon K₀ hK₀) (hlon hK₀) := by
    rw [← hpow]
    let T₀ : Path ((a j τ, 0) : ℂ × ℝ) (a j τ, 0) :=
      (T (-m)).map (Continuous.prodMk_left (0 : ℝ))
    have hT₀ : ∀ t, T₀ t ∈ complement L := fun t => face_mem_complement hL (hT _ t) (Or.inl rfl)
    have eB : B K hK = T₀.trans (B K₀ hK₀) := Path.ext (funext fun s => by
      show K (1, s) = _
      rw [Path.trans_apply]
      split_ifs with h
      · rw [hKturn s h]
        simp only [T₀, T, turnLoop, Path.map_coe, Function.comp_apply, Path.coe_mk_mk]
      · rw [hKrest s (le_of_lt (not_le.1 h))]
        refine congrArg (fun x => K₀ ((1 : I), x)) ?_
        exact projIcc_of_mem _ _)
    let P₀ : Path (((b : ℂ), 0) : ℂ × ℝ) ((b : ℂ), 0) :=
      ((A.trans (T (-m))).trans A.symm).map (Continuous.prodMk_left (0 : ℝ))
    have hP₀ : ∀ t, P₀ t ∈ complement L := fun t => face_mem_complement hL
      (Path.trans_mem (Path.trans_mem hA (hT _)) (Path.symm_mem hA) t) (Or.inl rfl)
    have eι : (FundamentalGroup.map ι b).op (φ (Multiplicative.ofAdd (-m))) =
        loopClassOp (ι b).2 P₀ hP₀ := by
      refine congrArg MulOpposite.op (congrArg Path.Homotopic.Quotient.mk ?_)
      exact Path.ext (funext fun t => Subtype.ext rfl)
    have eP : P₀ = (A₀.trans T₀).trans A₀.symm := by
      simp only [P₀, A₀, T₀, Path.map_trans, Path.map_symm]
    rw [eι, ← loopClassOp_trans]
    refine loopClassOp_eq (ι b).2 ?_
    show ((A₀.trans (B K hK)).trans (C.trans D)).HomotopicIn _ _
    rw [eB, eP]
    have hB₀ := hB hK₀
    have hA₀' := Path.symm_mem hA₀
    have hAT := Path.trans_mem hA₀ hT₀
    refine (((Path.HomotopicIn.assoc hA₀ hT₀ hB₀).symm).hcomp (Path.HomotopicIn.refl hCD)).trans ?_
    refine Path.HomotopicIn.symm ?_
    refine (Path.HomotopicIn.assoc hAT hA₀' (Path.trans_mem (Path.trans_mem hA₀ hB₀) hCD)).trans ?_
    refine Path.HomotopicIn.trans ?_ (Path.HomotopicIn.assoc hAT hB₀ hCD).symm
    refine (Path.HomotopicIn.refl hAT).hcomp ?_
    refine (Path.HomotopicIn.assoc hA₀' (Path.trans_mem hA₀ hB₀) hCD).symm.trans
      (Path.HomotopicIn.hcomp ?_ (Path.HomotopicIn.refl hCD))
    exact (Path.HomotopicIn.assoc hA₀' hA₀ hB₀).symm.trans
      (((Path.HomotopicIn.symm_trans hA₀).hcomp (Path.HomotopicIn.refl hB₀)).trans
        (Path.HomotopicIn.refl_trans hB₀))
  let w := FreeGroup.of j ^ (-m) * w₀
  refine ⟨w, hb, ha, hL, e, ι, K, τ, (lon K hK).subtypeMk (hlon hK), he, hι, hτ1, hK.start,
    hK.ends, hK.mem, fun t => ?_, ?_, ?_⟩
  · show lon K hK t = _
    have t0 := t.2.1
    have t1 := t.2.2
    simp only [lon, Path.trans_apply]
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [dif_pos h]
      by_cases h' : (t : ℝ) ≤ 1 / 4
      · rw [dif_pos (show 2 * (t : ℝ) ≤ 1 / 2 by linarith), if_pos h']
        refine Prod.ext (congrArg (a j) ?_) rfl
        refine Subtype.ext ?_
        rw [projIcc_of_mem _ ⟨by nlinarith [τ.2.1], by nlinarith [τ.2.1, τ.2.2]⟩]
        show 2 * (2 * (t : ℝ)) * τ = _
        ring
      · rw [dif_neg (show ¬ 2 * (t : ℝ) ≤ 1 / 2 by linarith), if_neg h', if_pos h]
        refine congrArg (fun x => K ((1 : I), x)) (Subtype.ext ?_)
        rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩]
        show 2 * (2 * (t : ℝ)) - 1 = _
        ring
    · rw [dif_neg h, if_neg (show ¬ (t : ℝ) ≤ 1 / 4 by linarith), if_neg h]
      by_cases h' : (t : ℝ) ≤ 3 / 4
      · rw [dif_pos (show 2 * (t : ℝ) - 1 ≤ 1 / 2 by linarith), if_pos h']
        refine Prod.ext (congrArg (a j) ?_) rfl
        refine Subtype.ext ?_
        rw [projIcc_of_mem _ ⟨by nlinarith [τ.2.1], by nlinarith [τ.2.1, τ.2.2]⟩]
        show (1 - 2 * (2 * (t : ℝ) - 1)) * τ = _
        ring
      · rw [dif_neg (show ¬ 2 * (t : ℝ) - 1 ≤ 1 / 2 by linarith), if_neg h']
        exact Prod.ext rfl (show 1 - (2 * (2 * (t : ℝ) - 1) - 1) = 4 * (1 - (t : ℝ)) by ring)
  · show expSum w = 1
    refine Multiplicative.toAdd.injective ?_
    simp only [w, map_mul, map_zpow, toAdd_mul, toAdd_zpow, toAdd_one, expSum,
      FreeGroup.lift_apply_of]
    simp [m, expSum]
  · change ((FundamentalGroup.map ι b).op (e w))⁻¹ *
      loopClassOp (ι b).2 (lon K hK) (hlon hK) ∈ _
    rw [key, show e w = e (FreeGroup.of j) ^ (-m) * e w₀ by rw [map_mul, map_zpow],
      map_mul (FundamentalGroup.map ι b).op, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact hw₀

/-- **Milnor's invariant has a value.** -/
theorem exists_isMilnorInvariant (b : puncturedDisc p) (hb : ‖(b : ℂ)‖ = 1)
    (ha : IsArcSystem p b a) (hL : IsSmoothStringLink p L) {J : List (Fin n)} (hJ : J ≠ [])
    (j : Fin n) : ∃ μ, DiscStringLink.IsMilnorInvariant p b a L J j μ :=
  let ⟨w, hw⟩ := exists_isZeroFramedLongitudeWord b hb ha hL j J.length
  ⟨_, hJ, w, hw, rfl⟩

end LinkHomotopy

end
