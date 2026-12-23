/-
The cappings of a Seifert surface in the closure of a knot by an annulus.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Twist
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.AnnulusLog
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ExteriorClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertClosure

/-!
# The cappings of a Seifert surface

In the closure of the exterior of a knot by an annulus a Seifert surface is closed up by a strip
over an arc of the annulus, and the arc may wind round the annulus.  A twist of the annulus makes it
straight, so any two cappings correspond by a diffeomorphism of the closed manifold that fixes the
exterior.

## Main results

* `InstantonKnot.exists_twist_of_isSeifertCapping`: the twist.
-/

open Set Topology Real Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis GaugeAnalysis.KnotClosure Surface.AnnulusTwist
open GaugeAnalysis.KnotExterior (Shell collar meridianSutures)
open Metric (sphere)

section Glue

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}
  {oM : Manifold.Orientation (𝓡 3) M}

omit [CompactSpace M] in
/-- Points of the exterior over the top and the bottom of the square have one image. -/
private theorem inclM_boundaryPoint_neg {s : ℝ} (hs : s ∈ Icc (π / 4) (3 * π / 4)) {w : ℂ}
    (hw : ‖w‖ = 1) : inclM (boundaryPoint T (-s) w hw) = inclM (boundaryPoint T s w hw) := by
  have h1 : (squarePoint 1 (Circle.exp s : ℂ)).im = 1 := by
    rw [im_squarePoint_eq_one_iff (circle_re_sq_add _), Circle.coe_exp,
      Complex.exp_ofReal_mul_I_im]
    rcases le_total s (π / 2) with h | h
    · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h hs.1
    · rw [← sin_pi_sub s]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
        (by linarith [hs.2])
  have h2 : squarePoint 1 (Circle.exp (-s) : ℂ) =
      starRingEnd ℂ (squarePoint 1 (Circle.exp s : ℂ)) := by
    rw [Circle.exp_neg, Circle.coe_inv_eq_conj]
    apply Complex.ext <;> simp [squarePoint, squareRadius]
  rw [inclM_of_norm_eq hw rfl, inclM_of_norm_eq hw rfl]
  refine congrArg _ (Subtype.ext ?_)
  show (toPiece T (T 0 (-s, w))).1 = (toPiece T (T 0 (s, w))).1
  rw [coe_toPiece_boundary hw, coe_toPiece_boundary hw, h2, squareInTorus, squareInTorus,
    Complex.conj_re, Complex.conj_im, h1]
  exact congrArg (torusPoint _ _) (Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩)

/-- The points of the exterior that have one image lie over each other at the top and at the bottom
of the square. -/
private theorem exists_boundaryPoint_of_inclM_eq (hT : T.PreservesOrientation oM) {x y : Shell T}
    (hx : x ∈ (meridianSutures T oM hT).rPlus) (hy : y ∈ (meridianSutures T oM hT).rMinus)
    (h : inclM x = inclM y) : ∃ s ∈ Icc (π / 4) (3 * π / 4), ∃ (w : ℂ) (hw : ‖w‖ = 1),
      x = boundaryPoint T s w hw ∧ y = boundaryPoint T (-s) w hw := by
  obtain ⟨t, w, hw, e⟩ :=
    (KnotExterior.levelFn_eq_zero_iff T _).1 ((KnotExterior.Shell.mem_boundary_iff x).1 hx.1)
  have hexp := Circle.exp_arg (Circle.exp t)
  have hsin : sin (π / 4) ≤ sin (Complex.arg (Circle.exp t : ℂ)) := by
    have h1 := (im_squarePoint_eq_one_iff (circle_re_sq_add _)).1
      ((mem_rPlus_iff_top hw e.symm).1 hx)
    rwa [← hexp, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h1
  set s := Complex.arg (Circle.exp t : ℂ)
  have hs0 : -π < s := Complex.neg_pi_lt_arg _
  have hs1 : s ≤ π := Complex.arg_le_pi _
  have hpos : 0 < sin (π / 4) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
  have hs2 : 0 < s := not_le.1 fun h1 =>
    (hpos.trans_le hsin).not_ge (sin_nonpos_of_nonpos_of_neg_pi_le h1 hs0.le)
  have hs : s ∈ Icc (π / 4) (3 * π / 4) := by
    constructor <;> by_contra h1 <;> refine hsin.not_gt ?_
    · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith [pi_pos]) (not_le.1 h1)
    · rw [← sin_pi_sub s]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith [pi_pos])
        (by linarith [not_le.1 h1])
  have hxs : x = boundaryPoint T s w hw := Shell.isEmbedding_val.injective
    (e.symm.trans (tube_apply_eq_of_exp_eq T hexp.symm w))
  refine ⟨s, hs, w, hw, hxs, ?_⟩
  have hdis := (meridianSutures T oM hT).disjoint_rPlus_rMinus
  have hm : boundaryPoint T (-s) w hw ∈ (meridianSutures T oM hT).rMinus := by
    rw [mem_rMinus_iff_bottom hw rfl, im_squarePoint_eq_neg_one_iff (circle_re_sq_add _),
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_neg]
    exact neg_le_neg hsin
  refine injOn_inclM (Or.inl rfl) (A := (meridianSutures T oM hT).rPlus)
    (fun z t w hw h hz e => hz ((mem_rPlus_iff_top (hT := hT) hw h).2 e))
    (disjoint_right.1 hdis hy) (disjoint_right.1 hdis hm) ?_
  rw [← h, hxs, inclM_boundaryPoint_neg hs hw]

omit [CompactSpace M] in
/-- The top and the bottom of the thickened annulus are glued. -/
private theorem inclT_top (u : Circle × unitInterval) :
    inclT (T := T) (⟨1, by norm_num⟩, u) = inclT (⟨-1, by norm_num⟩, u) :=
  congrArg (gluing T).inr (Subtype.ext (congrArg (torusPoint _ _)
    (Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩)))

omit [CompactSpace M] in
/-- Every point of the thickened annulus is glued to one below the top, over the same point of the
annulus. -/
private theorem exists_ne_one (q : Icc (-1 : ℝ) 1 × Circle × unitInterval) :
    ∃ t : Icc (-1 : ℝ) 1, (t : ℝ) ≠ 1 ∧ inclT (T := T) (t, q.2) = inclT q ∧
      ∀ b : Icc (-1 : ℝ) 1 × Circle × unitInterval → ℝ,
        (∀ p, b (⟨1, by norm_num⟩, p) = b (⟨-1, by norm_num⟩, p)) → b (t, q.2) = b q := by
  by_cases hq : (q.1 : ℝ) = 1
  · have h1 : q = (⟨1, by norm_num⟩, q.2) := Prod.ext (Subtype.ext hq) rfl
    refine ⟨⟨-1, by norm_num⟩, by norm_num, ?_, fun b hb => ?_⟩
    · exact (inclT_top q.2).symm.trans (congrArg inclT h1.symm)
    · exact (hb q.2).symm.trans (congrArg b h1.symm)
  · exact ⟨q.1, hq, rfl, fun _ _ => rfl⟩

/-- A function on the exterior and one on the thickened annulus fit together to a function on the
closed manifold if they agree on the annuli, if the second agrees at the top and at the bottom, and
if the first does so up to whole turns. -/
private theorem exists_continuous_glue (hT : T.PreservesOrientation oM) {a : Shell T → ℝ}
    (ha : Continuous a) {b : Icc (-1 : ℝ) 1 × Circle × unitInterval → ℝ} (hb : Continuous b)
    (hab : ∀ i z (t : Icc (-1 : ℝ) 1), a (collar i (z, (t : ℝ))) = b (t, annulusEdge i z))
    (hbt : ∀ p, b (⟨1, by norm_num⟩, p) = b (⟨-1, by norm_num⟩, p))
    (hexp : ∀ x y, inclM x = inclM y → Circle.exp (a x) = Circle.exp (a y)) :
    ∃ f : Closed T → ℝ, Continuous f ∧ (∀ x, f (inclM x) = a x) ∧ ∀ q, f (inclT q) = b q := by
  have hcont (w : ℂ) (hw : ‖w‖ = 1) : Continuous fun s => boundaryPoint T s w hw :=
    Shell.isEmbedding_val.continuous_iff.2 ((T.continuous 0).comp (by fun_prop))
  have hedge (w : ℂ) (hw : ‖w‖ = 1) : a (boundaryPoint T (π / 4) w hw) =
      a (boundaryPoint T (-(π / 4)) w hw) := by
    let z : Circle := turnPoint 0 ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
    have hz : KnotExterior.discPoint 0 (z : ℂ) = w := KnotExterior.discPoint_discPoint 0 w
    have h1 : boundaryPoint T (π / 4) w hw = collar 0 (z, 1) :=
      Shell.isEmbedding_val.injective (by
        show T 0 (π / 4, w) = T 0 (KnotExterior.annulusParam 0 1, KnotExterior.discPoint 0 z)
        rw [hz]
        simp [KnotExterior.annulusParam, KnotExterior.sutureParam, KnotExterior.sideSign])
    have h2 : boundaryPoint T (-(π / 4)) w hw = collar 0 (z, -1) :=
      Shell.isEmbedding_val.injective (by
        show T 0 (-(π / 4), w) = T 0 (KnotExterior.annulusParam 0 (-1), KnotExterior.discPoint 0 z)
        rw [hz]
        simp [KnotExterior.annulusParam, KnotExterior.sutureParam, KnotExterior.sideSign])
    rw [h1, h2]
    exact (hab 0 z ⟨1, by norm_num⟩).trans ((hbt _).trans (hab 0 z ⟨-1, by norm_num⟩).symm)
  have hpair {x y : Shell T} (hx : x ∈ (meridianSutures T oM hT).rPlus)
      (hy : y ∈ (meridianSutures T oM hT).rMinus) (h : inclM x = inclM y) : a x = a y := by
    obtain ⟨s, hs, w, hw, rfl, rfl⟩ := exists_boundaryPoint_of_inclM_eq hT hx hy h
    have : PreconnectedSpace (Icc (π / 4) (3 * π / 4)) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    exact congrFun (Circle.eq_of_exp_eq
      (F := fun s : Icc (π / 4) (3 * π / 4) => a (boundaryPoint T s w hw))
      (G := fun s : Icc (π / 4) (3 * π / 4) => a (boundaryPoint T (-s) w hw))
      (ha.comp ((hcont w hw).comp continuous_subtype_val))
      (ha.comp ((hcont w hw).comp continuous_subtype_val.neg))
      (fun s => hexp _ _ (inclM_boundaryPoint_neg s.2 hw).symm)
      ⟨π / 4, by constructor <;> linarith [pi_pos]⟩ (hedge w hw)) ⟨s, hs⟩
  have hMM {x y : Shell T} (h : inclM x = inclM y) : a x = a y := by
    by_contra hne
    have hxy : x ≠ y := fun e => hne (congrArg a e)
    have hdis := disjoint_left.1 (meridianSutures T oM hT).disjoint_rPlus_rMinus
    have h1 : x ∈ (meridianSutures T oM hT).rMinus ∨ y ∈ (meridianSutures T oM hT).rMinus := by
      by_contra! h1
      exact hxy (injOn_inclM (Or.inr rfl) (A := (meridianSutures T oM hT).rMinus)
        (fun z t w hw h hz e => hz ((mem_rMinus_iff_bottom (hT := hT) hw h).2 e)) h1.1 h1.2 h)
    have h2 : x ∈ (meridianSutures T oM hT).rPlus ∨ y ∈ (meridianSutures T oM hT).rPlus := by
      by_contra! h1
      exact hxy (injOn_inclM (Or.inl rfl) (A := (meridianSutures T oM hT).rPlus)
        (fun z t w hw h hz e => hz ((mem_rPlus_iff_top (hT := hT) hw h).2 e)) h1.1 h1.2 h)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact hdis h2 h1
    · exact hne (hpair h2 h1 h.symm).symm
    · exact hne (hpair h2 h1 h)
    · exact hdis h2 h1
  have hMT {x : Shell T} {q : Icc (-1 : ℝ) 1 × Circle × unitInterval} (h : inclM x = inclT q) :
      a x = b q := by
    obtain ⟨i, hi⟩ := eq_sideLevel_of_inclM_eq_inclT h
    have hq : annulusEdge i (turnPoint i q.2.1) = q.2 :=
      Prod.ext (turnPoint_turnPoint i _) hi.symm
    have h1 := inclT_edge (T := T) i (turnPoint i q.2.1) q.1
    have h2 := hab i (turnPoint i q.2.1) q.1
    rw [hq] at h2
    exact (hMM (h.trans ((congrArg (fun u => inclT (q.1, u)) hq.symm).trans h1))).trans h2
  have hTT {p q : Icc (-1 : ℝ) 1 × Circle × unitInterval} (h : inclT (T := T) p = inclT q) :
      b p = b q := by
    obtain ⟨t, ht, e, hp⟩ := exists_ne_one (T := T) p
    obtain ⟨t', ht', e', hq⟩ := exists_ne_one (T := T) q
    rw [← hp b hbt, ← hq b hbt, injOn_inclT (Or.inl rfl) ht ht' (e.trans (h.trans e'.symm))]
  let Q : C(Shell T ⊕ (Icc (-1 : ℝ) 1 × Circle × unitInterval), Closed T) :=
    ⟨Sum.elim inclM inclT, continuous_inclM.sumElim continuous_inclT⟩
  have hQ : IsQuotientMap Q := by
    refine Q.continuous.isClosedMap.isQuotientMap Q.continuous fun y => ?_
    rcases (range_union_range (T := T)).ge (mem_univ y) with ⟨x, hx⟩ | ⟨q, hq⟩
    exacts [⟨.inl x, hx⟩, ⟨.inr q, hq⟩]
  let g : C(Shell T ⊕ (Icc (-1 : ℝ) 1 × Circle × unitInterval), ℝ) :=
    ⟨Sum.elim a b, ha.sumElim hb⟩
  have hg : FactorsThrough g Q := by
    rintro (x | p) (y | q) h
    exacts [hMM h, hMT h, (hMT h.symm).symm, hTT h]
  let f : C(Closed T, ℝ) := hQ.lift g hg
  have hf (x) : f (Q x) = g x := DFunLike.congr_fun (hQ.lift_comp g hg) x
  exact ⟨f, f.continuous, fun x => hf (.inl x), fun q => hf (.inr q)⟩

end Glue

/-- An arc across an annulus leaves out a point inside. -/
private theorem exists_notMem_range {c : C(unitInterval, Circle × unitInterval)}
    (hc : ∀ s, c s ∈ TopManifold.boundary 2 (Circle × unitInterval) ↔ s = 0 ∨ s = 1) :
    ∃ p : Circle × unitInterval, (∀ i, p.2 ≠ sideLevel i) ∧ p ∉ range c := by
  by_contra! H
  have h0 (z : Circle) : (z, 0) = c 0 ∨ (z, 0) = c 1 := by
    have h1 : (z, (0 : unitInterval)) ∈ range c := by
      have hcl : IsClosed {r : unitInterval | (z, r) ∈ range c} :=
        (isCompact_range c.continuous).isClosed.preimage (by fun_prop)
      have hd := (dense_univ (X := unitInterval)).sdiff_finite (toFinite (range sideLevel))
      have h2 : {r : unitInterval | (z, r) ∈ range c} = univ :=
        hcl.closure_eq.symm.trans ((hd.mono fun r hr => H (z, r) fun i hi =>
          hr.2 ⟨i, hi.symm⟩).closure_eq)
      exact h2.ge (mem_univ 0)
    obtain ⟨s, hs⟩ := h1
    have h2 : c s ∈ TopManifold.boundary 2 (Circle × unitInterval) := by
      rw [hs, TopManifold.boundary_circle_prod_unitInterval]
      exact Or.inl rfl
    rcases (hc s).1 h2 with rfl | rfl
    exacts [Or.inl hs.symm, Or.inr hs.symm]
  have h1 {z z' : Circle} {s : unitInterval} (h : (z, (0 : unitInterval)) = c s)
      (h' : (z', (0 : unitInterval)) = c s) : z = z' := congrArg Prod.fst (h.trans h'.symm)
  have h2 : (1 : Circle) ≠ -1 := fun h => by
    have := congrArg (fun z : Circle => (z : ℂ).re) h
    norm_num at this
  have h3 : (1 : Circle) ≠ Circle.exp (π / 2) := fun h => by
    simpa [Circle.coe_exp] using congrArg (fun z : Circle => (z : ℂ).im) h
  have h4 : (-1 : Circle) ≠ Circle.exp (π / 2) := fun h => by
    simpa [Circle.coe_exp] using congrArg (fun z : Circle => (z : ℂ).im) h
  rcases h0 1 with a | a <;> rcases h0 (-1) with b | b <;> rcases h0 (Circle.exp (π / 2)) with d | d
  exacts [h2 (h1 a b), h2 (h1 a b), h3 (h1 a d), h4 (h1 b d), h4 (h1 b d), h3 (h1 a d), h2 (h1 a b),
    h2 (h1 a b)]

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {F F' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {δ : ℝ}
  {θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}

/-- **The cappings of a Seifert surface** in the closure of a knot by an annulus: a twist of the
annulus carries any of them to the straight one, up to homotopy. -/
theorem exists_twist_of_isSeifertCapping (h : IsSeifertMap T F δ θ) {η : Closed T → ℂ}
    (hη : (seifertClosure h).closure.IsSeifertCapping K Shell.val F' η) :
    ∃ k : ℤ, SameClassOn univ η (cappedDual T δ θ ∘ twistClosed T k) := by
  obtain ⟨T₁, c, ⟨hr₁, hT₁⟩, -, ⟨-, hcb, -⟩, ⟨hs₁, hn₁, hf, -⟩, ht₁⟩ := hη
  obtain ⟨T₂, _, ⟨hr₂, hT₂⟩, -, -, ⟨hs₂, hn₂, -, -⟩, ht₂⟩ := (seifertClosure h).isSeifertCapping
  change C(unitInterval, Circle × unitInterval) at c
  replace hn₁ (y : Closed T) : ‖η y‖ = 1 := hn₁ y
  have hη1 : Continuous η := hs₁.continuous
  have hne (y : Closed T) : η y ≠ 0 := norm_ne_zero_iff.1 (by rw [hn₁]; exact one_ne_zero)
  have hinclT (q : Icc (-1 : ℝ) 1 × Circle × unitInterval) :
      cappedDual T δ θ (inclT q) = collapse δ q.2.1 := by
    rw [inclT, h.cappedDual_inr]
    exact congrArg (fun z : Circle => collapse δ z) (torusCoord_zero _ _ _)
  -- the logarithm on the exterior
  obtain ⟨a, ha, haη⟩ := sameClassOn_of_turnsPositively Shell.isEmbedding_val hT₁ hT₂ hr₁ hr₂
    (hη1.comp continuous_inclM) (fun _ => hn₁ _)
    (hs₂.continuous.comp continuous_inclM) (fun _ => hn₂ _) ht₁ ht₂
  rw [continuousOn_univ] at ha
  replace haη (x : Shell T) : cappedDual T δ θ (inclM x) =
    η (inclM x) * Complex.exp (a x * Complex.I) := haη x trivial
  -- the logarithm on the thickened annulus
  obtain ⟨l, hl, hg⟩ := exists_log_collapse h.pos h.le_one
  have hturn (i : Fin 2) : Continuous (turnPoint i) :=
    continuous_fst.comp (annulusEdge i).continuous
  have hcol (i : Fin 2) : Continuous (collar (T := T) i) :=
    (KnotExterior.contMDiff_collar i).continuous
  obtain ⟨k, b, hb, hba, hbη⟩ := exists_twist_log (g := fun z => collapse δ z) hl hg
    (θ := η ∘ inclT) (hη1.comp continuous_inclT) (fun _ => hn₁ _)
    (a := fun i q => a (collar i (turnPoint i q.2, (q.1 : ℝ))))
    (fun i => ha.comp ((hcol i).comp (((hturn i).comp continuous_snd).prodMk (by fun_prop))))
    fun i q => by
      have h1 := inclT_edge (T := T) i (turnPoint i q.2) q.1
      rw [turnPoint_turnPoint] at h1
      show _ = η (inclT _) * _
      rw [h1, ← haη, ← h1, hinclT]
  replace hbη (q : Icc (-1 : ℝ) 1 × Circle × unitInterval) : collapse δ (twist k q.2).1 =
    η (inclT q) * Complex.exp (b q * Complex.I) := hbη q
  refine ⟨k, ?_⟩
  -- it agrees at the top and at the bottom
  have hbt (p : Circle × unitInterval) : b (⟨1, by norm_num⟩, p) = b (⟨-1, by norm_num⟩, p) := by
    obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq
      (F := fun p : Circle × unitInterval => b (⟨1, by norm_num⟩, p))
      (G := fun p => b (⟨-1, by norm_num⟩, p)) (by fun_prop) (by fun_prop) fun p => Circle.ext <| by
        rw [Circle.coe_exp, Circle.coe_exp]
        have h1 := (hbη (⟨1, by norm_num⟩, p)).symm.trans (hbη (⟨-1, by norm_num⟩, p))
        rw [inclT_top] at h1
        exact mul_left_cancel₀ (hne _) h1
    obtain ⟨p₀, hp₀, hpc⟩ := exists_notMem_range (c := c) hcb
    -- over a point off the arc the map does not turn
    have h1 (t : Icc (-1 : ℝ) 1) : η (inclT (t, p₀)) ≠ 1 := fun h1 => by
      rcases (hf _).1 h1 with ⟨x, -, hx⟩ | ⟨q, hq, hqe⟩
      · obtain ⟨i, hi⟩ := eq_sideLevel_of_inclM_eq_inclT hx
        exact hp₀ i hi
      · obtain ⟨t₁, ht₁, e₁, -⟩ := exists_ne_one (T := T) q
        obtain ⟨t₂, ht₂, e₂, -⟩ := exists_ne_one (T := T) (t, p₀)
        have h2 := injOn_inclT (Or.inl rfl) ht₁ ht₂ (e₁.trans (Eq.trans hqe e₂.symm))
        have h3 : q.2 = p₀ := (Prod.mk.inj h2).2
        exact hpc (h3 ▸ hq)
    have h2 (t : Icc (-1 : ℝ) 1) : -η (inclT (t, p₀)) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      by_contra! h2
      have h3 := Complex.sq_norm_sub_sq_re (-η (inclT (t, p₀)))
      rw [norm_neg, hn₁, h2.2] at h3
      refine h1 t (neg_injective (Complex.ext ?_ (h2.2.trans (by simp))))
      rw [Complex.neg_re 1, Complex.one_re]
      nlinarith [h2.1]
    let u (t : Icc (-1 : ℝ) 1) : ℝ := Complex.arg (-η (inclT (t, p₀)))
    have hu : Continuous u := continuous_iff_continuousAt.2 fun t =>
      (Complex.continuousAt_arg (h2 t)).comp (f := fun t => -η (inclT (t, p₀)))
        (hη1.comp (continuous_inclT.comp (by fun_prop))).neg.continuousAt
    have h3 (t : Icc (-1 : ℝ) 1) : ((Circle.exp (b (t, p₀) + u t) : Circle) : ℂ) =
        -collapse δ (twist k p₀).1 := by
      have h4 := Complex.norm_mul_exp_arg_mul_I (-η (inclT (t, p₀)))
      rw [norm_neg, hn₁, Complex.ofReal_one, one_mul] at h4
      rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp, h4, hbη (t, p₀)]
      ring
    have : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
    have h4 := congrFun (Circle.eq_of_exp_eq (F := fun t => b (t, p₀) + u t)
      (G := fun _ => b (⟨-1, by norm_num⟩, p₀) + u ⟨-1, by norm_num⟩) (by fun_prop) (by fun_prop)
      (fun t => Circle.ext ((h3 t).trans (h3 _).symm)) ⟨-1, by norm_num⟩ rfl) ⟨1, by norm_num⟩
    have h5 : u ⟨1, by norm_num⟩ = u ⟨-1, by norm_num⟩ :=
      congrArg (fun y => Complex.arg (-η y)) (inclT_top p₀)
    have h6 : (m : ℝ) * (2 * π) = 0 := by linarith [hm p₀]
    rw [hm p, h6, add_zero]
  obtain ⟨f, hf, hfa, hfb⟩ := exists_continuous_glue h.preservesOrientation ha hb (fun i z t => by
      rw [show b (t, annulusEdge i z) = _ from hba i (t, turnPoint i z), turnPoint_turnPoint]) hbt
    fun x y hxy => Circle.ext <| by
      rw [Circle.coe_exp, Circle.coe_exp]
      have h1 := haη y
      rw [← hxy, haη x] at h1
      exact mul_left_cancel₀ (hne _) h1
  refine ⟨f, hf.continuousOn, fun y _ => ?_⟩
  rcases (range_union_range (T := T)).ge (mem_univ y) with ⟨x, rfl⟩ | ⟨q, rfl⟩
  · rw [hfa, ← haη, comp_apply, twistClosed_inclM]
  · rw [hfb, ← hbη, comp_apply, twistClosed_inclT, hinclT]

end FurtherProofs.InstantonKnot

end
