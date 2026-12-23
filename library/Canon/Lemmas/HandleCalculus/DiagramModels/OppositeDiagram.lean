/-
The trisection diagram of genus three with two curves on opposite sides of the middle hole.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.StabilisingPairs
import Canon.Lemmas.Surface.StandardSmooth
import Canon.Lemmas.Trisection.DiagramCurves

/-!
# Two curves on opposite sides of a hole

In the stabilising diagram of genus three two of the three curves at each hole are doubles of
parallel chords.  At the middle hole one of them is replaced by the double of the opposite chord,
from the hole down to the rim.  The curves still form a trisection diagram with the same crossings,
but the two curves together cut the surface in two parts with one of the other holes each, and so
bound no annulus that misses the curves there.

## Main results

* `HandleCalculus.DiagramModels.oppositeDiagram`: the diagram.
-/

open Set Metric Function Topology Surface Surface.StandardModel
open Manifold3 (smoothHandlebody)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.DiagramModels

/-- Three-dimensional Euclidean space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The half turn of the surface about the axis through its holes. -/
def holeTurn : carrier 3 ≃ₜ carrier 3 := standardHalfTurn 3

/-- The half turn in coordinates. -/
theorem holeTurn_val (x : carrier 3) : (holeTurn x : E3) = !₂[x.1 0, -x.1 1, -x.1 2] :=
  standardHalfTurn_val 3 x

/-- The half turn is an involution. -/
theorem holeTurn_holeTurn (x : carrier 3) : holeTurn (holeTurn x) = x := by
  refine Subtype.ext ?_
  rw [holeTurn_val, holeTurn_val]
  ext i
  fin_cases i <;> simp

/-- The half turn reverses the boundary circles of the holes. -/
theorem holeTurn_holeLoop (b : Fin 3) (z : Circle) :
    holeTurn (holeLoop 3 b z) = holeLoop 3 b z⁻¹ := by
  refine Subtype.ext ((holeTurn_val (holeLoop 3 b z)).trans ?_)
  ext i
  fin_cases i <;> simp [holeLoop, holeParam]

/-- The image under the half turn of the double of a chord. -/
theorem isChordDouble_holeTurn (k : Fin 3) {d : ℝ} (hd : |d| < holeRadius 3) :
    IsChordDouble k (holeTurn '' riseCircle 3 k d) where
  exists_lens := by
    obtain ⟨L, hLc, hLi, hLmem, hL0, hLfr, hLimg⟩ := exists_chordLens (k := k) hd
    have hdef : ∀ q, defect 3 (coordFlip ![false, true, true] q) = defect 3 q :=
      defect_coordFlip 3 rfl
    refine ⟨fun z => coordFlip ![false, true, true] (L z),
      (LinearIsometryEquiv.continuous _).comp hLc, fun z w h => hLi ((coordFlip _).injective h),
      fun z => ?_, fun z => ?_, fun z => ?_, ?_⟩
    · exact sub_nonpos.1 ((hdef (L z)).trans_le (sub_nonpos.2 (hLmem z)))
    · rw [coordFlip_apply]
      simpa [hL0 z] using hd.le
    · rw [← hLfr z, carrier_eq_zeroSet]
      exact ⟨fun h => (hdef _).symm.trans h, fun h => (hdef _).trans h⟩
    · rw [← image_image (coordFlip ![false, true, true]) L, hLimg, image_image, image_image]
      rfl
  exists_homeomorph := by
    obtain ⟨σ, hσ1, hσ2, hσ⟩ := exists_homeomorph_local_swap k hd
    have hturn : ∀ S : Set (carrier 3), holeTurn '' (holeTurn '' S) = S := fun S => by
      simp only [image_image, holeTurn_holeTurn, image_id']
    have hhole : holeTurn '' holeCircle 3 k ⊆ holeCircle 3 k := by
      rintro _ ⟨x, hx, rfl⟩
      have hx' : hole 3 k (x.1 0) (x.1 1) = 0 := hx
      show hole 3 k ((holeTurn x : E3) 0) ((holeTurn x : E3) 1) = 0
      rw [holeTurn_val]
      simpa [hole] using hx'
    refine ⟨holeTurn.trans (σ.trans (holeTurn.trans σ)), d, hd, ?_, fun x hx => ?_⟩
    · have e : ∀ S : Set (carrier 3), (holeTurn.trans (σ.trans (holeTurn.trans σ))) '' S =
          σ '' (holeTurn '' (σ '' (holeTurn '' S))) := fun S => by
        rw [← image_comp, ← image_comp, ← image_comp]
        rfl
      rw [e, hturn, hσ2, hhole.antisymm ((hturn _).ge.trans (image_mono hhole)), hσ1]
    · have h : (holeTurn x : E3) 0 = x.1 0 := by rw [holeTurn_val]; simp
      show σ (holeTurn (σ (holeTurn x))) = x
      rw [hσ (holeTurn x) (by rwa [h]), holeTurn_holeTurn, hσ x hx]

/-- The double of the chord from the middle hole down to the rim. -/
def fallLoop : C(Circle, standard 3) :=
  ⟨fun u => holeTurn (chordLoop 1 (-1) u), holeTurn.continuous.comp (chordLoop 1 (-1)).continuous⟩

/-- The curve of colour `c` at the hole `b`: as in the stabilising diagram, except that the curve of
colour `0` at the middle hole goes down. -/
def oppositeCurve (c b : Fin 3) : C(Circle, standard 3) :=
  if c = 0 ∧ b = 1 then fallLoop else stabilisingCurve c b

/-- The double of the lower chord lies below the axis, over the same place as the upper one. -/
theorem fallLoop_coord (u : Circle) :
    (fallLoop u : E3) 0 = chordX 1 (-1) ∧ (fallLoop u : E3) 1 < 0 := by
  have h : (fallLoop u : E3) = _ := holeTurn_val (chordLoop 1 (-1) u)
  have h1 := (chordLow_pos (-1)).trans_le (chordY_mem 1 (-1) u).1
  rw [h]
  simpa [chordLoop, chordParam] using h1

/-- The range of the double of the lower chord. -/
theorem range_fallLoop :
    (range fallLoop : Set (carrier 3)) = holeTurn '' riseCircle 3 1 (chordOffset (-1)) := by
  rw [← range_chordLoop 1 (-1)]
  exact range_comp holeTurn (chordLoop 1 (-1))

/-- It is smooth. -/
theorem contMDiff_fallLoop : ContMDiff (𝓡 1) (𝓡 2) ∞ fallLoop :=
  (contMDiff_standardHalfTurn 3).comp (contMDiff_chordLoop 1 (-1))

/-- It runs through each of its points once. -/
theorem injective_fallLoop : Injective fallLoop := fun _ _ h =>
  ((chordLoop_eq_iff 1).1 (holeTurn.injective h)).2

/-- Its velocity in space has no component along the row of holes; it is not zero, and at the two
ends of the chord it is vertical. -/
theorem exists_hasDerivAt_fallLoop (s : ℝ) :
    ∃ v : E3, HasDerivAt (fun θ : ℝ => (fallLoop (Circle.exp θ) : E3)) v s ∧ v ≠ 0 ∧
      v 0 = 0 ∧ (Real.sin s = 0 → v 1 = 0 ∧ v 2 ≠ 0) := by
  obtain ⟨v, hv, hv0, h0, h⟩ := exists_hasDerivAt_chordLoop 1 (-1) s
  let R := coordFlip ![false, true, true]
  refine ⟨R v, (R : E3 →L[ℝ] E3).hasFDerivAt.comp_hasDerivAt s hv,
    fun e => hv0 (R.injective (e.trans (map_zero R).symm)), ?_, fun hs => ?_⟩
  · simp [R, coordFlip_apply, h0]
  · simpa [R, coordFlip_apply] using h hs

/-- It is smoothly embedded. -/
theorem isSmoothEmbedding_fallLoop : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ fallLoop := by
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) contMDiff_fallLoop
    injective_fallLoop fun z => ?_
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  refine Manifold.injective_mfderiv_of_comp_circleExp
    (contMDiff_fallLoop.mdifferentiableAt (by simp)) fun h0 => ?_
  obtain ⟨v, hv, hv0, -⟩ := exists_hasDerivAt_fallLoop s
  refine hv0 (hv.unique ?_)
  have := hasDerivAt_val_comp contMDiff_fallLoop s
  rw [show Trisection.velocity fallLoop s = 0 from
    DFunLike.congr_fun (F := ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)) h0 (1 : ℝ)] at this
  simpa using this

/-- It meets the boundary circle of the hole at the parameter one only. -/
theorem eq_one_of_fallLoop_eq_holeLoop {u z : Circle} (h : fallLoop u = holeLoop 3 1 z) :
    u = 1 := by
  refine eq_one_of_chordLoop_eq_holeLoop (b := 1) (t := -1) (z := z⁻¹) (holeTurn.injective ?_)
  exact h.trans ((congrArg _ (inv_inv z).symm).trans (holeTurn_holeLoop 1 z⁻¹).symm)

/-- It crosses the boundary circle of the hole transversally. -/
theorem transverse_holeLoop_fallLoop {s s' : ℝ}
    (he : holeLoop 3 1 (Circle.exp s) = fallLoop (Circle.exp s')) :
    LinearIndependent ℝ
      ![Trisection.velocity (holeLoop 3 1) s, Trisection.velocity fallLoop s'] := by
  have hs : Real.sin s' = 0 := by
    have := congrArg (fun z : Circle => (z : ℂ).im) (eq_one_of_fallLoop_eq_holeLoop he.symm)
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using this
  obtain ⟨v, hv, -, hv0, hv'⟩ := exists_hasDerivAt_fallLoop s'
  exact transverse_holeLoop_of_vertical 1 contMDiff_fallLoop he hv hv0 (hv' hs).1 (hv' hs).2

/-- The curves other than that of colour `0` at the middle hole are those of the stabilising
diagram. -/
theorem oppositeCurve_eq {c b : Fin 3} (h : c ≠ 0 ∨ b ≠ 1) :
    oppositeCurve c b = stabilisingCurve c b :=
  if_neg fun e => h.elim (· e.1) (· e.2)

/-- Every curve lies over the diameter of its hole. -/
theorem abs_oppositeCurve_sub_le (c b : Fin 3) (u : Circle) :
    |(oppositeCurve c b u : E3) 0 - Surface.holeCentre 3 b| ≤ holeRadius 3 := by
  rcases em (c = 0 ∧ b = 1) with ⟨rfl, rfl⟩ | h
  · rw [show oppositeCurve 0 1 = fallLoop from rfl, (fallLoop_coord u).1]
    exact abs_chordX_sub_le 1 (-1)
  · rw [oppositeCurve_eq (not_and_or.1 h)]
    exact abs_stabilisingCurve_sub_le c b u

/-- Curves at two different holes do not meet. -/
theorem disjoint_oppositeCurve {b b' : Fin 3} (c c' : Fin 3) (h : b ≠ b') :
    Disjoint (range (oppositeCurve c b)) (range (oppositeCurve c' b')) := by
  rw [disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  refine h (eq_of_abs_sub_le (abs_oppositeCurve_sub_le c b u) ?_)
  rw [← hv]
  exact abs_oppositeCurve_sub_le c' b' v

/-- The lower chord has no point in common with an upper one. -/
theorem fallLoop_ne_chordLoop (u v : Circle) (t : ℝ) : fallLoop u ≠ chordLoop 1 t v := fun h => by
  have h1 := (fallLoop_coord u).2
  rw [h] at h1
  exact h1.not_gt ((chordLow_pos t).trans_le (chordY_mem 1 t v).1)

/-- Two curves of different colours meet only at one hole of which one of them is the boundary
circle. -/
theorem eq_of_not_disjoint_oppositeCurve {c c' i j : Fin 3} (hc : c ≠ c')
    (h : ¬ Disjoint (range (oppositeCurve c i)) (range (oppositeCurve c' j))) :
    i = j ∧ (c = i ∨ c' = i) := by
  obtain rfl : i = j := by
    by_contra hne
    exact h (disjoint_oppositeCurve c c' hne)
  refine ⟨rfl, by_contra fun hi => h (disjoint_left.2 ?_)⟩
  obtain ⟨h1, h2⟩ := not_or.1 hi
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have key : ∀ {c} (u v : Circle), c ≠ 0 → c ≠ 1 → fallLoop u ≠ stabilisingCurve c 1 v :=
    fun {c} u v h0 h1 => by
      obtain rfl : c = 2 := by omega
      exact fallLoop_ne_chordLoop u v (-1)
  rcases em (c = 0 ∧ i = 1) with ⟨rfl, rfl⟩ | hc0
  · rw [oppositeCurve_eq (c := c') (.inl hc.symm)] at hv
    exact key u v hc.symm h2 hv.symm
  rw [oppositeCurve_eq (not_and_or.1 hc0)] at hv
  rcases em (c' = 0 ∧ i = 1) with ⟨rfl, rfl⟩ | hc0'
  · exact key v u hc h1 hv
  rw [oppositeCurve_eq (not_and_or.1 hc0')] at hv
  rcases stabilisingCurve_cases c i with ⟨e, -⟩ | ⟨e, h⟩ | ⟨e, h⟩ <;>
    rcases stabilisingCurve_cases c' i with ⟨e', -⟩ | ⟨e', h'⟩ | ⟨e', h'⟩ <;>
    first
    | exact h1 e
    | exact h2 e'
    | exact hc (e.trans e'.symm)
    | (rw [h, h'] at hv
       linarith [((chordLoop_eq_iff i).1 hv).1])

/-- The curves are those of a trisection diagram of the 4-sphere. -/
theorem areDiagramCurves_oppositeCurve :
    Trisection.AreDiagramCurves (S := standard 3) 3 (fun _ => 1) fun c i => oppositeCurve c i where
  isSmoothEmbedding c i := by
    rcases em (c = 0 ∧ i = 1) with ⟨rfl, rfl⟩ | h
    · exact isSmoothEmbedding_fallLoop
    · rw [oppositeCurve_eq (not_and_or.1 h)]
      exact isSmoothEmbedding_stabilisingCurve c i
  heegaard c := by
    have hemb : ∀ c b, IsEmbedding (oppositeCurve c b) := fun c b => by
      rcases em (c = 0 ∧ b = 1) with ⟨rfl, rfl⟩ | h
      · exact isSmoothEmbedding_fallLoop.isEmbedding
      · rw [oppositeCurve_eq (not_and_or.1 h)]
        exact (isSmoothEmbedding_stabilisingCurve c b).isEmbedding
    have hdouble : ∀ {c b}, b ≠ c → IsChordDouble b (range (oppositeCurve c b)) := by
      intro c b hb
      rcases em (c = 0 ∧ b = 1) with ⟨rfl, rfl⟩ | h
      · exact (range_fallLoop ▸ isChordDouble_holeTurn 1 (abs_chordOffset_lt _) :)
      · rw [oppositeCurve_eq (not_and_or.1 h)]
        exact isChordDouble_stabilisingCurve hb
    have hself : ∀ c, (range (oppositeCurve c c) : Set (carrier 3)) = holeCircle 3 c := fun c => by
      rw [oppositeCurve_eq (by omega)]
      exact range_curve_self c
    refine exists_isHeegaardDiagram_blocks c (hemb c) (hemb (c + 1)) (hself c) (fun _ => hdouble)
      (abs_chordOffset_lt (-1)) ?_ (hself (c + 1)) (hdouble (by omega))
    rw [oppositeCurve_eq (by omega)]
    exact range_curve_succ c
  transverse c c' hc i j s t he := by
    obtain rfl : i = j := by
      by_contra hne
      exact disjoint_left.1 (disjoint_oppositeCurve c c' hne) (mem_range_self _) ⟨_, he.symm⟩
    have key : ∀ {c} (s t : ℝ), c ≠ 0 →
        fallLoop (Circle.exp s) = stabilisingCurve c 1 (Circle.exp t) →
        LinearIndependent ℝ
          ![Trisection.velocity fallLoop s, Trisection.velocity (stabilisingCurve c 1) t] :=
      fun {c} s t hc he => by
        rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl
        · exact LinearIndependent.pair_symm_iff.1 (transverse_holeLoop_fallLoop he.symm)
        · exact absurd he (fallLoop_ne_chordLoop _ _ _)
    rcases em (c = 0 ∧ i = 1) with ⟨rfl, rfl⟩ | h
    · rw [oppositeCurve_eq (c := c') (.inl hc.symm)] at he ⊢
      exact key s t hc.symm he
    rw [oppositeCurve_eq (not_and_or.1 h)] at he ⊢
    rcases em (c' = 0 ∧ i = 1) with ⟨rfl, rfl⟩ | h'
    · exact LinearIndependent.pair_symm_iff.1 (key t s hc he.symm)
    · rw [oppositeCurve_eq (not_and_or.1 h')] at he ⊢
      exact transverse_stabilisingCurve c c' hc i i s t he
  noTriple i j l := disjoint_left.2 fun x ⟨h0, h1⟩ h2 => by
    have h01 := eq_of_not_disjoint_oppositeCurve (by decide) (not_disjoint_iff.2 ⟨x, h0, h1⟩)
    have h02 := eq_of_not_disjoint_oppositeCurve (by decide) (not_disjoint_iff.2 ⟨x, h0, h2⟩)
    have h12 := eq_of_not_disjoint_oppositeCurve (by decide) (not_disjoint_iff.2 ⟨x, h1, h2⟩)
    omega

/-- The diagram with two curves on opposite sides of the middle hole. -/
def oppositeDiagram : Trisection.Diagram :=
  .ofCurves { carrier := standard 3, orientation := standardOrientation 3 }
    areDiagramCurves_oppositeCurve

/-- **The crossings are those of a stabilising diagram**: at each hole the two doubles of chords are
the ends of a bijective image of the annulus which the boundary circle of the hole meets in one
arc across it.  At the middle hole this map is not continuous. -/
theorem exists_oppositeFamily (b : Fin 3) :
    ∃ A : Circle × ℝ → standard 3, InjOn A (univ ×ˢ Icc (0 : ℝ) 1) ∧
      range (fun u => A (u, 0)) = range (oppositeCurve (b + 1) b) ∧
      range (fun u => A (u, 1)) = range (oppositeCurve (b + 2) b) ∧
      A '' (univ ×ˢ Icc (0 : ℝ) 1) ∩ range (oppositeCurve b b) = A '' ({1} ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ b' c, b' ≠ b → Disjoint (A '' (univ ×ˢ Icc (0 : ℝ) 1)) (range (oppositeCurve c b')) := by
  have hself : oppositeCurve b b = holeLoop 3 b := by
    rw [oppositeCurve_eq (by omega)]
    exact if_pos rfl
  have hfirst : oppositeCurve (b + 1) b = chordLoop b (-1) := by
    rw [oppositeCurve_eq (by omega)]
    fin_cases b <;> rfl
  obtain ⟨C, hC, hCi, hCt, hCh⟩ : ∃ C : Circle → standard 3, C = oppositeCurve (b + 2) b ∧
      Injective C ∧ (∀ u t v, t < 0 → C u ≠ chordLoop b t v) ∧
      ∀ u, C u ∈ range (holeLoop 3 b) ↔ u = 1 := by
    rcases eq_or_ne b 1 with rfl | hb
    · refine ⟨fallLoop, rfl, injective_fallLoop, fun u t v _ => fallLoop_ne_chordLoop u v t,
        fun u => ⟨fun ⟨z, hz⟩ => eq_one_of_fallLoop_eq_holeLoop hz.symm, ?_⟩⟩
      rintro rfl
      obtain ⟨z, hz⟩ := chordLoop_one_mem_range 1 (-1)
      exact ⟨z⁻¹, (holeTurn_holeLoop 1 z).symm.trans (congrArg holeTurn hz)⟩
    · refine ⟨chordLoop b 1, ?_, fun _ _ h => ((chordLoop_eq_iff b).1 h).2,
        fun u t v ht h => by linarith [((chordLoop_eq_iff b).1 h).1],
        fun u => ⟨fun ⟨z, hz⟩ => eq_one_of_chordLoop_eq_holeLoop hz.symm, ?_⟩⟩
      · rw [oppositeCurve_eq (.inr hb)]
        fin_cases b <;> rfl
      · rintro rfl
        exact chordLoop_one_mem_range b 1
  let A : Circle × ℝ → standard 3 := fun p => if p.2 < 1 then chordLoop b (p.2 - 1) p.1 else C p.1
  have hlt : ∀ u t, t < 1 → A (u, t) = chordLoop b (t - 1) u := fun u t h => if_pos h
  have h1 : ∀ u, A (u, 1) = C u := fun u => if_neg (lt_irrefl _)
  have hcross : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, A (u, t) ∈ range (holeLoop 3 b) ↔ u = 1 := by
    intro u t ht
    rcases ht.2.lt_or_eq with h | rfl
    · rw [hlt u t h]
      exact ⟨fun ⟨z, hz⟩ => eq_one_of_chordLoop_eq_holeLoop hz.symm, fun e => e ▸
        chordLoop_one_mem_range b _⟩
    · rw [h1, hCh]
  refine ⟨A, ?_, ?_, ?_, ?_, fun b' c hb => disjoint_left.2 ?_⟩
  · rintro ⟨u, t⟩ ⟨-, ht⟩ ⟨v, s⟩ ⟨-, hs⟩ h
    rcases ht.2.lt_or_eq with ht | rfl <;> rcases hs.2.lt_or_eq with hs | rfl
    · rw [hlt u t ht, hlt v s hs, chordLoop_eq_iff] at h
      exact Prod.ext h.2 (by linarith [h.1])
    · rw [hlt u t ht, h1] at h
      exact absurd h.symm (hCt v _ u (by linarith))
    · rw [h1, hlt v s hs] at h
      exact absurd h (hCt u _ v (by linarith))
    · rw [h1, h1] at h
      rw [hCi h]
  · rw [hfirst]
    exact congrArg range (funext fun u => by rw [hlt u 0 zero_lt_one, zero_sub])
  · rw [← hC]
    exact congrArg range (funext h1)
  · rw [hself]
    ext x
    constructor
    · rintro ⟨⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩, hx⟩
      exact ⟨(u, t), ⟨(hcross u t ht).1 hx, ht⟩, rfl⟩
    · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
      exact ⟨⟨(u, t), ⟨mem_univ u, ht⟩, rfl⟩, (hcross u t ht).2 hu⟩
  · rintro _ ⟨⟨u, t⟩, ⟨-, ht⟩, rfl⟩ ⟨v, hv⟩
    refine hb (eq_of_abs_sub_le (abs_oppositeCurve_sub_le c b' v) ?_)
    rw [hv]
    rcases ht.2.lt_or_eq with h | rfl
    · rw [hlt u t h]
      simpa [chordLoop, chordParam] using abs_chordX_sub_le b (t - 1)
    · rw [h1, hC]
      exact abs_oppositeCurve_sub_le _ b u

end HandleCalculus.DiagramModels

end
