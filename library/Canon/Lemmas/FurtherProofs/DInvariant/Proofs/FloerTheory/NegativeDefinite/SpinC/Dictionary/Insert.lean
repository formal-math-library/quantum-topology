import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Difference
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Turns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.LowerMap

/-!
# Loops of joinings

Two glued data with one map on the incoming end whose maps on the outgoing end are homotopic off a
point give, forth along the first, through the homotopy and back along the second, a loop of
joinings.  Inserted before the joining of a third datum it keeps both maps of that datum and adds
to its number the difference of the numbers of the two.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.halves`: the zeros of one path after
  another.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.concatPath_spec`: one joining after
  another.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.sub_eq_of_isTurn`: the
  numbers from turns.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_joinData_add`: the
  insertion. -/

open Module Set Function Metric AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass EulerVect
  PoleDegree SingularSimplex

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

/-- The zeros of one path after another. -/
def halves {Z : Type*} (P Q : Set (ℝ × Z)) : Set (ℝ × Z) :=
  (fun q => (q.1 / 2, q.2)) '' P ∪ (fun q => ((q.1 + 1) / 2, q.2)) '' Q

/-- **One homotopy without zeros off finitely many points after another.** -/
theorem concatPath_spec {Z : Type*} [TopologicalSpace Z] {V : Type*} [TopologicalSpace V] [Zero V]
    {S : Set Z} {p q : ℝ → Z → V} {P Q : Set (ℝ × Z)} (hP : ∀ x ∈ P, x.1 ∈ Ioo (0 : ℝ) 1)
    (hQ : ∀ x ∈ Q, x.1 ∈ Ioo (0 : ℝ) 1)
    (hp : ContinuousOn (uncurry p) ((Icc 0 1 ×ˢ S) \ P))
    (hp0 : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ S) \ P, p x.1 x.2 ≠ 0)
    (hq : ContinuousOn (uncurry q) ((Icc 0 1 ×ˢ S) \ Q))
    (hq0 : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ S) \ Q, q x.1 x.2 ≠ 0)
    (he : ∀ y ∈ S, p 1 y = q 0 y) :
    (∀ x ∈ halves P Q, x.1 ∈ Ioo (0 : ℝ) 1) ∧
      ContinuousOn (uncurry (concatPath p q)) ((Icc 0 1 ×ˢ S) \ halves P Q) ∧
      (∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ S) \ halves P Q, concatPath p q x.1 x.2 ≠ 0) := by
  have hfst : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ S) \ halves P Q, x.1 ≤ 1 / 2 →
      (2 * x.1, x.2) ∈ (Icc (0 : ℝ) 1 ×ˢ S) \ P := fun x hx h =>
    ⟨⟨⟨by linarith [hx.1.1.1], by linarith⟩, hx.1.2⟩,
      fun hm => hx.2 (Or.inl ⟨_, hm, Prod.ext (by ring) rfl⟩)⟩
  have hsnd : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ S) \ halves P Q, 1 / 2 ≤ x.1 →
      (2 * x.1 - 1, x.2) ∈ (Icc (0 : ℝ) 1 ×ˢ S) \ Q := fun x hx h =>
    ⟨⟨⟨by linarith, by linarith [hx.1.1.2]⟩, hx.1.2⟩,
      fun hm => hx.2 (Or.inr ⟨_, hm, Prod.ext (by ring) rfl⟩)⟩
  refine ⟨fun x hx => ?_, continuousOn_concatPath hfst hsnd hp hq fun x hx _ => he _ hx.1.2,
    fun x hx => ?_⟩
  · rcases hx with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨by linarith [(hP x hx).1], by linarith [(hP x hx).2]⟩
    · exact ⟨by linarith [(hQ x hx).1], by linarith [(hQ x hx).2]⟩
  · unfold concatPath
    split <;> rename_i h
    · exact hp0 _ (hfst x hx h)
    · exact hq0 _ (hsnd x hx (not_le.1 h).le)

namespace TraceModel

open _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {g : Metric4 W.carrier}
  {D : TraceModel W.carrier M.carrier N.carrier} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y} {T : Knot.Tube K}
  {p q r s : ℤ} {oN : Manifold.Orientation (𝓡 3) N.carrier}
  {Fi : Surgery.Filling oY T p q r s N.carrier oN} {P₀ P₁ P₂ : Finset (ℝ × M.carrier)}
  {C : singularChain (unitInterval × Circle) 2} {a : ℝ}

open Classical in
/-- **The numbers from the turns.**  Back along the first joining and forth along the second over
a meridian circle which misses the feet the turns are half the difference of the numbers. -/
theorem sub_eq_of_isTurn {F₀ : D.JoinData (P₀ : Set (ℝ × M.carrier))}
    {F₁ : D.JoinData (P₁ : Set (ℝ × M.carrier))}
    {hP₀ : ∀ q ∈ P₀, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}
    {hP₁ : ∀ q ∈ P₁, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}
    (hD : D.IsRegular) (hlow : D.lower.IsPositive W.orientation)
    (hup : D.upper.IsPositive W.orientation)
    (hfootM : ∀ y, W.inEnd y ∈ D.lower.domain ∧ D.lower.base (W.inEnd y) = y ∧
      D.lower.time (W.inEnd y) = 0)
    (hfootN : ∀ y, W.outEnd y ∈ D.upper.domain ∧ D.upper.base (W.outEnd y) = y ∧
      D.upper.time (W.outEnd y) = 0)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (ha : F₀.lowerMap = F₁.lowerMap) (hrange : D.across '' D.coreᶜ = Fi.coreCircleᶜ)
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1) {Λ₀ Λ₁ : ℚ}
    (h₀ : HasTraceValue (circleLoop (meridianCircle Fi a 1))
      (circleLoop (meridianBack hrange a one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
      (pairOfFields W.orientation g (gluedFields F₀ hP₀)).spinC Λ₀)
    (h₁ : HasTraceValue (circleLoop (meridianCircle Fi a 1))
      (circleLoop (meridianBack hrange a one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
      (pairOfFields W.orientation g (gluedFields F₁ hP₁)).spinC Λ₁)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hfeet : ∀ q, q ∈ P₀ ∨ q ∈ P₁ → q.2 ∉ D.core →
      D.across q.2 ∉ Fi.h '' (univ ×ˢ closedBall (0 : ℂ) ρ))
    {d₀ d₁ : ℂ → ℂ × ℂ} (hd₀ : ContinuousOn d₀ (closedBall 0 1))
    (hd₀p : ∀ w ∈ closedBall (0 : ℂ) 1,
      IsSpinor (F₀.upperMap (meridianPoint Fi a ρ w)) (d₀ w) ∧ d₀ w ≠ 0)
    (hd₁ : ContinuousOn d₁ (closedBall 0 1))
    (hd₁p : ∀ w ∈ closedBall (0 : ℂ) 1,
      IsSpinor (F₁.upperMap (meridianPoint Fi a ρ w)) (d₁ w) ∧ d₁ w ≠ 0) {k : ℤ}
    (hk : IsTurn (concatPath
      (fun τ z => D.transfer (meridianBack hrange a hρ z)
        (F₀.joining (1 - τ) (meridianBack hrange a hρ z)))
      (fun τ z => D.transfer (meridianBack hrange a hρ z)
        (F₁.joining τ (meridianBack hrange a hρ z)))) (fun z => d₀ z) (fun z => d₁ z) k) :
    Λ₀ - Λ₁ = 2 * k := by
  obtain ⟨S, hS, hSn, hS0, hwinds⟩ := hk
  let π₁ : ℂ → Circle := fun w =>
    if h : w ∈ sphere (0 : ℂ) 1 then ⟨w, h⟩ else 1
  have hπ : ∀ w, ∀ hw : w ∈ sphere (0 : ℂ) 1, π₁ w = ⟨w, hw⟩ := fun w hw => dif_pos hw
  have hπc : ContinuousOn π₁ (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (Continuous.subtype_mk continuous_subtype_val fun w : sphere (0 : ℂ) 1 => w.2).congr
      fun w => (hπ w w.2).symm
  have hπr : ∀ θ, π₁ (rim θ) = Circle.exp θ := fun θ => by
    rw [hπ _ (by simp [norm_rim])]
    exact Subtype.ext (Circle.coe_exp θ).symm
  obtain ⟨k', hk', he⟩ := exists_winds_of_values hD hlow hup hfootM hfootN hM hN ha hrange hC h₀ h₁
    hρ hfeet hd₀ hd₀p hd₁ hd₁p (S := fun p => S (p.1, π₁ p.2))
    (hS.comp (continuous_fst.continuousOn.prodMk (hπc.comp continuous_snd.continuousOn
      fun p hp => hp.2)) fun p hp => ⟨hp.1, mem_univ _⟩)
    (fun p hp => by
      have h := hSn p.1 hp.1 (π₁ p.2)
      rw [hπ _ hp.2] at h ⊢
      refine ⟨?_, h.2⟩
      convert h.1 using 1
      show D.transfer (D.backPoint (meridianPoint Fi a ρ p.2))
        (F₀.backForth F₁ (2 * p.1 - 1) (D.backPoint (meridianPoint Fi a ρ p.2))) = _
      unfold concatPath JoinData.backForth
      by_cases ht : p.1 ≤ 1 / 2
      · rw [if_pos ht, if_pos (by linarith), show -(2 * p.1 - 1) = 1 - 2 * p.1 by ring]
        rfl
      · rw [if_neg ht, if_neg (by linarith)]
        rfl)
    (fun w hw => by
      show S (0, π₁ w) = d₀ w
      rw [hS0, hπ w hw])
  have hu : Winds (fun θ => spinorFactor (d₁ (rim θ)) (S (1, π₁ (rim θ)))) k := by
    simp only [hπr]
    simpa only [Circle.coe_exp, rim] using hwinds
  rw [hk'.unique hu] at he
  linarith

open Classical in
/-- **Insertion of a loop of joinings.**  The maps of `F` on the two ends stay and its number grows
by the difference of those of `F₁` and `F₂`. -/
theorem exists_joinData_add {P : Finset (ℝ × M.carrier)}
    {F : D.JoinData (P : Set (ℝ × M.carrier))}
    {F₁ : D.JoinData (P₁ : Set (ℝ × M.carrier))} {F₂ : D.JoinData (P₂ : Set (ℝ × M.carrier))}
    {hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}
    {hP₁ : ∀ q ∈ P₁, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}
    {hP₂ : ∀ q ∈ P₂, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}
    (hD : D.IsRegular) (hlow : D.lower.IsPositive W.orientation)
    (hup : D.upper.IsPositive W.orientation)
    (hfootM : ∀ y, W.inEnd y ∈ D.lower.domain ∧ D.lower.base (W.inEnd y) = y ∧
      D.lower.time (W.inEnd y) = 0)
    (hfootN : ∀ y, W.outEnd y ∈ D.upper.domain ∧ D.upper.base (W.outEnd y) = y ∧
      D.upper.time (W.outEnd y) = 0)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (ha₁ : F₁.lowerMap = F.lowerMap) (ha₂ : F₂.lowerMap = F.lowerMap)
    (hrange : D.across '' D.coreᶜ = Fi.coreCircleᶜ)
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)
    {z₀ : N.carrier} {f : ℝ → N.carrier → ℝ × ℂ}
    (hf : ContinuousOn (fun p : ℝ × N.carrier => f p.1 p.2) (Icc 0 1 ×ˢ ({z₀} : Set N.carrier)ᶜ))
    (hf0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ z ≠ z₀, f σ z ≠ 0)
    (hf01 : ∀ z ≠ z₀, f 0 z = F₁.upperMap z ∧ f 1 z = F₂.upperMap z) {Λ L₁ L₂ : ℚ}
    (h : HasTraceValue (circleLoop (meridianCircle Fi a 1))
      (circleLoop (meridianBack hrange a one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
      (pairOfFields W.orientation g (gluedFields F hP)).spinC Λ)
    (h₁ : HasTraceValue (circleLoop (meridianCircle Fi a 1))
      (circleLoop (meridianBack hrange a one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
      (pairOfFields W.orientation g (gluedFields F₁ hP₁)).spinC L₁)
    (h₂ : HasTraceValue (circleLoop (meridianCircle Fi a 1))
      (circleLoop (meridianBack hrange a one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
      (pairOfFields W.orientation g (gluedFields F₂ hP₂)).spinC L₂) :
    ∃ (P' : Finset (ℝ × M.carrier)) (G : D.JoinData (P' : Set (ℝ × M.carrier)))
      (hP' : ∀ q ∈ P', q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)),
      G.lowerMap = F.lowerMap ∧ G.upperMap = F.upperMap ∧
      HasTraceValue (circleLoop (meridianCircle Fi a 1))
        (circleLoop (meridianBack hrange a one_pos))
        (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
        (pairOfFields W.orientation g (gluedFields G hP')).spinC (Λ + (L₁ - L₂)) := by
  -- the homotopy of the maps on `N` with finitely many zeros
  have hcoreN : interior Fi.coreCircle = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨t, rfl⟩ := interior_subset hz
    have hc : ContinuousAt (fun e : ℝ => Fi.h (t, (e : ℂ))) 0 :=
      (Fi.contMDiff_h.continuous.comp
        (continuous_const.prodMk Complex.continuous_ofReal)).continuousAt
    obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1
      (hc.preimage_mem_nhds (isOpen_interior.mem_nhds (by simpa using hz)))
    obtain ⟨t', ht'⟩ := interior_subset (hδs (show δ / 2 ∈ ball (0 : ℝ) δ by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; linarith))
    exact (half_pos hδ).ne' (Complex.ofReal_eq_zero.1 (Fi.h_injective ht').1.symm)
  obtain ⟨Φ₀, hΦ₀, hΦ₀0, hΦ₀01⟩ := exists_continuous_homotopy_of_punctured F₁.continuous_upperMap
    F₂.continuous_upperMap hf hf0 hf01 F₁.upperMap_ne_zero F₂.upperMap_ne_zero
  obtain ⟨Q, Φ, hQ, hQmem, hΦ, hΦ0, hΦ01⟩ := exists_homotopy_point_zeros (finite_singleton z₀)
    hcoreN hΦ₀ (fun z => ⟨(hΦ₀01 z).1 ▸ F₁.upperMap_ne_zero z,
      (hΦ₀01 z).2 ▸ F₂.upperMap_ne_zero z⟩) hΦ₀0
  have hΦe : ∀ z, Φ (0, z) = F₁.upperMap z ∧ Φ (1, z) = F₂.upperMap z := fun z =>
    ⟨(hΦ01 z).1.trans (hΦ₀01 z).1, (hΦ01 z).2.trans (hΦ₀01 z).2⟩
  -- the pieces of the joining
  set S : Set M.carrier := D.coreᶜ
  let Qb : Set (ℝ × M.carrier) := (fun x => (x.1, D.backPoint x.2)) '' Q
  let φ : ℝ → M.carrier → ℝ × ℂ := fun σ y => Ring.inverse (D.transfer y) (Φ (σ, D.across y))
  have hacr : ∀ {y}, y ∈ S → D.across y ∉ Fi.coreCircle := fun {y} hy =>
    hrange.subset ⟨y, hy, rfl⟩
  have hφT : ∀ {σ y}, y ∈ S → D.transfer y (φ σ y) = Φ (σ, D.across y) := fun {σ y} hy =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (D.isUnit_transfer hy)) _
  have hinj : ∀ {y}, y ∈ S → Injective (D.transfer y) := fun {y} hy =>
    (ContinuousLinearMap.isUnit_iff_bijective.1 (D.isUnit_transfer hy)).1
  have hφc : ContinuousOn (uncurry φ) ((Icc 0 1 ×ˢ S) \ Qb) := by
    have hT' : ContinuousOn (fun y => Ring.inverse (D.transfer y)) S := fun y hy => by
      obtain ⟨u, hu⟩ := D.isUnit_transfer hy
      exact ((hu ▸ NormedRing.inverse_continuousAt u :
        ContinuousAt Ring.inverse (D.transfer y))).comp_continuousWithinAt
          (D.continuousOn_transfer y hy)
    exact (hT'.comp continuous_snd.continuousOn fun x hx => hx.1.2).clm_apply
      (hΦ.comp (continuous_fst.continuousOn.prodMk (D.continuousOn_across.comp
        continuous_snd.continuousOn fun x hx => hx.1.2)) fun x hx => ⟨hx.1.1, mem_univ _⟩)
  have hφ0 : ∀ x ∈ (Icc (0 : ℝ) 1 ×ˢ S) \ Qb, φ x.1 x.2 ≠ 0 := fun x hx e => by
    refine hΦ0 (x.1, D.across x.2) ⟨⟨hx.1.1, mem_univ _⟩, fun hm => hx.2 ⟨_, hm, ?_⟩⟩ ?_
    · exact Prod.ext rfl (base_point_across hx.1.2)
    · rw [← hφT hx.1.2, e, map_zero]
  have hQb : ∀ x ∈ Qb, x.1 ∈ Ioo (0 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hQmem x hx).1
  have hmeet₁ : ∀ y ∈ S, F₁.joining 1 y = φ 0 y := fun y hy => hinj hy (by
    rw [F₁.joining_one y hy, hφT hy, (hΦe _).1])
  obtain ⟨hA, hAc, hA0⟩ := concatPath_spec F₁.mem_Ioo hQb F₁.continuousOn_joining
    F₁.joining_ne_zero hφc hφ0 hmeet₁
  let rev : ℝ × M.carrier → ℝ × M.carrier := fun x => (1 - x.1, x.2)
  have hR : ∀ x ∈ rev '' (P₂ : Set (ℝ × M.carrier)), x.1 ∈ Ioo (0 : ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨sub_pos.2 (F₂.mem_Ioo x hx).2, sub_lt_self _ (F₂.mem_Ioo x hx).1⟩
  have hrev : MapsTo rev ((Icc (0 : ℝ) 1 ×ˢ S) \ rev '' (P₂ : Set (ℝ × M.carrier)))
      ((Icc 0 1 ×ˢ S) \ (P₂ : Set (ℝ × M.carrier))) := fun x hx =>
    ⟨⟨⟨by linarith [hx.1.1.2], by linarith [hx.1.1.1]⟩, hx.1.2⟩,
      fun hm => hx.2 ⟨_, hm, Prod.ext (sub_sub_cancel _ _) rfl⟩⟩
  have hmeet₂ : ∀ y ∈ S, F₂.joining (1 - 1) y = F.joining 0 y := fun y hy => by
    rw [sub_self, F₂.joining_zero y hy, F.joining_zero y hy, ha₂]
  obtain ⟨hB, hBc, hB0⟩ := concatPath_spec (p := fun σ => F₂.joining (1 - σ)) hR F.mem_Ioo
    (F₂.continuousOn_joining.comp (f := rev) (by fun_prop) hrev)
    (fun x hx => F₂.joining_ne_zero _ (hrev hx)) F.continuousOn_joining F.joining_ne_zero hmeet₂
  let J₁ := concatPath F₁.joining φ
  let J₂ := concatPath (fun σ => F₂.joining (1 - σ)) F.joining
  have hmeet : ∀ y ∈ S, J₁ 1 y = J₂ 0 y := fun y hy => by
    norm_num [J₁, J₂, concatPath]
    refine hinj hy ?_
    rw [hφT hy, (hΦe _).2, F₂.joining_one y hy]
  obtain ⟨hG, hGc, hG0⟩ := concatPath_spec hA hB hAc hA0 hBc hB0 hmeet
  have hfin : (halves (halves (P₁ : Set (ℝ × M.carrier)) Qb)
      (halves (rev '' (P₂ : Set (ℝ × M.carrier))) (P : Set (ℝ × M.carrier)))).Finite :=
    ((((P₁.finite_toSet.image _).union ((hQ.image _).image _)).image _)).union
      ((((P₂.finite_toSet.image _).image _).union (P.finite_toSet.image _)).image _)
  let P' := hfin.toFinset
  let G : D.JoinData (P' : Set (ℝ × M.carrier)) :=
    { lowerMap := F.lowerMap
      upperMap := F.upperMap
      joining := concatPath J₁ J₂
      continuous_lowerMap := F.continuous_lowerMap
      continuous_upperMap := F.continuous_upperMap
      mem_Ioo := fun x hx => hG x (hfin.mem_toFinset.1 hx)
      continuousOn_joining := by rw [hfin.coe_toFinset]; exact hGc
      lowerMap_ne_zero := F.lowerMap_ne_zero
      upperMap_ne_zero := F.upperMap_ne_zero
      joining_ne_zero := by rw [hfin.coe_toFinset]; exact hG0
      joining_zero := fun y hy => by
        norm_num [J₁, concatPath, F₁.joining_zero y hy, ha₁]
      joining_one := fun y hy => by
        norm_num [J₂, concatPath, F.joining_one y hy] }
  have hP' : ∀ x ∈ P', x.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint x) := fun x hx hy =>
    isInteriorPoint_phasePoint hD (G.mem_Ioo x hx) hy
  obtain ⟨ΛG, hΛG⟩ := exists_hasTraceValue hM hN (circleLoop (meridianCircle Fi a 1))
    (circleLoop (meridianBack hrange a one_pos))
    (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
    (pairOfFields W.orientation g (gluedFields G hP')).spinC
  refine ⟨P', G, hP', rfl, rfl, ?_⟩
  -- a radius which misses all feet
  let E : Finset N.carrier := (((P ∪ P₁ ∪ P₂ ∪ P').filter fun x => x.2 ∉ D.core).image
    fun x => D.across x.2) ∪ hQ.toFinset.image Prod.snd
  obtain ⟨ρ, hρ, -, hρE⟩ := Fi.exists_radius E fun z hz => by
    rcases Finset.mem_union.1 hz with hz | hz <;> obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    · exact hacr (Finset.mem_filter.1 hx).2
    · exact (hQmem x (hQ.mem_toFinset.1 hx)).2
  have hfeet : ∀ x ∈ P ∪ P₁ ∪ P₂ ∪ P', x.2 ∉ D.core →
      D.across x.2 ∉ Fi.h '' (univ ×ˢ closedBall (0 : ℂ) ρ) := fun x hx hy =>
    hρE _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hy⟩)))
  set l := meridianBack hrange a hρ
  have hl : ∀ z, l z ∈ S := meridianBack_notMem hrange a hρ
  have hacl : ∀ z, D.across (l z) = meridianPoint Fi a ρ z := fun z =>
    (backPoint_spec hrange (meridianCircle_notMem Fi a hρ z)).2
  have hball : ∀ w ∈ closedBall (0 : ℂ) 1,
      meridianPoint Fi a ρ w ∈ Fi.h '' (univ ×ˢ closedBall (0 : ℂ) ρ) := fun w hw =>
    ⟨(a, (ρ : ℂ) * w), ⟨mem_univ _, by
      rw [mem_closedBall_zero_iff] at hw ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
      exact mul_le_of_le_one_right hρ.le hw⟩, rfl⟩
  have hav : ∀ {R : Finset (ℝ × M.carrier)}, R ⊆ P ∪ P₁ ∪ P₂ ∪ P' → ∀ z σ, (σ, l z) ∉ R :=
    fun {R} hR z σ hm => hfeet _ (hR hm) (hl z) (hacl z ▸ hball z (by simp [Circle.norm_coe]))
  have hsub : P ⊆ P ∪ P₁ ∪ P₂ ∪ P' ∧ P₁ ⊆ P ∪ P₁ ∪ P₂ ∪ P' ∧ P₂ ⊆ P ∪ P₁ ∪ P₂ ∪ P' ∧
      P' ⊆ P ∪ P₁ ∪ P₂ ∪ P' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro x hx <;> simp [hx]
  have hmc : Continuous (meridianPoint Fi a ρ) :=
    Fi.contMDiff_h.continuous.comp (f := fun w : ℂ => (a, (ρ : ℂ) * w)) (by fun_prop)
  -- the paths over the circle and their turns
  let n : ∀ {R : Finset (ℝ × M.carrier)}, D.JoinData (R : Set (ℝ × M.carrier)) →
      ℝ → Circle → ℝ × ℂ := fun F' τ z => D.transfer (l z) (F'.joining τ (l z))
  have hn : ∀ {R : Finset (ℝ × M.carrier)} (F' : D.JoinData (R : Set (ℝ × M.carrier))),
      R ⊆ P ∪ P₁ ∪ P₂ ∪ P' → ContinuousOn (uncurry (n F')) (Icc 0 1 ×ˢ univ) ∧
        ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, n F' τ z ≠ 0 := fun {R} F' hR => by
    refine ⟨((D.continuousOn_transfer.comp_continuous l.continuous hl).comp
      continuous_snd).continuousOn.clm_apply
        (F'.continuousOn_joining.comp (f := fun x : ℝ × Circle => (x.1, l x.2))
          (Continuous.continuousOn (by fun_prop)) fun x hx =>
            ⟨⟨hx.1, hl x.2⟩, hav hR _ _⟩), fun τ hτ z e => ?_⟩
    exact F'.joining_ne_zero (τ, l z) ⟨⟨hτ, hl z⟩, hav hR _ _⟩
      (hinj (hl z) (e.trans (map_zero _).symm))
  have hlift : ∀ {b : N.carrier → ℝ × ℂ}, Continuous b → (∀ z, b z ≠ 0) →
      ∃ d : ℂ → ℂ × ℂ, ContinuousOn d (closedBall 0 1) ∧
        ∀ w ∈ closedBall (0 : ℂ) 1, IsSpinor (b (meridianPoint Fi a ρ w)) (d w) ∧ d w ≠ 0 :=
    fun {b} hb hb0 => exists_hasPoleDegree_lift (f := fun w => b (meridianPoint Fi a ρ w))
      (hb.comp hmc).continuousOn fun w _ => hb0 _
  obtain ⟨dF, hdF, hdFp⟩ := hlift F.continuous_upperMap F.upperMap_ne_zero
  obtain ⟨d₁, hd₁, hd₁p⟩ := hlift F₁.continuous_upperMap F₁.upperMap_ne_zero
  obtain ⟨d₂, hd₂, hd₂p⟩ := hlift F₂.continuous_upperMap F₂.upperMap_ne_zero
  obtain ⟨t, ht, htn⟩ := exists_lift_circle (n := fun z => D.transfer (l z) (F.lowerMap (l z)))
    ((D.continuousOn_transfer.comp_continuous l.continuous hl).clm_apply
      (F.continuous_lowerMap.comp l.continuous))
    fun z e => F.lowerMap_ne_zero (l z) (hinj (hl z) (e.trans (map_zero _).symm))
  have hrimc : ∀ {d : ℂ → ℂ × ℂ}, ContinuousOn d (closedBall 0 1) →
      Continuous fun z : Circle => d z := fun hd =>
    hd.comp_continuous continuous_subtype_val fun z => by simp [Circle.norm_coe]
  have hturn : ∀ {R : Finset (ℝ × M.carrier)} (F' : D.JoinData (R : Set (ℝ × M.carrier))),
      R ⊆ P ∪ P₁ ∪ P₂ ∪ P' → F'.lowerMap = F.lowerMap → ∀ {d : ℂ → ℂ × ℂ},
      ContinuousOn d (closedBall 0 1) →
      (∀ w ∈ closedBall (0 : ℂ) 1, IsSpinor (F'.upperMap (meridianPoint Fi a ρ w)) (d w) ∧
        d w ≠ 0) →
      (∀ z : Circle, IsSpinor (n F' 1 z) (d z) ∧ d z ≠ 0) ∧
        ∃ m, IsTurn (n F') t (fun z => d z) m := fun {R} F' hR he {d} hd hdp => by
    have hend : ∀ z : Circle, IsSpinor (n F' 1 z) (d z) ∧ d z ≠ 0 := fun z => by
      show IsSpinor (D.transfer (l z) (F'.joining 1 (l z))) _ ∧ _
      rw [F'.joining_one _ (hl z), hacl]
      exact hdp _ (by simp [Circle.norm_coe])
    refine ⟨hend, exists_isTurn (hn F' hR).1 (hn F' hR).2 ht (fun z => ?_) (hrimc hd) hend⟩
    show IsSpinor (D.transfer (l z) (F'.joining 0 (l z))) _ ∧ _
    rw [F'.joining_zero _ (hl z), he]
    exact htn z
  obtain ⟨hFend, mF, hmF⟩ := hturn F hsub.1 rfl hdF hdFp
  obtain ⟨h₁end, m₁, hm₁⟩ := hturn F₁ hsub.2.1 ha₁ hd₁ hd₁p
  obtain ⟨h₂end, m₂, hm₂⟩ := hturn F₂ hsub.2.2.1 ha₂ hd₂ hd₂p
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hrevF := hmF.symm (hrimc hdF) hFend ((hn F hsub.1).2 1 h1m)
  have hrev₁ := hm₁.symm (hrimc hd₁) h₁end ((hn F₁ hsub.2.1).2 1 h1m)
  have hrev₂ := hm₂.symm (hrimc hd₂) h₂end ((hn F₂ hsub.2.2.1).2 1 h1m)
  -- the disc between the two maps on `N`
  have hdisc : IsTurn (fun τ z => Φ (τ, meridianPoint Fi a ρ (z : ℂ)))
      (fun z => d₁ z) (fun z => d₂ z) 0 :=
    isTurn_disc (Φ := fun τ w => Φ (τ, meridianPoint Fi a ρ w))
      (hΦ.comp (f := fun x : ℝ × ℂ => (x.1, meridianPoint Fi a ρ x.2))
        (continuous_fst.prodMk (hmc.comp continuous_snd)).continuousOn
        fun x hx => ⟨hx.1, mem_univ _⟩)
      (fun τ hτ w hw => hΦ0 _ ⟨⟨hτ, mem_univ _⟩, fun hm => hρE _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (hQ.mem_toFinset.2 hm))) (hball w hw)⟩)
      hd₁ (fun w hw => by rw [(hΦe _).1]; exact hd₁p w hw)
      hd₂ (fun w hw => by rw [(hΦe _).2]; exact hd₂p w hw)
  -- the turns of the new joining
  have hjoin₁ : ∀ z : Circle, n F₁ 1 z = Φ (0, meridianPoint Fi a ρ (z : ℂ)) := fun z => by
    show D.transfer (l z) (F₁.joining 1 (l z)) = _
    rw [F₁.joining_one _ (hl z), hacl, (hΦe _).1]
  have hjoin₂ : ∀ z : Circle, n F₂ (1 - 1) z = n F 0 z := fun z => by
    show D.transfer (l z) _ = D.transfer (l z) _
    rw [sub_self, F₂.joining_zero _ (hl z), F.joining_zero _ (hl z), ha₂]
  have hhead := hm₁.trans hdisc hjoin₁ ((hn F₁ hsub.2.1).2 1 h1m)
  have htail := hrev₂.trans hmF hjoin₂ fun z => by
    simpa using (hn F₂ hsub.2.2.1).2 0 (left_mem_Icc.2 zero_le_one) z
  have hwhole : IsTurn (n G) t (fun z => dF z) (m₁ + 0 + (-m₂ + mF)) := by
    refine (hhead.trans htail (fun z => ?_) fun z => ?_).congr fun τ _ => funext fun z => ?_
    · norm_num [concatPath]
      show _ = D.transfer (l z) (F₂.joining 1 (l z))
      rw [F₂.joining_one _ (hl z), hacl, (hΦe _).2]
    · norm_num [concatPath]
      rw [(hΦe _).2]
      exact F₂.upperMap_ne_zero _
    · show _ = D.transfer (l z) (concatPath J₁ J₂ τ (l z))
      simp only [J₁, J₂, concatPath]
      split_ifs <;> first
        | rfl
        | (show _ = D.transfer (l z) (φ _ (l z)); rw [hφT (hl z), hacl])
  have hk := (hrevF.trans hwhole (fun z => by
    show D.transfer (l z) (F.joining (1 - 1) (l z)) = D.transfer (l z) (G.joining 0 (l z))
    rw [sub_self, F.joining_zero _ (hl z), G.joining_zero _ (hl z)])
    fun z => by simpa using (hn F hsub.1).2 0 (left_mem_Icc.2 zero_le_one) z)
  have e := sub_eq_of_isTurn (F₀ := F) (F₁ := G) hD hlow hup hfootM hfootN hM hN rfl hrange hC h
    hΛG hρ (fun x hx => hfeet x (hx.elim (fun hx => hsub.1 hx) fun hx => hsub.2.2.2 hx))
    hdF hdFp hdF hdFp hk
  have e' := sub_eq_of_isTurn (F₀ := F₁) (F₁ := F₂) hD hlow hup hfootM hfootN hM hN
    (ha₁.trans ha₂.symm) hrange hC h₁ h₂ hρ
    (fun x hx => hfeet x (hx.elim (fun hx => hsub.2.1 hx) fun hx => hsub.2.2.1 hx))
    hd₁ hd₁p hd₂ hd₂p (hrev₁.trans hm₂ (fun z => by
      show D.transfer (l z) (F₁.joining (1 - 1) (l z)) = D.transfer (l z) (F₂.joining 0 (l z))
      rw [sub_self, F₁.joining_zero _ (hl z), F₂.joining_zero _ (hl z), ha₁, ha₂])
      fun z => by simpa using (hn F₁ hsub.2.1).2 0 (left_mem_Icc.2 zero_le_one) z)
  push_cast at e e'
  rwa [show Λ + (L₁ - L₂) = ΛG by linarith]

end TraceModel

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
