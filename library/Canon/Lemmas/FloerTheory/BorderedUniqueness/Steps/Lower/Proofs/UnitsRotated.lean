/-
Lemmas only: one triangle at regions of small translates read with the vertices rotated.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.CornerUnits
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationClassIndex
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli

/-!
# One triangle at rotated regions

The regions of small translates start on the family that may cross them.  When this is the third
family of a triple, as the upper circles are in the triples of a slide of lower circles, the
regions read with the vertices rotated give one triangle as well: the rotation keeps classes,
holomorphic triangles and the turns of the sides, and no disc is at a vertex with its two sides
in either order.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_rotatedTranslateTriangle`: the only triangle.
* `FloerTheory.BorderedUniqueness.Lower.eventually_ncard_rotatedRegion`: the count.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter Function HeegaardFloer HeegaardFloer.ClassMaslov FarFloer.Based
open HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis hiding MultiDiagram MultiAnalyticData

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- A point without discs on two families has none with the families exchanged. -/
theorem hasNoDisc_swap {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {A B K : Set S} {p : S}
    (h : HasNoDisc A B K p) : HasNoDisc B A K p := by
  intro f z₀ hz₀ hf hfK hfd hfp hfB hfA z hz
  have hneg : MapsTo (fun w : ℂ => -w) (closedBall 0 1) (closedBall 0 1) := fun w hw => by
    simpa using hw
  have := h (fun w => f (-w)) (-z₀) (by rcases hz₀ with rfl | rfl <;> simp)
    (hf.comp continuous_neg.continuousOn hneg) (fun w hw => hfK (hneg hw))
    (fun w hw => (hfd _ (by simpa using hw)).comp w
      (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_id.neg))
    (by simpa using hfp) (fun w hw hre => hfA _ (by simpa using hw) (by simpa using hre))
    (fun w hw hre => hfB _ (by simpa using hw) (by simpa using hre)) (-z) (hneg hz)
  simpa using this

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **The sides of a region, rotated**: read in the chart along the disc turned twice they keep
continuous arguments, with every corner shift zero. -/
theorem exists_rotated_directions {A : Set S} {α β γ : Circle → S} {K E : Set S} {Φ : S → ℂ}
    {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ}
    (h : HS.IsTranslateRegion A α β γ K E Φ Ψ φ) :
    ∃ (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ),
      (∀ t ∈ Icc (-(π / 2)) (π / 2),
        β (σa t) = Ψ (vertexShiftFun (vertexShiftFun (Complex.exp (t * Complex.I))))) ∧
      (∀ t ∈ Icc (π / 2) π,
        α (σc t) = Ψ (vertexShiftFun (vertexShiftFun (Complex.exp (t * Complex.I))))) ∧
      (∀ t ∈ Icc π (3 * π / 2),
        γ (σb t) = Ψ (vertexShiftFun (vertexShiftFun (Complex.exp (t * Complex.I))))) ∧
      ContinuousOn La (Icc (-(π / 2)) (π / 2)) ∧ ContinuousOn Lc (Icc (π / 2) π) ∧
      ContinuousOn Lb (Icc π (3 * π / 2)) ∧
      (∀ t ∈ Icc (-(π / 2)) (π / 2),
        turn (chartVelocity φ β (σa t)) = Complex.exp ((2 * La t : ℝ) * Complex.I)) ∧
      (∀ t ∈ Icc (π / 2) π,
        turn (chartVelocity φ α (σc t)) = Complex.exp ((2 * Lc t : ℝ) * Complex.I)) ∧
      (∀ t ∈ Icc π (3 * π / 2),
        turn (chartVelocity φ γ (σb t)) = Complex.exp ((2 * Lb t : ℝ) * Complex.I)) ∧
      Lb (3 * π / 2) - La (-(π / 2)) ∈ Ioo 0 π ∧ Lc π - Lb π ∈ Ioo 0 π ∧
      Lc (π / 2) - La (π / 2) ∈ Ioo 0 π := by
  obtain ⟨σa, σb, σc, La, Lb, Lc, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ :=
    h.directions
  have hπ := Real.pi_pos
  set μ : ℝ → ℂ := fun t => vertexShiftFun (vertexShiftFun (Complex.exp (t * Complex.I))) with hμ
  have hμc : Continuous μ := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    have h1 := (Complex.norm_exp_ofReal_mul_I t).le
    exact ContinuousAt.comp' (hasDerivAt_vertexShiftFun (norm_vertexShiftFun_le h1)).continuousAt
      (ContinuousAt.comp' (hasDerivAt_vertexShiftFun h1).continuousAt
        (f := fun s : ℝ => Complex.exp (s * Complex.I)) (by fun_prop))
  have hμ1 : ∀ t, ‖μ t‖ = 1 := fun t =>
    (vertexShiftFun_circle (vertexShiftFun_circle (Complex.norm_exp_ofReal_mul_I t)).1).1
  -- the angles on the two halves
  set θr : ℝ → ℝ := fun t => (μ t).arg
  set θl : ℝ → ℝ := fun t => π + (-μ t).arg
  have hexpr : ∀ t, Complex.exp (θr t * Complex.I) = μ t := fun t => by
    have := Complex.norm_mul_exp_arg_mul_I (μ t)
    rwa [hμ1 t, Complex.ofReal_one, one_mul] at this
  have hexpl : ∀ t, Complex.exp (θl t * Complex.I) = μ t := fun t => by
    have := Complex.norm_mul_exp_arg_mul_I (-μ t)
    rw [norm_neg, hμ1 t, Complex.ofReal_one, one_mul] at this
    rw [show ((θl t : ℝ) : ℂ) * Complex.I = π * Complex.I + (-μ t).arg * Complex.I by
      simp only [θl]; push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, this, neg_one_mul,
      neg_neg]
  have hslit : ∀ w : ℂ, ‖w‖ = 1 → 0 ≤ w.re → w ∈ Complex.slitPlane := fun w hw hre => by
    refine Complex.mem_slitPlane_iff.2 (or_iff_not_imp_left.2 fun h0 him => ?_)
    obtain rfl : w = 0 := Complex.ext (le_antisymm (not_lt.1 h0) hre) him
    simp at hw
  -- the arcs of the rotated disc
  have harc : ∀ t, (t ∈ Icc (-(π / 2)) (π / 2) → (μ t).re ≤ 0 ∧ (μ t).im ≤ 0) ∧
      (t ∈ Icc (π / 2) π → 0 ≤ (μ t).re) ∧
      (t ∈ Icc π (3 * π / 2) → (μ t).re ≤ 0 ∧ 0 ≤ (μ t).im) := fun t => by
    have hn := Complex.norm_exp_ofReal_mul_I t
    have hn1 := (vertexShiftFun_circle hn).1
    obtain ⟨ha, hb, hc⟩ := vertexShiftFun_arcs hn
    refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩
    · obtain ⟨h1, h2⟩ := ha (by
        simpa [Complex.exp_ofReal_mul_I_re] using Real.cos_nonneg_of_mem_Icc ht)
      exact (vertexShiftFun_arcs hn1).2.2 h1 h2
    · obtain ⟨h1, h2⟩ := hc
        (by simpa [Complex.exp_ofReal_mul_I_re] using
          Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
        (by simpa [Complex.exp_ofReal_mul_I_im] using
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)
      exact (vertexShiftFun_arcs hn1).2.1 h1 h2
    · refine (vertexShiftFun_arcs hn1).1 (hb ?_ ?_)
      · simpa [Complex.exp_ofReal_mul_I_re] using
          Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])
      · rw [Complex.exp_ofReal_mul_I_im, show t = t - π + π by ring, Real.sin_add_pi]
        linarith [Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ t - π by linarith [ht.1])
          (by linarith [ht.2])]
  have hTa : MapsTo θl (Icc (-(π / 2)) (π / 2)) (Icc π (3 * π / 2)) := fun t ht => by
    obtain ⟨h1, h2⟩ := (harc t).1 ht
    have := Complex.arg_nonneg_iff.2 (show 0 ≤ (-μ t).im by simpa using h2)
    have h3 := (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2
      (show 0 ≤ (-μ t).re by simpa using h1))).2
    exact ⟨by simp only [θl]; linarith, by simp only [θl]; linarith⟩
  have hTc : MapsTo θr (Icc (π / 2) π) (Icc (-(π / 2)) (π / 2)) := fun t ht =>
    abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 ((harc t).2.1 ht))
  have hTb : MapsTo θl (Icc π (3 * π / 2)) (Icc (π / 2) π) := fun t ht => by
    obtain ⟨h1, h2⟩ := (harc t).2.2 ht
    have h3 := (abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2
      (show 0 ≤ (-μ t).re by simpa using h1))).1
    refine ⟨by simp only [θl]; linarith, ?_⟩
    rcases h2.lt_or_eq with h2 | h2
    · have := Complex.arg_neg_iff.2 (show (-μ t).im < 0 by simpa using h2)
      simp only [θl]
      linarith
    · have : (-μ t).arg = 0 := Complex.arg_eq_zero_iff.2 ⟨by simpa using h1, by simp [← h2]⟩
      simp [θl, this]
  have hcl : ∀ I : Set ℝ, (∀ t ∈ I, (μ t).re ≤ 0) → ContinuousOn θl I := fun I hI =>
    continuousOn_const.add (ContinuousOn.comp' (fun w hw => (Complex.continuousAt_arg
      (hslit w (show ‖w‖ = 1 ∧ 0 ≤ w.re from hw).1 hw.2)).continuousWithinAt)
      hμc.neg.continuousOn fun t ht => ⟨by rw [norm_neg, hμ1], by simpa using hI t ht⟩)
  have hcr : ContinuousOn θr (Icc (π / 2) π) :=
    ContinuousOn.comp' (fun w hw => (Complex.continuousAt_arg
      (hslit w (show ‖w‖ = 1 ∧ 0 ≤ w.re from hw).1 hw.2)).continuousWithinAt)
      hμc.continuousOn fun t ht => ⟨hμ1 t, (harc t).2.1 ht⟩
  -- the angles at the corners
  have hv : ∀ (k : Fin 3) (t : ℝ), Complex.exp (t * Complex.I) = vertexPoint k →
      μ t = vertexPoint (k + 1 + 1) := fun k t hk => by
    simp only [hμ, hk]
    exact congrArg Subtype.val ((congrArg vertexShift (vertexShift_vertexPoint k)).trans
      (vertexShift_vertexPoint (k + 1)))
  have hμI : μ (π / 2) = -Complex.I := by
    rw [hv 0 (π / 2) (by simp [vertexPoint, Complex.exp_pi_div_two_mul_I])]
    simp [vertexPoint]
  have hμπ : μ π = Complex.I := by
    rw [hv 1 π (by simp [vertexPoint, Complex.exp_pi_mul_I])]
    simp [vertexPoint]
  have hμn : ∀ t, Complex.exp ((t : ℝ) * Complex.I) = -Complex.I → μ t = -1 := fun t ht => by
    rw [hv 2 t (by simpa [vertexPoint] using ht)]
    simp [vertexPoint]
  have hm : μ (-(π / 2)) = -1 ∧ μ (3 * π / 2) = -1 := by
    refine ⟨hμn _ ?_, hμn _ ?_⟩
    · rw [show ((-(π / 2) : ℝ) : ℂ) * Complex.I = -(π / 2 : ℝ) * Complex.I by push_cast; ring]
      simp [Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
    · rw [show ((3 * π / 2 : ℝ) : ℂ) * Complex.I = π * Complex.I + (π / 2 : ℝ) * Complex.I by
        push_cast; ring, Complex.exp_add]
      simp [Complex.exp_pi_div_two_mul_I, Complex.exp_pi_mul_I]
  have c1 : θl (3 * π / 2) = π ∧ θl (-(π / 2)) = π := by simp [θl, hm.1, hm.2]
  have c2 : θr π = π / 2 ∧ θl π = π / 2 := by
    simp only [θl, θr, hμπ, Complex.arg_I, Complex.arg_neg_I, true_and]
    ring
  have c3 : θr (π / 2) = -(π / 2) ∧ θl (π / 2) = 3 * π / 2 := by
    simp only [θl, θr, hμI, Complex.arg_neg_I, neg_neg, Complex.arg_I, true_and]
    ring
  refine ⟨σb ∘ θl, σc ∘ θl, σa ∘ θr, Lb ∘ θl, Lc ∘ θl, La ∘ θr,
    fun t ht => (e3 _ (hTa ht)).trans (congrArg Ψ (hexpl t)),
    fun t ht => (e1 _ (hTc ht)).trans (congrArg Ψ (hexpr t)),
    fun t ht => (e2 _ (hTb ht)).trans (congrArg Ψ (hexpl t)),
    e6.comp (hcl _ fun t ht => ((harc t).1 ht).1) hTa, e4.comp hcr hTc,
    e5.comp (hcl _ fun t ht => ((harc t).2.2 ht).1) hTb,
    fun t ht => e9 _ (hTa ht), fun t ht => e7 _ (hTc ht), fun t ht => e8 _ (hTb ht), ?_, ?_, ?_⟩
  all_goals simp only [comp_apply, c1, c2, c3]
  · exact e11
  · exact ⟨by linarith [e12.2], by linarith [e12.1]⟩
  · exact ⟨by linarith [e10.2], by linarith [e10.1]⟩

variable [RiemannSurface S] [Nonempty S] {d : ℕ}

/-- **The only triangle at rotated regions.**  With the regions of `(c, a, b)`, so with the third
family crossing them, the product of the regions turned twice is the only holomorphic triangle
that avoids points dense outside them. -/
theorem exists_rotatedTranslateTriangle {a b c : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hc : IsCurveFamily c) (τ : Equiv.Perm (Fin d))
    {K E : Fin d → Set S} {Φ : Fin d → S → ℂ} {Ψ : Fin d → ℂ → S}
    {φ : Fin d → OpenPartialHomeomorph S ℂ}
    (hreg : ∀ k, HS.IsTranslateRegion (circleSet c) (c k) (a (τ k)) (b (τ k)) (K k) (E k) (Φ k)
      (Ψ k) (φ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hother : ∀ k, ∀ z ∈ K k, z ∈ circleSet a ∪ circleSet b →
      z ∈ range (a (τ k)) ∪ range (b (τ k)))
    {x y v : SymmetricProductSpace S d} (hx : x = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hy : y = SymmetricProductSpace.mk fun k => Ψ k Complex.I)
    (hv : v = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I))
    {P : Set S} (hdense : (⋃ k, K k)ᶜ ⊆ closure P)
    (hoff : ∀ p ∈ P, p ∉ circleSet a ∪ circleSet b ∪ circleSet c)
    (hPK : ∀ p ∈ P, ∀ k, p ∉ K k) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (h : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u),
      (∀ z : closedBall (0 : ℂ) 1,
        u z = SymmetricProductSpace.mk fun k => Ψ k (vertexShiftFun (vertexShiftFun z))) ∧
      (∀ p ∈ P, IsTriangleMultiplicity p (Quot.mk _ ⟨u, h⟩ : TriangleClass (torus (range ∘ a))
        (torus (range ∘ b)) (torus (range ∘ c)) x y v) 0) ∧
      {w | ∃ ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v,
        (∀ p ∈ P, IsTriangleMultiplicity p ψ 0) ∧
          w ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) (fun _ => StandardDisk.smulI 0) ψ} = {u} := by
  obtain ⟨u, h, hu, -, hmult, huniq⟩ := HS.exists_translateTriangle hc ha hb τ hreg hdisj hother
    hv hx hy hdense (fun p hp hm => hoff p hp (by
      rcases hm with (hm | hm) | hm
      exacts [Or.inr hm, Or.inl (Or.inl hm), Or.inl (Or.inr hm)])) hPK
  have hJ : ∀ z ∈ ball (0 : ℂ) 1, ∀ (q : SymmetricProductSpace S d)
      (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
      (fun _ => StandardDisk.smulI 0) z q ((fun _ => StandardDisk.smulI 0) z q w) = -w :=
    fun z _ q w => (fun u : Fin d → ℂ => show Complex.I • Complex.I • u = -u by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]) w
  have hval : ∀ z, rotateTriangle (rotateTriangle u) z =
      SymmetricProductSpace.mk fun k => Ψ k (vertexShiftFun (vertexShiftFun z)) := fun z => by
    rw [rotateTriangle_apply, rotateTriangle_apply, hu]
    rfl
  refine ⟨_, h.rotate.rotate, hval,
    fun p hp => isTriangleMultiplicity_rotateClass (isTriangleMultiplicity_rotateClass
      (hmult p hp)), Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · obtain ⟨ψ, hψ, hw⟩ := huniq.superset (mem_singleton u)
    exact ⟨rotateClass (rotateClass ψ),
      fun p hp => isTriangleMultiplicity_rotateClass (isTriangleMultiplicity_rotateClass (hψ p hp)),
      rotateTriangle_mem_triangleModuli hJ (rotateTriangle_mem_triangleModuli hJ hw)⟩
  · rintro w ⟨ψ, hψ, hw⟩
    obtain rfl : rotateTriangle w = u := huniq.subset ⟨rotateClass ψ,
      fun p hp => isTriangleMultiplicity_rotateClass (hψ p hp),
      rotateTriangle_mem_triangleModuli hJ hw⟩
    exact (rotateTriangle_rotateTriangle_rotateTriangle w).symm

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

/-- **One triangle at rotated regions**, for families of a corner size at least one. -/
theorem eventually_ncard_rotatedRegion (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {T : ℝ}
    (hT : 1 ≤ T) (hadm : D.IsAdmissible) {P : Set D.Surface} (hw : range D.w ⊆ P)
    (hP : ∀ s ∈ P, s ∉ ⋃ a, familySet D.curve a)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hJlim : Tendsto (fun n => J n 1) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d))))
    {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hF : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n))
    (hFlim : Tendsto F atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)))
    (τ : Equiv.Perm (Fin D.d)) {K E : Fin D.d → Set D.Surface} {Φ : Fin D.d → D.Surface → ℂ}
    {Ψ : Fin D.d → ℂ → D.Surface} {χ : Fin D.d → OpenPartialHomeomorph D.Surface ℂ}
    (hR : ∀ k, HS.IsTranslateRegion (circleSet (D.curve l)) (D.curve l k) (D.curve i (τ k))
      (D.curve j (τ k)) (K k) (E k) (Φ k) (Ψ k) (χ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hfirst : ∀ k, circleSet (D.curve i) ∩ K k ⊆ range (D.curve i (τ k)))
    (hsecond : ∀ k, circleSet (D.curve j) ∩ K k ⊆ range (D.curve j (τ k)))
    (hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hy : y.1 = SymmetricProductSpace.mk fun k => Ψ k Complex.I)
    (hv : v.1 = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I))
    (hdense : (⋃ k, K k)ᶜ ⊆ closure P) (hPK : ∀ q ∈ P, ∀ k, q ∉ K k) :
    ∀ᶠ n in atTop, {u | ∃ c : D.TriClass x y v, (∀ q ∈ P, IsTriangleMultiplicity q c 0) ∧
      (∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ ↔
        μ = 0) ∧ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c}.ncard = 1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hoff : ∀ q ∈ P,
      q ∉ circleSet (D.curve i) ∪ circleSet (D.curve j) ∪ circleSet (D.curve l) := by
    rintro q hq ((h | h) | h) <;> exact hP q hq (mem_iUnion.2 ⟨_, h⟩)
  obtain ⟨u₀, h₀, hu, -, huniq⟩ := exists_rotatedTranslateTriangle (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) τ hR hdisj
    (fun k q hq h => h.imp (fun h => hfirst k ⟨h, hq⟩) fun h => hsecond k ⟨h, hq⟩)
    hx hy hv hdense hoff hPK
  set r : ℂ → ℂ := fun z => vertexShiftFun (vertexShiftFun z)
  have hr : MapsTo r (closedBall 0 1) (closedBall 0 1) := fun z hz => mem_closedBall_zero_iff.2
    (norm_vertexShiftFun_le (norm_vertexShiftFun_le (mem_closedBall_zero_iff.1 hz)))
  have hrc : ContinuousOn r (closedBall 0 1) := fun z hz =>
    ((hasDerivAt_vertexShiftFun (norm_vertexShiftFun_le
      (mem_closedBall_zero_iff.1 hz))).continuousAt.comp
      (hasDerivAt_vertexShiftFun (mem_closedBall_zero_iff.1 hz)).continuousAt).continuousWithinAt
  have hmem : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1, Ψ k z ∈ K k := fun k z hz =>
    (hR k).region.inv_mapsTo hz
  have hKc : ∀ k, IsCompact (K k) := fun k => (hR k).region.image_eq ▸
    (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hR k).region.inv_continuousOn
  have hno := fun k => (hR k).hasNoDisc (B := circleSet (D.curve i))
    (C₀ := circleSet (D.curve j)) (subset_iUnion (fun m => range (D.curve l m)) k) (hfirst k)
    (hsecond k) ((D.finite_inter hij).subset (inter_subset_inter
      (subset_iUnion (fun m => range (D.curve i m)) _)
      (subset_iUnion (fun m => range (D.curve j m)) _)))
  have hback : ∀ k, ∀ z ∈ closedBall (0 : ℂ) 1,
      (χ k).symm (χ k (Ψ k (r z))) = Ψ k (r z) :=
    fun k z hz => (χ k).left_inv ((hR k).subset_source (hmem k _ (hr hz)))
  have hcirc : ∀ (k : Fin D.d) (t : ℝ), Ψ k (r (Complex.exp (t * Complex.I))) =
      (χ k).symm (χ k (Ψ k (r (Complex.exp (t * Complex.I))))) := fun k t =>
    (hback k _ (mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le)).symm
  have hoff₂ : ∀ {a b : Fin N}, ∀ q ∈ P, q ∉ circleSet (D.curve a) ∪ circleSet (D.curve b) := by
    rintro a b q hq (h | h) <;> exact hP q hq (mem_iUnion.2 ⟨_, h⟩)
  choose σa σb σc La Lb Lc e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 using
    fun k => exists_rotated_directions (hR k)
  exact eventually_ncard_immersedTriangle_of_cornerSize Δ hij hjl hil hT hadm hw hP hJ hF hFlim
    (p := 4) (by norm_num) (by norm_num) hJlim (h := fun k => (χ k).symm)
    (χ := fun k _ => χ k) (w := fun k z => χ k (Ψ k (r z)))
    (fun k => isImmersedChart_of_mem_maximalAtlas (hR k).mem_maximalAtlas)
    (fun k => (χ k).continuousOn.comp ((hR k).region.inv_continuousOn.comp hrc hr)
      fun z hz => (hR k).subset_source (hmem k _ (hr hz)))
    (fun k z hz => (χ k).map_source ((hR k).subset_source (hmem k _ (hr hz))))
    (fun k k' hkk => (hdisj hkk).mono
      (image_subset_iff.2 fun z hz => (congrArg (· ∈ K k) (hback k z hz)).mpr (hmem k _ (hr hz)))
      (image_subset_iff.2 fun z hz => (congrArg (· ∈ K k') (hback k' z hz)).mpr (hmem k' _ (hr hz))))
    h₀ (fun z => (hu z).trans (congrArg _ (funext fun k => (hback k z z.2).symm))) huniq
    (MultiDiagram.hasPositiveDiscsAt_of_noDisc hKc hdisj hdense hoff₂
      (fun k => hmem k _ (by simp)) hx fun k => (hno k).2.1)
    (MultiDiagram.hasPositiveDiscsAt_of_noDisc hKc hdisj hdense hoff₂
      (fun k => hmem k _ (by simp)) hy fun k => hasNoDisc_swap (hno k).2.2)
    (MultiDiagram.hasPositiveDiscsAt_of_noDisc hKc hdisj hdense hoff₂
      (fun k => hmem k _ (by simp)) hv fun k => hasNoDisc_swap (hno k).1) τ τ 1
    (σa := fun t k => σa k t) (σb := fun t k => σb k t) (σc := fun t k => σc k t)
    (La := fun t k => La k t) (Lb := fun t k => Lb k t) (Lc := fun t k => Lc k t)
    (fun t ht k => (e1 k t ht).trans (hcirc k t)) (fun t ht k => (e2 k t ht).trans (hcirc k t))
    (fun t ht k => (e3 k t ht).trans (hcirc k t)) e4 e5 e6
    (fun t ht k => e7 k t ht) (fun t ht k => e8 k t ht) (fun t ht k => e9 k t ht)
    (mx := fun _ => 0) (my := fun _ => 0) (mv := fun _ => 0)
    (fun k => by simpa using e10 k) (fun k => by simpa using e11 k)
    (fun k => by simpa using e12 k) fun _ => rfl

end FloerTheory.BorderedUniqueness.Lower

end
