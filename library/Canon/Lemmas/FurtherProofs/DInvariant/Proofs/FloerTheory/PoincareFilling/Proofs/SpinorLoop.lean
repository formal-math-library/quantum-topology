import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Dictionary.Insert

/-!
# Shifting the number by a loop

A map `w` to the circle gives over every point a loop at the pole of non-zero vectors, the image of
the loop of pairs `((1 - τ) + τ w, τ (1 - τ))`.  Over a circle on which `w` turns `n` times, in
any frames, the lifts along the loops turn `n` times up to one sign, which depends on the frames
alone.  Put before the joining of data whose map on the incoming end is the pole, these loops keep
both maps and change the number by twice that.

## Main definitions

* `FloerTheory.NegativeDefinite.SpinC.loopVector τ w`: the loops.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.exists_isTurn_loopVector`: their
  turns.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_joinData_loop`: the
  shift. -/

open Module Set Function Metric AlgebraicTopology FloerAnalysis FloerAnalysis.SpinClass EulerVect
  PoleDegree SingularSimplex

open scoped Manifold ContDiff Topology Real ComplexConjugate

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

/-- The pair of the time and the point of the circle. -/
def loopSpinor (p : ℝ × Circle) : ℂ × ℂ :=
  (((1 - p.1 : ℝ) : ℂ) + (p.1 : ℂ) * p.2, ((p.1 * (1 - p.1) : ℝ) : ℂ))

/-- The loop at the pole of a point of the circle. -/
def loopVector (τ : ℝ) (w : Circle) : ℝ × ℂ :=
  spinorRotation (loopSpinor (τ, w)) (1, 0)

/-- The pairs are continuous. -/
theorem continuous_loopSpinor : Continuous loopSpinor := by
  unfold loopSpinor
  fun_prop

/-- The pairs are not zero. -/
theorem loopSpinor_ne_zero (p : ℝ × Circle) : loopSpinor p ≠ 0 := fun h => by
  have h1 : ((1 - p.1 : ℝ) : ℂ) + (p.1 : ℂ) * p.2 = 0 := congrArg Prod.fst h
  have h2 : ((p.1 * (1 - p.1) : ℝ) : ℂ) = 0 := congrArg Prod.snd h
  rcases mul_eq_zero.1 (Complex.ofReal_eq_zero.1 h2) with h3 | h3
  · simp [h3] at h1
  · rw [h3, ← eq_of_sub_eq_zero h3] at h1
    simp at h1

/-- The loops are continuous. -/
theorem continuous_loopVector : Continuous fun p : ℝ × Circle => loopVector p.1 p.2 :=
  (continuousOn_univ.1
    (continuousOn_spinorRotation continuous_loopSpinor.continuousOn)).clm_apply continuous_const

/-- The loops have no zeros. -/
theorem loopVector_ne_zero (τ : ℝ) (w : Circle) : loopVector τ w ≠ 0 := fun h => by
  have h' := injective_spinorRotation (loopSpinor_ne_zero (τ, w)) (h.trans (map_zero _).symm)
  simpa using congrArg Prod.fst h'

/-- The loops begin at the pole. -/
theorem loopVector_zero (w : Circle) : loopVector 0 w = (1, 0) := by
  simp [loopVector, loopSpinor, spinorRotation_apply]

/-- The loops end at the pole. -/
theorem loopVector_one (w : Circle) : loopVector 1 w = (1, 0) := by
  simp [loopVector, loopSpinor, spinorRotation_apply]

/-- **The turns of the loops.**  They are the turns of the map to the circle up to one sign of
the frames. -/
theorem exists_isTurn_loopVector {L : Circle → (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (hL : Continuous L)
    (hLi : ∀ z, Injective (L z)) {t : Circle → ℂ × ℂ} (ht : Continuous t)
    (htn : ∀ z, IsSpinor (L z (1, 0)) (t z) ∧ t z ≠ 0) :
    ∃ ε : ℤˣ, ∀ (w : Circle → Circle), Continuous w → ∀ n : ℤ,
      Winds (fun θ => (w (Circle.exp θ) : ℂ)) n →
        IsTurn (fun τ z => L z (loopVector τ (w z))) t t ((ε : ℤ) * n) := by
  have hadd : ∀ (s : ℂ × ℂ) (A B : ℝ × ℂ), normal s (A + B) = normal s A + normal s B :=
    fun s A B => by simp [normal, map_add]
  have hne : ∀ z, L z (1, 0) ≠ 0 := fun z h => by
    simpa using congrArg Prod.fst (hLi z (h.trans (map_zero _).symm))
  -- the normal coordinates of the two axes across the pole
  let A : ℝ → ℂ := fun θ => normal (t (Circle.exp θ)) (L (Circle.exp θ) (0, 1))
  let B : ℝ → ℂ := fun θ => normal (t (Circle.exp θ)) (L (Circle.exp θ) (0, Complex.I))
  have hLe : Continuous fun θ : ℝ => L (Circle.exp θ) := hL.comp Circle.exp.continuous
  have hte : Continuous fun θ : ℝ => t (Circle.exp θ) := ht.comp Circle.exp.continuous
  have hAB : ∀ v : ℝ × ℂ, Continuous fun θ : ℝ =>
      normal (t (Circle.exp θ)) (L (Circle.exp θ) v) := fun v =>
    Continuous.comp' (f := fun θ : ℝ => (t (Circle.exp θ), L (Circle.exp θ) v))
      (g := fun q : (ℂ × ℂ) × (ℝ × ℂ) => normal q.1 q.2) continuous_normal
      (hte.prodMk (hLe.clm_apply continuous_const))
  have hnv : ∀ (v : ℝ × ℂ), v.2 ≠ 0 → ∀ θ : ℝ,
      normal (t (Circle.exp θ)) (L (Circle.exp θ) v) ≠ 0 := fun v hv θ =>
    normal_ne_zero (hne _) (htn _).1 (htn _).2 fun r hr => hv (by
      rw [hLi _ (hr.trans (map_smul _ _ _).symm)]
      simp)
  have hA0 : ∀ θ, A θ ≠ 0 := hnv (0, 1) (by simp)
  set μ : ℝ → ℂ := fun θ => B θ / A θ with hμdef
  have hμc : Continuous μ := (hAB (0, Complex.I)).div (hAB (0, 1)) hA0
  have hper : ∀ v : ℝ × ℂ, Periodic (fun θ : ℝ => normal (t (Circle.exp θ)) (L (Circle.exp θ) v))
      (2 * π) := fun v θ => by
    simp only [Circle.periodic_exp θ]
  have hμp : Periodic μ (2 * π) := fun θ =>
    congrArg₂ (· / ·) (hper (0, Complex.I) θ) (hper (0, 1) θ)
  have hμim : ∀ θ, (μ θ).im ≠ 0 := fun θ h => by
    refine hnv (((0 : ℝ), Complex.I) + (-(μ θ).re) • ((0 : ℝ), (1 : ℂ))) ?_ θ ?_
    · intro e
      have := congrArg Complex.im e
      simp at this
    rw [map_add, map_smul, hadd, normal_smul]
    have e : μ θ = ((μ θ).re : ℂ) := Complex.ext (by simp) (by simp [h])
    rw [hμdef, div_eq_iff (hA0 θ)] at e
    show B θ + ((-(μ θ).re : ℝ) : ℂ) * A θ = 0
    rw [e]
    push_cast
    ring
  obtain ⟨c, hc⟩ := exists_winds (hAB (0, 1)) hA0 (hper (0, 1))
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ∀ θ, 0 < ((ε : ℤ) : ℝ) * (μ θ).im := by
    by_cases h : ∀ θ, 0 < (μ θ).im
    · exact ⟨1, fun θ => by simpa using h θ⟩
    · push Not at h
      obtain ⟨θ₀, hθ₀⟩ := h
      refine ⟨-1, fun θ => ?_⟩
      have hneg : (μ θ).im < 0 := by
        by_contra hθ
        push Not at hθ
        obtain ⟨x, hx⟩ := intermediate_value_univ θ₀ θ (Complex.continuous_im.comp hμc)
          (show (0 : ℝ) ∈ Icc (μ θ₀).im (μ θ).im from ⟨hθ₀, hθ⟩)
        exact hμim x hx
      simpa using hneg
  refine ⟨ε, fun w hw n hn => ?_⟩
  -- the lift along the loops
  set p : ℝ → Circle → ℂ × ℂ := fun τ z => loopSpinor (τ, w z) with hp
  have hpc : Continuous fun x : ℝ × Circle => p x.1 x.2 :=
    continuous_loopSpinor.comp (continuous_fst.prodMk (hw.comp continuous_snd))
  have hnc : Continuous fun x : ℝ × Circle => L x.2 (loopVector x.1 (w x.2)) :=
    (hL.comp continuous_snd).clm_apply (continuous_loopVector.comp
      (f := fun x : ℝ × Circle => (x.1, w x.2)) (continuous_fst.prodMk (hw.comp continuous_snd)))
  have hn0 : ∀ (τ : ℝ) z, L z (loopVector τ (w z)) ≠ 0 := fun τ z h =>
    loopVector_ne_zero _ _ (hLi z (h.trans (map_zero _).symm))
  obtain ⟨k, T, hT, hTn, hT0, hk⟩ := exists_isTurn (n := fun τ z => L z (loopVector τ (w z)))
    hnc.continuousOn (fun τ _ z => hn0 τ z) ht (fun z => by simpa [loopVector_zero] using htn z)
    ht (fun z => by simpa [loopVector_one] using htn z)
  -- a field beside the loops
  set y : ℝ → ℝ → ℝ × ℂ := fun τ θ =>
    L (Circle.exp θ) (spinorRotation (p τ (Circle.exp θ)) (0, 1)) with hy
  have hyc : Continuous fun x : ℝ × ℝ => y x.1 x.2 :=
    (hLe.comp continuous_snd).clm_apply
      ((continuousOn_univ.1 (continuousOn_spinorRotation
        (hpc.comp (f := fun x : ℝ × ℝ => (x.1, Circle.exp x.2))
          (continuous_fst.prodMk (Circle.exp.continuous.comp continuous_snd))).continuousOn)).clm_apply
        continuous_const)
  have hy0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, ∀ r : ℝ,
      y τ θ ≠ r • L (Circle.exp θ) (loopVector τ (w (Circle.exp θ))) := fun τ _ θ r h => by
    rw [← map_smul] at h
    have h' := hLi _ h
    rw [loopVector, ← map_smul] at h'
    simpa using congrArg Prod.snd (injective_spinorRotation (loopSpinor_ne_zero _) h')
  have hm₀ : Winds (fun θ => normal (T (0, Circle.exp θ)) (y 0 θ)) c := by
    refine (funext fun θ => ?_ : (fun θ => normal (T (0, Circle.exp θ)) (y 0 θ)) = A) ▸ hc
    simp [hT0, hy, hp, A, loopSpinor, spinorRotation_apply]
  -- the turns at the end
  have hlast : ∀ θ, normal (t (Circle.exp θ)) (y 1 θ) =
      (((conj (w (Circle.exp θ) : ℂ) ^ 2).re : ℂ) +
        ((conj (w (Circle.exp θ) : ℂ) ^ 2).im : ℂ) * μ θ) * A θ := fun θ => by
    set u : ℂ := conj (w (Circle.exp θ) : ℂ) ^ 2
    have e : spinorRotation (p 1 (Circle.exp θ)) (0, 1) = ((0 : ℝ), u) := by
      simp [hp, u, loopSpinor, spinorRotation_apply]
    have hu : ((0 : ℝ), u) = u.re • ((0 : ℝ), (1 : ℂ)) + u.im • ((0 : ℝ), Complex.I) := by
      simp [Complex.real_smul]
    simp only [hy, e]
    rw [hu, map_add, map_smul, map_smul, hadd, normal_smul, normal_smul]
    show (u.re : ℂ) * A θ + (u.im : ℂ) * B θ = _
    have := hA0 θ
    simp only [hμdef]
    field_simp
  have hwc : Continuous fun θ : ℝ => (w (Circle.exp θ) : ℂ) :=
    continuous_subtype_val.comp (hw.comp Circle.exp.continuous)
  have hm₁ : Winds (fun θ => normal (t (Circle.exp θ)) (y 1 θ)) (c - 2 * ((ε : ℤ) * n)) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · have h := (winds_re_add_im_mul (b := fun θ => starRingEnd ℂ (w (Circle.exp θ) : ℂ) ^ 2) hμc
        hμp (fun θ => by simpa using hε θ) ((Complex.continuous_conj.comp hwc).pow 2)
        (fun θ => by simp only [Circle.periodic_exp θ])
        (by simpa [pow_two] using hn.conj.mul hn.conj)).mul hc
      rw [show c - 2 * (((1 : ℤˣ) : ℤ) * n) = -n + -n + c by push_cast; ring]
      refine (funext fun θ => ?_ : (fun θ => normal (t (Circle.exp θ)) (y 1 θ)) = _) ▸ h
      rw [hlast]
    · have h := (winds_re_add_im_mul (μ := fun θ => -μ θ) hμc.neg
        (fun θ => congrArg Neg.neg (hμp θ)) (fun θ => by simpa using hε θ)
        (b := fun θ => (w (Circle.exp θ) : ℂ) ^ 2) (hwc.pow 2)
        (fun θ => by simp only [Circle.periodic_exp θ])
        (by simpa [pow_two] using hn.mul hn)).mul hc
      rw [show c - 2 * (((-1 : ℤˣ) : ℤ) * n) = n + n + c by push_cast; ring]
      refine (funext fun θ => ?_ : (fun θ => normal (t (Circle.exp θ)) (y 1 θ)) = _) ▸ h
      rw [hlast, ← map_pow]
      simp [pow_two, A]
      left
      ring
  obtain ⟨k', he, hk'⟩ := exists_winds_spinorFactor_of_turns
    (Ψ := fun τ θ => L (Circle.exp θ) (loopVector τ (w (Circle.exp θ))))
    (fun τ _ θ => hn0 τ _) (S := fun τ θ => T (τ, Circle.exp θ))
    (hT.comp (f := fun x : ℝ × ℝ => (x.1, Circle.exp x.2))
      (continuous_fst.prodMk (Circle.exp.continuous.comp continuous_snd)).continuousOn
      fun x hx => ⟨hx.1, mem_univ _⟩)
    (fun τ _ θ => by simp only [Circle.periodic_exp θ]) (fun τ hτ θ => hTn τ hτ _)
    (y := y) hyc.continuousOn (fun τ _ θ => by simp only [hy, Circle.periodic_exp θ]) hy0 hte
    (fun θ => by simp only [Circle.periodic_exp θ])
    (fun θ => by simpa [loopVector_one] using htn (Circle.exp θ)) hm₀ hm₁
  obtain rfl : k = (ε : ℤ) * n := by
    have := hk.unique hk'
    omega
  exact ⟨T, hT, hTn, hT0, hk⟩

/-- **Back along a path and forth along it after a loop.**  The turns are those of the loop. -/
theorem exists_isTurn_loop_backForth {L : Circle → (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (hL : Continuous L)
    (hLi : ∀ z, Injective (L z)) {nF : ℝ → Circle → ℝ × ℂ}
    (hc : ContinuousOn (uncurry nF) (Icc 0 1 ×ˢ univ))
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z, nF τ z ≠ 0) (hstart : ∀ z, nF 0 z = L z (1, 0))
    {d : Circle → ℂ × ℂ} (hd : Continuous d) (hend : ∀ z, IsSpinor (nF 1 z) (d z) ∧ d z ≠ 0) :
    ∃ ε : ℤˣ, ∀ (w : Circle → Circle), Continuous w → ∀ n : ℤ,
      Winds (fun θ => (w (Circle.exp θ) : ℂ)) n →
        IsTurn (concatPath (fun τ => nF (1 - τ))
          (concatPath (fun τ z => L z (loopVector τ (w z))) nF)) d d ((ε : ℤ) * n) := by
  obtain ⟨t, ht, htn⟩ := exists_lift_circle (n := fun z => L z (1, 0))
    (hL.clm_apply continuous_const) fun z e => by
      simpa using congrArg Prod.fst (hLi z (e.trans (map_zero _).symm))
  obtain ⟨ε, hε⟩ := exists_isTurn_loopVector hL hLi ht htn
  obtain ⟨k, hk⟩ := exists_isTurn hc h0 ht (fun z => by rw [hstart]; exact htn z) hd hend
  refine ⟨ε, fun w hw n hn => ?_⟩
  have hwhole := (hε w hw n hn).trans hk (fun z => by rw [loopVector_one, hstart])
    fun z e => loopVector_ne_zero _ _ (hLi z (e.trans (map_zero _).symm))
  have h := (hk.symm hd hend (h0 1 (right_mem_Icc.2 zero_le_one))).trans hwhole
    (fun z => by simp [concatPath, loopVector_zero, hstart])
    fun z => by simpa using h0 0 (left_mem_Icc.2 zero_le_one) z
  rwa [show -k + ((ε : ℤ) * n + k) = (ε : ℤ) * n by ring] at h

namespace TraceModel

open _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} {g : Metric4 W.carrier}
  {D : TraceModel W.carrier M.carrier N.carrier} {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {K : Knot.Link (𝓡 3) Y 1} {oY : Manifold.Orientation (𝓡 3) Y} {T : Knot.Tube K}
  {p q r s : ℤ} {oN : Manifold.Orientation (𝓡 3) N.carrier}
  {Fi : Surgery.Filling oY T p q r s N.carrier oN}
  {C : singularChain (unitInterval × Circle) 2} {a : ℝ}

/-- The turns of a map to the circle on the meridian circle carried back do not depend on the
radius. -/
theorem winds_meridianBack (hrange : D.across '' D.coreᶜ = Fi.coreCircleᶜ)
    {χ : M.carrier → Circle} (hχ : ContinuousOn χ D.coreᶜ) {n : ℤ}
    (hn : Winds (fun θ => (χ (meridianBack hrange a one_pos (Circle.exp θ)) : ℂ)) n) {ρ : ℝ}
    (hρ : 0 < ρ) : Winds (fun θ => (χ (meridianBack hrange a hρ (Circle.exp θ)) : ℂ)) n := by
  let R : ℝ → ℝ := fun u => (1 - u) + u * ρ
  have hR : ∀ u ∈ Icc (0 : ℝ) 1, 0 < R u := fun u hu => by
    rcases hu.2.eq_or_lt with rfl | h
    · simpa [R] using hρ
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg hu.1 hρ.le)
  let f : ℝ → ℝ → N.carrier := fun u θ => meridianPoint Fi a (R u) (Circle.exp θ : ℂ)
  have hf : Continuous (uncurry f) := Fi.contMDiff_h.continuous.comp
    (f := fun x : ℝ × ℝ => (a, (R x.1 : ℂ) * (Circle.exp x.2 : ℂ))) (by fun_prop)
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, f u θ ∉ Fi.coreCircle := fun u hu θ =>
    meridianCircle_notMem Fi a (hR u hu) _
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, ∀ θ, D.backPoint (f u θ) ∈ D.coreᶜ := fun u hu θ =>
    (backPoint_spec hrange (hmem u hu θ)).1
  have hW := winds_of_homotopy (G := fun u θ => (χ (D.backPoint (f u θ)) : ℂ))
    (continuous_subtype_val.comp_continuousOn (hχ.comp
      ((continuousOn_backPoint hrange).comp hf.continuousOn fun x hx => hmem _ hx.1 _)
      fun x hx => hb _ hx.1 _))
    (fun u _ θ => Circle.coe_ne_zero _) (fun u _ θ => by simp only [f, Circle.periodic_exp θ])
    (n := n) (by
      simp only [f, R, sub_zero, zero_mul, add_zero]
      exact hn)
  simp only [f, R, sub_self, zero_add, one_mul] at hW
  exact hW

open Classical in
/-- Loops put before the joining. -/
theorem exists_joinData_concat {P : Finset (ℝ × M.carrier)}
    (F : D.JoinData (P : Set (ℝ × M.carrier))) (ha : F.lowerMap = fun _ => (1, 0))
    {w : M.carrier → Circle} (hw : ContinuousOn w D.coreᶜ) :
    ∃ (P' : Finset (ℝ × M.carrier)) (G : D.JoinData (P' : Set (ℝ × M.carrier))),
      (∀ x ∈ P', ∃ x' ∈ P, x'.2 = x.2) ∧ G.lowerMap = F.lowerMap ∧ G.upperMap = F.upperMap ∧
      G.joining = concatPath (fun σ y => loopVector σ (w y)) F.joining := by
  set p : ℝ → M.carrier → ℝ × ℂ := fun σ y => loopVector σ (w y) with hp
  have hpc : ContinuousOn (uncurry p) ((Icc 0 1 ×ˢ D.coreᶜ) \ (∅ : Set (ℝ × M.carrier))) :=
    continuous_loopVector.comp_continuousOn (f := fun x : ℝ × M.carrier => (x.1, w x.2))
      (continuous_fst.continuousOn.prodMk (hw.comp continuous_snd.continuousOn fun x hx => hx.1.2))
  obtain ⟨hG, hGc, hG0⟩ := concatPath_spec (P := (∅ : Set (ℝ × M.carrier)))
    (fun x hx => (Set.notMem_empty x hx).elim) F.mem_Ioo hpc
    (fun x _ => loopVector_ne_zero x.1 (w x.2)) F.continuousOn_joining F.joining_ne_zero
    fun y hy => by rw [F.joining_zero y hy, ha]; exact loopVector_one _
  have hfin : (halves (∅ : Set (ℝ × M.carrier)) (P : Set (ℝ × M.carrier))).Finite :=
    (finite_empty.image _).union (P.finite_toSet.image _)
  refine ⟨hfin.toFinset,
    { lowerMap := F.lowerMap
      upperMap := F.upperMap
      joining := concatPath p F.joining
      continuous_lowerMap := F.continuous_lowerMap
      continuous_upperMap := F.continuous_upperMap
      mem_Ioo := fun x hx => hG x (hfin.mem_toFinset.1 hx)
      continuousOn_joining := by rw [hfin.coe_toFinset]; exact hGc
      lowerMap_ne_zero := F.lowerMap_ne_zero
      upperMap_ne_zero := F.upperMap_ne_zero
      joining_ne_zero := by rw [hfin.coe_toFinset]; exact hG0
      joining_zero := fun y _ => by simp [concatPath, hp, loopVector_zero, ha]
      joining_one := fun y hy => by norm_num [concatPath, F.joining_one y hy] },
    fun x hx => ?_, rfl, rfl, rfl⟩
  rcases hfin.mem_toFinset.1 hx with ⟨x', hx', -⟩ | ⟨x', hx', rfl⟩
  · exact hx'.elim
  · exact ⟨x', hx', rfl⟩

open Classical in
/-- **The shift by loops.**  Let the map on the incoming end be the pole and let `χ` turn `n`
times on the meridian circle carried back.  Then for every `m` there are data with the same maps
whose number is greater by `2 n m`. -/
theorem exists_joinData_loop (hD : D.IsRegular) (hlow : D.lower.IsPositive W.orientation)
    (hup : D.upper.IsPositive W.orientation)
    (hfootM : ∀ y, W.inEnd y ∈ D.lower.domain ∧ D.lower.base (W.inEnd y) = y ∧
      D.lower.time (W.inEnd y) = 0)
    (hfootN : ∀ y, W.outEnd y ∈ D.upper.domain ∧ D.upper.base (W.outEnd y) = y ∧
      D.upper.time (W.outEnd y) = 0)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier)
    (hrange : D.across '' D.coreᶜ = Fi.coreCircleᶜ)
    (hC : singularChainBoundary _ 2 C = Finsupp.single (ofPath (loopPath (annulusRim 1))) 1 -
      Finsupp.single (ofPath (loopPath (annulusRim 0))) 1)
    {P : Finset (ℝ × M.carrier)} {F : D.JoinData (P : Set (ℝ × M.carrier))}
    {hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)}
    (ha : F.lowerMap = fun _ => (1, 0)) {χ : M.carrier → Circle} (hχ : ContinuousOn χ D.coreᶜ)
    {n : ℤ} (hn : Winds (fun θ => (χ (meridianBack hrange a one_pos (Circle.exp θ)) : ℂ)) n)
    {Λ : ℚ}
    (h : HasTraceValue (circleLoop (meridianCircle Fi a 1))
      (circleLoop (meridianBack hrange a one_pos))
      (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
      (pairOfFields W.orientation g (gluedFields F hP)).spinC Λ) (m : ℤ) :
    ∃ (P' : Finset (ℝ × M.carrier)) (G : D.JoinData (P' : Set (ℝ × M.carrier)))
      (hP' : ∀ q ∈ P', q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)),
      G.lowerMap = F.lowerMap ∧ G.upperMap = F.upperMap ∧
      HasTraceValue (circleLoop (meridianCircle Fi a 1))
        (circleLoop (meridianBack hrange a one_pos))
        (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
        (pairOfFields W.orientation g (gluedFields G hP')).spinC (Λ + 2 * (n * m : ℤ)) := by
  -- a radius which misses all feet
  let E : Finset N.carrier := (P.filter fun x => x.2 ∉ D.core).image fun x => D.across x.2
  obtain ⟨ρ, hρ, -, hρE⟩ := Fi.exists_radius E fun z hz => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    exact hrange.subset ⟨x.2, (Finset.mem_filter.1 hx).2, rfl⟩
  have hfeet : ∀ x ∈ P, x.2 ∉ D.core →
      D.across x.2 ∉ Fi.h '' (univ ×ˢ closedBall (0 : ℂ) ρ) := fun x hx hy =>
    hρE _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hy⟩))
  set l := meridianBack hrange a hρ with hldef
  have hl : ∀ z, l z ∈ D.coreᶜ := meridianBack_notMem hrange a hρ
  have hacl : ∀ z, D.across (l z) = meridianPoint Fi a ρ z := fun z =>
    (backPoint_spec hrange (meridianCircle_notMem Fi a hρ z)).2
  have hav : ∀ z σ, (σ, l z) ∉ P := fun z σ hm => hfeet _ hm (hl z) (hacl z ▸
    ⟨(a, (ρ : ℂ) * z), ⟨mem_univ _, by simp [abs_of_pos hρ, Circle.norm_coe]⟩, rfl⟩)
  have hLc : Continuous fun z => D.transfer (l z) :=
    D.continuousOn_transfer.comp_continuous l.continuous hl
  have hLi : ∀ z, Injective (D.transfer (l z)) := fun z =>
    (ContinuousLinearMap.isUnit_iff_bijective.1 (D.isUnit_transfer (hl z))).1
  obtain ⟨d, hd, hdp⟩ := exists_hasPoleDegree_lift
    (f := fun w => F.upperMap (meridianPoint Fi a ρ w))
    (F.continuous_upperMap.comp (Fi.contMDiff_h.continuous.comp
      (f := fun w : ℂ => (a, (ρ : ℂ) * w)) (by fun_prop))).continuousOn
    fun w _ => F.upperMap_ne_zero _
  obtain ⟨ε, hε⟩ := exists_isTurn_loop_backForth hLc hLi
    (nF := fun τ z => D.transfer (l z) (F.joining τ (l z)))
    ((hLc.comp continuous_snd).continuousOn.clm_apply
      (F.continuousOn_joining.comp (f := fun x : ℝ × Circle => (x.1, l x.2))
        (Continuous.continuousOn (by fun_prop)) fun x hx => ⟨⟨hx.1, hl x.2⟩, hav _ _⟩))
    (fun τ hτ z e => F.joining_ne_zero (τ, l z) ⟨⟨hτ, hl z⟩, hav z τ⟩
      (hLi z (e.trans (map_zero _).symm)))
    (fun z => by rw [F.joining_zero _ (hl z), ha]) (d := fun z => d z)
    (hd.comp_continuous continuous_subtype_val fun z => by simp [Circle.norm_coe])
    fun z => by
      rw [F.joining_one _ (hl z), hacl]
      exact hdp _ (by simp [Circle.norm_coe])
  set j : ℤ := -((ε : ℤ) * m) with hj
  have hwc : ContinuousOn (fun y => χ y ^ j) D.coreᶜ :=
    (continuous_zpow j).comp_continuousOn hχ
  obtain ⟨P', G, hsub, hGl, hGu, hGj⟩ := exists_joinData_concat F ha hwc
  have hP' : ∀ x ∈ P', x.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint x) := fun x hx hy =>
    isInteriorPoint_phasePoint hD (G.mem_Ioo x hx) hy
  obtain ⟨ΛG, hΛG⟩ := exists_hasTraceValue hM hN (circleLoop (meridianCircle Fi a 1))
    (circleLoop (meridianBack hrange a one_pos))
    (singularChainPush 2 (D.band _ (meridianBack_notMem hrange a one_pos)) C)
    (pairOfFields W.orientation g (gluedFields G hP')).spinC
  refine ⟨P', G, hP', hGl, hGu, ?_⟩
  have hw := winds_zpow (winds_meridianBack hrange hχ hn hρ) j
  simp only [← Circle.coe_zpow, ← hldef] at hw
  have hk := (hε _ (hwc.comp_continuous l.continuous hl) _ hw).congr
    (n' := concatPath (fun τ z => D.transfer (l z) (F.joining (1 - τ) (l z)))
      fun τ z => D.transfer (l z) (G.joining τ (l z))) fun τ _ => funext fun z => by
    rw [hGj]
    simp only [concatPath]
    split_ifs <;> rfl
  have e := sub_eq_of_isTurn (F₀ := F) (F₁ := G) hD hlow hup hfootM hfootN hM hN hGl.symm hrange hC
    h hΛG hρ (fun x hx hy => hx.elim (fun hx => hfeet x hx hy) fun hx => by
      obtain ⟨x', hx', he⟩ := hsub x hx
      rw [← he] at hy ⊢
      exact hfeet x' hx' hy)
    hd hdp hd (fun v hv => by rw [hGu]; exact hdp v hv) hk
  have hu : (ε : ℤ) * (ε : ℤ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  rw [show (ε : ℤ) * (j * n) = -(n * m) by rw [hj]; linear_combination (-(n * m)) * hu] at e
  push_cast at e ⊢
  rwa [show Λ + 2 * ((n : ℚ) * m) = ΛG by linarith]

end TraceModel

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
