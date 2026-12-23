/-
The orientation of a disk with a small sphere of negative Chern number spliced in.
-/
import Canon.Lemmas.FloerApplications.Signs.Product.Borders
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.BorderAssoc
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SplicedOrientation
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SumBorder

/-!
# Spheres of negative Chern number and the orientation

When the first Chern number of a small sphere spliced into a disk is `-n`, the disk is a sphere sum
of the spliced disk.  A framing of the operator of the disk and a complex framing of that of the
sphere are together a framing of the operator of the spliced disk, and the framing that the sphere
sum makes of it gives the orientation of the disk.  Indeed it is the framing of the disk followed by
a complex framing over a constant sphere.  So a coherent system of orientations gives the spliced
disk the orientation of the disk, followed by the complex orientation of the sphere.

## Main results

* `HeegaardFloer.SphereSplicing.exists_isSphereSum_relSign_eq_one_of_neg`: the disk is a sphere sum
  of the spliced disk, with the spliced orientation.
* `HeegaardFloer.SphereSplicing.exists_sign_spliceBorder_of_neg`: coherent orientations of spliced
  disks.
-/

open scoped Manifold ContDiff Topology
open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs (carryBorder carryBorder_append)

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d : ℕ} [NeZero d] {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ φ' : WhitneyClass Tα Tβ x y}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {r r' : StripRep d X} {L : StripW d →L[ℝ] StripE d}
  {c : ℝ × ℝ} {ρ ε : ℝ} {b : StripBorder d} {e : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ)}

/-! ### Constant spheres -/

omit [NeZero d] in
/-- A section that vanishes off the strip is not changed by the passage to the same frame. -/
theorem reframe_self (hr : r.IsOver φ) {ξ : ℝ × ℝ → Fin d → ℂ} {q : ℝ × ℝ}
    (hq : q ∈ strip ∨ ξ q = 0) : r.reframe r 0 ξ q = ξ q := by
  rw [StripRep.reframe, show ((q.1, q.2 - 0) : ℝ × ℝ) = q by simp]
  rcases hq with hq | hq
  · exact DFunLike.congr_fun (hr.2.1 q hq).2 (ξ q)
  · rw [hq, map_zero, map_zero]

/-- A disk with a node is the disk with a constant sphere spliced in. -/
theorem IsNode.isSplice (hc : IsNode J r c ρ) (hr : r.IsOver φ) (hε : 0 < ε) :
    IsSplice J r r (.const _ (r.map c)) (fun z => ∏ k : Fin 0, (z - (Fin.elim0 k : ℂ))) c ρ 0 ε
      1 where
  sphere_eq _ _ := rfl
  map_near q hq := hc.map_eq q hq.le
  map_far _ _ _ := rfl
  contDiffOn := contDiffOn_const
  bijective _ _ := Function.bijective_id
  complexFrame q hq := hc.complexFrame q hq.le
  clutching q _ hq w := by
    have hs : q ∈ strip := ⟨Ioo_subset_Icc_self (hc.interior q hq.le).1, mem_univ _⟩
    refine Eq.trans ?_ (DFunLike.congr_fun (hr.2.1 q hs).2 w).symm
    funext i
    simp [firstScale_apply]
  operator_near η hη q hq := by
    have h := sphereOperator_comp_unzoom (c := c) (ε := ε) (z := zoom c ε q)
      (ξ := fun x => η (zoom c ε x)) ((hη.comp (contDiff_zoom c ε)).differentiable (by simp) _)
    simp only [zoom_unzoom c hε.ne', unzoom_zoom c hε.ne'] at h
    refine (hc.operator_eq _ hq).trans ?_
    rw [show sphereOperator η (zoom c ε q) = _ from h]
    exact (inv_smul_smul₀ hε.ne' _).symm
  operator_far ξ hξ q hq _ := by
    rw [show r.reframe r 0 ξ = ξ from funext fun q => reframe_self hr (or_iff_not_imp_left.2
      (hξ.1.1 q)), reframe_self hr (Or.inl hq)]

/-- **A complex framing over a constant sphere spliced in keeps the orientation.** -/
theorem exists_relSign_append_carryBorder (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hr : r.IsOver φ) (hL : (realisation d).Realises (r.operator J) L) (hL' : L.IsFredholm)
    (hc : IsNode J r c ρ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hbc : IsOff b c ρ)
    (he : e.IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
      (sphereSections d fun _ => 1) (sphereTargets d) (sphereForms d)) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      (b.append (carryBorder (carryIn c ρ ε 1) (carryOut c ε 1) e)).IsFraming (r.operator J)
        (stripSections d) (stripTargets d) (stripForms d) ∧
      relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d)
        (b.append (carryBorder (carryIn c ρ ε 1) (carryOut c ε 1) e)) b = 1 := by
  have hP : (fun z : ℂ => ∏ k : Fin 0, (z - (Fin.elim0 k : ℂ))) = fun _ => 1 :=
    funext fun z => Fin.prod_univ_zero _
  obtain ⟨ε₀, hε₀, H⟩ := exists_relSign_spliceBorder hJ hr hL hL' hc hb hbc
    (a := (Fin.elim0 : Fin 0 → ℂ)) (R := 0) (Function.injective_of_subsingleton _)
    (fun k => k.elim0) (hP.symm ▸ he)
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have hE (e : Border (ℂ → Fin d → ℂ) (ℂ → Fin d → ℂ)) : spliceBorder r r c ρ ε 1 b e =
      b.append (carryBorder (carryIn c ρ ε 1) (carryOut c ε 1) e) := by
    rw [spliceBorder_eq]
    refine congrArg (Border.append · _) ?_
    have h1 : (fun j => r.reframe r 0 (b.ψ j)) = b.ψ := funext fun j => funext fun q =>
      reframe_self hr (or_iff_not_imp_left.2 ((hb.1 j).1 q))
    have h2 : (fun u => b.Q (r.reframe r 0 u)) = b.Q := funext fun u => funext fun i => by
      obtain ⟨p, ℓ, hp, h⟩ := hb.2.1 i
      rw [show b.Q (r.reframe r 0 u) i = ℓ _ from congrFun h _, reframe_self hr (Or.inl hp)]
      exact (congrFun h u).symm
    rw [h1, h2]
    rfl
  obtain ⟨h1, h2⟩ := (H ε hε).2 hr (hc.isSplice hr hε.1)
  rw [hE, hE] at h2
  rw [hE] at h1
  obtain ⟨h3, h4⟩ := isFraming_append_of_eq_zero (U0 := sectionSubmodule d)
    (T0 := targetSubmodule d) hL.isLinearMap hb
    (e := carryBorder (carryIn c ρ ε 1) (carryOut c ε 1) (valueBorder (Fin.elim0 : Fin 0 → ℂ)))
    rfl rfl
  exact ⟨h1, (relSign_trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d) hL.isLinearMap h1
    h3 hb).symm.trans (congrArg₂ (· * ·) h2 h4)⟩

/-! ### Spheres of negative Chern number -/

variable {S : C(OnePoint ℂ, X)} {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {n : ℕ} {a : Fin n → ℂ}
  {R R₁ : ℝ}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The field of the sphere sum in the coordinates of the sphere. -/
theorem lowerField_unzoom (hε : 0 < ε) {z : ℂ} (hz : ε * ‖z‖ < ρ) (w : Fin d → ℂ) :
    lowerField r r' a c ρ ε N (unzoom c ε z) w =
      firstScale d (∏ k, (z - a k)) (Ring.inverse (N (unzoom c ε z)) w) := by
  rw [lowerField_of_lt ((distFrom_unzoom c hε z).trans_lt hz), zoom_unzoom c hε.ne']
  rfl

namespace IsSplice

variable (h : IsSplice J r r' S (fun z => (∏ k, (z - a k))⁻¹) c ρ R ε N)
include h

/-- The field of the sphere sum brings a map that vanishes in the disc back to the frame of the
disk. -/
theorem lowerField_reframe (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hc : IsNode J r c ρ)
    (haR : ∀ k, ‖a k‖ < R) (hε : 0 < ε) (hR : R * ε < ρ) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : ∀ q ∉ strip, f q = 0) (h0 : ∀ q, StripRep.distFrom c q ≤ ρ → f q = 0) :
    fieldMul (lowerField r r' a c ρ ε N) (r.reframe r' 0 f) = f := by
  funext q
  rw [fieldMul_apply]
  by_cases hfq : f q = 0
  · simp [StripRep.reframe, hfq]
  have hs : q ∈ strip := not_not.1 fun hs => hfq (hf q hs)
  have e1 (v) : r'.frame q (r'.coframe q v) = v := DFunLike.congr_fun (hr'.2.1 q hs).1 v
  have e2 (v) : r.coframe q (r.frame q v) = v := DFunLike.congr_fun (hr.2.1 q hs).2 v
  rw [h.lowerField_of_le hr hr' hc haR hε (hR.trans (not_le.1 fun hq => hfq (h0 q hq))).le]
  simp [StripRep.reframe, frameChange, e1, e2]

/-- The border that the sphere sum makes of the framing of the spliced disk: the framing of the
disk, followed by a complex framing over a constant sphere. -/
theorem exists_sphereSumBorder_eq (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hc : IsNode J r c ρ)
    (haR : ∀ k, ‖a k‖ < R) (hε : 0 < ε) (hR : R * ε < ρ) (hb : ∀ j, ∀ q ∉ strip, b.ψ j q = 0)
    (hbc : IsOff b c ρ) (he : ∀ i, ∃ z ∉ range a, ε * ‖z‖ < ρ ∧ ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ,
      ∀ ξ, e.Q ξ i = ℓ (ξ z)) :
    ∃ Q : (ℝ × ℝ → Fin d → ℂ) → Fin (spliceBorder r r' c ρ ε N b e).n → ℝ,
      (∀ ξ, Q (fieldMul (lowerField r r' a c ρ ε N) ξ) = (spliceBorder r r' c ρ ε N b e).Q ξ) ∧
      StripRep.sphereSumBorder (spliceBorder r r' c ρ ε N b e) (lowerField r r' a c ρ ε N) Q
          (fun k => unzoom c ε (a k)) (fun _ => ContinuousLinearMap.proj 0) =
        (b.append (carryBorder (carryIn c ρ ε 1) (carryOut c ε 1)
          (e.transport (fun f z => firstScale d (∏ k, (z - a k)) (f z))
            fun ξ z => firstScale d (∏ k, (z - a k))⁻¹ (ξ z)))).append
          (carryBorder (carryIn c ρ ε 1) (carryOut c ε 1) (valueBorder a)) := by
  set M := lowerField r r' a c ρ ε N with hM
  have hone (w z) : carryOut c ε (1 : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) w z =
      w (unzoom c ε z) := DFunLike.congr_fun (Ring.inverse_one ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) _
  -- the vectors
  have h1 (j) : (fun q => M q (r.reframe r' 0 (b.ψ j) q)) = b.ψ j :=
    h.lowerField_reframe hr hr' hc haR hε hR (hb j) (hbc.1 j)
  have h2 (f : ℂ → Fin d → ℂ) : (fun q => M q (carryIn c ρ ε N f q)) =
      carryIn c ρ ε 1 fun z => firstScale d (∏ k, (z - a k)) (f z) := funext fun q => by
    simp only [carryIn]
    split_ifs with hq
    · have h3 := lowerField_unzoom (r := r) (r' := r') (a := a) (c := c) (ρ := ρ) (N := N) hε
        (z := zoom c ε q) (by rwa [← distFrom_unzoom c hε, unzoom_zoom c hε.ne'])
        (N q (f (zoom c ε q)))
      have h4 : Ring.inverse (N q) (N q (f (zoom c ε q))) = f (zoom c ε q) :=
        DFunLike.congr_fun (Ring.inverse_mul_cancel _
          (ContinuousLinearMap.isUnit_iff_bijective.2 (h.bijective q hq))) _
      rw [unzoom_zoom c hε.ne', h4] at h3
      rw [map_smul, hM, h3]
      rfl
    · exact map_zero _
  -- the equations
  have h3 (ξ) : b.Q (fieldMul M ξ) = b.Q (r'.reframe r 0 ξ) := hbc.2 _ _ fun q hq => by
    rw [fieldMul_apply, hM, h.lowerField_of_le hr hr' hc haR hε (hR.trans hq).le]
    simp [StripRep.reframe, frameChange]
  have h4 (ξ) : e.Q (fun z => firstScale d (∏ k, (z - a k))⁻¹ (carryOut c ε 1 (fieldMul M ξ) z)) =
      e.Q (carryOut c ε N ξ) := funext fun i => by
    obtain ⟨z, hza, hz, ℓ, hℓ⟩ := he i
    have hP : ∏ k, (z - a k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ h =>
      hza ⟨k, (sub_eq_zero.1 h).symm⟩
    rw [hℓ, hℓ, hone, fieldMul_apply, hM, lowerField_unzoom hε hz, firstScale_inv_apply hP]
    rfl
  have h5 : (Border.ofComplex id 0 n Fin.elim0 (fun ξ k => ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin d => ℂ) 0 (ξ (unzoom c ε (a k)))) 0 : StripBorder d) =
      carryBorder (carryIn c ρ ε 1) (carryOut c ε 1) (valueBorder a) := by
    have h6 : (fun (ξ : ℝ × ℝ → Fin d → ℂ) k => ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin d => ℂ) 0 (ξ (unzoom c ε (a k)))) = fun ξ k => carryOut c ε 1 ξ (a k) 0 :=
      funext fun ξ => funext fun k => congrFun (hone ξ (a k)).symm 0
    have h7 : ∀ f g : Fin (0 * 2) → ℝ × ℝ → Fin d → ℂ, f = g := fun f g =>
      funext fun j => absurd j.2 (by simp)
    rw [h6]
    exact congrArg (fun f => (⟨0 * 2, n * 2, f, _, _⟩ : StripBorder d)) (h7 _ _)
  obtain ⟨m, n₁, ψ, q, K⟩ := b
  obtain ⟨m', n₂, χ, q', K'⟩ := e
  refine ⟨fun η => (Fin.append (q η) (q' fun z => firstScale d (∏ k, (z - a k))⁻¹
    (carryOut c ε 1 η z)) : Fin (n₁ + n₂) → ℝ), fun ξ =>
      congrArg₂ (Fin.append : (Fin n₁ → ℝ) → (Fin n₂ → ℝ) → Fin (n₁ + n₂) → ℝ) (h3 ξ) (h4 ξ),
    congrArg₂ Border.append (congrArg (fun f => (⟨m + m', n₁ + n₂, f, _, _⟩ : StripBorder d))
      (funext fun j => ?_)) h5⟩
  show (fun q => M q (Fin.append (fun j => r.reframe r' 0 (ψ j)) (fun j => carryIn c ρ ε N (χ j)) j
    q)) = Fin.append ψ (fun j => carryIn c ρ ε 1 fun z => firstScale d (∏ k, (z - a k)) (χ j z)) j
  induction j using Fin.addCases with
  | left j =>
    simp only [Fin.append_left]
    exact h1 j
  | right j =>
    simp only [Fin.append_right]
    exact h2 (χ j)

/-- The framing of the spliced disk: it is one, since the border that the sphere sum makes of it
frames the operator of the disk. -/
theorem isFraming_spliceBorder_of_neg (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hr : r.IsOver φ) (hr' : r'.IsOver φ') (hc : IsNode J r c ρ) (ha : Function.Injective a)
    (haR : ∀ k, ‖a k‖ < R) (hε : 0 < ε) (hR : R * ε < ρ) (hb : ∀ j, b.ψ j ∈ stripTargets d)
    (hbQ : ∀ i, (fun u => b.Q u i) ∈ stripForms d) (hbc : IsOff b c ρ)
    (he : ∀ i, ∃ z ∉ range a, ε * ‖z‖ < ρ ∧ ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, ∀ ξ, e.Q ξ i = ℓ (ξ z))
    (heψ : ∀ j, ContDiff ℝ ∞ (e.ψ j) ∧ ∀ z, R₁ < ‖z‖ → e.ψ j z = 0) (hR₁ : R₁ * ε < ρ)
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin (spliceBorder r r' c ρ ε N b e).n → ℝ}
    (hQ : ∀ ξ ∈ stripSections d, Q (fieldMul (lowerField r r' a c ρ ε N) ξ) =
      (spliceBorder r r' c ρ ε N b e).Q ξ)
    (hF : (StripRep.sphereSumBorder (spliceBorder r r' c ρ ε N b e) (lowerField r r' a c ρ ε N) Q
      (fun k => unzoom c ε (a k)) fun _ => ContinuousLinearMap.proj 0).IsFraming (r.operator J)
        (stripSections d) (stripTargets d) (stripForms d)) :
    (spliceBorder r r' c ρ ε N b e).IsFraming (r'.operator J) (stripSections d) (stripTargets d)
      (stripForms d) := by
  have hS := h.isSphereSum_lower hJ hr hr' hc ha haR hε hR
  have hp (k) : StripRep.distFrom c (unzoom c ε (a k)) < ρ := by
    rw [distFrom_unzoom c hε]
    nlinarith [haR k]
  refine isFraming_of_isFraming_sphereSumBorder (isZeroMap_of_isSphereSum hr' hr hS)
    (fun η hη g hg => h.exists_fieldMul_eq_lower hJ hr hr' hc ha haR hε hR hη hg)
    (fun ξ _ q hq => by simp [StripRep.operator, hq])
    (fun ξ hξ k => h.continuousAt_operator hc hε hξ.1.2.1 (hp k))
    (show ∀ j, Fin.append (fun j => r.reframe r' 0 (b.ψ j)) (fun j => carryIn c ρ ε N (e.ψ j)) j ∈
      stripTargets d from fun j => ?_) (show ∀ i, (fun u => Fin.append (b.Q (r'.reframe r 0 u))
        (e.Q (carryOut c ε N u)) i) ∈ stripForms d from fun i => ?_) hQ hF
  · induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      have hM : fieldMul (lowerField r r' a c ρ ε N) (r.reframe r' 0 (b.ψ j)) ∈ stripTargets d := by
        rw [h.lowerField_reframe hr hr' hc haR hε hR (hb j).1 (hbc.1 j)]
        exact hb j
      refine mem_stripTargets_of_fieldMul hr' hr hS (fun q hq => ?_) (fun k => ?_) hM
      · simp [StripRep.reframe, (hb j).1 q hq]
      · refine contDiffAt_const (c := (0 : Fin d → ℂ)).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds (hp k)]
          with q hq
        simp [StripRep.reframe, hbc.1 j q hq.le]
    | right j =>
      rw [Fin.append_right]
      exact carryIn_mem_stripTargets h hc hε (heψ j).1 hR₁ (heψ j).2
  · induction i using Fin.addCases with
    | left i =>
      obtain ⟨q, ℓ, hq, hQ⟩ := hbQ i
      refine ⟨q, ℓ.comp (frameChange r' r 0 q), hq, funext fun u => ?_⟩
      rw [Fin.append_left]
      refine (congrFun hQ _).trans ?_
      simp [StripRep.reframe, frameChange]
    | right i =>
      obtain ⟨z, -, hz, ℓ, hℓ⟩ := he i
      refine ⟨unzoom c ε z, ℓ.comp (Ring.inverse (N (unzoom c ε z))),
        ⟨Ioo_subset_Icc_self (hc.interior _ ((distFrom_unzoom c hε _).trans_lt hz).le).1,
          mem_univ _⟩, funext fun u => ?_⟩
      rw [Fin.append_right]
      exact hℓ _

end IsSplice

/-- **A disk is a sphere sum of the disk with a sphere of negative Chern number spliced in, with the
spliced orientation.**  Let a framing `b` of the operator of `r` not see the disc about `c`, and let
`e` be a complex framing of the operator of the sphere, of first Chern number `-n`, whose equations
are at points other than the `a k`.  Whenever `r'` is `r` with the sphere spliced in at a small
scale, `b` and `e` together frame its operator, `r` is a sphere sum of `r'`, and the framing that
the sphere sum makes of `b` and `e` gives the same orientation as `b`. -/
theorem exists_isSphereSum_relSign_eq_one_of_neg (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hr : r.IsOver φ) (hL : (realisation d).Realises (r.operator J) L) (hL' : L.IsFredholm)
    (hc : IsNode J r c ρ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hbc : IsOff b c ρ) (ha : Function.Injective a) (haR : ∀ k, ‖a k‖ < R)
    (he : e.IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
      (sphereSections d fun z => (∏ k, (z - a k))⁻¹) (sphereTargets d)
      {q | ∃ z ∉ range a, ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, q = fun ξ => ℓ (ξ z)}) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ {φ' : WhitneyClass Tα Tβ x y} {r' : StripRep d X}
      {S : C(OnePoint ℂ, X)} {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, r'.IsOver φ' →
      IsSplice J r r' S (fun z => (∏ k, (z - a k))⁻¹) c ρ R ε N →
      (spliceBorder r r' c ρ ε N b e).IsFraming (r'.operator J) (stripSections d)
          (stripTargets d) (stripForms d) ∧
        ∃ (M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : Fin n → ℝ × ℝ)
          (v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ)
          (Q : (ℝ × ℝ → Fin d → ℂ) → Fin (spliceBorder r r' c ρ ε N b e).n → ℝ),
          r'.IsSphereSum J r M p v ∧
          (∀ ξ ∈ stripSections d,
            Q (fun q => M q (ξ q)) = (spliceBorder r r' c ρ ε N b e).Q ξ) ∧
          relSign (r.operator J) (stripSections d) (stripTargets d) (stripForms d)
            (StripRep.sphereSumBorder (spliceBorder r r' c ρ ε N b e) M Q p v) b = 1 := by
  obtain ⟨ε₀, hε₀, H⟩ := exists_relSign_append_carryBorder hJ hr hL hL' hc hb hbc
    (isComplexFraming_append_valueBorder ha he)
  obtain ⟨heψ, heQ⟩ : (∀ j, e.ψ j ∈ sphereTargets d) ∧ ∀ i, (fun u => e.Q u i) ∈
      {q | ∃ z ∉ range a, ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, q = fun ξ => ℓ (ξ z)} := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := he
    exact ⟨h.1, h.2.1⟩
  -- a disc with the supports and the points
  choose z hza ℓ hz using heQ
  choose t ht using fun j => (heψ j).2.isCompact.isBounded.exists_norm_le
  obtain ⟨R₁, hR₁⟩ := Finite.exists_le fun i => ‖z i‖
  obtain ⟨R₂, hR₂⟩ := Finite.exists_le t
  have hlim (R : ℝ) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), R * ε < ρ :=
    eventually_nhdsWithin_of_eventually_nhds ((continuous_const_mul R).continuousAt.eventually
      (gt_mem_nhds (by simpa using hc.pos)))
  obtain ⟨ε₁, hε₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hε₀)).and
      ((hlim R).and ((hlim R₁).and (hlim R₂))))
  refine ⟨ε₁, hε₁, fun ε hε φ' r' S N hr' h => ?_⟩
  obtain ⟨hεε, hR, hε₁, hε₂⟩ := hsub hε
  have he' (i) : ∃ z ∉ range a, ε * ‖z‖ < ρ ∧ ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, ∀ ξ, e.Q ξ i = ℓ (ξ z) :=
    ⟨z i, hza i, ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (hR₁ i) hε.1.le)).trans_lt
      hε₁, ℓ i, congrFun (hz i)⟩
  obtain ⟨Q, hQ, hB⟩ := h.exists_sphereSumBorder_eq hr hr' hc haR hε.1 hR (fun j => (hb.1 j).1) hbc
    he'
  obtain ⟨h1, h2⟩ := H ε ⟨hε.1, hεε⟩
  rw [carryBorder_append] at h1 h2
  obtain ⟨h3, h4⟩ := relSign_append_assoc (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    hL.isLinearMap h1
  rw [← hB] at h3 h4
  exact ⟨h.isFraming_spliceBorder_of_neg hJ hr hr' hc ha haR hε.1 hR hb.1 hb.2.1 hbc he'
    (fun j => ⟨(heψ j).1, fun z hz => image_eq_zero_of_notMem_tsupport fun hmem =>
      hz.not_ge ((ht j z hmem).trans (hR₂ j))⟩) hε₂ (fun ξ _ => hQ ξ) h3,
    _, _, _, Q, h.isSphereSum_lower hJ hr hr' hc ha haR hε.1 hR, fun ξ _ => hQ ξ,
    (relSign_trans (U0 := sectionSubmodule d) (T0 := targetSubmodule d) hL.isLinearMap h3 h1
      hb).symm.trans (congrArg₂ (· * ·) h4 h2)⟩

/-- **Coherent orientations of spliced disks.**  A coherent system of orientations gives the disk
with a sphere of negative Chern number spliced in the orientation of the disk, followed by the
complex orientation of the sphere. -/
theorem exists_sign_spliceBorder_of_neg {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
    {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y} (o : CoherentOrientation 𝒥 Tα Tβ)
    (hJ𝒥 : J ∈ 𝒥) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ)
    (hL : (realisation d).Realises (r.operator J) L) (hL' : L.IsFredholm) (hc : IsNode J r c ρ)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hbc : IsOff b c ρ) (ha : Function.Injective a) (haR : ∀ k, ‖a k‖ < R)
    (he : e.IsComplexFraming sphereOperator (Complex.I • ·) (Complex.I • ·)
      (sphereSections d fun z => (∏ k, (z - a k))⁻¹) (sphereTargets d)
      {q | ∃ z ∉ range a, ∃ ℓ : (Fin d → ℂ) →L[ℝ] ℝ, q = fun ξ => ℓ (ξ z)}) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, ∀ {φ' : WhitneyClass Tα Tβ (x : X) y} {r' : StripRep d X}
      {S : C(OnePoint ℂ, X)} {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, r'.IsOver φ' →
      IsSplice J r r' S (fun z => (∏ k, (z - a k))⁻¹) c ρ R ε N →
      (spliceBorder r r' c ρ ε N b e).IsFraming (r'.operator J) (stripSections d)
          (stripTargets d) (stripForms d) ∧
        o.sign φ' J r' (spliceBorder r r' c ρ ε N b e) = o.sign φ J r b := by
  obtain ⟨ε₀, hε₀, H⟩ := exists_isSphereSum_relSign_eq_one_of_neg hJ hr hL hL' hc hb hbc ha haR he
  refine ⟨ε₀, hε₀, fun ε hε φ' r' S N hr' h => ?_⟩
  obtain ⟨hF, M, p, v, Q, hS, hQ, h1⟩ := H ε hε hr' h
  have h2 := isFraming_of_relSign_ne_zero (h1.trans_ne one_ne_zero)
  have h3 := o.sign_mul_relSign φ J r _ _ hJ𝒥 hr h2.1 h2.2.1
  have h4 := o.sign_sphereSum φ' φ J r' r (spliceBorder r r' c ρ ε N b e) n M p v Q hJ𝒥 hr' hr hS hQ
    hF h2.1
  rw [h1, mul_one] at h3
  exact ⟨hF, h4.symm.trans h3.symm⟩

end HeegaardFloer.SphereSplicing
