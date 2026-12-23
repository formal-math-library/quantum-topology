/-
The pairing with the first Chern class does not depend on the frame, the field and the dual map.
-/
import Canon.HeegaardFloer.SpinAdmissible
import Canon.Lemmas.Manifold.PeriodExact
import Canon.Lemmas.Manifold.PeriodLift
import Canon.Lemmas.Manifold.PeriodSum
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.HalfChernIndependence
import Canon.Lemmas.SeibergWitten.HalfChernPairing
import Mathlib.Topology.Homotopy.Lifting
import Canon.Lemmas.SeibergWitten.DirectionFrame

/-!
# Uniqueness of the pairing with the first Chern class

The degree of `(θ, n)` does not change when `θ` is multiplied by `exp (2 π i g)` for a real
function `g`, and by the independence of the half Chern form it does not depend on the positive
frame and on the field in its class.

* `SeibergWitten.degree_eq_of_lift`: two maps to the circle differing by such a factor.
* `HeegaardFloer.HasChernPairing.eq_of_lift`: the value of the pairing is unique as soon as two
  maps dual to the domain differ by such a factor.
* `HeegaardFloer.HasChernPairing.eq_zero_of_lift`: the value is zero when every map to the
  circle lifts, as for a manifold with `H¹ = 0`.
* `HeegaardFloer.HasChernPairing.eq_zero_of_simplyConnected`: so it is zero on the sphere.
* `HeegaardFloer.HasChernPairing.eq_of_noCircles`: the value is unique for a splitting without
  circles into two closed pieces.
-/

open scoped Manifold ContDiff Topology Real
open Set Manifold Module MeasureTheory

noncomputable section

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The degree with `exp (2 π i g)` is zero. -/
theorem degree_exp_eq_zero (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g)
    (hexp : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => Complex.exp (2 * π * g x * Complex.I))
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0) :
    IsTuraevClass.degree o he (fun x => Complex.exp (2 * π * g x * Complex.I)) u = 0 := by
  borelize M
  have h1 : ∀ x, ‖Complex.exp (2 * π * g x * Complex.I)‖ = 1 := fun x => by
    have : (2 * π * g x * Complex.I : ℂ) = ((2 * π * g x : ℝ) : ℂ) * Complex.I := by
      push_cast; exact rfl
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, e 0 x⟩ : TangentBundle I M)) := contMDiff_totalSpace_of_isLocalFrameOn he 0
  have hv0 : ∀ x, e 0 x ≠ 0 := fun x => by
    simpa using (he.toBasisAt (mem_univ x)).ne_zero 0
  refine (integral_wedgeOne_halfChernForm_eq_of_frameCurl o he ho hexp h1 hu hu0 hv hv0
    (U := ∅) (V := univ) isOpen_empty isOpen_univ (by simp) (f := g) (fun x _ => hg x)
    (fun l x _ => angularForm_exp_apply I ((hg x).mdifferentiableAt (by simp)) _)
    (μ := fun _ _ => 0) (fun l x hx => hx.elim) (fun k x hx => hx.elim)).trans ?_
  exact integral_wedgeOne_halfChernForm_of_direction_const o he _ (e 0) (Pi.single 0 1)
    fun y => congrFun (direction_frame_eq he 0) y

/-- Two maps to the circle differing by a factor `exp (2 π i g)` give the same degree. -/
theorem degree_eq_of_lift (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {θ θ' : M → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ' : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ')
    (hθ'1 : ∀ x, ‖θ' x‖ = 1) {g : M → ℝ} (hg : Continuous g)
    (h : ∀ x, θ x = θ' x * Complex.exp (2 * π * g x * Complex.I))
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0) :
    IsTuraevClass.degree o he θ u = IsTuraevClass.degree o he θ' u := by
  borelize M
  have hne : ∀ x, θ' x ≠ 0 := fun x h0 => by simpa [h0] using hθ'1 x
  have hE : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => Complex.exp (2 * π * g x * Complex.I) := by
    have : (fun x => Complex.exp (2 * π * g x * Complex.I)) =
        fun x => starRingEnd ℂ (θ' x) * θ x := by
      funext x
      rw [h x, ← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        hθ'1 x]
      simp
    rw [this]
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).comp_contMDiff
      ((Complex.conjCLE.contDiff.comp_contMDiff hθ').prodMk_space hθ)
  have hgs : ContMDiff I 𝓘(ℝ, ℝ) ∞ g := contMDiff_of_contMDiff_exp I hg hE
  have hzero := degree_exp_eq_zero o he ho hgs hE hu hu0
  unfold IsTuraevClass.degree at hzero ⊢
  rw [integral_wedgeOne_angularForm_halfChernForm o he ho hE he u hu hu0] at hzero
  rw [integral_wedgeOne_angularForm_halfChernForm o he ho hθ he u hu hu0,
    integral_wedgeOne_angularForm_halfChernForm o he ho hθ' he u hu hu0]
  have hn := contMDiff_direction he u hu hu0
  have hint : ∀ {F : M → ℂ}, ContMDiff I 𝓘(ℝ, ℂ) ∞ F →
      Integrable (fun x => ∑ k : Fin 3, angularForm I F x (fun _ => e k x)
        * areaComponent e (direction he u) (k + 1) (k + 2) x) (frameVolume e) := by
    intro F hF
    have := isLocallyFiniteMeasure_frameVolume he
    exact (continuous_finsetSum _ fun k _ => (contMDiff_angularForm_frame he hF k).continuous.mul
      (contMDiff_areaComponent he hn _ _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : ∀ x, angularForm I θ x = angularForm I θ' x +
      angularForm I (fun y => Complex.exp (2 * π * g y * Complex.I)) x := fun x => by
    rw [show θ = fun y => θ' y * Complex.exp (2 * π * g y * Complex.I) from funext h]
    refine angularForm_mul I ((hθ' x).mdifferentiableAt (by simp))
      ((hE x).mdifferentiableAt (by simp)) (hθ'1 x) ?_
    have : (2 * π * g x * Complex.I : ℂ) = ((2 * π * g x : ℝ) : ℂ) * Complex.I := by
      push_cast; exact rfl
    rw [this, Complex.norm_exp_ofReal_mul_I]
  simp only [hsplit, ContinuousAlternatingMap.add_apply, add_mul, Finset.sum_add_distrib]
  rw [integral_add (hint hθ') (hint hE), mul_add, hzero, add_zero]

end SeibergWitten

namespace HeegaardFloer

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
  {φ : M → ℤ} {s : Manifold.VectorFieldClass (𝓡 3) M} {k k' : ℤ}

/-- The value of the pairing is unique when any two maps dual to the domain differ by a factor
`exp (2 π i f)`: it depends neither on the frame nor on the field of the class. -/
theorem HasChernPairing.eq_of_lift (h : HasChernPairing o H₁ H₂ α β φ s k)
    (h' : HasChernPairing o H₁ H₂ α β φ s k')
    (hlift : ∀ θ θ' : M → ℂ, Continuous θ → Continuous θ' → (∀ x, ‖θ x‖ = 1) →
      (∀ x, ‖θ' x‖ = 1) → HasChernPairing.IsDual H₁ H₂ α β φ θ →
      HasChernPairing.IsDual H₁ H₂ α β φ θ' →
      ∃ f : M → ℝ, Continuous f ∧ ∀ x, θ x = θ' x * Complex.exp (2 * π * f x * Complex.I)) :
    k = k' := by
  obtain ⟨e, he, u, hu, θ, ho, rfl, hus, hθ, hθ1, hd, hk⟩ := h
  obtain ⟨e', he', u', hu', θ', ho', hs', hus', hθ', hθ'1, hd', hk'⟩ := h'
  have : LocallyConnectedSpace M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  borelize M
  obtain ⟨f, hf, hfθ⟩ := hlift θ θ' hθ.continuous hθ'.continuous hθ1 hθ'1 hd hd'
  have e1 := SeibergWitten.degree_eq_of_lift o he ho hθ hθ' hθ'1 hf hfθ hus hu.2.1
  have e2 : SeibergWitten.IsTuraevClass.degree o he θ' u =
      SeibergWitten.IsTuraevClass.degree o he' θ' u' :=
    (SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_homologous o he ho hθ' hθ'1 hus hu.2.1
      hus' hu'.2.1 (Quotient.exact hs'.symm)).trans
      (SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_frames o he ho he' ho' hθ' hθ'1 hus'
        hu'.2.1)
  have : (k : ℝ) = k' := by rw [hk, hk', e1, e2]
  exact_mod_cast this

/-- The pairing is zero when every map to the circle has a real lift, as for `H¹(M) = 0`: then
every class has torsion first Chern class. -/
theorem HasChernPairing.eq_zero_of_lift (h : HasChernPairing o H₁ H₂ α β φ s k)
    (hlift : ∀ θ : M → ℂ, Continuous θ → (∀ x, ‖θ x‖ = 1) →
      ∃ f : M → ℝ, Continuous f ∧ ∀ x, θ x = Complex.exp (2 * π * f x * Complex.I)) :
    k = 0 := by
  obtain ⟨e, he, u, hu, θ, ho, -, hus, hθ, hθ1, -, hk⟩ := h
  borelize M
  obtain ⟨f, hf, hfθ⟩ := hlift θ hθ.continuous hθ1
  obtain rfl : θ = fun x => Complex.exp (2 * π * f x * Complex.I) := funext hfθ
  rw [SeibergWitten.degree_exp_eq_zero o he ho (contMDiff_of_contMDiff_exp (𝓡 3) hf hθ) hθ hus
    hu.2.1, mul_zero] at hk
  exact_mod_cast hk

/-- On a simply connected manifold, as the three-sphere, every pairing is zero, for diagrams of
every genus. -/
theorem HasChernPairing.eq_zero_of_simplyConnected [SimplyConnectedSpace M]
    (h : HasChernPairing o H₁ H₂ α β φ s k) : k = 0 := by
  refine h.eq_zero_of_lift fun θ hθ hθ1 => ?_
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  let c : C(M, Circle) := ⟨fun p => ⟨θ p, mem_sphere_zero_iff_norm.2 (hθ1 p)⟩, hθ.subtype_mk _⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts c x₀
    (Complex.arg (c x₀)) (Circle.exp_arg _)
  refine ⟨fun p => L p / (2 * π), L.continuous.div_const _, fun p => ?_⟩
  have h1 : (Circle.exp (L p) : ℂ) = θ p := congrArg (fun u : Circle => (u : ℂ)) (congrFun hL p)
  rw [← h1, Circle.coe_exp]
  congr 1
  have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  push_cast
  field_simp

/-- The pairing is unique for two closed pieces covering the manifold without circles: the real
lifts of two dual maps on the pieces differ by the restrictions of one function. -/
theorem HasChernPairing.eq_of_noCircles {α β : Fin 0 → Circle → M}
    (h : HasChernPairing o H₁ H₂ α β φ s k) (h' : HasChernPairing o H₁ H₂ α β φ s k')
    (h₁ : IsClosed H₁) (h₂ : IsClosed H₂) (hcover : H₁ ∪ H₂ = univ) : k = k' := by
  refine h.eq_of_lift h' ?_
  rintro θ θ' - - - - ⟨F₁, F₂, f₁, f₂, -, -, hc₁, hc₂, e₁, e₂, ej⟩
    ⟨F₁', F₂', f₁', f₂', -, -, hc₁', hc₂', e₁', e₂', ej'⟩
  simp only [iUnion_of_empty, sdiff_empty] at hc₁ hc₂ e₁ e₂ hc₁' hc₂' e₁' e₂'
  have hagree : ∀ y ∈ H₁ ∩ H₂, f₁ y - f₁' y = f₂ y - f₂' y := fun y hy => by
    have hy' : y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β) := by
      simpa [Manifold3.circleSet] using hy
    linarith [ej y hy', ej' y hy']
  classical
  refine ⟨fun y => if y ∈ H₁ then f₁ y - f₁' y else f₂ y - f₂' y, ?_, fun y => ?_⟩
  · refine continuousOn_univ.1 (hcover ▸ ?_)
    refine ContinuousOn.union_of_isClosed ((hc₁.sub hc₁').congr fun y hy => if_pos hy)
      ((hc₂.sub hc₂').congr fun y hy => ?_) h₁ h₂
    by_cases hy1 : y ∈ H₁
    · simpa only [if_pos hy1, Pi.sub_apply] using hagree y ⟨hy1, hy⟩
    · exact if_neg hy1
  · have key : ∀ a b : ℝ, ((Circle.exp (2 * π * a) : Circle) : ℂ) =
        Circle.exp (2 * π * b) *
          Complex.exp (2 * π * ((a - b : ℝ) : ℂ) * Complex.I) := fun a b => by
      rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    by_cases hy : y ∈ H₁
    · simp only [if_pos hy, e₁ y hy, e₁' y hy]
      exact key _ _
    · have hy2 : y ∈ H₂ := (hcover.symm ▸ mem_univ y : y ∈ H₁ ∪ H₂).resolve_left hy
      simp only [if_neg hy, e₂ y hy2, e₂' y hy2]
      exact key _ _

end HeegaardFloer
