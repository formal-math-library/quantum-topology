/-
The simple closed curves of the torus and the functions that cut them out.
-/
import Canon.Lemmas.Links3.Surface.TorusCurveClass
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs
import Canon.Lemmas.MarkedSurface.DiskTangle.Outermost
import Canon.Lemmas.MarkedSurface.StateSum.TransverseParts
import Canon.Lemmas.MarkedSurface.TorusLoop.Classify
import Canon.Lemmas.MarkedSurface.TorusLoop.Generic
import Canon.Lemmas.FurtherNotions.TorusBracket.Straight
import Canon.Lemmas.FurtherNotions.TorusBracket.Surgery
import Canon.Lemmas.Surface.EvenParity
import Canon.Lemmas.Surface.TorusSeparation
import Canon.Lemmas.Topology.TorusExponential

/-!
# Simple closed curves of the torus

* `FurtherNotions.TorusBracket.exists_isEmbedding`: a simple closed curve is the image of an embedding
  of the circle of the same class.
* `FurtherNotions.TorusBracket.exists_isotopy`: a simple closed curve of a class `(p, q) ≠ 0` is
  isotopic to the straight curve `ζ ↦ (ζ ^ p, ζ ^ q)`, and `p`, `q` are coprime.
* `FurtherNotions.TorusBracket.exists_isDisk`: a simple closed curve of class zero bounds a disc.
* `FurtherNotions.TorusBracket.exists_cutsOut`: a simple closed curve is cut out by a map of the torus
  to the circle, homotopic to `(z, w) ↦ z ^ q * w ^ (-p)` if `(p, q)` is its class.
-/

open Set Topology MarkedSurface FurtherNotions.LoopClass
open scoped Real

namespace FurtherNotions.TorusBracket

/-- A closed curve in the unit circle that runs `w` times around has a continuous angle. -/
theorem exists_angle {c : ℝ → Circle} {T : ℝ} {w : ℤ} (h : HasWinding (fun u => (c u : ℂ)) T w) :
    ∃ F : C(ℝ, ℝ), (∀ u, Circle.exp (F u) = c u) ∧ ∀ u, F (u + T) = F u + w * (2 * π) := by
  obtain ⟨F, hF, hFc, hFT⟩ := h
  refine ⟨⟨fun u => (F u).im, by fun_prop⟩, fun u => ?_, fun u => ?_⟩
  · have h1 : ‖Complex.exp (F u)‖ = 1 := by rw [hFc]; exact Circle.norm_coe _
    rw [Complex.norm_exp, Real.exp_eq_one_iff] at h1
    refine Circle.ext ((Circle.coe_exp _).trans (Eq.trans ?_ (hFc u)))
    congr 1
    exact Complex.ext (by simp [h1]) (by simp)
  · simp [hFT]

/-- A closed curve on the torus is a map of the circle with the same class. -/
theorem exists_circleMap {c : ℝ → Circle × Circle} {T : ℝ} {v : ℤ × ℤ} (hT : 0 < T)
    (hc : Continuous c) (hp : Function.Periodic c T) (hv : HasClass c T v) :
    ∃ γ : C(Circle, Circle × Circle), (∀ u, γ (Circle.exp (2 * π / T * u)) = c u) ∧
      Torus.loopClass γ = ![v.1, v.2] := by
  have hpi := Real.pi_pos
  have hu : ∀ u : ℝ, T / (2 * π) * (2 * π / T * u) = u := fun u => by field_simp
  have hp' : Function.Periodic (fun θ : ℝ => c (T / (2 * π) * θ)) (2 * π) := fun θ => by
    dsimp only
    rw [mul_add, div_mul_cancel₀ _ (by positivity), hp]
  obtain ⟨γ, hγ⟩ := exists_loop_of_periodic (hc.comp (by fun_prop)) hp'
  refine ⟨γ, fun u => by rw [hγ, Function.comp_apply, hu], ?_⟩
  have key : ∀ {f : C(Circle, Circle)} {b : ℝ → Circle} {w : ℤ},
      (∀ θ, f (Circle.exp θ) = b (T / (2 * π) * θ)) → HasWinding (fun u => (b u : ℂ)) T w →
      Circle.degree f = w := fun {f b w} hf hw => by
    obtain ⟨F, hF, hFT⟩ := exists_angle hw
    refine Circle.degree_eq_of_lift (F := fun θ => F (T / (2 * π) * θ)) (t := 0) (by fun_prop)
      (fun θ => by rw [hF, hf]) ?_
    rw [mul_add, div_mul_cancel₀ _ (by positivity), hFT]
  ext i
  fin_cases i
  exacts [key (b := fun u => (c u).1) (fun θ => congrArg Prod.fst (hγ θ)) hv.1,
    key (b := fun u => (c u).2) (fun θ => congrArg Prod.snd (hγ θ)) hv.2]

/-- A closed curve of the torus without double points is an embedded circle with the same class. -/
theorem exists_isEmbedding {α : ℝ → Circle × Circle} {T : ℝ} {a : ℤ × ℤ} (hT : 0 < T)
    (hc : Continuous α) (hp : Function.Periodic α T) (ha : HasClass α T a)
    (hi : ∀ u u', α u = α u' → Congruent T u u') : ∃ γ : C(Circle, Circle × Circle),
      IsEmbedding γ ∧ range γ = range α ∧ Torus.loopClass γ = ![a.1, a.2] := by
  have hpi := Real.pi_pos
  obtain ⟨γ, hγ, hcl⟩ := exists_circleMap hT hc hp ha
  have hsurj : ∀ ζ : Circle, ∃ u : ℝ, Circle.exp (2 * π / T * u) = ζ := fun ζ => by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    exact ⟨T / (2 * π) * θ, by congr 1; field_simp⟩
  refine ⟨γ, (γ.continuous.isClosedEmbedding fun ζ ξ h => ?_).isEmbedding, ?_, hcl⟩
  · obtain ⟨u, rfl⟩ := hsurj ζ
    obtain ⟨t, rfl⟩ := hsurj ξ
    rw [hγ, hγ] at h
    obtain ⟨n, rfl⟩ := hi u t h
    rw [Circle.exp_eq_exp]
    exact ⟨n, by field_simp⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨ζ, rfl⟩
      obtain ⟨u, rfl⟩ := hsurj ζ
      exact ⟨u, (hγ u).symm⟩
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, hγ u⟩

/-- A simple closed curve of class `a` is isotopic to no straight curves but those of the classes
`a` and `-a`. -/
theorem eq_or_eq_neg_of_isotopy {γ : C(Circle, Circle × Circle)} (hγ : Function.Injective γ)
    {a v : ℤ × ℤ} (ha : Torus.loopClass γ = ![a.1, a.2]) (hv : IsCoprime v.1 v.2)
    {h : unitInterval → Circle × Circle ≃ₜ Circle × Circle}
    (hc : Continuous fun p : unitInterval × (Circle × Circle) => h p.1 p.2)
    (h0 : h 0 = Homeomorph.refl _)
    (h1 : h 1 '' range γ = range fun ζ : Circle => (ζ ^ v.1, ζ ^ v.2)) : v = a ∨ v = -a := by
  have hcases := Torus.loopClass_eq_or_eq_neg_of_range_eq
    (c := ((h 1 : _ ≃ₜ _) : C(Circle × Circle, Circle × Circle)).comp γ)
    (c' := Torus.powerLoop v.1 v.2) ((h 1).injective.comp hγ)
    (Torus.isEmbedding_slopeMap hv).injective ((range_comp (h 1) γ).trans h1)
  have ha' : Torus.loopClass (((h 1 : _ ≃ₜ _) : C(Circle × Circle, Circle × Circle)).comp γ) =
      ![a.1, a.2] := by
    rw [← ha]
    ext i
    fin_cases i
    exacts [(Surface.degree_comp_eq_of_isotopy ContinuousMap.fst γ h hc h0).symm,
      (Surface.degree_comp_eq_of_isotopy ContinuousMap.snd γ h hc h0).symm]
  rw [ha', Torus.loopClass_powerLoop] at hcases
  exact hcases.imp (fun h => Prod.ext (congrFun h 0) (congrFun h 1))
    fun h => Prod.ext (congrFun h 0) (congrFun h 1)

/-- A simple closed curve of class `a ≠ 0` is isotopic to the straight curve of this class, whose
coordinates are coprime. -/
theorem exists_isotopy {γ : C(Circle, Circle × Circle)} (hγ : IsEmbedding γ) {a : ℤ × ℤ}
    (ha : Torus.loopClass γ = ![a.1, a.2]) (h0 : a ≠ 0) : IsCoprime a.1 a.2 ∧
      ∃ h : unitInterval → Circle × Circle ≃ₜ Circle × Circle,
        Continuous (fun p : unitInterval × (Circle × Circle) => h p.1 p.2) ∧
          h 0 = Homeomorph.refl _ ∧
          h 1 '' range γ = range fun ζ : Circle => (ζ ^ a.1, ζ ^ a.2) := by
  obtain ⟨p, q, hpq, he⟩ := Published3.exists_torusClass (C := range γ) ⟨⟨γ, hγ, rfl⟩, fun hb => by
    have h1 := (Surface.boundsDisk_range_torus_iff_loopClass_eq_zero hγ).1 hb
    rw [ha] at h1
    exact h0 (Prod.ext (congrFun h1 0) (congrFun h1 1)),
    Surface.not_isPeripheralLoop_of_compactSpace _⟩
  obtain ⟨h, hhc, hh0, -, hh1⟩ := Surface.CurveClass.mk_eq_mk_iff.1 he
  rcases eq_or_eq_neg_of_isotopy (v := (p, q)) hγ.injective ha hpq hhc hh0 hh1 with rfl | hv
  · exact ⟨hpq, h, hhc, hh0, hh1⟩
  · obtain rfl : a = -(p, q) := by rw [hv, neg_neg]
    exact ⟨hpq.neg_neg, h, hhc, hh0, hh1.trans (range_zpow_neg (p, q)).symm⟩

/-- A simple closed curve of the torus of class zero bounds a disc with open interior. -/
theorem exists_isDisk {γ : C(Circle, Circle × Circle)} (hγ : IsEmbedding γ)
    (ha : Torus.loopClass γ = 0) : ∃ B, IsDisk B (range γ) ∧ IsOpen (B \ range γ) := by
  obtain ⟨f, hf, hfr⟩ := (Surface.boundsDisk_range_torus_iff_loopClass_eq_zero hγ).2 ha
  refine ⟨range f, ⟨f, hf, rfl, hfr⟩, ?_⟩
  convert! Surface.isOpen_image_ball_torus hf.continuous hf.injective
  rw [← hfr]
  ext x
  constructor
  · rintro ⟨⟨z, rfl⟩, hz⟩
    exact ⟨z, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => hz ⟨z, h, rfl⟩, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨mem_range_self z, ?_⟩
    rintro ⟨w, hw, hwz⟩
    rw [hf.injective hwz] at hw
    exact (ne_of_lt hz) hw

/-- The function `f` *cuts out* the subset `A` of the torus: it has the value `1` at the points of
`A` only, and near these points its imaginary part takes both signs. -/
def CutsOut (f : C(Circle × Circle, Circle)) (A : Set (Circle × Circle)) : Prop :=
  (∀ x, x ∈ A ↔ f x = 1) ∧
    ∀ x ∈ A, (∃ᶠ y in 𝓝 x, 0 < (f y : ℂ).im) ∧ ∃ᶠ y in 𝓝 x, (f y : ℂ).im < 0

/-- A straight curve of the torus is cut out by a monomial. -/
theorem cutsOut_straight {a : ℤ × ℤ} (ha : IsCoprime a.1 a.2) :
    CutsOut ⟨fun x => x.1 ^ a.2 * x.2 ^ (-a.1), by fun_prop⟩
      (range fun ζ : Circle => (ζ ^ a.1, ζ ^ a.2)) := by
  have hone : ∀ x : Circle × Circle, (x ∈ range fun ζ : Circle => (ζ ^ a.1, ζ ^ a.2)) ↔
      x.1 ^ a.2 * x.2 ^ (-a.1) = 1 := fun x => by
    rw [zpow_neg, mul_inv_eq_one]
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨ζ, rfl⟩
      simp only [← zpow_mul, mul_comm]
    · obtain ⟨s, t, hst⟩ := ha
      refine ⟨x.1 ^ s * x.2 ^ t, Prod.ext ?_ ?_⟩
      · dsimp only
        rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm t, zpow_mul x.2, ← h, ← zpow_mul, ← zpow_add,
          mul_comm a.2, hst, zpow_one]
      · dsimp only
        rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm s, zpow_mul x.1, h, ← zpow_mul, ← zpow_add,
          mul_comm a.1, hst, zpow_one]
  refine ⟨hone, fun x hx => ?_⟩
  have hN : (0 : ℝ) < a.1 ^ 2 + a.2 ^ 2 := by
    have h1 : a.1 ≠ 0 ∨ a.2 ≠ 0 := by
      by_contra! h
      rw [h.1, h.2] at ha
      exact not_isCoprime_zero_zero ha
    rcases h1 with h1 | h1
    · have : (a.1 : ℝ) ≠ 0 := by exact_mod_cast h1
      positivity
    · have : (a.2 : ℝ) ≠ 0 := by exact_mod_cast h1
      positivity
  -- a path through the point `x` along which the monomial turns
  set φ : ℝ → Circle × Circle := fun θ =>
    (x.1 * Circle.exp (a.2 * θ), x.2 * Circle.exp (-(a.1 * θ))) with hφ
  have hφt : Filter.Tendsto φ (𝓝 0) (𝓝 x) := by
    have h1 : Continuous φ := by fun_prop
    simpa [hφ] using h1.tendsto 0
  have hval : ∀ θ, (φ θ).1 ^ a.2 * (φ θ).2 ^ (-a.1) = Circle.exp ((a.1 ^ 2 + a.2 ^ 2) * θ) :=
    fun θ => by
      simp only [hφ, mul_zpow, ← Circle.exp_zsmul]
      rw [mul_mul_mul_comm, (hone x).1 hx, one_mul, ← Circle.exp_add]
      congr 1
      simp only [zsmul_eq_mul]
      push_cast
      ring
  have him : ∀ θ : ℝ, ((((φ θ).1 ^ a.2 * (φ θ).2 ^ (-a.1) : Circle)) : ℂ).im =
      Real.sin ((a.1 ^ 2 + a.2 ^ 2) * θ) := fun θ => by
    rw [hval, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hsmall : ∀ᶠ θ in 𝓝 (0 : ℝ), |(a.1 ^ 2 + a.2 ^ 2 : ℝ) * θ| < π := by
    have h1 : Continuous fun θ : ℝ => |(a.1 ^ 2 + a.2 ^ 2 : ℝ) * θ| := by fun_prop
    exact h1.continuousAt.eventually_lt continuousAt_const (by simpa using Real.pi_pos)
  constructor
  · refine hφt.frequently ((Filter.Eventually.frequently (f := 𝓝[>] (0 : ℝ)) ?_).filter_mono
      nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsmall] with θ hθ hθ'
    change 0 < ((((φ θ).1 ^ a.2 * (φ θ).2 ^ (-a.1) : Circle)) : ℂ).im
    rw [him]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hN hθ) (abs_lt.1 hθ').2
  · refine hφt.frequently ((Filter.Eventually.frequently (f := 𝓝[<] (0 : ℝ)) ?_).filter_mono
      nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsmall] with θ hθ hθ'
    change ((((φ θ).1 ^ a.2 * (φ θ).2 ^ (-a.1) : Circle)) : ℂ).im < 0
    rw [him]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hN hθ) (abs_lt.1 hθ').1

/-- The boundary of a disc of the torus is cut out by the exponential of a function. -/
theorem exists_cutsOut_disk {B C : Set (Circle × Circle)} (hB : IsDisk B C) (hBo : IsOpen (B \ C)) :
    ∃ G : C(Circle × Circle, ℝ), CutsOut ((Circle.exp).comp G) C := by
  have hBc := hB.isClosed_disc
  have hCB := hB.circle_subset_disc
  have hne : B.Nonempty := by
    obtain ⟨f, -, rfl, -⟩ := hB
    exact range_nonempty f
  have hC : C.Nonempty := by
    obtain ⟨f, -, -, rfl⟩ := hB
    exact ⟨f ⟨1, by simp⟩, ⟨1, by simp⟩, by simp, rfl⟩
  have hne' : ((B \ C)ᶜ).Nonempty := hC.mono fun x hx h => h.2 hx
  set φ : Circle × Circle → ℝ := fun x => Metric.infDist x B - Metric.infDist x (B \ C)ᶜ with hφ
  have hφc : Continuous φ := (Metric.continuous_infDist_pt _).sub (Metric.continuous_infDist_pt _)
  have hneg : ∀ x ∈ B \ C, φ x < 0 := fun x hx => by
    have h1 : 0 < Metric.infDist x (B \ C)ᶜ :=
      (hBo.isClosed_compl.notMem_iff_infDist_pos hne').1 fun h => h hx
    simp only [hφ, Metric.infDist_zero_of_mem hx.1]
    linarith
  have hpos : ∀ x ∉ B, 0 < φ x := fun x hx => by
    have h1 : 0 < Metric.infDist x B := (hBc.notMem_iff_infDist_pos hne).1 hx
    simp only [hφ, Metric.infDist_zero_of_mem (show x ∈ (B \ C)ᶜ from fun h => hx h.1)]
    linarith
  have hzero : ∀ x ∈ C, φ x = 0 := fun x hx => by
    simp only [hφ, Metric.infDist_zero_of_mem (hCB hx),
      Metric.infDist_zero_of_mem (show x ∈ (B \ C)ᶜ from fun h => h.2 hx), sub_zero]
  have him : ∀ x, ((Circle.exp (Real.arctan (φ x)) : Circle) : ℂ).im = φ x / √(1 + φ x ^ 2) :=
    fun x => by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arctan]
  have hs : ∀ x, 0 < √(1 + φ x ^ 2) := fun x => Real.sqrt_pos.2 (by positivity)
  refine ⟨⟨fun x => Real.arctan (φ x), by fun_prop⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩,
    fun x hx => ⟨?_, ?_⟩⟩
  · change Circle.exp (Real.arctan (φ x)) = 1
    rw [hzero x hx, Real.arctan_zero, Circle.exp_zero]
  · have h1 : φ x / √(1 + φ x ^ 2) = 0 := by
      rw [← him, show Circle.exp (Real.arctan (φ x)) = 1 from hx]
      simp
    have h2 : φ x = 0 := (div_eq_zero_iff.1 h1).resolve_right (hs x).ne'
    by_contra hxC
    by_cases hxB : x ∈ B
    · exact (hneg x ⟨hxB, hxC⟩).ne h2
    · exact (hpos x hxB).ne' h2
  · obtain ⟨e, he⟩ := Published3.hasPlaneCharts_torus x
    have h1 := hB.notMem_interior_of_mem_circle hx e he
    rw [← mem_compl_iff, ← closure_compl, mem_closure_iff_frequently] at h1
    refine h1.mono fun y hy => ?_
    change 0 < ((Circle.exp (Real.arctan (φ y)) : Circle) : ℂ).im
    rw [him]
    exact div_pos (hpos y hy) (hs y)
  · refine (mem_closure_iff_frequently.1 (hB.circle_subset_closure_diff hx)).mono fun y hy => ?_
    change ((Circle.exp (Real.arctan (φ y)) : Circle) : ℂ).im < 0
    rw [him]
    exact div_neg_of_neg_of_pos (hneg y hy) (hs y)

/-- **Every simple closed curve of the torus is cut out** by a monomial times an exponential. -/
theorem exists_cutsOut {γ : C(Circle, Circle × Circle)} (hγ : IsEmbedding γ) {a : ℤ × ℤ}
    (ha : Torus.loopClass γ = ![a.1, a.2]) :
    ∃ (f : C(Circle × Circle, Circle)) (G : C(Circle × Circle, ℝ)),
      (∀ x, f x = x.1 ^ a.2 * x.2 ^ (-a.1) * Circle.exp (G x)) ∧ CutsOut f (range γ) := by
  by_cases h0 : a = 0
  · subst h0
    obtain ⟨B, hB, hBo⟩ := exists_isDisk hγ (ha.trans (by ext i; fin_cases i <;> rfl))
    obtain ⟨G, hG⟩ := exists_cutsOut_disk hB hBo
    exact ⟨_, G, fun x => by simp, hG⟩
  obtain ⟨hco, h, hhc, hh0, hh1⟩ := exists_isotopy hγ ha h0
  obtain ⟨h₁, h₂⟩ := cutsOut_straight hco
  rw [← hh1] at h₁ h₂
  set f₀ : C(Circle × Circle, Circle) := ⟨fun x => x.1 ^ a.2 * x.2 ^ (-a.1), by fun_prop⟩
  set f : C(Circle × Circle, Circle) := f₀.comp (h 1 : _ ≃ₜ _)
  obtain ⟨G, hG⟩ := Torus.exists_eq_zpow_mul_zpow_mul_exp f
  have hd : ∀ γ : C(Circle, Circle × Circle), Circle.degree (f.comp γ) =
      Circle.degree (f₀.comp γ) := fun γ =>
    (Surface.degree_comp_eq_of_isotopy f₀ γ h hhc hh0).symm
  have hd₁ : f₀.comp Torus.loopFst = ⟨fun z => z ^ a.2, continuous_zpow a.2⟩ :=
    ContinuousMap.ext fun z => show z ^ a.2 * 1 ^ (-a.1) = z ^ a.2 by rw [one_zpow, mul_one]
  have hd₂ : f₀.comp Torus.loopSnd = ⟨fun z => z ^ (-a.1), continuous_zpow (-a.1)⟩ :=
    ContinuousMap.ext fun z => show 1 ^ a.2 * z ^ (-a.1) = z ^ (-a.1) by rw [one_zpow, one_mul]
  have ht : ∀ x, Filter.Tendsto (h 1).symm (𝓝 (h 1 x)) (𝓝 x) := fun x => by
    simpa using (h 1).symm.continuous.tendsto (h 1 x)
  have hf : ∀ y, f ((h 1).symm y) = f₀ y := fun y => congrArg f₀ ((h 1).apply_symm_apply y)
  refine ⟨f, G, fun x => ?_, fun x => ?_, fun x hx => ?_⟩
  · rw [hG, hd, hd, hd₁, hd₂, Circle.degree_zpow, Circle.degree_zpow]
  · exact (h 1).injective.mem_set_image.symm.trans (h₁ (h 1 x))
  · obtain ⟨h₃, h₄⟩ := h₂ (h 1 x) (mem_image_of_mem _ hx)
    exact ⟨(ht x).frequently (h₃.mono fun y hy => by rwa [hf]),
      (ht x).frequently (h₄.mono fun y hy => by rwa [hf])⟩

end FurtherNotions.TorusBracket
