/-
A tuple joined to one with a class by the triangle of a short step has that class.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FloerAnalysis.ISO.BandTops
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TriangleGeneratorClass

/-!
# The class along the triangles of short steps

Let two diagrams on one surface share the first circles, and let the second circles of the one
be, in common bands, the cores and those of the other the graphs of a quarter of the sine, meeting
off the first.  Turns of lifts pass from the cores to the graphs, so a tuple of the second diagram
joined to one of the first by a Whitney triangle through the top crossings has its class of
nowhere vanishing fields (Ozsváth and Szabó, Holomorphic disks, §8.3).

## Main results

* `FloerAnalysis.SpinClass.carriesTurns_common`: in common bands turns pass to the graphs.
* `FloerAnalysis.SpinClass.exists_isGeneratorSpinClass_of_step`
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect FloerAnalysis.Isotopy HeegaardFloer
  HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis _root_.FloerAnalysis.SpinClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [PreconnectedSpace S] {ι : S → M} {a c c' : Fin g → Circle → S} {z : S}

omit [T2Space M] [CompactSpace M] [RiemannSurface S] [Nonempty S] [PreconnectedSpace S] in
/-- **In common bands turns pass to the graphs.** -/
theorem carriesTurns_common {K : Set S} {Γ : Fin g → ℝ × ℝ → S} (hΓ : IsBandFamily K Γ)
    {θ₀ : Fin g → ℝ} (hθ₀ : ∀ i, Real.sin (θ₀ i) = 0) :
    CarriesTurns ι Γ Γ (fun _ t => 1 / 4 * Real.sin t)
      (⋃ i, Γ i '' (univ ×ˢ Icc (-(3 / 4)) (3 / 4))) fun i => Γ i (θ₀ i, 0) := by
  intro L V τ _ _ _ ξ ξ' hξ1 hξ'1 hξ hξ'
  have hξe : ξ' = ξ := funext fun i => by
    have h1 := hξ i (0, 0) (by simp)
    have h2 := hξ' i (0, 0) (by simp)
    rcases hξ1 i with e | e <;> rcases hξ'1 i with e' | e' <;> rw [e, e'] <;>
      rw [e] at h1 <;> rw [e'] at h2 <;> push_cast at h1 h2 <;> linarith
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with d hd
  set Oq : Set (ℝ × ℝ) := {p | |p.2| < d / 2 ∧ |1 / 4 * Real.sin p.1| < d / 2}
  have hOq : IsOpen Oq := (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
    (isOpen_lt (continuous_abs.comp (continuous_const.mul
      (Real.continuous_sin.comp continuous_fst))) continuous_const)
  have hOqs : ∀ p ∈ Oq, |p.2| < 1 := fun p hp => hp.1.trans (by linarith [hd.2])
  have hnot : ∀ i (p : ℝ × ℝ), |p.2| < 1 →
      (∀ k : ℤ, (p.1 + k * (2 * π), p.2) ∉ Oq) → Γ i p ∉ ⋃ j, Γ j '' Oq := fun i p hp h hm =>
    notMem_image_band injective_id hΓ hOqs hp h ((image_id (⋃ j, Γ j '' Oq)).symm ▸ hm)
  refine ⟨⋃ i, Γ i '' Oq, isOpen_iUnion fun i => hΓ.isBandSystem.isOpen_image i Oq hOq
    fun p hp => ⟨mem_univ _, abs_lt.1 (hOqs p hp)⟩, ?_, fun i t e s he hs => ?_,
    fun i t l e s hl he hs => ?_, fun r _ _ h j => hξe ▸ h j⟩
  · rintro _ ⟨i, rfl⟩
    exact mem_iUnion.2 ⟨i, _, ⟨by simpa using hd.1, by simpa [hθ₀ i] using hd.1⟩, rfl⟩
  · have he' : |(s : ℝ) * e| = e := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (hd.1.trans_le he.1)]
    refine hnot i _ (by dsimp only; rw [he']; linarith [he.2]) fun k hk => ?_
    have hk1 : |(s : ℝ) * e| < d / 2 := hk.1
    linarith [he.1, hd.1]
  · have he' : |(s : ℝ) * e| = e := by
      rcases hs with rfl | rfl <;> simp [abs_of_pos (hd.1.trans_le he.1)]
    have hsin : |l * (1 / 4 * Real.sin t)| ≤ |1 / 4 * Real.sin t| := by
      rw [abs_mul, abs_of_nonneg hl.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hl.2
    have h4 : |1 / 4 * Real.sin t| ≤ 1 / 4 := by
      rw [abs_mul]
      have := Real.abs_sin_le_one t
      norm_num
      linarith
    have htri := abs_add_le (l * (1 / 4 * Real.sin t)) (s * e)
    refine hnot i _ (by dsimp only; linarith [he.2]) fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := hk
    simp only at hk1 hk2
    rw [Real.sin_add_int_mul_two_pi] at hk2
    have := abs_sub (l * (1 / 4 * Real.sin t) + s * e) (l * (1 / 4 * Real.sin t))
    rw [add_sub_cancel_left] at this
    linarith [he.1]

variable {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {H₁ H₂ : Set M}

/-- **The triangles of a short step keep the class.** -/
theorem exists_isGeneratorSpinClass_of_step
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hH : H₁ ∪ H₂ = univ)
    (hι : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι) (hemb : Topology.IsEmbedding ι)
    (hdι : ∀ x, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) ι x)) (hrange : range ι = H₁ ∩ H₂)
    (ha : CurveFamily.IsCurveFamily a) (hc : CurveFamily.IsCurveFamily c)
    (hc' : CurveFamily.IsCurveFamily c') (hxc : CurveFamily.Crosses a c)
    (hxc' : CurveFamily.Crosses a c')
    (hasm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a i (Circle.exp θ))
    {K : Set S} {Γ : Fin g → ℝ × ℝ → S} (hΓ : IsBandFamily K Γ) (hzK : z ∈ K)
    (h0 : ∀ i, range (c i) = range fun t => Γ i (t, 0))
    (h1 : ∀ i, range (c' i) = range fun t => Γ i (t, 1 / 4 * Real.sin t))
    (hoff : ∀ i t, Real.sin t = 0 → ∀ k, Γ i (t, 0) ∉ range (a k))
    (hza : ∀ i, z ∉ range (a i)) {x y : SymmetricProductSpace S g}
    (hT : Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ c)) (torus (range ∘ c'))
      x (SymmetricProductSpace.mk (topPoint Γ 0 ((1 / 4 : ℝ), (0 : ℝ)))) y))
    (hw' : ∃ w, IsCompatibleField H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ c' j) w)
    {p : Fin g → S} (hp : SymmetricProductSpace.mk p = x)
    {s : Manifold.VectorFieldClass (𝓡 3) M}
    (hx : IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ c j) (ι z) (ι ∘ p) s) :
    ∃ q, SymmetricProductSpace.mk q = y ∧
      IsGeneratorSpinClass H₁ H₂ (fun i => ι ∘ a i) (fun j => ι ∘ c' j) (ι z) (ι ∘ q) s := by
  have hv₀ : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hsin : ∀ t, |1 / 4 * Real.sin t| ≤ (1 / 4 : ℝ) := fun t => by
    rw [abs_mul]
    have := Real.abs_sin_le_one t
    norm_num
    linarith
  -- the same circles in the parametrisation of the bands
  have hbr : ∀ i, range (bandCurve Γ 0 i) = range (c i) := fun i =>
    (hΓ.range_bandCurve_zero i).trans (h0 i).symm
  have hv₁ : |((1 / 4, 0) : ℝ × ℝ).1| + |((1 / 4, 0) : ℝ × ℝ).2| < 1 := by norm_num
  have hbr' : ∀ i, range (bandCurve Γ (1 / 4, 0) i) = range (c' i) := fun i => by
    rw [hΓ.range_bandCurve, h1]
    simp [wave]
  -- common points of the second and third systems
  have hcommon : ∀ i j p, p ∈ range (c i) → p ∈ range (c' j) →
      i = j ∧ ∃ t, Real.sin t = 0 ∧ Γ i (t, 0) = p := by
    intro i j p hp hp'
    obtain ⟨t₁, rfl⟩ := (h0 i).le hp
    obtain ⟨t₂, e⟩ := (h1 j).le hp'
    have hlt : |1 / 4 * Real.sin t₂| < 1 := (hsin t₂).trans_lt (by norm_num)
    obtain rfl := hΓ.eq_of_apply_eq j i (t₂, 1 / 4 * Real.sin t₂) (t₁, 0) hlt (by simp) e
    obtain ⟨e2, m, hm⟩ :=
      (hΓ.isBand j).injective (t₂, 1 / 4 * Real.sin t₂) (t₁, 0) hlt (by simp) e
    simp only at e2 hm
    refine ⟨rfl, t₁, ?_, rfl⟩
    rw [show t₁ = t₂ - m * (2 * π) by linarith, Real.sin_sub_int_mul_two_pi]
    linarith
  have hsin₀ : ∀ i, Real.sin (topAngle Γ 0 ((1 / 4 : ℝ), (0 : ℝ)) i) = 0 := fun i => by
    rw [topAngle, waveArg_zero_sine (by norm_num), zero_add]
    split_ifs <;> simp
  have htop : topPoint Γ 0 ((1 / 4 : ℝ), (0 : ℝ)) =
      fun i => Γ i (topAngle Γ 0 ((1 / 4 : ℝ), (0 : ℝ)) i, 0) := funext fun i => by
    simp [topPoint, wave]
  refine exists_isGeneratorSpinClass_of_triangle he hH hι hemb hdι hrange ha hc hc' hxc hxc' hasm
    (fun i j => ((Set.toFinite ({0, π} : Set ℝ)).image fun r => Γ i (r, 0)).subset fun p hp => ?_)
    (b := bandCurve Γ 0) ⟨hΓ.isBand, hΓ.isCurveFamily_bandCurve hv₀,
      fun _ => differentiable_const _, fun _ _ => rfl, fun _ _ => by norm_num, fun i t => by
        rw [hΓ.bandCurve_exp hv₀]; simp [wave]⟩ hbr
    (b' := bandCurve Γ (1 / 4, 0)) (f' := fun _ t => 1 / 4 * Real.sin t) ⟨hΓ.isBand,
      hΓ.isCurveFamily_bandCurve hv₁, fun _ => Real.differentiable_sin.const_mul _,
      fun _ t => by simp, fun _ => hsin, fun i t => by rw [hΓ.bandCurve_exp hv₁]; simp [wave]⟩ hbr'
    (P := ⋃ i, Γ i '' (univ ×ˢ Icc (-(3 / 4)) (3 / 4)))
    (isCompact_iUnion fun i => isCompact_image_band (hΓ.isBand i) _) (fun h => ?_)
    (fun i p hp => mem_iUnion.2 ⟨i, p, ⟨mem_univ _, abs_le.1 (hp.trans (by norm_num))⟩, rfl⟩)
    (fun i p hp => mem_iUnion.2 ⟨i, p, ⟨mem_univ _, abs_le.1 (hp.trans (by norm_num))⟩, rfl⟩)
    (carriesTurns_common hΓ hsin₀) (fun i => ?_) (fun i j k p hpa hpc hpc' => ?_) hza
    (htop ▸ hT) hw' hp hx
  · obtain ⟨-, t, ht0, rfl⟩ := hcommon i j p hp.1 hp.2
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 ht0
    rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨0, Or.inl rfl, ?_⟩
      show Γ i (0, 0) = Γ i (t, 0)
      rw [show t = 0 + k * (2 * π) by rw [← hn, hk]; push_cast; ring, (hΓ.isBand i).periodic_int]
    · refine ⟨π, Or.inr rfl, ?_⟩
      show Γ i (π, 0) = Γ i (t, 0)
      rw [show t = π + k * (2 * π) by rw [← hn, hk]; push_cast; ring, (hΓ.isBand i).periodic_int]
  · obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
    exact hΓ.notMem i p ((abs_le.2 hp.2).trans_lt (by norm_num)) (e ▸ hzK)
  · have := topPoint_mem hΓ 0 ((1 / 4 : ℝ), (0 : ℝ)) i
    rw [hbr, hbr', htop] at this
    exact this
  · obtain ⟨-, t, ht0, rfl⟩ := hcommon j k p hpc hpc'
    exact hoff j t ht0 i hpa

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
