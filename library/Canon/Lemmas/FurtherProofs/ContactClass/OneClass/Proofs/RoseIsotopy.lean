/-
A rose near a page of an open book is carried to a fingered curve.
-/
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.DisplacementIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.FingerPush
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.ParkedImmersed
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.ParkedOff
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.StripIsotopy

/-!
# A rose is carried to a fingered curve

A leg system whose exceptional parameters lie near the junctions of a rose is parked, and then the
binding is displaced.  In four stages an isotopy carries the curve, with the directions in which
the pages turn, to the fingered curve with the directions of the bent turning field.  The isotopy
rests near the junctions, and near a closed set in the page that the legs miss.

## Main definitions

* `FurtherProofs.ContactClass.CarriesStrip`: an isotopy carries one strip to another.

## Main results

* `FurtherProofs.ContactClass.IsLegSystem.exists_isotopy`: the isotopy.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Carries

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The isotopy `ψ` carries the closed curve `β (·, 0)`, with the directions of the strip `β`, to
that of the strip `β'`, and it rests near the set `G` and near the beginning of the curve. -/
structure CarriesStrip (G : Set M) (ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (β β' : ℝ × ℝ → M) : Prop where
  /-- The family is an isotopy. -/
  isotopy : Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ
  /-- It rests near the set. -/
  eventually_eq_nhdsSet : ∀ᶠ y in 𝓝ˢ G, ∀ t, ψ t y = y
  /-- It rests near the beginning of the curve. -/
  eventually_eq : ∀ᶠ y in 𝓝 (β (0, 0)), ∀ t, ψ t y = y
  /-- It carries the curve. -/
  apply_eq : ∀ x ∈ Icc 0 (2 * Real.pi), ψ 1 (β (x, 0)) = β' (x, 0)
  /-- It carries the directions. -/
  mfderiv_eq : ∀ x ∈ Icc 0 (2 * Real.pi), mfderiv (𝓡 3) (𝓡 3) (ψ 1) (β (x, 0))
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) β (x, 0) ((0 : ℝ), (1 : ℝ))) =
      (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) β' (x, 0) ((0 : ℝ), (1 : ℝ)))

variable {β β' β'' : ℝ × ℝ → M} {G : Set M}

/-- Isotopies are composed. -/
theorem CarriesStrip.trans [CompactSpace M] [IsManifold (𝓡 3) ∞ M]
    {ψ χ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hψ : CarriesStrip G ψ β β') (hχ : CarriesStrip G χ β' β'') :
    CarriesStrip G (fun t => (ψ t).trans (χ t)) β β'' := by
  have h0 : (0 : ℝ) ∈ Icc 0 (2 * Real.pi) := ⟨le_rfl, Real.two_pi_pos.le⟩
  have h1 := hχ.eventually_eq
  rw [← hψ.apply_eq 0 h0, hψ.eventually_eq.self_of_nhds 1] at h1
  refine ⟨isotopy_trans hψ.isotopy hχ.isotopy, ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · filter_upwards [hψ.eventually_eq_nhdsSet, hχ.eventually_eq_nhdsSet] with y hy hy' t
    exact (congrArg (χ t) (hy t)).trans (hy' t)
  · filter_upwards [hψ.eventually_eq, h1] with y hy hy' t
    exact (congrArg (χ t) (hy t)).trans (hy' t)
  · exact (congrArg (χ 1) (hψ.apply_eq x hx)).trans (hχ.apply_eq x hx)
  · have h2 := mfderiv_comp_apply (β (x, 0)) ((χ 1).mdifferentiable (by simp) (ψ 1 (β (x, 0))))
      ((ψ 1).mdifferentiable (by simp) (β (x, 0)))
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) β (x, 0) ((0 : ℝ), (1 : ℝ)))
    refine h2.trans (Eq.trans ?_ (hχ.mfderiv_eq x hx))
    have h3 : ∀ {y y' : M}, y = y' → ∀ v : EuclideanSpace ℝ (Fin 3),
        (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) (χ 1) y v) =
          mfderiv (𝓡 3) (𝓡 3) (χ 1) y' v := by
      rintro y _ rfl v
      rfl
    exact (congrArg (mfderiv (𝓡 3) (𝓡 3) (χ 1) _) (hψ.mfderiv_eq x hx)).trans
      (h3 (hψ.apply_eq x hx) _)

/-- **Isotopies of closed strips.**  A closed curve moves with a strip and rests near the parameters
in `Z`; only there it has exceptional points. -/
theorem exists_carriesStrip [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ M]
    {β : ℝ → ℝ × ℝ → M} {O Z : Set ℝ} {r : ℝ}
    (hG : IsClosed G) (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ × ℝ => β p.1 p.2)
    (hr : 0 < r) (h0 : 0 ∈ Z) (h1 : 2 * Real.pi ∈ Z) (hO : ∀ x ∈ O, ∃ z ∈ Z, |x - z| < r / 4)
    (hrest : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Z, ∀ x, |x - z| < r → ∀ h, β s (x, h) = β 0 (x, h))
    (himm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ O,
      Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (β s) (x, 0)))
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y, β s (x, 0) = β s (y, 0) →
      (∃ k : ℤ, x - y = k * (2 * Real.pi)) ∨ x ∈ O ∧ y ∈ O)
    (hoff : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, β s (x, 0) ∈ G → x ∈ O) :
    ∃ ψ, CarriesStrip G ψ (β 0) (β 1) := by
  have hfar : ∀ {x}, (∀ z ∈ Z, r / 4 ≤ |x - z|) → x ∉ O := fun hx hxO => by
    obtain ⟨z, hz, h⟩ := hO _ hxO
    exact h.not_ge (hx z hz)
  obtain ⟨ψ, hψ, hψG, h2, h3⟩ := exists_isotopy_of_strips (A := 0) (B := 2 * Real.pi) (Z := Z) hG hβ
    hr (fun s hs x h _ ⟨z, hz, hx⟩ => hrest s hs z hz x hx h)
    (fun s hs x _ hx => himm s hs x (hfar hx)) (fun s hs x hx hxZ y hy hxy => by
      obtain ⟨k, hk⟩ := (hinj s hs x y hxy).resolve_right fun h => hfar hxZ h.1
      have h4 : 0 < x := hx.1.lt_of_ne fun h => by
        have h5 := hxZ 0 h0
        rw [← h, sub_zero, abs_zero] at h5
        exact h5.not_gt (div_pos hr zero_lt_four)
      have h5 : x < 2 * Real.pi := hx.2.lt_of_ne fun h => by
        have h5 := hxZ _ h1
        rw [h, sub_self, abs_zero] at h5
        exact h5.not_gt (div_pos hr zero_lt_four)
      have hpi := Real.pi_pos
      have h6 : (-1 : ℝ) < k := by nlinarith [hy.2]
      have h7 : (k : ℝ) < 1 := by nlinarith [hy.1]
      have h8 : k = 0 := by
        have h9 : -1 < k := by exact_mod_cast h6
        have h10 : k < 1 := by exact_mod_cast h7
        omega
      rw [h8, Int.cast_zero, zero_mul] at hk
      exact sub_eq_zero.1 hk) fun s hs x _ hx hxG => hfar hx (hoff s hs x hxG)
  exact ⟨ψ, hψ, hψG, h2 0 ⟨le_rfl, Real.two_pi_pos.le⟩ ⟨0, h0, by simpa using half_pos hr⟩,
    fun x hx => (h3 x hx).1, fun x hx => (h3 x hx).2⟩

/-- **A strip is turned** into the direction of a field on its side. -/
theorem exists_carriesStrip_field [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ M]
    (hG : IsClosed G) {g : ℝ × ℝ → M} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ g) {F : ℝ → M → M}
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => F p.1 p.2)
    (hF0 : ∀ x, F 0 x = x) {X : (x : M) → TangentSpace (𝓡 3) x}
    (hFX : ∀ x, IsMIntegralCurve (fun s => F s x) X) {O Z : Set ℝ} {r : ℝ} (hr : 0 < r)
    (h0 : 0 ∈ Z) (h1 : 2 * Real.pi ∈ Z) (hO : ∀ x ∈ O, ∃ z ∈ Z, |x - z| < r / 4)
    (hrest : ∀ z ∈ Z, ∀ x, |x - z| < r → ∀ s y, F (s * y) (g (x, (1 - s) * y)) = g (x, y))
    (himm : ∀ x ∉ O, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) g (x, 0)))
    (hside : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ O, ∀ c : ℝ,
      (1 - s) • (show EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun y => g (x, y)) 0 (1 : ℝ)) +
        s • (show EuclideanSpace ℝ (Fin 3) from X (g (x, 0))) ≠
      c • (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun y => g (y, 0)) x (1 : ℝ)))
    (hinj : ∀ x y, g (x, 0) = g (y, 0) →
      (∃ k : ℤ, x - y = k * (2 * Real.pi)) ∨ x ∈ O ∧ y ∈ O) (hoff : ∀ x, g (x, 0) ∈ G → x ∈ O) :
    ∃ ψ, CarriesStrip G ψ g fun p => F p.2 (g (p.1, 0)) := by
  let β : ℝ → ℝ × ℝ → M := fun s p => F (s * p.2) (g (p.1, (1 - s) * p.2))
  have hβ0 : g = β 0 := funext fun p => by simp [β, hF0]
  have hβ1 : (fun p : ℝ × ℝ => F p.2 (g (p.1, 0))) = β 1 := funext fun p => by simp [β]
  have hβ : ∀ s x, β s (x, 0) = g (x, 0) := fun s x => by simp [β, hF0]
  suffices h : ∃ ψ, CarriesStrip G ψ (β 0) (β 1) by
    obtain ⟨ψ, h⟩ := h
    exact ⟨ψ, by rw [hβ1]; convert h⟩
  refine exists_carriesStrip (O := O) (Z := Z) (r := r) hG ?_ hr h0 h1 hO
    (fun s _ z hz x hx y => (hrest z hz x hx s y).trans (hrest z hz x hx 0 y).symm)
    (fun s hs x hx => ?_) (fun s _ x y hxy => hinj x y (by rwa [hβ, hβ] at hxy))
    fun s _ x hx => hoff x (hβ s x ▸ hx)
  · have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1, (1 - p.1) * p.2.2) :=
      (contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_const.sub contDiff_fst).mul (contDiff_snd.comp contDiff_snd))
    exact hF.comp ((contDiff_fst.mul (contDiff_snd.comp contDiff_snd)).contMDiff.prodMk
      (hg.comp h2.contMDiff))
  -- the differential of the strip
  let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) g (x, 0)
  let w : EuclideanSpace ℝ (Fin 3) := X (g (x, 0))
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => (p.1, (1 - s) * p.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 - s) • ContinuousLinearMap.snd ℝ ℝ ℝ))
      (x, (0 : ℝ)) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul (1 - s))
  have h3 : ∀ p, p = (x, (0 : ℝ)) → HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) g p D := by
    rintro _ rfl
    exact (hg.mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := HasMFDerivAt.comp (x, (0 : ℝ)) (h3 (x, (1 - s) * 0) (by simp)) h2.hasMFDerivAt
  have h5 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => s * p.2) (x, (0 : ℝ))
      (s • ContinuousLinearMap.snd ℝ ℝ ℝ) := (hasFDerivAt_snd.const_mul s).hasMFDerivAt
  have h6 : ∀ p, p = ((0 : ℝ), g (x, 0)) → HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3)
      (fun p : ℝ × M => F p.1 p.2) p
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × M => F p.1 p.2) (0, g (x, 0))) := by
    rintro _ rfl
    exact (hF.mdifferentiableAt (by simp)).hasMFDerivAt
  have h7 := (HasMFDerivAt.comp (x, (0 : ℝ)) (h6 (s * 0, g (x, (1 - s) * 0)) (by simp))
    (h5.prodMk h4)).mfderiv
  have h8 : ∀ α y : ℝ, (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (β s) (x, 0) (α, y)) =
        (s * y) • w + D (α, (1 - s) * y) := by
    intro α y
    refine (DFunLike.congr_fun h7 (α, y)).trans ((mfderiv_prod_eq_add_apply
      (hF.mdifferentiableAt (by simp))).trans ?_)
    refine congrArg₂ (· + ·) ?_ ?_
    · refine (DFunLike.congr_fun (hFX (g (x, 0)) 0).mfderiv (s * y)).trans ?_
      exact congrArg (fun z => (s * y) • (show EuclideanSpace ℝ (Fin 3) from X z)) (hF0 _)
    · have h9 : (fun z => F 0 z) = id := funext hF0
      show (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) (fun z => F 0 z) (g (x, 0))
        (D (α, (1 - s) * y))) = _
      rw [h9, mfderiv_id]
      rfl
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨α, y⟩ : ℝ × ℝ := v
  have h9 : (s * y) • w + D (α, (1 - s) * y) = 0 := (h8 α y).symm.trans hv
  rcases eq_or_ne y 0 with rfl | hy
  · rw [mul_zero, zero_smul, zero_add, mul_zero] at h9
    exact himm x hx (h9.trans (map_zero D).symm)
  obtain ⟨a, rfl⟩ : ∃ a, α = y * a := ⟨α / y, (mul_div_cancel₀ α hy).symm⟩
  have h10 : D (y * a, (1 - s) * y) = y • (a • D (1, 0) + (1 - s) • D (0, 1)) := by
    rw [← map_smul, ← map_smul, ← map_add, ← map_smul]
    simp [mul_comm]
  have h11 : (1 - s) • D (0, 1) + s • w = -a • D (1, 0) := by
    have h12 : y • (s • w + (a • D (1, 0) + (1 - s) • D (0, 1))) = 0 := by
      rw [smul_add, ← h10, smul_smul, mul_comm y s]
      exact h9
    linear_combination (norm := module) (smul_eq_zero.1 h12).resolve_left hy
  exact absurd ((congrArg (fun z => (1 - s) • z + s • w) (mfderiv_surface_snd hg x 0).symm).trans
    (h11.trans (congrArg (fun z => -a • z) (mfderiv_surface_fst hg x 0)))) (hside s hs x hx (-a))

end Carries

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S G : Set M} {q : ℝ → M} {t Θ : ℝ → ℝ}
  {O Z : Set ℝ} {N m : ℕ} {l : ℕ → ℝ} {b ρ : ℤ → ℝ} {δ r c s₀ K Ξ ϱ : ℝ}

/-- The differential of a strip along a curve near the page, in the coordinates of the leg map. -/
theorem IsLegFlow.mfderiv_strip (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (h : IsBookPage o π T H j B lam φ) (hq : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ q) {τ g k : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (x α β : ℝ) :
    (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3)
      (fun p : ℝ × ℝ => legMap H Φ q (τ p.1 + g p.1 * p.2, 0, p.1 - k p.1 * p.2)) (x, 0) (α, β)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (legMap H Φ q) (τ x, 0, x)
        (α * deriv τ x + β * g x, (0 : ℝ), α - β * k x) := by
  have h1 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasFDerivAt (fun p : ℝ × ℝ => f p.1)
      (deriv f x • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, (0 : ℝ)) := fun hf =>
    ((hf.differentiable (by simp) x).hasDerivAt).comp_hasFDerivAt (x, (0 : ℝ)) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => (τ p.1 + g p.1 * p.2, (0 : ℝ), p.1 - k p.1 * p.2)) _
      (x, (0 : ℝ)) := ((h1 hτ).add ((h1 hg).mul hasFDerivAt_snd)).prodMk
    ((hasFDerivAt_const (0 : ℝ) _).prodMk (hasFDerivAt_fst.sub ((h1 hk).mul hasFDerivAt_snd)))
  have h3 : ∀ p, p = (τ x, 0, x) → HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (legMap H Φ q) p
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (legMap H Φ q) (τ x, 0, x)) := by
    rintro _ rfl
    exact ((hΦ.contMDiff_legMap h hq).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := (HasMFDerivAt.comp (x, (0 : ℝ)) (h3 _ (by simp)) h2.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun h4 (α, β)).trans
    (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (legMap H Φ q) (τ x, 0, x)) ?_)
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · show deriv τ x * α + (g x * β + 0 * (deriv g x * α)) = α * deriv τ x + β * g x
    ring
  · show α - (k x * β + 0 * (deriv k x * α)) = α - β * k x
    ring

/-- At the beginning the strip is turned into the direction of the pages. -/
theorem exists_carriesStrip_turned [T2Space M] [CompactSpace M] (hG : IsClosed G)
    (h : IsBookPage o π T H j B lam φ) (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (hL : IsLegSystem π T V Φ q t N l δ r s₀ O)
    (hinj : ∀ x y, H (t x) (q x) = H (t y) (q y) →
      (∃ k : ℤ, x - y = k * (2 * Real.pi)) ∨ x ∈ O ∧ y ∈ O)
    (hoff : ∀ x, H (t x) (q x) ∈ G → x ∈ O)
    (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ fun _ => 0)
    (hΞ : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → 1 < Ξ * deriv t u ^ 2) (hϱ : 0 < ϱ) (h0 : 0 ∈ Z)
    (h1 : 2 * Real.pi ∈ Z) (hO : ∀ x ∈ O, ∃ z ∈ Z, |x - z| < ϱ / 4)
    (hZ : ∀ z ∈ Z, ∀ x, |x - z| < ϱ → ∀ k, 5 * ρ k < |x - b k|) :
    ∃ ψ, CarriesStrip G ψ (fun p => H (t p.1 + p.2) (q p.1))
      (parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 0) := by
  have hbump : ∀ {z x}, z ∈ Z → |x - z| < ϱ → fingerBump b ρ x = 0 := fun {z x} hz hx =>
    bumpProfile_eq_zero ((by norm_num : (2 : ℝ) ≤ 5).trans (hN.le_abs_div (hZ z hz x hx _).le))
  let β : ℝ → ℝ × ℝ → M := fun s p => legMap H Φ q
    (t p.1 + (1 - 2 * (s * fingerBump b ρ p.1)) * p.2, 0,
      p.1 - Ξ * (s * fingerBump b ρ p.1) * deriv t p.1 * p.2)
  have hc := hN.contDiff_bump
  have ht := hL.contDiff_height
  have ht' := (contDiff_infty_iff_deriv.1 ht).2
  have hβ0 : (fun p : ℝ × ℝ => H (t p.1 + p.2) (q p.1)) = β 0 := funext fun p => by
    simp [β, legMap, hΦ.zero]
  have hβ1 : parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 0 = β 1 := funext fun p => by
    simp [β, parkedCurve, parkedPlace]
  rw [hβ0, hβ1]
  refine exists_carriesStrip (O := O) (Z := Z) (r := ϱ) hG
    ((hΦ.contMDiff_legMap h hL.contMDiff).comp (f := fun p : ℝ × ℝ × ℝ =>
      (t p.2.1 + (1 - 2 * (p.1 * fingerBump b ρ p.2.1)) * p.2.2, (0 : ℝ),
        p.2.1 - Ξ * (p.1 * fingerBump b ρ p.2.1) * deriv t p.2.1 * p.2.2)) ?_) hϱ h0 h1 hO
    (fun s _ z hz x hx y => by simp [β, hbump hz hx]) (fun s hs x hx => ?_)
    (fun s _ x y hxy => hinj x y (by simpa [β, legMap, hΦ.zero] using hxy))
    fun s _ x hx => hoff x (by simpa [β, legMap, hΦ.zero] using hx)
  · have h1 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => f p.2.1 :=
      fun hf => hf.comp (contDiff_fst.comp contDiff_snd)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 * fingerBump b ρ p.2.1 :=
      contDiff_fst.mul (h1 hc)
    have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
    exact (((h1 ht).add ((contDiff_const.sub (contDiff_const.mul h2)).mul h3)).prodMk
      (contDiff_const.prodMk ((h1 contDiff_id).sub
        (((contDiff_const.mul h2).mul (h1 ht')).mul h3)))).contMDiff
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨α, y⟩ : ℝ × ℝ := v
    have h2 : ContDiff ℝ ∞ fun x => s * fingerBump b ρ x := contDiff_const.mul hc
    have h3 := (hΦ.mfderiv_strip h hL.contMDiff (τ := t)
      (g := fun x => 1 - 2 * (s * fingerBump b ρ x))
      (k := fun x => Ξ * (s * fingerBump b ρ x) * deriv t x) ht
      (contDiff_const.sub (contDiff_const.mul h2)) ((contDiff_const.mul h2).mul ht') x α
      y).symm.trans hv
    obtain ⟨h4, h5⟩ := hΦ.eq_zero_of_mfderiv_eq_zero h hL.contMDiff hL.page h3
    rw [zero_smul, add_zero, smul_eq_zero] at h5
    have h6 : α = y * (Ξ * (s * fingerBump b ρ x) * deriv t x) := sub_eq_zero.1
      (h5.resolve_right fun h6 => hL.mfderiv_ne_zero x hx (ContinuousLinearMap.ext_ring h6))
    have h7 : fingerBump b ρ x ∈ Icc (0 : ℝ) 1 := bumpProfile_mem _
    have h8 : y * (1 + s * fingerBump b ρ x * (Ξ * deriv t x ^ 2 - 2)) = 0 := by
      rw [h6] at h4
      linear_combination h4
    have h9 : 1 + s * fingerBump b ρ x * (Ξ * deriv t x ^ 2 - 2) ≠ 0 := by
      rcases (mul_nonneg hs.1 h7.1).eq_or_lt with h9 | h9
      · simp [← h9]
      have h10 : s * fingerBump b ρ x ≤ 1 := mul_le_one₀ hs.2 h7.1 h7.2
      have h11 : |x - b (nodeIndex b ρ x)| ≤ 5 * ρ (nodeIndex b ρ x) := by
        by_contra! h11
        have h12 : fingerBump b ρ x = 0 := bumpProfile_eq_zero
          ((by norm_num : (2 : ℝ) ≤ 5).trans (hN.le_abs_div h11.le))
        simp [h12] at h9
      obtain ⟨i, hi, h12⟩ := hN.mem _ x h11
      nlinarith [hΞ i hi x h12]
    have h10 := (mul_eq_zero.1 h8).resolve_right h9
    rw [h6, h10, zero_mul]
    rfl

omit [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M] in
/-- Far from the nodes a curve in the page is not parked. -/
theorem IsNodes.parkedCurve_eq {A : Set ℝ} (hN : IsNodes t A m b ρ Θ fun _ => 0)
    (hΦ0 : ∀ x, Φ 0 x = x) {x : ℝ} (ht : t x = 0) (hΘ : Θ x = 0) (hx : ∀ k, 5 * ρ k < |x - b k|)
    (a y : ℝ) : parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ a (x, y) = H y (q x) := by
  have h1 : ∀ k, 4 * ρ k ≤ |x - b k| := fun k => by linarith [hx k, hN.radius_pos k]
  have h2 : fingerBump b ρ x = 0 :=
    bumpProfile_eq_zero ((by norm_num : (2 : ℝ) ≤ 5).trans (hN.le_abs_div (hx _).le))
  have h3 : (1 - a) * x + a * x = x := by ring
  simp [parkedCurve, parkedPlace, legMap, ht, hΘ, h2, hN.rise_eq_zero h1, hN.fold_eq_self h1, h3,
    hΦ0]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The turn of the pages keeps a curve off the tubes. -/
theorem IsLegSystem.lt_norm_turn (hL : IsLegSystem π T V Φ q t N l δ r s₀ O)
    (hH : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → ∀ t : ℝ,
      H t (T i p) = T i (p.1, Complex.exp (t * Complex.I) * p.2))
    (hadd : ∀ s t x, H (s + t) x = H s (H t x)) (hzero : ∀ x, H 0 x = x) (hr : r ≤ 1) {x y e : ℝ}
    {i : Fin n} {w : ℂ} (hw : H y (q x) = T i (e, w)) : r < ‖w‖ := by
  rcases le_or_gt ‖w‖ 1 with h1 | h1
  · have h2 := hH i (e, w) h1 (-y)
    rw [← hw, ← hadd, neg_add_cancel, hzero] at h2
    have h3 := hL.lt_norm x i _ h2
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul] at h3
  · exact hr.trans_lt h1

/-- **The isotopy.**  A leg system whose exceptional parameters lie near the parameters in `Z` is
carried to a fingered curve, and the turning field goes to the bent field.  The isotopy rests near a
closed set `G` in the page that the legs at about the height of this page miss. -/
theorem IsLegSystem.exists_isotopy [T2Space M] [CompactSpace M]
    (hL : IsLegSystem π T V Φ q t N l δ r s₀ O) (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (ht : ∀ u, |t u| < 1 / 4)
    (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ fun _ => 0)
    (hslab : ∀ u u' x x', IsNear b ρ u x → IsNear b ρ u' x' → ∀ θ ∈ Icc (0 : ℝ) 1,
      (1 - θ) * t u + θ * Θ u = (1 - θ) * t u' + θ * Θ u' →
        ∃ i < N, t x ∈ Icc (l i - δ) (l (i + 1) + δ) ∧ t x' ∈ Icc (l i - δ) (l (i + 1) + δ))
    {ι : ℤ → Fin n} {E R : ℤ → ℝ → ℝ} {ψ : Fin n → ℝ → ℝ} (hF : IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ)
    {ε : ℝ} {f : ℝ → M → M} {β : ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => f p.1 p.2)
    (hfi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (f s) ∧ ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) (f s) x))
    (hf0 : ∀ x, f 0 x = x) (hf1 : IsDisplacement T ψ ε β (f 1))
    (hfT : ∀ s x, (∀ i e w, x = T i (e, w) → 16 * ε ≤ ‖w‖) → f s x = x) (hK0 : 0 < K)
    (hK1 : s₀ < 7 * K) (hK2 : r * Real.exp (s₀ - 15 * K) < ε)
    (hK3 : 16 * ε < r * Real.exp (-(8 * K)))
    (hΞ : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → 1 < Ξ * deriv t u ^ 2)
    {v X : (x : M) → TangentSpace (𝓡 3) x} (hv : ∀ x, IsMIntegralCurve (fun s => H s x) v)
    {χ : ℂ → ℝ} (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hXT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      X (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (χ p.2, Complex.I * p.2))
    (hXv : ∀ x ∉ T.closedTube, X x = v x) (hχ : ∀ w, 0 ≤ χ w) (hχ0 : ∀ w, ‖w‖ < ε → 0 < χ w)
    (hχ1 : ∀ w, ε ≤ ‖w‖ → χ w = 0) (hχψ : ∀ w i e, χ w * deriv (ψ i) e < 1) (hϱ : 0 < ϱ)
    (h0 : 0 ∈ Z) (h1 : 2 * Real.pi ∈ Z) (hO : ∀ x ∈ O, ∃ z ∈ Z, |x - z| < ϱ / 4)
    (hZ : ∀ z ∈ Z, ∀ x, |x - z| < ϱ → t x = 0 ∧ Θ x = 0 ∧ ∀ k, 5 * ρ k < |x - b k|)
    (hG : IsClosed G) (hGπ : ∀ y ∈ G, π y = -1) (hGT : ∀ i p, T i p ∈ G → r < ‖p.2‖)
    (hGL : ∀ i < N, (0 : ℝ) ∈ Icc (l i - δ) (l (i + 1) + δ) → ∀ x,
      t x ∈ Icc (l i - δ) (l (i + 1) + δ) → ∀ s, 0 ≤ s → (s ≠ 0 → ∃ m ≤ N, |t x - l m| ≤ δ) →
        Φ s (q x) ∈ G → x ∈ O) :
    ∃ Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) Ψ ∧
      (∀ᶠ y in 𝓝ˢ G, ∀ s, Ψ s y = y) ∧ (∀ s, Ψ s (q 0) = q 0) ∧ ∀ x ∈ Icc 0 (2 * Real.pi),
        Ψ 1 (H (t x) (q x)) = f 1 (parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1 (x, 0)) ∧
        mfderiv (𝓡 3) (𝓡 3) (Ψ 1) (H (t x) (q x)) (v (H (t x) (q x))) =
          (show Space3 from X (f 1 (parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1 (x, 0)))) := by
  have hinj : ∀ {a x y}, a ∈ Icc (0 : ℝ) 1 → parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ a (x, 0) =
      parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ a (y, 0) →
        (∃ k : ℤ, x - y = k * (2 * Real.pi)) ∨ x ∈ O ∧ y ∈ O := fun ha hxy =>
    eq_of_parkedCurve_eq h hΦ hL ht hN hslab hK0 ha hxy
  have hoff : ∀ {a x}, a ∈ Icc (0 : ℝ) 1 →
      parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ a (x, 0) ∈ G → x ∈ O := fun ha hx =>
    mem_of_parkedCurve_mem h hΦ hL ht hN hslab hK0 hGπ hGL (hZ 0 h0 0 (by simpa using hϱ)).1
      (hZ 0 h0 0 (by simpa using hϱ)).2.1 ha hx
  have hrest : ∀ {z x}, z ∈ Z → |x - z| < ϱ → ∀ a y,
      parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ a (x, y) = H y (q x) := fun hz hx a y =>
    hN.parkedCurve_eq hΦ.zero (hZ _ hz _ hx).1 (hZ _ hz _ hx).2.1 (hZ _ hz _ hx).2.2 a y
  have hpark := contMDiff_parkedCurve (K := K) (Ξ := Ξ) h hΦ hL.contMDiff hL.contDiff_height hN
  have hpark1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1) :=
    hpark.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have himm : ∀ {g : M → M}, ContMDiff (𝓡 3) (𝓡 3) ∞ g →
      (∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) g x)) → ∀ {x}, x ∉ O → Injective (mfderiv 𝓘(ℝ, ℝ × ℝ)
        (𝓡 3) (fun p => g (parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1 p)) (x, 0)) :=
    fun {g} hg hg' x hx => by
      have h2 := (HasMFDerivAt.comp (x, (0 : ℝ)) (hg.mdifferentiableAt (by simp)).hasMFDerivAt
        (hpark1.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      intro y z hyz
      exact injective_mfderiv_parkedCurve h hΦ hL hN hK0 hΞ (by simp) hx (hg' _
        ((DFunLike.congr_fun h2 y).symm.trans (hyz.trans (DFunLike.congr_fun h2 z))))
  -- the turn keeps the curve off the thin tubes
  have hfar : ∀ {x y e : ℝ} {i : Fin n} {w : ℂ}, H y (q x) = T i (e, w) → 16 * ε ≤ ‖w‖ :=
    fun hw => by
      have h2 := hL.lt_norm_turn h.turn_tube h.turn_add h.turn_zero hΦ.radius_le hw
      have h3 : r * Real.exp (-(8 * K)) ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2
            (neg_nonpos.2 (mul_nonneg (by norm_num) hK0.le))) hΦ.radius_pos.le
      linarith
  have hfx : ∀ s x y, f s (H y (q x)) = H y (q x) := fun s x y =>
    hfT s _ fun i e w hw => hfar hw
  have hfG : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, f s x ∈ G → x ∈ G := fun s hs x hx => by
    have h2 : f s (f s x) = f s x := hfT s _ fun i e w hw => by
      have h3 := hGT i (e, w) (hw ▸ hx)
      have h4 : r * Real.exp (-(8 * K)) ≤ r * 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.2
            (neg_nonpos.2 (mul_nonneg (by norm_num) hK0.le))) hΦ.radius_pos.le
      dsimp only at h3
      linarith
    exact (hfi s hs).1 h2 ▸ hx
  have hXx : ∀ x y, X (H y (q x)) = (show Space3 from v (H y (q x))) := fun x y => by
    by_cases hx : H y (q x) ∈ T.closedTube
    · obtain ⟨i, ⟨e, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hx
      have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
      rw [← he, hXT i (e, w) hw1, hχ1 w
          ((le_mul_of_one_le_left hf1.pos.le (by norm_num)).trans (hfar he.symm))]
      exact (turningField_tube h hv i (p := (e, w)) hw1).symm
    · exact hXv _ hx
  -- the flow of the bent field
  obtain ⟨F, hF', hF0, hFX, -, -, -, hFu⟩ := Manifold.exists_contMDiff_flow hX isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hFH : ∀ x s y, F s (H y (q x)) = H (s + y) (q x) := fun x s y => by
    have h2 : IsMIntegralCurve (fun s => H (s + y) (q x)) X := fun s => by
      rw [hXx]
      exact (hv (q x)).comp_add y s
    have h3 := hFu _ (-(|s| + 1)) (|s| + 1) ⟨by linarith [abs_nonneg s], add_pos_of_nonneg_of_pos
        (abs_nonneg s) zero_lt_one⟩
      (h2.isMIntegralCurveOn _) s ⟨by linarith [neg_abs_le s], lt_add_of_le_of_pos (le_abs_self s)
          zero_lt_one⟩
    rw [h3, zero_add]
  obtain ⟨ψ₁, h2⟩ := exists_carriesStrip_turned (K := K) hG h hΦ hL
    (fun x y hxy => hinj (a := 0) (by simp) (by simpa [parkedCurve, parkedPlace, legMap, hΦ.zero]))
    (fun x hx => hoff (a := 0) (by simp) (by simpa [parkedCurve, parkedPlace, legMap, hΦ.zero]))
    hN hΞ hϱ h0 h1 hO fun z hz x hx => (hZ z hz x hx).2.2
  obtain ⟨ψ₂, h3⟩ := exists_carriesStrip hG hpark hϱ h0 h1 hO
    (fun a _ z hz x hx y => (hrest hz hx a y).trans (hrest hz hx 0 y).symm)
    (fun a ha x hx => injective_mfderiv_parkedCurve h hΦ hL hN hK0 hΞ ha hx)
    (fun a ha x y hxy => hinj ha hxy) fun a ha x hx => hoff ha hx
  obtain ⟨ψ₃, h4⟩ := exists_carriesStrip (O := O) (Z := Z) (r := ϱ)
    (β := fun s p => f s (parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1 p)) hG
    (hf.comp (contDiff_fst.contMDiff.prodMk (hpark1.comp contDiff_snd.contMDiff))) hϱ h0 h1 hO
    (fun s _ z hz x hx y => by rw [hrest hz hx, hfx, hfx])
    (fun s hs x hx => himm (hf.comp (contMDiff_const.prodMk contMDiff_id)) (hfi s hs).2 hx)
    (fun s hs x y hxy => hinj (by simp) ((hfi s hs).1 hxy))
    fun s hs x hx => hoff (by simp) (hfG s hs _ hx)
  obtain ⟨ψ₄, h5⟩ := exists_carriesStrip_field (O := O) (Z := Z) (r := ϱ)
    (g := fun p => f 1 (parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1 p)) hG
    (hf1.contMDiff.comp hpark1) hF' hF0 hFX hϱ h0 h1 hO (fun z hz x hx s y => by
      rw [hrest hz hx, hrest hz hx, hfx, hfx, hFH]
      congr 1
      ring) (fun x hx => himm hf1.contMDiff hf1.injective_mfderiv hx)
    (fun s hs x hx c => displaced_ne_smul h hΦ hL hN hF hf1 hK0 hK1 hK2 hK3 hΞ
      (injective_mfderiv_parkedCurve h hΦ hL hN hK0 hΞ (by simp) hx) hv hXT hXv hχ hχ0 hχ1 hχψ hs c)
    (fun x y hxy => hinj (by simp) (hf1.injective hxy))
    fun x hx => hoff (by simp) (hfG 1 (by simp) _ hx)
  have h6 : (fun p => f 0 (parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1 p)) =
      parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1 := funext fun p => hf0 _
  rw [h6] at h4
  have h7 := h2.trans (h3.trans (h4.trans h5))
  have h8 : H (t 0 + 0) (q 0) = q 0 := by
    rw [(hZ 0 h0 0 (by simpa using hϱ)).1, add_zero, h.turn_zero]
  refine ⟨_, h7.isotopy, h7.eventually_eq_nhdsSet, fun s => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · have h9 := h7.eventually_eq.self_of_nhds s
    rwa [h8] at h9
  · have h9 := h7.apply_eq x hx
    rwa [hF0, add_zero] at h9
  · -- the directions of the strips
    have h9 : ∀ {G : ℝ → M → M} {X : (x : M) → TangentSpace (𝓡 3) x} {g : ℝ × ℝ → M} {y : M}
        (a : ℝ), (∀ x, IsMIntegralCurve (fun s => G s x) X) → ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ g →
        (∀ s, g (x, s) = G (a + s) y) → mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) g (x, 0) ((0 : ℝ), (1 : ℝ)) =
          (show Space3 from X (G a y)) := fun {G X g y} a hG hg hgy => by
      refine (mfderiv_surface_snd hg x 0).trans ?_
      have h10 := ((hG y).comp_add a 0).mfderiv
      rw [show (fun s => g (x, s)) = (fun s => G s y) ∘ (· + a) from
        funext fun s => (hgy s).trans (by rw [comp_apply, add_comm])]
      refine (congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) h10).trans ((one_smul ℝ _).trans ?_)
      exact congrArg (fun s => (show Space3 from X (G s y))) (zero_add a)
    have h10 : ∀ {y y' : M} {u : Space3}, y = y' → (show Space3 from mfderiv (𝓡 3) (𝓡 3)
        (((ψ₁ 1).trans ((ψ₂ 1).trans ((ψ₃ 1).trans (ψ₄ 1))))) y u) = mfderiv (𝓡 3) (𝓡 3)
        (((ψ₁ 1).trans ((ψ₂ 1).trans ((ψ₃ 1).trans (ψ₄ 1))))) y' u := by
      rintro y _ u rfl
      rfl
    have h11 := h9 (t x) hv (g := fun p => H (t p.1 + p.2) (q p.1)) (y := q x)
      (h.contMDiff_turn.comp (((hL.contDiff_height.comp contDiff_fst).add
        contDiff_snd).contMDiff.prodMk (hL.contMDiff.comp contDiff_fst.contMDiff))) fun s => rfl
    have h12 := h9 0 hFX
      (g := fun p => F p.2 (f 1 (parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1 (p.1, 0))))
      (y := f 1 (parkedCurve H Φ q t Θ (fun _ => 0) b ρ K Ξ 1 (x, 0)))
      (hF'.comp (contDiff_snd.contMDiff.prodMk (hf1.contMDiff.comp
        (hpark1.comp (contDiff_fst.prodMk contDiff_const).contMDiff)))) fun s => by rw [zero_add]
    refine (h10 (congrArg (fun s => H s (q x)) (add_zero (t x)).symm)).trans
      ((congrArg _ h11.symm).trans ((h7.mfderiv_eq x hx).trans (h12.trans ?_)))
    exact congrArg (fun y => (show Space3 from X y)) (hF0 _)

end FurtherProofs.ContactClass
