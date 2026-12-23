/-
Cobordisms of cables whose events happen at other radii have equal maps.
-/
import Canon.Models.StatementNotions.Shapes.Compose
import Canon.Models.StatementNotions.Shapes.Layers
import Canon.Models.StatementNotions.Shapes.Moves
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyFibre

/-!
# Time shifts

A family that moves the radius alone, by amounts constant near each place of a shape in the disc,
keeps the vector `I` nowhere tangent.  So shapes that differ by such shifts give equal maps.  The
basic shift multiplies an interval of radii by a factor.

## Main results

* `Lasagna.Theory.totalMap_eq_of_shapeMove`: moved shapes give equal maps.
* `Lasagna.Theory.totalMap_eq_of_timeShift`: shifted shapes give equal maps.
* `Lasagna.Shape.exists_shift`: shifts by a factor within a window of the disc.
* `Lasagna.Shape.map_shift_strands`: shifted strands.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {R : Type w} [CommRing R] {N : ℕ} {K K' : SphereLink} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}

/-- **Moved shapes give equal maps.** -/
theorem Theory.totalMap_eq_of_shapeMove (A : Theory.{v} R N)
    (D D' : Diagram (fun _ : Unit => K) K') {r : ℝ} (hr : 0 < r)
    (hb : ∀ x, (D.ball ()).toFun x = r • x) (hb' : ∀ x, (D'.ball ()).toFun x = r • x)
    {S S' : Shape m} (hD : D.surface.HasShape T S) (hD' : D'.surface.HasShape T S')
    {Φ : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΦ : ∀ i, Manifold.IsSupportedFamily (Ioo r 1 ×ˢ univ) (Φ i))
    (hmap : Shape.map (fun i => Φ i 1) S = S') (hpos : ∀ i p v, (i, p, v) ∈ S → 0 < p.1)
    (hI : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i p v, (i, p, v) ∈ S →
      (fderiv ℝ (Φ i τ) p v).1 = 0 → (fderiv ℝ (Φ i τ) p v).2.re ≠ 0) :
    A.totalMap D' = A.totalMap D := by
  refine DirectSum.linearMap_ext R fun d => LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, Theory.totalMap_of]
  exact A.of_evaluate_eq_of_shapeMove D D' hr (fun p _ => hb p) (fun p _ => hb' p) hD hD' hΦ hmap
    hpos hI d x

/-- A map that keeps the places and is constant in the place nearby keeps the vectors of the
disc. -/
theorem Shape.fderiv_shift {f : ℝ × ℂ → ℝ × ℂ} (hf : Differentiable ℝ f)
    (hz : ∀ q, (f q).2 = q.2) {p : ℝ × ℂ}
    (hloc : ∀ᶠ z in 𝓝 p.2, ∀ ρ, (f (ρ, z)).1 = (f (ρ, p.2)).1) (v : ℝ × ℂ) :
    fderiv ℝ f p v = (v.1 * deriv (fun ρ => (f (ρ, p.2)).1) p.1, v.2) := by
  set g : ℝ → ℝ := fun ρ => (f (ρ, p.2)).1
  have hg : HasDerivAt g (deriv g p.1) p.1 :=
    (((hf.fst).comp (differentiable_id.prodMk (differentiable_const p.2))) _).hasDerivAt
  have h : HasFDerivAt (fun q : ℝ × ℂ => (g q.1, q.2))
      (((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight (deriv g p.1)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℂ)) p := by
    refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
    refine (hg.hasFDerivAt.comp p hasFDerivAt_fst).congr_fderiv ?_
    ext <;> simp
  have hev : f =ᶠ[𝓝 p] fun q => (g q.1, q.2) := by
    filter_upwards [continuous_snd.continuousAt.eventually hloc] with q hq
    exact Prod.ext (hq q.1) (hz q)
  rw [(h.congr_of_eventuallyEq hev).fderiv]
  simp

/-- **Shifted shapes give equal maps.** -/
theorem Theory.totalMap_eq_of_timeShift (A : Theory.{v} R N)
    (D D' : Diagram (fun _ : Unit => K) K') {r : ℝ} (hr : 0 < r)
    (hb : ∀ x, (D.ball ()).toFun x = r • x) (hb' : ∀ x, (D'.ball ()).toFun x = r • x)
    {S S' : Shape m} (hD : D.surface.HasShape T S) (hD' : D'.surface.HasShape T S')
    {Φ : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΦ : ∀ i, Manifold.IsSupportedFamily (Ioo r 1 ×ˢ univ) (Φ i))
    (hz : ∀ i τ q, (Φ i τ q).2 = q.2)
    (hloc : ∀ i p v, (i, p, v) ∈ S →
      ∀ᶠ z in 𝓝 p.2, ∀ τ ρ, (Φ i τ (ρ, z)).1 = (Φ i τ (ρ, p.2)).1)
    (hmap : Shape.map (fun i => Φ i 1) S = S') (hpos : ∀ i p v, (i, p, v) ∈ S → 0 < p.1)
    (hI : ∀ i p v, (i, p, v) ∈ S → v.1 = 0 → v.2.re ≠ 0) :
    A.totalMap D' = A.totalMap D := by
  refine A.totalMap_eq_of_shapeMove D D' hr hb hb' hD hD' hΦ hmap hpos fun τ _ i p v hS => ?_
  have hd : Differentiable ℝ (Φ i τ) := ((hΦ i).contDiff τ).differentiable (by simp)
  have hf := Shape.fderiv_shift hd (hz i τ) ((hloc i p v hS).mono fun z hz' => hz' τ)
  rw [hf v]
  intro h0
  rcases mul_eq_zero.1 h0 with h | h
  · exact hI i p v hS h
  · have h1 := hf (1, 0)
    rw [h, mul_zero] at h1
    have h2 := ((hΦ i).bijective_fderiv τ p).1 (h1.trans (map_zero (fderiv ℝ (Φ i τ) p)).symm)
    simp at h2

/-- **A shift by a factor within a window.**  There is a family supported in the shell which
moves the radius alone, by amounts constant near each place where the cutoff is locally constant,
and which ends multiplying the radii near `[a, b]` by `c` over the places where the cutoff is `1`
and fixing those where it is `0`. -/
theorem Shape.exists_shift {r a b c : ℝ} (hr0 : 0 ≤ r) (hr : r < a) (hb : b < 1) (hc : 0 < c)
    (hra : r < c * a) (hb1 : c * b < 1) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) :
    ∃ Φ : ℝ → ℝ × ℂ → ℝ × ℂ, Manifold.IsSupportedFamily (Ioo r 1 ×ˢ univ) Φ ∧
      (∀ τ q, (Φ τ q).2 = q.2) ∧
      (∀ τ ρ z z', χ z = χ z' → (Φ τ (ρ, z)).1 = (Φ τ (ρ, z')).1) ∧
      (∀ τ q, χ q.2 = 0 → Φ τ q = q) ∧
      ∀ z, χ z = 1 → ∀ᶠ ρ in 𝓝ˢ (Icc a b), Φ 1 (ρ, z) = (c * ρ, z) := by
  set f : ℝ → ℝ → ℝ := fun s y => (1 + s * (c - 1)) * y
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 + s * (c - 1) := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | h1
    · linarith
    · nlinarith [mul_nonneg hs.1 hc.le]
  have hd : ∀ s y, HasDerivAt (f s) (1 + s * (c - 1)) y := fun s y => by
    have h := (hasDerivAt_id y).const_mul (1 + s * (c - 1))
    rw [mul_one] at h
    exact h
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := Manifold.exists_supportedFamily_extending
    (K := Icc a b) isCompact_Icc isOpen_univ (subset_univ _) (f := f)
    (by
      show ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (1 + q.1 * (c - 1)) * q.2) _
      exact ((contDiff_const.add (contDiff_fst.mul contDiff_const)).mul contDiff_snd).contDiffOn)
    (fun y _ => by simp [f]) (O := Ioo r 1) isOpen_Ioo (V := ∅) isOpen_empty
    (fun s y hy => hy.1.elim)
    (fun s hs x _ y _ h => mul_left_cancel₀ (hpos s hs).ne' h)
    (fun s hs y _ => by
      rw [(hd s y).hasFDerivAt.fderiv]
      refine ⟨fun u v huv => ?_, fun v => ⟨v / (1 + s * (c - 1)), ?_⟩⟩
      · simpa [(hpos s hs).ne'] using huv
      · simp [div_mul_cancel₀ _ (hpos s hs).ne'])
    (fun s hs y hy => .inl ⟨by
      calc r < min a (c * a) := lt_min hr hra
        _ ≤ (1 + s * (c - 1)) * a := by
          rcases le_total c 1 with h | h
          · refine (min_le_right _ _).trans (le_of_sub_nonneg ?_)
            have ha : 0 ≤ a := hr0.trans hr.le
            nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hs.2) (sub_nonneg.2 h)) ha]
          · refine (min_le_left _ _).trans (le_of_sub_nonneg ?_)
            have ha : 0 ≤ a := hr0.trans hr.le
            nlinarith [mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 h)) ha]
        _ ≤ f s y := mul_le_mul_of_nonneg_left hy.1 (hpos s hs).le, by
      calc f s y ≤ (1 + s * (c - 1)) * b := mul_le_mul_of_nonneg_left hy.2 (hpos s hs).le
        _ = (1 - s) * b + s * (c * b) := by ring
        _ < 1 := by
          rcases eq_or_lt_of_le hs.2 with rfl | h1
          · linarith
          · nlinarith [hs.1]⟩)
  have hloc : ∀ᶠ ρ in 𝓝ˢ (Icc a b), Θ 1 ρ = c * ρ := hev.mono fun ρ hρ => by
    rw [hρ 1, hτ1]; simp [f]
  have hzero : ∀ z ∉ tsupport χ, χ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  refine ⟨_, hΘ.fibre_fst hχ hχc (subset_univ _) hzero, fun _ _ => rfl,
    fun t ρ z z' h => by simp only [h], fun t q h => ?_, fun z hz => hloc.mono fun ρ hρ => ?_⟩
  · simp [h, hΘ.2.1]
  · simp [hz, hρ]

/-- **Shifted strands** are the strands of the paths read at the former radii. -/
theorem Shape.map_shift_strands {k : (Fin m → ℕ) × (Fin m → ℕ)} {Φ : Fin m → ℝ × ℂ → ℝ × ℂ}
    (hΦ : ∀ i, Differentiable ℝ (Φ i)) (hz : ∀ i q, (Φ i q).2 = q.2) (w : Strand k → ℝ → ℂ)
    (hw : ∀ a, Differentiable ℝ (w a)) (J : Set ℝ) (g g' : Strand k → ℝ → ℝ)
    (hg : ∀ a, Differentiable ℝ (g a)) (hg' : ∀ a, Differentiable ℝ (g' a))
    (hgg : ∀ a x, g' a (g a x) = x)
    (hmono : ∀ a, StrictMono (g a)) (hJ : ∀ a, g a '' J = J)
    (hloc : ∀ a, ∀ ρ ∈ J, ∀ᶠ z in 𝓝 (w a ρ), ∀ x, (Φ a.1 (x, z)).1 = g a x) :
    map Φ (strands k w J) = strands k (fun a x => w a (g' a x)) J := by
  have hdg : ∀ a x, 0 < deriv (g a) x ∧ deriv (g a) x * deriv (g' a) (g a x) = 1 := by
    intro a x
    have h := ((hg' a (g a x)).hasDerivAt.comp x (hg a x).hasDerivAt).unique
      (by rw [show g' a ∘ g a = id from funext (hgg a)]; exact hasDerivAt_id x :
        HasDerivAt (g' a ∘ g a) (1 : ℝ) x)
    refine ⟨lt_of_le_of_ne ((hmono a).monotone.deriv_nonneg) fun e => ?_, by linarith⟩
    rw [← e] at h
    simp at h
  have hdw : ∀ a x, deriv (fun y => w a (g' a y)) (g a x) =
      deriv (g' a) (g a x) • deriv (w a) x := fun a x => by
    have h1 : HasDerivAt (w a) (deriv (w a) x) (g' a (g a x)) := by
      rw [hgg]; exact (hw a x).hasDerivAt
    exact (h1.scomp (g a x) (hg' a (g a x)).hasDerivAt).deriv
  have key : ∀ a, ∀ ρ ∈ J, Φ a.1 (ρ, w a ρ) = (g a ρ, w a ρ) ∧
      ∀ v : ℝ × ℂ, fderiv ℝ (Φ a.1) (ρ, w a ρ) v = (v.1 * deriv (g a) ρ, v.2) := by
    intro a ρ hρ
    have h0 : ∀ x, (Φ a.1 (x, w a ρ)).1 = g a x := (hloc a ρ hρ).self_of_nhds
    refine ⟨Prod.ext (h0 ρ) (hz _ _), fun v => ?_⟩
    rw [Shape.fderiv_shift (hΦ a.1) (hz a.1) ((hloc a ρ hρ).mono fun z hz' x => by
      rw [hz' x, h0 x]) v, funext h0]
  ext q
  constructor
  · rintro ⟨_, ⟨a, ρ, hρ, s, hs, rfl⟩, rfl⟩
    obtain ⟨hp, hd⟩ := key a ρ hρ
    refine ⟨a, g a ρ, hJ a ▸ mem_image_of_mem _ hρ, s * deriv (g a) ρ,
      mul_pos hs (hdg a ρ).1, ?_⟩
    simp only [hd, hp, hdw, hgg]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · simp only [Prod.smul_fst, smul_eq_mul, mul_one]; ring
    · simp only [Prod.smul_snd, smul_smul]
      congr 1
      linear_combination (-s * a.direction) * (hdg a ρ).2
  · rintro ⟨a, x, hx, s, hs, rfl⟩
    obtain ⟨ρ, hρ, rfl⟩ := (hJ a).symm ▸ hx
    obtain ⟨hp, hd⟩ := key a ρ hρ
    refine ⟨_, ⟨a, ρ, hρ, s / deriv (g a) ρ, div_pos hs (hdg a ρ).1, rfl⟩, ?_⟩
    simp only [hd, hp, hdw, hgg]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
    · simp only [Prod.smul_fst, smul_eq_mul, mul_one]
      field_simp [(hdg a ρ).1.ne']
    · simp only [Prod.smul_snd, smul_smul]
      congr 1
      field_simp [(hdg a ρ).1.ne']
      linear_combination (-a.direction) * (hdg a ρ).2

end Lasagna

end
