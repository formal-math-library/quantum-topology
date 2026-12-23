/-
Coordinates of a surface about the axes of the plane: their sign, their lines, and their existence.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Plumbing
import Canon.Lemmas.FloerAnalysis.HS.SlideCrossings
import Canon.Lemmas.FloerAnalysis.SURG.TriangleBands
import Canon.Lemmas.FloerAnalysis.SURG.TriangleDiscs
import Canon.Lemmas.Manifold.Orientation.UniformSign

/-!
# Coordinates about two axes

Two circles of a Riemann surface that cross once are the axes of coordinates that are periodic in
both directions and positive.  A circle crosses an axis transversally where it so crosses the circle
that the axis covers.

## Main results

* `FurtherProofs.OpenBook.forall_signedArea_pos_or_neg`: coordinates on a connected set have one
  orientation.
* `FurtherProofs.OpenBook.signedArea_line_ne_zero`: transversality along a closed line.
* `FurtherProofs.OpenBook.exists_positive_plumbing`: the coordinates about two circles.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function Module HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (bandDeriv)

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The cross about the axes is connected. -/
theorem isPreconnected_cross {r : ℝ} (hr : 0 < r) : IsPreconnected (cross r) := by
  have hl : ∀ u : ℝ, (u, (0 : ℝ)) ∈ cross r ∧ ((0 : ℝ), u) ∈ cross r := fun u =>
    ⟨mem_cross.2 (Or.inr ⟨0, by simpa using hr⟩), mem_cross.2 (Or.inl ⟨0, by simpa using hr⟩)⟩
  refine isPreconnected_of_forall (0, 0) fun p hp => ?_
  rcases mem_cross.1 hp with h | h
  · refine ⟨{p.1} ×ˢ univ ∪ univ ×ˢ {0}, ?_, Or.inr ⟨trivial, rfl⟩, Or.inl ⟨rfl, trivial⟩,
      (isPreconnected_singleton.prod isPreconnected_univ).union (p.1, 0) ⟨rfl, trivial⟩
        ⟨trivial, rfl⟩ (isPreconnected_univ.prod isPreconnected_singleton)⟩
    rintro ⟨x, y⟩ (⟨rfl, -⟩ | ⟨-, rfl⟩)
    exacts [mem_cross.2 (Or.inl h), (hl x).1]
  · refine ⟨univ ×ˢ {p.2} ∪ {0} ×ˢ univ, ?_, Or.inr ⟨rfl, trivial⟩, Or.inl ⟨trivial, rfl⟩,
      (isPreconnected_univ.prod isPreconnected_singleton).union (0, p.2) ⟨trivial, rfl⟩
        ⟨rfl, trivial⟩ (isPreconnected_singleton.prod isPreconnected_univ)⟩
    rintro ⟨x, y⟩ (⟨-, rfl⟩ | ⟨rfl, -⟩)
    exacts [mem_cross.2 (Or.inr h), (hl y).2]

/-- **Coordinates on a connected set have one orientation.** -/
theorem forall_signedArea_pos_or_neg {A : ℝ × ℝ → S} {P : Set (ℝ × ℝ)} (hP : IsPreconnected P)
    (hA : ∀ p ∈ P, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ A p) :
    (∀ p ∈ P,
        0 < signedArea (bandDeriv A p ((1 : ℝ), (0 : ℝ))) (bandDeriv A p ((0 : ℝ), (1 : ℝ)))) ∨
      ∀ p ∈ P,
        signedArea (bandDeriv A p ((1 : ℝ), (0 : ℝ))) (bandDeriv A p ((0 : ℝ), (1 : ℝ))) < 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  have : IsManifold 𝓘(ℝ, ℂ) 1 S := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨oS, hoS⟩ := Diag.exists_complexPositive_orientation S
  set b : Basis (Fin 2) ℝ (ℝ × ℝ) := Basis.finTwoProd ℝ with hb
  have hn : finrank ℝ (ℝ × ℝ) = 2 := by simp
  set oP : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
    Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (b.reindex (finCongr hn.symm)).orientation
  have hdet : ∀ p, Complex.basisOneI.det (fun i => bandDeriv A p (b i)) =
      signedArea (bandDeriv A p ((1 : ℝ), (0 : ℝ))) (bandDeriv A p ((0 : ℝ), (1 : ℝ))) :=
    fun p => by
    rw [← det_basisOneI]
    refine congrArg _ (funext fun i => ?_)
    fin_cases i <;> simp [hb]
  have hne : ∀ p ∈ P,
      signedArea (bandDeriv A p ((1 : ℝ), (0 : ℝ))) (bandDeriv A p ((0 : ℝ), (1 : ℝ))) ≠ 0 :=
    fun p hp => Isotopy.signedArea_unit_ne_zero ((hA p hp).bijective_mfderiv (by simp)).1
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg oP oS (n := ∞) (by simp) hP hA with
    h | h
  · exact Or.inl fun p hp => (hne p hp).lt_or_gt.resolve_left fun hlt => (h p hp).not_neg <|
      Manifold.Orientation.preservesAt_neg_of_basis_det_neg hn Complex.finrank_real_complex b
        Complex.basisOneI rfl (hoS _) ((hdet p).symm ▸ hlt :)
  · exact Or.inr fun p hp => (hne p hp).lt_or_gt.resolve_right fun hgt =>
      (Manifold.Orientation.preservesAt_of_basis_det_pos hn Complex.finrank_real_complex b
        Complex.basisOneI rfl (hoS _) ((hdet p).symm ▸ hgt :)).not_neg (h p hp)

/-- **Transversality along a closed line of coordinates.**  A circle that crosses another one
crosses the line of coordinates that covers that other circle. -/
theorem signedArea_line_ne_zero [SigmaCompactSpace S] {A : ℝ × ℝ → S} {w : ℝ × ℝ} (hw : w ≠ 0)
    {T : ℝ} (hT : 0 < T)
    (hloc : ∀ s : ℝ, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ A (s • w))
    (hper : Periodic (fun s : ℝ => A (s • w)) T)
    (hinj : ∀ s t : ℝ, A (s • w) = A (t • w) → ∃ k : ℤ, s - t = k * T) {a b : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (hr : (range fun s : ℝ => A (s • w)) = range b)
    (htr : ∀ u v, a u = b v → (conj (velocity a u) * velocity b v).im ≠ 0) {θ s : ℝ}
    (e : a (Circle.exp θ) = A (s • w)) :
    signedArea (curveVelocity (fun φ => a (Circle.exp φ)) θ) (bandDeriv A (s • w) w) ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real _
  set κ : ℝ := T / (2 * π) with hκ'
  have hκ : 0 < κ := by positivity
  have hκT : κ * (2 * π) = T := by rw [hκ']; field_simp
  have hline : ∀ u : ℝ, (0 : ℝ × ℝ) + u • (κ • w) = (u * κ) • w := fun u => by
    rw [zero_add, smul_smul]
  set f : ℝ → S := fun u => A (0 + u • (κ • w)) with hf
  have hfp : Periodic f (2 * π) := fun u => by
    simp only [hf, hline, add_mul, mul_comm (2 * π) κ, hκT]
    exact hper _
  have hd : ∀ u, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) A (0 + u • (κ • w)) := fun u => by
    rw [hline]
    exact (hloc _).mdifferentiableAt (by simp)
  have hemb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Manifold.circleDescent f) := by
    refine Manifold.isSmoothEmbedding_circleDescent (by simp) (fun u => ?_) hfp (fun u h0 => ?_)
      fun u v huv => ?_
    · refine ContMDiffAt.comp u (g := A) ?_
        ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff u)
      simp only [hline]
      exact (hloc _).contMDiffAt
    · have h1 := curveVelocity_line (hd u)
      have h2 : curveVelocity f u = 0 := by
        rw [curveVelocity, h0]
        rfl
      rw [h2] at h1
      have hi := ((hloc (u * κ)).bijective_mfderiv (by simp)).1
      rw [← hline] at hi
      exact smul_ne_zero hκ.ne' hw (hi (h1.symm.trans (map_zero _).symm))
    · simp only [hf, hline] at huv
      obtain ⟨k, hk⟩ := hinj _ _ huv
      refine ⟨k, mul_right_cancel₀ hκ.ne' ?_⟩
      linear_combination hk - (k : ℝ) * hκT
  have hrange : range (Manifold.circleDescent f) = range b := by
    rw [← hr, ← Circle.exp_surjective.range_comp, comp_def]
    simp only [Manifold.circleDescent_exp hfp]
    simp only [hf, hline]
    exact (mul_right_surjective₀ hκ.ne').range_comp (fun s : ℝ => A (s • w))
  have hs : (0 : ℝ × ℝ) + (s / κ) • (κ • w) = s • w := by rw [hline, div_mul_cancel₀ _ hκ.ne']
  have hl := signedArea_ne_zero_of_line
    ((ha.contMDiff.comp contMDiff_circleExp).of_le (by simp))
    ((hemb.contMDiff.comp contMDiff_circleExp).of_le (by simp))
    (fun u v huv => HS.transverse_of_range_eq ha hb hemb hrange htr huv) (G := A) (x := 0)
    (w := κ • w) (fun u => Manifold.circleDescent_exp hfp u) (hd (s / κ)) (by rw [hs]; exact e)
  rw [hs] at hl
  refine fun h0 => hl ?_
  change signedArea _ (bandDeriv A (s • w) (κ • w)) = 0
  rw [map_smul]
  simp only [signedArea, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im] at h0 ⊢
  linear_combination κ * h0

/-- **Positive coordinates about two circles that cross once.** -/
theorem exists_positive_plumbing [CompactSpace S] {b c : Circle → S}
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {x : S}
    (hbc : range b ∩ range c = {x})
    (htr : ∀ u v, b u = c v → (conj (velocity b u) * velocity c v).im ≠ 0)
    {W : Set S} (hW : IsClosed W) (hbW : Disjoint (range b) W) (hcW : Disjoint (range c) W) :
    ∃ (A : ℝ × ℝ → S) (R : ℝ), 0 < R ∧ R < 1 / 2 ∧
      (∀ (p : ℝ × ℝ) (m n : ℤ), A (p.1 + m, p.2 + n) = A p) ∧
      (∀ p ∈ cross R, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ A p) ∧
      (∀ p ∈ cross R, ∀ q ∈ cross R, A p = A q →
        (∃ m : ℤ, p.1 - q.1 = m) ∧ ∃ n : ℤ, p.2 - q.2 = n) ∧
      (∀ p ∈ cross R,
        0 < signedArea (bandDeriv A p ((1 : ℝ), (0 : ℝ))) (bandDeriv A p ((0 : ℝ), (1 : ℝ)))) ∧
      (∀ p ∈ cross R, A p ∉ W) ∧
      (range fun u : ℝ => A (u, 0)) = range b ∧ (range fun v : ℝ => A (0, v)) = range c := by
  obtain ⟨Ψ, ε, hε, hper, hloc, hΨW, hinj, hΨb, hΨc⟩ :=
    FloerTheory.AbsoluteGrading.exists_plumbing hb hc hbc htr hW hbW hcW
  set L : ℝ → ℝ × ℝ → ℝ × ℝ := fun ρ p => (ρ * (2 * π * p.1), 2 * π * p.2) with hL
  set R : ℝ := min (ε / π) (1 / 4) with hR
  have hR0 : 0 < R := lt_min (by positivity) (by norm_num)
  have hπ := Real.pi_pos
  have hsin : ∀ {ρ u : ℝ}, ρ * ρ = 1 → (∃ m : ℤ, |u - m| < R) →
      |Real.sin (ρ * (2 * π * u) / 2)| < ε := by
    rintro ρ u hρ ⟨m, hm⟩
    have h0 : |Real.sin (π * u)| < ε := by
      rw [show π * u = π * (u - m) + m * π by ring, Real.sin_add_int_mul_pi, abs_mul, abs_zpow,
        abs_neg, abs_one, one_zpow, one_mul]
      refine Real.abs_sin_le_abs.trans_lt ?_
      rw [abs_mul, abs_of_pos hπ, mul_comm]
      exact (lt_div_iff₀ hπ).1 (hm.trans_le (min_le_left _ _))
    rcases mul_self_eq_one_iff.1 hρ with rfl | rfl
    · rwa [show 1 * (2 * π * u) / 2 = π * u by ring]
    · rwa [show -1 * (2 * π * u) / 2 = -(π * u) by ring, Real.sin_neg, abs_neg]
  have hcr : ∀ {ρ : ℝ}, ρ * ρ = 1 → ∀ p ∈ cross R, L ρ p ∈ FloerTheory.AbsoluteGrading.cross ε :=
    fun hρ p hp => (mem_cross.1 hp).imp (hsin hρ) fun h => by simpa using hsin (ρ := 1) (by simp) h
  have hE : ∀ {ρ : ℝ}, ρ * ρ = 1 → ∃ E : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, L ρ = E := fun {ρ} hρ =>
    ⟨(ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (ρ * (2 * π))
      (mul_ne_zero (left_ne_zero_of_mul_eq_one hρ) (by positivity)))).prodCongr
        (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (2 * π) (by positivity))),
      funext fun p => Prod.ext (by simp [L]; ring) (by simp [L]; ring)⟩
  have hA : ∀ {ρ : ℝ}, ρ * ρ = 1 → ∀ p ∈ cross R,
      IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (Ψ ∘ L ρ) p := fun {ρ} hρ p hp => by
    have h := hloc _ (hcr hρ p hp)
    obtain ⟨E, hE⟩ := hE hρ
    rw [hE] at h ⊢
    exact (E.toDiffeomorph.isLocalDiffeomorph p).comp _ _ h
  have h0 : ∀ u : ℝ, (u, (0 : ℝ)) ∈ cross R ∧ ((0 : ℝ), u) ∈ cross R := fun u =>
    ⟨mem_cross.2 (Or.inr ⟨0, by simpa using hR0⟩), mem_cross.2 (Or.inl ⟨0, by simpa using hR0⟩)⟩
  -- the sign of the first coordinate
  obtain ⟨ρ, hρ, hpos⟩ : ∃ ρ : ℝ, ρ * ρ = 1 ∧ ∀ p ∈ cross R,
      0 < signedArea (bandDeriv (Ψ ∘ L ρ) p ((1 : ℝ), (0 : ℝ)))
        (bandDeriv (Ψ ∘ L ρ) p ((0 : ℝ), (1 : ℝ))) := by
    by_contra! hno
    have hneg : ∀ {ρ : ℝ}, ρ * ρ = 1 → ρ * (2 * π * (2 * π)) *
        signedArea (bandDeriv Ψ 0 ((1 : ℝ), (0 : ℝ))) (bandDeriv Ψ 0 ((0 : ℝ), (1 : ℝ))) < 0 := by
      intro ρ hρ
      have h := (forall_signedArea_pos_or_neg (isPreconnected_cross hR0) (hA hρ)).resolve_left
        (fun h => by
          obtain ⟨p, hp, hle⟩ := hno ρ hρ
          exact (h p hp).not_ge hle) 0 (h0 0).1
      obtain ⟨E, hE'⟩ := hE hρ
      have h1 : L ρ 0 = 0 := by simp [L]
      have hd : bandDeriv (Ψ ∘ L ρ) 0 = (bandDeriv Ψ 0).comp (E : ℝ × ℝ →L[ℝ] ℝ × ℝ) := by
        rw [bandDeriv, hE', mfderiv_comp (0 : ℝ × ℝ) (by
          rw [← hE', h1]
          exact (h1 ▸ hloc _ (hcr hρ 0 (h0 0).1)).mdifferentiableAt (by simp))
          E.hasFDerivAt.hasMFDerivAt.mdifferentiableAt, E.hasFDerivAt.hasMFDerivAt.mfderiv,
          ← hE', h1]
        rfl
      rw [hd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        Isotopy.signedArea_map, ContinuousLinearEquiv.coe_coe, ← hE'] at h
      simpa [L, mul_assoc] using h
    have h1 := hneg (ρ := 1) (by simp)
    have h2 := hneg (ρ := -1) (by simp)
    linarith
  obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, (k : ℝ) = ρ ∧ k * k = 1 := by
    rcases mul_self_eq_one_iff.1 hρ with rfl | rfl
    exacts [⟨1, by simp, by simp⟩, ⟨-1, by simp, by simp⟩]
  have hsurj : ∀ {r : ℝ}, r ≠ 0 → ∀ f : ℝ → S, (range fun u => f (r * u)) = range f :=
    fun hr f => (mul_left_surjective₀ hr).range_comp f
  refine ⟨Ψ ∘ L ρ, R, hR0, (min_le_right _ _).trans_lt (by norm_num), fun p m n => ?_, hA hρ,
    fun p hp q hq e => ?_, hpos, fun p hp => hΨW _ (hcr hρ p hp), ?_, ?_⟩
  · rw [comp_apply, comp_apply, ← hper (L ρ p) _ ⟨k * m, n, rfl⟩]
    refine congrArg Ψ (Prod.ext ?_ ?_)
    · simp only [L, Prod.fst_add, Int.cast_mul, hk]
      ring
    · simp only [L, Prod.snd_add]
      ring
  · obtain ⟨m, n, h⟩ := hinj _ (hcr hρ p hp) _ (hcr hρ q hq) e
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [L, Prod.fst_sub, Prod.snd_sub] at h1 h2
    refine ⟨⟨-(k * m), mul_right_cancel₀ Real.two_pi_pos.ne' ?_⟩,
      -n, mul_right_cancel₀ Real.two_pi_pos.ne' ?_⟩
    · push_cast
      rw [hk]
      linear_combination (2 * π * (q.1 - p.1)) * hρ - ρ * h1
    · push_cast
      linear_combination -h2
  · rw [hΨb, ← hsurj (r := ρ * (2 * π)) (mul_ne_zero (left_ne_zero_of_mul_eq_one hρ)
      Real.two_pi_pos.ne') fun u => Ψ (u, 0)]
    simp [L, mul_assoc]
  · rw [hΨc, ← hsurj (r := 2 * π) Real.two_pi_pos.ne' fun u => Ψ (0, u)]
    simp [L]

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
