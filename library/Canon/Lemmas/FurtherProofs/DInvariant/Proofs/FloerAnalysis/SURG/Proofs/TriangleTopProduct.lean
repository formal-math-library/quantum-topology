import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopLenses
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopRegions
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopValues
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SURG.Proofs.TriangleModelsAssembly

/-!
# The product of the tops

Each corner of the torus gives with the tunnels one domain at the three tops.  A class of index
zero at the two tops with a domain without negative values has on the torus the values of one of
them; a periodic class of the first pair makes its jumps across the middle circles equal to those
of that one, so the two differ by a class of index zero of the first and third family from the
third top, which ends there.  The values in the lenses are then forced to be zero by four signs
in every tunnel.  So the domains are these two at the third top and none elsewhere.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame.IsSmall.eq_topThird_and_eqOn`: the
  domains.
* `FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame.IsSmall.hasEvenTriangles_tops`:
  the lists are even. -/

open scoped Manifold ContDiff Topology Real

open Set Function Manifold HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery _root_.FloerAnalysis.Surgery.TriangleFrame

open FurtherProofs.DInvariant

open FloerAnalysis.Isotopy (waveTriangle wave)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A point off the circles of two families is off the curves. -/
theorem mem_offCurves_of_notMem_ranges {d : ℕ} {a b : Fin d → Circle → S} {p : S}
    (ha : ∀ k, p ∉ range (a k)) (hb : ∀ k, p ∉ range (b k)) :
    p ∈ offCurves (range ∘ a) (range ∘ b) := by
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists]
  exact ⟨ha, hb⟩

namespace TopRegions

variable {σ : ℝ} {m : ℤ} {c : ℝ} (T : F.TopRegions hε hε' σ m c)

/-- A point of a band in a region lies above the core and the third graph, below the middle. -/
theorem band_mem_spec (hε4 : ε < 1 / 4) (hr' : ε ≤ F.radius) (hσmc : Surgery.IsCorner σ m c)
    {i : Fin t} {u y : ℝ}
    (hy : |y| < 1) {k : Fin (t + 1)} (h : F.band i (u, y) ∈ T.K k) :
    0 ≤ y ∧ y ≤ ε * Real.sin u ∧ 2 * ε * Real.sin (u - π / 3) ≤ y := by
  induction k using Fin.lastCases with
  | last =>
    obtain ⟨p, hp, he⟩ := T.subset_torus h
    by_cases hr : squeezePair ε p ∈ cross F.radius
    · exact absurd he.symm (F.band_ne_squeezedTorus i (x := (u, y)) hy hr)
    · exact absurd (squeezePair_mem_cross hε (by linarith)
        (mem_bands_of_mem_cornerTriangle hσmc hp)) hr
  | cast j =>
    obtain ⟨p, hp, he⟩ := T.subset_band j h
    have hp1 : |p.2| < 1 := by linarith [(abs_le_of_mem_waveTriangle hε (by linarith) hp).2]
    obtain rfl := F.band_disjoint j i p (u, y) hp1 hy he
    obtain ⟨h2, l, hl⟩ := (F.isBand j).injective p (u, y) hp1 hy he
    obtain ⟨-, hlo, hhi⟩ := hp
    simp only at h2 hl
    have hsin : Real.sin p.1 = Real.sin u := by
      rw [show p.1 = u + l * (2 * π) by linarith, Real.sin_add_int_mul_two_pi]
    have hsin' : Real.sin (p.1 - π / 3) = Real.sin (u - π / 3) := by
      rw [show p.1 - π / 3 = u - π / 3 + l * (2 * π) by linarith, Real.sin_add_int_mul_two_pi]
    have hw : wave (ε, 0) p.1 = ε * Real.sin u := by simp [wave, hsin]
    rw [hw, h2] at hhi
    rw [h2] at hlo
    refine ⟨(le_max_left _ _).trans hlo, hhi, ?_⟩
    have := (le_max_right _ _).trans hlo
    rwa [wave_third, hsin'] at this

end TopRegions

/-- A point of the open square in the squeezed coordinates in a region lies in the triangle of its
corner. -/
theorem TopRegions.squeezedTorus_mem_spec {σ : ℝ} {m : ℤ} {c : ℝ}
    (T : F.TopRegions hε hε' σ m c) (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius)
    (hσmc : Surgery.IsCorner σ m c) {p : ℝ × ℝ} (h₁ : p.1 ∈ Ioo (0 : ℝ) 1) (h₂ : p.2 ∈ Ioo (0 : ℝ)
        1)
    (hp : squeezePair ε p ∈ cross F.radius) {k : Fin (t + 1)}
    (h : F.squeezedTorus ε p ∈ T.K k) :
    σ = -1 ∧ p.1 + p.2 ≤ 3 / 10 ∨ σ = 1 ∧ 13 / 10 ≤ p.1 + p.2 := by
  induction k using Fin.lastCases with
  | cast j =>
    obtain ⟨r, hr', he⟩ := T.subset_band j h
    exact absurd he (F.band_ne_squeezedTorus j (x := r)
      (by linarith [(abs_le_of_mem_waveTriangle hε (by linarith) hr').2]) hp)
  | last =>
    obtain ⟨x, hx, he⟩ := T.subset_torus h
    obtain ⟨⟨a, ha⟩, b, hb⟩ := F.squeezedTorus_injective hε hε'
      (squeezePair_mem_cross hε (by linarith [F.radius_pos])
        (mem_bands_of_mem_cornerTriangle hσmc hx))
      hp he
    obtain ⟨w, ⟨hw1, hw2, hw3⟩, rfl⟩ := hx
    rcases hσmc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp only [Surgery.cornerCoord, Int.cast_zero, Int.cast_one] at ha hb
    · have ea : (a : ℝ) = 0 := eq_zero_of_intCast (x := (a : ℝ))
        (by rw [← ha, abs_lt]; constructor <;> linarith [h₁.1, h₁.2]) rfl
      have eb : (b : ℝ) = 0 := eq_zero_of_intCast (x := (b : ℝ))
        (by rw [← hb, abs_lt]; constructor <;> linarith [h₂.1, h₂.2]) rfl
      exact Or.inl ⟨rfl, by linarith⟩
    · have ea : (a : ℝ) = 0 := eq_zero_of_intCast (x := (a : ℝ))
        (by rw [← ha, abs_lt]; constructor <;> linarith [h₁.1, h₁.2]) rfl
      have eb : (b : ℝ) = 0 := eq_zero_of_intCast (x := (b : ℝ))
        (by rw [← hb, abs_lt]; constructor <;> linarith [h₂.1, h₂.2]) rfl
      exact Or.inr ⟨rfl, by linarith⟩

namespace IsSmall

variable [RiemannSurface S] [Nonempty S] {Q K : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε16 : ε < 1 / 16) (hεr : ε ≤ F.radius / 2)
  (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

include h

omit [RiemannSurface S] [Nonempty S] in
/-- The sample points on the torus: off the families, each outside the other triangle. -/
theorem samples (hε16 : ε < 1 / 16) :
    F.squeezedTorus ε (1 / 10, 1 / 10) ∉ F.upperSet hε hε' ∧
    F.squeezedTorus ε (7 / 10, 7 / 10) ∉ F.upperSet hε hε' ∧
    (∀ T : F.TopRegions hε hε' 1 ((1 : ℤ) : ℝ) (7 / 10), ∀ k,
      F.squeezedTorus ε (1 / 10, 1 / 10) ∉ T.K k) ∧
    ∀ T : F.TopRegions hε hε' (-1) ((0 : ℤ) : ℝ) (3 / 10), ∀ k,
      F.squeezedTorus ε (7 / 10, 7 / 10) ∉ T.K k := by
  have c₁ : squeezePair ε ((1 / 10, 1 / 10) : ℝ × ℝ) ∈ cross F.radius :=
    squeezePair_mem_cross_of_sides hε h.le_radius (Or.inl ⟨by norm_num, by norm_num⟩)
  have c₂ : squeezePair ε ((7 / 10, 7 / 10) : ℝ × ℝ) ∈ cross F.radius :=
    squeezePair_mem_cross_of_sides hε h.le_radius (Or.inr (Or.inl ⟨by norm_num, by norm_num⟩))
  refine ⟨fun e => ?_, fun e => ?_, fun T k e => ?_, fun T k e => ?_⟩
  · exact notMem_curves_of_square ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num) (by norm_num)
      ((F.squeezedTorus_mem_upperSet_iff hε (by linarith) h.le_radius c₁).1 e)
  · exact notMem_curves_of_square ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (by norm_num) (by norm_num)
      ((F.squeezedTorus_mem_upperSet_iff hε (by linarith) h.le_radius c₂).1 e)
  · rcases T.squeezedTorus_mem_spec (by linarith) h.le_radius (Or.inr ⟨rfl, rfl, rfl⟩)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ c₁ e with ⟨hσ, -⟩ | ⟨-, hsum⟩
    · norm_num at hσ
    · norm_num at hsum
  · rcases T.squeezedTorus_mem_spec (by linarith) h.le_radius (Or.inl ⟨rfl, rfl, rfl⟩)
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ c₂ e with ⟨-, hsum⟩ | ⟨hσ, -⟩
    · norm_num at hsum
    · norm_num at hσ

include hε16 hεr hS hc

/-- **The domains at the two tops.**  Given the two at the third top, a class of index zero at the
two tops that avoids the basepoint and has no negative values ends at the third top and has the
domain of one of them. -/
theorem eq_topThird_and_eqOn
    {T₁ : F.TopRegions hε hε' (-1) ((0 : ℤ) : ℝ) (3 / 10)}
    {T₂ : F.TopRegions hε hε' 1 ((1 : ℤ) : ℝ) (7 / 10)}
    {f₁ f₂ : S → ℤ}
    {ψ₁ ψ₂ : TriangleClass (HeegaardFloer.torus (range ∘ F.meridianSystem))
      (HeegaardFloer.torus (range ∘ F.middleSystem hε hε'))
      (HeegaardFloer.torus (range ∘ F.longitudeSystem ε))
      (F.topFirst ε) (F.topSecond ε) F.topThird}
    (hμ₁ : IsTriangleIndex (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε')
      (range ∘ F.longitudeSystem ε) ψ₁ 0)
    (hμ₂ : IsTriangleIndex (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε')
      (range ∘ F.longitudeSystem ε) ψ₂ 0)
    (hf₁ : HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
      (F.topFirst ε) (F.topSecond ε) F.topThird f₁)
    (hf₂ : HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
      (F.topFirst ε) (F.topSecond ε) F.topThird f₂)
    (hp₁ : ∀ p ∉ F.upperSet hε hε', 0 ≤ f₁ p ∧ ((∀ k, p ∉ T₁.K k) → f₁ p = 0) ∧
      ∀ n, IsTriangleMultiplicity p ψ₁ n ↔ n = f₁ p)
    (hp₂ : ∀ p ∉ F.upperSet hε hε', 0 ≤ f₂ p ∧ ((∀ k, p ∉ T₂.K k) → f₂ p = 0) ∧
      ∀ n, IsTriangleMultiplicity p ψ₂ n ↔ n = f₂ p)
    {v : SymmetricProductSpace S (t + 1)}
    (hv : v ∈ HeegaardFloer.torus (range ∘ F.meridianSystem) ∩
      HeegaardFloer.torus (range ∘ F.longitudeSystem ε))
    {ψ : TriangleClass (HeegaardFloer.torus (range ∘ F.meridianSystem))
      (HeegaardFloer.torus (range ∘ F.middleSystem hε hε'))
      (HeegaardFloer.torus (range ∘ F.longitudeSystem ε)) (F.topFirst ε) (F.topSecond ε) v}
    (hμ : IsTriangleIndex (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε')
      (range ∘ F.longitudeSystem ε) ψ 0)
    {g : S → ℤ}
    (hg : HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
      (F.topFirst ε) (F.topSecond ε) v g)
    (hgw : g F.base = 0) (hnn : ∀ p ∉ F.upperSet hε hε', 0 ≤ g p)
    (hmult : ∀ p ∉ F.upperSet hε hε', IsTriangleMultiplicity p ψ (g p)) :
    v = F.topThird ∧ f₁ (F.squeezedTorus ε (1 / 10, 1 / 10)) = 1 ∧
      f₂ (F.squeezedTorus ε (7 / 10, 7 / 10)) = 1 ∧
      ((∀ p ∉ F.upperSet hε hε', g p = f₁ p) ∨ ∀ p ∉ F.upperSet hε hε', g p = f₂ p) := by
  classical
  have : CompactSpace S := hS.compactSpace
  have hε2 : ε < 1 / 2 := by linarith
  have hε8 : ε < 1 / 8 := by linarith
  have hr := h.le_radius
  have ha := F.isCurveFamily_meridianSystem
  have hb := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_middleSystem hε (by linarith) hr)
    (F.disjoint_middleSystem hε (by linarith) hr)
  have hcc := Diag.isCurveFamily_of_isSmoothEmbedding
    (F.isSmoothEmbedding_longitudeSystem hε h.lt_half) (F.disjoint_longitudeSystem hε h.lt_half)
  have hab := h.crosses 1 2 (by decide)
  have hbc := h.crosses 2 3 (by decide)
  have hac := h.crosses 1 3 (by decide)
  have hoff : ∀ {p}, (∀ k, p ∉ range (F.meridianSystem k)) →
      (∀ k, p ∉ range (F.middleSystem hε hε' k)) → (∀ k, p ∉ range (F.longitudeSystem ε k)) →
      p ∉ F.upperSet hε hε' := fun {p} h₁ h₂ h₃ e => by
    rcases e with (e | e) | e
    exacts [(mem_iUnion.1 e).elim h₁, (mem_iUnion.1 e).elim h₂, (mem_iUnion.1 e).elim h₃]
  have hbase : F.base ∉ F.upperSet hε hε' := fun e => by
    obtain ⟨-, n₁, n₂, n₃⟩ := h.base_notMem
    rcases e with (e | e) | e
    exacts [n₁ e, n₂ e, n₃ e]
  have hbase₁ : f₁ F.base = 0 := (hp₁ _ hbase).2.1 fun k =>
    T₁.base_notMem (by linarith) hr (Or.inl ⟨rfl, rfl, rfl⟩) k
  have hbase₂ : f₂ F.base = 0 := (hp₂ _ hbase).2.1 fun k =>
    T₂.base_notMem (by linarith) hr (Or.inr ⟨rfl, rfl, rfl⟩) k
  -- the values on the two triangles
  obtain ⟨hs₁, hs₂, hsT₂, hsT₁⟩ := h.samples hε16
  obtain ⟨θ₀, hθa, hθc, J₁, J₂, hJ₁, hrel⟩ := exists_torusFactors (F := F) (hε' := hε') hr hε8
  have r₁ := hrel hf₁ hbase₁
  have r₂ := hrel hf₂ hbase₂
  have rg := hrel hg hgw
  set A := F.squeezedTorus ε (1 / 10, 1 / 10)
  set B := F.squeezedTorus ε (7 / 10, 7 / 10)
  rw [(hp₁ _ hs₂).2.1 (hsT₁ T₁), zero_mul, sub_zero] at r₁
  rw [(hp₂ _ hs₁).2.1 (hsT₂ T₂), zero_mul, zero_sub, neg_inj] at r₂
  have ha₁ : f₁ A = 1 ∧ J₁ = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one r₁ with e | e
    · exact ⟨e, by rw [e, one_mul] at r₁; exact r₁⟩
    · linarith [(hp₁ _ hs₁).1]
  have hb₂ : f₂ B = 1 ∧ J₂ = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one r₂ with e | e
    · exact ⟨e, by rw [e, one_mul] at r₂; exact r₂⟩
    · linarith [(hp₂ _ hs₂).1]
  rw [ha₁.2, hb₂.2] at rg
  -- the domain with the same value at the first
  have main : ∀ {σ : ℝ} {m : ℤ} {c : ℝ}, Surgery.IsCorner σ m c → ∀ (T : F.TopRegions hε hε' σ m c)
      (ψ₀ : TriangleClass (HeegaardFloer.torus (range ∘ F.meridianSystem))
        (HeegaardFloer.torus (range ∘ F.middleSystem hε hε'))
        (HeegaardFloer.torus (range ∘ F.longitudeSystem ε))
        (F.topFirst ε) (F.topSecond ε) F.topThird) (f : S → ℤ),
      IsTriangleIndex (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε')
        (range ∘ F.longitudeSystem ε) ψ₀ 0 →
      HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
        (F.topFirst ε) (F.topSecond ε) F.topThird f →
      (∀ p ∉ F.upperSet hε hε', 0 ≤ f p ∧ ((∀ k, p ∉ T.K k) → f p = 0) ∧
        ∀ n, IsTriangleMultiplicity p ψ₀ n ↔ n = f p) →
      f A = g A → v = F.topThird ∧ ∀ p ∉ F.upperSet hε hε', g p = f p := by
    intro σ m c hσmc T ψ₀ f hμ₀ hf hpf hAeq
    have hfw : f F.base = 0 := (hpf _ hbase).2.1 fun k =>
      T.base_notMem (by linarith) hr hσmc k
    set n : Fin t → ℤ := fun i =>
      (f (F.band i (π / 6, ε / 4)) - f (F.band i (π / 6, 3 * ε / 4))) -
        (g (F.band i (π / 6, ε / 4)) - g (F.band i (π / 6, 3 * ε / 4))) with hn
    obtain ⟨φπ, fπ, hfπ, hμπ, hπw, hπband, hπout⟩ :=
      h.exists_periodicClass_topFirst hε16 hεr hS hc n
    have hμ' := Polygon.isTriangleIndex_spliceFirst ha hb hcc hab hbc hac hμπ hμ
    have hF : HS.IsTriangleMultiplicities F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) (spliceFirst φπ ψ) (fπ + g) := fun p h₁ h₂ h₃ =>
      isTriangleMultiplicity_spliceFirst (a := range ∘ F.meridianSystem)
        (b := range ∘ F.middleSystem hε hε') (c := range ∘ F.longitudeSystem ε) h₁ h₂ h₃
        ((hfπ p (mem_offCurves_of_notMem_ranges h₁ h₂) _).2 rfl) (hmult p (hoff h₁ h₂ h₃))
    have hf₀ : HS.IsTriangleMultiplicities F.meridianSystem (F.middleSystem hε hε')
        (F.longitudeSystem ε) ψ₀ f := fun p h₁ h₂ h₃ =>
      ((hpf p (hoff h₁ h₂ h₃)).2.2 _).2 rfl
    have hπtorus : ∀ {p : ℝ × ℝ}, squeezePair ε p ∈ cross F.radius →
        fπ (F.squeezedTorus ε p) = 0 := fun hp =>
      hπout _ fun i x hx => F.band_ne_squeezedTorus i hx hp
    -- equal jumps
    have hjump : ∀ k, ∃ θ j, (∀ i, F.middleSystem hε hε' k (Circle.exp θ) ∉
          range (F.meridianSystem i)) ∧
        (∀ i, F.middleSystem hε hε' k (Circle.exp θ) ∉ range (F.longitudeSystem ε i)) ∧
        HasJump (fπ + g) (F.middleSystem hε hε' k) θ j ∧
        HasJump f (F.middleSystem hε hε' k) θ j := by
      refine Fin.lastCases ?_ fun i => ?_
      · obtain ⟨j, hj⟩ := HS.exists_hasJump_second ha hb hcc hF hθa hθc
        obtain ⟨j₀, hj₀⟩ := HS.exists_hasJump_second ha hb hcc hf₀ hθa hθc
        have e := hJ₁ _ (g A) 0 j (fun p q₁ q₂ q₃ => by
            rw [Pi.add_apply, hπtorus (squeezePair_mem_cross_of_sides hε hr
              (Or.inl ⟨q₁.le, by linarith⟩)), zero_add]
            exact (eq_of_isTriangleDomain_torus hr hε8 hg).1 q₁ q₂ q₃)
          (fun p q₁ q₁' q₂ q₂' q₃ => by
            rw [Pi.add_apply, hπtorus (squeezePair_mem_cross_of_sides hε hr
              (Or.inl ⟨q₁.le, q₁'⟩)), zero_add]
            exact ((eq_of_isTriangleDomain_torus hr hε8 hg).2.2.1 q₁ q₁' q₂ q₂' q₃).trans hgw) hj
        have e₀ := hJ₁ _ (f A) 0 j₀
          (fun p q₁ q₂ q₃ => (eq_of_isTriangleDomain_torus hr hε8 hf).1 q₁ q₂ q₃)
          (fun p q₁ q₁' q₂ q₂' q₃ =>
            ((eq_of_isTriangleDomain_torus hr hε8 hf).2.2.1 q₁ q₁' q₂ q₂' q₃).trans hfw) hj₀
        refine ⟨θ₀, j, hθa, hθc, hj, ?_⟩
        rw [e, ← hAeq, ← e₀]
        exact hj₀
      · obtain ⟨hia, hic, J, hJ⟩ := exists_bandFactor (F := F) (hε' := hε') hr hε2 i
        obtain ⟨j, hj⟩ := HS.exists_hasJump_second ha hb hcc hF hia hic
        obtain ⟨j₀, hj₀⟩ := HS.exists_hasJump_second ha hb hcc hf₀ hia hic
        have hs : ∀ u ∈ Ioo 0 (π / 3), 0 < Real.sin u ∧ Real.sin u ≤ 1 := fun u hu =>
          ⟨Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos]), Real.sin_le_one u⟩
        have e := hJ _ (n i + g (F.band i (π / 6, ε / 4)))
          (g (F.band i (π / 6, 3 * ε / 4))) j (fun u hu w w₁ w₂ => by
            rw [Pi.add_apply, hπband i u w (abs_lt.2 ⟨by linarith,
                by nlinarith [(hs u hu).2]⟩), if_pos ⟨w₁, w₂⟩,
              (eq_of_isTriangleDomain_band hr hε2 hg i hu).1 w₁ w₂])
          (fun u hu w w₁ w₂ => by
            have hpos := mul_pos hε (hs u hu).1
            rw [Pi.add_apply, hπband i u w (abs_lt.2 ⟨by linarith, w₂⟩),
              if_neg fun e => by linarith [e.2], if_neg fun e => by linarith [e.2],
              zero_add, (eq_of_isTriangleDomain_band hr hε2 hg i hu).2 w₁ w₂]) hj
        have e₀ := hJ _ (f (F.band i (π / 6, ε / 4))) (f (F.band i (π / 6, 3 * ε / 4))) j₀
          (fun u hu w w₁ w₂ => (eq_of_isTriangleDomain_band hr hε2 hf i hu).1 w₁ w₂)
          (fun u hu w w₁ w₂ => (eq_of_isTriangleDomain_band hr hε2 hf i hu).2 w₁ w₂) hj₀
        refine ⟨π / 4, j, hia, hic, hj, ?_⟩
        rw [show j = j₀ by rw [e, e₀, hn]; ring]
        exact hj₀
    obtain ⟨φ, hμφ, hφ⟩ := HS.exists_class_difference_second ha hb hcc hab hbc hac
      (F.topFirst_mem hε hε').1 (F.topFirst_mem hε hε').2 (F.topSecond_mem hε hε').1
      (F.topSecond_mem hε hε').2 (F.topThird_mem ε).1 (F.topThird_mem ε).2 hv.1 hv.2 hμ₀ hμ'
      hf₀ hF hjump
    obtain ⟨D, hD⟩ := exists_isDomain φ
    have hDval : ∀ p ∉ F.upperSet hε hε', D p = fπ p + g p - f p := fun p hp => by
      have h₁ : ∀ k, p ∉ range (F.meridianSystem k) := fun k e =>
        hp (Or.inl (Or.inl (mem_iUnion.2 ⟨k, e⟩)))
      have h₂ : ∀ k, p ∉ range (F.middleSystem hε hε' k) := fun k e =>
        hp (Or.inl (Or.inr (mem_iUnion.2 ⟨k, e⟩)))
      have h₃ : ∀ k, p ∉ range (F.longitudeSystem ε k) := fun k e =>
        hp (Or.inr (mem_iUnion.2 ⟨k, e⟩))
      exact ((hD p (mem_offCurves_of_notMem_ranges h₁ h₃) _).1 (hφ p h₁ h₂ h₃)).symm
    obtain ⟨hvtop, μd, hband, hout⟩ := h.exists_domain_topThird hε16 hS hc hv hμφ (by simp) hD
      (by rw [hDval _ hbase, hπw, hgw, hfw]; ring)
    have hoff₁₃ : ∀ {p}, p ∉ F.upperSet hε hε' →
        p ∈ offCurves (range ∘ F.meridianSystem) (range ∘ F.longitudeSystem ε) := fun hp =>
      mem_offCurves_of_notMem_ranges (fun k e => hp (Or.inl (Or.inl (mem_iUnion.2 ⟨k, e⟩))))
        fun k e => hp (Or.inr (mem_iUnion.2 ⟨k, e⟩))
    have key : ∀ i u y, |y| < 1 → F.band i (u, y) ∉ F.upperSet hε hε' →
        g (F.band i (u, y)) = f (F.band i (u, y)) +
          (if 0 < y ∧ y < 2 * ε * Real.sin (u - π / 3) then μd i
            else if 2 * ε * Real.sin (u - π / 3) < y ∧ y < 0 then -μd i else 0) -
          (if 0 < y ∧ y < ε * Real.sin u then n i
            else if ε * Real.sin u < y ∧ y < 0 then -n i else 0) := fun i u y hy hp => by
      rw [← hband i u y hy (hoff₁₃ hp), ← hπband i u y hy, hDval _ hp]
      ring
    -- four signs
    have hzero : ∀ i, μd i = 0 ∧ n i = 0 := by
      intro i
      have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      have h31 : 1 < √3 ∧ √3 < 2 := ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num),
        (Real.sqrt_lt' two_pos).2 (by norm_num)⟩
      have v₁ : Real.sin (7 * π / 6) = -(1 / 2) := by
        rw [show 7 * π / 6 = π / 6 + π by ring, Real.sin_add_pi, Real.sin_pi_div_six]
      have v₁' : Real.sin (7 * π / 6 - π / 3) = 1 / 2 := by
        rw [show 7 * π / 6 - π / 3 = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
      have v₂ : Real.sin (2 * π / 3) = √3 / 2 := by
        rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
      have v₂' : Real.sin (2 * π / 3 - π / 3) = √3 / 2 := by
        rw [show 2 * π / 3 - π / 3 = π / 3 by ring, Real.sin_pi_div_three]
      have v₃ : Real.sin (π - π / 3) = √3 / 2 := by
        rw [Real.sin_pi_sub, Real.sin_pi_div_three]
      have v₄ : Real.sin (11 * π / 6) = -(1 / 2) := by
        rw [show 11 * π / 6 = -(π / 6) + 2 * π by ring, Real.sin_add_two_pi, Real.sin_neg,
          Real.sin_pi_div_six]
      have v₄' : Real.sin (11 * π / 6 - π / 3) = -1 := by
        rw [show 11 * π / 6 - π / 3 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
      have sample : ∀ u y, |y| < 1 → y ≠ 0 → y ≠ ε * Real.sin u →
          y ≠ 2 * ε * Real.sin (u - π / 3) →
          (y < 0 ∨ y < 2 * ε * Real.sin (u - π / 3) ∨ ε * Real.sin u < y) →
          0 ≤ (if 0 < y ∧ y < 2 * ε * Real.sin (u - π / 3) then μd i
              else if 2 * ε * Real.sin (u - π / 3) < y ∧ y < 0 then -μd i else 0) -
            (if 0 < y ∧ y < ε * Real.sin u then n i
              else if ε * Real.sin u < y ∧ y < 0 then -n i else 0) := by
        intro u y hy h₀ hm hl hK
        have hp : F.band i (u, y) ∉ F.upperSet hε hε' := fun e => by
          rcases (band_mem_upperSet_iff hr hε2 i hy).1 e with e | e | e
          exacts [h₀ e, hm e, hl e]
        have hzero : f (F.band i (u, y)) = 0 := (hpf _ hp).2.1 fun k e => by
          obtain ⟨s₁, s₂, s₃⟩ := T.band_mem_spec (by linarith) hr hσmc hy e
          rcases hK with hK | hK | hK <;> linarith
        have := hnn _ hp
        rw [key i u y hy hp, hzero] at this
        linarith
      have sA := sample (7 * π / 6) (-(ε / 4))
        (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) (by linarith)
        (by rw [v₁]; linarith) (by rw [v₁']; linarith) (Or.inl (by linarith))
      rw [v₁, v₁', if_neg (fun e => by linarith [e.1]), if_neg (fun e => by linarith [e.1]),
        if_neg (fun e => by linarith [e.1]), if_pos ⟨by linarith, by linarith⟩] at sA
      have sB := sample (2 * π / 3) (ε / 2)
        (by rw [abs_of_pos (by linarith)]; linarith) (by linarith)
        (by rw [v₂]; nlinarith) (by rw [v₂']; nlinarith) (Or.inr (Or.inl (by rw [v₂']; nlinarith)))
      rw [v₂, v₂', if_pos ⟨by linarith, by nlinarith⟩, if_pos ⟨by linarith, by nlinarith⟩] at sB
      have sC := sample π ε (by rw [abs_of_pos hε]; linarith) hε.ne'
        (by rw [Real.sin_pi, mul_zero]; exact hε.ne') (by rw [v₃]; nlinarith)
        (Or.inr (Or.inr (by rw [Real.sin_pi, mul_zero]; exact hε)))
      rw [v₃, Real.sin_pi, mul_zero, if_pos ⟨hε, by nlinarith⟩,
        if_neg (fun e => by linarith [e.2]), if_neg (fun e => by linarith [e.2])] at sC
      have sD := sample (11 * π / 6) (-ε) (by rw [abs_neg, abs_of_pos hε]; linarith)
        (by linarith) (by rw [v₄]; linarith) (by rw [v₄']; linarith) (Or.inl (by linarith))
      rw [v₄, v₄', if_neg (fun e => by linarith [e.1]), if_pos ⟨by linarith, by linarith⟩,
        if_neg (fun e => by linarith [e.1]), if_neg (fun e => by linarith [e.1])] at sD
      constructor <;> omega
    refine ⟨hvtop, fun p hp => ?_⟩
    by_cases hpb : ∃ i, ∃ x : ℝ × ℝ, |x.2| < 1 ∧ F.band i x = p
    · obtain ⟨i, ⟨u, y⟩, hy, rfl⟩ := hpb
      rw [key i u y hy hp, (hzero i).1, (hzero i).2]
      simp
    · have hne : ∀ i (x : ℝ × ℝ), |x.2| < 1 → F.band i x ≠ p := fun i x hx e =>
        hpb ⟨i, x, hx, e⟩
      have e := hout p (hoff₁₃ hp) hne
      rw [hDval _ hp, hπout p hne] at e
      linarith
  have hgA : g A = 1 ∨ g A = 0 := by
    have := hnn A hs₁
    have := hnn B hs₂
    omega
  rcases hgA with e | e
  · obtain ⟨hvt, he⟩ := main (Or.inl ⟨rfl, rfl, rfl⟩) T₁ ψ₁ f₁ hμ₁ hf₁ hp₁ (ha₁.1.trans e.symm)
    exact ⟨hvt, ha₁.1, hb₂.1, Or.inl he⟩
  · obtain ⟨hvt, he⟩ := main (Or.inr ⟨rfl, rfl, rfl⟩) T₂ ψ₂ f₂ hμ₂ hf₂ hp₂
      (((hp₂ _ hs₁).2.1 (hsT₂ T₂)).trans e.symm)
    exact ⟨hvt, ha₁.1, hb₂.1, Or.inr he⟩

/-- **The triangles at the tops form even lists**: two domains at the third top, none elsewhere,
when the test sets off the regions of either corner are counted oddly. -/
theorem hasEvenTriangles_tops (Δ : MultiAnalyticData (F.quadruple h hS hc))
    (hodd : ∀ {σ : ℝ} {m : ℤ} {c : ℝ}, Surgery.IsCorner σ m c → ∀ T : F.TopRegions hε hε' σ m c,
      HasOddCountAt Δ 1 2 3 (F.topFirst ε) (F.topSecond ε) F.topThird
        {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T.K k})
    (v : (F.quadruple h hS hc).Generator 1 3) :
    HasEvenTriangles Δ 1 2 3 (h.topFirst hS hc).1 (h.topSecond hS hc).1 v.1 := by
  classical
  have : CompactSpace S := hS.compactSpace
  have : ConnectedSpace S := hS.connectedSpace
  have hr := h.le_radius
  have hε4 : ε < 1 / 4 := by linarith
  have hc₁ : Surgery.IsCorner (-1) 0 (3 / 10) := Or.inl ⟨rfl, rfl, rfl⟩
  have hc₂ : Surgery.IsCorner 1 1 (7 / 10) := Or.inr ⟨rfl, rfl, rfl⟩
  obtain ⟨T₁⟩ := F.nonempty_topRegions hε hε' hε4 hr hc₁
  obtain ⟨T₂⟩ := F.nonempty_topRegions hε hε' hε4 hr hc₂
  obtain ⟨ψ₁, f₁, -, hμ₁, hf₁, hp₁⟩ := T₁.exists_class h hε4 hc₁
  obtain ⟨ψ₂, f₂, -, hμ₂, hf₂, hp₂⟩ := T₂.exists_class h hε4 hc₂
  have hU : ∀ {p}, p ∉ F.upperSet hε hε' → p ∉ circleSet F.meridianSystem ∧
      p ∉ circleSet (F.middleSystem hε hε') ∧ p ∉ circleSet (F.longitudeSystem ε) := fun hp =>
    ⟨fun e => hp (Or.inl (Or.inl e)), fun e => hp (Or.inl (Or.inr e)), fun e => hp (Or.inr e)⟩
  have hp₁' : ∀ p ∉ F.upperSet hε hε', 0 ≤ f₁ p ∧ ((∀ k, p ∉ T₁.K k) → f₁ p = 0) ∧
      ∀ n, IsTriangleMultiplicity p ψ₁ n ↔ n = f₁ p := fun p hp =>
    hp₁ p (hU hp).1 (hU hp).2.1 (hU hp).2.2
  have hp₂' : ∀ p ∉ F.upperSet hε hε', 0 ≤ f₂ p ∧ ((∀ k, p ∉ T₂.K k) → f₂ p = 0) ∧
      ∀ n, IsTriangleMultiplicity p ψ₂ n ↔ n = f₂ p := fun p hp =>
    hp₂ p (hU hp).1 (hU hp).2.1 (hU hp).2.2
  have hlist := fun {g : S → ℤ}
      (hg : HS.IsTriangleDomain F.meridianSystem (F.middleSystem hε hε') (F.longitudeSystem ε)
        (F.topFirst ε) (F.topSecond ε) v.1 g)
      (hgw : g F.base = 0) (hnn : ∀ p ∉ F.upperSet hε hε', 0 ≤ g p)
      {ψ : TriangleClass (HeegaardFloer.torus (range ∘ F.meridianSystem))
        (HeegaardFloer.torus (range ∘ F.middleSystem hε hε'))
        (HeegaardFloer.torus (range ∘ F.longitudeSystem ε)) (F.topFirst ε) (F.topSecond ε) v.1}
      (hμ : IsTriangleIndex (range ∘ F.meridianSystem) (range ∘ F.middleSystem hε hε')
        (range ∘ F.longitudeSystem ε) ψ 0)
      (hmult : ∀ p ∉ F.upperSet hε hε', IsTriangleMultiplicity p ψ (g p)) =>
    h.eq_topThird_and_eqOn hε16 hεr hS hc hμ₁ hμ₂ hf₁ hf₂ hp₁' hp₂' v.2 hμ hg hgw hnn hmult
  have hnn' : ∀ {g : S → ℤ},
      (∀ p ∈ (univ \ (circleSet F.meridianSystem ∪ circleSet (F.middleSystem hε hε'))) \
        circleSet (F.longitudeSystem ε), 0 ≤ g p) → ∀ p ∉ F.upperSet hε hε', 0 ≤ g p :=
    fun hg p hp => hg p ⟨⟨trivial, fun e => hp (Or.inl e)⟩, fun e => hp (Or.inr e)⟩
  by_cases hv : v.1 = F.topThird
  swap
  · refine ⟨0, Fin.elim0, Fin.elim0, ⟨0, rfl⟩,
      ⟨fun k => k.elim0, fun k => k.elim0, fun g hg hgw hnn ψ _ hμ hmult => ?_, fun k => k.elim0,
        fun k => k.elim0⟩, fun k => k.elim0⟩
    exact absurd (hlist hg (hgw _ ⟨(0 : Fin 1), rfl⟩) (hnn' hnn) ((hμ 0).2 rfl) fun p hp =>
      (hmult p (hU hp).1 (hU hp).2.1 (hU hp).2.2 _).2 rfl).1 hv
  obtain ⟨hs₁, hs₂, hsT₂, hsT₁⟩ := h.samples hε16
  have hbase : F.base ∉ F.upperSet hε hε' := fun e => by
    obtain ⟨-, n₁, n₂, n₃⟩ := h.base_notMem
    rcases e with (e | e) | e
    exacts [n₁ e, n₂ e, n₃ e]
  set D : Fin 2 → Set S := ![{p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₁.K k},
    {p | p ∉ F.upperSet hε hε' ∧ ∀ k, p ∉ T₂.K k}] with hD
  have hDU : ∀ k, ∀ p ∈ D k, p ∉ F.upperSet hε hε' := fun k p hp => by
    fin_cases k <;> exact hp.1
  -- the first domain shows the values at the samples
  have hval := h.eq_topThird_and_eqOn hε16 hεr hS hc hμ₁ hμ₂ hf₁ hf₂ hp₁' hp₂'
    (v := F.topThird) (F.topThird_mem ε) hμ₁ hf₁
    ((hp₁' _ hbase).2.1 fun k => T₁.base_notMem hε4 hr hc₁ k) (fun p hp => (hp₁' p hp).1)
    fun p hp => ((hp₁' p hp).2.2 _).2 rfl
  refine ⟨2, D, ![f₁, f₂], even_two, ⟨fun k => ?_, fun k p hp => hU (hDU k p hp),
    fun g hg hgw hnn ψ _ hμ hmult => ?_, fun k p hp => ?_, fun k k' hne => ?_⟩, fun k => ?_⟩
  · rintro _ ⟨-, rfl⟩
    fin_cases k
    exacts [⟨hbase, fun l => T₁.base_notMem hε4 hr hc₁ l⟩,
      ⟨hbase, fun l => T₂.base_notMem hε4 hr hc₂ l⟩]
  · obtain ⟨-, -, -, hor⟩ := hlist hg (hgw _ ⟨(0 : Fin 1), rfl⟩) (hnn' hnn) ((hμ 0).2 rfl)
      fun p hp => (hmult p (hU hp).1 (hU hp).2.1 (hU hp).2.2 _).2 rfl
    rcases hor with he | he
    exacts [⟨0, fun k' p hp => he p (hDU k' p hp)⟩, ⟨1, fun k' p hp => he p (hDU k' p hp)⟩]
  · fin_cases k
    exacts [(hp₁' p hp.1).2.1 hp.2, (hp₂' p hp.1).2.1 hp.2]
  · fin_cases k <;> fin_cases k'
    · exact absurd rfl hne
    · exact ⟨F.squeezedTorus ε (7 / 10, 7 / 10), ⟨hs₂, hsT₁ T₁⟩, show f₂ _ ≠ 0 by
        rw [hval.2.2.1]; exact one_ne_zero⟩
    · exact ⟨F.squeezedTorus ε (1 / 10, 1 / 10), ⟨hs₁, hsT₂ T₂⟩, show f₁ _ ≠ 0 by
        rw [hval.2.1]; exact one_ne_zero⟩
    · exact absurd rfl hne
  · rw [hv]
    fin_cases k
    exacts [hodd hc₁ T₁, hodd hc₂ T₂]

end IsSmall

end FurtherProofs.DInvariant.FloerAnalysis.Surgery.TriangleFrame

end
