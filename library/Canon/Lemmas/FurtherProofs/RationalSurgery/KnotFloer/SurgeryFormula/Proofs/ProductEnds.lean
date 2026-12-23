/-
The classes of triangles of index zero of three families of waves at their tops.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandPeriodicClasses
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductOutside
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductPairs
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.ProductRegions

/-!
# The classes at three tops

Three families of waves have classes of triangles at the tops of the first two pairs.  If the
discs of the outer pair from its top are flat at the meridian and the middle pair has periodic
classes with all jumps there, a non-negative class of index zero misses the basepoint and ends at
the top, and it has the multiplicities of a reference class that vanishes out of the triangles of
the tunnels: in the middle half of every tunnel a wave is above the other two at one angle and
below them half a turn later, and there a non-negative function sees both signs of its jump.

## Main definitions

* `KnotFloer.SurgeryFormula.IsMoveTriple`: three pairs of families of waves.
* `KnotFloer.SurgeryFormula.HasFlatDiscs`: no jump on the first curve at the meridian.
* `KnotFloer.SurgeryFormula.HasMeridianClasses`: periodic classes at the meridian.
* `KnotFloer.SurgeryFormula.HasSpliceClasses`: loops to splice at the first two corners.

## Main results

* `KnotFloer.SurgeryFormula.IsMoveTriple.eq_of_spliceClasses`, `eq_of_index_zero_of_periodic`:
  the classes of index zero.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy
  (wave abs_wave_le periodic_wave contDiff_wave waveArg topAngle topPoint bandCurve)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}

/-- The domain of a class of discs is constant on the regions of the two families. -/
theorem eq_of_domain_component [RiemannSurface S] [Nonempty S] {A B : Fin (t + 1) → Circle → S}
    (hA : IsCurveFamily A) (hB : IsCurveFamily B) {x y : SymmetricProductSpace S (t + 1)}
    {φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) x y} {f : S → ℤ}
    (hf : IsDomain (range ∘ A) (range ∘ B) φ f) :
    ∀ u ∈ (circleSet A ∪ circleSet B)ᶜ,
      ∀ u' ∈ connectedComponentIn (circleSet A ∪ circleSet B)ᶜ u, f u' = f u := fun _ hu _ hu' =>
  hf.eq_of_mem_connectedComponentIn (fun k => (isCompact_range (hA.continuous k)).isClosed)
    (fun k => (isCompact_range (hB.continuous k)).isClosed) hu hu'

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- Two different of two families meet in the common points of the two. -/
theorem inter_circleSet_two (A B : Fin (t + 1) → Circle → S) {i i' : Fin 2} (h : i ≠ i') :
    circleSet (![A, B] i) ∩ circleSet (![A, B] i') ⊆ circleSet A ∩ circleSet B := by
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · obtain rfl : i' = 1 := by omega
    exact Subset.rfl
  · obtain rfl : i' = 0 := by omega
    exact (inter_comm _ _).subset

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The union of the circles of two families. -/
theorem iUnion_circleSet_two (A B : Fin (t + 1) → Circle → S) :
    ⋃ i : Fin 2, circleSet (![A, B] i) = circleSet A ∪ circleSet B := by
  ext p
  simp [Fin.exists_fin_two]

variable [RiemannSurface S] [Nonempty S]

/-- **A domain without jumps vanishes** on a connected surface, if it does at a point. -/
theorem eq_zero_of_jumps [PreconnectedSpace S] {A B : Fin (t + 1) → Circle → S}
    (hA : IsCurveFamily A) (hB : IsCurveFamily B) (hAB : Crosses A B)
    {x y : SymmetricProductSpace S (t + 1)}
    {φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) x y} {f : S → ℤ}
    (hf : IsDomain (range ∘ A) (range ∘ B) φ f)
    (hjA : ∀ k θ, (∀ j, A k (Circle.exp θ) ∉ range (B j)) → HasJump f (A k) θ 0)
    (hjB : ∀ k θ, (∀ j, B k (Circle.exp θ) ∉ range (A j)) → HasJump f (B k) θ 0) {p₀ : S}
    (hp₀ : p₀ ∉ circleSet A ∪ circleSet B) (h₀ : f p₀ = 0) :
    ∀ p ∉ circleSet A ∪ circleSet B, f p = 0 := by
  set Z := circleSet A ∩ circleSet B
  intro p hp
  refine HS.eq_zero_of_hasJump_zero (C := ![A, B]) (Z := Z) (fun i => ?_)
    (finite_curves_inter hA hB hAB) (fun i i' hii => ?_) ?_ (fun i k θ hθ => ?_) ?_
    (fun h => hp₀ (Or.inl h.1)) h₀ p ?_
  · fin_cases i <;> assumption
  · fin_cases i <;> fin_cases i' <;> simp_all [Z, inter_comm]
  · rw [iUnion_circleSet_two]
    exact eq_of_domain_component hA hB hf
  · fin_cases i
    · exact hjA k θ fun j hj => hθ ⟨mem_iUnion.2 ⟨k, mem_range_self _⟩, mem_iUnion.2 ⟨j, hj⟩⟩
    · exact hjB k θ fun j hj => hθ ⟨mem_iUnion.2 ⟨j, hj⟩, mem_iUnion.2 ⟨k, mem_range_self _⟩⟩
  · rw [iUnion_circleSet_two]
    exact hp₀
  · rw [iUnion_circleSet_two]
    exact fun h => h.elim hp fun h => hp (Or.inl h.1)

omit [RiemannSurface S] [Nonempty S] in
/-- Two tuples on a torus with a common point on every circle are equal. -/
theorem eq_of_common_points {A : Fin (t + 1) → Circle → S} (hA : IsCurveFamily A)
    {x y : SymmetricProductSpace S (t + 1)} (hx : x ∈ torus (range ∘ A))
    (hy : y ∈ torus (range ∘ A))
    (h : ∀ k, ∃ p ∈ range (A k), p ∈ SymmetricProductSpace.points x ∧
      p ∈ SymmetricProductSpace.points y) : x = y := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨g, hg, rfl⟩ := hy
  refine congrArg SymmetricProductSpace.mk (funext fun k => ?_)
  obtain ⟨p, hp, hpf, hpg⟩ := h k
  have key : ∀ {f : Fin (t + 1) → S}, (∀ j, f j ∈ range (A j)) →
      p ∈ SymmetricProductSpace.points (SymmetricProductSpace.mk f) → f k = p := fun hf hm => by
    obtain ⟨j, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hm
    by_contra hne
    exact disjoint_left.1 (hA.disjoint fun e => hne (congrArg _ e).symm) (hf j) hp
  rw [key hf hpf, key hg hpg]

section Segments

variable {v v' : ℝ × ℝ} {γ γ' : Circle → S} (hv : |v.1| + |v.2| ≤ 1 / 4)
  (hv' : |v'.1| + |v'.2| ≤ 1 / 4) (hs : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
  (hs' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ') (hγ : MissesTunnels F γ)
  (hγ' : MissesTunnels F γ') {f : S → ℤ}
  (hf : ∀ u ∈ (circleSet (waveFamily F v γ) ∪ circleSet (waveFamily F v' γ'))ᶜ,
    ∀ u' ∈ connectedComponentIn
      (circleSet (waveFamily F v γ) ∪ circleSet (waveFamily F v' γ'))ᶜ u, f u' = f u)
  {k : Fin (t + 1)} (hk : k ≠ F.μ) {s r₁ r₂ : ℝ}

include hv hv' hγ hγ' hk in
omit [RiemannSurface S] [Nonempty S] in
/-- A point of a middle half off two waves is off their families. -/
theorem band_notMem_families {r : ℝ} (hr : |r| ≤ 1 / 2) (h : r ≠ wave v s) (h' : r ≠ wave v' s) :
    F.band k (s, r) ∉ circleSet (waveFamily F v γ) ∪ circleSet (waveFamily F v' γ') := by
  rintro (hm | hm) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 hm
  · exact h (eq_wave_of_mem_waveFamily (hv.trans (by norm_num)) hγ hk hr hi).2
  · exact h' (eq_wave_of_mem_waveFamily (hv'.trans (by norm_num)) hγ' hk hr hi).2

include hv hv' hs hs' hγ hγ' hf hk in
omit [Nonempty S] in
/-- **The jump of one wave**, read on a fibre of a tunnel. -/
theorem sub_eq_of_waves {n : ℤ} (hn : HasJump f (waveFamily F v γ k) s n) (h₁ : -(1 / 2) ≤ r₁)
    (h₁' : r₁ < wave v s) (h₂' : wave v s < r₂) (h₂ : r₂ ≤ 1 / 2)
    (hout : wave v' s ∉ Icc r₁ r₂) :
    f (F.band k (s, r₂)) - f (F.band k (s, r₁)) = n := by
  have hfam := isCurveFamily_waveFamily (hv.trans (by norm_num)) hs hγ
  have hfam' := isCurveFamily_waveFamily (hv'.trans (by norm_num)) hs' hγ'
  have hcl : ∀ {A : Fin (t + 1) → Circle → S}, IsCurveFamily A → ∀ i, IsClosed (range (A i)) :=
    fun hA i => (isCompact_range (hA.continuous i)).isClosed
  refine (F.isBand k).sub_eq_of_segment (F.isPositiveAt_band k)
    (C := circleSet (waveFamily F v γ) ∪ circleSet (waveFamily F v' γ'))
    ((isClosed_iUnion_of_finite (hcl hfam)).union (isClosed_iUnion_of_finite (hcl hfam'))) hf
    hfam (k := k) (φ := s) (w := wave v) ((contDiff_wave v).differentiable (by simp) s)
    (Eventually.of_forall fun r => waveFamily_exp v γ hk r) hn
    (C' := circleSet (waveFamily F v' γ') ∪ ⋃ (i : Fin (t + 1)) (_ : i ≠ k),
      range (waveFamily F v γ i))
    ((isClosed_iUnion_of_finite (hcl hfam')).union (isClosed_iUnion_of_finite fun i =>
      isClosed_iUnion_of_finite fun _ => hcl hfam i)) ?_ ?_ (by linarith) h₁' h₂' (by linarith)
    fun r hr hne => band_notMem_families hv hv' hγ hγ' hk (abs_le.2 ⟨h₁.trans hr.1,
      hr.2.trans h₂⟩) hne fun e => hout (e ▸ hr)
  · rintro x (hx | hx)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      by_cases hik : i = k
      · exact Or.inl (hik ▸ hi)
      · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, hik, hi⟩))
    · exact Or.inr (Or.inl hx)
  · have hw : |wave v s| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    rintro (hm | hm)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact hout ((eq_wave_of_mem_waveFamily (p := (s, wave v s)) (hv'.trans (by norm_num)) hγ' hk
        hw hi).2 ▸ ⟨h₁'.le, h₂'.le⟩)
    · obtain ⟨i, hik, hi⟩ := mem_iUnion₂.1 hm
      exact hik (eq_wave_of_mem_waveFamily (p := (s, wave v s)) (hv.trans (by norm_num)) hγ hk
        hw hi).1

include hv hv' hγ hγ' hf hk in
omit [RiemannSurface S] [Nonempty S] in
/-- A segment off both waves sees no change. -/
theorem eq_of_waves (h₁ : -(1 / 2) ≤ r₁) (h₁₂ : r₁ ≤ r₂) (h₂ : r₂ ≤ 1 / 2)
    (hout : wave v s ∉ Icc r₁ r₂) (hout' : wave v' s ∉ Icc r₁ r₂) :
    f (F.band k (s, r₂)) = f (F.band k (s, r₁)) := by
  have hsub : (fun r => F.band k (s, r)) '' Icc r₁ r₂ ⊆
      (circleSet (waveFamily F v γ) ∪ circleSet (waveFamily F v' γ'))ᶜ := by
    rintro _ ⟨r, hr, rfl⟩
    exact band_notMem_families hv hv' hγ hγ' hk (abs_le.2 ⟨h₁.trans hr.1, hr.2.trans h₂⟩)
      (fun e => hout (e ▸ hr)) fun e => hout' (e ▸ hr)
  exact hf _ (hsub (mem_image_of_mem _ (left_mem_Icc.2 h₁₂))) _
    ((isPreconnected_Icc.image _ ((F.isBand k).contMDiff.continuous.comp
      (by fun_prop)).continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (left_mem_Icc.2 h₁₂)) hsub (mem_image_of_mem _ (right_mem_Icc.2 h₁₂)))

end Segments

/-- *Three pairs of families of waves* with independent differences, the third curve not
disconnecting the surface with the cores. -/
structure IsMoveTriple (F : WindingFrame S (t + 1)) (va vb vc : ℝ × ℝ) (γa γb γc : Circle → S) :
    Prop where
  first : IsMovePair F va vb γa γb
  second : IsMovePair F vb vc γb γc
  third : IsMovePair F va vc γa γc
  det : (vb - va).1 * (vc - va).2 - (vb - va).2 * (vc - va).1 ≠ 0
  connected : IsPreconnected (circleSet (waveFamily F 0 γc))ᶜ

/-- *Flat discs from* `z₀`: their domains do not jump on the first curve at the meridian and they
end with its point of `z₀`. -/
def HasFlatDiscs (F : WindingFrame S (t + 1)) (A C : Fin (t + 1) → Circle → S) (z₀ : Gen A C) :
    Prop :=
  ∀ z (φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ C)) z₀.1 z.1) (h : S → ℤ),
    IsDomain (range ∘ A) (range ∘ C) φ h →
      (∀ θ, (∀ j, A F.μ (Circle.exp θ) ∉ range (C j)) → HasJump h (A F.μ) θ 0) ∧
        ∃ p ∈ range (A F.μ), p ∈ SymmetricProductSpace.points z₀.1 ∧
          p ∈ SymmetricProductSpace.points (z : Gen A C).1

/-- *Periodic classes at the meridian*: with every jump across the first curve there, of index
twice their value at `p₀`, and zero if nowhere on `T` they exceed that value. -/
def HasMeridianClasses (F : WindingFrame S (t + 1)) (B C : Fin (t + 1) → Circle → S) (p₀ : S)
    (T : Set S) (y : Gen B C) : Prop :=
  ∀ n : ℤ, ∃ (πm : WhitneyClass (torus (range ∘ B)) (torus (range ∘ C)) y.1 y.1) (g : S → ℤ),
    IsDomain (range ∘ B) (range ∘ C) πm g ∧
      IsMaslovIndex (range ∘ B) (range ∘ C) πm (2 * g p₀) ∧
      (∀ θ, (∀ j, B F.μ (Circle.exp θ) ∉ range (C j)) → HasJump g (B F.μ) θ n) ∧
      ((∀ q ∈ T, g q ≤ g p₀) → ∀ p ∉ circleSet B ∪ circleSet C, g p = 0)

/-- *Loops to splice* with the jump `n`: loops at the first two corners, of index zero and of
twice their joint value at `p₀`, with that jump together across the middle curve at the meridian,
which cancel if together they nowhere exceed that value on `T`. -/
def HasSpliceClasses (F : WindingFrame S (t + 1)) (A B C : Fin (t + 1) → Circle → S) (p₀ : S)
    (T : Set S) (x : Gen A B) (y : Gen B C) (n : ℤ) : Prop :=
  ∃ (c₁ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) x.1 x.1) (g₁ : S → ℤ)
    (c₂ : WhitneyClass (torus (range ∘ B)) (torus (range ∘ C)) y.1 y.1) (g₂ : S → ℤ),
    IsDomain (range ∘ A) (range ∘ B) c₁ g₁ ∧ IsMaslovIndex (range ∘ A) (range ∘ B) c₁ 0 ∧
    IsDomain (range ∘ B) (range ∘ C) c₂ g₂ ∧
    IsMaslovIndex (range ∘ B) (range ∘ C) c₂ (2 * (g₁ p₀ + g₂ p₀)) ∧
      (∀ θ, (∀ j, B F.μ (Circle.exp θ) ∉ range (A j)) →
        (∀ j, B F.μ (Circle.exp θ) ∉ range (C j)) → HasJump (g₁ + g₂) (B F.μ) θ n) ∧
      ((∀ q ∈ T, g₁ q + g₂ q ≤ g₁ p₀ + g₂ p₀) →
        ∀ p ∉ circleSet A ∪ circleSet B ∪ circleSet C, g₁ p + g₂ p = 0)

/-- The points off three families and out of the halved bands of the tunnels. -/
def tripleOutside (F : WindingFrame S (t + 1)) (A B C : Fin (t + 1) → Circle → S) : Set S :=
  {p | p ∉ circleSet A ∪ circleSet B ∪ circleSet C ∧
    ∀ j, j ≠ F.μ → ∀ q : ℝ × ℝ, |q.2| < 1 → tunnelBand F j q ≠ p}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- A point off three families. -/
theorem notMem_range_of_three {A B C : Fin (t + 1) → Circle → S} {p : S}
    (hp : p ∉ circleSet A ∪ circleSet B ∪ circleSet C) :
    (∀ k, p ∉ range (A k)) ∧ (∀ k, p ∉ range (B k)) ∧ ∀ k, p ∉ range (C k) :=
  ⟨fun k e => hp (Or.inl (Or.inl (mem_iUnion.2 ⟨k, e⟩))),
    fun k e => hp (Or.inl (Or.inr (mem_iUnion.2 ⟨k, e⟩))),
    fun k e => hp (Or.inr (mem_iUnion.2 ⟨k, e⟩))⟩

/-- **The disc between two classes of triangles**, one completed by periodic classes at its first
two corners so that their jumps on the middle family agree. -/
theorem exists_spliced_difference {A B C : Fin (t + 1) → Circle → S} (hA : IsCurveFamily A)
    (hB : IsCurveFamily B) (hC : IsCurveFamily C) (hAB : Crosses A B) (hBC : Crosses B C)
    (hAC : Crosses A C) {x : Gen A B} {y : Gen B C} {z₀ z : Gen A C}
    {ψ₀ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C)) x.1 y.1 z₀.1}
    {f₀ : S → ℤ} (hμ₀ : IsTriangleIndex (range ∘ A) (range ∘ B) (range ∘ C) ψ₀ 0)
    (hf₀ : HS.IsTriangleMultiplicities A B C ψ₀ f₀)
    {ψ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C)) x.1 y.1 z.1}
    {f : S → ℤ} (hμ : IsTriangleIndex (range ∘ A) (range ∘ B) (range ∘ C) ψ 0)
    (hf : HS.IsTriangleMultiplicities A B C ψ f)
    {c₁ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) x.1 x.1} {g₁ : S → ℤ}
    (hg₁ : IsDomain (range ∘ A) (range ∘ B) c₁ g₁)
    (hμ₁ : IsMaslovIndex (range ∘ A) (range ∘ B) c₁ 0)
    {c₂ : WhitneyClass (torus (range ∘ B)) (torus (range ∘ C)) y.1 y.1} {g₂ : S → ℤ}
    (hg₂ : IsDomain (range ∘ B) (range ∘ C) c₂ g₂)
    {μ₂ : ℤ} (hμ₂ : IsMaslovIndex (range ∘ B) (range ∘ C) c₂ μ₂)
    (hjump : ∀ k, ∃ s j, (∀ l, B k (Circle.exp s) ∉ range (A l)) ∧
      (∀ l, B k (Circle.exp s) ∉ range (C l)) ∧ HasJump (g₁ + (g₂ + f)) (B k) s j ∧
        HasJump f₀ (B k) s j) :
    ∃ (φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ C)) z₀.1 z.1) (d : S → ℤ),
      IsDomain (range ∘ A) (range ∘ C) φ d ∧ IsMaslovIndex (range ∘ A) (range ∘ C) φ μ₂ ∧
      ∀ p ∉ circleSet A ∪ circleSet B ∪ circleSet C, d p = g₁ p + (g₂ p + f p) - f₀ p := by
  have hF : HS.IsTriangleMultiplicities A B C (spliceFirst c₁ (spliceSecond c₂ ψ))
      (g₁ + (g₂ + f)) := fun q h₁ h₂ h₃ =>
    isTriangleMultiplicity_spliceFirst (a := range ∘ A) (b := range ∘ B) (c := range ∘ C)
      h₁ h₂ h₃ ((hg₁ q (fun e => e.elim (fun e => (mem_iUnion.1 e).elim h₁)
        fun e => (mem_iUnion.1 e).elim h₂) _).2 rfl)
      (isTriangleMultiplicity_spliceSecond (a := range ∘ A) (b := range ∘ B) (c := range ∘ C)
        h₁ h₂ h₃ ((hg₂ q (fun e => e.elim (fun e => (mem_iUnion.1 e).elim h₂)
          fun e => (mem_iUnion.1 e).elim h₃) _).2 rfl) (hf q h₁ h₂ h₃))
  obtain ⟨φ, hμφ, hφ⟩ := HS.exists_class_difference_second hA hB hC hAB hBC hAC x.2.1 x.2.2
    y.2.1 y.2.2 z₀.2.1 z₀.2.2 z.2.1 z.2.2 hμ₀
    (Polygon.isTriangleIndex_spliceFirst hA hB hC hAB hBC hAC hμ₁
      (Polygon.isTriangleIndex_spliceSecond hA hB hC hAB hBC hAC hμ₂ hμ)) hf₀ hF hjump
  obtain ⟨d, hd⟩ := exists_isDomain φ
  refine ⟨φ, d, hd, by simpa using hμφ, fun p hp => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := notMem_range_of_three hp
  refine ((hd p (fun e => hp (e.imp Or.inl id)) _).1 ?_).symm
  simpa only [Pi.add_apply] using hφ p h₁ h₂ h₃

variable {va vb vc : ℝ × ℝ} {γa γb γc : Circle → S}

namespace IsMovePair

variable (h : IsMovePair F va vc γa γc) (hX : IsPreconnected (circleSet (waveFamily F 0 γc))ᶜ)
  {u w : SymmetricProductSpace S (t + 1)}
  {φ : WhitneyClass (torus (range ∘ waveFamily F va γa)) (torus (range ∘ waveFamily F vc γc)) u w}
  {d : S → ℤ} (hd : IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vc γc) φ d)
  (hflat : ∀ θ, (∀ j, waveFamily F va γa F.μ (Circle.exp θ) ∉ range (waveFamily F vc γc j)) →
    HasJump d (waveFamily F va γa F.μ) θ 0)

include h hX hd hflat

/-- **One value out of the tunnels** of a domain without jumps on the first curve. -/
theorem eq_on_tunnelOutside {p p' : S}
    (hp : p ∈ tunnelOutside F (waveFamily F va γa) (waveFamily F vc γc))
    (hp' : p' ∈ tunnelOutside F (waveFamily F va γa) (waveFamily F vc γc)) : d p = d p' := by
  set Z := circleSet (waveFamily F va γa) ∩ circleSet (waveFamily F vc γc)
  have hsafe : ∀ p ∈ tunnelOutside F (waveFamily F va γa) (waveFamily F vc γc), p ∉ range γc ∧
      p ∉ (⋃ i : Fin 2, circleSet (![waveFamily F va γa, waveFamily F vc γc] i)) ∪ Z := fun p hp =>
    by
    refine ⟨fun e => hp.1 (Or.inr (mem_iUnion.2 ⟨F.μ, ?_⟩)), ?_⟩
    · simpa [waveFamily_self] using e
    · rw [iUnion_circleSet_two]
      exact fun e => hp.1 (e.elim id fun e => Or.inl e.1)
  refine eq_on_outside (C := ![waveFamily F va γa, waveFamily F vc γc]) (Z := Z) (γ := γc)
    (Fin.forall_fin_two.2 ⟨h.isCurveFamily, h.isCurveFamily'⟩)
    (Fin.forall_fin_two.2 ⟨fun k hk u => waveFamily_mem_inner h.small γa hk u,
      fun k hk u => waveFamily_mem_inner h.small' γc hk u⟩)
    (finite_curves_inter h.isCurveFamily h.isCurveFamily' h.crosses_families)
    (fun l l' hll => inter_circleSet_two _ _ hll) ?_ h.smooth'.isEmbedding.continuous h.misses' hX
    (Fin.forall_fin_two.2 ⟨fun θ _ hθZ => ?_, fun θ hθ _ => ?_⟩) hp.2 (hsafe p hp).1
    (hsafe p hp).2 hp'.2 (hsafe p' hp').1 (hsafe p' hp').2
  · rw [iUnion_circleSet_two]
    exact eq_of_domain_component h.isCurveFamily h.isCurveFamily' hd
  · exact hflat θ fun j hj => hθZ ⟨mem_iUnion.2 ⟨F.μ, mem_range_self _⟩, mem_iUnion.2 ⟨j, hj⟩⟩
  · exact absurd ⟨_, (congrFun (waveFamily_self vc γc) _).symm⟩ hθ

/-- Then it does not jump on the second curve either, where it has a constant jump. -/
theorem jump_eq_zero {θ : ℝ}
    (hθ : ∀ j, waveFamily F vc γc F.μ (Circle.exp θ) ∉ range (waveFamily F va γa j)) {m : ℤ}
    (hm : HasJump d (waveFamily F vc γc F.μ) θ m) : m = 0 :=
  eq_zero_of_outside (C := ![waveFamily F va γa, waveFamily F vc γc])
    (Z := circleSet (waveFamily F va γa) ∩ circleSet (waveFamily F vc γc)) (i₀ := 1) (i₁ := 0)
    (Fin.forall_fin_two.2 ⟨h.isCurveFamily, h.isCurveFamily'⟩)
    (Fin.forall_fin_two.2 ⟨fun k hk u => waveFamily_mem_inner h.small γa hk u,
      fun k hk u => waveFamily_mem_inner h.small' γc hk u⟩)
    (finite_curves_inter h.isCurveFamily h.isCurveFamily' h.crosses_families)
    (fun l l' hll => inter_circleSet_two _ _ hll)
    (by rw [iUnion_circleSet_two]
        exact eq_of_domain_component h.isCurveFamily h.isCurveFamily' hd) (by decide)
    (by simpa [waveFamily_self] using h.misses') (by simpa [waveFamily_self] using hX)
    (Fin.forall_fin_two.2 ⟨fun _ φ hφ => hflat φ fun j hj =>
      hφ ⟨mem_iUnion.2 ⟨F.μ, mem_range_self _⟩, mem_iUnion.2 ⟨j, hj⟩⟩,
      fun e => absurd rfl e⟩)
    (fun e => (mem_iUnion.1 e.1).elim hθ)
    (Fin.forall_fin_two.2 ⟨fun _ j => hθ j, fun e => absurd rfl e⟩) hm

end IsMovePair

/-- **Periodic classes of a pair in the tunnels.** -/
theorem IsMovePair.exists_periodic_tunnels (h : IsMovePair F va vb γa γb)
    (x : Gen (waveFamily F va γa) (waveFamily F vb γb)) (N : Fin (t + 1) → ℤ) (hN : N F.μ = 0) :
    ∃ (c : WhitneyClass (torus (range ∘ waveFamily F va γa)) (torus (range ∘ waveFamily F vb γb))
        x.1 x.1) (f : S → ℤ),
      IsDomain (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) c f ∧
      IsMaslovIndex (range ∘ waveFamily F va γa) (range ∘ waveFamily F vb γb) c 0 ∧
      (∀ p ∈ tunnelOutside F (waveFamily F va γa) (waveFamily F vb γb), f p = 0) ∧
      (∀ k s, (∀ j, waveFamily F va γa k (Circle.exp s) ∉ range (waveFamily F vb γb j)) →
        HasJump f (waveFamily F va γa k) s (N k)) ∧
      ∀ k s, (∀ j, waveFamily F vb γb k (Circle.exp s) ∉ range (waveFamily F va γa j)) →
        HasJump f (waveFamily F vb γb k) s (-N k) := by
  classical
  have := F.isOfType.compactSpace
  have hG : Isotopy.IsBandFamily (∅ : Set S) fun j : Tunnel F => tunnelBand F j :=
    ⟨fun j => (isBandFamily_tunnelBand (F := F)).isBand j.1,
      fun l l' p r hp hr e =>
        Subtype.ext ((isBandFamily_tunnelBand (F := F)).eq_of_apply_eq l.1 l'.1 p r hp hr e),
      fun _ _ _ e => e⟩
  have hsmall : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| ≤ 1 / 4 →
      |((2 : ℝ) • u).1| + |((2 : ℝ) • u).2| < 1 := fun hu => by
    simp [abs_mul]
    linarith
  have hcurve : ∀ {u : ℝ × ℝ} (hu : |u.1| + |u.2| ≤ 1 / 4) (γ : Circle → S) (j : Tunnel F),
      waveFamily F u γ j.1 = bandCurve (fun j : Tunnel F => tunnelBand F j) ((2 : ℝ) • u) j := by
    intro u hu γ j
    funext e
    obtain ⟨s, rfl⟩ := Circle.exp_surjective e
    rw [IsMovePair.waveFamily_tunnel u γ j.2, hG.bandCurve_exp (hsmall hu)]
  obtain ⟨c, f, hf, hμ, hout, hj, hj'⟩ := hG.exists_periodicClass_of_bands (hsmall h.small)
    (hsmall h.small') h.isCurveFamily h.isCurveFamily' h.crosses_families (e := Subtype.val)
    Subtype.val_injective (hcurve h.small γa) (hcurve h.small' γb)
    (fun k hk l q hq hmem => by
      obtain rfl : k = F.μ := not_not.1 fun e => hk ⟨⟨k, e⟩, rfl⟩
      have h2 : |q.2 / 2| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        linarith
      rw [waveFamily_self, waveFamily_self] at hmem
      rcases hmem with ⟨w, hw⟩ | ⟨w, hw⟩
      · exact h.misses _ l.2 _ h2 w hw.symm
      · exact h.misses' _ l.2 _ h2 w hw.symm)
    x.2.1 x.2.2 N fun k hk => by
      obtain rfl : k = F.μ := not_not.1 fun e => hk ⟨⟨k, e⟩, rfl⟩
      exact hN
  exact ⟨c, f, hf, hμ, fun p hp => hout p hp.1 fun l q hq => hp.2 l.1 l.2 q hq, hj, hj'⟩

omit [Nonempty S] in
/-- **No passages in a tunnel.**  Two functions zero at the ends of the fibres with constant jumps
on the waves of the outer and of the first pair, whose difference is non-negative out of the
triangle, have none. -/
theorem IsMoveTriple.passages_eq_zero (h : IsMoveTriple F va vb vc γa γb γc) {k : Fin (t + 1)}
    (hk : k ≠ F.μ) {d gab : S → ℤ}
    (hdf : ∀ u ∈ (circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vc γc))ᶜ,
      ∀ u' ∈ connectedComponentIn
        (circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vc γc))ᶜ u, d u' = d u)
    (hbf : ∀ u ∈ (circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb))ᶜ,
      ∀ u' ∈ connectedComponentIn
        (circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb))ᶜ u, gab u' = gab u)
    (hend : ∀ s r, |r| = 1 / 2 → d (F.band k (s, r)) = 0 ∧ gab (F.band k (s, r)) = 0)
    (htest : ∀ s r, |r| < 1 / 2 → r ≠ wave va s → r ≠ wave vb s → r ≠ wave vc s →
      (r ∉ uIcc (wave va s) (wave vb s) ∨ r ∉ uIcc (wave vb s) (wave vc s)) →
        0 ≤ d (F.band k (s, r)) - gab (F.band k (s, r))) {mA mC N : ℤ}
    (hjA : ∀ s, wave va s ≠ wave vc s → HasJump d (waveFamily F va γa k) s mA)
    (hjC : ∀ s, wave vc s ≠ wave va s → HasJump d (waveFamily F vc γc k) s mC)
    (hjN : ∀ s, wave va s ≠ wave vb s → HasJump gab (waveFamily F va γa k) s N) :
    mA = 0 ∧ mC = 0 ∧ N = 0 := by
  have sa := h.first.small
  have sb := h.first.small'
  have sc := h.second.small'
  have ma := h.first.misses
  have mb := h.first.misses'
  have mc := h.second.misses'
  have hdf' : ∀ u ∈ (circleSet (waveFamily F vc γc) ∪ circleSet (waveFamily F va γa))ᶜ,
      ∀ u' ∈ connectedComponentIn
        (circleSet (waveFamily F vc γc) ∪ circleSet (waveFamily F va γa))ᶜ u, d u' = d u := by
    rwa [union_comm (circleSet (waveFamily F vc γc))]
  have hneg : ∀ (u : ℝ × ℝ) s, wave u (s + π) = -wave u s := fun u s => by
    simp only [wave, Real.sin_add_pi, Real.cos_add_pi]
    ring
  have hquarter : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| ≤ 1 / 4 → ∀ s,
      -(1 / 2) < wave u s ∧ wave u s < 1 / 2 := fun hu s => by
    obtain ⟨h1, h2⟩ := abs_le.1 ((abs_wave_le _ s).trans hu)
    constructor <;> linarith
  have det := h.det
  simp only [Prod.fst_sub, Prod.snd_sub] at det
  -- the third wave above and below
  obtain ⟨s, hs1, hs2⟩ := exists_wave_pos (v := vc - va) (w := vc - vb) (by
    simp only [Prod.fst_sub, Prod.snd_sub]
    intro e
    exact det (by linear_combination e))
  rw [Isotopy.wave_sub, sub_pos] at hs1 hs2
  set r := (wave vc s + max (wave va s) (wave vb s)) / 2 with hr
  have hm1 := le_max_left (wave va s) (wave vb s)
  have hm2 := le_max_right (wave va s) (wave vb s)
  have hm3 : max (wave va s) (wave vb s) < wave vc s := max_lt hs1 hs2
  obtain ⟨qa, qa'⟩ := hquarter sa s
  obtain ⟨qb, qb'⟩ := hquarter sb s
  obtain ⟨qc, qc'⟩ := hquarter sc s
  have hup : mC = -d (F.band k (s, r)) := by
    have e := sub_eq_of_waves sc sa h.second.smooth' h.first.smooth mc ma hdf' hk
      (s := s) (r₁ := r) (r₂ := 1 / 2)
      (hjC s hs1.ne')
      (by linarith) (by linarith) qc' le_rfl (fun e => by linarith [e.1])
    rw [(hend s (1 / 2) (by norm_num)).1] at e
    linarith
  have hupg : gab (F.band k (s, r)) = 0 := by
    rw [← (hend s (1 / 2) (by norm_num)).2]
    exact (eq_of_waves sa sb ma mb hbf hk (s := s) (r₁ := r) (r₂ := 1 / 2) (by linarith)
      (by linarith) le_rfl (fun e => by linarith [e.1]) (fun e => by linarith [e.1])).symm
  have hdown : d (F.band k (s + π, -r)) = mC ∧ gab (F.band k (s + π, -r)) = 0 := by
    constructor
    · have e := sub_eq_of_waves sc sa h.second.smooth' h.first.smooth mc ma hdf' hk
        (s := s + π) (r₁ := -(1 / 2)) (r₂ := -r)
        (hjC (s + π) (by rw [hneg, hneg]; exact fun e => hs1.ne' (neg_injective e)))
        le_rfl (by rw [hneg]; linarith) (by rw [hneg]; linarith) (by linarith)
        (by rw [hneg]; exact fun e => by linarith [e.2])
      rw [(hend (s + π) (-(1 / 2)) (by norm_num)).1] at e
      linarith
    · rw [← (hend (s + π) (-(1 / 2)) (by norm_num)).2]
      exact eq_of_waves sa sb ma mb hbf hk (s := s + π) (r₁ := -(1 / 2)) (r₂ := -r) le_rfl
        (by linarith) (by linarith) (by rw [hneg]; exact fun e => by linarith [e.2])
        (by rw [hneg]; exact fun e => by linarith [e.2])
  have hc0 : mC = 0 := by
    have e₁ := htest s r (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith [hm1] : _ < _).ne'
      (by linarith [hm2] : _ < _).ne' (by linarith : _ < _).ne (Or.inl fun e => by
        rcases le_total (wave va s) (wave vb s) with hle | hle
        · rw [uIcc_of_le hle] at e; linarith [e.2]
        · rw [uIcc_of_ge hle] at e; linarith [e.2])
    have e₂ := htest (s + π) (-r) (abs_lt.2 ⟨by linarith, by linarith⟩)
      (by rw [hneg]; linarith : _ < _).ne (by rw [hneg]; linarith : _ < _).ne
      (by rw [hneg]; linarith : _ < _).ne' (Or.inl fun e => by
        rw [hneg, hneg] at e
        rcases le_total (wave va s) (wave vb s) with hle | hle
        · rw [uIcc_of_ge (neg_le_neg hle)] at e; linarith [e.1]
        · rw [uIcc_of_le (neg_le_neg hle)] at e; linarith [e.1])
    rw [hupg] at e₁
    rw [hdown.1, hdown.2] at e₂
    linarith
  -- the first wave above and below
  obtain ⟨s', hs1', hs2'⟩ := exists_wave_pos (v := va - vb) (w := va - vc) (by
    simp only [Prod.fst_sub, Prod.snd_sub]
    intro e
    exact det (by linear_combination e))
  rw [Isotopy.wave_sub, sub_pos] at hs1' hs2'
  set r' := (wave va s' + max (wave vb s') (wave vc s')) / 2 with hr'
  have hn1 := le_max_left (wave vb s') (wave vc s')
  have hn2 := le_max_right (wave vb s') (wave vc s')
  have hn3 : max (wave vb s') (wave vc s') < wave va s' := max_lt hs1' hs2'
  obtain ⟨pa, pa'⟩ := hquarter sa s'
  obtain ⟨pb, pb'⟩ := hquarter sb s'
  obtain ⟨pc, pc'⟩ := hquarter sc s'
  have hA1 : d (F.band k (s', r')) = -mA := by
    have e := sub_eq_of_waves sa sc h.first.smooth h.second.smooth' ma mc hdf hk
      (s := s') (r₁ := r') (r₂ := 1 / 2) (hjA s' hs2'.ne')
      (by linarith) (by linarith) pa' le_rfl (fun e => by linarith [e.1])
    rw [(hend s' (1 / 2) (by norm_num)).1] at e
    linarith
  have hA2 : d (F.band k (s', r')) = 0 := by
    have e := sub_eq_of_waves sc sa h.second.smooth' h.first.smooth mc ma hdf' hk
      (s := s') (r₁ := -(1 / 2)) (r₂ := r')
      (hjC s' hs2'.ne)
      le_rfl pc (by linarith) (by linarith) (fun e => by linarith [e.2])
    rw [(hend s' (-(1 / 2)) (by norm_num)).1, hc0] at e
    linarith
  have hA3 : gab (F.band k (s', r')) = -N := by
    have e := sub_eq_of_waves sa sb h.first.smooth h.first.smooth' ma mb hbf hk
      (s := s') (r₁ := r') (r₂ := 1 / 2) (hjN s' hs1'.ne')
      (by linarith) (by linarith) pa' le_rfl (fun e => by linarith [e.1])
    rw [(hend s' (1 / 2) (by norm_num)).2] at e
    linarith
  have hA4 : d (F.band k (s' + π, -r')) = mA ∧ gab (F.band k (s' + π, -r')) = N := by
    constructor
    · have e := sub_eq_of_waves sa sc h.first.smooth h.second.smooth' ma mc hdf hk
        (s := s' + π) (r₁ := -(1 / 2)) (r₂ := -r')
        (hjA _ (by rw [hneg, hneg]; exact fun e => hs2'.ne' (neg_injective e)))
        le_rfl (by rw [hneg]; linarith) (by rw [hneg]; linarith) (by linarith)
        (by rw [hneg]; exact fun e => by linarith [e.2])
      rw [(hend (s' + π) (-(1 / 2)) (by norm_num)).1] at e
      linarith
    · have e := sub_eq_of_waves sa sb h.first.smooth h.first.smooth' ma mb hbf hk
        (s := s' + π) (r₁ := -(1 / 2)) (r₂ := -r')
        (hjN _ (by rw [hneg, hneg]; exact fun e => hs1'.ne' (neg_injective e)))
        le_rfl (by rw [hneg]; linarith) (by rw [hneg]; linarith) (by linarith)
        (by rw [hneg]; exact fun e => by linarith [e.2])
      rw [(hend (s' + π) (-(1 / 2)) (by norm_num)).2] at e
      linarith
  have ha0 : mA = 0 := by linarith [hA1, hA2]
  have e₁ := htest s' r' (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith : _ < _).ne
    (by linarith : _ < _).ne' (by linarith : _ < _).ne' (Or.inr fun e => by
      rcases le_total (wave vb s') (wave vc s') with hle | hle
      · rw [uIcc_of_le hle] at e; linarith [e.2]
      · rw [uIcc_of_ge hle] at e; linarith [e.2])
  have e₂ := htest (s' + π) (-r') (abs_lt.2 ⟨by linarith, by linarith⟩)
    (by rw [hneg]; linarith : _ < _).ne' (by rw [hneg]; linarith : _ < _).ne
    (by rw [hneg]; linarith : _ < _).ne (Or.inr fun e => by
      rw [hneg, hneg] at e
      rcases le_total (wave vb s') (wave vc s') with hle | hle
      · rw [uIcc_of_ge (neg_le_neg hle)] at e; linarith [e.1]
      · rw [uIcc_of_le (neg_le_neg hle)] at e; linarith [e.1])
  rw [hA2, hA3] at e₁
  rw [hA4.1, hA4.2, ha0] at e₂
  exact ⟨ha0, hc0, by linarith⟩

variable [PreconnectedSpace S] {A B C : Fin (t + 1) → Circle → S} {x : Gen A B} {y : Gen B C}
  {z₀ : Gen A C}

/-- **The classes of index zero**, for periodic classes of the middle pair that take up the
difference of the jumps at the meridian.  A non-negative class of triangles of index zero at the
two tops misses the basepoint, ends at the third top and has the multiplicities of the reference
class. -/
theorem IsMoveTriple.eq_of_spliceClasses (h : IsMoveTriple F va vb vc γa γb γc)
    (hA_def : A = waveFamily F va γa) (hB_def : B = waveFamily F vb γb)
    (hC_def : C = waveFamily F vc γc) {p₀ : S} (hp₀ : p₀ ∈ tripleOutside F A B C) {T : Set S}
    (hT : T ⊆ tripleOutside F A B C)
    (htop : ∀ k, k ≠ F.μ → topPoint F.band va vc k ∈ SymmetricProductSpace.points z₀.1)
    (hflat : HasFlatDiscs F A C z₀)
    {ψ₀ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C)) x.1 y.1 z₀.1}
    {f₀ : S → ℤ} (hμ₀ : IsTriangleIndex (range ∘ A) (range ∘ B) (range ∘ C) ψ₀ 0)
    (hf₀ : HS.IsTriangleMultiplicities A B C ψ₀ f₀)
    (h₀ : f₀ p₀ = 0) (h₀T : ∀ q ∈ T, f₀ q = 0)
    (h₀band : ∀ k, k ≠ F.μ → ∀ s r, |r| < 1 / 2 → r ≠ wave va s → r ≠ wave vb s → r ≠ wave vc s →
      (r ∉ uIcc (wave va s) (wave vb s) ∨ r ∉ uIcc (wave vb s) (wave vc s)) →
        f₀ (F.band k (s, r)) = 0)
    {z : Gen A C}
    {ψ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C)) x.1 y.1 z.1}
    {f : S → ℤ} (hμ : IsTriangleIndex (range ∘ A) (range ∘ B) (range ∘ C) ψ 0)
    (hf : HS.IsTriangleMultiplicities A B C ψ f)
    (hnn : ∀ p ∉ circleSet A ∪ circleSet B ∪ circleSet C, 0 ≤ f p)
    (hP : ∀ θ i i₀, (∀ j, B F.μ (Circle.exp θ) ∉ range (A j)) →
      (∀ j, B F.μ (Circle.exp θ) ∉ range (C j)) → HasJump f (B F.μ) θ i →
      HasJump f₀ (B F.μ) θ i₀ →
      HasSpliceClasses F A B C p₀ T x y (i₀ - i)) :
    f p₀ = 0 ∧ z = z₀ ∧ ∀ p ∉ circleSet A ∪ circleSet B ∪ circleSet C, f p = f₀ p := by
  classical
  subst hA_def hB_def hC_def
  have hA := h.first.isCurveFamily
  have hB := h.first.isCurveFamily'
  have hC := h.second.isCurveFamily'
  have hAB := h.first.crosses_families
  have hBC := h.second.crosses_families
  have hAC := h.third.crosses_families
  have hBA : Crosses (waveFamily F vb γb) (waveFamily F va γa) := fun i j u w e hz =>
    hAB j i w u e.symm (by
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at hz ⊢
      linarith)
  have sa := h.first.small
  have sb := h.first.small'
  have sc := h.second.small'
  have ma := h.first.misses
  have mb := h.first.misses'
  have mc := h.second.misses'
  -- the jumps of the two classes on the middle family
  choose τ hτa hτc using fun k => HS.exists_angle_notMem_two hA hB hC hBA hBC k
  choose i hi using fun k => HS.exists_hasJump_second hA hB hC hf (hτa k) (hτc k)
  choose i₀ hi₀ using fun k => HS.exists_hasJump_second hA hB hC hf₀ (hτa k) (hτc k)
  obtain ⟨c₁, g₁, c₂, g₂, hg₁, hμ₁, hg, hμm, hgj, hgT⟩ :=
    hP (τ F.μ) (i F.μ) (i₀ F.μ) (hτa _) (hτc _) (hi _) (hi₀ _)
  obtain ⟨-, -, s₁, t₁, -, -, -, -, -, hg₁B⟩ := exists_boundary_jumps hA hB hg₁
  obtain ⟨s', t', -, -, -, -, -, -, hgB, -⟩ := exists_boundary_jumps hB hC hg
  set j : Fin (t + 1) → ℤ := fun k =>
    crossCount (τ k) (s₁ k) (t₁ k) + crossCount (τ k) (s' k) (t' k) with hj_def
  have hjB : ∀ k, HasJump (g₁ + g₂) (waveFamily F vb γb k) (τ k) (j k) := fun k =>
    (hg₁B k _ (hτa k)).add (hgB k _ (hτc k))
  have hgμ : j F.μ = i₀ F.μ - i F.μ := (hjB F.μ).unique (hgj _ (hτa F.μ) (hτc F.μ))
  -- periodic classes of the first pair in the tunnels
  set N : Fin (t + 1) → ℤ := fun k => j k + i k - i₀ k with hN
  have hNμ : N F.μ = 0 := by simp only [hN, hgμ]; ring
  obtain ⟨πab, gab, hgab, hμab, hout, hjab, hjab'⟩ := h.first.exists_periodic_tunnels x N hNμ
  -- the class of discs from the top
  obtain ⟨φ, d, hd, hμφ, hdval⟩ := exists_spliced_difference hA hB hC hAB hBC hAC hμ₀ hf₀ hμ hf
    (isDomain_juxtapose x.2 x.2 x.2 hgab hg₁)
    ((isMaslovIndex_juxtapose hA hB hAB x.2 x.2 x.2 hμab hμ₁ 0).2 (add_zero 0).symm)
    hg hμm (z := z) fun k => ⟨τ k, i₀ k, hτa k, hτc k, by
      have e := ((hjab' k (τ k) (hτa k)).add (hjB k)).add (hi k)
      rw [show -N k + j k + i k = i₀ k by simp only [hN]; ring] at e
      convert e using 1
      abel, hi₀ k⟩
  simp only [Pi.add_apply] at hdval
  have hgab0 : ∀ p ∈ tripleOutside F (waveFamily F va γa) (waveFamily F vb γb)
      (waveFamily F vc γc), gab p = 0 := fun p hp => hout p ⟨fun e => hp.1 (Or.inl e), hp.2⟩
  have hdp₀ : d p₀ = g₁ p₀ + g₂ p₀ + f p₀ := by
    rw [hdval p₀ hp₀.1, hgab0 p₀ hp₀, h₀]
    ring
  obtain ⟨hflatj, pμ, hpμ, hpz₀, hpz⟩ := hflat z φ d hd
  -- one value out of the tunnels
  have hp₀' : p₀ ∈ tunnelOutside F (waveFamily F va γa) (waveFamily F vc γc) :=
    ⟨fun e => hp₀.1 (e.imp Or.inl id), hp₀.2⟩
  have hone : ∀ p ∈ tunnelOutside F (waveFamily F va γa) (waveFamily F vc γc), d p = g₁ p₀ +
    g₂ p₀ + f p₀ :=
    fun p hp => (h.third.eq_on_tunnelOutside h.connected hd hflatj hp hp₀').trans hdp₀
  -- the index
  obtain ⟨Dg, hDg0, hDg⟩ := h.third.exists_degree (p₀ := p₀) fun e => hp₀.1 (e.imp Or.inl id)
  have key := hDg z₀ ((hDg0 z₀).2 htop) z φ _ (g₁ p₀ + g₂ p₀ + f p₀) d hμφ hd hone
  have hp₀nn := hnn p₀ hp₀.1
  have hn0 : f p₀ = 0 := by omega
  have hDz : Dg z = 0 := by omega
  have hz : z = z₀ := Subtype.ext (eq_of_common_points hA z.2.1 z₀.2.1 fun k => by
    rcases eq_or_ne k F.μ with rfl | hk
    · exact ⟨pμ, hpμ, hpz, hpz₀⟩
    · refine ⟨_, ⟨Circle.exp (waveArg va vc), ?_⟩, (hDg0 z).1 hDz k hk, htop k hk⟩
      rw [waveFamily_exp va γa hk]
      simp [topPoint, topAngle, F.isPositiveAt_band k])
  refine ⟨hn0, hz, ?_⟩
  subst hz
  -- nothing at the meridian
  have hgzero : ∀ p ∉ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb) ∪
      circleSet (waveFamily F vc γc), g₁ p + g₂ p = 0 :=
      hgT fun q hq => by
    have hqo : q ∈ tunnelOutside F (waveFamily F va γa) (waveFamily F vc γc) :=
      ⟨fun e => (hT hq).1 (e.imp Or.inl id), (hT hq).2⟩
    have e := hdval q (hT hq).1
    rw [hone q hqo, hn0, hgab0 q (hT hq), h₀T q hq] at e
    linarith [hnn q (hT hq).1]
  have hgp : g₁ p₀ + g₂ p₀ = 0 := hgzero p₀ hp₀.1
  -- the passages on the waves
  obtain ⟨sA, tA, sC, tC, esA, etA, esC, etC, hjA, hjC⟩ := exists_boundary_jumps hA hC hd
  have hturn : ∀ {P : Fin (t + 1) → Circle → S}, IsCurveFamily P → ∀ {u w : Fin (t + 1) → ℝ},
      SymmetricProductSpace.mk (fun k => P k (Circle.exp (u k))) =
        SymmetricProductSpace.mk (fun k => P k (Circle.exp (w k))) →
      ∀ k, ∃ m : ℤ, ∀ θ, crossCount θ (u k) (w k) = m := fun hP u w e k => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (congrFun ((isClosedEmbedding_mk_curves hP).injective e.symm) k)
    exact ⟨m, fun θ => by rw [hm, DomainDetermines.crossCount_add_int_mul]⟩
  choose mA hmA using hturn hA (esA.trans etA.symm)
  choose mC hmC using hturn hC (esC.trans etC.symm)
  have hoffW : ∀ {u u' : ℝ × ℝ} {γ γ' : Circle → S}, |u.1| + |u.2| ≤ 1 / 4 →
      |u'.1| + |u'.2| ≤ 1 / 4 → MissesTunnels F γ → MissesTunnels F γ' → ∀ {k}, k ≠ F.μ →
      ∀ {s}, wave u s ≠ wave u' s →
      ∀ j, waveFamily F u γ k (Circle.exp s) ∉ range (waveFamily F u' γ' j) := by
    intro u u' γ γ' hu hu' hγ hγ' k hk s hne j hj
    rw [waveFamily_exp u γ hk] at hj
    exact hne (eq_wave_of_mem_waveFamily (p := (s, wave u s)) (hu'.trans (by norm_num)) hγ' hk
      ((abs_wave_le u s).trans (hu.trans (by norm_num))) hj).2
  have htun : ∀ k, k ≠ F.μ → mA k = 0 ∧ mC k = 0 ∧ N k = 0 := fun k hk =>
    h.passages_eq_zero hk (eq_of_domain_component hA hC hd) (eq_of_domain_component hA hB hgab)
    (by
      intro s r hr
      have hne : ∀ {u : ℝ × ℝ}, |u.1| + |u.2| ≤ 1 / 4 → r ≠ wave u s := fun hu e => by
        rw [e] at hr
        linarith [(abs_wave_le _ s).trans hu]
      have houts : ∀ j, j ≠ F.μ → ∀ q : ℝ × ℝ, |q.2| < 1 → tunnelBand F j q ≠ F.band k (s, r) := by
        intro j hj q hq e
        have h1 : |q.2 / 2| < 1 := by
          rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
          linarith [abs_nonneg q.2]
        have h2 : |r| < 1 := by rw [hr]; norm_num
        obtain rfl := F.band_disjoint j k (q.1, q.2 / 2) (s, r) h1 h2 e
        have h3 := ((F.isBand j).injective (q.1, q.2 / 2) (s, r) h1 h2 e).1
        simp only at h3
        rw [← h3, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hr
        linarith
      refine ⟨?_, hout _ ⟨band_notMem_families sa sb ma mb hk hr.le (hne sa) (hne sb), houts⟩⟩
      rw [hone _ ⟨band_notMem_families sa sc ma mc hk hr.le (hne sa) (hne sc), houts⟩, hn0, hgp,
        add_zero])
    (by
      intro s r hr ha hb hc hloc
      have hp : F.band k (s, r) ∉ circleSet (waveFamily F va γa) ∪ circleSet (waveFamily F vb γb) ∪
          circleSet (waveFamily F vc γc) := by
        rintro (e | e)
        · exact band_notMem_families sa sb ma mb hk hr.le ha hb e
        · exact band_notMem_families sa sc ma mc hk hr.le ha hc (Or.inr e)
      rw [hdval _ hp, h₀band k hk s r hr ha hb hc hloc]
      linarith [hnn _ hp, hgzero _ hp])
    (fun s hne => by simpa [hmA] using hjA k s (hoffW sa sc ma mc hk hne))
    (fun s hne => by simpa [hmC] using hjC k s (hoffW sc sa mc ma hk hne))
    fun s hne => hjab k s (hoffW sa sb ma mb hk hne)
  -- nothing anywhere
  have hNz : ∀ k, N k = 0 := fun k => by
    rcases eq_or_ne k F.μ with rfl | hk
    exacts [hNμ, (htun k hk).2.2]
  have hgab_zero := eq_zero_of_jumps hA hB hAB hgab (fun k θ hθ => hNz k ▸ hjab k θ hθ)
    (fun k θ hθ => by simpa [hNz k] using hjab' k θ hθ) (fun e => hp₀.1 (Or.inl e))
    (hgab0 p₀ hp₀)
  have hd_zero := eq_zero_of_jumps hA hC hAC hd (fun k θ hθ => ?_) (fun k θ hθ => ?_)
    (fun e => hp₀.1 (e.imp Or.inl id)) (by rw [hdp₀, hgp, hn0, add_zero])
  · intro p hp
    have e := hdval p hp
    rw [hd_zero p fun e => hp (e.imp Or.inl id), hgab_zero p fun e => hp (Or.inl e)] at e
    linarith [hgzero p hp]
  · rcases eq_or_ne k F.μ with rfl | hk
    · exact hflatj θ hθ
    · simpa [hmA, (htun k hk).1] using hjA k θ hθ
  · rcases eq_or_ne k F.μ with rfl | hk
    swap
    · simpa [hmC, (htun k hk).2.1] using hjC k θ hθ
    have hj := hjC F.μ θ hθ
    have := h.third.jump_eq_zero h.connected hd hflatj hθ hj
    rwa [this] at hj

omit [PreconnectedSpace S] in
/-- **The constant loop**: at every common point a class without domain of index zero. -/
theorem exists_null_loop {A B : Fin (t + 1) → Circle → S} (hA : IsCurveFamily A)
    (hB : IsCurveFamily B) (hAB : Crosses A B) (x : Gen A B) :
    ∃ c : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) x.1 x.1,
      IsDomain (range ∘ A) (range ∘ B) c 0 ∧ IsMaslovIndex (range ∘ A) (range ∘ B) c 0 := by
  let φ : WhitneyClass (torus (range ∘ A)) (torus (range ∘ B)) x.1 x.1 :=
    (WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)
  obtain ⟨μ, hμ₁, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex hA hB hAB φ
  obtain ⟨f, hf⟩ := exists_isDomain (a := range ∘ A) (b := range ∘ B) φ
  obtain ⟨r, -, -, hrd, hrμ⟩ := exists_inverse_class hA hB hAB x.2 x.2 φ
  exact ⟨_, (isDomain_juxtapose x.2 x.2 x.2 hf (hrd f hf)).congr fun p _ => by simp,
    (isMaslovIndex_juxtapose hA hB hAB x.2 x.2 x.2 hμ₁ (hrμ μ hμ₁) 0).2 (by ring)⟩

omit [PreconnectedSpace S] in
/-- A periodic class of the last two families gives loops to splice. -/
theorem hasSpliceClasses_of_periodic {A B C : Fin (t + 1) → Circle → S} (hA : IsCurveFamily A)
    (hB : IsCurveFamily B) (hAB : Crosses A B) (x : Gen A B) {y : Gen B C}
    {πm : WhitneyClass (torus (range ∘ B)) (torus (range ∘ C)) y.1 y.1} {g : S → ℤ} {p₀ : S}
    {T : Set S} {n : ℤ} (hg : IsDomain (range ∘ B) (range ∘ C) πm g)
    (hμ : IsMaslovIndex (range ∘ B) (range ∘ C) πm (2 * g p₀))
    (hgj : ∀ θ, (∀ j, B F.μ (Circle.exp θ) ∉ range (C j)) → HasJump g (B F.μ) θ n)
    (hgT : (∀ q ∈ T, g q ≤ g p₀) → ∀ p ∉ circleSet B ∪ circleSet C, g p = 0) :
    HasSpliceClasses F A B C p₀ T x y n := by
  obtain ⟨c, hc, hcμ⟩ := exists_null_loop hA hB hAB x
  refine ⟨c, 0, πm, g, hc, hcμ, hg, by simpa using hμ, fun θ _ hθ => by simpa using hgj θ hθ,
    fun hq p hp => ?_⟩
  simpa using hgT (fun q hq' => by simpa using hq q hq') p
    fun e => hp (e.elim (fun e => Or.inl (Or.inr e)) Or.inr)

/-- The classes of index zero with periodic classes of the last two families for the two jumps. -/
theorem IsMoveTriple.eq_of_index_zero_of_periodic (h : IsMoveTriple F va vb vc γa γb γc)
    (hA_def : A = waveFamily F va γa) (hB_def : B = waveFamily F vb γb)
    (hC_def : C = waveFamily F vc γc) {p₀ : S} (hp₀ : p₀ ∈ tripleOutside F A B C) {T : Set S}
    (hT : T ⊆ tripleOutside F A B C)
    (htop : ∀ k, k ≠ F.μ → topPoint F.band va vc k ∈ SymmetricProductSpace.points z₀.1)
    (hflat : HasFlatDiscs F A C z₀)
    {ψ₀ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C)) x.1 y.1 z₀.1}
    {f₀ : S → ℤ} (hμ₀ : IsTriangleIndex (range ∘ A) (range ∘ B) (range ∘ C) ψ₀ 0)
    (hf₀ : HS.IsTriangleMultiplicities A B C ψ₀ f₀)
    (h₀ : f₀ p₀ = 0) (h₀T : ∀ q ∈ T, f₀ q = 0)
    (h₀band : ∀ k, k ≠ F.μ → ∀ s r, |r| < 1 / 2 → r ≠ wave va s → r ≠ wave vb s → r ≠ wave vc s →
      (r ∉ uIcc (wave va s) (wave vb s) ∨ r ∉ uIcc (wave vb s) (wave vc s)) →
        f₀ (F.band k (s, r)) = 0)
    {z : Gen A C}
    {ψ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C)) x.1 y.1 z.1}
    {f : S → ℤ} (hμ : IsTriangleIndex (range ∘ A) (range ∘ B) (range ∘ C) ψ 0)
    (hf : HS.IsTriangleMultiplicities A B C ψ f)
    (hnn : ∀ p ∉ circleSet A ∪ circleSet B ∪ circleSet C, 0 ≤ f p)
    (hP : ∀ θ i i₀, (∀ j, B F.μ (Circle.exp θ) ∉ range (A j)) →
      (∀ j, B F.μ (Circle.exp θ) ∉ range (C j)) → HasJump f (B F.μ) θ i →
      HasJump f₀ (B F.μ) θ i₀ →
      ∃ (πm : WhitneyClass (torus (range ∘ B)) (torus (range ∘ C)) y.1 y.1) (g : S → ℤ),
        IsDomain (range ∘ B) (range ∘ C) πm g ∧
        IsMaslovIndex (range ∘ B) (range ∘ C) πm (2 * g p₀) ∧
        (∀ θ, (∀ j, B F.μ (Circle.exp θ) ∉ range (C j)) → HasJump g (B F.μ) θ (i₀ - i)) ∧
        ((∀ q ∈ T, g q ≤ g p₀) → ∀ p ∉ circleSet B ∪ circleSet C, g p = 0)) :
    f p₀ = 0 ∧ z = z₀ ∧ ∀ p ∉ circleSet A ∪ circleSet B ∪ circleSet C, f p = f₀ p :=
  h.eq_of_spliceClasses hA_def hB_def hC_def hp₀ hT htop hflat hμ₀ hf₀ h₀ h₀T h₀band hμ hf hnn
    fun θ i i₀ ha hc hi hi₀ =>
      let ⟨_, _, hg, hμg, hgj, hgT⟩ := hP θ i i₀ ha hc hi hi₀
      hasSpliceClasses_of_periodic (hA_def ▸ h.first.isCurveFamily)
        (hB_def ▸ h.first.isCurveFamily') (hA_def ▸ hB_def ▸ h.first.crosses_families) x hg hμg
        hgj hgT

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
