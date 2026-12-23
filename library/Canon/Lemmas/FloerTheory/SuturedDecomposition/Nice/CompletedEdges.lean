/-
The completed edges of a cut with straight ends are simple closed curves.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.FirstStageData
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.SmoothCircles

/-!
# The completed edges

In the double each edge of a cut with straight ends continues through the bands into its mirror
image.  The result is locally the regular zero set of a function with the region, its mirror image
and the angles inside on the non-negative side, so it consists of smooth circles; each of them
runs through a band.

## Main results

* `FarFloer.Sutured.exists_completedEdges`: the completed edges as a family of circles.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace FarFloer.Sutured

namespace CompletedEdges

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {ι : Type}
  {K : Surface.EndCollars S ι} {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  (d : DoubledCollars K Y)

theorem middle_mem_bandStrip (θ : ℝ) : (θ : ℂ) * Complex.I ∈ bandStrip := by simp [bandStrip]

theorem τ_middle (i : ι) (θ : ℝ) : d.τ (d.band i (θ * Complex.I)) = d.band i (θ * Complex.I) := by
  rw [d.τ_band i _ (middle_mem_bandStrip θ)]
  congr 1
  simp

theorem middle_notMem_range (i : ι) (θ : ℝ) : d.band i (θ * Complex.I) ∉ range d.j := by
  rintro ⟨p, hp⟩
  exact d.notMem_range p ⟨p, by rw [hp, τ_middle]⟩

/-- A subset of the surface, its mirror image, and the middle points at given angles. -/
def doubleSet (A : ι → Set ℝ) (E : Set S) : Set Y :=
  d.j '' E ∪ d.τ '' (d.j '' E) ∪ {y | ∃ i, ∃ θ ∈ A i, d.band i (θ * Complex.I) = y}

theorem j_mem_doubleSet_iff {A : ι → Set ℝ} {E : Set S} (p : S) :
    d.j p ∈ doubleSet d A E ↔ p ∈ E := by
  constructor
  · rintro ((⟨q, hq, he⟩ | ⟨_, ⟨q, -, rfl⟩, he⟩) | ⟨i, θ, -, he⟩)
    · exact d.isOpenEmbedding.injective he ▸ hq
    · exact absurd ⟨p, he.symm⟩ (d.notMem_range q)
    · exact absurd ⟨p, he.symm⟩ (middle_notMem_range d i θ)
  · exact fun hp => Or.inl (Or.inl ⟨p, hp, rfl⟩)

theorem τ_mem_doubleSet {A : ι → Set ℝ} {E : Set S} {y : Y} (hy : y ∈ doubleSet d A E) :
    d.τ y ∈ doubleSet d A E := by
  rcases hy with (⟨p, hp, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨i, θ, hθ, rfl⟩
  · exact Or.inl (Or.inr ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  · rw [d.involutive]
    exact Or.inl (Or.inl ⟨p, hp, rfl⟩)
  · exact Or.inr ⟨i, θ, hθ, (τ_middle d i θ).symm⟩

theorem τ_mem_doubleSet_iff {A : ι → Set ℝ} {E : Set S} (y : Y) :
    d.τ y ∈ doubleSet d A E ↔ y ∈ doubleSet d A E :=
  ⟨fun h => by simpa [d.involutive y] using τ_mem_doubleSet d h, τ_mem_doubleSet d⟩

theorem band_mem_doubleSet_iff {A : ι → Set ℝ} {E : Set S}
    (hA : ∀ i θ φ, Circle.exp θ = Circle.exp φ → θ ∈ A i → φ ∈ A i)
    (hE : ∀ i, ∀ z ∈ Surface.collarStrip, K.map i z ∈ E ↔ z.im ∈ A i)
    (i : ι) {z : ℂ} (hz : z ∈ bandStrip) :
    d.band i z ∈ doubleSet d A E ↔ z.im ∈ A i := by
  have hpos : ∀ w ∈ Surface.collarStrip, d.band i w ∈ doubleSet d A E ↔ w.im ∈ A i := fun w hw => by
    rw [d.band_eq i w hw, j_mem_doubleSet_iff, hE i w hw]
  rcases lt_trichotomy z.re 0 with h | h | h
  · have hw : -conj z ∈ Surface.collarStrip :=
      ⟨by simpa using h, by simpa using neg_lt.1 (abs_lt.1 hz).1⟩
    rw [← τ_mem_doubleSet_iff, d.τ_band i z hz, hpos _ hw]
    simp
  · have hzI : z = (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [h]
    constructor
    · rintro ((⟨p, -, hp⟩ | ⟨_, ⟨p, -, rfl⟩, hp⟩) | ⟨i', θ, hθ, he⟩)
      · exact absurd ⟨p, hp.trans (congrArg (d.band i) hzI)⟩ (middle_notMem_range d i z.im)
      · refine absurd ⟨p, ?_⟩ (middle_notMem_range d i z.im)
        have := congrArg d.τ hp
        rwa [d.involutive, hzI, τ_middle] at this
      · obtain ⟨hi, -, hexp⟩ := (d.band_eq_iff i' i _ (middle_mem_bandStrip θ) z hz).1 he
        subst hi
        exact hA i' θ z.im (by simpa using hexp) hθ
    · exact fun hθ => Or.inr ⟨i, z.im, hθ, (congrArg (d.band i) hzI).symm⟩
  · exact hpos z ⟨h, (abs_lt.1 hz).2⟩

/-- Near a point of an open copy the zero set and the side of a function are carried along. -/
theorem exists_localFunction_j [RiemannSurface S] [RiemannSurface Y] {A A' : ι → Set ℝ}
    {E W : Set S} {p : S} {V : Set S} {g : S → ℝ} (hV : IsOpen V) (hp : p ∈ V)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ g V) (hne : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) g p ≠ 0)
    (hV' : ∀ q ∈ V, (q ∈ E ↔ g q = 0) ∧ (q ∈ W ↔ 0 ≤ g q)) :
    ∃ (U : Set Y) (f : Y → ℝ), IsOpen U ∧ d.j p ∈ U ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f U ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f (d.j p) ≠ 0 ∧
      ∀ y ∈ U, (y ∈ doubleSet d A E ↔ f y = 0) ∧ (y ∈ doubleSet d A' W ↔ 0 ≤ f y) := by
  have : Nonempty S := ⟨p⟩
  obtain ⟨e, hes, hec, hsymm, -⟩ := FloerAnalysis.exists_openPartialHomeomorph_of_det_pos hV
    d.contMDiff_j.contMDiffOn d.isOpenEmbedding.injective.injOn fun x _ => d.det_j_pos x
  have hpt : d.j p ∈ e.target := hec ▸ e.map_source (hes ▸ hp)
  refine ⟨e.target, g ∘ e.symm, e.open_target, hpt,
    hg.comp hsymm fun y hy => hes ▸ e.map_target hy, ?_, fun y hy => ?_⟩
  · intro h0
    have hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (g ∘ e.symm) (d.j p) :=
      ((hg.comp hsymm fun y hy => hes ▸ e.map_target hy).contMDiffAt
        (e.open_target.mem_nhds hpt)).mdifferentiableAt (by simp)
    have hev : (g ∘ e.symm) ∘ d.j =ᶠ[𝓝 p] g := eventually_of_mem (hV.mem_nhds hp) fun q hq => by
      show g (e.symm (d.j q)) = g q
      rw [← hec, e.left_inv (hes ▸ hq)]
    apply hne
    rw [← hev.mfderiv_eq, mfderiv_comp p hf ((d.contMDiff_j p).mdifferentiableAt (by simp)), h0,
      ContinuousLinearMap.zero_comp]
    rfl
  · have hy' : e.symm y ∈ V := hes ▸ e.map_target hy
    have hye : d.j (e.symm y) = y := by rw [← hec, e.right_inv hy]
    rw [show y ∈ doubleSet d A E ↔ e.symm y ∈ E by conv_lhs => rw [← hye, j_mem_doubleSet_iff],
      show y ∈ doubleSet d A' W ↔ e.symm y ∈ W by conv_lhs => rw [← hye, j_mem_doubleSet_iff]]
    exact hV' _ hy'

/-- The closure of a periodic set depends on the point of the circle only. -/
theorem mem_closure_of_exp_eq {s : Set ℝ} (hper : ∀ θ, θ + 2 * Real.pi ∈ s ↔ θ ∈ s) {θ φ : ℝ}
    (h : Circle.exp θ = Circle.exp φ) (hθ : θ ∈ closure s) : φ ∈ closure s := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have h1 : Periodic (fun x => x ∈ closure s) (2 * Real.pi) := fun x => propext <| by
    have h2 : (fun y => y + 2 * Real.pi) ⁻¹' s = s := Set.ext hper
    have h3 := (Homeomorph.addRight (2 * Real.pi)).preimage_closure s
    simp only [Homeomorph.coe_addRight, h2] at h3
    exact Set.ext_iff.1 h3 x
  have := h1.zsmul k φ
  simp only [zsmul_eq_mul] at this
  rw [← this]
  rwa [← hk]

/-- Next to an isolated point of the frontier of a regular open set of the line the set lies on
exactly one side. -/
theorem exists_side {s : Set ℝ} (hs : IsOpen s) (hreg : interior (closure s) = s) {a δ : ℝ}
    (hδ : 0 < δ) (ha : a ∈ frontier s) (hiso : ∀ θ ∈ frontier s, |θ - a| < δ → θ = a) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ θ, |θ - a| < δ → (θ ∈ closure s ↔ 0 ≤ ε * (θ - a)) := by
  have hac : a ∈ closure s := frontier_subset_closure ha
  have hside : ∀ I : Set ℝ, IsPreconnected I → (∀ θ ∈ I, |θ - a| < δ ∧ θ ≠ a) →
      I ⊆ s ∨ Disjoint I (closure s) := by
    intro I hI hmem
    by_cases hne : (I ∩ closure s).Nonempty
    · refine Or.inl fun x hx => ?_
      have hsub : I ⊆ s ∪ (closure s)ᶜ := fun θ hθ => by
        by_contra hn
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
        exact (hmem θ hθ).2 (hiso θ (by rw [hs.frontier_eq]; exact ⟨hn.2, hn.1⟩) (hmem θ hθ).1)
      obtain ⟨y, hyI, hy⟩ := hne
      exact (hI.subset_left_of_subset_union hs isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) hsub
        ⟨y, hyI, (hsub hyI).resolve_right fun h => h hy⟩) hx
    · exact Or.inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne))
  have hl := hside (Ioo (a - δ) a) isPreconnected_Ioo fun θ h =>
    ⟨abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩, h.2.ne⟩
  have hr := hside (Ioo a (a + δ)) isPreconnected_Ioo fun θ h =>
    ⟨abs_lt.2 ⟨by linarith [h.1], by linarith [h.2]⟩, h.1.ne'⟩
  have hsplit : ∀ θ, |θ - a| < δ → θ ∈ Ioo (a - δ) a ∨ θ = a ∨ θ ∈ Ioo a (a + δ) := by
    intro θ hθ
    obtain ⟨h1, h2⟩ := abs_lt.1 hθ
    rcases lt_trichotomy θ a with h | h | h
    · exact Or.inl ⟨by linarith, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨h, by linarith⟩)
  rcases hl with hl | hl <;> rcases hr with hr | hr
  · have hsub : Ioo (a - δ) (a + δ) ⊆ closure s := by
      intro θ hθ
      rcases hsplit θ (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) with h | rfl | h
      · exact subset_closure (hl h)
      · exact hac
      · exact subset_closure (hr h)
    have : a ∈ s := hreg ▸ interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩
    rw [hs.frontier_eq] at ha
    exact absurd this ha.2
  · refine ⟨-1, by norm_num, fun θ hθ => ?_⟩
    rcases hsplit θ hθ with h | rfl | h
    · exact iff_of_true (subset_closure (hl h)) (by linarith [h.2])
    · simp [hac]
    · exact iff_of_false (disjoint_left.1 hr h) (by linarith [h.1])
  · refine ⟨1, one_ne_zero, fun θ hθ => ?_⟩
    rcases hsplit θ hθ with h | rfl | h
    · exact iff_of_false (disjoint_left.1 hl h) (by linarith [h.2])
    · simp [hac]
    · exact iff_of_true (subset_closure (hr h)) (by linarith [h.1])
  · exfalso
    obtain ⟨θ, hθ, hθs⟩ := mem_closure_iff.1 hac (Ioo (a - δ) (a + δ)) isOpen_Ioo
      ⟨by linarith, by linarith⟩
    rcases hsplit θ (abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩) with h | h | h
    · exact disjoint_left.1 hl h (subset_closure hθs)
    · rw [hs.frontier_eq] at ha
      exact ha.2 (h ▸ hθs)
    · exact disjoint_left.1 hr h (subset_closure hθs)

/-- The exponential is injective on an interval of length two. -/
theorem injOn_exp_Ioo (θ : ℝ) : InjOn Circle.exp (Ioo (θ - 1) (θ + 1)) := fun x hx y hy he => by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 he
  have : k = 0 := by
    by_contra hk0
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have h2 : |x - y| < 2 := abs_lt.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    rw [show x - y = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul,
      abs_of_pos Real.two_pi_pos] at h2
    nlinarith [Real.two_le_pi]
  simpa [this] using hk

/-- A point of the circle is taken at most once on such an interval. -/
theorem finite_exp_fibre (b θ : ℝ) :
    ({t | Circle.exp t = Circle.exp b} ∩ Icc (θ - 1) (θ + 1)).Finite := by
  refine Set.Subsingleton.finite fun x hx y hy => ?_
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hx.1.trans hy.1.symm)
  have : k = 0 := by
    by_contra hk0
    have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have h2 : |x - y| ≤ 2 :=
      abs_le.2 ⟨by linarith [hx.2.1, hy.2.2], by linarith [hx.2.2, hy.2.1]⟩
    rw [show x - y = (k : ℝ) * (2 * Real.pi) by linarith, abs_mul,
      abs_of_pos Real.two_pi_pos] at h2
    nlinarith [Real.two_le_pi]
  simpa [this] using hk

end CompletedEdges

open CompletedEdges

/-- **The completed edges are circles.**  In the double the completion of the edges of one kind is
a family of disjoint smooth circles, each of which passes a band at a line of that kind. -/
theorem exists_completedEdges {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {C : _root_.Sutured.SurfaceCut S} {ι : Type} [Finite ι]
    (G : StraightEnds C ι) {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    [CompactSpace Y] (d : DoubledCollars G.collars Y) (c : Bool) :
    ∃ (n : ℕ) (k : Fin n → Circle → Y), HeegaardFloer.CurveFamily.IsCurveFamily k ∧
      (∀ m, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => k m (Circle.exp θ)) ∧
      (⋃ m, range (k m)) = d.completed (G.line c) (edgeOf C c) ∧
      ∀ m, ∃ i, ∃ a ∈ G.line c i,
        d.band i ((-(1 / 2) : ℝ) + (a : ℂ) * Complex.I) ∈ range (k m) := by
  set A : ι → Set ℝ := fun i => {θ | ∃ a ∈ G.line c i, Circle.exp θ = Circle.exp a} with hAdef
  set B : ι → Set ℝ := fun i => closure (G.inside i)
  set X : Set Y := doubleSet d A (edgeOf C c) with hXdef
  set W : Set Y := doubleSet d B C.region
  have hA : ∀ i θ φ, Circle.exp θ = Circle.exp φ → θ ∈ A i → φ ∈ A i :=
    fun i θ φ he ⟨a, ha, h⟩ => ⟨a, ha, he ▸ h⟩
  have hB : ∀ i θ φ, Circle.exp θ = Circle.exp φ → θ ∈ B i → φ ∈ B i :=
    fun i θ φ he h => mem_closure_of_exp_eq (G.periodic_inside i) he h
  have hbX : ∀ i, ∀ z ∈ bandStrip, d.band i z ∈ X ↔ z.im ∈ A i := fun i z hz =>
    band_mem_doubleSet_iff d hA (G.mem_edge c) i hz
  have hbW : ∀ i, ∀ z ∈ bandStrip, d.band i z ∈ W ↔ z.im ∈ B i := fun i z hz =>
    band_mem_doubleSet_iff d hB G.mem_region i hz
  have hcompleted : d.completed (G.line c) (edgeOf C c) = X := by
    ext y
    constructor
    · rintro (h | ⟨i, a, ha, he⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, a, ⟨a, ha, rfl⟩, he⟩
    · rintro (h | ⟨i, θ, ⟨a, ha, hexp⟩, he⟩)
      · exact Or.inl h
      · refine Or.inr ⟨i, a, ha, he ▸ ?_⟩
        exact (d.band_eq_iff i i _ (middle_mem_bandStrip a) _ (middle_mem_bandStrip θ)).2
          ⟨rfl, by simp, by simpa using hexp.symm⟩
  rw [hcompleted]
  -- the completion is closed
  have hE : IsClosed (edgeOf C c) := by
    cases c
    · exact C.isClosed_edgeB
    · exact C.isClosed_edgeA
  have hXc : IsClosed X := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro y hy
    rcases d.cover y with ⟨p, rfl⟩ | ⟨p, hp⟩ | ⟨i, θ, rfl⟩
    · refine mem_of_superset ((d.isOpenEmbedding.isOpenMap _ hE.isOpen_compl).mem_nhds
        ⟨p, fun h => hy ((j_mem_doubleSet_iff d p).2 h), rfl⟩) ?_
      rintro _ ⟨q, hq, rfl⟩ h
      exact hq ((j_mem_doubleSet_iff d q).1 h)
    · have hn : p ∉ edgeOf C c := fun h => hy
        ((τ_mem_doubleSet_iff d y).1 (hp ▸ (j_mem_doubleSet_iff d p).2 h))
      refine mem_of_superset (((d.isOpenEmbedding.isOpenMap _ hE.isOpen_compl).preimage
        d.contMDiff_τ.continuous).mem_nhds ⟨p, hn, hp⟩) ?_
      rintro z ⟨q, hq, hqz⟩ h
      exact hq ((j_mem_doubleSet_iff d q).1 (hqz ▸ (τ_mem_doubleSet_iff d z).2 h))
    · have hθ : θ ∉ A i := fun h => hy ((hbX i _ (middle_mem_bandStrip θ)).2 (by simpa using h))
      have hAc : IsClosed (A i) := by
        have : A i = Circle.exp ⁻¹' (Circle.exp '' (G.line c i : Set ℝ)) := by
          ext t
          simp [hAdef, eq_comm]
        rw [this]
        exact ((G.line c i).finite_toSet.image _).isClosed.preimage Circle.exp.continuous
      set U : Set ℂ := bandStrip ∩ Complex.im ⁻¹' ((A i)ᶜ ∩ Ioo (θ - 1) (θ + 1))
      have hU : IsOpen U := isOpen_bandStrip.inter
        ((hAc.isOpen_compl.inter isOpen_Ioo).preimage Complex.continuous_im)
      obtain ⟨e, hes, hec, -, -⟩ := FloerAnalysis.exists_openPartialHomeomorph_of_det_pos hU
        ((d.contMDiffOn_band i).mono inter_subset_left)
        (fun z hz w hw he => by
          obtain ⟨-, hre, him⟩ := (d.band_eq_iff i i z hz.1 w hw.1).1 he
          exact Complex.ext hre (injOn_exp_Ioo θ hz.2.2 hw.2.2 him))
        fun z hz => d.det_band_pos i z hz.1
      refine mem_of_superset (e.open_target.mem_nhds (hec ▸ e.map_source (hes ▸
        ⟨middle_mem_bandStrip θ, by simpa using hθ, by simp⟩))) fun z hz h => ?_
      have h1 : e.symm z ∈ U := hes ▸ e.map_target hz
      rw [← e.right_inv hz, hec, hbX i _ h1.1] at h
      exact h1.2.1 h
  -- it is locally a regular zero set
  have hloc : ∀ y ∈ X, ∃ (U : Set Y) (f : Y → ℝ), IsOpen U ∧ y ∈ U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f U ∧ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f y ≠ 0 ∧
      ∀ z ∈ U, (z ∈ X ↔ f z = 0) ∧ (z ∈ W ↔ 0 ≤ f z) := by
    rintro _ ((⟨p, hp, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩) | ⟨i, θ, hθ, rfl⟩)
    · obtain ⟨V, g, hV, hpV, hg, hne, hiff⟩ := G.regular c p hp
      exact exists_localFunction_j d hV hpV hg hne hiff
    · obtain ⟨V, g, hV, hpV, hg, hne, hiff⟩ := G.regular c p hp
      obtain ⟨U, f, hU, hpU, hf, hfne, hUiff⟩ :=
        exists_localFunction_j d (A := A) (A' := B) hV hpV hg hne hiff
      have hτ : ∀ y, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) d.τ y := fun y =>
        (d.contMDiff_τ y).mdifferentiableAt (by simp)
      have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f (d.j p) :=
        (hf.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp)
      have hfτ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (f ∘ d.τ) (d.τ (d.j p)) :=
        MDifferentiableAt.comp (g := f) (d.τ (d.j p)) ((d.involutive (d.j p)).symm ▸ hfd) (hτ _)
      refine ⟨d.τ ⁻¹' U, f ∘ d.τ, hU.preimage d.contMDiff_τ.continuous,
        show d.τ (d.τ (d.j p)) ∈ U by rwa [d.involutive],
        hf.comp d.contMDiff_τ.contMDiffOn fun y hy => hy, fun h0 => hfne ?_, fun y hy => ?_⟩
      · have hev : (f ∘ d.τ) ∘ d.τ = f := funext fun y => congrArg f (d.involutive y)
        rw [← hev, mfderiv_comp (d.j p) hfτ (hτ _), h0, ContinuousLinearMap.zero_comp]
      · rw [← τ_mem_doubleSet_iff d y, ← τ_mem_doubleSet_iff d (A := B) y]
        exact hUiff _ hy
    · -- in a band
      obtain ⟨a, ha, hexp⟩ := id hθ
      set L : Set ℝ := {t | ∃ c', ∃ b ∈ G.line c' i, Circle.exp t = Circle.exp b}
      have hLfr : L = frontier (G.inside i) := Set.ext fun t => (G.frontier_inside i t).symm
      have hθf : θ ∈ frontier (G.inside i) := hLfr ▸ ⟨c, a, ha, hexp⟩
      have hfin : ({t | t ∈ frontier (G.inside i)} ∩ Icc (θ - 1) (θ + 1)).Finite := by
        refine Finite.subset (finite_iUnion fun c' : Bool =>
          (G.line c' i).finite_toSet.biUnion fun b _ => finite_exp_fibre b θ) ?_
        rintro t ⟨ht, ht'⟩
        obtain ⟨c', b, hb, he⟩ := (G.frontier_inside i t).1 ht
        exact mem_iUnion.2 ⟨c', mem_biUnion hb ⟨he, ht'⟩⟩
      obtain ⟨δ, hδ, hδ1, hiso⟩ : ∃ δ > 0, δ ≤ 1 ∧
          ∀ t ∈ frontier (G.inside i), |t - θ| < δ → t = θ := by
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1
          ((hfin.sdiff (t := {θ})).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl))
        refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun t ht htd => ?_⟩
        by_contra hne
        refine hsub (show t ∈ Metric.ball θ δ by
          rw [Metric.mem_ball, Real.dist_eq]; exact htd.trans_le (min_le_left _ _))
          ⟨⟨ht, ?_⟩, hne⟩
        have := abs_lt.1 (htd.trans_le (min_le_right _ _))
        exact ⟨by linarith, by linarith⟩
      obtain ⟨ε, hε, hside⟩ := exists_side (G.isOpen_inside i) (G.interior_closure_inside i) hδ hθf
        hiso
      set U : Set ℂ := bandStrip ∩ Complex.im ⁻¹' Ioo (θ - δ) (θ + δ)
      have hU : IsOpen U := isOpen_bandStrip.inter (isOpen_Ioo.preimage Complex.continuous_im)
      have hUd : ∀ z ∈ U, |z.im - θ| < δ := fun z hz => abs_lt.2
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
      obtain ⟨e, hes, hec, hsymm, -⟩ := FloerAnalysis.exists_openPartialHomeomorph_of_det_pos hU
        ((d.contMDiffOn_band i).mono inter_subset_left)
        (fun z hz w hw he => by
          obtain ⟨-, hre, him⟩ := (d.band_eq_iff i i z hz.1 w hw.1).1 he
          refine Complex.ext hre (injOn_exp_Ioo θ ?_ ?_ him)
          · exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
          · exact ⟨by linarith [hw.2.1], by linarith [hw.2.2]⟩)
        fun z hz => d.det_band_pos i z hz.1
      have hθU : (θ : ℂ) * Complex.I ∈ U := ⟨middle_mem_bandStrip θ, by simp [hδ]⟩
      set φ : ℂ → ℝ := fun z => ε * (z.im - θ)
      have hφ : ContDiff ℝ ∞ φ := contDiff_const.mul (Complex.imCLM.contDiff.sub contDiff_const)
      have hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (φ ∘ e.symm) e.target :=
        hφ.contMDiff.comp_contMDiffOn hsymm
      have hye : d.band i (θ * Complex.I) ∈ e.target := hec ▸ e.map_source (hes ▸ hθU)
      refine ⟨e.target, φ ∘ e.symm, e.open_target, hye, hf, fun h0 => ?_, fun y hy => ?_⟩
      · have hev : (φ ∘ e.symm) ∘ d.band i =ᶠ[𝓝 ((θ : ℂ) * Complex.I)] φ :=
          eventually_of_mem (hU.mem_nhds hθU) fun z hz => by
            show φ (e.symm (d.band i z)) = φ z
            rw [← hec, e.left_inv (hes ▸ hz)]
        have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ ((θ : ℂ) * Complex.I) = 0 := by
          rw [← hev.mfderiv_eq, mfderiv_comp _ ((hf.contMDiffAt
            (e.open_target.mem_nhds hye)).mdifferentiableAt (by simp))
            (((d.contMDiffOn_band i).contMDiffAt (isOpen_bandStrip.mem_nhds
              (middle_mem_bandStrip θ))).mdifferentiableAt (by simp)), h0,
            ContinuousLinearMap.zero_comp]
          rfl
        have h2 : HasFDerivAt φ (ε • Complex.imCLM) ((θ : ℂ) * Complex.I) :=
          (Complex.imCLM.hasFDerivAt.sub_const θ).const_mul ε
        rw [mfderiv_eq_fderiv, h2.fderiv] at h1
        have h3 : (ε • Complex.imCLM : ℂ →L[ℝ] ℝ) Complex.I = (0 : ℂ →L[ℝ] ℝ) Complex.I :=
          DFunLike.congr_fun h1 Complex.I
        exact hε (by simpa using h3)
      · have hz : e.symm y ∈ U := hes ▸ e.map_target hy
        have hye' : d.band i (e.symm y) = y := by rw [← hec, e.right_inv hy]
        rw [show y ∈ X ↔ (e.symm y).im ∈ A i by conv_lhs => rw [← hye', hbX i _ hz.1],
          show y ∈ W ↔ (e.symm y).im ∈ B i by conv_lhs => rw [← hye', hbW i _ hz.1]]
        refine ⟨⟨fun hm => ?_, fun hm => ?_⟩, hside _ (hUd _ hz)⟩
        · obtain ⟨b, hb, he⟩ := hm
          have := hiso _ ((G.frontier_inside i _).2 ⟨c, b, hb, he⟩) (hUd _ hz)
          simp [φ, this]
        · have : (e.symm y).im = θ := by simpa [φ, hε, sub_eq_zero] using hm
          rw [this]
          exact hθ
  obtain ⟨n, k, hk, hks, hkX⟩ := exists_smoothCircles hXc hloc
  refine ⟨n, k, hk, hks, hkX, fun m => ?_⟩
  -- each circle passes a band
  have hclopen : ∀ T : Set Y, IsPreconnected T → T ⊆ X → (T ∩ range (k m)).Nonempty →
      T ⊆ range (k m) := by
    intro T hT hTX hne
    have hO : IsClosed (⋃ j : {j // j ≠ m}, range (k j)) :=
      isClosed_iUnion_of_finite fun j => (isCompact_range (hk.continuous _)).isClosed
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hT (range (k m)) _
      (isCompact_range (hk.continuous m)).isClosed hO (fun x hx => ?_) ?_).resolve_right ?_
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hkX ▸ hTX hx)
      rcases eq_or_ne j m with rfl | hjm
      · exact Or.inl hj
      · exact Or.inr (mem_iUnion.2 ⟨⟨j, hjm⟩, hj⟩)
    · rw [show range (k m) ∩ (⋃ j : {j // j ≠ m}, range (k j)) = ∅ from
        disjoint_iff_inter_eq_empty.1 (disjoint_iUnion_right.2 fun j : {j // j ≠ m} =>
          hk.disjoint (Ne.symm j.2)), inter_empty]
    · intro hsub
      obtain ⟨x, hxT, hxm⟩ := hne
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hxT)
      exact disjoint_left.1 (hk.disjoint (Ne.symm j.2)) hxm hj
  have hline : ∀ i, ∀ a ∈ G.line c i, ∀ t : ℝ, |t| < 1 →
      d.band i ((t : ℂ) + (a : ℂ) * Complex.I) ∈ range (k m) →
      d.band i ((-(1 / 2) : ℝ) + (a : ℂ) * Complex.I) ∈ range (k m) := by
    intro i a ha t ht hmem
    set γ : ℝ → Y := fun s => d.band i ((s : ℂ) + (a : ℂ) * Complex.I)
    have hγ : ∀ s ∈ Ioo (-1 : ℝ) 1, (s : ℂ) + (a : ℂ) * Complex.I ∈ bandStrip := fun s hs => by
      simpa [bandStrip] using abs_lt.2 hs
    refine hclopen (γ '' Ioo (-1) 1) (isPreconnected_Ioo.image γ
      (((d.contMDiffOn_band i).continuousOn.comp (by fun_prop) hγ))) ?_
      ⟨_, ⟨t, abs_lt.1 ht, rfl⟩, hmem⟩ ⟨-(1 / 2), by norm_num, rfl⟩
    rintro _ ⟨s, hs, rfl⟩
    exact (hbX i _ (hγ s hs)).2 (by simpa [hAdef] using ⟨a, ha, rfl⟩)
  have hedge : ∀ p ∈ edgeOf C c, ∀ F : S → Y, Continuous F → (∀ q ∈ edgeOf C c, F q ∈ X) →
      F p ∈ range (k m) → ∃ i, ∃ a ∈ G.line c i, ∃ z ∈ Surface.collarStrip,
        Circle.exp z.im = Circle.exp a ∧ F (G.collars.map i z) ∈ range (k m) := by
    intro p hp F hF hFX hFp
    obtain ⟨q, hqc, hqb⟩ := G.meets_below c p hp 1 ⟨one_pos, le_rfl⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hqb
    have hz' : z ∈ Surface.collarStrip := Surface.EndCollars.mem_strip le_rfl hz
    obtain ⟨a, ha, he⟩ := (G.mem_edge c i z hz').1 (connectedComponentIn_subset _ _ hqc)
    refine ⟨i, a, ha, z, hz', he, hclopen (F '' connectedComponentIn (edgeOf C c) p)
      (isPreconnected_connectedComponentIn.image F hF.continuousOn) ?_
      ⟨_, ⟨p, mem_connectedComponentIn hp, rfl⟩, hFp⟩ ⟨_, hqc, rfl⟩⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hFX u (connectedComponentIn_subset _ _ hu)
  have hm : k m 1 ∈ X := hkX ▸ mem_iUnion.2 ⟨m, 1, rfl⟩
  rcases hm with (⟨p, hp, he⟩ | ⟨_, ⟨p, hp, rfl⟩, he⟩) | ⟨i, θ, ⟨a, ha, hexp⟩, he⟩
  · obtain ⟨i, a, ha, z, hz, hexp, hmem⟩ := hedge p hp d.j d.isOpenEmbedding.continuous
      (fun q hq => (j_mem_doubleSet_iff d q).2 hq) ⟨1, he.symm⟩
    refine ⟨i, a, ha, hline i a ha z.re (abs_lt.2 ⟨by linarith [hz.1], hz.2⟩) ?_⟩
    rw [← d.band_eq i z hz] at hmem
    convert hmem using 1
    exact (d.band_eq_iff i i _ (by simpa [bandStrip] using collarStrip_subset_bandStrip hz) z
      (collarStrip_subset_bandStrip hz)).2 ⟨rfl, by simp, by simpa using hexp.symm⟩
  · obtain ⟨i, a, ha, z, hz, hexp, hmem⟩ := hedge p hp (d.τ ∘ d.j)
      (d.contMDiff_τ.continuous.comp d.isOpenEmbedding.continuous)
      (fun q hq => τ_mem_doubleSet d ((j_mem_doubleSet_iff d q).2 hq)) ⟨1, he.symm⟩
    have hzb := collarStrip_subset_bandStrip hz
    refine ⟨i, a, ha, hline i a ha (-z.re) (by simpa [bandStrip] using hzb) ?_⟩
    rw [comp_apply, ← d.band_eq i z hz, d.τ_band i z hzb] at hmem
    convert hmem using 1
    exact (d.band_eq_iff i i _ (by simpa [bandStrip] using hzb) _
      (by simpa [bandStrip] using hzb)).2 ⟨rfl, by simp, by simpa using hexp.symm⟩
  · refine ⟨i, a, ha, hline i a ha 0 (by simp) ?_⟩
    refine ⟨1, he.symm.trans ?_⟩
    exact (d.band_eq_iff i i _ (middle_mem_bandStrip θ) _ (by simp [bandStrip])).2
      ⟨rfl, by simp, by simpa using hexp⟩
end FarFloer.Sutured

end
