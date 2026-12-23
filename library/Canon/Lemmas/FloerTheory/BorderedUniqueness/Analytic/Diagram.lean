/-
The analytic diagram on the surface of a bordered code.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.AxisCurves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.SmoothSurface
import Canon.Lemmas.Surface.ComplementConnected

/-!
# The analytic diagram of a bordered code

The surface of a bordered diagram with a code carries a complex structure in which the circles and
loops are smooth, meet as in the code, and the chart of the code at the puncture is, turned by an
eighth of a turn and shrunk, the chart at the puncture of an analytic diagram.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsModel`: the diagram is drawn on the model as the code says.

## Main results

* `FloerTheory.BorderedUniqueness.exists_analyticDiagram`: the diagram.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric Function HeegaardFloer BorderedFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle directions)
open BorderedFloer.AnalyticDiagramTest renaming rotation → eighthTurn

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] {S : Set M} {g m : ℕ}

/-- The map `Φ` shows the analytic diagram `H` to be the diagram with surface `S`, α-circles `a`,
β-circles `b` and loops `l`, its chart at the puncture being the chart `c₀` turned back by an
eighth of a turn and shrunk by the factor `ρ`. -/
structure IsModel (H : AnalyticBorderedDiagram torusCircle) (hg : H.alphaCount = g)
    (Φ : H.Surface ≃ₜ S) (ρ : ℝ) (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M)
    (l : Fin 2 → Circle → M) (c₀ : OpenPartialHomeomorph S ℂ) : Prop where
  factor_mem : ρ ∈ Ioo (0 : ℝ) 1
  angle_eq : H.angle = directions
  puncture_eq : (Φ H.puncture : M) = l 0 1
  chart_eq : ∀ z ∈ ball (0 : ℂ) 1, Φ (H.endChart.symm z) = c₀.symm ((ρ : ℂ) * eighthTurn.symm z)
  mem_alpha : ∀ i x, x ∈ range (H.alpha (i.cast hg.symm)) ↔ (Φ x : M) ∈ range (a i)
  mem_beta : ∀ (j : Fin (g + 1)) x,
    x ∈ range (H.beta (j.cast (by omega))) ↔ (Φ x : M) ∈ range (b j)
  mem_arc : ∀ s x, x ∈ range (H.arc s) ↔ (Φ x : M) ∈ range (l s)

/-- The turn back by an eighth of a turn. -/
theorem rotation_symm_apply (z : ℂ) :
    eighthTurn.symm z = Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I) * z := by
  show (Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * z = _
  rw [← Complex.exp_neg]
  push_cast
  ring_nf

/-- The turn back keeps the norm. -/
theorem norm_rotation_symm (z : ℂ) : ‖eighthTurn.symm z‖ = ‖z‖ := by
  rw [← AnalyticDiagramTest.norm_rotation (eighthTurn.symm z), eighthTurn.apply_symm_apply]

/-- Each axis, turned, consists of the two ends of one arc. -/
private theorem axis_iff (i : Fin (2 * 1)) (z : ℂ) :
    (z = 0 ∨ ∃ q, torusCircle.matching q = i ∧
        z = (‖z‖ : ℂ) * Complex.exp ((directions q : ℂ) * Complex.I)) ↔
      ![(eighthTurn.symm z).im, (eighthTurn.symm z).re] i = 0 := by
  obtain ⟨w, rfl⟩ : ∃ w, z = eighthTurn w :=
    ⟨eighthTurn.symm z, (eighthTurn.apply_symm_apply z).symm⟩
  have hmul : ∀ (r : ℝ) (u : ℂ), (r : ℂ) * eighthTurn u = eighthTurn ((r : ℂ) * u) := fun r u =>
    mul_left_comm _ _ _
  have h0 : eighthTurn w = 0 ↔ w = 0 := by simp [eighthTurn]
  simp only [AnalyticDiagramTest.turned_direction, AnalyticDiagramTest.norm_rotation, hmul,
    eighthTurn.injective.eq_iff, h0, eighthTurn.symm_apply_apply]
  fin_cases i
  · constructor
    · rintro (rfl | ⟨q, hq, e⟩)
      · simp
      · rw [e]
        clear e
        fin_cases q <;> simp_all [torusCircle]
    · intro him
      simp at him
      rcases le_total 0 w.re with h | h
      · exact Or.inr ⟨0, rfl, Complex.ext (by
          simp [Complex.norm_eq_sqrt_sq_add_sq, him, Real.sqrt_sq h]) (by simp [him])⟩
      · exact Or.inr ⟨2, rfl, Complex.ext (by
          simp [Complex.norm_eq_sqrt_sq_add_sq, him, Real.sqrt_sq_eq_abs, abs_of_nonpos h])
          (by simp [him])⟩
  · constructor
    · rintro (rfl | ⟨q, hq, e⟩)
      · simp
      · rw [e]
        clear e
        fin_cases q <;> simp_all [torusCircle]
    · intro hre
      simp at hre
      rcases le_total 0 w.im with h | h
      · exact Or.inr ⟨3, rfl, Complex.ext (by simp [hre]) (by
          simp [Complex.norm_eq_sqrt_sq_add_sq, hre, Real.sqrt_sq h])⟩
      · exact Or.inr ⟨1, rfl, Complex.ext (by simp [hre]) (by
          simp [Complex.norm_eq_sqrt_sq_add_sq, hre, Real.sqrt_sq_eq_abs, abs_of_nonpos h])⟩

/-- The multiplication by the imaginary unit. -/
private def quarterTurn : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ :=
  ((ContinuousLinearEquiv.smulLeft (Units.mk0 Complex.I Complex.I_ne_zero) :
    ℂ ≃L[ℂ] ℂ).restrictScalars ℝ).toDiffeomorph

/-- **The analytic diagram of a bordered code.** -/
theorem exists_analyticDiagram (hS : Nonempty (S ≃ₜ frontier (Manifold3.handlebody (g + 1))))
    {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
    (ha : ∀ i, Topology.IsEmbedding (a i) ∧ range (a i) ⊆ S)
    (hb : ∀ j, Topology.IsEmbedding (b j) ∧ range (b j) ⊆ S)
    (hl : ∀ s, Topology.IsEmbedding (l s) ∧ range (l s) ⊆ S)
    (hbb : Pairwise fun j j' => Disjoint (range (b j)) (range (b j')))
    (haa : Pairwise fun i i' => Disjoint (range (a i)) (range (a i')))
    (hal : ∀ i s, Disjoint (range (a i)) (range (l s)))
    (hll : range (l 0) ∩ range (l 1) = {l 0 1} ∧ l 1 1 = l 0 1)
    (hA : IsConnected (S \ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))))
    (hB : IsConnected (S \ ⋃ j, range (b j)))
    {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
    {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
    {c : Fin m → OpenPartialHomeomorph S ℂ} {w : M}
    (hcode : IsBorderedCodeAt S a b l p₀ edge low up P pt c w) :
    ∃ (H : AnalyticBorderedDiagram torusCircle) (hg : H.alphaCount = g) (Φ : H.Surface ≃ₜ S)
      (ρ : ℝ), IsModel H hg Φ ρ a b l (c p₀) := by
  obtain ⟨⟨hinj, h0, -, hiff⟩, -, hc, -⟩ := hcode
  set A : Set M := (⋃ i, range (a i)) ∪ ⋃ s, range (l s)
  set B : Set M := ⋃ j, range (b j)
  have hlA : ∀ s, range (l s) ⊆ A := fun s x hx => .inr (mem_iUnion.2 ⟨s, hx⟩)
  have haA : ∀ i, range (a i) ⊆ A := fun i x hx => .inl (mem_iUnion.2 ⟨i, hx⟩)
  have hbB : ∀ j, range (b j) ⊆ B := fun j x hx => mem_iUnion.2 ⟨j, hx⟩
  -- the circles of the surface
  let k : Fin g ⊕ Fin (g + 1) ⊕ Fin 2 → Circle → M := Sum.elim a (Sum.elim b l)
  have hk : ∀ i, Topology.IsEmbedding (k i) ∧ range (k i) ⊆ S := by
    rintro (i | j | s)
    exacts [ha i, hb j, hl s]
  let kS : Fin g ⊕ Fin (g + 1) ⊕ Fin 2 → Circle → S := fun i u => ⟨k i u, (hk i).2 ⟨u, rfl⟩⟩
  have hkS : ∀ i, Topology.IsEmbedding (kS i) := fun i => (hk i).1.codRestrict S _
  have hptS : ∀ p, pt p ∈ S := fun p => (hc p).2.1 ▸ ((c p).symm 0).2
  let ptS : Fin m → S := fun p => ⟨pt p, hptS p⟩
  have hkU : ∀ v : S, v ∈ (⋃ i, range (kS i)) ↔ (v : M) ∈ A ∪ B := by
    intro v
    simp only [mem_iUnion, mem_range, kS, Subtype.ext_iff, Sum.exists, k, Sum.elim_inl,
      Sum.elim_inr, A, B, mem_union]
    exact ⟨fun h => h.elim (fun h => .inl (.inl h)) fun h => h.elim .inr fun h => .inl (.inr h),
      fun h => h.elim (fun h => h.elim .inl fun h => .inr (.inr h)) fun h => .inr (.inl h)⟩
  have hc0 : ∀ p, ptS p ∈ (c p).source ∧ c p (ptS p) = 0 := fun p => by
    have h0t : (0 : ℂ) ∈ (c p).target := (hc p).1 ▸ mem_ball_self one_pos
    rw [show ptS p = (c p).symm 0 from Subtype.ext (hc p).2.1.symm]
    exact ⟨(c p).map_target h0t, (c p).right_inv h0t⟩
  have hBA : ∀ p, p ≠ p₀ → ∀ z ∈ ball (0 : ℂ) 1,
      ((((c p).symm z : S) : M) ∈ A ↔ z.im = 0) ∧ ((((c p).symm z : S) : M) ∈ B ↔ z.re = 0) :=
    fun p hp z hz => by simpa [hp] using And.intro ((hc p).2.2 z hz).1 ((hc p).2.2 z hz).2.1
  have hP0 : ∀ z ∈ ball (0 : ℂ) 1,
      ((((c p₀).symm z : S) : M) ∈ range (l 0) ↔ z.im = 0) ∧
        ((((c p₀).symm z : S) : M) ∈ range (l 1) ↔ z.re = 0) ∧
          (((c p₀).symm z : S) : M) ∉ B :=
    fun z hz => by
      obtain ⟨h1, h2, -, h4⟩ := (hc p₀).2.2 z hz
      exact ⟨by simpa using h1, by simpa using h2, h4 rfl⟩
  have hP0a : ∀ z ∈ ball (0 : ℂ) 1, ∀ i, (((c p₀).symm z : S) : M) ∉ range (a i) := by
    intro z hz i hi
    rcases ((hc p₀).2.2 z hz).2.2.1 rfl (haA i hi) with h | h
    · exact (hal i 0).ne_of_mem hi ((hP0 z hz).1.2 h) rfl
    · exact (hal i 1).ne_of_mem hi ((hP0 z hz).2.1.2 h) rfl
  have hmeet : ∀ i i', i ≠ i' → range (k i) ∩ range (k i') ⊆ range pt := by
    rintro (i | j | s) (i' | j' | s') hne v ⟨h, h'⟩ <;>
      simp only [k, Sum.elim_inl, Sum.elim_inr] at h h'
    · exact ((haa fun e => hne (congrArg Sum.inl e)).ne_of_mem h h' rfl).elim
    · exact (hiff v).2 (.inr ⟨haA i h, hbB j' h'⟩)
    · exact ((hal i s').ne_of_mem h h' rfl).elim
    · exact (hiff v).2 (.inr ⟨haA i' h', hbB j h⟩)
    · exact ((hbb fun e => hne (congrArg (Sum.inr ∘ Sum.inl) e)).ne_of_mem h h' rfl).elim
    · exact (hiff v).2 (.inr ⟨hlA s' h', hbB j h⟩)
    · exact ((hal i' s).ne_of_mem h' h rfl).elim
    · exact (hiff v).2 (.inr ⟨hlA s h, hbB j' h'⟩)
    · refine (hiff v).2 (.inl (hll.1.subset ?_))
      fin_cases s <;> fin_cases s' <;> first | exact absurd rfl hne | exact ⟨h, h'⟩ | exact ⟨h', h⟩
  have hu : ‖Complex.exp (((π / 4 : ℝ) : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  obtain ⟨X, _, _, _, _, _, Φ, f, ρ, χ, hgenus, hρ, hft, hfc, hfs, hfs', hχ, hline⟩ :=
    exists_riemannSurface_straight hS hkS (pt := ptS) (fun p q e => hinj (congrArg Subtype.val e))
      (fun i i' hne v hv => by
        obtain ⟨⟨u, rfl⟩, u', hu'⟩ := hv
        obtain ⟨p, hp⟩ := hmeet i i' hne ⟨⟨u, rfl⟩, u', congrArg Subtype.val hu'⟩
        exact ⟨p, Subtype.ext hp⟩)
      (c := c) (fun p => ⟨(hc0 p).1, (hc0 p).2, fun z hz => by
        rw [(hc p).1] at hz
        rw [hkU]
        by_cases hp : p = p₀
        · subst hp
          obtain ⟨h1, h2, h3⟩ := hP0 z hz
          exact ⟨fun h => ((hc p).2.2 z hz).2.2.1 rfl (h.resolve_right h3),
            fun h => .inl (h.elim (fun h => hlA 0 (h1.2 h)) fun h => hlA 1 (h2.2 h))⟩
        · obtain ⟨h1, h2⟩ := hBA p hp z hz
          exact or_congr h1 h2⟩) p₀ hu
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := RiemannSurface.isManifold_real
  have : T2Space X := inferInstance
  set j : X → M := fun x => (Φ x : M)
  have hj : Topology.IsEmbedding j := Topology.IsEmbedding.subtypeVal.comp Φ.isEmbedding
  have hfc' : ∀ z ∈ ball (0 : ℂ) 1, Φ (f.symm z) = (c p₀).symm ((ρ : ℂ) * eighthTurn.symm z) :=
    fun z hz => by rw [hfc z hz, rotation_symm_apply, mul_assoc]
  have hsmall : ∀ z ∈ ball (0 : ℂ) 1, (ρ : ℂ) * eighthTurn.symm z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_rotation_symm, Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
    nlinarith [hρ.1, hρ.2, norm_nonneg z]
  -- the crossing charts are smooth
  let ξ : Fin m → PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞ := fun p =>
    { toPartialEquiv := (χ p).toPartialEquiv
      open_source := (χ p).open_source
      open_target := (χ p).open_target
      contMDiffOn_toFun := (hχ p).2.1
      contMDiffOn_invFun := (hχ p).2.2.1 }
  have hξ : ∀ p x, x ∈ (χ p).source →
      χ p x ∈ ball (0 : ℂ) 1 ∧ j x = (((c p).symm (χ p x) : S) : M) := by
    intro p x hx
    obtain ⟨h1, h2⟩ := (hχ p).2.2.2 x hx
    rw [h2]
    exact ⟨(hc p).1 ▸ (c p).map_source h1, by rw [(c p).left_inv h1]⟩
  have hpull : ∀ i, Topology.IsEmbedding (fun u => Φ.symm (kS i u)) := fun i =>
    Φ.symm.isEmbedding.comp (hkS i)
  have hjk : ∀ i u, j (Φ.symm (kS i u)) = k i u := fun i u => by simp [j, kS]
  -- the circles are straight in smooth charts
  have hstraight : ∀ i u, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
      Φ.symm (kS i u) ∈ φ.source ∧ ∀ᶠ v in 𝓝 u, (φ (Φ.symm (kS i v))).im = 0 := by
    intro i u
    by_cases hp : k i u ∈ range pt
    · obtain ⟨p, hp⟩ := hp
      have hx : Φ.symm (kS i u) ∈ (χ p).source := by
        rw [show kS i u = ptS p from Subtype.ext hp.symm]
        exact (hχ p).1
      have hnear : ∀ᶠ v in 𝓝 u, Φ.symm (kS i v) ∈ (χ p).source :=
        (hpull i).continuous.continuousAt.eventually_mem ((χ p).open_source.mem_nhds hx)
      have him : ∀ q : ℂ → ℝ, (∀ v, Φ.symm (kS i v) ∈ (χ p).source →
          q (χ p (Φ.symm (kS i v))) = 0) → ∀ᶠ v in 𝓝 u, q (χ p (Φ.symm (kS i v))) = 0 :=
        fun q hq => hnear.mono hq
      have hB' : ∀ j₁, k i u = b j₁ u → p ≠ p₀ := fun j₁ e hpp => by
        have h3 := (hP0 0 (mem_ball_self one_pos)).2.2
        rw [(hc p₀).2.1, ← hpp, hp, e] at h3
        exact h3 (hbB j₁ ⟨u, rfl⟩)
      have turn : (∀ᶠ v in 𝓝 u, (χ p (Φ.symm (kS i v))).re = 0) →
          ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
            Φ.symm (kS i u) ∈ φ.source ∧ ∀ᶠ v in 𝓝 u, (φ (Φ.symm (kS i v))).im = 0 := by
        refine fun h => ⟨(ξ p).trans quarterTurn.toPartialDiffeomorph, ⟨hx, mem_univ _⟩,
          h.mono fun v hv => ?_⟩
        show (Complex.I * χ p (Φ.symm (kS i v))).im = 0
        simp [hv]
      rcases i with i | j₁ | s
      · refine ⟨ξ p, hx, him Complex.im fun v hv => ?_⟩
        obtain ⟨h1, h2⟩ := hξ p _ hv
        rw [hjk] at h2
        by_cases hpp : p = p₀
        · subst hpp
          exact (hP0a _ h1 i (h2 ▸ ⟨v, rfl⟩)).elim
        · exact (hBA p hpp _ h1).1.1 (h2 ▸ haA i ⟨v, rfl⟩)
      · refine turn (him Complex.re fun v hv => ?_)
        obtain ⟨h1, h2⟩ := hξ p _ hv
        rw [hjk] at h2
        exact (hBA p (hB' j₁ rfl) _ h1).2.1 (h2 ▸ hbB j₁ ⟨v, rfl⟩)
      · by_cases hpp : p = p₀
        · subst hpp
          fin_cases s
          · refine ⟨ξ p, hx, him Complex.im fun v hv => ?_⟩
            obtain ⟨h1, h2⟩ := hξ p _ hv
            rw [hjk] at h2
            exact (hP0 _ h1).1.1 (h2 ▸ ⟨v, rfl⟩)
          · refine turn (him Complex.re fun v hv => ?_)
            obtain ⟨h1, h2⟩ := hξ p _ hv
            rw [hjk] at h2
            exact (hP0 _ h1).2.1.1 (h2 ▸ ⟨v, rfl⟩)
        · refine ⟨ξ p, hx, him Complex.im fun v hv => ?_⟩
          obtain ⟨h1, h2⟩ := hξ p _ hv
          rw [hjk] at h2
          exact (hBA p hpp _ h1).1.1 (h2 ▸ hlA s ⟨v, rfl⟩)
    · obtain ⟨φ, hφ, hev⟩ := hline (Φ.symm (kS i u))
        (by rw [Φ.apply_symm_apply]; exact mem_iUnion.2 ⟨i, u, rfl⟩)
        (by rw [Φ.apply_symm_apply]; exact fun ⟨p, e⟩ => hp ⟨p, congrArg Subtype.val e⟩)
      refine ⟨φ, hφ, ((hpull i).continuous.continuousAt.eventually hev).mono fun v hv => hv.1 ?_⟩
      rw [Φ.apply_symm_apply]
      exact mem_iUnion.2 ⟨i, v, rfl⟩
  choose γ hγ hγr hγ1 using fun i =>
    Surface.exists_isSmoothEmbedding_range_eq (hpull i) (hstraight i)
  have hmem : ∀ i x, x ∈ range (γ i) ↔ j x ∈ range (k i) := fun i x => by
    rw [hγr i]
    exact ⟨fun ⟨u, e⟩ => ⟨u, e ▸ (hjk i u).symm⟩,
      fun ⟨u, e⟩ => ⟨u, hj.injective ((hjk i u).trans e)⟩⟩
  have hjγ : ∀ i s, j (γ i s) ∈ range (k i) := fun i s => (hmem i _).1 ⟨s, rfl⟩
  -- the chart at the puncture
  set P₁ : X := f.symm 0
  have hP₁ : P₁ = Φ.symm (ptS p₀) := by
    rw [← Φ.symm_apply_apply P₁, hfc' 0 (mem_ball_self one_pos)]
    refine congrArg Φ.symm (Subtype.ext ?_)
    rw [show eighthTurn.symm 0 = 0 by simp [rotation_symm_apply], mul_zero]
    exact (hc p₀).2.1
  have hjP : j P₁ = l 0 1 := by simp [j, hP₁, ptS, h0]
  have hsrc : ∀ x ∈ f.source, j x ∉ B ∧ ∀ i, j x ∉ range (a i) := by
    intro x hx
    have hz : f x ∈ ball (0 : ℂ) 1 := hft ▸ f.map_source hx
    show (Φ x : M) ∉ B ∧ ∀ i, (Φ x : M) ∉ range (a i)
    rw [← f.left_inv hx, hfc' _ hz]
    exact ⟨(hP0 _ (hsmall _ hz)).2.2, hP0a _ (hsmall _ hz)⟩
  have hP₁s : P₁ ∈ f.source := f.map_target (hft ▸ mem_ball_self one_pos)
  have hl1 : ∀ s, γ (.inr (.inr s)) 1 = P₁ := fun s => hj.injective <| by
    rw [hγ1, hjk, hjP]
    fin_cases s
    exacts [rfl, hll.2]
  have hcross : ∀ i j₁ s t, (∀ v, j (γ i v) ∈ A) → γ i s = γ (.inr (.inl j₁)) t →
      ((starRingEnd ℂ) (velocity (γ i) s) * velocity (γ (.inr (.inl j₁))) t).im ≠ 0 := by
    intro i j₁ s t hiA e
    have hB' : ∀ v, j (γ (.inr (.inl j₁)) v) ∈ B := fun v => hbB j₁ (hjγ (.inr (.inl j₁)) v)
    obtain ⟨p, hp⟩ := (hiff _).2 (.inr ⟨hiA s, e ▸ hB' t⟩)
    have hpp : p ≠ p₀ := by
      rintro rfl
      exact (hP0 0 (mem_ball_self one_pos)).2.2 (by rw [(hc p).2.1, hp, e]; exact hB' t)
    have hs : γ i s ∈ (χ p).source := by
      rw [← Φ.symm_apply_apply (γ i s), show Φ (γ i s) = ptS p from Subtype.ext hp.symm]
      exact (hχ p).1
    refine crosses_of_axes (hγ i) (hγ _) e (χ := χ p) (hχ p).2.1 (hχ p).2.2.1 hs ?_ ?_
    · filter_upwards [(hγ i).contMDiff.continuous.continuousAt.eventually_mem
        ((χ p).open_source.mem_nhds hs)] with v hv
      obtain ⟨h1, h2⟩ := hξ p _ hv
      exact (hBA p hpp _ h1).1.1 (h2 ▸ hiA v)
    · filter_upwards [(hγ _).contMDiff.continuous.continuousAt.eventually_mem
        ((χ p).open_source.mem_nhds (e ▸ hs))] with v hv
      obtain ⟨h1, h2⟩ := hξ p _ hv
      exact (hBA p hpp _ h1).2.1 (h2 ▸ hB' v)
  have hconn : ∀ T : Set M, IsConnected (S \ T) → IsConnected {x | j x ∉ T} := by
    intro T hT
    have himage : j '' {x | j x ∉ T} = S \ T := by
      refine Subset.antisymm ?_ fun v hv => ⟨Φ.symm ⟨v, hv.1⟩, by simpa [j] using hv.2, by simp [j]⟩
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨(Φ x).2, hx⟩
    refine ⟨image_nonempty.1 (himage ▸ hT.nonempty), hj.isInducing.isPreconnected_image.1 ?_⟩
    rw [himage]
    exact hT.isPreconnected
  let arcs : Fin (2 * 1) → Circle → X := fun s => γ (.inr (.inr s))
  let betas : Fin (1 + g) → Circle → X := fun j₁ => γ (.inr (.inl (j₁.cast (add_comm 1 g))))
  have halphaset : ({P₁} ∪ (⋃ i, range (γ (.inl i))) ∪ ⋃ s, range (arcs s))ᶜ = {x | j x ∉ A} := by
    ext x
    simp only [mem_compl_iff, mem_union, mem_iUnion, mem_singleton_iff, arcs, hmem, k,
      Sum.elim_inl, Sum.elim_inr, mem_ofPred_eq, A]
    refine not_congr ⟨?_, fun h => h.imp .inr id⟩
    rintro ((rfl | h) | h)
    exacts [.inr ⟨0, 1, hjP.symm⟩, .inl h, .inr h]
  have hbetaset : ({P₁} ∪ ⋃ j₁, range (betas j₁))ᶜ = {x | j x ∉ B} \ {P₁} := by
    have : (⋃ j₁, range (betas j₁)) = {x | j x ∈ B} := by
      refine ((finCongr (add_comm 1 g)).surjective.iUnion_comp
        fun j₁ => range (γ (.inr (.inl j₁)))).trans ?_
      ext x
      simp [hmem, k, B]
    rw [this]
    ext x
    simp [and_comm]
  refine ⟨{
    Surface := X
    alphaCount := g
    genus_spec := add_comm g 1 ▸ hgenus
    puncture := P₁
    endChart := f
    endChart_spec := ⟨hP₁s, f.right_inv (hft ▸ mem_ball_self one_pos), hft, hfs, hfs'⟩
    angle := directions
    angle_spec := AnalyticDiagramTest.solidTorus.angle_spec
    beta := betas
    alpha := fun i => γ (.inl i)
    arc := arcs
    circle_spec := ⟨fun j₁ => ⟨hγ _, disjoint_left.2 fun x hx hxs =>
        (hsrc x hxs).1 (hbB _ ((hmem _ x).1 hx))⟩,
      fun i => ⟨hγ _, disjoint_left.2 fun x hx hxs => (hsrc x hxs).2 i ((hmem _ x).1 hx)⟩,
      fun j₁ j₂ hne => disjoint_left.2 fun x h1 h2 =>
        (hbb fun e => hne ((Fin.cast_injective _) e)).ne_of_mem
          ((hmem _ x).1 h1) ((hmem _ x).1 h2) rfl,
      fun i i' hne => disjoint_left.2 fun x h1 h2 =>
        (haa hne).ne_of_mem ((hmem _ x).1 h1) ((hmem _ x).1 h2) rfl⟩
    arc_spec := ⟨fun s => ⟨(hγ _).isEmbedding, hl1 s,
        fun v _ => ⟨(hγ _).contMDiff v, velocity_ne_zero (hγ _) v⟩,
        fun i => disjoint_left.2 fun x h1 h2 =>
          (hal i s).ne_of_mem ((hmem _ x).1 h2) ((hmem _ x).1 h1) rfl⟩,
      fun s s' hne => ?_⟩
    arc_rays := fun s z hz => ?_
    transverse := ⟨fun i j₁ s t => hcross _ _ s t fun v => haA i (hjγ (.inl i) v),
      fun i j₁ s t => hcross _ _ s t fun v => hlA i (hjγ (.inr (.inr i)) v)⟩
    connected := ?_ }, rfl, Φ, ρ, ?_⟩
  · refine Subset.antisymm (fun x ⟨h1, h2⟩ => mem_singleton_iff.2 (hj.injective ?_))
      (singleton_subset_iff.2 ⟨⟨1, hl1 s⟩, 1, hl1 s'⟩)
    rw [hjP]
    have e1 := (hmem _ x).1 h1
    have e2 := (hmem _ x).1 h2
    refine hll.1.subset ?_
    fin_cases s <;> fin_cases s' <;>
      first | exact absurd rfl hne | exact ⟨e1, e2⟩ | exact ⟨e2, e1⟩
  · have hz' := hsmall z hz
    rw [axis_iff, hmem, show j (f.symm z) = (((c p₀).symm ((ρ : ℂ) * eighthTurn.symm z) : S) : M)
      from congrArg Subtype.val (hfc' z hz)]
    fin_cases s
    · exact (hP0 _ hz').1.trans (by simp [hρ.1.ne'])
    · exact (hP0 _ hz').2.1.trans (by simp [hρ.1.ne'])
  · rw [halphaset, hbetaset]
    refine ⟨hconn A hA, ?_, ?_⟩
    · refine ⟨f.symm (1 / 2), ?_, fun e => ?_⟩
      · exact (hsrc _ (f.map_target (hft ▸ by simp; norm_num))).1
      · have := congrArg f e
        rw [f.right_inv (hft ▸ by simp; norm_num),
          f.right_inv (hft ▸ mem_ball_self one_pos)] at this
        norm_num at this
    · refine Surface.isPreconnected_diff_singleton_of_isOpen (hconn B hB).isPreconnected
        f.open_source hP₁s (fun x hx => (hsrc x hx).1) ?_
      have himage : f.source \ {P₁} = f.symm '' (ball 0 1 \ {0}) := by
        rw [← f.symm_image_target_eq_source, hft]
        ext x
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hne⟩
          exact ⟨z, ⟨hz, fun e => hne (by rw [mem_singleton_iff.1 e]; rfl)⟩, rfl⟩
        · rintro ⟨z, ⟨hz, hz0⟩, rfl⟩
          refine ⟨⟨z, hz, rfl⟩, fun e => hz0 ?_⟩
          exact f.symm.injOn (show z ∈ f.target from hft ▸ hz)
            (show (0 : ℂ) ∈ f.target from hft ▸ mem_ball_self one_pos) e
      rw [himage]
      refine IsPreconnected.image ?_ _ (f.continuousOn_symm.mono (hft ▸ sdiff_subset))
      have hpolar : ball (0 : ℂ) 1 \ {0} = (fun v : ℝ × ℝ =>
          (v.1 : ℂ) * Complex.exp ((v.2 : ℂ) * Complex.I)) '' (Ioo 0 1 ×ˢ univ) := by
        ext z
        constructor
        · rintro ⟨hz, hz0⟩
          exact ⟨(‖z‖, z.arg), ⟨⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩, mem_univ _⟩,
            Complex.norm_mul_exp_arg_mul_I z⟩
        · rintro ⟨⟨r, θ⟩, ⟨hr, -⟩, rfl⟩
          exact ⟨by simp [abs_of_pos hr.1, hr.2], by simp [hr.1.ne']⟩
      rw [hpolar]
      exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  · exact ⟨hρ, rfl, hjP, hfc', fun i x => hmem _ x, fun j₁ x => by
      show x ∈ range (γ _) ↔ _
      rw [hmem]; rfl, fun s x => hmem _ x⟩

end FloerTheory.BorderedUniqueness
