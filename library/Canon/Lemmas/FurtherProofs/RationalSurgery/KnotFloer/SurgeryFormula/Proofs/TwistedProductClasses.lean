/-
The classes of the product of the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.TopBase
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedCornerLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductClosure
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductCycles

/-!
# The classes of the product

Out of the tunnels a triangle at a first and a second corner is, up to a constant, a sum of the
reference triangles of the windows it passes, so at the three marked points it is `n`,
`n - d (a + 1)` and `n + (d + 1) (m - a - 1)` for `d` windows and the value `n` at the basepoint.
A non-negative one with `n < N`, where `N ≤ a` and `N + a + 1 ≤ m`, thus runs to the window of
its first corner or to that before it, and if its index is zero it misses the basepoint and is the
reference triangle there.

## Main definitions

* `KnotFloer.SurgeryFormula.shiftWave`: the wave of the first family in the bands.
* `KnotFloer.SurgeryFormula.cornerValues`: the values of the two reference triangles of a window.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.IsCornerReference`: a reference triangle.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.isMoveTriple_product`: the three pairs.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.window_values`: the values at the marked points.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.product_classes`: the classes of the product.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (wave topPoint)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- The wave of the first family in the bands. -/
def shiftWave (φ : ℝ) : ℝ × ℝ :=
  (Real.cos φ / 8, Real.sin φ / 8)

/-- The values of the reference triangle from the window `w` to the window `v` beside it at the
two points beside the radius of the longitude. -/
def cornerValues (m a : ℕ) (w v : ℤ) : ℤ × ℤ :=
  if v = w then (0, (m : ℤ) - a - 1) else ((a : ℤ) + 1, 0)

/-- The first family is that of its wave. -/
theorem waveFamily_shifted {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    (F : WindingFrame S (t + 1)) (φ : ℝ) (γ : Circle → S) :
    waveFamily F (shiftWave φ) γ = shiftedFamily F φ γ := by
  funext j
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [waveFamily_self, shiftedFamily_self]
  · refine funext fun u => ?_
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [waveFamily_exp _ _ hj, shiftedFamily_exp φ γ hj]
    refine congrArg (fun x => F.band j (s, x)) ?_
    simp only [wave, shiftWave, shiftHeight, Real.sin_add]
    ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Qs K' C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {Rf : Set ℝ}

/-- **A class of discs without a domain** of a pair, of index zero. -/
theorem IsMovePair.exists_zero_class [PreconnectedSpace S] {v v' : ℝ × ℝ} {γ₁ γ₂ : Circle → S}
    (h : IsMovePair F v v' γ₁ γ₂) (y : Gen (waveFamily F v γ₁) (waveFamily F v' γ₂)) {x : S}
    (hx : x ∈ tunnelOutside F (waveFamily F v γ₁) (waveFamily F v' γ₂)) :
    ∃ (π₀ : WhitneyClass (HeegaardFloer.torus (range ∘ waveFamily F v γ₁))
        (HeegaardFloer.torus (range ∘ waveFamily F v' γ₂)) y.1 y.1) (g : S → ℤ),
      IsDomain (range ∘ waveFamily F v γ₁) (range ∘ waveFamily F v' γ₂) π₀ g ∧
      IsMaslovIndex (range ∘ waveFamily F v γ₁) (range ∘ waveFamily F v' γ₂) π₀ 0 ∧
      (∀ u ∉ circleSet (waveFamily F v γ₁) ∪ circleSet (waveFamily F v' γ₂), g u = 0) ∧
      ∀ θ, (∀ j, waveFamily F v γ₁ F.μ (Circle.exp θ) ∉ range (waveFamily F v' γ₂ j)) →
        HasJump g (waveFamily F v γ₁ F.μ) θ 0 := by
  obtain ⟨π₀, g, hg, hμ, hout, hj, hj'⟩ := h.exists_periodic_tunnels y 0 rfl
  exact ⟨π₀, g, hg, hμ, eq_zero_of_jumps h.isCurveFamily h.isCurveFamily' h.crosses_families hg
    (fun k θ hk => hj k θ hk) (fun k θ hk => by simpa using hj' k θ hk) hx.1 (hout x hx),
    fun θ hθ => hj F.μ θ hθ⟩

/-- Two arcs less the one from the start of the second to the end of the first. -/
theorem crossCount_splice (θ x y A B : ℝ) :
    crossCount θ x A + crossCount θ y B - crossCount θ y A = crossCount θ x B := by
  simp only [crossCount]
  ring

/-- The same for the reversed arcs. -/
theorem crossCount_splice' (θ x y A B : ℝ) :
    crossCount θ A x + crossCount θ B y - crossCount θ A y = crossCount θ B x := by
  simp only [crossCount]
  ring

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [Nonempty S] in
/-- **The waves, translates and cores are three pairs of families of waves.** -/
theorem isMoveTriple_product :
    IsMoveTriple F (shiftWave φ) (1 / 4, 0) 0 γ δ (F.core F.μ) := by
  have hc1 : ∀ s : ℝ, |(fun _ : ℝ => (0 : ℝ)) s| < 1 := fun _ => by norm_num
  have hcore : F.core F.μ = graphCircle (F.band F.μ) (fun _ => (0 : ℝ)) := rfl
  have sφ : |(shiftWave φ).1| + |(shiftWave φ).2| ≤ 1 / 4 := by
    simp only [shiftWave, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    linarith [Real.abs_cos_le_one φ, Real.abs_sin_le_one φ]
  have sδ : |((1 / 4 : ℝ), (0 : ℝ)).1| + |((1 / 4 : ℝ), (0 : ℝ)).2| ≤ 1 / 4 := by norm_num
  have s0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| ≤ 1 / 4 := by norm_num
  have mcore : MissesTunnels F (F.core F.μ) := hcore ▸ missesTunnels_graphCircle hc1
  have ecore : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.core F.μ) :=
    F.isSmoothEmbedding_core F.μ
  have pφ : IsPreconnected (circleSet (waveFamily F (shiftWave φ) γ))ᶜ := by
    rw [waveFamily_shifted]
    exact D.preconnected
  have pδ : IsPreconnected (circleSet (waveFamily F (1 / 4, 0) δ))ᶜ := by
    rw [waveFamily_translate]
    exact D.second.preconnected
  have pcore : IsPreconnected (circleSet (waveFamily F 0 (F.core F.μ)))ᶜ := by
    rw [waveFamily_core]
    exact F.core_isPreconnected
  have hsin := D.phase.sin_ne
  exact {
    first := {
      small := sφ
      small' := sδ
      ne := fun e => hsin (by
        have := congrArg Prod.snd e
        simp only [shiftWave] at this
        linarith)
      smooth := D.first.curve.isSmoothEmbedding
      smooth' := D.second.curve.isSmoothEmbedding
      misses := D.first.missesTunnels
      misses' := D.second.missesTunnels
      crosses := fun u w he => by
        have := D.crosses_first_second F.μ F.μ u w
        rw [shiftedFamily_self, fractionalFamily_self] at this
        exact this he
      preconnected := pφ
      preconnected' := pδ }
    second := {
      small := sδ
      small' := s0
      ne := by simp
      smooth := D.second.curve.isSmoothEmbedding
      smooth' := ecore
      misses := D.second.missesTunnels
      misses' := mcore
      crosses := fun u w he => by
        have := D.second.curve.crosses_family_core D.second.strands D.second.frame
          D.second.injective D.second.gap D.second.slots F.μ F.μ u w
        rw [fractionalFamily_self] at this
        exact this he
      preconnected := pδ
      preconnected' := pcore }
    third := {
      small := sφ
      small' := s0
      ne := fun e => hsin (by
        have := congrArg Prod.snd e
        simp only [shiftWave, Prod.snd_zero] at this
        linarith)
      smooth := D.first.curve.isSmoothEmbedding
      smooth' := ecore
      misses := D.first.missesTunnels
      misses' := mcore
      crosses := fun u w he => by
        have := D.crosses_first_core F.μ F.μ u w
        rw [shiftedFamily_self] at this
        exact this he
      preconnected := pφ
      preconnected' := pcore }
    det := by
      simp only [shiftWave, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
      intro h
      exact hsin (by linarith)
    connected := pcore }

/-- *A reference triangle* from the window `w` to the window `v` beside it: of index zero, zero at
the basepoint and in the tunnels out of the three waves, with the values of the window at the two
points beside the radius of the longitude. -/
def IsCornerReference (p : S) (k : Fin q) (w v : ℤ)
    (ψ₀ : TriangleClass (HeegaardFloer.torus (range ∘ shiftedFamily F φ γ))
      (HeegaardFloer.torus (range ∘ fractionalFamily F δ)) (HeegaardFloer.torus (range ∘ F.core))
      (D.firstCorner (n * w)).1 (D.secondCorner k).1 (D.thirdCorner k).1) (f₀ : S → ℤ) : Prop :=
  IsTriangleIndex (range ∘ shiftedFamily F φ γ) (range ∘ fractionalFamily F δ) (range ∘ F.core)
      ψ₀ 0 ∧
    HS.IsTriangleMultiplicities (shiftedFamily F φ γ) (fractionalFamily F δ) F.core ψ₀ f₀ ∧
    f₀ p = 0 ∧
    (f₀ (twistedPoints F p 1), f₀ (twistedPoints F p 2)) = cornerValues m a w v ∧
    ∀ j, j ≠ F.μ → ∀ s r, |r| < 1 / 2 → r ≠ wave (shiftWave φ) s → r ≠ wave (1 / 4, 0) s →
      r ≠ wave 0 s → (r ∉ uIcc (wave (shiftWave φ) s) (wave (1 / 4, 0) s) ∨
        r ∉ uIcc (wave (1 / 4, 0) s) (wave 0 s)) → f₀ (F.band j (s, r)) = 0

variable (Pf : IsFarPicture F cs Qs K' C circ lo hi ch qf z p Rf)
  (G : IsFarGap T φT ι F σ (K' ∪ C) Rf η) (hη : b + ε * q ≤ F.s₀ + η / 2)
  (hι : Topology.IsEmbedding ι)

include Pf G

omit [RiemannSurface S] [Nonempty S] in
/-- The three marked points are out of the tunnels. -/
theorem twistedPoints_mem_tripleOutside (i : Fin 3) :
    twistedPoints F p i ∈
      tripleOutside F (shiftedFamily F φ γ) (fractionalFamily F δ) F.core := by
  obtain ⟨h₁, h₂⟩ := D.twistedPoints_mem_tunnelOutside Pf G (i := 1) (j := 2) (by decide)
    (by decide) i
  obtain ⟨h₃, -⟩ := D.twistedPoints_mem_tunnelOutside Pf G (i := 3) (j := 3) (by decide)
    (by decide) i
  exact ⟨fun h => h.elim h₁ fun h => h₃ (Or.inl h), h₂⟩

omit Pf G [Nonempty S] in
/-- **Equal windows, equal changes**: two functions on the regions of the three families with the
jumps of the same windows differ by a constant out of the tunnels. -/
theorem eq_of_windowJumps {f g : S → ℤ} {W V : ℤ}
    (hf : ∀ u ∈ (circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core)ᶜ, ∀ u' ∈ connectedComponentIn (circleSet (shiftedFamily F φ γ) ∪
          circleSet (fractionalFamily F δ) ∪ circleSet F.core)ᶜ u, f u' = f u)
    (hg : ∀ u ∈ (circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core)ᶜ, ∀ u' ∈ connectedComponentIn (circleSet (shiftedFamily F φ γ) ∪
          circleSet (fractionalFamily F δ) ∪ circleSet F.core)ᶜ u, g u' = g u)
    (hfj : HasWindowJumps F φ γ δ a₀ δ₀ q m a c f W V)
    (hgj : HasWindowJumps F φ γ δ a₀ δ₀ q m a c g W V) {x y : S}
    (hx : x ∈ tripleOutside F (shiftedFamily F φ γ) (fractionalFamily F δ) F.core)
    (hy : y ∈ tripleOutside F (shiftedFamily F φ γ) (fractionalFamily F δ) F.core) :
    f x - g x = f y - g y := by
  have h3 := D.isMoveTriple_product
  set A := shiftedFamily F φ γ with hA
  set B := fractionalFamily F δ with hB
  have hAf := D.isCurveFamily_first
  have hBf : IsCurveFamily B := D.isCurveFamily 2
  have hCf := F.isCurveFamily_core
  have hU : (⋃ i : Fin 3, circleSet (![A, B, F.core] i)) =
      circleSet A ∪ circleSet B ∪ circleSet F.core := by
    ext u
    simp [Fin.exists_fin_succ, or_assoc]
  set Z : Set S := (circleSet A ∩ circleSet B) ∪ (circleSet B ∩ circleSet F.core) ∪
    (circleSet A ∩ circleSet F.core)
  have hZ : Z.Finite := ((finite_curves_inter hAf hBf D.crosses_first_second).union
    (finite_curves_inter hBf hCf D.isWavePair_second_core.crosses)).union
      (finite_curves_inter hAf hCf D.crosses_first_core)
  have hmem : ∀ {u : S}, u ∈ tripleOutside F A B F.core →
      u ∉ range (F.core F.μ) ∧ u ∉ (⋃ i : Fin 3, circleSet (![A, B, F.core] i)) ∪ Z := fun hu =>
    ⟨fun h => hu.1 (Or.inr (mem_iUnion.2 ⟨_, h⟩)), by
      rw [hU]
      rintro (h | (h | h) | h)
      exacts [hu.1 h, hu.1 (Or.inl (Or.inl h.1)), hu.1 (Or.inl (Or.inr h.1)),
        hu.1 (Or.inl (Or.inl h.1))]⟩
  have key := eq_on_outside (F := F) (γ := F.core F.μ) (C := ![A, B, F.core])
    (g := fun u => f u - g u) (Z := Z) (Fin.forall_fin_succ.2 ⟨hAf, Fin.forall_fin_two.2 ⟨hBf,
      hCf⟩⟩)
    (fun i k hk u => by
      fin_cases i
      · simpa [hA, ← waveFamily_shifted] using waveFamily_mem_inner h3.first.small γ hk u
      · simpa [hB, ← waveFamily_translate] using waveFamily_mem_inner h3.first.small' δ hk u
      · have := waveFamily_mem_inner (F := F) h3.second.small' (F.core F.μ) hk u
        rwa [waveFamily_core] at this)
    hZ
    (fun i i' hne => by
      fin_cases i <;> fin_cases i' <;> first
        | exact absurd rfl hne
        | exact fun u hu => Or.inl (Or.inl ⟨hu.1, hu.2⟩)
        | exact fun u hu => Or.inl (Or.inl ⟨hu.2, hu.1⟩)
        | exact fun u hu => Or.inl (Or.inr ⟨hu.1, hu.2⟩)
        | exact fun u hu => Or.inl (Or.inr ⟨hu.2, hu.1⟩)
        | exact fun u hu => Or.inr ⟨hu.1, hu.2⟩
        | exact fun u hu => Or.inr ⟨hu.2, hu.1⟩)
    (by
      rw [hU]
      intro u hu u' hu'
      rw [hf u hu u' hu', hg u hu u' hu'])
    (F.isSmoothEmbedding_core F.μ).isEmbedding.continuous h3.second.misses' h3.connected
    (fun i θ hθ hθZ => by
      fin_cases i
      · have hn : γ (Circle.exp θ) ∉ circleSet B ∪ circleSet F.core := fun h => hθZ (by
          have e : γ (Circle.exp θ) ∈ circleSet A :=
            mem_iUnion.2 ⟨F.μ, _, congrFun (shiftedFamily_self φ γ) _⟩
          show A F.μ _ ∈ Z
          rw [hA, shiftedFamily_self]
          exact h.elim (fun h => Or.inl (Or.inl ⟨e, h⟩)) fun h => Or.inr ⟨e, h⟩)
        have := (hfj.1 θ hn).sub (hgj.1 θ hn)
        rw [sub_self] at this
        show HasJump _ (A F.μ) θ 0
        rw [hA, shiftedFamily_self]
        exact this
      · have hn : δ (Circle.exp θ) ∉ circleSet A ∪ circleSet F.core := fun h => hθZ (by
          have e : δ (Circle.exp θ) ∈ circleSet B :=
            mem_iUnion.2 ⟨F.μ, _, congrFun (fractionalFamily_self δ) _⟩
          show B F.μ _ ∈ Z
          rw [hB, fractionalFamily_self]
          exact h.elim (fun h => Or.inl (Or.inl ⟨h, e⟩)) fun h => Or.inl (Or.inr ⟨e, h⟩))
        have := (hfj.2 θ hn).sub (hgj.2 θ hn)
        rw [sub_self] at this
        show HasJump _ (B F.μ) θ 0
        rw [hB, fractionalFamily_self]
        exact this
      · exact absurd ⟨_, rfl⟩ hθ)
    hx.2 (hmem hx).1 (hmem hx).2 hy.2 (hmem hy).1 (hmem hy).2
  exact key

variable (href : ∀ (k : Fin q) (w v : ℤ), v = w ∨ v = w - 1 →
  strandParam a₀ δ₀ q n (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q) →
  strandParam a₀ δ₀ q (n + q * m) (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q) →
  ∃ ψ₀ f₀, D.IsCornerReference p k w v ψ₀ f₀)

include hη hι

/-- The multiplicities of a reference triangle are those of its edges, so it has their windows. -/
theorem IsCornerReference.exists_windows {k : Fin q} {w v : ℤ}
    {ψ₀ : TriangleClass (HeegaardFloer.torus (range ∘ shiftedFamily F φ γ))
      (HeegaardFloer.torus (range ∘ fractionalFamily F δ)) (HeegaardFloer.torus (range ∘ F.core))
      (D.firstCorner (n * w)).1 (D.secondCorner k).1 (D.thirdCorner k).1} {f₀ : S → ℤ}
    (h₀ : D.IsCornerReference p k w v ψ₀ f₀) (hv : v = w ∨ v = w - 1) :
    ∃ g : S → ℤ,
      (∀ u ∈ (circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
          circleSet F.core)ᶜ, ∀ u' ∈ connectedComponentIn (circleSet (shiftedFamily F φ γ) ∪
            circleSet (fractionalFamily F δ) ∪ circleSet F.core)ᶜ u, g u' = g u) ∧
      HS.IsTriangleMultiplicities (shiftedFamily F φ γ) (fractionalFamily F δ) F.core ψ₀ g ∧
      HasWindowJumps F φ γ δ a₀ δ₀ q m a c g w v ∧
      g p = 0 ∧ (g (twistedPoints F p 1), g (twistedPoints F p 2)) = cornerValues m a w v := by
  obtain ⟨-, hf₀, hp₀, hval, -⟩ := h₀
  obtain ⟨g, W, V, hconst, hg, hW, -, -, hj, hseg⟩ := D.exists_windows hη hι ψ₀
  have heq : ∀ i, g (twistedPoints F p i) = f₀ (twistedPoints F p i) := fun i => by
    obtain ⟨h₁, h₂, h₃⟩ :=
      notMem_range_of_three (D.twistedPoints_mem_tripleOutside Pf G i).1
    exact (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ ψ₀).unique (hg _ h₁ h₂ h₃)
      (hf₀ _ h₁ h₂ h₃)
  have hd : V - W = v - w := by
    have e : f₀ (twistedPoints F p 2) - f₀ (twistedPoints F p 1) = m * (V - W + 1) - a - 1 := by
      rw [← heq, ← heq]
      exact hseg
    simp only [cornerValues, Prod.ext_iff] at hval
    have hm : (m : ℤ) ≠ 0 := by
      have := D.turns_lt
      omega
    rcases hv with rfl | rfl
    · rw [if_pos rfl] at hval
      rw [hval.1, hval.2] at e
      have : (m : ℤ) * (V - W) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hm
      omega
    · rw [if_neg (by omega)] at hval
      rw [hval.1, hval.2] at e
      have : (m : ℤ) * (V - W + 1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left hm
      omega
  obtain ⟨r, hr⟩ : (q : ℤ) ∣ w - W := D.first.strands.coprime.dvd_of_dvd_mul_left
    (by rwa [mul_sub])
  refine ⟨g, hconst, hg, ?_, (heq 0).trans hp₀, by rw [heq, heq, hval]⟩
  have := hj.add_mul D.first.strands.pos r
  rwa [show W + q * r = w by omega, show V + q * r = v by omega] at this

include href

/-- **The values at the marked points** of a function with the jumps of two windows. -/
theorem window_values {f : S → ℤ} {W V : ℤ}
    (hf : ∀ u ∈ (circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core)ᶜ, ∀ u' ∈ connectedComponentIn (circleSet (shiftedFamily F φ γ) ∪
          circleSet (fractionalFamily F δ) ∪ circleSet F.core)ᶜ u, f u' = f u)
    (hfj : HasWindowJumps F φ γ δ a₀ δ₀ q m a c f W V) :
    f (twistedPoints F p 1) = f p - (V - W) * (a + 1) ∧
      f (twistedPoints F p 2) = f p + (V - W + 1) * (m - a - 1) := by
  set U := circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪ circleSet F.core
  have hex : ∀ w v : ℤ, v = w ∨ v = w - 1 → ∃ g : S → ℤ,
      (∀ u ∈ Uᶜ, ∀ u' ∈ connectedComponentIn Uᶜ u, g u' = g u) ∧
      HasWindowJumps F φ γ δ a₀ δ₀ q m a c g w v ∧ g p = 0 ∧
        (g (twistedPoints F p 1), g (twistedPoints F p 2)) = cornerValues m a w v := by
    intro w v hv
    obtain ⟨k, hk, hk'⟩ := D.exists_residue v
    obtain ⟨ψ₀, f₀, h₀⟩ := href k w v hv hk hk'
    obtain ⟨g, h₁, -, h₂, h₃⟩ :=
      IsCornerReference.exists_windows D Pf G hη hι h₀ hv
    exact ⟨g, h₁, h₂, h₃⟩
  have key : ∀ d : ℤ, ∃ g : S → ℤ,
      (∀ u ∈ Uᶜ, ∀ u' ∈ connectedComponentIn Uᶜ u, g u' = g u) ∧
      HasWindowJumps F φ γ δ a₀ δ₀ q m a c g W (W + d) ∧ g p = 0 ∧
        g (twistedPoints F p 1) = -(d * (a + 1)) ∧
        g (twistedPoints F p 2) = (d + 1) * (m - a - 1) := by
    intro d
    induction d using Int.induction_on with
    | zero =>
      obtain ⟨g, h₁, h₂, h₃, h₄⟩ := hex W W (Or.inl rfl)
      simp only [cornerValues, if_pos, Prod.ext_iff] at h₄
      exact ⟨g, h₁, by rwa [add_zero], h₃, by rw [h₄.1]; ring, by rw [h₄.2]; ring⟩
    | succ d ih =>
      obtain ⟨g, h₁, h₂, h₃, h₄, h₅⟩ := ih
      obtain ⟨g₀, u₁, u₂, u₃, u₄⟩ := hex (W + ((d : ℤ) + 1)) (W + ((d : ℤ) + 1)) (Or.inl rfl)
      obtain ⟨g₁, v₁, v₂, v₃, v₄⟩ := hex (W + ((d : ℤ) + 1)) (W + (d : ℤ)) (Or.inr (by ring))
      simp only [cornerValues, if_pos, Prod.ext_iff] at u₄
      rw [cornerValues, if_neg (by omega), Prod.ext_iff] at v₄
      simp only at v₄
      refine ⟨fun u => g u + g₀ u - g₁ u, fun u hu u' hu' => by
          simp only [h₁ u hu u' hu', u₁ u hu u' hu', v₁ u hu u' hu'],
        ⟨fun θ hθ => ?_, fun θ hθ => ?_⟩, by simp [h₃, u₃, v₃], ?_, ?_⟩
      · have h := ((h₂.1 θ hθ).add (u₂.1 θ hθ)).sub (v₂.1 θ hθ)
        rw [crossCount_splice] at h
        exact h
      · have h := ((h₂.2 θ hθ).add (u₂.2 θ hθ)).sub (v₂.2 θ hθ)
        rw [crossCount_splice'] at h
        exact h
      · simp only [h₄, u₄.1, v₄.1]; ring
      · simp only [h₅, u₄.2, v₄.2]; ring
    | pred d ih =>
      obtain ⟨g, h₁, h₂, h₃, h₄, h₅⟩ := ih
      obtain ⟨g₀, u₁, u₂, u₃, u₄⟩ := hex (W + -(d : ℤ)) (W + -(d : ℤ)) (Or.inl rfl)
      obtain ⟨g₁, v₁, v₂, v₃, v₄⟩ := hex (W + -(d : ℤ)) (W + (-(d : ℤ) - 1)) (Or.inr (by ring))
      simp only [cornerValues, if_pos, Prod.ext_iff] at u₄
      rw [cornerValues, if_neg (by omega), Prod.ext_iff] at v₄
      simp only at v₄
      refine ⟨fun u => g u + g₁ u - g₀ u, fun u hu u' hu' => by
          simp only [h₁ u hu u' hu', u₁ u hu u' hu', v₁ u hu u' hu'],
        ⟨fun θ hθ => ?_, fun θ hθ => ?_⟩, by simp [h₃, u₃, v₃], ?_, ?_⟩
      · have h := ((h₂.1 θ hθ).add (v₂.1 θ hθ)).sub (u₂.1 θ hθ)
        rw [crossCount_splice] at h
        exact h
      · have h := ((h₂.2 θ hθ).add (v₂.2 θ hθ)).sub (u₂.2 θ hθ)
        rw [crossCount_splice'] at h
        exact h
      · simp only [h₄, u₄.1, v₄.1]; ring
      · simp only [h₅, u₄.2, v₄.2]; ring
  obtain ⟨g, h₁, h₂, h₃, h₄, h₅⟩ := key (V - W)
  rw [add_sub_cancel] at h₂
  have hc := fun i => D.eq_of_windowJumps hf h₁ hfj h₂
    (D.twistedPoints_mem_tripleOutside Pf G i) (D.twistedPoints_mem_tripleOutside Pf G 0)
  have e0 : twistedPoints F p 0 = p := rfl
  have e1 := hc 1
  have e2 := hc 2
  rw [e0, h₃, sub_zero] at e1 e2
  constructor <;> linarith

/-- **The classes of the product**: a non-negative class of index zero at a first and a second
corner below `N` at the basepoint misses it and is a reference triangle. -/
theorem product_classes {N : ℕ} (hNa : N ≤ a) (hNm : N + a + 1 ≤ m) {i : ℤ} {k : Fin q}
    {v : Gen (shiftedFamily F φ γ) F.core}
    {ψ : TriangleClass (HeegaardFloer.torus (range ∘ shiftedFamily F φ γ))
      (HeegaardFloer.torus (range ∘ fractionalFamily F δ)) (HeegaardFloer.torus (range ∘ F.core))
      (D.firstCorner i).1 (D.secondCorner k).1 v.1} {f : S → ℤ}
    (hμ : IsTriangleIndex (range ∘ shiftedFamily F φ γ) (range ∘ fractionalFamily F δ)
      (range ∘ F.core) ψ 0)
    (hf : HS.IsTriangleMultiplicities (shiftedFamily F φ γ) (fractionalFamily F δ) F.core ψ f)
    (hnn : ∀ u ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
      circleSet F.core, 0 ≤ f u)
    (hN : f p < N) :
    ∃ w u : ℤ, (u = w ∨ u = w - 1) ∧ (q : ℤ) ∣ i - n * w ∧ (q : ℤ) ∣ ((k : ℕ) : ℤ) - n * u ∧
      v = D.thirdCorner k ∧ f p = 0 ∧
      ∀ ψ₀ f₀, D.IsCornerReference p k w u ψ₀ f₀ →
        ∀ x ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
          circleSet F.core, f x = f₀ x := by
  have : PreconnectedSpace S := F.isOfType.connectedSpace.toPreconnectedSpace
  obtain ⟨g, W, V, hconst, hg, hi, hk, hvμ, hj, hseg⟩ := D.exists_windows hη hι ψ
  have hfg : ∀ x ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
      circleSet F.core, g x = f x := fun x hx => by
    obtain ⟨h₁, h₂, h₃⟩ := notMem_range_of_three hx
    exact (existsUnique_isTriangleMultiplicity h₁ h₂ h₃ ψ).unique (hg _ h₁ h₂ h₃)
      (hf _ h₁ h₂ h₃)
  have hp3 := D.twistedPoints_mem_tripleOutside Pf G
  obtain ⟨e₁, e₂⟩ := D.window_values Pf G hη hι href hconst hj
  have e0 : g p = f p := hfg p (hp3 0).1
  rw [hfg _ (hp3 1).1, e0] at e₁
  rw [hfg _ (hp3 2).1, e0] at e₂
  have h1 := hnn _ (hp3 1).1
  have h2 := hnn _ (hp3 2).1
  have hd : V = W ∨ V = W - 1 := by
    by_contra h
    push Not at h
    rcases le_or_gt (V - W) 0 with hle | hgt
    · have : (V - W + 1) * ((m : ℤ) - a - 1) ≤ -1 * ((m : ℤ) - a - 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
    · have : (1 : ℤ) * ((a : ℤ) + 1) ≤ (V - W) * (a + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
  -- the residue of the window
  have hkk : strandParam a₀ δ₀ q n (k : ℕ) 0 = Circle.exp ((a₀ + V * (2 * π)) / q) ∧
      strandParam a₀ δ₀ q (n + q * m) (k : ℕ) 0 = Circle.exp ((a₀ + V * (2 * π)) / q) := by
    obtain ⟨l, hl⟩ := hk
    constructor
    · have := D.first.exp_window_eq (n := V) (l := l) (j := ((k : ℕ) : ℤ))
        (by linear_combination hl) a₀
      simp only [strandParam, mul_zero, sub_zero]
      exact this.symm
    · have := D.second.exp_window_eq (n := V) (l := l - m * V) (j := ((k : ℕ) : ℤ))
        (by linear_combination hl) a₀
      simp only [strandParam, mul_zero, sub_zero]
      exact this.symm
  obtain ⟨l, hl⟩ := hi
  have hx : D.firstCorner i = D.firstCorner (n * W) := by
    rw [show i = n * W + l * q by linear_combination hl, D.firstCorner_add_mul]
  -- compared with the reference triangle
  have hmain : ∀ ψ₀ f₀, D.IsCornerReference p k W V ψ₀ f₀ → f p = 0 ∧ v = D.thirdCorner k ∧
      ∀ x ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet (fractionalFamily F δ) ∪
        circleSet F.core, f x = f₀ x := by
    intro ψ₀ f₀ h₀
    obtain ⟨g₀, -, hg₀, hj₀, -⟩ := IsCornerReference.exists_windows D Pf G hη hι h₀ hd
    obtain ⟨hμ₀, hf₀, hp₀, -, hband⟩ := h₀
    have hA := D.isCurveFamily_first
    have hB : IsCurveFamily (fractionalFamily F δ) := D.isCurveFamily 2
    have hC := F.isCurveFamily_core
    have h3 := D.isMoveTriple_product
    revert hμ hf hg
    revert ψ
    rw [hx]
    intro ψ hμ hf hg
    refine h3.eq_of_index_zero_of_periodic (waveFamily_shifted F φ γ).symm
      (waveFamily_translate δ).symm waveFamily_core.symm (hp3 0) (T := ∅) (empty_subset _)
      (fun j hj => ?_) (D.hasFlatDiscs_thirdCorner hη hι k) hμ₀ hf₀ hp₀ (fun x hx => hx.elim)
      hband hμ hf hnn (fun θ i₁ i₂ hθa hθc hi₁ hi₂ => ?_)
    · have hw : firstWave φ = (2 : ℝ) • shiftWave φ := by
        ext <;> simp [firstWave, shiftWave] <;> ring
      rw [← IsMovePair.topPoint_tunnelBand, smul_zero, ← hw, D.thirdCorner_eq]
      exact SymmetricProductSpace.mem_points_mk.2 ⟨j, by rw [update_of_ne hj]⟩
    · have hθ : δ (Circle.exp θ) ∉ circleSet (shiftedFamily F φ γ) ∪ circleSet F.core := by
        rw [fractionalFamily_self] at hθa hθc
        rintro (h | h) <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exacts [hθa j hj, hθc j hj]
      obtain ⟨j₁, a₁, b₁⟩ := HS.exists_hasJump_second_pair hA hB hC hf hg hθa hθc
      obtain ⟨j₂, a₂, b₂⟩ := HS.exists_hasJump_second_pair hA hB hC hf₀ hg₀ hθa hθc
      rw [fractionalFamily_self] at b₁ b₂
      have e : i₂ - i₁ = 0 := by
        rw [hi₁.unique a₁, hi₂.unique a₂, b₁.unique (hj.2 θ hθ), b₂.unique (hj₀.2 θ hθ), sub_self]
      rw [e]
      have key := h3.second.exists_zero_class (x := p)
      rw [waveFamily_translate, waveFamily_core] at key
      obtain ⟨π₀, g₁, hg₁, hμ₁, hzero, hjump⟩ := key (D.secondCorner k)
        ⟨fun h => (hp3 0).1 (h.elim (fun h => Or.inl (Or.inr h)) Or.inr), (hp3 0).2⟩
      have hg₁p : g₁ p = 0 := hzero p fun h =>
        (hp3 0).1 (h.elim (fun h => Or.inl (Or.inr h)) Or.inr)
      exact ⟨π₀, g₁, hg₁, by rwa [show g₁ (twistedPoints F p 0) = 0 from hg₁p, mul_zero], hjump,
        fun _ u hu => hzero u hu⟩
  obtain ⟨ψ₀, f₀, h₀⟩ := href k W V hd hkk.1 hkk.2
  exact ⟨W, V, hd, ⟨l, hl⟩, hk, (hmain ψ₀ f₀ h₀).2.1, (hmain ψ₀ f₀ h₀).1,
    fun ψ₁ f₁ h₁ => (hmain ψ₁ f₁ h₁).2.2⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
