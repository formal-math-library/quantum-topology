/-
Rearrangement of the critical values of a gradient-like field, by index.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.PrescribedValues
import Canon.Other.Proofs.Lemmas.Manifold.Morse.IndexTransform
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.GradientField
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex

/-!
# Ordering the critical values by the index

A gradient-like field stays gradient-like, with the same indices, when critical values are
prescribed that increase along the connecting orbits. If every connecting orbit raises the index,
the values can be the indices themselves: the function becomes self-indexing.

## Main results

* `HandleCalculus.exists_prescribed_isGradientLike`: prescribed values for a gradient-like field;
* `HandleCalculus.exists_isSelfIndexing_of_index_lt`: a self-indexing function.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f g : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)} {p : M} {i : ℕ}
  {ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

/-- A Morse chart in which a field is linear gives one, scaled, for a function which near the
centre is a positive multiple of the first one shifted. -/
theorem exists_linear_morseChart_of_affine (hψ : IsMorseChart f p i ψ)
    (hlin : ∀ x ∈ ψ.source, ∀ l,
      differential (𝓡 n) (𝓡 n) ψ x (X x) l = morseSign i l * ψ x l)
    {a c : ℝ} (hc : 0 < c) (hg : g =ᶠ[𝓝 p] fun x => a + c * f x) :
    ∃ χ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), IsMorseChart g p i χ ∧
      ∀ x ∈ χ.source, ∀ l, differential (𝓡 n) (𝓡 n) χ x (X x) l = morseSign i l * χ x l := by
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hg
  set L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (√c) (Real.sqrt_ne_zero'.2 hc))
  have h1 : IsMorseChart (fun x => a + c * f x) p i (ψ.transHomeomorph L.toHomeomorph) :=
    hψ.transLinear a c L fun v => by
      show morseForm i (√c • v) = c * morseForm i v
      rw [morseForm_smul, Real.sq_sqrt hc.le]
  refine ⟨_, h1.restr hUo hpU hU, fun x hx l => ?_⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ hUo] at hx
  have hd : MDifferentiableAt (𝓡 n) (𝓡 n) ψ x :=
    ((contMDiffOn_of_mem_maximalAtlas hψ.1).contMDiffAt
      (ψ.open_source.mem_nhds hx.1)).mdifferentiableAt (by simp)
  have e : differential (𝓡 n) (𝓡 n) (fun y => √c • ψ y) x (X x) =
      √c • differential (𝓡 n) (𝓡 n) ψ x (X x) := by
    show mfderiv (𝓡 n) (𝓡 n) (√c • (ψ : M → EuclideanSpace ℝ (Fin n))) x (X x) = _
    rw [(hd.hasMFDerivAt.const_smul √c).mfderiv]
    rfl
  have e' : differential (𝓡 n) (𝓡 n) ((ψ.transHomeomorph L.toHomeomorph).restr U) x (X x) l =
      (√c • differential (𝓡 n) (𝓡 n) ψ x (X x)) l := congrArg (· l) e
  rw [e']
  show √c * differential (𝓡 n) (𝓡 n) ψ x (X x) l = morseSign i l * (√c * ψ x l)
  rw [hlin x hx.1 l]
  ring

variable [T2Space M]

omit [T2Space M] in
/-- A gradient-like field is one of its pseudo-gradients. -/
theorem isPseudoGradient_of_isGradientLike (h : IsGradientLike f X) : IsPseudoGradient f X where
  contMDiff_field := h.1
  pos := h.2.1
  eq_zero _ hp := h.field_eq_zero hp

variable [CompactSpace M] {φ : ℝ → M → M}

/-- Values increasing strictly along the connecting orbits of a gradient-like field are the
critical values of a Morse function with the same critical points and indices for which the field
is gradient-like. -/
theorem exists_prescribed_isGradientLike (hf : IsMorseFunction (𝓡 n) f) (hX : IsGradientLike f X)
    (hφ : IsFlowOf φ X) (v : M → ℝ)
    (hv : ∀ x a b, IsCriticalPoint (𝓡 n) f a → IsCriticalPoint (𝓡 n) f b → a ≠ b →
      Tendsto (fun t => φ t x) atBot (𝓝 a) → Tendsto (fun t => φ t x) atTop (𝓝 b) → v a < v b) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 n) g ∧ IsGradientLike g X ∧
      (∀ p, IsCriticalPoint (𝓡 n) g p ↔ IsCriticalPoint (𝓡 n) f p) ∧
      ∃ ε > 0, ∀ p, IsCriticalPoint (𝓡 n) f p → g p = v p ∧
        (g =ᶠ[𝓝 p] fun x => v p + ε * (f x - f p)) ∧
        ∀ i, HasMorseIndex n f p i → HasMorseIndex n g p i := by
  obtain ⟨g, hg, hgX, hiff, ε, hε, hgerm⟩ :=
    exists_prescribed_criticalValues hf (isPseudoGradient_of_isGradientLike hX) hφ v hv
  have hev : ∀ p, IsCriticalPoint (𝓡 n) f p →
      g =ᶠ[𝓝 p] fun x => v p - ε * f p + ε * f x := fun p hp =>
    (hgerm p hp).2.trans (Eventually.of_forall fun x => by ring)
  refine ⟨g, hg, ⟨hX.1, hgX.pos, fun p hp => ?_⟩, hiff, ε, hε,
    fun p hp => ⟨(hgerm p hp).1, (hgerm p hp).2, fun i hi => ?_⟩⟩
  · obtain ⟨i, ψ, hψ, hlin⟩ := hX.2.2 p ((hiff p).1 hp)
    exact ⟨i, exists_linear_morseChart_of_affine hψ hlin hε (hev p ((hiff p).1 hp))⟩
  · obtain ⟨hi', χ, hχ⟩ := hi.affine (v p - ε * f p) hε
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 (hev p hp)
    exact ⟨hi', _, hχ.restr hUo hpU hU⟩

/-- A gradient-like field all of whose connecting orbits raise the index is that of a self-indexing
function with the same critical points and indices. -/
theorem exists_isSelfIndexing_of_index_lt (hf : IsMorseFunction (𝓡 n) f) (hX : IsGradientLike f X)
    (hφ : IsFlowOf φ X)
    (hlt : ∀ x a b i j, IsCriticalPoint (𝓡 n) f a → IsCriticalPoint (𝓡 n) f b → a ≠ b →
      Tendsto (fun t => φ t x) atBot (𝓝 a) → Tendsto (fun t => φ t x) atTop (𝓝 b) →
      HasMorseIndex n f a i → HasMorseIndex n f b j → i < j) :
    ∃ g : M → ℝ, IsSelfIndexing n g ∧ IsGradientLike g X ∧
      (∀ p, IsCriticalPoint (𝓡 n) g p ↔ IsCriticalPoint (𝓡 n) f p) ∧
      ∀ p i, IsCriticalPoint (𝓡 n) f p → HasMorseIndex n f p i →
        HasMorseIndex n g p i ∧ g p = i := by
  classical
  have hex : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ i, HasMorseIndex n f p i := fun p hp => by
    obtain ⟨i, ψ, hψ, -⟩ := hX.2.2 p hp
    exact ⟨min i n, min_le_right _ _, ψ, hψ.1, hψ.2.1, hψ.2.2.1,
      fun w hw => by simpa only [morseSign_min] using hψ.2.2.2 w hw⟩
  have huniq : ∀ {p i j}, IsCriticalPoint (𝓡 n) f p → HasMorseIndex n f p i →
      HasMorseIndex n f p j → i = j := fun hp hi hj =>
    (hX.isLinearZero_of_hasMorseIndex hp hi).unique (hX.isLinearZero_of_hasMorseIndex hp hj)
  set v : M → ℝ := fun p => if h : IsCriticalPoint (𝓡 n) f p then ((hex p h).choose : ℝ) else 0
  obtain ⟨g, hg, hgX, hiff, ε, -, hp'⟩ := exists_prescribed_isGradientLike hf hX hφ v
    fun x a b ha hb hab h1 h2 => by
      simp only [v, dif_pos ha, dif_pos hb, Nat.cast_lt]
      exact hlt x a b _ _ ha hb hab h1 h2 (hex a ha).choose_spec (hex b hb).choose_spec
  have key : ∀ p i, IsCriticalPoint (𝓡 n) f p → HasMorseIndex n f p i →
      HasMorseIndex n g p i ∧ g p = i := fun p i hp hi => ⟨(hp' p hp).2.2 i hi, by
    rw [(hp' p hp).1]
    simp only [v, dif_pos hp, huniq hp (hex p hp).choose_spec hi]⟩
  exact ⟨g, ⟨hg, fun p hp => let ⟨i, hi⟩ := hex p ((hiff p).1 hp)
    ⟨i, key p i ((hiff p).1 hp) hi⟩⟩, hgX, hiff, key⟩

end HandleCalculus
