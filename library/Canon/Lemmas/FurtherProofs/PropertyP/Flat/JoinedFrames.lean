/-
Frames of flat connections on unions of two halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.DoubleFrame

/-!
# Frames on the union of two halves

Two halves with the same neck are put together to a twisted space.  Double-valued frames of a flat
connection along maps to the two halves give one on the whole space, if they agree at one point
beyond the middle of the neck.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isDoubleFrame`: frames on the halves are
  joined.
* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isDoubleFrame_of_maps`: frames along maps to
  the halves are joined.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- Where the function `s` is at least `T`, a property holds at a point if and only if it holds
nearby.  If it holds at one point, then it holds at a point where `s` is `T`. -/
private theorem exists_eq_of_eventually_iff {P : Type*} [TopologicalSpace P] [PreconnectedSpace P]
    {s : P → ℝ} {T : ℝ} (hs : Continuous s) {p : P → Prop}
    (hp : ∀ x, T ≤ s x → ∀ᶠ z in 𝓝[{x | T ≤ s x}] x, p z ↔ p x) {x y : P} (hx : T ≤ s x)
    (hpx : p x) (hy : s y < T) : ∃ x, s x = T ∧ p x := by
  by_contra! h
  have h1 : IsClopen {x | T < s x ∧ p x} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_),
      isOpen_iff_mem_nhds.2 fun z hz => ?_⟩
    · rcases lt_or_ge (s z) T with h1 | h1
      · filter_upwards [(isOpen_lt hs continuous_const).mem_nhds h1] with w hw hw'
        exact (hw.trans hw'.1).false
      · have h2 : ¬p z := fun h2 => hz ⟨lt_of_le_of_ne h1 fun h3 => h z h3.symm h2, h2⟩
        filter_upwards [eventually_nhdsWithin_iff.1 (hp z h1)] with w hw hw'
        exact h2 ((hw hw'.1.le).1 hw'.2)
    · filter_upwards [eventually_nhdsWithin_iff.1 (hp z hz.1.le),
        (isOpen_lt continuous_const hs).mem_nhds hz.1] with w hw hw'
      exact ⟨hw', (hw (le_of_lt hw')).2 hz.2⟩
  rcases isClopen_iff.1 h1 with h2 | h2
  · exact h2.subset ⟨lt_of_le_of_ne hx fun h3 => h x h3.symm hpx, hpx⟩
  · exact (hy.trans (h2.superset (mem_univ y)).1).false

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {A₀ A₁ : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A₀ c} {R : TwistedHalf f' A₁ c} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}
  {A : Fin 4 → X → ℍ[ℝ]}

namespace TwistedHalf.IsUnion

variable (h : L.IsUnion R X i k T)
include h

/-- **Frames on the halves of a union** are joined, if they agree on the middle of the neck. -/
theorem exists_isDoubleFrame (hA : ∀ i x, (A i x).re = 0) {w : L.toPiece → unitary ℍ[ℝ]}
    {w' : R.toPiece → unitary ℍ[ℝ]}
    (hw : IsDoubleFrame (𝓡 4) X.frame pairTwist A i {x | L.neckTime x ≤ T} w)
    (hw' : IsDoubleFrame (𝓡 4) X.frame pairTwist A k {x | R.neckTime x ≤ T} w')
    (hn : ∀ y, w' (R.neck (T, y)) = w (L.neck (T, y)) ∨ w' (R.neck (T, y)) = -w (L.neck (T, y))) :
    ∃ u, IsDoubleFrame (𝓡 4) X.frame pairTwist A id univ u := by
  classical
  obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
  have hT := h.one_le
  have hσc := hσ.time.contMDiff.continuous
  have hi : ∀ x, σ x ≤ 0 → x ∈ i.target := fun x hx => by
    rw [hσ.left.target_eq]
    exact hx.trans_lt (by linarith)
  have hk : ∀ x, 0 ≤ σ x → x ∈ k.target := fun x hx => by
    rw [hσ.right.target_eq]
    exact (neg_nonpos.2 hx).trans_lt (by linarith)
  have hil : ∀ x, σ x ≤ 0 → L.neckTime (i.symm x) = T + σ x := fun x hx => by
    have h1 := i.map_target (hi x hx)
    rw [hσ.left.source_eq] at h1
    have h2 := hσ.left.apply_eq _ h1
    rw [i.right_inv (hi x hx)] at h2
    linarith
  have hkl : ∀ x, 0 ≤ σ x → R.neckTime (k.symm x) = T - σ x := fun x hx => by
    have h1 := k.map_target (hk x hx)
    rw [hσ.right.source_eq] at h1
    have h2 := hσ.right.apply_eq _ h1
    rw [k.right_inv (hk x hx)] at h2
    linarith
  have h1 : IsDoubleFrame (𝓡 4) X.frame pairTwist A id {x | σ x ≤ 0} (w ∘ i.symm) :=
    (hw.comp (i.continuousOn_symm.mono hi) (fun x hx => (hil x hx).trans_le (by
      linarith [show σ x ≤ 0 from hx])) fun g x hx => hσ.left.symm_smul hσ.time_left g
        (lt_of_le_of_lt hx (by linarith))).congr fun x hx => (i.right_inv (hi x hx)).symm
  have h2 : IsDoubleFrame (𝓡 4) X.frame pairTwist A id {x | 0 ≤ σ x} (w' ∘ k.symm) :=
    (hw'.comp (k.continuousOn_symm.mono hk) (fun x hx => (hkl x hx).trans_le (by
      linarith [show 0 ≤ σ x from hx])) fun g x hx => hσ.right.symm_smul hσ.time_right g
        (lt_of_le_of_lt (neg_nonpos.2 hx) (by linarith))).congr
          fun x hx => (k.right_inv (hk x hx)).symm
  refine ⟨_, (h1.union X.isLocalFrameOn hA h2 (isClosed_le hσc continuous_const)
    (isClosed_le continuous_const hσc) continuousOn_id (fun g x => ?_) fun x hx hx' => ?_).mono
      fun x _ => le_total (σ x) 0⟩
  · show σ (g • x) ≤ 0 ↔ σ x ≤ 0
    rw [hσ.time.smul]
  · have h3 : L.neckTime (i.symm x) = T := by
      rw [hil x hx, le_antisymm (show σ x ≤ 0 from hx) hx', add_zero]
    obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq (i.symm x) (h3.symm ▸ by linarith)
    rw [h3] at hy
    have h4 : k.symm x = R.neck (T, y) := by
      rw [← i.right_inv (hi x hx), ← hy, h.apply_neck T y (by linarith) (by linarith),
        show 2 * T - T = T by ring, k.left_inv]
      rw [hσ.right.source_eq]
      exact (R.isProductEnd.height (T, y) (by linarith)).trans_lt (by linarith)
    simp only [Function.comp_apply, h4, ← hy]
    exact hn y

/-- **Frames along maps to the two halves** are joined, if they agree at one point beyond the middle
of the neck. -/
theorem exists_isDoubleFrame_of_maps [PreconnectedSpace N] (hA : ∀ i x, (A i x).re = 0)
    {P W W' : Type*} [TopologicalSpace P] [PreconnectedSpace P] [MulAction (Fin 2 → ℤˣ) P]
    [TopologicalSpace W] [MulAction (Fin 2 → ℤˣ) W] [TopologicalSpace W']
    [MulAction (Fin 2 → ℤˣ) W']
    {ρ : W → L.toPiece} {ρ' : W' → R.toPiece} {w : W → unitary ℍ[ℝ]} {w' : W' → unitary ℍ[ℝ]}
    (hρ : Continuous ρ) (hρT : ∀ x, L.neckTime (ρ x) ≤ T)
    (hw : IsDoubleFrame (𝓡 4) X.frame pairTwist A (i ∘ ρ) univ w)
    (hw' : IsDoubleFrame (𝓡 4) X.frame pairTwist A (k ∘ ρ') univ w')
    {τ : L.toPiece → W} {τ' : R.toPiece → W'} (hτ : Continuous τ) (hτ' : Continuous τ')
    (hτg : ∀ (g : Fin 2 → ℤˣ) x, τ (g • x) = g • τ x)
    (hτg' : ∀ (g : Fin 2 → ℤˣ) x, τ' (g • x) = g • τ' x)
    (hρτ : ∀ x, L.neckTime x ≤ T → ρ (τ x) = x) (hρτ' : ∀ x, R.neckTime x ≤ T → ρ' (τ' x) = x)
    {s : P → ℝ} (hs : Continuous s) {ν : P → W} {ν' : P → W'} (hν : ContinuousOn ν {x | T ≤ s x})
    (hν' : ContinuousOn ν' {x | T ≤ s x})
    (hνg : ∀ (g : Fin 2 → ℤˣ) x, T ≤ s x → ν (g • x) = g • ν x)
    (hνg' : ∀ (g : Fin 2 → ℤˣ) x, T ≤ s x → ν' (g • x) = g • ν' x)
    (hνρ : ∀ x, T ≤ s x → ∃ y, ρ (ν x) = L.neck (T, y) ∧ ρ' (ν' x) = R.neck (T, y))
    (hντ : ∀ x, s x = T → ∃ y, ν x = τ (L.neck (T, y)) ∧ ν' x = τ' (R.neck (T, y)))
    {x₀ x₁ : P} (hx₀ : T ≤ s x₀) (hwx₀ : w' (ν' x₀) = w (ν x₀) ∨ w' (ν' x₀) = -w (ν x₀))
    (hx₁ : s x₁ < T) : ∃ u, IsDoubleFrame (𝓡 4) X.frame pairTwist A id univ u := by
  have hT := h.one_le
  have hn (y : N) : i (L.neck (T, y)) = k (R.neck (T, y)) := by
    rw [h.apply_neck T y (by linarith) (by linarith), show 2 * T - T = T by ring]
  have hi : ContinuousOn i {x | L.neckTime x ≤ T} := by
    obtain ⟨σ, hσ⟩ := h.exists_isLongNeck
    refine i.continuousOn.mono fun x hx => hσ.left.source_eq.superset ?_
    exact lt_of_le_of_lt (show L.neckTime x ≤ T from hx) (by linarith)
  have h1 := hw.comp hν (mapsTo_univ _ _) hνg
  have h2 := (hw'.comp hν' (mapsTo_univ _ _) hνg').congr (f' := (i ∘ ρ) ∘ ν) fun x hx => by
    obtain ⟨y, hy, hy'⟩ := hνρ x hx
    simp only [Function.comp_apply, hy, hy', hn]
  obtain ⟨x, hx, hwx⟩ := exists_eq_of_eventually_iff hs (fun x hx => h1.eventually_iff
    X.isLocalFrameOn hA h2 (hi.comp (hρ.comp_continuousOn hν) fun x _ => hρT _) hx) hx₀ hwx₀ hx₁
  obtain ⟨y, hy, hy'⟩ := hντ x hx
  have hc : Continuous fun y => L.neck (T, y) := continuous_iff_continuousAt.2 fun y =>
    (L.neck.continuousAt (L.isProductEnd.mem_source (show (0 : ℝ) < T by linarith))).comp
      (f := fun y => (T, y)) (by fun_prop)
  have hc' : Continuous fun y => R.neck (T, y) := continuous_iff_continuousAt.2 fun y =>
    (R.neck.continuousAt (R.isProductEnd.mem_source (show (0 : ℝ) < T by linarith))).comp
      (f := fun y => (T, y)) (by fun_prop)
  have h3 : IsDoubleFrame (𝓡 4) X.frame pairTwist A i {x | L.neckTime x ≤ T} (w ∘ τ) :=
    (hw.comp hτ.continuousOn (mapsTo_univ _ _) fun g x _ => hτg g x).congr fun x hx => by
      simp only [Function.comp_apply, hρτ x hx]
  have h4 : IsDoubleFrame (𝓡 4) X.frame pairTwist A k {x | R.neckTime x ≤ T} (w' ∘ τ') :=
    (hw'.comp hτ'.continuousOn (mapsTo_univ _ _) fun g x _ => hτg' g x).congr fun x hx => by
      simp only [Function.comp_apply, hρτ' x hx]
  have ht (y : N) : L.neckTime (L.neck (T, y)) ≤ T :=
    (L.isProductEnd.height (T, y) (by linarith)).le
  have h5 := h3.comp (k := fun y => L.neck (T, y)) (R := univ) hc.continuousOn (fun y _ => ht y)
    fun g y _ => L.isProductEnd.smul g _ _ (by linarith)
  have h6 := (h4.comp (k := fun y => R.neck (T, y)) (R := univ) hc'.continuousOn
    (fun y _ => (R.isProductEnd.height (T, y) (by linarith)).le) fun g y _ =>
      R.isProductEnd.smul g _ _ (by linarith)).congr (f' := i ∘ fun y => L.neck (T, y))
        fun y _ => hn y
  exact h.exists_isDoubleFrame hA h3 h4 fun z => h5.eq_or_eq_neg X.isLocalFrameOn hA h6
    (hi.comp hc.continuousOn fun y _ => ht y) isPreconnected_univ (mem_univ y)
      (by simpa only [Function.comp_apply, hy, hy'] using hwx) (mem_univ z)

end TwistedHalf.IsUnion

end FurtherProofs.PropertyP
