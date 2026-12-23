/-
The Spin^c structure of a path of tuples does not depend on the bump functions.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.BumpExists
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Structures

/-!
# Structures of paths of tuples

A path of tuples of points on the attaching circles of the first handlebody of a Heegaard triple,
with bump functions about its sheets, gives fields of the handlebodies without zeros, and so an
almost complex structure of the four-manifold.  Its class depends only on the path up to homotopy
with fixed ends.

## Main results

* `FloerAnalysis.TripleManifold.IsBumpFamily.const`: the bump functions of a member of a family.
* `FloerAnalysis.TripleManifold.IsBumpFamily.segment`: the segment between two bump functions.
* `FloerAnalysis.TripleManifold.IsGluing.exists_spinC`: the structure of a path of tuples.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

open Manifold3

variable {S : Type} {V : Fin 3 → Type} [∀ i, TopologicalSpace (V i)] {X : Type}
  [TopologicalSpace X]

section

variable {ι : Type} {k : ∀ i, S × ℝ → V i} {j : ∀ i, unitInterval × V i → X}
  {e : ∀ i, ι → OpenPartialHomeomorph (V i) (EuclideanSpace ℝ (Fin 3))} {Ω₁ : ι → Set (V 1)}
  {Ω₂ : ι → Set (V 2)} {p : unitInterval → unitInterval → ι → S} {G : ι → unitInterval → X → ℝ}

/-- The bump functions of a member of a family of paths. -/
theorem IsBumpFamily.const (h : IsBumpFamily k j e Ω₁ Ω₂ p G) (s : unitInterval) :
    IsBumpFamily k j e Ω₁ Ω₂ (fun _ => p s) fun i _ => G i s := by
  have hs (i) (s' : unitInterval) (x : X)
      (hx : (s', x) ∈ tsupport fun q : unitInterval × X => G i s q.2) :
      (s, x) ∈ tsupport fun q : unitInterval × X => G i q.1 q.2 := by
    have h1 : Continuous fun q : unitInterval × X => (s, q.2) := by fun_prop
    have h2 : tsupport (fun q : unitInterval × X => G i s q.2) ⊆
        (fun q => (s, q.2)) ⁻¹' tsupport fun q : unitInterval × X => G i q.1 q.2 :=
      closure_minimal (fun q hq => subset_closure hq) ((isClosed_tsupport _).preimage h1)
    exact h2 hx
  exact {
    continuous := fun i => (h.continuous i).comp (f := fun q : unitInterval × X => (s, q.2))
      (by fun_prop)
    mem_Icc := fun i _ => h.mem_Icc i s
    eq_one := fun i _ => h.eq_one i s
    fst_mem := fun i s' r y hy hy' => h.fst_mem i s r y hy (hs i s' _ hy')
    snd_mem := fun i s' y hy hy' => h.snd_mem i s y hy (hs i s' _ hy')
    trd_mem := fun i s' y hy hy' => h.trd_mem i s y hy (hs i s' _ hy') }

/-- The segment between two bump functions of one path. -/
theorem IsBumpFamily.segment {p : unitInterval → ι → S} {G G' : ι → X → ℝ}
    (h : IsBumpFamily k j e Ω₁ Ω₂ (fun _ => p) fun i _ => G i)
    (h' : IsBumpFamily k j e Ω₁ Ω₂ (fun _ => p) fun i _ => G' i) :
    IsBumpFamily k j e Ω₁ Ω₂ (fun _ => p) fun i s x => (1 - s) * G i x + s * G' i x := by
  have hs (i) (q : unitInterval × X)
      (hq : q ∈ tsupport fun q : unitInterval × X => (1 - q.1 : ℝ) * G i q.2 + q.1 * G' i q.2) :
      q ∈ tsupport (fun q : unitInterval × X => G i q.2) ∨
        q ∈ tsupport fun q : unitInterval × X => G' i q.2 := by
    refine closure_minimal (s := support _) (fun q hq => ?_)
      ((isClosed_tsupport _).union (isClosed_tsupport _)) hq
    by_contra h0
    simp only [mem_union, not_or] at h0
    refine hq ?_
    have h1 := image_eq_zero_of_notMem_tsupport h0.1
    have h2 := image_eq_zero_of_notMem_tsupport h0.2
    show (1 - q.1 : ℝ) * G i q.2 + q.1 * G' i q.2 = 0
    rw [h1, h2, mul_zero, mul_zero, add_zero]
  exact {
    continuous := fun i => by
      have h1 : Continuous fun q : unitInterval × X => G i q.2 := h.continuous i
      have h2 : Continuous fun q : unitInterval × X => G' i q.2 := h'.continuous i
      have h3 : Continuous fun q : unitInterval × X => (q.1 : ℝ) := by fun_prop
      exact ((continuous_const.sub h3).mul h1).add (h3.mul h2)
    mem_Icc := fun i s x => by
      obtain ⟨h1, h2⟩ := h.mem_Icc i 0 x
      obtain ⟨h3, h4⟩ := h'.mem_Icc i 0 x
      obtain ⟨h5, h6⟩ := s.2
      constructor <;> nlinarith
    eq_one := fun i s x hx => by
      rw [h.eq_one i s x hx, h'.eq_one i s x hx]
      ring
    fst_mem := fun i s r y hy hy' =>
      (hs i _ hy').elim (h.fst_mem i s r y hy) (h'.fst_mem i s r y hy)
    snd_mem := fun i s y hy hy' => (hs i _ hy').elim (h.snd_mem i s y hy) (h'.snd_mem i s y hy)
    trd_mem := fun i s y hy hy' => (hs i _ hy').elim (h.trd_mem i s y hy) (h'.trd_mem i s y hy) }

end

variable [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)] [∀ i, IsManifold (𝓡 3) ∞ (V i)]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X] [T2Space X] [CompactSpace X]
  [∀ i, T2Space (V i)] {k : ∀ i, S × ℝ → V i} {j : ∀ i, unitInterval × V i → X} {f : ℂ × S → X}
  {d : ℕ} {g : Fin 3 → Fin d → Circle → S} {z : S} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {oV : ∀ i, Manifold.Orientation (𝓡 3) (V i)} {oX : Manifold.Orientation (𝓡∂ 4) X}
  {w : ∀ i, ∀ y : V i, TangentSpace (𝓡 3) y} {c : Option (Fin d) → V 0}
  {e : ∀ i, Option (Fin d) → OpenPartialHomeomorph (V i) (EuclideanSpace ℝ (Fin 3))}
  {Ω₁ : Option (Fin d) → Set (V 1)} {Ω₂ : Option (Fin d) → Set (V 2)}
  {U₁ : Option (Fin d) → ∀ y : V 1, TangentSpace (𝓡 3) y}
  {U₂ : Option (Fin d) → ∀ y : V 2, TangentSpace (𝓡 3) y} {θ₀ θ₁ : Fin d → Circle}

/-- **The structure of a path of tuples.**  The gradient-like fields of the handlebodies and a path
of tuples on the circles of the first one have a `Spin^c` structure: for every path that is
homotopic to the given one with fixed ends and every neighbourhood `O` of its sheets, the fields
are, off `O`, positive normals of the complex tangencies for some almost complex structure of the
class. -/
theorem IsGluing.exists_spinC (h : IsGluing k j f)
    (hj : ∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ 4) ∞ (j i))
    (hjo : ∀ i, ((Manifold.Orientation.icc 0 1).prod (oV i)).Preserves oX (j i))
    (hV : ∀ i, IsOpenHandlebody oS (oV i) (g i) (k i)) (hg : ∀ i, Continuous (g 0 i))
    (h₀ : IsHandlebodyField (g 0) z (k 0) (w 0) c (e 0))
    (hw : ∀ i, Continuous fun y => (⟨y, w i y⟩ : TangentBundle (𝓡 3) (V i)))
    (hwk : ∀ i q, w i (k i q) =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (k i) q ((0 : ℂ), (1 : ℝ)))
    (h₁ : IsMeeting (k 0) (k 1) (w 1) (e 0) (pointedTuple (g 0) z θ₀) (e 1) Ω₁ U₁)
    (h₂ : IsMeeting (k 0) (k 2) (w 2) (e 0) (pointedTuple (g 0) z θ₁) (e 2) Ω₂ U₂)
    (θ' : C(unitInterval, Fin d → Circle)) (hθ' : θ' 0 = θ₀ ∧ θ' 1 = θ₁) :
    ∃ s : SpinCStructure oX, ∀ θ : C(unitInterval × unitInterval, Fin d → Circle),
      (∀ r, θ (0, r) = θ' r) → (∀ s, θ (s, 0) = θ₀ ∧ θ (s, 1) = θ₁) → ∀ O : Set X, IsOpen O →
      (∀ i, sheet k j e (fun r => pointedTuple (g 0) z (θ (1, r))) i ⊆ O) →
      ∃ J : AlmostComplexPair oX, J.spinC = s ∧ J.punctures = ∅ ∧
        (∀ r, ∀ y ∈ (k 0 '' (univ ×ˢ Ioi 0))ᶜ, j 0 (r, y) ∉ O →
          IsPositiveNormalAt (oV 0) (fun y => j 0 (r, y)) J.J y (w 0 y)) ∧
        (∀ y ∈ (k 1 '' (univ ×ˢ Ioi 0))ᶜ, j 1 (1, y) ∉ O →
          IsPositiveNormalAt (-oV 1) (fun y => j 1 (1, y)) J.J y (-w 1 y)) ∧
        ∀ y ∈ (k 2 '' (univ ×ˢ Ioi 0))ᶜ, j 2 (0, y) ∉ O →
          IsPositiveNormalAt (-oV 2) (fun y => j 2 (0, y)) J.J y (-w 2 y) := by
  obtain ⟨P, hP, hPn⟩ := h.exists_pair hj hjo hV hwk
  -- the fields of a path and of bump functions for it
  have hc (θ : C(unitInterval, Fin d → Circle)) (hθ : θ 0 = θ₀ ∧ θ 1 = θ₁)
      {G : Option (Fin d) → X → ℝ}
      (hG : IsBumpFamily k j e Ω₁ Ω₂ (fun _ r => pointedTuple (g 0) z (θ r)) fun i _ => G i) :
      IsSideFamily k fun _ => bumpFields k j e w U₁ U₂ (fun r => pointedTuple (g 0) z (θ r)) G :=
    isSideFamily_bumpFields h hV hg h₀ hw hwk h₁ h₂ (θ.comp ContinuousMap.snd) (fun _ => hθ) hG
  -- the class does not depend on the bump functions
  have key (θ : C(unitInterval, Fin d → Circle)) (hθ : θ 0 = θ₀ ∧ θ 1 = θ₁)
      {G G' : Option (Fin d) → X → ℝ}
      (hG : IsBumpFamily k j e Ω₁ Ω₂ (fun _ r => pointedTuple (g 0) z (θ r)) fun i _ => G i)
      (hG' : IsBumpFamily k j e Ω₁ Ω₂ (fun _ r => pointedTuple (g 0) z (θ r)) fun i _ => G' i) :
      (P ⟨_, hc θ hθ hG⟩).spinC = (P ⟨_, hc θ hθ hG'⟩).spinC := by
    have h3 := hP _ (isSideFamily_bumpFields h hV hg h₀ hw hwk h₁ h₂ (θ.comp ContinuousMap.snd)
      (fun _ => hθ) (hG.segment hG'))
    have e0 (i) (x) : (1 - (0 : unitInterval)) * G i x + (0 : unitInterval) * G' i x = G i x := by
      simp
    have e1 (i) (x) : (1 - (1 : unitInterval)) * G i x + (1 : unitInterval) * G' i x = G' i x := by
      simp
    simp only [e0, e1] at h3
    exact h3
  obtain ⟨G₀, hG₀, -⟩ := exists_isBumpFamily h hV hg h₀ h₁ h₂ (θ'.comp ContinuousMap.snd)
    (fun _ => hθ') isOpen_univ fun _ _ => subset_univ _
  refine ⟨(P ⟨_, hc θ' hθ' (hG₀.const 0)⟩).spinC, fun θ hθ0 hθ O hO hOs => ?_⟩
  obtain ⟨G, hG, -⟩ := exists_isBumpFamily h hV hg h₀ h₁ h₂ θ hθ isOpen_univ fun _ _ =>
    subset_univ _
  let θ₁' : C(unitInterval, Fin d → Circle) := θ.comp ((ContinuousMap.const _ 1).prodMk (.id _))
  obtain ⟨G₁, hG₁, hG₁O⟩ := exists_isBumpFamily h hV hg h₀ h₁ h₂ (θ₁'.comp ContinuousMap.snd)
    (fun _ => hθ 1) hO fun _ => hOs
  have hG0 : IsBumpFamily k j e Ω₁ Ω₂ (fun _ r => pointedTuple (g 0) z (θ' r))
      fun i _ => G i 0 := by
    simpa only [hθ0] using hG.const 0
  have h3 := hP _ (isSideFamily_bumpFields h hV hg h₀ hw hwk h₁ h₂ θ hθ hG)
  simp only [hθ0] at h3
  obtain ⟨h4, h5, h6, h7⟩ := hPn ⟨_, hc θ₁' (hθ 1) (hG₁.const 0)⟩
  refine ⟨_, (key θ₁' (hθ 1) (hG₁.const 0) (hG.const 1)).trans
    (h3.symm.trans (key θ' hθ' hG0 (hG₀.const 0))), h4, fun r y hy hyO => h5 r y hy ?_,
    fun y hy hyO => h6 y hy ?_, fun y hy hyO => h7 y hy ?_⟩
  · simp [bumpFields, hG₁O _ _ _ hyO]
  · simp [bumpFields, hG₁O _ _ _ hyO]
  · simp [bumpFields, hG₁O _ _ _ hyO]

end FloerAnalysis.TripleManifold
