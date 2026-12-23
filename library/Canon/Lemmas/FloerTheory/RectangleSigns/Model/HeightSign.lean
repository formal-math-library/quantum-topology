/-
Orientations of rectangle potentials compatible with the changes of the height.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.MoveTests
import Canon.Lemmas.FloerTheory.RectangleSigns.Model.MovedContinuity
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Varying

/-!
# Signs at all heights

The operators of potentials at all heights, read at one height by moves, fill a convex set.  One
orientation of it gives orientations at every height that are carried to each other along paths of
moves whose conjugates are norm continuous.  The move does not matter: a border of test vectors and
test forms varies norm continuously along a segment of moves and stays a framing.

## Main definitions

* `FloerTheory.RectangleSigns.moveBorder`: a border read at another height.
* `FloerTheory.RectangleSigns.IsRectangleSignSystem`: orientations at all heights that moves respect.

## Main results

* `FloerTheory.RectangleSigns.exists_rectangleSignSystem`: existence.
* `FloerTheory.RectangleSigns.transportSign_segment`: the move does not matter.
* `FloerTheory.RectangleSigns.rectangleFramedSign_moved`: framed strips along moving heights.
-/

open Set Filter MeasureTheory SingularInstanton Topology
open FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.Punctured
open FarTopology.InstantonClosed (BorderEquiv)
open ContinuousLinearMap (IsFredholm)
open scoped Real ENNReal

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h H L : ℝ} {f g g' : ℝ → ℝ} {φ : Fin 4 → Fin d → ℝ}
  {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A bounded form composed with a continuous map is bounded, and conversely for isomorphisms. -/
theorem comp_mem_boundedForms_iff {W W' : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup W'] [NormedSpace ℝ W'] (e : W ≃L[ℝ] W') (q : W → ℝ) :
    (fun u => q (e.symm u)) ∈ boundedForms W' ↔ q ∈ boundedForms W := by
  constructor
  · rintro ⟨ℓ, hℓ⟩
    exact ⟨ℓ.comp e.toContinuousLinearMap, funext fun u => by simpa using congrFun hℓ (e u)⟩
  · rintro ⟨ℓ, rfl⟩
    exact ⟨ℓ.comp e.symm.toContinuousLinearMap, funext fun u => rfl⟩

/-- Pushing along two equivalences in turn is pushing along their composition. -/
theorem push_push {U U' U'' T T' T'' : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup U']
    [Module ℝ U'] [AddCommGroup U''] [Module ℝ U''] [AddCommGroup T] [Module ℝ T] [AddCommGroup T']
    [Module ℝ T'] [AddCommGroup T''] [Module ℝ T''] {A : Set U} {A' : Set U'} {A'' : Set U''}
    {E : Set T} {E' : Set T'} {E'' : Set T''} {F : Set (U → ℝ)} {F' : Set (U' → ℝ)}
    {F'' : Set (U'' → ℝ)} (C : BorderEquiv A E F A' E' F') (C' : BorderEquiv A' E' F' A'' E'' F'')
    (C'' : BorderEquiv A E F A'' E'' F'') (hr : ∀ w, C'.rhs (C.rhs w) = C''.rhs w)
    (hu : ∀ u, C.unknown.symm (C'.unknown.symm u) = C''.unknown.symm u) (b : Border U T) :
    C'.push (C.push b) = C''.push b := by
  have h₁ : (fun j => C'.rhs (C.rhs (b.ψ j))) = fun j => C''.rhs (b.ψ j) :=
    funext fun j => hr _
  have h₂ : (fun u => b.Q (C.unknown.symm (C'.unknown.symm u))) =
      fun u => b.Q (C''.unknown.symm u) := funext fun u => congrArg b.Q (hu u)
  show (⟨b.m, b.n, fun j => C'.rhs (C.rhs (b.ψ j)),
      fun u => b.Q (C.unknown.symm (C'.unknown.symm u)), b.M⟩ : Border U'' T'') =
    ⟨b.m, b.n, fun j => C''.rhs (b.ψ j), fun u => b.Q (C''.unknown.symm u), b.M⟩
  rw [h₁, h₂]

variable (hg : IsHeightMove h H g) (hh : 1 / 5 ≤ h) (hH : 1 / 5 ≤ H)

/-- The isomorphisms of a move, for borders. -/
def moveBorderEquiv : BorderEquiv ((⊤ : Submodule ℝ (RectangleW d hH)) : Set (RectangleW d hH))
    ((⊤ : Submodule ℝ (RectangleE d H)) : Set (RectangleE d H))
    (boundedForms (RectangleW d hH))
    ((⊤ : Submodule ℝ (RectangleW d hh)) : Set (RectangleW d hh))
    ((⊤ : Submodule ℝ (RectangleE d h)) : Set (RectangleE d h))
    (boundedForms (RectangleW d hh)) where
  unknown := (moveSections hg hh hH).toLinearEquiv
  rhs := (moveFields hg hh hH).toLinearEquiv
  mem_unknown _ := ⟨fun _ => trivial, fun _ => trivial⟩
  mem_rhs _ := ⟨fun _ => trivial, fun _ => trivial⟩
  mem_form := comp_mem_boundedForms_iff (moveSections hg hh hH)

/-- The border read at the height `h`. -/
def moveBorder (b : RectangleBorder d hH) : RectangleBorder d hh :=
  (moveBorderEquiv hg hh hH).push b

/-- The isomorphisms intertwine an operator with its conjugate. -/
theorem moveOperator_intertwines (D : RectangleW d hH →L[ℝ] RectangleE d H)
    (u : RectangleW d hH) :
    moveOperator hg hh hH D ((moveBorderEquiv hg hh hH).unknown u) =
      (moveBorderEquiv hg hh hH).rhs (D u) := by
  rw [moveOperator_apply]
  exact congrArg (fun η => moveFields hg hh hH (D η))
    ((moveSections hg hh hH).symm_apply_apply u)

/-- Moved framings are framings. -/
theorem isRectangleFraming_moveBorder {D : RectangleW d hH →L[ℝ] RectangleE d H}
    {b : RectangleBorder d hH} :
    IsRectangleFraming (moveBorder hg hh hH b) (moveOperator hg hh hH D) ↔
      IsRectangleFraming b D :=
  (moveBorderEquiv hg hh hH).isFraming_push_iff (moveOperator_intertwines hg hh hH D) b

/-- Moves keep relative signs. -/
theorem relSign_moveBorder (D : RectangleW d hH →L[ℝ] RectangleE d H)
    (b b' : RectangleBorder d hH) :
    relSign (moveOperator hg hh hH D) ((⊤ : Submodule ℝ (RectangleW d hh)) : Set _)
        (⊤ : Submodule ℝ (RectangleE d h)) (boundedForms (RectangleW d hh))
        (moveBorder hg hh hH b) (moveBorder hg hh hH b') =
      relSign D ((⊤ : Submodule ℝ (RectangleW d hH)) : Set _)
        (⊤ : Submodule ℝ (RectangleE d H)) (boundedForms (RectangleW d hH)) b b' :=
  (moveBorderEquiv hg hh hH).relSign_push (moveOperator_intertwines hg hh hH D)
    (fun _ _ _ _ => trivial) trivial b b'

/-- Moves keep transported signs. -/
theorem isBanachTransport_moveBorder {D : ℝ → RectangleW d hH →L[ℝ] RectangleE d H}
    {b b' : RectangleBorder d hH} {σ : ℤ} (hσ : IsBanachTransport D b b' σ) :
    IsBanachTransport (fun t => moveOperator hg hh hH (D t)) (moveBorder hg hh hH b)
      (moveBorder hg hh hH b') σ :=
  (moveBorderEquiv hg hh hH).transportSign_push (fun _ _ _ _ => trivial) trivial
    (fun t => moveOperator_intertwines hg hh hH (D t)) hσ

/-- Moved borders compose. -/
theorem moveBorder_comp (hf : IsHeightMove H L f) (hL : 1 / 5 ≤ L) (b : RectangleBorder d hL) :
    moveBorder hg hh hH (moveBorder hf hH hL b) = moveBorder (hg.comp hf) hh hL b := by
  have hW : ∀ u, (moveSections (d := d) hf hH hL).symm ((moveSections hg hh hH).symm u) =
      (moveSections (hg.comp hf) hh hL).symm u := fun u => by
    refine (moveSections (hg.comp hf) hh hL).injective ?_
    rw [ContinuousLinearEquiv.apply_symm_apply]
    refine Subtype.ext ?_
    rw [coe_moveSections, ← moveJets_comp (hg := hg) (hh := hh) (hH := hH) hf hL,
      ← coe_moveSections hf hH hL, ContinuousLinearEquiv.apply_symm_apply,
      ← coe_moveSections hg hh hH, ContinuousLinearEquiv.apply_symm_apply]
  exact push_push (moveBorderEquiv hf hH hL) (moveBorderEquiv hg hh hH)
    (moveBorderEquiv (hg.comp hf) hh hL)
    (fun w => moveTarget_comp (hg := hg) (hh := hh) (hH := hH) hf hL w) hW b

variable {hg hh hH}

/-- **The move does not matter.**  Along a segment of moves a test framing of the operator of a
potential is carried to itself with the sign one. -/
theorem transportSign_segment (hg' : IsHeightMove h H g') (hB : IsRectanglePotential H φ B)
    (hφ : IsGenericEnds φ) :
    ∃ (b : RectangleBorder d hH) (D : ℝ → RectangleW d hh →L[ℝ] RectangleE d h),
      IsRectangleFraming b (rectangleModelMap hH B) ∧ ContinuousOn D (Icc 0 1) ∧
      (∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1),
        D σ = moveOperator (hg.segment hg' hσ) hh hH (rectangleModelMap hH B)) ∧
      IsBanachTransport D (moveBorder hg hh hH b) (moveBorder hg' hh hH b) 1 := by
  classical
  obtain ⟨b, hb, hψ, hQ⟩ := exists_testFraming (hB.isFredholm_index hφ hH).1
  choose ℓ hℓ hℓQ using hQ
  let D : ℝ → RectangleW d hh →L[ℝ] RectangleE d h := fun σ =>
    if hσ : σ ∈ Icc (0 : ℝ) 1 then moveOperator (hg.segment hg' hσ) hh hH (rectangleModelMap hH B)
    else 0
  let e : ℝ → Fin b.m → RectangleE d h := fun σ j =>
    if hσ : σ ∈ Icc (0 : ℝ) 1 then moveFields (hg.segment hg' hσ) hh hH (b.ψ j) else 0
  let Q : ℝ → RectangleW d hh → Fin b.n → ℝ := fun σ u i =>
    if hσ : σ ∈ Icc (0 : ℝ) 1 then b.Q ((moveSections (hg.segment hg' hσ) hh hH).symm u) i else 0
  let m : ℝ → Fin b.n → RectangleW d hh →L[ℝ] ℝ := fun σ i =>
    if hσ : σ ∈ Icc (0 : ℝ) 1 then
      (ℓ i).comp (moveSections (hg.segment hg' hσ) hh hH).symm.toContinuousLinearMap
    else 0
  have hD : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1),
      D σ = moveOperator (hg.segment hg' hσ) hh hH (rectangleModelMap hH B) :=
    fun σ hσ => dif_pos hσ
  have heq : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1), (⟨b.m, b.n, e σ, Q σ, b.M⟩ : RectangleBorder d hh) =
      moveBorder (hg.segment hg' hσ) hh hH b := fun σ hσ => by
    simp only [e, Q, dif_pos hσ]
    rfl
  have hm : ∀ σ (hσ : σ ∈ Icc (0 : ℝ) 1) i u,
      m σ i u = ℓ i ((moveSections (hg.segment hg' hσ) hh hH).symm u) :=
    fun σ hσ i u => by simp only [m, dif_pos hσ]; rfl
  have hDc := continuousOn_moveOperator_segment hg hg' hh hH hB hD
  have key := (banachRealisation (RectangleW d hh) (RectangleE d h)).transportSign_of_varying
    (Dt := fun σ => ⇑(D σ)) (Lt := D) (ψ := e) (Q := Q) (M := fun _ => b.M) (eψ := e) (ℓ := m)
    (fun σ _ => banachRealisation_realises _)
    (fun σ hσ => by
      rw [hD σ hσ]
      exact isFredholm_moveOperator _ hh hH (hB.isFredholm_index hφ hH).1)
    hDc
    (fun σ hσ => by
      rw [heq σ hσ, hD σ hσ]
      exact (isRectangleFraming_moveBorder _ hh hH).2 hb)
    (fun σ _ j _ => rfl)
    (continuousOn_pi.2 fun j => (hψ j).continuousOn_move hg hg' hh hH
      fun σ hσ => dif_pos hσ)
    (fun σ hσ i u => by
      show Q σ u i = m σ i u
      simp only [Q, dif_pos hσ, hm σ hσ, hℓQ i])
    (continuousOn_pi.2 fun i => (hℓ i).continuousOn_move hg hg' hh fun σ hσ ξ => hm σ hσ i ξ)
    continuousOn_const
  refine ⟨b, D, hb, hDc, hD, ?_⟩
  rw [heq 0 (left_mem_Icc.2 zero_le_one), heq 1 (right_mem_Icc.2 zero_le_one)] at key
  have e0 : (fun t => (1 - (0 : ℝ)) * g t + 0 * g' t) = g := funext fun t => by ring
  have e1 : (fun t => (1 - (1 : ℝ)) * g t + 1 * g' t) = g' := funext fun t => by ring
  simp only [e0, e1] at key
  exact key

/-- Orientations of the potentials at all heights that moves respect: along paths of moves with
norm continuous conjugates they are transported. -/
structure IsRectangleSignSystem (φ : Fin 4 → Fin d → ℝ) (sgn : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ) : Prop where
  model : ∀ H hH, IsRectangleModelSign hH φ (sgn H hH)
  moved : ∀ {h : ℝ} (hh : 1 / 5 ≤ h) {H : ℝ → ℝ} (hH : ∀ τ ∈ Icc (0 : ℝ) 1, 1 / 5 ≤ H τ)
    {g : ℝ → ℝ → ℝ} (hg : ∀ τ ∈ Icc (0 : ℝ) 1, IsHeightMove h (H τ) (g τ))
    {B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {D : ℝ → RectangleW d hh →L[ℝ] RectangleE d h},
    (∀ τ ∈ Icc (0 : ℝ) 1, IsRectanglePotential (H τ) φ (B τ)) →
    (∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1),
      D τ = moveOperator (hg τ hτ) hh (hH τ hτ) (rectangleModelMap (hH τ hτ) (B τ))) →
    ContinuousOn D (Icc 0 1) → ∀ (h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1) (h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1)
      {b : RectangleBorder d (hH 0 h0)} {b' : RectangleBorder d (hH 1 h1)} {σ : ℤ},
    IsRectangleFraming b (rectangleModelMap (hH 0 h0) (B 0)) →
    IsRectangleFraming b' (rectangleModelMap (hH 1 h1) (B 1)) →
    IsBanachTransport D (moveBorder (hg 0 h0) hh (hH 0 h0) b)
      (moveBorder (hg 1 h1) hh (hH 1 h1) b') σ →
    sgn (H 1) (hH 1 h1) (B 1) b' = σ * sgn (H 0) (hH 0 h0) (B 0) b

/-- **Signs at all heights exist.** -/
theorem exists_rectangleSignSystem (hφ : IsGenericEnds φ) :
    ∃ sgn, IsRectangleSignSystem (d := d) φ sgn := by
  classical
  have h0 : (1 / 5 : ℝ) ≤ 1 / 5 := le_rfl
  -- the potentials at all heights with their moves from the least one
  set P := ℝ × (ℝ → ℝ) × (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
  let S : Set P := {p | 1 / 5 ≤ p.1 ∧ IsHeightMove (1 / 5) p.1 p.2.1 ∧
    IsRectanglePotential p.1 φ p.2.2}
  let T : P → RectangleW d h0 →L[ℝ] RectangleE d (1 / 5) := fun p =>
    if hp : p ∈ S then moveOperator hp.2.1 h0 hp.1 (rectangleModelMap hp.1 p.2.2) else 0
  have hT : ∀ {K : ℝ} {k : ℝ → ℝ} {C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hK : 1 / 5 ≤ K)
      (hk : IsHeightMove (1 / 5) K k), IsRectanglePotential K φ C →
      ((K, k, C) : P) ∈ S ∧ T (K, k, C) = moveOperator hk h0 hK (rectangleModelMap hK C) :=
    fun {K k C} hK hk hC => ⟨⟨hK, hk, hC⟩,
      dif_pos (show ((K, k, C) : P) ∈ S from ⟨hK, hk, hC⟩)⟩
  have hF : ∀ p ∈ S, IsFredholm (T p) := by
    rintro ⟨K, k, C⟩ ⟨hK, hk, hC⟩
    rw [(hT hK hk hC).2]
    exact isFredholm_moveOperator hk h0 hK (hC.isFredholm_index hφ hK).1
  have hconv : Convex ℝ (T '' S) := by
    rintro _ ⟨⟨K, k, C⟩, ⟨hK, hk, hC⟩, rfl⟩ _ ⟨⟨K', k', C'⟩, ⟨hK', hk', hC'⟩, rfl⟩ a c ha hc hac
    obtain ⟨hK'', C'', hC'', e⟩ := exists_moveOperator_combination hk h0 hK hk' hK' hC hC' ha hc hac
    obtain ⟨hmem, e'⟩ := hT hK'' (hk.combination hk' ha hc hac) hC''
    exact ⟨_, hmem, by rw [e', e, (hT hK hk hC).2, (hT hK' hk' hC').2]⟩
  obtain ⟨o, ho₁, ho₂, ho₃⟩ := FarFloer.Signs.exists_orientation_of_convex
    (R := banachRealisation (RectangleW d h0) (RectangleE d (1 / 5))) (K := S)
    (D := fun p => ⇑(T p)) (L := T) (fun p _ => banachRealisation_realises _) hF hconv
  let k₀ : ℝ → ℝ → ℝ := fun K t => t + (K - 1 / 5) * Real.smoothTransition (20 * t - 1)
  have hk₀ : ∀ {K : ℝ}, 1 / 5 ≤ K → IsHeightMove (1 / 5) K (k₀ K) := fun hK =>
    isHeightMove_stretch hK
  let sgn : ∀ K : ℝ, ∀ hK : 1 / 5 ≤ K,
      (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hK → ℤ :=
    fun K hK C b => o (K, k₀ K, C) (moveBorder (hk₀ hK) h0 hK b)
  -- any move computes the sign
  have hkey : ∀ {K : ℝ} {k : ℝ → ℝ} {C : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hK : 1 / 5 ≤ K)
      (hk : IsHeightMove (1 / 5) K k), IsRectanglePotential K φ C →
      ∀ b : RectangleBorder d hK, IsRectangleFraming b (rectangleModelMap hK C) →
        o (K, k, C) (moveBorder hk h0 hK b) = sgn K hK C b := by
    intro K k C hK hk hC b hb
    obtain ⟨t, D, ht, hDc, hDe, hD⟩ := transportSign_segment (hg := hk₀ hK) (hh := h0) (hH := hK)
      hk hC hφ
    have hmem : ∀ σ ∈ Icc (0 : ℝ) 1, ((K, fun s => (1 - σ) * k₀ K s + σ * k s, C) : P) ∈ S :=
      fun σ hσ => ⟨hK, (hk₀ hK).segment hk hσ, hC⟩
    have e0 : (fun s => (1 - (0 : ℝ)) * k₀ K s + 0 * k s) = k₀ K := funext fun s => by ring
    have e1 : (fun s => (1 - (1 : ℝ)) * k₀ K s + 1 * k s) = k := funext fun s => by ring
    have hTD : ∀ σ ∈ Icc (0 : ℝ) 1, T (K, fun s => (1 - σ) * k₀ K s + σ * k s, C) = D σ :=
      fun σ hσ => ((hT hK ((hk₀ hK).segment hk hσ) hC).2).trans (hDe σ hσ).symm
    obtain ⟨m₀, t₀⟩ := hT hK (hk₀ hK) hC
    obtain ⟨m₁, t₁⟩ := hT hK hk hC
    have base : o (K, k, C) (moveBorder hk h0 hK t) =
        o (K, k₀ K, C) (moveBorder (hk₀ hK) h0 hK t) := by
      have := ho₃ (fun σ => (K, fun s => (1 - σ) * k₀ K s + σ * k s, C))
        (moveBorder (hk₀ hK) h0 hK t) (moveBorder hk h0 hK t) 1 hmem (hDc.congr hTD)
        (by
          simp only [e0, t₀]
          exact (isRectangleFraming_moveBorder _ h0 hK).2 ht)
        (by
          simp only [e1, t₁]
          exact (isRectangleFraming_moveBorder _ h0 hK).2 ht)
        (transportSign_congr (fun σ hσ u _ => by rw [hTD σ hσ]) hD)
      simp only [e0, e1] at this
      rwa [one_mul] at this
    have r₀ := ho₂ (K, k₀ K, C) (moveBorder (hk₀ hK) h0 hK t) (moveBorder (hk₀ hK) h0 hK b) m₀
      (by rw [t₀]; exact (isRectangleFraming_moveBorder _ h0 hK).2 ht)
      (by rw [t₀]; exact (isRectangleFraming_moveBorder _ h0 hK).2 hb)
    have r₁ := ho₂ (K, k, C) (moveBorder hk h0 hK t) (moveBorder hk h0 hK b) m₁
      (by rw [t₁]; exact (isRectangleFraming_moveBorder _ h0 hK).2 ht)
      (by rw [t₁]; exact (isRectangleFraming_moveBorder _ h0 hK).2 hb)
    rw [t₀, relSign_moveBorder] at r₀
    rw [t₁, relSign_moveBorder] at r₁
    show _ = o (K, k₀ K, C) (moveBorder (hk₀ hK) h0 hK b)
    rw [r₀, r₁, base]
  refine ⟨sgn, fun K hK => ⟨fun C b hC hb => ?_, fun C b b' hC hb hb' => ?_,
    fun C b b' σ hC hc hb hb' hσ => ?_⟩, ?_⟩
  · obtain ⟨m, t⟩ := hT hK (hk₀ hK) hC
    exact ho₁ _ _ m (by rw [t]; exact (isRectangleFraming_moveBorder _ h0 hK).2 hb)
  · obtain ⟨m, t⟩ := hT hK (hk₀ hK) hC
    have := ho₂ _ (moveBorder (hk₀ hK) h0 hK b) (moveBorder (hk₀ hK) h0 hK b') m
      (by rw [t]; exact (isRectangleFraming_moveBorder _ h0 hK).2 hb)
      (by rw [t]; exact (isRectangleFraming_moveBorder _ h0 hK).2 hb')
    rw [t, relSign_moveBorder] at this
    exact this
  · have ht : ∀ τ ∈ Icc (0 : ℝ) 1, T (K, k₀ K, C τ) =
        moveOperator (hk₀ hK) h0 hK (rectangleModelMap hK (C τ)) :=
      fun τ hτ => (hT hK (hk₀ hK) (hC τ hτ)).2
    refine ho₃ (fun τ => (K, k₀ K, C τ)) _ _ σ (fun τ hτ => ⟨hK, hk₀ hK, hC τ hτ⟩) ?_ ?_ ?_
      (transportSign_congr (fun τ hτ u _ => by rw [ht τ hτ])
        (isBanachTransport_moveBorder (hk₀ hK) h0 hK hσ))
    · exact ((continuousOn_const (c := (moveFields (hk₀ hK) h0 hK).toContinuousLinearMap)).clm_comp
        (hc.clm_comp (continuousOn_const
          (c := (moveSections (hk₀ hK) h0 hK).symm.toContinuousLinearMap)))).congr ht
    · rw [ht 0 (left_mem_Icc.2 zero_le_one)]
      exact (isRectangleFraming_moveBorder _ h0 hK).2 hb
    · rw [ht 1 (right_mem_Icc.2 zero_le_one)]
      exact (isRectangleFraming_moveBorder _ h0 hK).2 hb'
  intro h hh K hK k hk C D hC hD hDc i0 i1 b b' σ hb hb' hσ
  set hs := hk₀ hh
  have ht : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1),
      T (K τ, fun s => k τ (k₀ h s), C τ) = moveOperator hs h0 hh (D τ) := fun τ hτ =>
    (hT (hK τ hτ) (hs.comp (hk τ hτ)) (hC τ hτ)).2.trans
      (by rw [hD τ hτ, moveOperator_comp])
  have hfr : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1) (c : RectangleBorder d (hK τ hτ)),
      IsRectangleFraming c (rectangleModelMap (hK τ hτ) (C τ)) →
      IsRectangleFraming (moveBorder (hs.comp (hk τ hτ)) h0 (hK τ hτ) c)
        (T (K τ, fun s => k τ (k₀ h s), C τ)) := fun τ hτ c hc => by
    rw [(hT (hK τ hτ) (hs.comp (hk τ hτ)) (hC τ hτ)).2]
    exact (isRectangleFraming_moveBorder _ h0 (hK τ hτ)).2 hc
  have hpush := isBanachTransport_moveBorder hs h0 hh hσ
  rw [moveBorder_comp, moveBorder_comp] at hpush
  have := ho₃ (fun τ => (K τ, fun s => k τ (k₀ h s), C τ)) _ _ σ
    (fun τ hτ => ⟨hK τ hτ, hs.comp (hk τ hτ), hC τ hτ⟩)
    (((continuousOn_const (c := (moveFields hs h0 hh).toContinuousLinearMap)).clm_comp
      (hDc.clm_comp (continuousOn_const
        (c := (moveSections hs h0 hh).symm.toContinuousLinearMap)))).congr ht)
    (hfr 0 i0 b hb) (hfr 1 i1 b' hb')
    (transportSign_congr (fun τ hτ u _ => by rw [ht τ hτ]) hpush)
  rw [hkey (hK 0 i0) (hs.comp (hk 0 i0)) (hC 0 i0) b hb,
    hkey (hK 1 i1) (hs.comp (hk 1 i1)) (hC 1 i1) b' hb'] at this
  exact this

variable {sgn : ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
  (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}

/-- **Invariance along paths of framed strips with moving heights.**  When the moved scalings form
a norm continuous square of operators of one height, signs are transported to signs. -/
theorem rectangleFramedSign_moved (hφ : IsGenericEnds φ) (hs : IsRectangleSignSystem φ sgn)
    (hh : 1 / 5 ≤ h) {H : ℝ → ℝ} (hH : ∀ τ ∈ Icc (0 : ℝ) 1, 1 / 5 ≤ H τ) {g : ℝ → ℝ → ℝ}
    (hg : ∀ τ ∈ Icc (0 : ℝ) 1, IsHeightMove h (H τ) (g τ))
    {K : ℝ → ℝ × ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hK : ∀ τ ∈ Icc (0 : ℝ) 1, IsFramedStrip ({0, H τ} : Finset ℝ) (K τ) (B τ) (φ 3) (φ 0)
      (cornerEnds (H τ) φ))
    {D : ℝ × ℝ → RectangleW d hh →L[ℝ] RectangleE d h}
    (hD : ∀ z : ℝ × ℝ, ∀ hz : z.1 ∈ Icc (0 : ℝ) 1, z.2 ∈ Icc (0 : ℝ) 1 →
      D z = moveOperator (hg z.1 hz) hh (hH z.1 hz)
        (rectangleFramedMap (hH z.1 hz) (K z.1) (B z.1) z.2))
    (hc : ContinuousOn D (Icc 0 1 ×ˢ Icc 0 1)) (i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1) {b : RectangleBorder d (hH 0 i0)}
    {b' : RectangleBorder d (hH 1 i1)} {σ : ℤ}
    (hb : IsRectangleFraming b (rectangleFramedMap (hH 0 i0) (K 0) (B 0) 1))
    (hb' : IsRectangleFraming b' (rectangleFramedMap (hH 1 i1) (K 1) (B 1) 1))
    (hσ : IsBanachTransport (fun τ => D (τ, 1)) (moveBorder (hg 0 i0) hh (hH 0 i0) b)
      (moveBorder (hg 1 i1) hh (hH 1 i1) b') σ) :
    rectangleFramedSign (hH 1 i1) (sgn (H 1) (hH 1 i1)) (K 1) (B 1) b' =
      σ * rectangleFramedSign (hH 0 i0) (sgn (H 0) (hH 0 i0)) (K 0) (B 0) b := by
  have hF : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsFredholm (D z) := fun z hz => by
    rw [hD z hz.1 hz.2]
    exact isFredholm_moveOperator _ hh _
      (isFredholm_index_rectangleFramedMap (hK _ hz.1) hφ _ hz.2).1
  obtain ⟨c₀, s₀, hc₀, hs₀, e₀⟩ :=
    exists_rectangleFramedSign_eq hφ (hK 0 i0) (sgn (H 0) (hH 0 i0)) b
  obtain ⟨c₁, s₁, hc₁, hs₁, e₁⟩ :=
    exists_rectangleFramedSign_eq hφ (hK 1 i1) (sgn (H 1) (hH 1 i1)) b'
  have hbot : ContinuousOn (fun τ => D (τ, 0)) (Icc 0 1) :=
    hc.comp (f := fun τ : ℝ => (τ, (0 : ℝ))) (by fun_prop) fun τ hτ => ⟨hτ, i0⟩
  obtain ⟨s, hsbot⟩ := (banachRealisation _ _).exists_transportSign
    (Dt := fun τ => ⇑(D (τ, 0))) (fun _ _ => banachRealisation_realises _)
    (fun τ hτ => hF (τ, 0) ⟨hτ, i0⟩) hbot (moveBorder (hg 0 i0) hh (hH 0 i0) c₀)
    (moveBorder (hg 1 i1) hh (hH 1 i1) c₁)
  have key := transportSign_square hF hc
    (by rw [hD (0, 0) i0 i0]; exact (isRectangleFraming_moveBorder _ hh _).2 hc₀)
    (by rw [hD (1, 0) i1 i0]; exact (isRectangleFraming_moveBorder _ hh _).2 hc₁)
    (by rw [hD (0, 1) i0 i1]; exact (isRectangleFraming_moveBorder _ hh _).2 hb)
    (by rw [hD (1, 1) i1 i1]; exact (isRectangleFraming_moveBorder _ hh _).2 hb')
    (transportSign_congr (fun t ht u _ => congrArg (fun T => T u) (hD (0, t) i0 ht).symm)
      (isBanachTransport_moveBorder (hg 0 i0) hh (hH 0 i0) hs₀))
    hσ hsbot
    (transportSign_congr (fun t ht u _ => congrArg (fun T => T u) (hD (1, t) i1 ht).symm)
      (isBanachTransport_moveBorder (hg 1 i1) hh (hH 1 i1) hs₁))
  have hmod := hs.moved hh hH hg
    (B := fun τ => scaledTerm ({0, H τ} : Finset ℝ) (K τ) (B τ) 0) (D := fun τ => D (τ, 0))
    (fun τ hτ => isRectanglePotential_scaledTerm (hK τ hτ) (hH τ hτ))
    (fun τ hτ => by rw [hD (τ, 0) hτ i0, rectangleFramedMap_zero (hK τ hτ)]) hbot i0 i1
    (by rw [← rectangleFramedMap_zero (hK 0 i0)]; exact hc₀)
    (by rw [← rectangleFramedMap_zero (hK 1 i1)]; exact hc₁) hsbot
  rw [e₁, hmod, e₀, ← mul_assoc, mul_comm s₁, ← key]
  ring

end FloerTheory.RectangleSigns

end
