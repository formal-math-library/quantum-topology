/-
The limit forms with colours on a face and the colourings whose integral vanishes.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.BracketTensor
import Canon.Lemmas.Manifold3.KKT.Stokes.FaceExchange

/-!
# The shape of coloured forms on a face

On a face of a collision the forms of the pairs carry two colours.  Inside a block the form of
the colours `ξ`, `ζ` is a scalar form of place and ray on equal colours plus a tensor `ρ` of
forms in the place, antisymmetric in the colours and without contraction with the bracket; between
blocks it depends on the places alone.  For a colouring of the slots an edge inside a block with
two equal colours is seen and every other edge is unseen.  So for a connected graph the integral
of the face vanishes unless the face is a pair of vertices with exactly one seen edge between
them or the whole graph with every edge seen.

## Main definitions

* `Gauge.AxelrodSinger.colouringForms`: the forms of the slots of a colouring.
* `Gauge.AxelrodSinger.HasColourShape`: the shape.
* `Gauge.AxelrodSinger.IsSeen`: an edge inside a block with one colour.

## Main results

* `Gauge.AxelrodSinger.hasSlotShape_colouringForms`
* `Gauge.AxelrodSinger.integral_colouringForms_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi Jacobi.PointClusters Jacobi.Diagram
open Manifold3.KKT

noncomputable section

namespace Gauge.AxelrodSinger

variable {κ : Type*} {m : ℕ}

/-- The forms of the slots of a colouring. -/
def colouringForms (p : Fin m × Fin 3 → Fin m × Fin 3)
    (γ : κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (c : Fin m × Fin 3 → κ) (h : Fin m × Fin 3) :
    ℝ × (Fin m → R3) → (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ :=
  γ (c h) (c (p h)) h.1 (p h).1

variable [Fintype κ] [DecidableEq κ] {ι : Type*} [DecidableEq ι] {cl : Option (Fin m) → ι}

/-- The forms of the coloured pairs have the shape of a face: inside a block the scalar form on
equal colours plus the tensor `ρ`, and between blocks forms of the places alone. -/
structure HasColourShape (f : BlockMap cl) (σ : κ → κ → κ → ℝ)
    (γ : κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (ω : Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (ρ : κ → κ → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ)
    (I : Set ℝ) (U : Set (Fin m → R3)) : Prop where
  /-- No block contains the point at infinity. -/
  finite : ∀ a, f.first (some a) ≠ none
  /-- The scalar form has the shape of a face. -/
  scalar : f.HasFaceShape ω I U
  /-- The two orders of a pair agree, the colours and the arguments exchanged. -/
  symm : ∀ t ∈ I, ∀ q ∈ f.genericSet U, ∀ ξ ζ a b, a ≠ b → ∀ x y,
    γ ζ ξ b a (t, q) x y = γ ξ ζ a b (t, q) y x
  /-- Inside a block the form is the scalar form on equal colours plus the tensor. -/
  block : ∀ t ∈ I, ∀ q ∈ f.genericSet U, ∀ ξ ζ a b, a ≠ b →
    f.first (some b) = f.first (some a) →
    γ ξ ζ a b (t, q) = (if ξ = ζ then ω a b (t, q) else 0) + ρ ξ ζ a (t, q)
  /-- An edge between blocks does not see the offsets. -/
  killed : ∀ t ∈ I, ∀ q ∈ f.genericSet U, ∀ ξ ζ a b,
    f.first (some b) ≠ f.first (some a) → ∀ u : Fin m → R3,
    (∀ d, position (f.first d) u = 0) → γ ξ ζ a b (t, q) (0, u) = 0
  /-- An edge between blocks is one function of the colours and the two places. -/
  cross : ∀ t ∈ I, ∀ ξ ζ a b a' b', f.first (some b) ≠ f.first (some a) →
    f.first (some a') = f.first (some a) → f.first (some b') = f.first (some b) →
    ∀ g : (Fin m → R3) →L[ℝ] Fin m → R3,
      (∀ w, position (f.first (some a)) (g w) = position (f.first (some a)) w ∧
        position (f.first (some b)) (g w) = position (f.first (some b)) w) →
      ∀ q ∈ f.genericSet U, g q ∈ f.genericSet U → ∀ x y,
        γ ξ ζ a' b' (t, g q) (x.1, g x.2) (y.1, g y.2) = γ ξ ζ a b (t, q) x y
  /-- The tensor is antisymmetric in the colours. -/
  rho_antisymm : ∀ t ∈ I, ∀ q ∈ f.genericSet U, ∀ ξ ζ a, ρ ζ ξ a (t, q) = -ρ ξ ζ a (t, q)
  /-- The tensor does not see the offsets. -/
  rho_killed : ∀ t ∈ I, ∀ q ∈ f.genericSet U, ∀ ξ ζ a (u : Fin m → R3),
    (∀ d, position (f.first d) u = 0) → ρ ξ ζ a (t, q) (0, u) = 0
  /-- The tensor is a function of the place. -/
  rho_map : ∀ t ∈ I, ∀ ξ ζ a, ∀ g : (Fin m → R3) →L[ℝ] Fin m → R3,
    (∀ w, position (f.first (some a)) (g w) = position (f.first (some a)) w) →
    ∀ q ∈ f.genericSet U, g q ∈ f.genericSet U → ∀ x y,
      ρ ξ ζ a (t, g q) (x.1, g x.2) (y.1, g y.2) = ρ ξ ζ a (t, q) x y
  /-- The contraction of the tensor with the bracket vanishes. -/
  bracket : ∀ t ∈ I, ∀ q ∈ f.genericSet U, ∀ i a x y,
    ∑ c, ∑ d, σ i c d * ρ c d a (t, q) x y = 0

/-- The edge of the slot `h` is inside a block and has one colour at both ends. -/
def IsSeen (f : BlockMap cl) (p : Fin m × Fin 3 → Fin m × Fin 3) (c : Fin m × Fin 3 → κ)
    (h : Fin m × Fin 3) : Prop :=
  f.first (some (p h).1) = f.first (some h.1) ∧ c h = c (p h)

variable {f : BlockMap cl} {σ : κ → κ → κ → ℝ}
  {γ : κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {ω : Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {ρ : κ → κ → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} (hγ : HasColourShape f σ γ ω ρ I U) {t : ℝ} (ht : t ∈ I)

include hγ ht

/-- The tensor vanishes on equal colours. -/
theorem HasColourShape.rho_self {q : Fin m → R3} (hq : q ∈ f.genericSet U) (ξ : κ) (a : Fin m) :
    ρ ξ ξ a (t, q) = 0 := by
  have h := hγ.rho_antisymm t ht q hq ξ ξ a
  refine ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => ?_
  have h2 : ρ ξ ξ a (t, q) x y = -(ρ ξ ξ a (t, q) x y) :=
    congrArg (fun β : (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ => β x y) h
  exact eq_zero_of_neg_eq h2.symm

variable {p : Fin m × Fin 3 → Fin m × Fin 3} (c : Fin m × Fin 3 → κ)

/-- The form of a seen edge is the scalar form. -/
theorem colouringForms_of_seen (hloop : ∀ h, (p h).1 ≠ h.1) {q : Fin m → R3}
    (hq : q ∈ f.genericSet U) {h : Fin m × Fin 3} (hs : IsSeen f p c h) :
    colouringForms p γ c h (t, q) = ω h.1 (p h).1 (t, q) := by
  rw [colouringForms, ← hs.2, hγ.block t ht q hq _ _ _ _ (hloop h).symm hs.1, if_pos rfl,
    hγ.rho_self ht hq]
  exact ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => by simp

/-- The form of an edge inside a block with two colours is the tensor. -/
theorem colouringForms_of_ne (hloop : ∀ h, (p h).1 ≠ h.1) {q : Fin m → R3}
    (hq : q ∈ f.genericSet U) {h : Fin m × Fin 3}
    (hb : f.first (some (p h).1) = f.first (some h.1)) (hne : c h ≠ c (p h)) :
    colouringForms p γ c h (t, q) = ρ (c h) (c (p h)) h.1 (t, q) := by
  rw [colouringForms, hγ.block t ht q hq _ _ _ _ (hloop h).symm hb, if_neg hne]
  exact ContinuousLinearMap.ext fun x => ContinuousLinearMap.ext fun y => by simp

/-- **The forms of a colouring have the shape of a face, seen where one colour is inside a
block.** -/
theorem hasSlotShape_colouringForms (hp : Function.Involutive p) (hloop : ∀ h, (p h).1 ≠ h.1) :
    f.HasSlotShape p (IsSeen f p c) (colouringForms p γ c) t U where
  finite := hγ.finite
  seen_pair h hs := ⟨by rw [hp h]; exact hs.1.symm, by rw [hp h]; exact hs.2.symm⟩
  seen_block _ hs := hs.1
  symm q hq h x y := by
    simp only [colouringForms, hp h]
    exact hγ.symm t ht q hq _ _ h.1 (p h).1 (hloop h).symm x y
  killed q hq h u hu hs := by
    by_cases hb : f.first (some (p h).1) = f.first (some h.1)
    · by_cases hc : c h = c (p h)
      · rw [colouringForms_of_seen hγ ht c hloop hq ⟨hb, hc⟩]
        refine hγ.scalar.killed t ht q hq _ _ (hloop h).symm _ ?_
        unfold BlockMap.Invisible
        rw [if_neg (not_or.2 ⟨hγ.finite _, hγ.finite _⟩)]
        exact ⟨rfl, hu _, hu _, fun _ => hs ⟨hb, hc⟩⟩
      · rw [colouringForms_of_ne hγ ht c hloop hq hb hc]
        exact hγ.rho_killed t ht q hq _ _ _ u hu
    · exact hγ.killed t ht q hq _ _ _ _ hb u hu
  ray h h' hs hs' hb g s hs0 hg q hq hgq x y := by
    rw [colouringForms_of_seen hγ ht c hloop hgq hs', colouringForms_of_seen hγ ht c hloop hq hs]
    exact hγ.scalar.inner t ht h.1 (p h).1 h'.1 (p h').1 (hloop h).symm (hloop h').symm hs.1 hb
      (hs'.1.trans hb) (hγ.finite _) g s hs0 hg q hq hgq x y
  place h hs g hg q hq hgq x y := by
    by_cases hb : f.first (some (p h).1) = f.first (some h.1)
    · rw [colouringForms_of_ne hγ ht c hloop hgq hb fun e => hs ⟨hb, e⟩,
        colouringForms_of_ne hγ ht c hloop hq hb fun e => hs ⟨hb, e⟩]
      exact hγ.rho_map t ht _ _ _ g (fun w => (hg w).1) q hq hgq x y
    · exact hγ.cross t ht _ _ h.1 (p h).1 h.1 (p h).1 hb rfl rfl g hg q hq hgq x y

omit hγ ht p c [DecidableEq ι] in
/-- In a connected graph a block that no edge leaves is the whole graph. -/
theorem first_eq_of_closed_block {D : Diagram (Fin m) Empty} (hconn : D.Connected) {v : Fin m}
    (hv : f.first (some v) = some v)
    (h : ∀ s : Fin m × Fin 3, f.first (some s.1) = some v →
      f.first (some (D.slotPair s).1) = some v) (u : Fin m) :
    f.first (some u) = some v := by
  have hlink : ∀ a, D.Linked (Sum.inl v) a →
      ∃ u', a = Sum.inl u' ∧ f.first (some u') = some v := by
    intro a ha
    induction ha with
    | refl => exact ⟨v, rfl, hv⟩
    | tail _ hbc ih =>
      obtain ⟨s | e, h1, h2⟩ := hbc
      swap
      · exact e.elim
      obtain ⟨u', hu', hu''⟩ := ih
      rw [Vacuum.pair_inl] at h2
      simp only [vertexOf] at h1 h2
      rw [hu', Sum.inl.injEq] at h1
      exact ⟨_, h2.symm, h s (h1 ▸ hu'')⟩
  obtain ⟨u', hu', hu''⟩ := hlink (Sum.inl u) (hconn.2 _ _)
  exact (Sum.inl.inj hu') ▸ hu''

omit hγ ht p c in
/-- **The colourings without a face.**  The integral of a face vanishes unless the face is a pair
of vertices with exactly one seen edge between them, or the block of all vertices with one colour
on every edge. -/
theorem integral_colouringForms_eq_zero {D : Diagram (Fin m) Empty} (hD : D.IsLoopFree)
    (hconn : D.Connected) {T : Finset (Fin m × Fin 3)} (hp : Function.Involutive D.slotPair)
    (hT : ∀ h, h ∈ T ↔ D.slotPair h ∉ T) (hγ : HasColourShape f σ γ ω ρ I U) (ht : t ∈ I)
    {W : (Fin m → R3) → ℝ} (hWU : tsupport W ⊆ U) (hf : f.Nontrivial)
    {c : Fin m × Fin 3 → κ}
    (hpair : ∀ v w, f.IsPairFace v w → ¬∃! i, IsSeen f D.slotPair c (v, i))
    (hfull : ¬(f.IsFullFace ∧ ∀ h, c h = c (D.slotPair h)))
    (hi : Integrable (f.faceDensity hp hT W (colouringForms D.slotPair γ c) t)) :
    ∫ q, f.faceDensity hp hT W (colouringForms D.slotPair γ c) t q = 0 := by
  classical
  have hloop := (Vacuum.isLoopFree_iff D).1 hD
  have hfin := hγ.finite
  have hδ := hasSlotShape_colouringForms hγ ht c hp hloop
  have hzero : (∀ q ∈ f.genericSet U, ∀ ℓ,
      fluxDensity hp hT (colouringForms D.slotPair γ c) (t, q) ℓ = 0) →
      ∫ q, f.faceDensity hp hT W (colouringForms D.slotPair γ c) t q = 0 := fun h =>
    integral_eq_zero_of_ae (f.faceDensity_ae_eq_zero hp hT hWU h)
  by_cases htwo : ∃ a b, f.first a ≠ a ∧ f.first b ≠ b ∧ f.first a ≠ f.first b
  · obtain ⟨a, b, ha, hb, hab⟩ := htwo
    exact hzero fun q hq ℓ => f.slotFlux_eq_zero_of_two_blocks hp hT hδ hq ha hb hab ℓ
  push Not at htwo
  obtain ⟨a₀, ha₀⟩ := hf
  obtain ⟨v, hv⟩ : ∃ v, f.first a₀ = some v := Option.ne_none_iff_exists'.1 fun e => by
    rcases a₀ with _ | u
    · exact ha₀ e
    · exact hfin u e
  have hvfix : f.first (some v) = some v := by rw [← hv, f.idem]
  have hmoved : ∀ u, f.first (some u) ≠ some u → f.first (some u) = some v := fun u hu =>
    (htwo _ _ hu ha₀).trans hv
  obtain ⟨w, hwv, hw⟩ : ∃ w, w ≠ v ∧ f.first (some w) = some v := by
    rcases a₀ with _ | u
    · exact absurd (f.first_none) ha₀
    · exact ⟨u, fun e => ha₀ (e ▸ hvfix), hv⟩
  -- a vertex with exactly one unseen slot
  by_cases hone : ∃ u i₀, f.first (some u) = some v ∧ ¬IsSeen f D.slotPair c (u, i₀) ∧
      ∀ k, k ≠ i₀ → IsSeen f D.slotPair c (u, k)
  · obtain ⟨u, i₀, -, h0, hk⟩ := hone
    exact f.integral_eq_zero_of_one_unseen hp hT hδ h0 hk (fun k => hloop (u, k)) hWU hi
  push Not at hone
  by_cases hall : ∀ u, f.first (some u) = some v → ∀ i, IsSeen f D.slotPair c (u, i)
  · -- everything is seen: the block is the whole graph
    have hS : ∀ u, f.first (some u) = some v := first_eq_of_closed_block hconn hvfix fun s hs =>
      ((hall s.1 hs s.2).1).trans hs
    exact absurd ⟨⟨v, hS⟩, fun h => (hall h.1 (hS _) h.2).2⟩ hfull
  push Not at hall
  obtain ⟨u, hu, i, hui⟩ := hall
  obtain ⟨j, hji, huj⟩ := hone u i hu hui
  obtain ⟨k, hk3⟩ := (by decide : ∀ i j : Fin 3, i ≠ j → ∃ k, ∀ l, l = i ∨ l = j ∨ l = k) i j
    (Ne.symm hji)
  have hkind : ∀ l, IsSeen f D.slotPair c (u, l) → l = k := fun l hl => by
    rcases hk3 l with rfl | rfl | rfl
    · exact absurd hl hui
    · exact absurd hl huj
    · rfl
  -- a vertex without seen edge
  by_cases hk : IsSeen f D.slotPair c (u, k)
  swap
  · obtain ⟨u', hu'v, hu'⟩ : ∃ u', u' ≠ u ∧ f.first (some u') = some v := by
      rcases eq_or_ne v u with e | e
      · exact ⟨w, e ▸ hwv, hw⟩
      · exact ⟨v, e, hvfix⟩
    exact hzero fun q hq ℓ => f.slotFlux_eq_zero_of_unseen hp hT hδ hq hu'v (hu'.trans hu.symm)
      (fun l hl => hk (hkind l hl ▸ hl)) ℓ
  set n := (D.slotPair (u, k)).1 with hn
  have hnS : f.first (some n) = some v := hk.1.trans hu
  -- a third member
  by_cases hz : ∃ z, z ≠ u ∧ z ≠ n ∧ f.first (some z) = some v
  · obtain ⟨z, hzu, hzn, hzS⟩ := hz
    exact hzero fun q hq ℓ => f.slotFlux_eq_zero_of_neighbour hp hT hδ hq (hnS.trans hu.symm)
      (hzS.trans hu.symm) (hloop (u, k)) hzu hzn (fun l hl => by rw [hkind l hl]) ℓ
  -- a pair with one seen edge
  push Not at hz
  have hnu : n ≠ u := hloop (u, k)
  have hvw : (u = v ∧ n = w) ∨ (u = w ∧ n = v) := by
    rcases eq_or_ne u v with e | e
    · refine Or.inl ⟨e, ?_⟩
      by_contra hne
      exact hz w (fun e' => hwv (e'.trans e)) (Ne.symm hne) hw
    · have hnv : n = v := by
        by_contra hne
        exact hz v (Ne.symm e) (Ne.symm hne) hvfix
      refine Or.inr ⟨?_, hnv⟩
      by_contra hne
      exact hz w (Ne.symm hne) (fun e' => hwv (e'.trans hnv)) hw
  have hpf : f.IsPairFace v w := by
    refine ⟨hwv.symm, hw, fun a ha => ?_⟩
    rcases a with _ | z
    · exact absurd f.first_none ha
    · have hzv : z ≠ v := fun e => ha (e ▸ hvfix)
      refine congrArg some (by_contra fun hne => ?_)
      rcases hvw with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact hz z (e1 ▸ hzv) (e2 ▸ hne) (hmoved z ha)
      · exact hz z (e1 ▸ hne) (e2 ▸ hzv) (hmoved z ha)
  refine absurd ?_ (hpair v w hpf)
  rcases hvw with ⟨e1, -⟩ | ⟨e1, e2⟩
  · subst e1
    exact ⟨k, hk, hkind⟩
  · subst e1
    refine ⟨(D.slotPair (u, k)).2, ?_, fun l hl => ?_⟩
    · have := hδ.seen_pair _ hk
      rwa [show D.slotPair (u, k) = (v, (D.slotPair (u, k)).2) from Prod.ext e2 rfl] at this
    · have h1 := hδ.seen_pair _ hl
      have h2 : (D.slotPair (v, l)).1 = u := by
        by_contra hne
        exact hz _ hne (fun e' => hloop (v, l) (e'.trans e2)) (hl.1.trans hvfix)
      have h3 : D.slotPair (v, l) = (u, k) := Prod.ext h2 (by
        rw [show D.slotPair (v, l) = (u, (D.slotPair (v, l)).2) from Prod.ext h2 rfl] at h1
        exact hkind _ h1)
      rw [← h3, hp]

end Gauge.AxelrodSinger

end
