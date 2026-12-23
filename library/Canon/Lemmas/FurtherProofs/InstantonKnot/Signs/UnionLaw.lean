/-
The signs of operators over the unions of two manifolds with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Recutting
import Mathlib.Order.Filter.Germ.Basic

/-!
# Signs over unions

Some ends of two manifolds are joined in longer and longer necks.  Operators over the unions are
glued from operators over the two manifolds whose limits on the joined ends agree.  Let the signs of
all these operators be coherent: if one limit changes, they multiply with given signs over the
cylinders.  Then the signs over the unions are the products of the signs over the two manifolds, up
to one sign for each union and a sign which depends on the limits in a known way.

For a limit on a joined end one cuts the neck at an early place.  The cylinder between the two
places belongs to the end of the first manifold and, moved in time, to the end of the second one.

## Main definitions

* `FurtherProofs.InstantonKnot.HasCoherentSigns`: signs for all limits.
* `FurtherProofs.InstantonKnot.AreUnions`: the places where unions and their halves are cut.
* `FurtherProofs.InstantonKnot.AreJoinedLimits`: limits on the ends of unions and their halves.

## Main result

* `FurtherProofs.InstantonKnot.AreUnions.exists_multipliesAlong`: **the union law of signs**.
-/

open Filter Topology Function

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {ι ν : Type*} {l : Filter ι} {m : Filter ν} {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] {E₁ F₁ E₂ F₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

section Steps

variable {E₀ F₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup F₀]
  [NormedSpace ℝ F₀] {X : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)}

/-- An end of the first half, which is cut by `P₁`, and an end of the second half, which is cut by
`P₂`, are the sides of a neck, which is cut by `X i`.  So one may also cut the neck at the early
place `b` of `P₁`: then `D b i` cuts the second part into the second half and the cylinder between
the two places.  At the early place sections are changed as over the first half, and only there. -/
def AreJoined (l : Filter ι) (m : Filter ν) (X : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂))
    (P₁ : ν → Pieces E₁ F₁ (E₁ × E₀) (F₁ × F₀)) (P₂ : ν → Pieces E₂ F₂ (E₂ × E₀) (F₂ × F₀))
    (D : ν → ι → Pieces E₂ F₂ (E₂ × E₀) (F₂ × F₀)) : Prop :=
  ∃ c, ∀ᶠ b in m, ∀ᶠ i in l, ∃ C : Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂), C.IsBoundedBy c ∧
    Pieces.IsRecut (X i) (P₁ b) C (D b i).swap ∧ ∀ v,
      ((D b i).cut (C.mixing v)).2 = (P₁ b).mixing (v.1, ((D b i).cut v.2).2) ∧
        ∀ b', ((P₂ b').cut ((D b i).cut (C.mixing v)).1).2 = 0

variable {ρ ρ' : ι → ℤ} {𝒟 𝒟' : ∀ i, Set (E i →L[ℝ] F i)} {σ σ' : ∀ i, BorderFunction (E i) (F i)}
  {𝒟₁ 𝒟₁' : Set (E₁ →L[ℝ] F₁)} {σ₁ σ₁' : BorderFunction E₁ F₁} {𝒟₂ 𝒟₂' : Set (E₂ →L[ℝ] F₂)}
  {σ₂ σ₂' : BorderFunction E₂ F₂} {𝒟₀ 𝒟₀' : Set (E₀ →L[ℝ] F₀)} {σ₀ σ₀' : BorderFunction E₀ F₀}
  {χ χ' : ι → ℤ} {χ₀ χ₁ χ₁' χ₂ χ₂' : ℤ} [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)]
  [CompleteSpace E₁] [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] [CompleteSpace E₀]
  [CompleteSpace F₀] [l.NeBot] [m.NeBot]

omit [CompleteSpace F₁] in
/-- **A limit of the second half changes** at an end which is not joined. -/
private theorem eventually_mul_eq_one {P : ν → Pieces E₂ F₂ (E₂ × E₀) (F₂ × F₀)}
    {Q : ∀ i, ν → Pieces (E i) (F i) (E i × E₀) (F i × F₀)} {c : ℝ}
    (hQ : ∀ i, ∀ᶠ b in m, (Q i b).IsBoundedBy c)
    (h : ∀ i b, Pieces.IsTwoCuts (Q i b) (X i) (X i) (P b)) {T : E₂ →L[ℝ] F₂} (hT : T ∈ 𝒟₂) {b : ν}
    {W : E₀ →L[ℝ] F₀} (hT' : T + (P b).attach W ∈ 𝒟₂')
    (hρ : MultipliesAlong l X ρ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (hρ' : MultipliesAlong l X ρ' 𝒟' σ' 𝒟₁ σ₁ 𝒟₂' σ₂')
    (hM : ∀ i,
      MultipliesAlong m (Q i) (fun _ => χ i) (fun _ => 𝒟' i) (fun _ => σ' i) (𝒟 i) (σ i) 𝒟₀ σ₀)
    (hM' : ∀ i, MultipliesAlong m (Q i) (fun _ => χ' i) (fun _ => 𝒟' i) (fun _ => σ' i) (𝒟' i)
      (σ' i) 𝒟₀' σ₀')
    (hR : MultipliesAlong m P (fun _ => χ₂) (fun _ => 𝒟₂') (fun _ => σ₂') 𝒟₂ σ₂ 𝒟₀ σ₀)
    (hR' : MultipliesAlong m P (fun _ => χ₂') (fun _ => 𝒟₂') (fun _ => σ₂') 𝒟₂' σ₂' 𝒟₀' σ₀') :
    ∀ᶠ i in l, χ i * ρ i * χ₂ * (χ' i * ρ' i * χ₂') = 1 := by
  obtain ⟨_, _, S, hS, -⟩ := hR.second.exists_isInvertible
  obtain ⟨_, _, S', hS', -⟩ := hR'.second.exists_isInvertible
  obtain ⟨c₁, h₁⟩ := hρ.isExhausting.exists_isBoundedBy
  obtain ⟨c₂, h₂⟩ := hR.isExhausting.exists_isBoundedBy
  have h3 : IsRecutting l m Q X (fun _ b => P b)
      ((T + (P b).attach W).prodMap (corner S') - T.prodMap (corner S)) := by
    have h4 : (T + (P b).attach W).prodMap (corner S') - T.prodMap (corner S) =
        ((P b).attach W).prodMap (corner S' - corner S) :=
      ContinuousLinearMap.ext fun _ => Prod.ext (add_sub_cancel_left _ _) rfl
    rw [h4]
    refine isRecutting_prodMap (c := max c (max c₁ c₂)) ?_ fun ε hε => .of_forall fun i v => ?_
    · filter_upwards [h₁] with i hi
      filter_upwards [hQ i, h₂] with b hb hb'
      refine ⟨hb.mono (le_max_left _ _), hb'.mono ((le_max_right _ _).trans (le_max_right _ _)),
        X i, hi.mono ((le_max_left _ _).trans (le_max_right _ _)), (h i b).isRecut, fun v => ?_⟩
      rw [(h i b).cut_mixing]
      exact ⟨rfl, map_zero _⟩
    · rw [Pieces.attach_apply, (h i b).cut_mixing, map_zero, Prod.mk_zero_zero, map_zero, norm_zero]
      positivity
  exact (h3.eventually_mul_eq_one hT hS hT' hS' (.of_forall hM) hρ (.of_forall fun _ => hR)
    (.of_forall hM') hρ' (.of_forall fun _ => hR')).mono fun i hi => hi.exists.choose_spec

omit [l.NeBot] [m.NeBot] [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)] [CompleteSpace E₁]
  [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] [CompleteSpace E₀] [CompleteSpace F₀] in
/-- The places of the cuts may be listed in another way. -/
private theorem MultipliesAlong.comp {P : ν → Pieces E₂ F₂ (E₂ × E₀) (F₂ × F₀)}
    (h : MultipliesAlong m P (fun _ => χ₀) (fun _ => 𝒟₂) (fun _ => σ₂) 𝒟₂' σ₂' 𝒟₀ σ₀) {r : ι → ν}
    (hr : Tendsto r l m) : MultipliesAlong l (fun i => P (r i)) (fun _ => χ₀) (fun _ => 𝒟₂)
      (fun _ => σ₂) 𝒟₂' σ₂' 𝒟₀ σ₀ where
  __ := h
  isExhausting := ⟨h.isExhausting.exists_isBoundedBy.imp fun _ hc => hr.eventually hc,
    fun w => (h.isExhausting.tendsto_glueF w).comp hr,
    fun φ => (h.isExhausting.tendsto_comp φ).comp hr⟩
  whole i := h.whole (r i)
  exists_isSplit h₁ h₂ hε := hr.eventually (h.exists_isSplit h₁ h₂ hε)
  orients i := h.orients (r i)
  exists_eq _ _ _ _ _ _ h₁ h₂ i₁ i₂ :=
    (h.exists_eq h₁ h₂ i₁ i₂).imp fun _ hε => ⟨hε.1, hr.eventually hε.2⟩

/-- **A limit changes** at an end which is joined. -/
private theorem eventually_mul_eq_one_of_areJoined {P₁ : ν → Pieces E₁ F₁ (E₁ × E₀) (F₁ × F₀)}
    {P₂ : ν → Pieces E₂ F₂ (E₂ × E₀) (F₂ × F₀)} {r : ι → ν} {a : ν → E₀ ≃ₗᵢ[ℝ] E₀}
    {a' : ν → F₀ ≃ₗᵢ[ℝ] F₀} (hr : Tendsto r l m)
    (h : AreJoined l m X P₁ P₂ fun b i =>
      (P₂ (r i)).carry ((a b).trans (a b)) ((a' b).trans (a' b)))
    (ha : ∀ b, ∀ T ∈ 𝒟₀, ((a' b).symm : F₀ →L[ℝ] F₀) ∘L T ∘L (a b : E₀ →L[ℝ] E₀) ∈ 𝒟₀)
    (ha' : ∀ b, ∀ T ∈ 𝒟₀', ((a' b).symm : F₀ →L[ℝ] F₀) ∘L T ∘L (a b : E₀ →L[ℝ] E₀) ∈ 𝒟₀')
    {V V' : E₀ →L[ℝ] F₀} (hV : V ∈ 𝒟₀) (hV' : V' ∈ 𝒟₀') (hVV' : AgreeNear m P₁ V V')
    {T : E₂ →L[ℝ] F₂} (hT : T ∈ 𝒟₂') {b : ν} {W : E₀ →L[ℝ] F₀} (hT' : T + (P₂ b).attach W ∈ 𝒟₂)
    (hρ : MultipliesAlong l X ρ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂) (hρ' : MultipliesAlong l X ρ' 𝒟 σ 𝒟₁' σ₁' 𝒟₂' σ₂')
    (hL : MultipliesAlong m P₁ (fun _ => χ₁) (fun _ => 𝒟₁') (fun _ => σ₁') 𝒟₁ σ₁ 𝒟₀ σ₀)
    (hL' : MultipliesAlong m P₁ (fun _ => χ₁') (fun _ => 𝒟₁) (fun _ => σ₁) 𝒟₁ σ₁ 𝒟₀' σ₀')
    (hR : MultipliesAlong m P₂ (fun _ => χ₂) (fun _ => 𝒟₂) (fun _ => σ₂) 𝒟₂' σ₂' 𝒟₀ σ₀)
    (hR' : MultipliesAlong m P₂ (fun _ => χ₂') (fun _ => 𝒟₂) (fun _ => σ₂) 𝒟₂ σ₂ 𝒟₀' σ₀')
    {e₀ e₀' e₂ e₂' : ZMod 2} (h₀ : HasParity 𝒟₀ e₀) (h₀' : HasParity 𝒟₀' e₀') (h₂ : HasParity 𝒟₂ e₂)
    (h₂' : HasParity 𝒟₂' e₂') : ∀ᶠ i in l, ρ' i * χ₁ * ((-1) ^ (e₂' * e₀).val * χ₂) *
      (ρ i * χ₁' * ((-1) ^ (e₂ * e₀').val * χ₂')) = 1 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c₁, hc₁⟩ := hρ.isExhausting.exists_isBoundedBy
  obtain ⟨c₂, hc₂⟩ := hR.isExhausting.exists_isBoundedBy
  have h3 : IsRecutting m l (fun _ i => X i) P₁
      (fun b i => ((P₂ (r i)).carry ((a b).trans (a b)) ((a' b).trans (a' b))).swap)
        (V'.prodMap (T + (P₂ b).attach W) - V.prodMap T) := by
    have h4 : V'.prodMap (T + (P₂ b).attach W) - V.prodMap T =
        (V' - V).prodMap ((P₂ b).attach W) :=
      ContinuousLinearMap.ext fun _ => Prod.ext rfl (add_sub_cancel_left _ _)
    rw [h4]
    refine isRecutting_prodMap (c := max c (max c₁ c₂)) ?_ fun ε hε => ?_
    · filter_upwards [hc] with b' hb'
      filter_upwards [hb', hc₁, hr.eventually hc₂] with i ⟨C, hC, hC', hv⟩ hi hi'
      refine ⟨hi.mono ((le_max_left _ _).trans (le_max_right _ _)),
        (hi'.carry.mono ((le_max_right _ _).trans (le_max_right _ _))).swap, C,
          hC.mono (le_max_left _ _), hC', fun v => ⟨(hv v).1, ?_⟩⟩
      exact (congrArg (fun w => (P₂ b).glueF (0, W w)) ((hv v).2 b)).trans (by
        rw [map_zero, Prod.mk_zero_zero, map_zero])
    · exact (hVV' ε hε).mono fun b hb v => (norm_sub_rev _ _).trans_le (hb v)
  have h5 := h3.eventually_mul_eq_one hV hT hV' hT' (.of_forall fun _ => hρ') hL
    (.of_forall fun b => ((hR.comp hr).carry (a b) (a' b) (ha b)).swap h₂' h₀)
    (.of_forall fun _ => hρ) hL'
    (.of_forall fun b => ((hR'.comp hr).carry (a b) (a' b) (ha' b)).swap h₂ h₀')
  exact h5.exists.choose_spec

end Steps

section Ends

variable {κ : Type*} [DecidableEq κ] {𝓛 : κ → Type*} {E₀ F₀ : κ → Type*}
  [∀ k, NormedAddCommGroup (E₀ k)] [∀ k, NormedSpace ℝ (E₀ k)] [∀ k, NormedAddCommGroup (F₀ k)]
  [∀ k, NormedSpace ℝ (F₀ k)]

/-- The signs `σ x` of operators with the limits `x` over a manifold, whose ends `k` are cut by
`P k`, are **coherent** with the signs `σ₀ k s t` over the cylinders: if the limit `x k` changes to
`t`, the signs multiply up to `χ x k t`. -/
structure HasCoherentSigns (m : Filter ν) (P : ∀ k, ν → Pieces E₁ F₁ (E₁ × E₀ k) (F₁ × F₀ k))
    (𝒟 : (∀ k, 𝓛 k) → Set (E₁ →L[ℝ] F₁)) (σ : (∀ k, 𝓛 k) → BorderFunction E₁ F₁)
    (𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k))
    (σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k))
    (χ : (∀ k, 𝓛 k) → ∀ k, 𝓛 k → ℤ) : Prop where
  orients x : Orients (𝒟 x) (σ x)
  multipliesAlong x k t : MultipliesAlong m (P k) (fun _ => χ x k t) (fun _ => 𝒟 (update x k t))
    (fun _ => σ (update x k t)) (𝒟 x) (σ x) (𝒟₀ k (x k) t) (σ₀ k (x k) t)
  self_eq_one x k : χ x k (x k) = 1
  exists_attach_mem x k t : ∃ T ∈ 𝒟 x, ∃ b W, T + (P k b).attach W ∈ 𝒟 (update x k t)
  exists_agreeNear k s t : ∃ V ∈ 𝒟₀ k s t, ∃ V' ∈ 𝒟₀ k s s, AgreeNear m (P k) V V'

/-- The parities of the operators over the cylinders. -/
theorem HasCoherentSigns.hasParity [m.NeBot] [CompleteSpace E₁] [CompleteSpace F₁]
    [∀ k, CompleteSpace (E₀ k)] [∀ k, CompleteSpace (F₀ k)]
    {P : ∀ k, ν → Pieces E₁ F₁ (E₁ × E₀ k) (F₁ × F₀ k)} {𝒟 : (∀ k, 𝓛 k) → Set (E₁ →L[ℝ] F₁)}
    {σ : (∀ k, 𝓛 k) → BorderFunction E₁ F₁} {𝒟₀ : ∀ k, 𝓛 k → 𝓛 k → Set (E₀ k →L[ℝ] F₀ k)}
    {σ₀ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (E₀ k) (F₀ k)} {χ : (∀ k, 𝓛 k) → ∀ k, 𝓛 k → ℤ}
    (h : HasCoherentSigns m P 𝒟 σ 𝒟₀ σ₀ χ) {p : (∀ k, 𝓛 k) → ZMod 2}
    (hp : ∀ x, HasParity (𝒟 x) (p x)) (x : ∀ k, 𝓛 k) (k : κ) (t : 𝓛 k) :
    HasParity (𝒟₀ k (x k) t) (p (update x k t) + p x) := by
  have h1 := h.multipliesAlong x k t
  obtain ⟨i⟩ : Nonempty ν := m.nonempty_of_neBot
  obtain ⟨e, he⟩ := h1.second.exists_hasParity
  have h2 : IsGlueing m (P k) (𝒟 (update x k t)) (𝒟 x) (𝒟₀ k (x k) t) :=
    ⟨h1.isExhausting, h1.whole i, h1.first, h1.second, h1.exists_isSplit⟩
  rwa [(hp _).unique (h2.hasParity (hp x) he) h2.whole, add_right_comm, CharTwo.add_self_eq_zero,
    zero_add]

end Ends

variable {𝒮 : Type*} {E₀ F₀ : 𝒮 → Type*} [∀ N, NormedAddCommGroup (E₀ N)]
  [∀ N, NormedSpace ℝ (E₀ N)] [∀ N, NormedAddCommGroup (F₀ N)] [∀ N, NormedSpace ℝ (F₀ N)]
  {𝓛 : 𝒮 → Type*} {η κ κ' : Type*} [DecidableEq η] [DecidableEq κ] [DecidableEq κ'] {K : η → 𝒮}
  {N : κ → 𝒮} {N' : κ' → 𝒮}

/-- The limits `x` and `y` at the ends of two manifolds agree on the ends `.inl k`.  On the other
ends they are the limits `w`. -/
structure AreJoinedLimits (x : ∀ k, 𝓛 (Sum.elim K N k)) (y : ∀ k, 𝓛 (Sum.elim K N' k))
    (w : ∀ k, 𝓛 (Sum.elim N N' k)) : Prop where
  joined k : y (.inl k) = x (.inl k)
  left k : w (.inl k) = x (.inr k)
  right k : w (.inr k) = y (.inr k)

variable (K N) in
/-- Limits at ends of two kinds. -/
private def both (z : ∀ k, 𝓛 (K k)) (z' : ∀ k, 𝓛 (N k)) : ∀ k, 𝓛 (Sum.elim K N k) := Sum.rec z z'

omit [DecidableEq η] [DecidableEq κ] in
private theorem both_inl (z : ∀ k, 𝓛 (K k)) (z' : ∀ k, 𝓛 (N k)) (k : η) :
    both K N z z' (.inl k) = z k := rfl

omit [DecidableEq η] [DecidableEq κ] in
private theorem both_inr (z : ∀ k, 𝓛 (K k)) (z' : ∀ k, 𝓛 (N k)) (k : κ) :
    both K N z z' (.inr k) = z' k := rfl

private theorem update_inl (z : ∀ k, 𝓛 (K k)) (z' : ∀ k, 𝓛 (N k)) (k : η) (t : 𝓛 (K k)) :
    update (both K N z z') (.inl k) t = both K N (update z k t) z' :=
  (Sum.rec_update_left (γ := fun k => 𝓛 (Sum.elim K N k)) z z' k t).symm

private theorem update_inr (z : ∀ k, 𝓛 (K k)) (z' : ∀ k, 𝓛 (N k)) (k : κ) (t : 𝓛 (N k)) :
    update (both K N z z') (.inr k) t = both K N z (update z' k t) :=
  (Sum.rec_update_right (γ := fun k => 𝓛 (Sum.elim K N k)) z z' k t).symm

/-- The manifolds with the halves `X i` are unions of two manifolds, whose ends `.inl k` are joined.
-/
structure AreUnions (l : Filter ι) (m : Filter ν) (X : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂))
    (P₁ : ∀ k, ν → Pieces E₁ F₁ (E₁ × E₀ (Sum.elim K N k)) (F₁ × F₀ (Sum.elim K N k)))
    (P₂ : ∀ k, ν → Pieces E₂ F₂ (E₂ × E₀ (Sum.elim K N' k)) (F₂ × F₀ (Sum.elim K N' k)))
    (P : ∀ i k, ν → Pieces (E i) (F i) (E i × E₀ (Sum.elim N N' k)) (F i × F₀ (Sum.elim N N' k)))
    (r : ι → ν) (a : ∀ k, ν → E₀ (K k) ≃ₗᵢ[ℝ] E₀ (K k)) (a' : ∀ k, ν → F₀ (K k) ≃ₗᵢ[ℝ] F₀ (K k)) :
    Prop where
  tendsto : Tendsto r l m
  exists_isBoundedBy : ∃ c, ∀ i k, ∀ᶠ b in m, (P i k b).IsBoundedBy c
  isTwoCuts_left i (k : κ) b :
    Pieces.IsTwoCuts (P i (.inl k) b) (X i).swap (X i).swap (P₁ (.inr k) b)
  isTwoCuts_right i (k : κ') b : Pieces.IsTwoCuts (P i (.inr k) b) (X i) (X i) (P₂ (.inr k) b)
  areJoined (k : η) : AreJoined l m X (P₁ (.inl k)) (P₂ (.inl k)) fun b i =>
    (P₂ (.inl k) (r i)).carry ((a k b).trans (a k b)) ((a' k b).trans (a' k b))

variable {X : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)}
  {P₁ : ∀ k, ν → Pieces E₁ F₁ (E₁ × E₀ (Sum.elim K N k)) (F₁ × F₀ (Sum.elim K N k))}
  {P₂ : ∀ k, ν → Pieces E₂ F₂ (E₂ × E₀ (Sum.elim K N' k)) (F₂ × F₀ (Sum.elim K N' k))}
  {P : ∀ i k, ν → Pieces (E i) (F i) (E i × E₀ (Sum.elim N N' k)) (F i × F₀ (Sum.elim N N' k))}
  {r : ι → ν} {a : ∀ k, ν → E₀ (K k) ≃ₗᵢ[ℝ] E₀ (K k)} {a' : ∀ k, ν → F₀ (K k) ≃ₗᵢ[ℝ] F₀ (K k)}
  {𝒟₁ : (∀ k, 𝓛 (Sum.elim K N k)) → Set (E₁ →L[ℝ] F₁)}
  {σ₁ : (∀ k, 𝓛 (Sum.elim K N k)) → BorderFunction E₁ F₁}
  {𝒟₂ : (∀ k, 𝓛 (Sum.elim K N' k)) → Set (E₂ →L[ℝ] F₂)}
  {σ₂ : (∀ k, 𝓛 (Sum.elim K N' k)) → BorderFunction E₂ F₂}
  {𝒟 : ∀ i, (∀ k, 𝓛 (Sum.elim N N' k)) → Set (E i →L[ℝ] F i)}
  {σ : ∀ i, (∀ k, 𝓛 (Sum.elim N N' k)) → BorderFunction (E i) (F i)}
  {𝒞₁ : ∀ k, 𝓛 (Sum.elim K N k) → 𝓛 (Sum.elim K N k) →
    Set (E₀ (Sum.elim K N k) →L[ℝ] F₀ (Sum.elim K N k))}
  {τ₁ : ∀ k, 𝓛 (Sum.elim K N k) → 𝓛 (Sum.elim K N k) →
    BorderFunction (E₀ (Sum.elim K N k)) (F₀ (Sum.elim K N k))}
  {𝒞₂ : ∀ k, 𝓛 (Sum.elim K N' k) → 𝓛 (Sum.elim K N' k) →
    Set (E₀ (Sum.elim K N' k) →L[ℝ] F₀ (Sum.elim K N' k))}
  {τ₂ : ∀ k, 𝓛 (Sum.elim K N' k) → 𝓛 (Sum.elim K N' k) →
    BorderFunction (E₀ (Sum.elim K N' k)) (F₀ (Sum.elim K N' k))}
  {𝒞 : ∀ k, 𝓛 (Sum.elim N N' k) → 𝓛 (Sum.elim N N' k) →
    Set (E₀ (Sum.elim N N' k) →L[ℝ] F₀ (Sum.elim N N' k))}
  {τ : ∀ k, 𝓛 (Sum.elim N N' k) → 𝓛 (Sum.elim N N' k) →
    BorderFunction (E₀ (Sum.elim N N' k)) (F₀ (Sum.elim N N' k))}
  {χ₁ : (∀ k, 𝓛 (Sum.elim K N k)) → ∀ k, 𝓛 (Sum.elim K N k) → ℤ}
  {χ₂ : (∀ k, 𝓛 (Sum.elim K N' k)) → ∀ k, 𝓛 (Sum.elim K N' k) → ℤ}
  {χ : ι → (∀ k, 𝓛 (Sum.elim N N' k)) → ∀ k, 𝓛 (Sum.elim N N' k) → ℤ}

section Signs

variable [∀ i, CompleteSpace (E i)] [∀ i, CompleteSpace (F i)] [CompleteSpace E₁]
  [CompleteSpace F₁] [CompleteSpace E₂] [CompleteSpace F₂] [∀ N, CompleteSpace (E₀ N)]
  [∀ N, CompleteSpace (F₀ N)] [l.NeBot] [m.NeBot]

/-- Signs of integers. -/
private theorem mul_eq_mul_of_mul_eq_one {a b c d : ℤ} (h : a * b * (c * d) = 1) (hd : d * d = 1) :
    a * c = b * d := by
  have h1 : b * b = 1 := by
    have h2 : IsUnit b := IsUnit.of_mul_eq_one (a * (c * d)) (by linear_combination h)
    rcases Int.isUnit_iff.1 h2 with rfl | rfl <;> rfl
  linear_combination b * d * h - a * c * hd * b * b - a * c * h1

/-- **The union law of signs.**  The sign `e x y` changes with the limits like the signs on the two
halves and on the unions. -/
theorem AreUnions.exists_multipliesAlong [Finite η] [Finite κ] [Finite κ']
    (h : AreUnions l m X P₁ P₂ P r a a')
    (h₁ : HasCoherentSigns m P₁ 𝒟₁ σ₁ 𝒞₁ τ₁ χ₁) (h₂ : HasCoherentSigns m P₂ 𝒟₂ σ₂ 𝒞₂ τ₂ χ₂)
    (hM : ∀ i, HasCoherentSigns m (P i) (𝒟 i) (σ i) 𝒞 τ (χ i))
    (hl : ∀ k s t, 𝒞 (.inl k) s t = 𝒞₁ (.inr k) s t ∧ τ (.inl k) s t = τ₁ (.inr k) s t)
    (hr : ∀ k s t, 𝒞 (.inr k) s t = 𝒞₂ (.inr k) s t ∧ τ (.inr k) s t = τ₂ (.inr k) s t)
    (hc : ∀ k s t, 𝒞₂ (.inl k) t s = 𝒞₁ (.inl k) s t ∧ τ₂ (.inl k) t s = τ₁ (.inl k) s t)
    (ha : ∀ k b s t, ∀ T ∈ 𝒞₁ (.inl k) s t, ((a' k b).symm : F₀ (K k) →L[ℝ] F₀ (K k)) ∘L T ∘L
      (a k b : E₀ (K k) →L[ℝ] E₀ (K k)) ∈ 𝒞₁ (.inl k) s t)
    (hg : ∀ x y w, AreJoinedLimits x y w → IsGlueingAlong l X (fun i => 𝒟 i w) (𝒟₁ x) (𝒟₂ y))
    {p₁ : (∀ k, 𝓛 (Sum.elim K N k)) → ZMod 2} {p₂ : (∀ k, 𝓛 (Sum.elim K N' k)) → ZMod 2}
    (hp₁ : ∀ x, HasParity (𝒟₁ x) (p₁ x)) (hp₂ : ∀ x, HasParity (𝒟₂ x) (p₂ x))
    {e : (∀ k, 𝓛 (Sum.elim K N k)) → (∀ k, 𝓛 (Sum.elim K N' k)) → ℤ} (he : ∀ x y, e x y * e x y = 1)
    (he₀ : ∀ x y w k t, AreJoinedLimits x y w →
      e (update x (.inl k) t) (update y (.inl k) t) * e x y = χ₁ x (.inl k) t *
        ((-1) ^ (p₂ (update y (.inl k) t) * (p₁ (update x (.inl k) t) + p₁ x)).val *
          χ₂ (update y (.inl k) t) (.inl k) (y (.inl k))))
    (he₁ : ∀ x y w k t, AreJoinedLimits x y w → ∀ᶠ i in l, e (update x (.inr k) t) y * e x y =
      χ i w (.inl k) t * ((-1) ^ ((p₁ (update x (.inr k) t) + p₁ x) * p₂ y).val * χ₁ x (.inr k) t))
    (he₂ : ∀ x y w k t, AreJoinedLimits x y w → ∀ᶠ i in l,
      e x (update y (.inr k) t) * e x y = χ i w (.inr k) t * χ₂ y (.inr k) t) :
    ∃ ρ : ι → ℤ, (∀ i, ρ i * ρ i = 1) ∧ ∀ x y w, AreJoinedLimits x y w → MultipliesAlong l X
      (fun i => ρ i * e x y) (fun i => 𝒟 i w) (fun i => σ i w) (𝒟₁ x) (σ₁ x) (𝒟₂ y) (σ₂ y) := by
  have hj (z₀ : ∀ k, 𝓛 (K k)) (z₁ : ∀ k, 𝓛 (N k)) (z₂ : ∀ k, 𝓛 (N' k)) :
      AreJoinedLimits (both K N z₀ z₁) (both K N' z₀ z₂) (both N N' z₁ z₂) :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  choose ρ hρ hρ' using fun z₀ z₁ z₂ => (hg _ _ _ (hj z₀ z₁ z₂)).exists_multipliesAlong
    (fun i => (hM i).orients _) (h₁.orients _) (h₂.orients _)
  let f z₀ z₁ z₂ : l.Germ ℤ :=
    ((fun i => ρ z₀ z₁ z₂ i * e (both K N z₀ z₁) (both K N' z₀ z₂) : ι → ℤ) : l.Germ ℤ)
  have s₀ z₀ z₁ z₂ k t : f (update z₀ k t) z₁ z₂ = f z₀ z₁ z₂ := by
    refine Germ.coe_eq.2 ?_
    obtain ⟨V, hV, V', hV', hVV'⟩ := h₁.exists_agreeNear (.inl k) (z₀ k) t
    obtain ⟨T, hT, b, W, hW⟩ := h₂.exists_attach_mem (both K N' (update z₀ k t) z₂) (.inl k) (z₀ k)
    have l1 := h₁.multipliesAlong (both K N z₀ z₁) (.inl k) t
    have l2 := h₁.multipliesAlong (both K N z₀ z₁) (.inl k) (z₀ k)
    have r1 := h₂.multipliesAlong (both K N' (update z₀ k t) z₂) (.inl k) (z₀ k)
    have r2 := h₂.multipliesAlong (both K N' z₀ z₂) (.inl k) (z₀ k)
    have p1 := h₁.hasParity hp₁ (both K N z₀ z₁) (.inl k) t
    have p2 := h₁.hasParity hp₁ (both K N z₀ z₁) (.inl k) (z₀ k)
    rw [update_inl] at l1 p1
    rw [update_inl, update_eq_self] at l2 r2 p2
    rw [update_inl, update_idem, update_eq_self] at r1 hW
    rw [both_inl, update_self, (hc k (z₀ k) t).1, (hc k (z₀ k) t).2] at r1
    rw [both_inl, (hc k (z₀ k) (z₀ k)).1, (hc k (z₀ k) (z₀ k)).2] at r2
    have e1 := he₀ _ _ _ k t (hj z₀ z₁ z₂)
    rw [update_inl, update_inl, both_inl] at e1
    have e2 : χ₁ (both K N z₀ z₁) (.inl k) (z₀ k) = 1 := h₁.self_eq_one _ (.inl k)
    have e3 : χ₂ (both K N' z₀ z₂) (.inl k) (z₀ k) = 1 := h₂.self_eq_one _ (.inl k)
    refine (eventually_mul_eq_one_of_areJoined h.tendsto (h.areJoined k) (fun b => ha k b _ _)
      (fun b => ha k b _ _) hV hV' hVV' hT hW (hρ' z₀ z₁ z₂) (hρ' (update z₀ k t) z₁ z₂) l1 l2 r1 r2
        p1 p2 (hp₂ _) (hp₂ _)).mono fun i hi => mul_eq_mul_of_mul_eq_one ?_ (he _ _)
    rw [e2, e3, CharTwo.add_self_eq_zero, mul_zero, ZMod.val_zero, pow_zero] at hi
    linear_combination hi + ρ (update z₀ k t) z₁ z₂ i * ρ z₀ z₁ z₂ i * e1
  obtain ⟨c, hc⟩ := h.exists_isBoundedBy
  have s₁ z₀ z₁ z₂ k t : f z₀ (update z₁ k t) z₂ = f z₀ z₁ z₂ := by
    refine Germ.coe_eq.2 ?_
    obtain ⟨T, hT, b, W, hW⟩ := h₁.exists_attach_mem (both K N z₀ z₁) (.inr k) t
    have m1 i := (hM i).multipliesAlong (both N N' z₁ z₂) (.inl k) t
    have m2 i := (hM i).multipliesAlong (both N N' (update z₁ k t) z₂) (.inl k) t
    have r1 := h₁.multipliesAlong (both K N z₀ z₁) (.inr k) t
    have r2 := h₁.multipliesAlong (both K N z₀ (update z₁ k t)) (.inr k) t
    have e2 i := (hM i).self_eq_one (both N N' (update z₁ k t) z₂) (.inl k)
    have e3 := h₁.self_eq_one (both K N z₀ (update z₁ k t)) (.inr k)
    simp only [update_inl, update_idem, both_inl, update_self] at m1 m2 e2
    simp only [update_inr, update_idem, both_inr, update_self] at r1 r2 hW e3
    rw [← (hl k (z₁ k) t).1, ← (hl k (z₁ k) t).2] at r1
    rw [← (hl k t t).1, ← (hl k t t).2] at r2
    have e1 := he₁ _ _ _ k t (hj z₀ z₁ z₂)
    rw [update_inr] at e1
    refine (eventually_mul_eq_one (fun i => hc i (.inl k)) (fun i b => h.isTwoCuts_left i k b) hT hW
      ((hρ' z₀ z₁ z₂).swap (hp₁ _) (hp₂ _)) ((hρ' z₀ (update z₁ k t) z₂).swap (hp₁ _) (hp₂ _)) m1 m2
        r1 r2).mp (e1.mono fun i e1 hi => mul_eq_mul_of_mul_eq_one ?_ (he _ _))
    rw [e2, e3] at hi
    have e4 : ∀ a b c : ZMod 2,
        (-1 : ℤ) ^ (a * c).val * (-1) ^ (b * c).val = (-1) ^ ((b + a) * c).val := by decide
    rw [e1, ← e4]
    linear_combination hi
  have s₂ z₀ z₁ z₂ k t : f z₀ z₁ (update z₂ k t) = f z₀ z₁ z₂ := by
    refine Germ.coe_eq.2 ?_
    obtain ⟨T, hT, b, W, hW⟩ := h₂.exists_attach_mem (both K N' z₀ z₂) (.inr k) t
    have m1 i := (hM i).multipliesAlong (both N N' z₁ z₂) (.inr k) t
    have m2 i := (hM i).multipliesAlong (both N N' z₁ (update z₂ k t)) (.inr k) t
    have r1 := h₂.multipliesAlong (both K N' z₀ z₂) (.inr k) t
    have r2 := h₂.multipliesAlong (both K N' z₀ (update z₂ k t)) (.inr k) t
    have e2 i := (hM i).self_eq_one (both N N' z₁ (update z₂ k t)) (.inr k)
    have e3 := h₂.self_eq_one (both K N' z₀ (update z₂ k t)) (.inr k)
    simp only [update_inr, update_idem, both_inr, update_self] at m1 m2 r1 r2 hW e2 e3
    rw [← (hr k (z₂ k) t).1, ← (hr k (z₂ k) t).2] at r1
    rw [← (hr k t t).1, ← (hr k t t).2] at r2
    have e1 := he₂ _ _ _ k t (hj z₀ z₁ z₂)
    rw [update_inr] at e1
    refine (eventually_mul_eq_one (fun i => hc i (.inr k)) (fun i b => h.isTwoCuts_right i k b) hT
      hW (hρ' z₀ z₁ z₂) (hρ' z₀ z₁ (update z₂ k t)) m1 m2 r1 r2).mp (e1.mono fun i e1 hi =>
        mul_eq_mul_of_mul_eq_one ?_ (he _ _))
    rw [e2, e3] at hi
    linear_combination hi + ρ z₀ z₁ (update z₂ k t) i * ρ z₀ z₁ z₂ i * e1
  have hf z₀ z₁ z₂ y₀ y₁ y₂ : f z₀ z₁ z₂ = f y₀ y₁ y₂ :=
    (eq_of_update (f := fun z₀ => f z₀ z₁ z₂) (fun _ _ _ => s₀ _ _ _ _ _) z₀ y₀).trans
      ((eq_of_update (f := fun z₁ => f y₀ z₁ z₂) (fun _ _ _ => s₁ _ _ _ _ _) z₁ y₁).trans
        (eq_of_update (f := f y₀ y₁) (fun _ _ _ => s₂ _ _ _ _ _) z₂ y₂))
  have hx (x : ∀ k, 𝓛 (Sum.elim K N k)) (y : ∀ k, 𝓛 (Sum.elim K N' k))
      (w : ∀ k, 𝓛 (Sum.elim N N' k)) (hw : AreJoinedLimits x y w) :
      ∃ z₀ z₁ z₂, x = both K N z₀ z₁ ∧ y = both K N' z₀ z₂ ∧
        w = both N N' z₁ z₂ :=
    ⟨fun k => x (.inl k), fun k => x (.inr k), fun k => y (.inr k),
      funext (Sum.rec (fun _ => rfl) fun _ => rfl), funext (Sum.rec hw.joined fun _ => rfl),
        funext (Sum.rec hw.left hw.right)⟩
  rcases isEmpty_or_nonempty ((∀ k, 𝓛 (K k)) × (∀ k, 𝓛 (N k)) × ∀ k, 𝓛 (N' k)) with h0 | h0
  · refine ⟨fun _ => 1, fun _ => rfl, fun x y w hw => ?_⟩
    obtain ⟨z₀, z₁, z₂, -⟩ := hx x y w hw
    exact (h0.false (z₀, z₁, z₂)).elim
  obtain ⟨y₀, y₁, y₂⟩ := h0
  have e₀ := he (both K N y₀ y₁) (both K N' y₀ y₂)
  refine ⟨fun i => ρ y₀ y₁ y₂ i * e (both K N y₀ y₁) (both K N' y₀ y₂), fun i => ?_,
    fun x y w hw => ?_⟩
  · linear_combination e (both K N y₀ y₁) (both K N' y₀ y₂) ^ 2 * hρ y₀ y₁ y₂ i + e₀
  · obtain ⟨z₀, z₁, z₂, rfl, rfl, rfl⟩ := hx x y w hw
    refine (hρ' z₀ z₁ z₂).congr ((Germ.coe_eq.1 (hf z₀ z₁ z₂ y₀ y₁ y₂)).mono fun i hi => ?_)
    linear_combination e (both K N z₀ z₁) (both K N' z₀ z₂) * hi -
      ρ z₀ z₁ z₂ i * he (both K N z₀ z₁) (both K N' z₀ z₂)

end Signs

end FurtherProofs.InstantonKnot
