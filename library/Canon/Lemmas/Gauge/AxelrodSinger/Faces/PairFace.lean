/-
The face of a pair of vertices summed over colourings and graphs.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.ColourShape
import Canon.Lemmas.Jacobi.PointClusters.WedgeForm

/-!
# The face of a pair with colours

On the face of a pair of vertices with two or more edges between them the colourings with exactly
one seen edge add up to zero, as the contraction of the tensor with the bracket vanishes.  With one
edge between them the exchanges at its ends reverse the face and the three graphs add up to zero by
the Jacobi identity.

## Main definitions

* `Gauge.AxelrodSinger.colourFaceDensity`: the integrand of a face summed over the colourings.

## Main results

* `Gauge.AxelrodSinger.sum_onlySeen_eq_zero`: a pair with two edges or more.
* `Gauge.AxelrodSinger.sum_singleEdge_colourFaceDensity`: a pair with one edge.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter Jacobi Jacobi.PointClusters Jacobi.Diagram
open Manifold3.KKT
open scoped Classical

noncomputable section

namespace Gauge.AxelrodSinger

/-- A combination of fluxes vanishes if the combination of the products of the forms does, on any
vectors. -/
theorem sum_mul_fluxDensity_eq_zero {m : ℕ} {p : Fin m × Fin 3 → Fin m × Fin 3}
    {T : Finset (Fin m × Fin 3)} (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    {C : Type*} [Fintype C] (a : C → ℝ)
    (δ : C → Fin m × Fin 3 → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (q : ℝ × (Fin m → R3))
    (h : ∀ X Y : Fin m × Fin 3 → ℝ × (Fin m → R3),
      ∑ c, a c * ∏ s ∈ T, δ c s q (X s) (Y s) = 0) (ℓ : (Fin m → R3) →L[ℝ] ℝ) :
    ∑ c, a c * fluxDensity hp hT (δ c) q ℓ = 0 := by
  have he : ∀ w, ∑ c, a c * edgeForm hp hT (formsAt (δ c) q) w = 0 := fun w => by
    simp only [edgeForm_apply, formsAt_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun π _ => ?_
    simp only [mul_left_comm (a _)]
    rw [← Finset.mul_sum, h, mul_zero]
  calc ∑ c, a c * fluxDensity hp hT (δ c) q ℓ
      = ∑ c, (a c * edgeForm hp hT (formsAt (δ c) q)
            (fun d => (ℓ (screenVector d), screenVector d)) -
          a c * edgeForm hp hT (formsAt (δ c) q) fun d => ((0 : ℝ), screenVector d)) :=
        Finset.sum_congr rfl fun c _ => mul_sub _ _ _
    _ = 0 := by rw [Finset.sum_sub_distrib, he, he, sub_zero]

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ} {ι : Type*} [DecidableEq ι]
  {cl : Option (Fin m) → ι}

/-- The integrand of the face of a named graph summed over the colourings of its slots, with the
constants at the vertices. -/
def colourFaceDensity (f : BlockMap cl) (σ : κ → κ → κ → ℝ) (W : (Fin m → R3) → ℝ)
    (γ : κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
      (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ) (t : ℝ)
    (D : Diagram (Fin m) Empty) (q : Fin m → R3) : ℝ :=
  ∑ c, vertexWeight σ c * f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
    (colouringForms D.slotPair γ c) t q

variable {f : BlockMap cl} {σ : κ → κ → κ → ℝ}
  {γ : κ → κ → Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {ω : Fin m → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {ρ : κ → κ → Fin m → ℝ × (Fin m → R3) →
    (ℝ × (Fin m → R3)) →L[ℝ] (ℝ × (Fin m → R3)) →L[ℝ] ℝ}
  {I : Set ℝ} {U : Set (Fin m → R3)} (hσ : IsBracketTensor σ)
  (hγ : HasColourShape f σ γ ω ρ I U) {t : ℝ} (ht : t ∈ I) {W : (Fin m → R3) → ℝ}
  (hWU : tsupport W ⊆ U)

include hσ hγ ht hWU

/-- **A pair with two edges or more.**  The colourings whose only seen slot at the first vertex is
one of them add up to zero. -/
theorem sum_onlySeen_eq_zero {D : Diagram (Fin m) Empty} (hD : D.IsLoopFree) {v w : Fin m}
    (hf : f.IsPairFace v w) {i j : Fin 3} (hij : i ≠ j) (hi : (D.slotPair (v, i)).1 = w)
    (hj : (D.slotPair (v, j)).1 = w) :
    (fun q => ∑ c, (if IsSeen f D.slotPair c (v, i) ∧
        ∀ l, l ≠ i → ¬IsSeen f D.slotPair c (v, l) then vertexWeight σ c else 0) *
      f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
        (colouringForms D.slotPair γ c) t q) =ᵐ[volume] 0 := by
  have hp := slotPair_involutive D
  have hT := mem_tailSlots_iff D
  have hloop := (Vacuum.isLoopFree_iff D).1 hD
  obtain ⟨i', hi'⟩ : ∃ i', D.slotPair (v, i) = (w, i') := ⟨_, Prod.ext hi rfl⟩
  obtain ⟨j', hj'⟩ : ∃ j', D.slotPair (v, j) = (w, j') := ⟨_, Prod.ext hj rfl⟩
  have hij' : i' ≠ j' := fun e => hij (Prod.ext_iff.1 (hp.injective
    (hi'.trans (e ▸ hj'.symm) : D.slotPair (v, i) = D.slotPair (v, j)))).2
  have hwi : D.slotPair (w, i') = (v, i) := by rw [← hi', hp]
  have hwj : D.slotPair (w, j') = (v, j) := by rw [← hj', hp]
  obtain ⟨k, hki, hkj, hk3⟩ := (by decide : ∀ i j : Fin 3, i ≠ j →
    ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ l, l = i ∨ l = j ∨ l = k) i j hij
  have hvf : f.first (some v) = some v := by rw [← hf.2.1, f.idem]
  have hb : f.first (some w) = f.first (some v) := hf.2.1.trans hvf.symm
  filter_upwards [ae_cross_ne f, f.ae_block_ne] with q hc hbn
  by_cases hW0 : W (f.scaleMap 0 q) = 0
  · simp [BlockMap.faceDensity, hW0]
  have hq : q ∈ f.genericSet U := ⟨hWU (subset_tsupport _ hW0), hbn, hc⟩
  simp only [BlockMap.faceDensity, Pi.zero_apply, mul_left_comm _ (W (f.scaleMap 0 q)),
    ← Finset.mul_sum]
  refine mul_eq_zero_of_right _ (sum_mul_fluxDensity_eq_zero hp hT _ _ (t, q) (fun X Y => ?_) _)
  -- the chosen slot of the second edge and the tensor on its vectors
  set h₁ := if (v, j) ∈ D.tailSlots then (v, j) else (w, j') with hh₁
  have hh₁T : h₁ ∈ D.tailSlots := by
    rw [hh₁]; split_ifs with e
    · exact e
    · rw [hT, hwj]; exact e
  have hvj1 : (D.slotPair (v, j)).1 = w := hj
  set r : κ → κ → ℝ := fun ξ ζ => if (v, j) ∈ D.tailSlots
    then ρ ξ ζ v (t, q) (X h₁) (Y h₁) else ρ ζ ξ w (t, q) (X h₁) (Y h₁) with hr
  have hr' : ∀ ξ ζ, r ζ ξ = -r ξ ζ := fun ξ ζ => by
    simp only [hr]
    split_ifs
    · rw [hγ.rho_antisymm t ht q hq ξ ζ v]; rfl
    · rw [hγ.rho_antisymm t ht q hq ζ ξ w]; rfl
  have hr0 : ∀ a, ∑ ξ, ∑ ζ, σ a ξ ζ * r ξ ζ = 0 := fun a => by
    simp only [hr]
    split_ifs
    · exact hγ.bracket t ht q hq a v _ _
    · refine neg_eq_zero.1 (Eq.trans ?_ (hγ.bracket t ht q hq a w (X h₁) (Y h₁)))
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ξ _ => Finset.sum_congr rfl fun ζ _ => ?_
      rw [hγ.rho_antisymm t ht q hq ξ ζ w]
      simp
  set δ := fun c : Fin m × Fin 3 → κ => colouringForms D.slotPair γ c with hδ
  set R : (Fin m × Fin 3 → κ) → ℝ := fun c =>
    if IsSeen f D.slotPair c (v, k) then 0
    else ∏ s ∈ D.tailSlots.erase h₁, δ c s (t, q) (X s) (Y s) with hR
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_)
    (sum_bubble_eq_zero hσ hr' hr0 hf.1 hij hij' R fun c c' hcc he he' => ?_)
  · have hsi : IsSeen f D.slotPair c (v, i) ↔ c (v, i) = c (w, i') := by
      simp [IsSeen, hi', hb]
    by_cases he : c (v, i) = c (w, i')
    swap
    · simp [hsi, he]
    rw [if_pos he]
    have hsj : IsSeen f D.slotPair c (v, j) ↔ c (v, j) = c (w, j') := by
      simp [IsSeen, hj', hb]
    by_cases hej : c (v, j) = c (w, j')
    · have : r (c (v, j)) (c (w, j')) = 0 := by
        simp only [hr, hej, hγ.rho_self ht hq]
        split_ifs <;> rfl
      rw [this, zero_mul, mul_zero, if_neg, zero_mul]
      exact fun h => h.2 j hij.symm (hsj.2 hej)
    by_cases hsk : IsSeen f D.slotPair c (v, k)
    · rw [if_neg fun h => h.2 k hki hsk, hR]
      simp [hsk]
    rw [if_pos ⟨hsi.2 he, fun l hl => by
      rcases hk3 l with rfl | rfl | rfl
      exacts [absurd rfl hl, fun h => hej (hsj.1 h), hsk]⟩, hR]
    simp only [if_neg hsk]
    rw [← Finset.mul_prod_erase _ _ hh₁T]
    refine congrArg (_ * ·) (congrArg (· * _) ?_)
    simp only [hr, hh₁]
    split_ifs with e
    · rw [colouringForms_of_ne hγ ht c hloop hq (by rw [hj']; exact hb)
        (by rw [hj']; exact hej), hj']
    · rw [colouringForms_of_ne hγ ht c hloop hq (by rw [hwj]; exact hb.symm)
        (by rw [hwj]; exact Ne.symm hej), hwj]
  · -- the rest does not see the colours of the two edges
    have hfour : ∀ s : Fin m × Fin 3, s ≠ (v, i) → s ≠ (v, j) → s ≠ (w, i') → s ≠ (w, j') →
        c s = c' s ∧ c (D.slotPair s) = c' (D.slotPair s) := fun s h1 h2 h3 h4 =>
      ⟨hcc s h1 h2 h3 h4, hcc _ (fun e => h3 (by rw [← hi', ← e, hp]))
        (fun e => h4 (by rw [← hj', ← e, hp])) (fun e => h1 (by rw [← hwi, ← e, hp]))
        fun e => h2 (by rw [← hwj, ← e, hp])⟩
    have hk' := hfour (v, k) (by simp [hki]) (by simp [hkj])
      (fun e => hf.1 (congrArg Prod.fst e)) (fun e => hf.1 (congrArg Prod.fst e))
    have hiff : IsSeen f D.slotPair c (v, k) ↔ IsSeen f D.slotPair c' (v, k) := by
      simp only [IsSeen, hk'.1, hk'.2]
    simp only [hR, hiff]
    split_ifs
    · rfl
    refine Finset.prod_congr rfl fun s hs => ?_
    obtain ⟨hs1, hsT⟩ := Finset.mem_erase.1 hs
    have hnj : s ≠ (v, j) ∧ s ≠ (w, j') := by
      by_cases e' : (v, j) ∈ D.tailSlots
      · rw [hh₁, if_pos e'] at hs1
        exact ⟨hs1, fun e => (hT _).1 e' (by rw [hj', ← e]; exact hsT)⟩
      · rw [hh₁, if_neg e'] at hs1
        exact ⟨fun e => e' (e ▸ hsT), hs1⟩
    by_cases hsi : s = (v, i) ∨ s = (w, i')
    · have hseen : ∀ d : Fin m × Fin 3 → κ, d (v, i) = d (w, i') → IsSeen f D.slotPair d s := by
        intro d hd
        rcases hsi with rfl | rfl
        · exact ⟨by rw [hi']; exact hb, by rw [hi']; exact hd⟩
        · exact ⟨by rw [hwi]; exact hb.symm, by rw [hwi]; exact hd.symm⟩
      simp only [hδ, colouringForms_of_seen hγ ht c hloop hq (hseen c he),
        colouringForms_of_seen hγ ht c' hloop hq (hseen c' he')]
    · push Not at hsi
      obtain ⟨e1, e2⟩ := hfour s hsi.1 hnj.1 hsi.2 hnj.2
      simp only [hδ, colouringForms, e1, e2]

omit hσ in
/-- An exchange at the ends of a single edge reverses the face of the pair, the colours going
along. -/
theorem faceDensity_colour_exchange {D : Diagram (Fin m) Empty} {v w : Fin m}
    (hf : f.IsPairFace v w) (hD : D.IsLoopFree) (hone : IsSingleEdge D v w) {x y : Fin 3}
    (hx : (D.slotPair (v, x)).1 ≠ w) (hy : (D.slotPair (w, y)).1 ≠ v)
    (c : Fin m × Fin 3 → κ) :
    f.faceDensity (slotPair_involutive (exchange D (v, x) (w, y))) (mem_tailSlots_iff _) W
        (colouringForms (exchange D (v, x) (w, y)).slotPair γ
          (c ∘ Equiv.swap (v, x) (w, y))) t =ᵐ[volume]
      fun q => -f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
        (colouringForms D.slotPair γ c) t q := by
  have hvw := hf.1
  have hfree := (Vacuum.isLoopFree_iff D).1 hD
  have hfree' := (Vacuum.isLoopFree_iff _).1 (exchange_mem hvw hD hone hx hy).1
  have hblock : ∀ s, f.first (some (Equiv.swap (v, x) (w, y) s).1) = f.first (some s.1) := by
    intro s
    rcases eq_or_ne s (v, x) with rfl | h1
    · rw [Equiv.swap_apply_left, hf.first_eq f w, hf.first_eq f v, if_pos rfl, if_neg hvw]
    rcases eq_or_ne s (w, y) with rfl | h2
    · rw [Equiv.swap_apply_right, hf.first_eq f w, hf.first_eq f v, if_pos rfl, if_neg hvw]
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  filter_upwards [ae_cross_ne f, f.ae_block_ne] with q hc hbn
  by_cases hW0 : W (f.scaleMap 0 q) = 0
  · simp [BlockMap.faceDensity, hW0]
  have hq : q ∈ f.genericSet U := ⟨hWU (subset_tsupport _ hW0), hbn, hc⟩
  set τ := Equiv.swap ((v, x) : Fin m × Fin 3) (w, y) with hτ
  have hσ' : ∀ s, (exchange D (v, x) (w, y)).slotPair (τ s) = τ (D.slotPair s) :=
    slotPair_exchange D _ _
  have hsym : ∀ s ξ η, formsAt (colouringForms (exchange D (v, x) (w, y)).slotPair γ (c ∘ τ)) (t, q)
      ((exchange D (v, x) (w, y)).slotPair s) ξ η =
      formsAt (colouringForms (exchange D (v, x) (w, y)).slotPair γ (c ∘ τ)) (t, q) s η ξ :=
    fun s ξ η =>
      (hasSlotShape_colouringForms hγ ht _ (slotPair_involutive _) hfree').symm q hq s ξ η
  simp only [BlockMap.faceDensity, fluxDensity]
  rw [fluxForm_perm (slotPair_involutive D) (mem_tailSlots_iff D)
      (slotPair_involutive (exchange D (v, x) (w, y))) (mem_tailSlots_iff _) τ hσ' _ hsym,
    Equiv.Perm.sign_swap (fun e => hvw (congrArg Prod.fst e)),
    fluxForm_congr _ _ (B' := formsAt (colouringForms D.slotPair γ c) (t, q)) _ fun s _ => ?_]
  · simp
  refine LinearMap.ext fun ξ => LinearMap.ext fun η => ?_
  simp only [formsAt_apply, colouringForms, Function.comp_apply, hσ' s]
  simp only [hτ, Equiv.swap_apply_self]
  by_cases hin : f.first (some (D.slotPair s).1) = f.first (some s.1)
  · -- only the single edge is inside
    have hfix : ∀ u, f.first (some (D.slotPair u).1) = f.first (some u.1) →
        u ≠ (v, x) ∧ u ≠ (w, y) := by
      intro u hu
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> subst e <;>
        simp only [hf.first_eq f, if_true, if_neg hvw] at hu <;> split_ifs at hu with h1
      · exact hx h1
      · exact hfree _ (Option.some_inj.1 hu)
      · exact hfree (w, y) h1
      · exact hy (Option.some_inj.1 hu)
    have h1 := hfix s hin
    have h2 := hfix (D.slotPair s) (by rw [Vacuum.slotPair_slotPair]; exact hin.symm)
    rw [Equiv.swap_apply_of_ne_of_ne h1.1 h1.2, Equiv.swap_apply_of_ne_of_ne h2.1 h2.2]
  · exact hγ.cross t ht _ _ s.1 (D.slotPair s).1 _ _ hin (hblock s) (hblock (D.slotPair s))
      (ContinuousLinearMap.id ℝ _) (fun _ => ⟨rfl, rfl⟩) q hq (by simpa using hq) ξ η

/-- **A pair with one edge.**  Summed over the connected graphs with a single edge between the two
vertices the integrand vanishes almost everywhere. -/
theorem sum_singleEdge_colourFaceDensity {v w : Fin m} (hf : f.IsPairFace v w)
    (S : Finset (Diagram (Fin m) Empty))
    (hS : ∀ D, D ∈ S ↔ (D.IsLoopFree ∧ D.Connected) ∧ IsSingleEdge D v w) :
    (fun q => ∑ D ∈ S, colourFaceDensity f σ W γ t D q) =ᵐ[volume] 0 := by
  have hvw := hf.1
  have hb : f.first (some w) = f.first (some v) := by
    rw [hf.2.1, ← hf.2.1, f.idem]
  -- the exchanges, all at once
  have hex : ∀ᵐ q : Fin m → R3, ∀ D ∈ S, ∀ (x y : Fin 3) (c : Fin m × Fin 3 → κ),
      (D.slotPair (v, x)).1 ≠ w → (D.slotPair (w, y)).1 ≠ v →
        f.faceDensity (slotPair_involutive (exchange D (v, x) (w, y))) (mem_tailSlots_iff _) W
            (colouringForms (exchange D (v, x) (w, y)).slotPair γ
              (c ∘ Equiv.swap (v, x) (w, y))) t q =
          -f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
            (colouringForms D.slotPair γ c) t q := by
    refine (eventually_all_finset S).2 fun D hDS => ae_all_iff.2 fun x => ae_all_iff.2 fun y =>
      ae_all_iff.2 fun c => ?_
    obtain ⟨⟨h1, -⟩, h2⟩ := (hS D).1 hDS
    by_cases h : (D.slotPair (v, x)).1 ≠ w ∧ (D.slotPair (w, y)).1 ≠ v
    · filter_upwards [faceDensity_colour_exchange hγ ht hWU hf h1 h2 h.1 h.2 c] with q hq
      exact fun _ _ => hq
    · exact Eventually.of_forall fun q h3 h4 => absurd ⟨h3, h4⟩ h
  -- two colours on the edge give nothing
  have hsame : ∀ᵐ q : Fin m → R3, ∀ D ∈ S, ∀ (i j : Fin 3) (c : Fin m × Fin 3 → κ),
      D.slotPair (v, i) = (w, j) → c (v, i) ≠ c (w, j) →
        f.faceDensity (slotPair_involutive D) (mem_tailSlots_iff D) W
          (colouringForms D.slotPair γ c) t q = 0 := by
    refine (eventually_all_finset S).2 fun D hDS => ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      ae_all_iff.2 fun c => ?_
    by_cases h : D.slotPair (v, i) = (w, j) ∧ c (v, i) ≠ c (w, j)
    swap
    · exact Eventually.of_forall fun q h3 h4 => absurd ⟨h3, h4⟩ h
    obtain ⟨⟨h1, -⟩, ⟨i₀, hi₀, hu⟩⟩ := (hS D).1 hDS
    obtain ⟨h3, h4⟩ := h
    have hδ := hasSlotShape_colouringForms hγ ht c (slotPair_involutive D)
      ((Vacuum.isLoopFree_iff D).1 h1)
    have hno : ∀ l, ¬IsSeen f D.slotPair c (v, l) := fun l hl => by
      have hl1 := hl.1
      rw [hf.first_eq f, hf.first_eq f v, if_neg hvw] at hl1
      split_ifs at hl1 with e
      · have : l = i := (hu l e).trans (hu i (by simp [h3])).symm
        subst this
        exact h4 (by have := hl.2; rwa [h3] at this)
      · exact (Vacuum.isLoopFree_iff D).1 h1 (v, l) (Option.some_inj.1 hl1)
    filter_upwards [f.faceDensity_ae_eq_zero (slotPair_involutive D) (mem_tailSlots_iff D)
      hWU fun q hq ℓ => f.slotFlux_eq_zero_of_unseen _ _ hδ hq hvw.symm hb hno ℓ] with q hq
    exact fun _ _ => hq
  filter_upwards [hex, hsame, ae_cross_ne f, f.ae_block_ne] with q hex hsame hc hbn
  refine sum_singleEdge_eq_zero_of_three hvw (fun D => colourFaceDensity f σ W γ t D q)
    (fun D hfree hconn hone i j hD => ?_) S hS
  have hDS : D ∈ S := (hS D).2 ⟨⟨hfree, hconn⟩, hone⟩
  by_cases hW0 : W (f.scaleMap 0 q) = 0
  · simp [colourFaceDensity, BlockMap.faceDensity, hW0]
  have hq : q ∈ f.genericSet U := ⟨hWU (subset_tsupport _ hW0), hbn, hc⟩
  obtain ⟨hxi, hy1, hy2, hyy⟩ := (by decide : ∀ i j : Fin 3, Equiv.swap 0 i 2 ≠ i ∧
    Equiv.swap 0 j 1 ≠ j ∧ Equiv.swap 0 j 2 ≠ j ∧ Equiv.swap 0 j 1 ≠ Equiv.swap 0 j 2) i j
  set x := Equiv.swap 0 i (2 : Fin 3)
  set F : (Fin m × Fin 3 → κ) → ℝ := fun c => f.faceDensity (slotPair_involutive D)
    (mem_tailSlots_iff D) W (colouringForms D.slotPair γ c) t q with hF
  -- an exchanged graph in the colourings of the first
  have hT1 : ∀ y, y ≠ j → colourFaceDensity f σ W γ t (exchange D (v, x) (w, y)) q =
      -∑ c, vertexWeight σ (c ∘ Equiv.swap (v, x) (w, y)) * F c := fun y hy => by
    obtain ⟨hxw, hyv⟩ := exchange_ends hone hD hxi hy
    rw [colourFaceDensity, ← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.swap (v, x) (w, y)) (Equiv.refl κ)) _ _
      fun c => ?_
    have he := hex D hDS x y (c ∘ Equiv.swap (v, x) (w, y)) hxw hyv
    have hcc : (c ∘ Equiv.swap (v, x) (w, y)) ∘ Equiv.swap (v, x) (w, y) = c :=
      funext fun s => by simp
    rw [hcc] at he
    rw [show (Equiv.arrowCongr (Equiv.swap (v, x) (w, y)) (Equiv.refl κ) c) =
      c ∘ Equiv.swap (v, x) (w, y) from funext fun s => by simp, hcc, he, hF]
    ring
  rw [hT1 _ hy1, hT1 _ hy2, ← sum_exchange_eq_zero hσ hvw hxi hy1 hy2 hyy F
    fun c c' hcc he he' => ?_]
  · rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, colourFaceDensity,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases he : c (v, i) = c (w, j)
    · rw [if_pos he, hF]; ring
    · rw [if_neg he, hF]
      simp only [hsame D hDS i j c hD he]
      ring
  · -- the edge has the scalar form whatever its colour
    have hloop := (Vacuum.isLoopFree_iff D).1 hfree
    have hwj : D.slotPair (w, j) = (v, i) := by rw [← hD, Vacuum.slotPair_slotPair]
    simp only [hF, BlockMap.faceDensity, fluxDensity]
    refine congrArg (W _ * ·) (DFunLike.congr_fun (fluxForm_congr _ _ _ (fun s _ => ?_) _) _)
    suffices h : colouringForms D.slotPair γ c s (t, q) = colouringForms D.slotPair γ c' s (t, q) from
      LinearMap.ext fun ξ => LinearMap.ext fun η => by simp only [formsAt_apply, h]
    by_cases hs : s = (v, i) ∨ s = (w, j)
    · have hseen : ∀ d : Fin m × Fin 3 → κ, d (v, i) = d (w, j) → IsSeen f D.slotPair d s := by
        intro d hd
        rcases hs with rfl | rfl
        · exact ⟨by rw [hD]; exact hb, by rw [hD]; exact hd⟩
        · exact ⟨by rw [hwj]; exact hb.symm, by rw [hwj]; exact hd.symm⟩
      rw [colouringForms_of_seen hγ ht c hloop hq (hseen c he),
        colouringForms_of_seen hγ ht c' hloop hq (hseen c' he')]
    · push Not at hs
      simp only [colouringForms, hcc s hs.1 hs.2,
        hcc (D.slotPair s) (fun e => hs.2 (by rw [← hD, ← e, Vacuum.slotPair_slotPair]))
          fun e => hs.1 (by rw [← hwj, ← e, Vacuum.slotPair_slotPair])]

end Gauge.AxelrodSinger

end
