/-
The hole along the fibre of a product and holes along the fibres of its factors.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.MovedFibre
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ResolvedSheets

/-!
# Holes along fibres of products

In a stack of holes the hole along the fibre of a product of two maps to the circle and two holes
along the fibres of the factors replace each other, if the hole along the fibre of the quotient
makes all numbers zero.

## Main results

* `FurtherProofs.PropertyP.IsSheetPair.isReplaceable`
* `FurtherProofs.PropertyP.IsSheetPair.isReplaceable_of_hidesFolds`: the collar is large.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Twice the same function. -/
theorem HoledCylinder.replaces_two_mul {n : Counting} {C : HoledCylinder} [CompactSpace C]
    (hn : IsInvariant n) (hC : (C.region : Set (ℝ × C)) = Ioo (-1 : ℝ) 1 ×ˢ univ) {F : ℝ × C → ℂ}
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F) :
    C.Replaces n F (fun p => 2 * F p) ∧ C.Replaces n (fun p => 2 * F p) F := by
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 3))) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × (ℝ × C) =>
      ((1 + q.1 : ℝ) : ℂ) * F q.2 := contMDiffOn_univ.1 (contMDiffOn_complex_mul
    (Complex.ofRealCLM.contDiff.contMDiff.comp (contMDiff_const.add contMDiff_fst)).contMDiffOn
      (hF.comp contMDiff_snd).contMDiffOn)
  have h2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, ((1 + s : ℝ) : ℂ) * F p = 0 ↔ F p = 0 := fun s hs p =>
    mul_eq_zero_iff_left (Complex.ofReal_ne_zero.2 (by linarith [hs.1]))
  have h3 := replaces_of_path_and_symm hn hC h1 isCompact_empty (empty_subset _)
    (fun _ _ p hp => hp.elim) fun p _ s hs t ht h0 => (h2 t ht p).2 ((h2 s hs p).1 h0)
  norm_num at h3
  exact h3

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {S : Type}
  [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {n : Counting} {a b : N → ℂ}
  {K M M' M₀ : List (ℝ × (N → ℂ))} {ρ η : ℝ} {g : S → ℂ} {J : S × ℝ → N} {B E : N → ℂ}
  {U₀ : Set (ℝ × N)}

theorem IsSheetPair.isOpen_collarPart (h : IsSheetPair ρ g J B E) : IsOpen (collarPart J ρ) := by
  refine isOpen_Ioo.prod (isOpen_iff_mem_nhds.2 ?_)
  rintro _ ⟨⟨x, t⟩, ht, rfl⟩
  rw [← (h.isLocalDiffeomorphAt x ht.2).map_nhds_eq']
  exact Filter.image_mem_map ((isOpen_univ.prod isOpen_Ioo).mem_nhds ht)

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [IsManifold (𝓡 2) ∞ S] [T2Space S]
  [CompactSpace S]

/-- **The hole along the fibre of a product and two holes along the fibres of the factors** replace
each other, if the hole along the fibre of the quotient is invisible.  The sign `η` says which of
the two holes is the first. -/
theorem IsSheetPair.isReplaceable (hn : IsInvariant n) (hn' : ResolvesCrossings n)
    (h : IsSheetPair ρ g J B E) (hg : IsCrossing g fun s => b (J (s, 0))) (hη : η = 1 ∨ η = -1)
    (hK : ∀ h ∈ K, h.1 ∉ Ioo (1 / 10 : ℝ) (9 / 10)) (H : IsStack a b M) (H' : IsStack a b M')
    (hM : M.Perm ((1 / 2, fun y => -(E y * B y)) :: K))
    (hM' : M'.Perm ((1 / 2 - η / 10, E) :: (1 / 2, B) :: K)) (H₀ : IsStack a b M₀)
    (hM₀ : M₀.Perm ((1 / 2, fun y => -(conj (E y) * B y)) :: K)) (hU₀ : IsOpen U₀)
    (hJU : sheetCore J ⊆ U₀) (hUC : U₀ ⊆ Ioo (0 : ℝ) 1 ×ˢ univ)
    (h0 : ∀ {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ),
      (H₀.cylinder hf).IsInvisible n U₀) : H.IsReplaceable n H' ∧ H'.IsReplaceable n H := by
  have h1 : ∀ h ∈ K, h.1 ∈ Ico (0 : ℝ) 1 ∧ IsCircleMap h.2 := fun h hh =>
    H.hole h (hM.mem_iff.2 (List.mem_cons_of_mem _ hh))
  let P : ℝ × N → ℂ := fun p => 1 / 2 * stackHole K p
  have hP : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ P := contMDiffOn_univ.1 (contMDiffOn_complex_mul
    contMDiffOn_const (contMDiff_stackHole fun h hh => (h1 h hh).2).contMDiffOn)
  have hP0 : ∀ p, (∀ h ∈ K, h.1 ≠ p.1) → P p ≠ 0 := fun p hp =>
    mul_ne_zero (by norm_num) (stackHole_ne_zero (fun h hh => (h1 h hh).2) hp)
  have e1 : stackHole M = fun p => P p * joinHole 1 (p.1 - 1 / 2) (E p.2) (B p.2) :=
    funext fun p => by
      rw [stackHole_of_perm hM, joinHole_one]
      push_cast
      ring
  have e0 : stackHole M₀ = fun p => P p * joinHole 1 (p.1 - 1 / 2) (conj (E p.2)) (B p.2) :=
    funext fun p => by
      rw [stackHole_of_perm hM₀, joinHole_one]
      push_cast
      ring
  have e2 : stackHole M' = fun p => 2 * (P p * passHole η 1 (p.1 - 1 / 2) (E p.2) (B p.2)) :=
    funext fun p => by
      rw [stackHole_of_perm hM', stackHole_of_perm (List.Perm.refl _), passHole, sub_self, zero_mul,
        zero_add, mul_zero, zero_div, sub_zero, mul_one, ← sub_add]
      ring
  have key {L : List (ℝ × (N → ℂ))} (HL : IsStack a b L)
      {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
      (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) :
      (HL.cylinder hf).Replaces n (stackHole M) (stackHole M') ∧
        (HL.cylinder hf).Replaces n (stackHole M') (stackHole M) := by
    let C := HL.cylinder hf
    have hC : (C.region : Set (ℝ × C)) = Ioo (-1 : ℝ) 1 ×ˢ univ := rfl
    have hP1 : ∀ p : ℝ × N, p.1 ∈ Ioo (1 / 10 : ℝ) (9 / 10) → P p ≠ 0 := fun p hp =>
      hP0 p fun h hh hp' => hK h hh (hp' ▸ hp)
    have k0 : ∀ (F : ℝ × C → ℂ) (hF : ContMDiffOn (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ F C.region),
        F = stackHole M₀ → (C.withHole F hF).IsInvisible n U₀ := by
      rintro _ _ rfl
      exact h0 hf
    obtain ⟨k1, k2⟩ := h.replaces_joinHole (C := C) hn hC hg hP hP1
    obtain ⟨k3, k4⟩ := h.replaces_crossing (C := C) hn hn' hC hU₀ hJU hUC H.right hg hP hP1
      (fun p hp => hP0 p fun h hh hp' => (h1 h hh).1.1.not_gt (hp' ▸ hp))
      (e0 ▸ (H₀.cylinder hf).contMDiffOn_hole) (k0 _ _ e0.symm) hη
    obtain ⟨k5, k6⟩ := h.replaces_passHole (C := C) hn hC hg hP hP1 hη
    obtain ⟨k7, k8⟩ := HoledCylinder.replaces_two_mul (C := C) hn hC
      (F := fun p => P p * passHole η 1 (p.1 - 1 / 2) (E p.2) (B p.2))
      (contMDiffOn_univ.1 (contMDiffOn_complex_mul hP.contMDiffOn
        ((contMDiff_passHole h.left h.right η).comp
          (contMDiff_const.prodMk contMDiff_id)).contMDiffOn))
    exact ⟨(k2.trans (k3.trans (k5.trans k7))).congr e1 e2,
      (k8.trans (k6.trans (k4.trans k1))).congr e2 e1⟩
  exact ⟨H.isReplaceable_of_replaces H' fun hf => (key H hf).1,
    H'.isReplaceable_of_replaces H fun hf => (key H' hf).2⟩

/-- **The hole along the fibre of a product and two holes along the fibres of the factors** replace
each other, if both maps turn in a large collar. -/
theorem IsSheetPair.isReplaceable_of_hidesFolds [ConnectedSpace S] (hn : IsInvariant n)
    (hn' : ResolvesCrossings n) (hn'' : HidesFolds n) (o : Manifold.Orientation (𝓡 2) S)
    (h : IsSheetPair ρ g J B E) (hρ : 2 * Real.pi ≤ ρ) (hg : IsCrossing g fun s => b (J (s, 0)))
    (hη : η = 1 ∨ η = -1) (hK : ∀ h ∈ K, h.1 ∉ Ioo (1 / 10 : ℝ) (9 / 10)) (H : IsStack a b M)
    (H' : IsStack a b M') (hM : M.Perm ((1 / 2, fun y => -(E y * B y)) :: K))
    (hM' : M'.Perm ((1 / 2 - η / 10, E) :: (1 / 2, B) :: K)) :
    H.IsReplaceable n H' ∧ H'.IsReplaceable n H := by
  have h0 := h.one_lt
  have h1 : ∀ h ∈ K, h.1 ∈ Ico (0 : ℝ) 1 ∧ IsCircleMap h.2 := fun h hh =>
    H.hole h (hM.mem_iff.2 (List.mem_cons_of_mem _ hh))
  have h2 : IsCircleMap fun y => -(conj (E y) * B y) := ⟨(h.left.star.mul h.right).contMDiff.neg,
    fun y => by rw [norm_neg, (h.left.star.mul h.right).norm_eq_one]⟩
  have H₀ : IsStack a b ((1 / 2, fun y => -(conj (E y) * B y)) :: K) :=
    (IsStack.mk H.left H.right h1).cons (by norm_num) (by norm_num) h2
  refine h.isReplaceable hn hn' hg hη hK H H' hM hM' H₀ (.refl _) h.isOpen_collarPart
    (prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (image_mono
      (prod_mono subset_rfl fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)))
    (prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (subset_univ _)) fun hf => ?_
  refine hn'' (C := H₀.cylinder hf) o (r := stackHole K) h hρ H.right hg
    (contMDiff_stackHole fun h hh => (h1 h hh).2) fun p hp =>
      ⟨⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩, ?_, ?_⟩
  · exact stackHole_ne_zero (N := N) (fun h hh => (h1 h hh).2) fun h hh hp' => hK h hh (hp' ▸ hp.1)
  · exact stackHole_of_perm (.refl _) p

end FurtherProofs.PropertyP
