/-
Isotopic foams are read as equivalent words.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.IsotopyChain
import Canon.Lemmas.FoamCategories.SpaceFoam.LocalWords
import Canon.Lemmas.FoamCategories.SpaceFoam.MotionWords
import Canon.Lemmas.FoamCategories.SpaceFoam.ReadFoams

/-!
# Isotopic foams are read as equivalent words

An isotopy of left-directed foams is a chain of local moves, and foams that differ by a local move
are read as equivalent words.

## Main results

* `FoamCat.SpaceFoam.IsIsotopy.equivalent`: isotopic foams are read as equivalent words.
-/

open Set

namespace FoamCat.SpaceFoam

variable {ι : Type} [Finite ι] {κ : ι → ℕ × ℕ × ℕ} {N : ℕ}

/-- The foams `F` and `F'` are read as equivalent words, through all motions. -/
def HaveSameWords (κ : ι → ℕ × ℕ × ℕ) (N : ℕ) (F F' : SpaceFoam ι) : Prop :=
  F'.openRight N = F.openRight N ∧ ∀ (φ φ' : ℂ ≃ₜ ℂ) (x y x' y' : List ℕ) (D D' : List Layer),
    IsPlaneMotion φ → IsPlaneMotion φ' → (F.comp φ).Reads κ (-1) x D 1 y →
      (F'.comp φ').Reads κ (-1) x' D' 1 y' →
        x' = x ∧ y' = y ∧ Equivalent (F.openRight N) x y D D'

variable {F F' F'' : SpaceFoam ι}

omit [Finite ι] in
theorem IsLeftDirected.haveSameWords (hF : F.IsLeftDirected κ N) : HaveSameWords κ N F F :=
  ⟨rfl, fun φ φ' x y x' y' D D' hφ hφ' h h' => by
    refine (hφ'.trans hφ.symm).equivalent (φ := φ'.trans φ.symm) (hF.comp hφ) h ?_ _
    have h1 : (φ'.trans φ.symm).trans φ = φ' := Homeomorph.ext fun z => φ.apply_symm_apply _
    rwa [comp_comp, h1]⟩

namespace HaveSameWords

omit [Finite ι] in
theorem symm (h : HaveSameWords κ N F F') : HaveSameWords κ N F' F :=
  ⟨h.1.symm, fun φ φ' x y x' y' D D' hφ hφ' hD hD' => by
    obtain ⟨rfl, rfl, h1⟩ := h.2 φ' φ x' y' x y D' D hφ' hφ hD' hD
    exact ⟨rfl, rfl, h.1.symm ▸ h1.symm⟩⟩

theorem trans (h : HaveSameWords κ N F F') (h' : HaveSameWords κ N F' F'')
    (hF : F'.IsLeftDirected κ N) (hG : F'.IsGeneric) : HaveSameWords κ N F F'' :=
  ⟨h'.1.trans h.1, fun φ φ' x y x' y' D D' hφ hφ' hD hD' => by
    obtain ⟨ψ, hψ, -, -, -, hN, -⟩ := exists_isNatural hF hF hG hG one_pos
    obtain ⟨u, E, v, hE⟩ := hN.exists_reads (hF.comp hψ) (hG.comp hF hψ)
    obtain ⟨rfl, rfl, h1⟩ := h.2 φ ψ x y u v D E hφ hψ hD hE
    obtain ⟨rfl, rfl, h2⟩ := h'.2 ψ φ' u v x' y' E D' hψ hφ' hE hD'
    exact ⟨rfl, rfl, h1.trans (h.1 ▸ h2)⟩⟩

end HaveSameWords

/-- Foams that differ by a local move are read as equivalent words. -/
theorem IsLocalMove.haveSameWords (h : IsLocalMove κ F F') (hF : F.IsLeftDirected κ N)
    (hF' : F'.IsLeftDirected κ N) (hG : F.IsGeneric) (hG' : F'.IsGeneric) :
    HaveSameWords κ N F F' := by
  have h0 : F'.openRight N = F.openRight N := by
    obtain ⟨φ, A, p, a, b, K, hφ, -, -, hbox, -, -, -, hK, hgap, -⟩ :=
      h.exists_upright hF.smooth hF'.smooth
    have h1 : (1 : ℂ) ∉ K := fun h1 => by
      simpa using (hbox 1 (interior_subset (hK h1))).1
    rw [← openRight_comp hφ, ← openRight_comp (F := F) hφ]
    simp only [openRight, hgap _ 1 h1]
  obtain ⟨ψ, hψ, u, v, E, E', hE, hE', h1⟩ := h.exists_reads hF hF' hG hG'
  refine ⟨h0, fun φ φ' x y x' y' D D' hφ hφ' hD hD' => ?_⟩
  obtain ⟨rfl, rfl, h2⟩ := hF.haveSameWords.2 φ ψ x y u v D E hφ hψ hD hE
  obtain ⟨rfl, rfl, h3⟩ := hF'.haveSameWords.2 ψ φ' u v x' y' E' D' hψ hφ' hE' hD'
  exact ⟨rfl, rfl, (h2.trans h1).trans (h0 ▸ h3)⟩

/-- Foams that are joined by local moves are read as equivalent words. -/
theorem Joined.haveSameWords (h : Joined κ N F F') :
    (F.IsLeftDirected κ N ∧ F.IsGeneric ↔ F'.IsLeftDirected κ N ∧ F'.IsGeneric) ∧
      (F.IsLeftDirected κ N ∧ F.IsGeneric → HaveSameWords κ N F F') := by
  induction h with
  | rel F F' h =>
    exact ⟨iff_of_true h.1 h.2.1, fun _ => h.2.2.haveSameWords h.1.1 h.2.1.1 h.1.2 h.2.1.2⟩
  | refl F => exact ⟨Iff.rfl, fun h => h.1.haveSameWords⟩
  | symm F F' _ ih => exact ⟨ih.1.symm, fun h => (ih.2 (ih.1.2 h)).symm⟩
  | trans F F' F'' _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun h => (ih.2 h).trans (ih'.2 (ih.1.1 h)) (ih.1.1 h).1 (ih.1.1 h).2⟩

omit [Finite ι] in
/-- The cuts that are open on the right side stay when a foam is made smaller. -/
theorem IsLeftDirected.openRight_half (hF : F.IsLeftDirected κ N) :
    (F.move 2 0 2 0).openRight N = F.openRight N := by
  have h : ∀ k, 0 < (F.move 2 0 2 0).gap k 1 ↔ 0 < F.gap k 1 := fun k => by
    have h1 : Continuous fun t : ℝ => F.gap k ⟨max 1 t, 0⟩ := (hF.smooth k).continuous.comp
      (Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop : Continuous fun t : ℝ =>
        ((max 1 t, 0) : ℝ × ℝ)))
    have h2 : ∀ t : ℝ, F.gap k ⟨max 1 t, 0⟩ ≠ 0 := fun t =>
      hF.side k _ ((le_max_left 1 t).trans (le_abs_self _))
    have h3 : (F.move 2 0 2 0).gap k 1 = F.gap k ⟨max 1 2, 0⟩ := by
      simp [SpaceFoam.move, place]
    have h4 : F.gap k 1 = F.gap k ⟨max 1 1, 0⟩ := by
      rw [max_self]
      rfl
    rw [h3, h4]
    exact ⟨fun h => pos_of_ne_zero h1 h2 h 1, fun h => pos_of_ne_zero h1 h2 h 2⟩
  simp only [openRight, h]

omit [Finite ι] in
/-- An isotopy is made smaller. -/
theorem IsIsotopy.half {F : ℝ → SpaceFoam ι} (hF : IsIsotopy κ N F) :
    IsIsotopy κ N fun s => (F s).move 2 0 2 0 where
  isLeftDirected s := (hF.isLeftDirected s).move (by norm_num) (by norm_num)
  gap k := (hF.gap k).comp (contDiff_fst.prodMk (contDiff_place.comp contDiff_snd))
  dot i := contDiff_mk (((Complex.reCLM.contDiff.comp (hF.dot i)).sub contDiff_const).div_const _)
    (((Complex.imCLM.contDiff.comp (hF.dot i)).sub contDiff_const).div_const _)
  fixed s k z hz := hF.fixed s k _ (hz.imp (one_le_abs_mul_add (by norm_num))
    (one_le_abs_mul_add (by norm_num)))

/-- **Isotopic foams are read as equivalent words.** -/
theorem IsIsotopy.equivalent {F : ℝ → SpaceFoam ι} (hF : IsIsotopy κ N F) {x y x' y' : List ℕ}
    {D D' : List Layer} (h₀ : (F 0).Reads κ (-1) x D 1 y) (h₁ : (F 1).Reads κ (-1) x' D' 1 y') :
    x' = x ∧ y' = y ∧ Equivalent ((F 0).openRight N) x y D D' := by
  have hR₀ := h₀.half (hF.isLeftDirected 0)
  have hR₁ := h₁.half (hF.isLeftDirected 1)
  have hL := hF.half.isLeftDirected
  have hJ : Joined κ N ((F 0).move 2 0 2 0) ((F 1).move 2 0 2 0) :=
    IsIsotopy.joined (F := fun s => (F s).move 2 0 2 0) (r := 1 / 2) (by norm_num)
      (fun s k z hz => hF.fixed s k _ (by
        simp only [place, add_zero, abs_mul, abs_two]
        exact hz.imp (fun h => by linarith) fun h => by linarith)) hF.half (by norm_num)
      (hR₀.isGeneric (hL 0)) (hR₁.isGeneric (hL 1))
  rw [← (hF.isLeftDirected 0).openRight_half]
  exact (hJ.haveSameWords.2 ⟨hL 0, hR₀.isGeneric (hL 0)⟩).2 (.refl ℂ) (.refl ℂ) x y x' y' D D' .refl
    .refl hR₀ hR₁

end FoamCat.SpaceFoam
