import Canon.Lemmas.Links2.Proofs.Braid.SingularWord
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.CancellingLayers

/-!
# Functions of layers of finite order are Vassiliev invariants of braids

A list of `Canon.BraidWord.Layer m` whose layers are blank or crossings of two neighbouring strands
with a real coefficient stands for a singular braid: a positive coefficient is a positive crossing,
a negative one a negative crossing and zero is a double point. A function of such lists that is
induced by a function of braids has order at most `k` in the sense of
`Canon.BraidWord.Layer.HasOrder` exactly when that function is a Vassiliev invariant of order at
most `k`, in the sense of `Braid.IsVassilievOn`, on the braids with each permutation.

## Main results

* `Published2.Links.Braid.layersBraid_ofWord`: the braid of the layers of a braid word.
* `Published2.Links.Braid.altSum_eq_skeinExtension`: the alternating sum over the resolutions of a
  list of layers is the extension by the skein relation.
* `Published2.Links.Braid.hasOrder_iff`: the orders agree.
-/

noncomputable section

namespace Published2.Links.Braid

open _root_.Braid (SingularBraidMonoid skeinExtension IsVassilievOn)
open _root_.Braid.SingularBraidMonoid (ofBraid τ)
open _root_.Braid.BraidGroup (σ)
open Canon.BraidWord (Layer)
open Canon.BraidWord.Layer (IsSigned IsValid HasOrder altSum zeros coeff withCoeff)

variable {m : ℕ}

/-- The braid of one layer: trivial for a blank layer, and a crossing with the sign of the
coefficient otherwise. -/
def layerBraid : Layer m → _root_.Braid.BraidGroup m
  | none => 1
  | some (i, c) => if 0 < c then σ i else (σ i)⁻¹

/-- The braid of a layer with coefficient `-1`. -/
private theorem layerBraid_neg_one (i : Fin (m - 1)) :
    layerBraid (some (i, -1)) = (σ i)⁻¹ :=
  if_neg (by norm_num)

/-- The braid of a layer with coefficient `1`. -/
private theorem layerBraid_one (i : Fin (m - 1)) : layerBraid (some (i, 1)) = σ i :=
  if_pos one_pos

/-- The braid of a list of layers: the product of the braids of its layers. It is meant for lists
without double points, that is, without the coefficient zero. -/
def layersBraid (w : List (Layer m)) : _root_.Braid.BraidGroup m :=
  (w.map layerBraid).prod

/-- The singular braid of one layer: a layer with coefficient zero is a double point, and every
other one is a braid. -/
def layerSingular : Layer m → SingularBraidMonoid m
  | none => 1
  | some (i, c) => if c = 0 then τ i else ofBraid m (layerBraid (some (i, c)))

/-- The singular braid of a list of layers: the product of the singular braids of its layers. -/
def layersSingular (w : List (Layer m)) : SingularBraidMonoid m :=
  (w.map layerSingular).prod

/-- The braid of the layers of a braid word is the braid of the word. -/
theorem layersBraid_ofWord (w : Canon.BraidWord m) :
    Bridge.Braid.groupEquiv m (layersBraid (Canon.BraidWord.Layer.ofWord w)) =
      Canon.BraidGroup.ofWord w := by
  induction w with
  | nil => simp [layersBraid, Canon.BraidWord.Layer.ofWord]
  | cons l w ih =>
    obtain ⟨i, _ | _⟩ := l <;>
      simpa [layersBraid, Canon.BraidWord.Layer.ofWord, layerBraid_neg_one, layerBraid_one] using ih

/-- The number of double points of the singular braid of a list of layers is the number of
coefficients that are zero. -/
theorem doublePoints_layersSingular (w : List (Layer m)) :
    (layersSingular w).doublePoints = zeros w := by
  induction w with
  | nil => simp [layersSingular, zeros]
  | cons l w ih =>
    have h : layersSingular (l :: w) = layerSingular l * layersSingular w := by
      simp [layersSingular]
    rw [h, SingularBraidMonoid.doublePoints_mul, ih]
    obtain _ | ⟨i, c⟩ := l
    · simp [layerSingular, zeros, coeff]
    · by_cases hc : c = 0 <;> simp [layerSingular, zeros, coeff, hc, add_comm]

variable {A : Type*} [AddCommGroup A]

/-- **The alternating sum is the extension by the skein relation.** If `f` takes the value of `V` at
the braid of every list of layers with coefficients `±1`, then its alternating sum over the
resolutions of a list of layers is the extension of `V` at the singular braid of the list. -/
theorem altSum_eq_skeinExtension {f : List (Layer m) → A} {V : _root_.Braid.BraidGroup m → A}
    (hf : ∀ w, IsSigned w → f w = V (layersBraid w)) {w : List (Layer m)} (hw : IsValid w) :
    altSum f w = skeinExtension V (layersSingular w) := by
  induction w generalizing f V with
  | nil =>
    rw [altSum, hf [] (by simp [IsSigned]), layersSingular, List.map_nil, List.prod_nil,
      ← map_one (ofBraid m), _root_.Braid.skeinExtension_ofBraid]
    simp [layersBraid]
  | cons l w ih =>
    have hw' : IsValid w := fun l hl => hw l (List.mem_cons_of_mem _ hl)
    have key : ∀ l' : Layer m, |coeff l'| = 1 → altSum (fun v => f (l' :: v)) w =
        skeinExtension V (ofBraid m (layerBraid l') * layersSingular w) := fun l' hl' => by
      rw [_root_.Braid.skeinExtension_ofBraid_mul]
      refine ih (fun v hv => ?_) hw'
      rw [hf _ (by simpa [IsSigned, hl'] using hv)]
      simp [layersBraid]
    have hcons : layersSingular (l :: w) = layerSingular l * layersSingular w := by
      simp [layersSingular]
    rw [hcons, altSum]
    split_ifs with h0
    · obtain _ | ⟨i, c⟩ := l
      · simp [coeff] at h0
      · obtain rfl : c = 0 := h0
        have hτ := _root_.Braid.skeinExtension_mul_τ_mul V 1 (layersSingular w) i
        rw [one_mul, one_mul, one_mul] at hτ
        rw [key _ (by simp [coeff, withCoeff]), key _ (by simp [coeff, withCoeff])]
        simpa [layerSingular, layerBraid_neg_one, layerBraid_one, withCoeff] using hτ.symm
    · rw [key l ((hw l List.mem_cons_self).resolve_right h0)]
      obtain _ | ⟨i, c⟩ := l
      · simp [layerBraid, layerSingular]
      · have hc : c ≠ 0 := h0
        simp [layerSingular, hc]

/-- Every singular braid is given by a list of layers with coefficients `±1` and zero. -/
theorem exists_layersSingular_eq (x : SingularBraidMonoid m) :
    ∃ w : List (Layer m), IsValid w ∧ layersSingular w = x := by
  obtain ⟨u, rfl⟩ := singularBraid_surjective m x
  refine ⟨u.map fun l => some (l.1, match l.2 with
    | some true => 1
    | some false => -1
    | none => 0), fun l hl => ?_, ?_⟩
  · obtain ⟨⟨i, _ | _ | _⟩, -, rfl⟩ := List.mem_map.1 hl <;> simp [coeff]
  · rw [layersSingular, singularBraid, List.map_map]
    congr 2
    funext l
    obtain ⟨i, _ | _ | _⟩ := l <;>
      simp [layerSingular, layerBraid_neg_one, layerBraid_one, singularLetter]

/-- **The orders agree.** Let the function `f` of lists of layers take, on every list with
coefficients `±1`, the value of the function `V` at the braid of the list. Then `f` has order at
most `k` in the sense of `Canon.BraidWord.Layer.HasOrder` exactly when `V` is a Vassiliev invariant
of order at most `k` in the sense of `Braid.IsVassilievOn` on the braids with each permutation. -/
theorem hasOrder_iff (k : ℕ) {f : List (Layer m) → A} {V : _root_.Braid.BraidGroup m → A}
    (hf : ∀ w, IsSigned w → f w = V (layersBraid w)) :
    HasOrder k f ↔ ∀ π : Equiv.Perm (Fin m), IsVassilievOn π k V := by
  constructor
  · intro h π x _ hk
    obtain ⟨w, hw, rfl⟩ := exists_layersSingular_eq x
    rw [← altSum_eq_skeinExtension hf hw]
    exact h w hw (by rwa [← doublePoints_layersSingular])
  · intro h w hw hk
    rw [altSum_eq_skeinExtension hf hw]
    exact h _ _ rfl (by rwa [doublePoints_layersSingular])

end Published2.Links.Braid
