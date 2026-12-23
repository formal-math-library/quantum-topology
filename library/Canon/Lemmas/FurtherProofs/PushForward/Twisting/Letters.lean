/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.SurfaceTube
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.WordClasses

/-!
# The holonomies of a surface as words

A flat connection of a surface, read at the first base point, is given by letters: the holonomies
of the handles, of the incoming circles, and of the outgoing circles carried to the first base
point.  The first outgoing holonomy, moved in the direction of a small element of the Lie algebra,
is a word in them.  By the relation of the surface the outgoing words have the same class in degree
three as the incoming letters.

## Main definitions

* `FurtherProofs.PushForward.LetterSpace`: letters and a small element of the Lie algebra.
* `FurtherProofs.PushForward.inWord`, `outWord`: the holonomies of the circles.

## Main results

* `FurtherProofs.PushForward.isNullFamily_words`: their classes agree.
-/

noncomputable section

open Topology KTheory KTheory.ConjugationTwisting AngleCocycle
open scoped Matrix.Norms.L2Operator unitInterval

namespace FurtherProofs.PushForward

attribute [local instance high] SemigroupAction.toSMul MulAction.toSemigroupAction

section letters

variable {G : Type*} [Group G] {g p m : ℕ}

/-- The letters of a connection: the holonomies of the handles, of the incoming circles and of the
outgoing ones after the first, at the first base point. -/
def letters (x : SurfaceConnection G g p m) : SurfaceSlot g p m → Conjugation G :=
  Sum.elim (fun i => Conjugation.mk (x.transport (.inl i))) (Sum.elim
    (fun j => Conjugation.mk (x.transport (.inr (.inl j)))) fun k => Conjugation.mk
      (x.transport (.inr (.inr k)) * x.tailHolonomy k * (x.transport (.inr (.inr k)))⁻¹))

/-- The connection with given letters and trivial transports to the outgoing circles. -/
def ofLetters (a : SurfaceSlot g p m → Conjugation G) : SurfaceConnection G g p m :=
  (Sum.elim (fun i => (a (.inl i)).out) (Sum.elim (fun j => (a (.inr (.inl j))).out) 1),
    fun k => (a (.inr (.inr k))).out)

/-- The first outgoing holonomy depends on the letters only. -/
theorem headHolonomy_ofLetters (x : SurfaceConnection G g p m) :
    (ofLetters (letters x)).headHolonomy = x.headHolonomy := by
  have h : ∀ k, (ofLetters (letters x)).transport (.inr (.inr k)) *
      (ofLetters (letters x)).tailHolonomy k *
        ((ofLetters (letters x)).transport (.inr (.inr k)))⁻¹ =
      x.transport (.inr (.inr k)) * x.tailHolonomy k * (x.transport (.inr (.inr k)))⁻¹ :=
    fun k => by
      change 1 * _ * 1⁻¹ = _
      rw [one_mul, inv_one, mul_one]
      rfl
  rw [SurfaceConnection.headHolonomy, SurfaceConnection.headHolonomy]
  simp only [h]
  rfl

/-- The gauge transformation at the first base point conjugates the letters. -/
theorem letters_smul (u : Fin (m + 1) → G) (x : SurfaceConnection G g p m) :
    letters (u • x) = u 0 • letters x := by
  funext s
  rcases s with i | j | k
  · rfl
  · rfl
  · change u 0 * x.transport (.inr (.inr k)) * (u k.succ)⁻¹ *
        (u k.succ * x.tailHolonomy k * (u k.succ)⁻¹) *
        (u 0 * x.transport (.inr (.inr k)) * (u k.succ)⁻¹)⁻¹ =
      u 0 * (x.transport (.inr (.inr k)) * x.tailHolonomy k * (x.transport (.inr (.inr k)))⁻¹) *
        (u 0)⁻¹
    group

/-- Conjugation of the letters. -/
theorem ofLetters_smul (u : G) (a : SurfaceSlot g p m → Conjugation G) :
    ofLetters (u • a) = (fun _ => u : Fin (m + 1) → G) • ofLetters a := by
  refine Prod.ext (funext fun s => ?_) rfl
  rcases s with i | j | k
  · rfl
  · rfl
  · change (1 : G) = u * 1 * u⁻¹
    group

variable [TopologicalSpace G]

/-- The letters depend continuously on the connection. -/
theorem continuous_letters [IsTopologicalGroup G] :
    Continuous (letters : SurfaceConnection G g p m → SurfaceSlot g p m → Conjugation G) := by
  have ht : ∀ s, Continuous fun x : SurfaceConnection G g p m => x.transport s := fun s =>
    (continuous_apply s).comp continuous_fst
  have hd : ∀ k, Continuous fun x : SurfaceConnection G g p m => x.tailHolonomy k := fun k =>
    (continuous_apply k).comp continuous_snd
  refine continuous_pi fun s => ?_
  rcases s with i | j | k
  exacts [ht _, ht _, ((ht _).mul (hd _)).mul (ht _).inv]

/-- The connection depends continuously on its letters. -/
theorem continuous_ofLetters :
    Continuous (ofLetters : (SurfaceSlot g p m → Conjugation G) → SurfaceConnection G g p m) := by
  refine Continuous.prodMk (continuous_pi fun s => ?_) (continuous_pi fun k => continuous_apply _)
  rcases s with i | j | k
  exacts [continuous_apply _, continuous_apply _, continuous_const]

variable {D : Type*} [TopologicalSpace D] [MulAction G D] [IsTopologicalGroup G]

variable (G g p m D) in
/-- The letters of a connection, and a parameter. -/
abbrev LetterSpace : Type _ :=
  (SurfaceSlot g p m → Conjugation G) × D

/-- The holonomy of an incoming circle. -/
def inWord (j : Fin p) : EquivariantMap G (LetterSpace G g p m D) (Conjugation G) :=
  ⟨⟨fun x => x.1 (.inr (.inl j)), (continuous_apply _).comp continuous_fst⟩, fun _ _ => rfl⟩

variable (E : EquivariantMap G D (Conjugation G))

/-- The holonomy of the first outgoing circle times a factor that depends on the parameter. -/
def headWord : EquivariantMap G (LetterSpace G g p m D) (Conjugation G) :=
  ⟨⟨fun x => Conjugation.mk ((ofLetters x.1).headHolonomy * (E.1 x.2).out),
    Continuous.mul (M := G) (SurfaceConnection.continuous_headHolonomy.comp
      (continuous_ofLetters.comp continuous_fst)) (E.1.continuous.comp continuous_snd)⟩,
    fun u x => by
    change (ofLetters (u • x.1)).headHolonomy * (E.1 (u • x.2)).out =
      u * ((ofLetters x.1).headHolonomy * (E.1 x.2).out) * u⁻¹
    have h : (E.1 (u • x.2)).out = u * (E.1 x.2).out * u⁻¹ := E.2 u x.2
    rw [h, ofLetters_smul, SurfaceConnection.headHolonomy_smul]
    group⟩

/-- The holonomy of an outgoing circle, at the first base point. -/
def outWord : Fin (m + 1) → EquivariantMap G (LetterSpace G g p m D) (Conjugation G) :=
  Fin.cons (headWord E) fun k =>
    ⟨⟨fun x => x.1 (.inr (.inr k)), (continuous_apply _).comp continuous_fst⟩, fun _ _ => rfl⟩

end letters

variable {G D ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] [TopologicalSpace D]
  [CompactSpace D] [T2Space D] [MulAction G D] {g p m : ℕ} [Fintype ι] {U : ι → Set G}
  {c : ι → ι → ι → G → UnitAddCircle}

/-- **The relation of a surface in degree three**: the outgoing words have the class of the incoming
ones, if the factor is homotopic to one. -/
theorem isNullFamily_words (E : EquivariantMap G D (Conjugation G))
    (hE : ContinuousMap.Homotopic (X := D) (Y := G) E.1 1) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ y, ∃ i, y ∈ U i) (hc : IsCocycle₂ U c) :
    IsNullFamily U c (L := Fin p ⊕ Fin (m + 1)) (X := LetterSpace G g p m D) (Sum.elim
      (fun j => (inWord j).1) fun i => (outWord E i).1) (Sum.elim 1 (-1)) := by
  have : CompactSpace (Conjugation G) := inferInstanceAs (CompactSpace G)
  refine isNullFamily_of_forall_hom hU hcov hc fun A _ Φ hΦ => ?_
  let a : SurfaceSlot g p m → C(LetterSpace G g p m D, G) := fun s =>
    ⟨fun x => x.1 s, (continuous_apply s).comp continuous_fst⟩
  let e : C(LetterSpace G g p m D, G) := (E.1 : C(D, G)).comp ⟨Prod.snd, continuous_snd⟩
  have he : Φ e = 1 := by
    rw [← map_one Φ]
    exact hΦ _ _ (hE.comp (.refl _))
  let w : C(LetterSpace G g p m D, G) :=
    ((List.ofFn fun i : Fin g => a (.inl (.inl i)) * a (.inl (.inr i)) *
          (a (.inl (.inl i)))⁻¹ * (a (.inl (.inr i)))⁻¹).prod *
        (List.ofFn fun j : Fin p => (a (.inr (.inl j)))⁻¹).prod)⁻¹ *
      ((List.ofFn fun k : Fin m => a (.inr (.inr k))).prod)⁻¹
  have hw : ((headWord E).1 : C(LetterSpace G g p m D, G)) = w * e := by
    refine ContinuousMap.ext fun x => ?_
    let ev : C(LetterSpace G g p m D, G) →* G := MonoidHom.mk' (fun f => f x) fun _ _ => rfl
    change (ofLetters x.1).headHolonomy * (E.1 x.2).out = ev w * (E.1 x.2).out
    simp only [w, map_mul, map_inv, map_list_prod, List.map_ofFn]
    have h : ∀ k : Fin m, (ofLetters x.1).transport (.inr (.inr k)) *
        (ofLetters x.1).tailHolonomy k * ((ofLetters x.1).transport (.inr (.inr k)))⁻¹ =
        x.1 (.inr (.inr k)) := fun k => by
      change 1 * _ * 1⁻¹ = _
      rw [one_mul, inv_one, mul_one]
      rfl
    rw [SurfaceConnection.headHolonomy]
    simp only [h]
    rfl
  have hc' : ∀ x y : A, x * y * x⁻¹ * y⁻¹ = 1 := fun x y => by
    rw [mul_comm x y, mul_inv_cancel_right, mul_inv_cancel]
  have hw' : Φ (headWord E).1 = (∏ j : Fin p, Φ (a (.inr (.inl j)))) *
      (∏ k : Fin m, Φ (a (.inr (.inr k))))⁻¹ := by
    refine (congrArg Φ hw).trans ?_
    simp only [w, map_mul, map_inv, map_list_prod, List.map_ofFn, he, mul_one, List.prod_ofFn,
      Function.comp_def, hc', Finset.prod_const_one, one_mul, Finset.prod_inv_distrib, inv_inv]
  rw [Fintype.prod_sum_type, Fin.prod_univ_succ]
  change (∏ j : Fin p, Φ (a (.inr (.inl j))) ^ (1 : ℤ)) * (Φ (headWord E).1 ^ (-1 : ℤ) *
    ∏ k : Fin m, Φ (a (.inr (.inr k))) ^ (-1 : ℤ)) = 1
  simp only [hw', zpow_one, zpow_neg, mul_inv, inv_inv, Finset.prod_inv_distrib]
  group

end FurtherProofs.PushForward
