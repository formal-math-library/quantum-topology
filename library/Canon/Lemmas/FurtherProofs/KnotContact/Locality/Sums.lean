/-
Parts of the differential that see only the common part of two knots.
-/
import Canon.Lemmas.ContactCurves.ConormalDGA.Classes
import Canon.Lemmas.ContactCurves.ConormalDGA.Weight
import Canon.Lemmas.InstantonFloer.TransportCompose
import Canon.Lemmas.KnotContact.BoundaryOrder.ClassSum
import Canon.Lemmas.KnotContact.BoundaryOrder.Words
import Canon.Lemmas.KnotContact.WeightUnique
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Copies

/-!
# Sums of discs over the common part of two knots

The differential of a chord is a sum over classes of discs.  It splits into parts, by any property
of the classes.  If two knots agree over an open part of space, then the parts that come from the
discs there are equal.

## Main results

* `KnotContact.IsSumOverClasses.exists_add`: the parts of a sum.
* `KnotContact.IsSumOverClasses.lift_carry_eq`: equal parts for two knots.
-/

open ComplementaryLemmas (lineWord)
open Set

noncomputable section

namespace KnotContact

/-- A sum over classes is the sum of two parts, over the classes with a property and without it. -/
theorem IsSumOverClasses.exists_add {Disc A : Type*} [Semiring A] [Algebra Coefficient A]
    {counted : Disc → Prop} {same : Disc → Disc → Prop} {value : Disc → ℤˣ → (Fin 3 → ℤ) → Prop}
    {word : Disc → A} {x : A} (h : IsSumOverClasses counted same value word x) (P : Disc → Prop)
    (hP : ∀ D E, same D E → (P D ↔ P E)) :
    ∃ y z, x = y + z ∧ IsSumOverClasses (fun D => counted D ∧ P D) same value word y ∧
      IsSumOverClasses (fun D => counted D ∧ ¬P D) same value word z := by
  classical
  obtain ⟨n, D, σ, m, hD, hinj, hall, rfl⟩ := h
  let g (i : Fin n) : A :=
    (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm (m i)) (σ i : ℤ) : Coefficient) •
      word (D i)
  have key (Q : Disc → Prop) (hQ : ∀ D E, same D E → (Q D ↔ Q E)) :
      IsSumOverClasses (fun D => counted D ∧ Q D) same value word (∑ i with Q (D i), g i) := by
    let φ := Fintype.equivFin {i // Q (D i)}
    refine ⟨_, fun i => D (φ.symm i).1, fun i => σ (φ.symm i).1, fun i => m (φ.symm i).1,
      fun i => ⟨⟨(hD _).1, (φ.symm i).2⟩, (hD _).2⟩,
      fun i j hij => φ.symm.injective (Subtype.ext (hinj _ _ hij)), fun E hE => ?_, ?_⟩
    · obtain ⟨i, hi, hv⟩ := hall E hE.1
      refine ⟨φ ⟨i, (hQ _ _ hi).2 hE.2⟩, ?_⟩
      dsimp only
      rw [φ.symm_apply_apply]
      exact ⟨hi, hv⟩
    · rw [Finset.sum_subtype (p := fun i => Q (D i)) _ (fun i => by simp)]
      exact (φ.symm.sum_comp fun i => g i.1).symm
  refine ⟨_, _, ?_, key P hP, key (fun D => ¬P D) fun D E hDE => not_congr (hP D E hDE)⟩
  convert (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => P (D i)) g).symm

variable {U : Set Space} {K K' : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}

/-- The sign of a disc is unique. -/
theorem ConeDisc.HasFramedSign.eq {D : ConeDisc K J}
    {cap : ∀ c : ReebChord K, FramedCapping J c} {σ σ' : ℤˣ} (h : D.HasFramedSign cap σ)
    (h' : D.HasFramedSign cap σ') : σ = σ' := by
  obtain ⟨⟨Q, hQ⟩, h⟩ := h
  obtain ⟨ε₀, hε₀, h1⟩ := h Q hQ
  obtain ⟨ε₁, hε₁, h2⟩ := h'.2 Q hQ
  obtain ⟨ε, hε⟩ := exists_between (lt_min hε₀ hε₁)
  obtain ⟨⟨Φ, hΦ⟩, h3⟩ := h1 ε ⟨hε.1, hε.2.trans_le (min_le_left ..)⟩
  exact Units.ext ((h3 Φ hΦ).eq_sign ((h2 ε ⟨hε.1, hε.2.trans_le (min_le_right ..)⟩).2 Φ hΦ))

open ContactCurves.ConormalDGA in
/-- **Discs over the common part of two knots are counted alike.** -/
theorem IsSumOverClasses.lift_carry_eq {B : Type*} [Ring B] [Algebra Coefficient B]
    (h : AgreesOver U K K') (h' : AgreesOver U K' K) {N N' : ℝ → Space}
    {hN : IsSeifertNormal K N} {hN' : IsSeifertNormal K' N'}
    {cap : ∀ c : ReebChord K, FramedCapping J c} {cap' : ∀ c : ReebChord K', FramedCapping J c}
    (hcap : ∀ c (hc : c.IsOver U), (cap' (c.carry h hc)).toEndOperator = (cap c).toEndOperator)
    {path : ∀ c : ReebChord K, FramedPath K N c} {path' : ∀ c : ReebChord K', FramedPath K' N' c}
    {counted : ConeDisc K J → Prop} {counted' : ConeDisc K' J → Prop}
    (hU : ∀ D, counted D → D.IsOver U) (hU' : ∀ D, counted' D → D.IsOver U)
    (hcounted : ∀ D (hD : D.IsOver U), counted' (D.carry h hD) ↔ counted D)
    (hweight : ∀ D (hD : D.IsOver U), counted D → ∀ m,
      D.HasFramedWeight hN path m → (D.carry h hD).HasFramedWeight hN' path' m)
    {f : ReebChord K → B} {f' : ReebChord K' → B}
    (hf : ∀ D (hD : D.IsOver U), counted D → ∀ i,
      f' ((D.negative i).carry h (hD.negative i)) = f (D.negative i))
    {x : FreeAlgebra Coefficient (ReebChord K)} {x' : FreeAlgebra Coefficient (ReebChord K')}
    (hx : IsSumOverClasses counted ConeDisc.IsSame
      (fun D σ m => D.HasFramedSign cap σ ∧ D.HasFramedWeight hN path m) lineWord x)
    (hx' : IsSumOverClasses counted' ConeDisc.IsSame
      (fun D σ m => D.HasFramedSign cap' σ ∧ D.HasFramedWeight hN' path' m) lineWord x') :
    FreeAlgebra.lift Coefficient f x = FreeAlgebra.lift Coefficient f' x' := by
  obtain ⟨n, D, σ, m, hD, hinj, hall, rfl⟩ := hx
  obtain ⟨n', D', σ', m', hD', hinj', hall', rfl⟩ := hx'
  have hO (i : Fin n) := hU _ (hD i).1
  have hword (i : Fin n) : FreeAlgebra.lift Coefficient f (lineWord (D i)) =
      FreeAlgebra.lift Coefficient f' (lineWord ((D i).carry h (hO i))) := by
    simp only [lineWord, map_list_prod, List.map_ofFn]
    refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
    exact (FreeAlgebra.lift_ι_apply ..).trans
      ((hf _ (hO i) (hD i).1 j).symm.trans (FreeAlgebra.lift_ι_apply f' _).symm)
  have key := sum_classes_eq (V := ℤˣ × (Fin 3 → ℤ)) (counted := counted')
    (same := ConeDisc.IsSame)
    (value := fun D v => D.HasFramedSign cap' v.1 ∧ D.HasFramedWeight hN' path' v.2) isSame_trans
    (fun h h' => Prod.ext (h.1.eq h'.1) (hasFramedWeight_eq _ h.2 h'.2))
    (fun v D => (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm v.2) (v.1 : ℤ) :
      Coefficient) • FreeAlgebra.lift Coefficient f' (lineWord D))
    (fun v h => by rw [ComplementaryLemmas.lineWord_eq_of_isSame h])
    (D := fun i => (D i).carry h (hO i)) (D' := D') (v := fun i => (σ i, m i))
    (v' := fun j => (σ' j, m' j))
    (fun i => ⟨(hcounted _ _).2 (hD i).1, ((D i).hasSign_carry h (hO i) hcap _).2 (hD i).2.1,
      hweight _ (hO i) (hD i).1 _ (hD i).2.2⟩) (fun j => (hD' j).1)
    (fun i j hij => hinj i j (((D i).isSame_carry h (hO i) (D j) (hO j)).1 hij)) hinj'
    (fun E hE => ?_) fun E hE => ?_
  · simpa only [map_sum, map_smul, hword] using key
  · let E₀ : ConeDisc K J := E.carry h' (hU' E hE)
    have hE₀ : E₀.IsOver U := E.isOver_carry h' (hU' E hE)
    have hc : counted E₀ := (hcounted _ hE₀).1 hE
    obtain ⟨i, hi, h1, h2⟩ := hall E₀ hc
    exact ⟨i, ((D i).isSame_carry h (hO i) E₀ hE₀).2 hi, (E₀.hasSign_carry h hE₀ hcap _).2 h1,
      hweight _ hE₀ hc _ h2⟩
  · exact hall' E hE

end KnotContact

end
