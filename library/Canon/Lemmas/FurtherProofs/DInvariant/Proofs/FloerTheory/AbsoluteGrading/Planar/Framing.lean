import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.Homology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Planar.Lift

/-!
# The framing of a planar element

A side `k` and its opposite are joined by the word `sideConn k`.  A planar element `x` with braid
`β` and permutation `π` conjugates the side `k` to the side `π k` by a word `U k` in the sides,
and the powers of the sides in these words are fixed, up to opposite amounts on the two sides of
a circle, by the image of the joining word: `x (sideConn k) = U k * sideConn (π k) * (U k')⁻¹`.
So the total exponent of the words is defined, it is additive, and with the exponent sum of the
braid it gives the planar value `(S - 2 e) / 4`.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsFraming x U`: the words frame the element.
* `FloerTheory.AbsoluteGrading.planarValue x`: the planar value.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_isFraming`: every planar element is
  framed.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.planarValue_eq`: the value of any framing.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.planarValue_mul`: it is additive. -/

open FreeGroup hiding map_mul map_inv map_one

open Braid FiniteTypeFoundations.MoritaCore
  FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore

open FurtherProofs.DInvariant.Surface.Johnson (genA genB wordStabilizer)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

variable {g : ℕ}

/-- The word that joins the opposite side to a side. -/
def sideConn (k : Fin (g * 2)) : FreeGroup (Fin g ⊕ Fin g) :=
  if (finProdFinEquiv.symm k).2 = 0 then (genB (finProdFinEquiv.symm k).1)⁻¹
  else genB (finProdFinEquiv.symm k).1

@[simp] theorem sideConn_sideA (i : Fin g) : sideConn (sideA i) = (genB i)⁻¹ := by
  rw [sideConn, symm_sideA, if_pos rfl]

@[simp] theorem sideConn_sideB (i : Fin g) : sideConn (sideB i) = genB i := by
  rw [sideConn, symm_sideB, if_neg Fin.zero_ne_one.symm]

/-- The joining word of the opposite side. -/
theorem sideConn_sideFlip (k : Fin (g * 2)) : sideConn (sideFlip g k) = (sideConn k)⁻¹ := by
  obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k <;>
    simp [sideFlip_sideA, sideFlip_sideB]

/-- Each side is the opposite one, moved along the joining word and reversed. -/
theorem sideWord_eq_conn (k : Fin (g * 2)) :
    sideWord k = sideConn k * (sideWord (sideFlip g k))⁻¹ * (sideConn k)⁻¹ := by
  obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k <;>
    simp [sideFlip_sideA, sideFlip_sideB, mul_assoc]

/-- The opposite of the opposite side. -/
@[simp] theorem sideFlip_sideFlip (k : Fin (g * 2)) : sideFlip g (sideFlip g k) = k := by
  obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k <;>
    simp [sideFlip_sideA, sideFlip_sideB]

/-! ### Classes -/

/-- The classes of the words in the sides lie in the span of the first generators. -/
theorem cl_sideHom_inr (u : FreeGroup (Fin (g * 2))) (i : Fin g) :
    cl (sideHom g u) (.inr i) = 0 := by
  induction u using FreeGroup.induction_on with
  | C1 => simp
  | of k =>
    obtain ⟨j, rfl | rfl⟩ := exists_eq_sideA_or_sideB k <;> simp [genA, genB]
  | inv_of k hk => rw [map_inv, cl_inv, Pi.neg_apply, hk, neg_zero]
  | mul u v hu hv => rw [map_mul, cl_mul, Pi.add_apply, hu, hv, add_zero]

/-- The class of an opposite side. -/
theorem cl_sideWord_sideFlip (k : Fin (g * 2)) :
    cl (sideWord (sideFlip g k)) = -cl (sideWord k) := by
  obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k <;>
    simp [sideFlip_sideA, sideFlip_sideB]

/-- Opposite classes belong to opposite sides. -/
theorem eq_sideFlip_of_cl_eq_neg {k k' : Fin (g * 2)}
    (h : cl (sideWord k') = -cl (sideWord k)) : k' = sideFlip g k := by
  obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k <;>
    obtain ⟨j, rfl | rfl⟩ := exists_eq_sideA_or_sideB k' <;>
    rcases eq_or_ne j i with rfl | hne <;>
    have he := congrFun h (.inl j) <;>
    simp [sideFlip_sideA, sideFlip_sideB, genA, genB, *] at he ⊢

/-- The class of a side is not zero. -/
theorem zsmul_cl_sideWord_eq_zero {k : Fin (g * 2)} {a : ℤ} (h : a • cl (sideWord k) = 0) :
    a = 0 := by
  obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k <;>
    simpa [genA, genB] using congrFun h (.inl i)

/-- The class of a power of a side. -/
theorem cl_sideHom_zpow (k : Fin (g * 2)) (a : ℤ) :
    cl (sideHom g (of k ^ a)) = a • cl (sideWord k) := by
  simp [cl, freeClass, toAdd_zpow]

/-- A word that commutes with a side is a power of it. -/
theorem exists_eq_zpow_of_commute_sideWord {z : FreeGroup (Fin g ⊕ Fin g)} {k : Fin (g * 2)}
    (h : Commute z (sideWord k)) : ∃ m : ℤ, z = sideWord k ^ m := by
  obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k
  · rw [sideWord_sideA] at h ⊢
    obtain ⟨m, hm⟩ := exists_eq_zpow_of_commute_of h
    exact ⟨m, hm⟩
  · have hc : Commute ((genB i)⁻¹ * z * genB i) (genA i)⁻¹ := by
      show _ * _ = _ * _
      calc (genB i)⁻¹ * z * genB i * (genA i)⁻¹
          = (genB i)⁻¹ * (z * sideWord (sideB i)) * genB i := by rw [sideWord_sideB]; group
        _ = (genB i)⁻¹ * (sideWord (sideB i) * z) * genB i := by rw [h.eq]
        _ = (genA i)⁻¹ * ((genB i)⁻¹ * z * genB i) := by rw [sideWord_sideB]; group
    obtain ⟨m, hm⟩ := exists_eq_zpow_of_commute_of (Commute.inv_right_iff.1 hc)
    refine ⟨-m, ?_⟩
    have e : (genB i)⁻¹ * z * genB i = genA i ^ m := hm
    rw [sideWord_sideB, conj_zpow, inv_zpow, zpow_neg, inv_inv, ← e]
    group

/-! ### The permutation of a planar element -/

/-- The permutation of the sides by a planar element. -/
def planarPerm (g : ℕ) : planarStabilizer g →* Equiv.Perm (Fin (g * 2)) :=
  (BraidGroup.toPerm (g * 2)).comp (planarBraid g)

/-- The class of the image of a side is that of the side at its place. -/
theorem cl_apply_sideWord (x : planarStabilizer g) (k : Fin (g * 2)) :
    cl (((x : wordStabilizer g) : Aut g) (sideWord k)) = cl (sideWord (planarPerm g x k)) := by
  obtain ⟨u, hu⟩ := isConj_iff.1 (isConj_artinRepresentation_of (planarBraid g x) k)
  rw [← sideHom_of, planarBraid_spec, ← hu]
  simp [planarPerm]

/-- **The permutation commutes with the exchange of opposite sides.** -/
theorem planarPerm_sideFlip (x : planarStabilizer g) (k : Fin (g * 2)) :
    planarPerm g x (sideFlip g k) = sideFlip g (planarPerm g x k) := by
  refine eq_sideFlip_of_cl_eq_neg ?_
  rw [← cl_apply_sideWord, ← cl_apply_sideWord, sideWord_eq_conn k]
  simp

/-- The braid of an element that is known on the sides. -/
theorem planarBraid_eq_of_forall {x : planarStabilizer g} {β : BraidGroup (g * 2)}
    (h : ∀ k, ((x : wordStabilizer g) : Aut g) (sideWord k) =
      sideHom g (artinRepresentation (g * 2) β (of k))) : planarBraid g x = β := by
  refine artinRepresentation_eq_iff.1 fun y => sideHom_injective ?_
  rw [← planarBraid_spec]
  exact DFunLike.congr_fun (f := ((x : wordStabilizer g) : Aut g).toMonoidHom.comp (sideHom g))
    (g := (sideHom g).comp (artinRepresentation (g * 2) β).toMonoidHom)
    (ext_hom _ _ fun k => by simp [h]) y

/-! ### Framings -/

/-- The words `U` frame the planar element `x`. -/
structure IsFraming (x : planarStabilizer g) (U : Fin (g * 2) → FreeGroup (Fin (g * 2))) :
    Prop where
  /-- Each side goes to the conjugate of the side at its place by its word. -/
  artin_eq : ∀ k, artinRepresentation (g * 2) (planarBraid g x) (of k) =
    U k * of (planarPerm g x k) * (U k)⁻¹
  /-- The joining words go to the joining words between the words. -/
  conn_eq : ∀ k, ((x : wordStabilizer g) : Aut g) (sideConn k) =
    sideHom g (U k) * sideConn (planarPerm g x k) * (sideHom g (U (sideFlip g k)))⁻¹

/-- The framing of a product. -/
theorem IsFraming.mul {x x' : planarStabilizer g} {U U' : Fin (g * 2) → FreeGroup (Fin (g * 2))}
    (h : IsFraming x U) (h' : IsFraming x' U') : IsFraming (x * x') fun k =>
      artinRepresentation (g * 2) (planarBraid g x) (U' k) * U (planarPerm g x' k) where
  artin_eq k := by
    simp only [map_mul, MulAut.mul_apply, Equiv.Perm.mul_apply, h'.artin_eq, map_inv, h.artin_eq]
    group
  conn_eq k := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, MulAut.mul_apply, h'.conn_eq]
    simp only [map_mul, map_inv, Equiv.Perm.mul_apply, h.conn_eq, planarBraid_spec,
      planarPerm_sideFlip]
    group

/-- **Every planar element is framed.** -/
theorem exists_isFraming (x : planarStabilizer g) : ∃ U, IsFraming x U := by
  classical
  set π := planarPerm g x with hπ
  choose u hu using fun k => isConj_iff.1 (isConj_artinRepresentation_of (planarBraid g x) k)
  have hu' : ∀ k, ((x : wordStabilizer g) : Aut g) (sideWord k) =
      sideHom g (u k) * sideWord (π k) * (sideHom g (u k))⁻¹ := fun k => by
    rw [← sideHom_of, planarBraid_spec, ← hu]
    simp [hπ, planarPerm]
  have hm : ∀ i, ∃ m : ℤ, ((x : wordStabilizer g) : Aut g) (sideConn (sideA i)) =
      sideHom g (u (sideA i) * of (π (sideA i)) ^ m) * sideConn (π (sideA i)) *
        (sideHom g (u (sideB i)))⁻¹ := by
    intro i
    set k := sideA i
    set X := ((x : wordStabilizer g) : Aut g) (sideConn k)
    set c := sideConn (π k)
    set P := sideHom g (u k)
    set Q := sideHom g (u (sideFlip g k))
    set w := sideWord (π (sideFlip g k))
    have e1 : P * sideWord (π k) * P⁻¹ = X * (Q * w * Q⁻¹)⁻¹ * X⁻¹ := by
      rw [← hu', ← hu']
      simp only [X]
      conv_lhs => rw [sideWord_eq_conn k]
      simp
    have e2 : sideWord (π k) = c * w⁻¹ * c⁻¹ := by
      simp only [w, hπ, planarPerm_sideFlip]
      exact sideWord_eq_conn _
    have hc : Commute (P⁻¹ * X * Q * c⁻¹) (sideWord (π k)) := by
      show _ * _ = _ * _
      calc P⁻¹ * X * Q * c⁻¹ * sideWord (π k)
          = P⁻¹ * (X * (Q * w * Q⁻¹)⁻¹ * X⁻¹) * X * Q * c⁻¹ := by rw [e2]; group
        _ = sideWord (π k) * (P⁻¹ * X * Q * c⁻¹) := by rw [← e1]; group
    obtain ⟨m, hm⟩ := exists_eq_zpow_of_commute_sideWord hc
    refine ⟨m, ?_⟩
    rw [map_mul, map_zpow, sideHom_of, ← hm]
    simp only [k, P, Q, sideFlip_sideA]
    group
  choose m hm using hm
  let e : Fin (g * 2) → ℤ := fun k =>
    if (finProdFinEquiv.symm k).2 = 0 then m (finProdFinEquiv.symm k).1 else 0
  refine ⟨fun k => u k * of (π k) ^ e k, ⟨fun k => ?_, fun k => ?_⟩⟩
  · rw [← hu]
    change _ = u k * of (π k) ^ e k * of (π k) * (u k * of (π k) ^ e k)⁻¹
    simp only [hπ, planarPerm, MonoidHom.comp_apply]
    group
  · have hA : ∀ i, e (sideA i) = m i := fun i => by simp only [e, symm_sideA, if_true]
    have hB : ∀ i, e (sideB i) = 0 := fun i => by
      simp only [e, symm_sideB, one_ne_zero, if_false]
    obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB k
    · simp only [sideFlip_sideA, hA, hB, zpow_zero, mul_one]
      exact hm i
    · simp only [sideFlip_sideB, hA, hB, zpow_zero, mul_one]
      rw [← sideFlip_sideA, sideConn_sideFlip, map_inv, hm i, ← hπ, hπ, planarPerm_sideFlip,
        sideConn_sideFlip, sideFlip_sideA]
      group

/-! ### The planar value -/

/-- The total exponent of a word in the sides. -/
@[reducible] def sideDegree (w : FreeGroup (Fin (g * 2))) : ℤ := freeClass (fun _ => (1 : ℤ)) w

/-- Braids keep the total exponent. -/
theorem sideDegree_artin (β : BraidGroup (g * 2)) (w : FreeGroup (Fin (g * 2))) :
    sideDegree (artinRepresentation (g * 2) β w) = sideDegree w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of k =>
    obtain ⟨u, hu⟩ := isConj_iff.1 (isConj_artinRepresentation_of β k)
    simp [← hu]
  | inv_of k hk =>
    simp only [sideDegree, map_inv, freeClass_inv] at hk ⊢
    rw [hk]
  | mul v w hv hw =>
    simp only [sideDegree, map_mul, freeClass_mul] at hv hw ⊢
    rw [hv, hw]

/-- The total exponent of a framing does not depend on the framing. -/
theorem IsFraming.sum_sideDegree_eq {x : planarStabilizer g}
    {U U' : Fin (g * 2) → FreeGroup (Fin (g * 2))} (h : IsFraming x U) (h' : IsFraming x U') :
    ∑ k, sideDegree (U k) = ∑ k, sideDegree (U' k) := by
  set π := planarPerm g x with hπ
  have hz : ∀ k, ∃ a : ℤ, U' k = U k * of (π k) ^ a := fun k => by
    have hc : Commute ((U k)⁻¹ * U' k) (of (π k)) := by
      show _ * _ = _ * _
      calc (U k)⁻¹ * U' k * of (π k) = (U k)⁻¹ * (U' k * of (π k) * (U' k)⁻¹) * U' k := by group
        _ = of (π k) * ((U k)⁻¹ * U' k) := by rw [hπ, ← h'.artin_eq, h.artin_eq]; group
    obtain ⟨a, ha⟩ := exists_eq_zpow_of_commute_of hc
    exact ⟨a, by rw [← ha, mul_inv_cancel_left]⟩
  choose a ha using hz
  have hf : ∀ k, a (sideFlip g k) = -a k := fun k => by
    have e := congrArg cl ((h.conn_eq k).symm.trans (h'.conn_eq k))
    simp only [ha, map_mul, cl_mul, cl_inv, cl_sideHom_zpow] at e
    rw [hπ, planarPerm_sideFlip, cl_sideWord_sideFlip] at e
    refine eq_neg_of_add_eq_zero_left (zsmul_cl_sideWord_eq_zero (k := π k) ?_)
    linear_combination (norm := module) -e
  have h0 : ∑ k, a k = 0 := by
    have e := (Equiv.sum_comp (sideFlip g) a).symm
    simp only [hf, Finset.sum_neg_distrib] at e
    omega
  simp [ha, sideDegree, freeClass, toAdd_zpow, Finset.sum_add_distrib, h0]

/-- **The planar value.** -/
def planarValue (x : planarStabilizer g) : ℚ :=
  ((∑ k, sideDegree ((exists_isFraming x).choose k) : ℤ) -
    2 * (Multiplicative.toAdd (BraidGroup.exponentSum _ (planarBraid g x)) : ℤ)) / 4

/-- The value in any framing. -/
theorem planarValue_eq {x : planarStabilizer g} {U : Fin (g * 2) → FreeGroup (Fin (g * 2))}
    (h : IsFraming x U) : planarValue x = ((∑ k, sideDegree (U k) : ℤ) -
      2 * (Multiplicative.toAdd (BraidGroup.exponentSum _ (planarBraid g x)) : ℤ)) / 4 := by
  rw [planarValue, (exists_isFraming x).choose_spec.sum_sideDegree_eq h]

/-- **The planar value is additive.** -/
theorem planarValue_mul (x x' : planarStabilizer g) :
    planarValue (x * x') = planarValue x + planarValue x' := by
  obtain ⟨U, hU⟩ := exists_isFraming x
  obtain ⟨U', hU'⟩ := exists_isFraming x'
  rw [planarValue_eq (hU.mul hU'), planarValue_eq hU, planarValue_eq hU']
  have e : ∑ k, sideDegree (artinRepresentation (g * 2) (planarBraid g x) (U' k) *
      U (planarPerm g x' k)) = (∑ k, sideDegree (U' k)) + ∑ k, sideDegree (U k) := by
    simp only [sideDegree, freeClass_mul, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => sideDegree_artin _ _)
      (Equiv.sum_comp (planarPerm g x') fun k => sideDegree (U k))
  rw [e]
  simp only [map_mul, toAdd_mul]
  push_cast
  ring

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
