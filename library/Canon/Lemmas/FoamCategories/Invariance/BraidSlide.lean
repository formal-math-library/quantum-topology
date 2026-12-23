/-
The terms of a Rickard complex slide through two crossings at neighbouring nodes.
-/
import Canon.Lemmas.FoamCategories.Invariance.ColourSlides
import Canon.Lemmas.FoamCategories.Invariance.CrossingHoms
import Canon.Lemmas.FoamCategories.Invariance.NormalSlides
import Canon.Lemmas.FoamCategories.Complexes.Conjugation

/-!
# Slides through two crossings at neighbouring nodes

Let `b = a + 1`, `σ = s_a s_b` and `X ν = T_b T_a` from `ν` to `σ ν`.  Shifted by
`slideDegree a ν`, the complexes `X` let `E_a`, hence `F_a` and the pairs of divided powers of the
colour `a`, slide into those of `b`.  As `slideDegree a` is kept by `s_a`, the terms of `T_a` slide
through `X` onto those of `T_b`.

## Main results

* `FoamCat.exists_inverse_braidPair`: the two crossings are invertible beside a spare label.
* `FoamCat.nonempty_slide_rickardTerm`: the terms of the Rickard complex slide.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ} {a b : Fin (m - 1)}

variable (k n) in
/-- The complexes `T_b T_a` from a weight to the weight reflected twice. -/
def braidPair (a b : Fin (m - 1)) (nu : Fin m → ℤ) :
    BoundedHomComplex (killedWeight (k := k) n nu)
      (killedWeight n (glReflect a (glReflect b nu))) :=
  hcompComplex (killedRickard n b nu (glReflect b nu) rfl false)
    (killedRickard n a (glReflect b nu) (glReflect a (glReflect b nu)) rfl false)

/-- The labels right of both nodes are kept. -/
theorem glReflect_glReflect_apply (hab : (a : ℕ) + 1 = b) (nu : Fin m → ℤ) (r : Fin m)
    (hr : (b : ℕ) + 1 < r) : glReflect a (glReflect b nu) r = nu r := by
  rw [glReflect_apply_of_gt a _ r (by omega), glReflect_apply_of_gt b _ r hr]

/-- The reflection at the first node keeps the degree. -/
theorem slideDegree_glReflect (a : Fin (m - 1)) (ha : (a : ℕ) + 2 < m) (nu : Fin m → ℤ) :
    slideDegree a ha (glReflect a nu) = slideDegree a ha nu := by
  simp only [slideDegree]
  rw [glReflect_apply_left, glReflect_apply_right, glReflect_apply_of_gt a nu ⟨a + 2, ha⟩
    (by simp), add_comm]

/-- The shift by zero is no shift. -/
theorem nonempty_killedShifted_zero {lam mu : Fin m → ℤ}
    (K : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)) :
    Nonempty (HomotopyEquiv (killedShifted K 0).1 K.1) := by
  obtain ⟨a⟩ := nonempty_killedShifted_iso K 0
  exact ⟨(HomotopyEquiv.ofIso (a ≪≫ (shiftFunctorZero _ ℤ).app _)).trans
    ((hcompComplexHomotopyEquiv (K := K) (.refl _)
      (singleComplexEquiv (eqToIso (killedWord_nil mu)))).trans
        (HomotopyEquiv.ofIso (hcompComplexSingleIso K (𝟙 _) ≪≫
          (NatIso.mapHomologicalComplex
            (NatIso.ofComponents (fun W => ρ_ W) fun η => rightUnitor_naturality η) _).app _ ≪≫
          (Functor.mapHomologicalComplexIdIso _ _).app _)))⟩

/-- A shift of both sides of an equivalence may be dropped. -/
theorem nonempty_homotopyEquiv_of_killedShifted {lam mu : Fin m → ℤ}
    {K L : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n mu)} {t : ℤ}
    (h : Nonempty (HomotopyEquiv (killedShifted K t).1 (killedShifted L t).1)) :
    Nonempty (HomotopyEquiv K.1 L.1) := by
  obtain ⟨h⟩ := h
  obtain ⟨h'⟩ := nonempty_killedShifted_congr _ h (-t)
  obtain ⟨e⟩ := nonempty_killedShifted_killedShifted K t (-t)
  obtain ⟨e'⟩ := nonempty_killedShifted_killedShifted L t (-t)
  obtain ⟨z⟩ := nonempty_killedShifted_zero K
  obtain ⟨z'⟩ := nonempty_killedShifted_zero L
  rw [add_neg_cancel] at e e'
  exact ⟨z.symm.trans (e.symm.trans (h'.trans (e'.trans z')))⟩

/-- Two crossings at neighbouring nodes are invertible beside a spare label. -/
theorem exists_inverse_braidPair (hab : (a : ℕ) + 1 = b)
    (nu : Fin m → ℤ) (r : Fin m) (hr : (b : ℕ) + 1 < r) (hnu : nu r = n) :
    ∃ X' : BoundedHomComplex (killedWeight (k := k) n (glReflect a (glReflect b nu)))
        (killedWeight n nu),
      Nonempty (HomotopyEquiv (hcompComplex (braidPair k n a b nu) X').1 (identityComplex _).1) ∧
        Nonempty (HomotopyEquiv (hcompComplex X' (braidPair k n a b nu)).1
          (identityComplex _).1) := by
  obtain ⟨B, ⟨hB⟩, ⟨hB'⟩⟩ := exists_inverse_killedRickard
    (crossingPairsCommute (k := k)) b false (lam := nu) rfl r hr hnu
  obtain ⟨A, ⟨hA⟩, ⟨hA'⟩⟩ := exists_inverse_killedRickard
    (crossingPairsCommute (k := k)) a false (lam := glReflect b nu) rfl r (by omega)
    (by rw [glReflect_apply_of_gt b _ r hr]; exact hnu)
  exact ⟨hcompComplex A B, nonempty_hcompComplex_inverse hB hA,
    nonempty_hcompComplex_inverse hA' hB'⟩

/-- The degree of a slide changes along `E_a` by the shift of the slide. -/
theorem slideDegree_add_shift (hab : (a : ℕ) + 1 = b) (ha : (a : ℕ) + 2 < m)
    (nu nu' : Fin m → ℤ) (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), a)] nu = nu') :
    slideDegree a ha nu' + ((if (ReductiveDatum.gl m).coroot b nu ≤ 0 then 1 else 0) -
      (if (ReductiveDatum.gl m).coroot a (glReflect b nu') ≤ 0 then 1 else 0)) =
        slideDegree a ha nu := by
  have hn : nu' = nu + glRoot m a := by rw [← hl]; simp [act]
  subst hn
  obtain ⟨a, haa⟩ := a
  obtain ⟨b, hb⟩ := b
  obtain rfl : a + 1 = b := hab
  simp [slideDegree, glReflect, glRoot, ReductiveDatum.gl, Fin.ext_iff, Nat.add_assoc]
  omega

/-- A composite with a zero complex is zero. -/
theorem isZero_hcompComplex {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {x y z : B}
    {K : BoundedHomComplex x y} {L : BoundedHomComplex y z} (h : IsZero K.1 ∨ IsZero L.1) :
    IsZero (hcompComplex K L).1 := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← hcompComplexMap_id]
  rcases h with h | h <;> rw [(IsZero.iff_id_eq_zero _).1 h]
  · exact left_eq_add.1 ((congrArg (hcompComplexMap · (𝟙 L.1))
      (add_zero (0 : K.1 ⟶ K.1)).symm).trans (hcompComplexMap_add_left 0 0 _))
  · exact left_eq_add.1 ((congrArg (hcompComplexMap (𝟙 K.1) ·)
      (add_zero (0 : L.1 ⟶ L.1)).symm).trans (hcompComplexMap_add_right _ 0 0))

/-- A term of a Rickard complex is a pair of blocks, or zero. -/
theorem nonempty_killedRickard_X (i : Fin (m - 1)) {lam mu : Fin m → ℤ}
    (h : glReflect i lam = mu) (p : ℤ) :
    (¬ 0 ≤ p → IsZero ((killedRickard (k := k) n i lam mu h false).1.X p)) ∧
      (0 ≤ p → ∃ hw : lam + Udot.wtDiv (glRoot m) (twoBlock
            (rickardSign ((ReductiveDatum.gl m).coroot i lam)) i
            (((ReductiveDatum.gl m).coroot i lam).natAbs + p.toNat) p.toNat) = mu,
        Nonempty ((killedRickard (k := k) n i lam mu h false).1.X p ≅
          (toKilled (k := k) n lam mu).obj (glDivPowObj (twoBlock
            (rickardSign ((ReductiveDatum.gl m).coroot i lam)) i
            (((ReductiveDatum.gl m).coroot i lam).natAbs + p.toNat) p.toNat) lam mu hw
            (-((p.toNat : ℤ)))))) := by
  subst h
  refine ⟨fun hp => (toKilled (k := k) n lam _).map_isZero
    ((glRickardModel (k := k) i lam false).isZero p hp),
    fun hp => ⟨(glRickardModel (k := k) i lam false).weight p hp, ?_⟩⟩
  exact ⟨(toKilled (k := k) n lam _).mapIso ((glRickardModel (k := k) i lam false).iso p hp ≪≫
    eqToIso (congrArg (glDivPowObj _ lam _ _)
      (show -((1 : ℤ) * (p.toNat : ℤ)) = -(p.toNat : ℤ) by rw [one_mul])))⟩

/-- **A term of `T_a` slides** through the pairs of crossings onto the term of `T_b`. -/
theorem nonempty_slide_rickardTerm (hab : (a : ℕ) + 1 = b)
    (r : Fin m) (hr : (b : ℕ) + 1 < r) (lam : Fin m → ℤ) (hlam : lam r = n)
    (h' : glReflect b (glReflect a (glReflect b lam)) =
      glReflect a (glReflect b (glReflect a lam))) (p : ℤ) :
    Nonempty (HomotopyEquiv
      (hcompComplex
        (singleComplex ((killedRickard (k := k) n a lam (glReflect a lam) rfl false).1.X p))
        (braidPair k n a b (glReflect a lam))).1
      (hcompComplex (braidPair k n a b lam)
        (singleComplex ((killedRickard (k := k) n b (glReflect a (glReflect b lam))
          (glReflect a (glReflect b (glReflect a lam))) h' false).1.X p))).1) := by
  obtain ⟨hza, hta⟩ := nonempty_killedRickard_X (k := k) (n := n) a (rfl : glReflect a lam = _) p
  obtain ⟨hzb, htb⟩ := nonempty_killedRickard_X (k := k) (n := n) b h' p
  by_cases hp : 0 ≤ p
  · obtain ⟨hw, ⟨i⟩⟩ := hta hp
    rw [coroot_glReflect_glReflect (glCartan_succ hab).2] at htb
    obtain ⟨hw', ⟨i'⟩⟩ := htb hp
    have ha : (a : ℕ) + 2 < m := by omega
    obtain ⟨e⟩ := nonempty_slide_colourBlocks
      (slidesLetters_slideCrossings (k := k) (n := n) a b (glCartan_succ hab).1
        (glCartan_succ hab).2
        (slideDegree a ha) (slideDegree_add_shift hab ha) r (by omega) hr)
      (fun e nu => glReflect_glReflect_add_smul (glCartan_succ hab).2 (glCartan_succ hab).1
        (e : ℤ) nu)
      (fun e nu h => (add_zsmul_glRoot_apply_of_ne nu (e : ℤ) (i := a) (j := r) (by omega)
        (by omega)).trans h)
      (exists_slideCrossings_inverse a b (glCartan_succ hab).1 (glCartan_succ hab).2
        (slideDegree a ha) (slideDegree_add_shift hab ha) r (by omega) hr)
      _ _ _ lam (glReflect a lam) hlam hw hw' (-((p.toNat : ℤ)))
    refine nonempty_slide_of_iso i.symm i'.symm (nonempty_homotopyEquiv_of_killedShifted
      (t := slideDegree a ha lam) ?_)
    obtain ⟨f⟩ := nonempty_hcompComplex_killedShifted_right
      (singleComplex ((toKilled (k := k) n lam (glReflect a lam)).obj (glDivPowObj _ _ _ hw _)))
      (braidPair k n a b (glReflect a lam)) (slideDegree a ha lam)
    obtain ⟨f'⟩ := nonempty_hcompComplex_killedShifted_left (braidPair k n a b lam)
      (singleComplex ((toKilled (k := k) n _ _).obj (glDivPowObj _ _ _ hw' _)))
      (slideDegree a ha lam)
    have e₀ : slideCrossings k n a b (slideDegree a ha) (glReflect a lam) =
        killedShifted (braidPair k n a b (glReflect a lam)) (slideDegree a ha lam) := by
      rw [slideCrossings, slideDegree_glReflect a ha]
      rfl
    rw [e₀] at e
    exact ⟨f.symm.trans (e.trans f')⟩
  · have : HasZeroObject (killedWeight (k := k) n lam ⟶ killedWeight n (glReflect a lam)) :=
      hasZeroObject_of_hasFiniteBiproducts _
    have : HasZeroObject (killedWeight (k := k) n (glReflect a (glReflect b lam)) ⟶
        killedWeight n (glReflect a (glReflect b (glReflect a lam)))) :=
      hasZeroObject_of_hasFiniteBiproducts _
    exact ⟨.ofIso ((isZero_hcompComplex (.inl ((HomologicalComplex.single _ (ComplexShape.up ℤ)
      0).map_isZero (hza hp)))).iso (isZero_hcompComplex (.inr ((HomologicalComplex.single _
        (ComplexShape.up ℤ) 0).map_isZero (hzb hp)))))⟩

end FoamCat

end
