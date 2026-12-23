/-
The degrees of the foams of generating diagrams.
-/
import Canon.Lemmas.FoamCategories.Foamation.DiagramFoam

/-!
# Degrees of the foams of generators

* `FoamCat.isDeg_foamationImage`: the foam of a generator between non-zero ladders has the
  degree of the generator.
-/

universe u

open PresentedBicategory KacMoody

namespace FoamCat

open FoamHomogeneous

variable {k : Type u} [CommRing k] {n m : ℕ}

/-- The degree of a coroot at a weight in terms of the labels around the node. -/
theorem coroot_of_cut {i : Fin (m - 1)} {lam : Fin m → ℤ} {L R : List ℕ} {a b : ℕ}
    (h : IsBounded n lam) (hi : L.length = i) (hd : labels lam = L ++ a :: b :: R) :
    (QuantumGroup.ReductiveDatum.gl m).coroot i lam = (a : ℤ) - b := by
  obtain ⟨-, ha, hb, -⟩ := toNat_of_cut hi hd
  have hl := h (leftUpright i)
  have hr := h (rightUpright i)
  have e : (QuantumGroup.ReductiveDatum.gl m).coroot i lam =
      lam (leftUpright i) - lam (rightUpright i) := by
    simp [QuantumGroup.ReductiveDatum.gl, leftUpright, rightUpright]
  rw [e]
  omega

/-- The foam of a generator between non-zero ladders has the degree of the generator. -/
theorem isDeg_foamationImage
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (LeftGen (Fin (m - 1)) (Fin m → ℤ)))
    (hd : WordBounded n (g.dom leftDom) (g.reg leftReg))
    (hc : WordBounded n (g.cod leftCod) (g.reg leftReg)) :
    IsDeg (generatorFoam k g) (glDegree m g) := by
  have hd1 : ∀ i, (QuantumGroup.glCartan m).d i = 1 := fun i => by
    simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm]
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩
  · exact of_eq (isDeg_dotFoam ..) (by simp [glDegree, Gen.deg, hd1])
  · have hij : (QuantumGroup.glCartan m).cartan i j =
        if i = j then 2 else if (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 then -1 else 0 := by
      simp [QuantumGroup.glCartan, QuantumGroup.CartanDatum.typeA, QuantumGroup.CartanDatum.ofSymm,
        CartanMatrix.A, Fin.ext_iff]
      split_ifs <;> omega
    simp only [glDegree, Gen.deg, hd1, Nat.cast_one, one_mul, hij, generatorFoam, crossFoam]
    rcases eq_or_ne i j with h₁ | h₁
    · rw [if_pos h₁, if_pos h₁]
      exact isDeg_crossSameFoam ..
    rw [if_neg h₁, if_neg h₁]
    by_cases h₂ : (j : ℕ) = i + 1
    · rw [if_pos h₂, if_pos (Or.inl h₂)]
      exact of_eq (isDeg_crossUpFoam ..) (by simp)
    rw [if_neg h₂]
    by_cases h₃ : (i : ℕ) = j + 1
    · rw [if_pos h₃, if_pos (Or.inr h₃)]
      exact of_eq (isDeg_crossDownFoam ..) (by simp)
    rw [if_neg h₃, if_neg (not_or.2 ⟨h₂, h₃⟩), neg_zero]
    split_ifs
    · exact (isDeg_crossFar ..).1
    · exact (isDeg_crossFar ..).2
  · obtain ⟨L, a, b, R, hcut, hL, -, -⟩ := exists_cut (lam := lam) i hc.source hc.1.2
    change IsDeg (generatorFoam k (Gen.unit i lam)) (glDegree m (Gen.unit i lam))
    rw [(cupFEImage_of_cut k hL hcut).1]
    refine isDeg_smul _ (of_eq (isDeg_cupsCaps ..).2.2.1 ?_)
    simp only [glDegree, Gen.deg, Gen.unit, hd1]
    rw [show (QuantumGroup.ReductiveDatum.gl m).coroot i lam = _ from
      coroot_of_cut hc.source hL hcut]
    push_cast
    ring
  · obtain ⟨L, a, b, R, hcut, hL, -, -⟩ := exists_cut_neg (lam := lam) i hd.source hd.1.2
    change IsDeg (generatorFoam k (Gen.counit i lam)) (glDegree m (Gen.counit i lam))
    rw [(capEFImage_of_cut k hL hcut).1]
    refine isDeg_smul _ (of_eq (isDeg_cupsCaps ..).2.1 ?_)
    simp only [glDegree, Gen.deg, Gen.counit, hd1]
    rw [show (QuantumGroup.ReductiveDatum.gl m).coroot i lam = _ from
      coroot_of_cut hd.source hL hcut]
    push_cast
    ring
  · obtain ⟨L, a, b, R, hcut, hL, -, -⟩ := exists_cut_neg (lam := lam) i hc.source hc.1.2
    change IsDeg (generatorFoam k (Gen.lunit i lam)) (glDegree m (Gen.lunit i lam))
    rw [(capEFImage_of_cut k hL hcut).2]
    refine isDeg_smul _ (of_eq (isDeg_cupsCaps ..).1 ?_)
    simp only [glDegree, Gen.deg, leftDeg, Gen.lunit, Gen.extra, hd1]
    rw [show (QuantumGroup.ReductiveDatum.gl m).coroot i lam = _ from
      coroot_of_cut hc.source hL hcut]
    push_cast
    ring
  · obtain ⟨L, a, b, R, hcut, hL, -, -⟩ := exists_cut (lam := lam) i hd.source hd.1.2
    change IsDeg (generatorFoam k (Gen.lcounit i lam)) (glDegree m (Gen.lcounit i lam))
    rw [(cupFEImage_of_cut k hL hcut).2]
    refine isDeg_smul _ (of_eq (isDeg_cupsCaps ..).2.2.2 ?_)
    simp only [glDegree, Gen.deg, leftDeg, Gen.lcounit, Gen.extra, hd1]
    rw [show (QuantumGroup.ReductiveDatum.gl m).coroot i lam = _ from
      coroot_of_cut hd.source hL hcut]
    push_cast
    ring

end FoamCat
