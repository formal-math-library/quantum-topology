/-
Foams for the generators of Rouquier's 2-category from inverses of the maps rho.
-/
import Canon.Lemmas.FoamCategories.Foamation.RelationsCore
import Canon.Lemmas.FoamCategories.Foamation.RelationsFromRouquier
import Canon.Lemmas.FoamCategories.Foamation.SidewaysInverses

/-!
# Rouquier's generators in foams

For one colour `i` and a weight `λ` the map `ρ_{i,λ}` has as entries the sideways crossing and the
dotted caps, or the dotted cups, all of which have foams. If foams inverse to these matrices are
given, every generator of Rouquier's 2-category gets a foam and all its relations go to relations
of foams.

* `FoamCat.sameSigmaFoam`, `FoamCat.dottedCapFoam`, `FoamCat.dottedCupFoam`: the entries.
* `FoamCat.IsRhoInverse`: foams forming a two-sided inverse of `ρ_{i,λ}`.
* `FoamCat.rouquierImage`: the foams of the generators.
* `FoamCat.rouquierImage_mem`, `FoamCat.genFoam_rouquier_rel`: they are foams and keep the
  relations.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m n : ℕ} {k : Type u} [CommRing k] {lam : Fin m → ℤ}
  {x y : List (Letter (Fin (m - 1)))}

/-- A foam between ladders of which one passes an unbounded weight is zero. -/
theorem foamEq_zero_of_not_bounded {p : FoamCell k}
    (hp : p ∈ foamCells k n (weightLabels n lam) (rungWord n x lam) (rungWord n y lam))
    (h : ¬ WordBounded n x lam ∨ ¬ WordBounded n y lam) :
    FoamEq k n (weightLabels n lam) (rungWord n x lam) (rungWord n y lam) p 0 := by
  rcases h with h | h
  · exact .of_wordAct_none (wordAct_rungWord_of_not h) hp (zero_mem _)
  · simpa [FoamEq] using mul_mem_ideal_of_mem_cells' hp (one_mem_ideal_of_not_bounded h)

section OneLayer

variable {G : Type*} {dom cod : G → List (Letter (Fin (m - 1)))} {img : G → FoamCell k}

/-- The foam of a generator standing alone is its image. -/
theorem genFoam_alone {g : G}
    (hg : img g ∈ foamCells k n (weightLabels n lam) (rungWord n (dom g) lam)
      (rungWord n (cod g) lam)) :
    FoamEq k n (weightLabels n lam) (rungWord n (dom g) lam) (rungWord n (cod g) lam)
      (genFoam n k dom cod img lam (FreeAlgebra.ι k ([], g, []))) (img g) := by
  classical
  rw [genFoam_ι]
  simp only [List.append_nil]
  split_ifs with h
  · simp [rungWord, FoamEq.refl]
  · exact (foamEq_zero_of_not_bounded hg (not_and_or.1 h)).symm

end OneLayer

variable (n k) (i : Fin (m - 1)) (lam)

/-- The foam of the sideways crossing from `E_i F_i` to `F_i E_i`. -/
def sameSigmaFoam : FoamCell k :=
  diagramFoam n k lam (sigma k (glRoot m) lam i i)

/-- The foam of the cap `E_i F_i ⇒ 1` under `l` dots. -/
def dottedCapFoam (l : ℕ) : FoamCell k :=
  diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.dot i) [(-1, i)] ^ l *
    gen k (glRoot m) lam [] (Gen.counit i) [])

/-- The foam of the cup `1 ⇒ F_i E_i` followed by `l` dots. -/
def dottedCupFoam (l : ℕ) : FoamCell k :=
  diagramFoam n k lam (gen k (glRoot m) lam [] (Gen.unit i) [] *
    gen k (glRoot m) lam [(-1, i)] (Gen.dot i) [] ^ l)

/-- The foams `ψ`, `φ l` for `l < d`, `χ l` for `l < -d`, with `d = ⟨h_i, λ⟩`, form a two-sided
inverse of `ρ_{i,λ}` modulo the relations. -/
structure IsRhoInverse (ψ : FoamCell k) (φ χ : ℕ → FoamCell k) : Prop where
  /-- `ψ` goes from `F_i E_i` to `E_i F_i`. -/
  psi_mem : ψ ∈ foamCells k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam)
    (rungWord n [(1, i), (-1, i)] lam)
  /-- `φ l` goes from `1` to `E_i F_i`. -/
  phi_mem : ∀ l < ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
    φ l ∈ foamCells k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam)
  /-- `χ l` goes from `F_i E_i` to `1`. -/
  chi_mem : ∀ l < (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
    χ l ∈ foamCells k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) []
  /-- The identity of `E_i F_i`. -/
  sigma_psi : FoamEq k n (weightLabels n lam) (rungWord n [(1, i), (-1, i)] lam)
    (rungWord n [(1, i), (-1, i)] lam)
    (sameSigmaFoam n k lam i * ψ +
      ∑ l ∈ Finset.range ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
        dottedCapFoam n k lam i l * φ l) 1
  /-- The identity of `F_i E_i`. -/
  psi_sigma : FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam)
    (rungWord n [(-1, i), (1, i)] lam)
    (ψ * sameSigmaFoam n k lam i +
      ∑ l ∈ Finset.range (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
        χ l * dottedCupFoam n k lam i l) 1
  /-- `ψ` kills the dotted caps. -/
  psi_cap : ∀ l < ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
    FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) []
      (ψ * dottedCapFoam n k lam i l) 0
  /-- `φ` kills the sideways crossing. -/
  phi_sigma : ∀ l < ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
    FoamEq k n (weightLabels n lam) [] (rungWord n [(-1, i), (1, i)] lam)
      (φ l * sameSigmaFoam n k lam i) 0
  /-- `φ` is dual to the dotted caps. -/
  phi_cap : ∀ l < ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
    ∀ l' < ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
    FoamEq k n (weightLabels n lam) [] []
      (φ l * dottedCapFoam n k lam i l') (if l' = l then 1 else 0)
  /-- The sideways crossing kills `χ`. -/
  sigma_chi : ∀ l < (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
    FoamEq k n (weightLabels n lam) (rungWord n [(1, i), (-1, i)] lam) []
      (sameSigmaFoam n k lam i * χ l) 0
  /-- The dotted cups kill `ψ`. -/
  cup_psi : ∀ l < (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
    FoamEq k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam)
      (dottedCupFoam n k lam i l * ψ) 0
  /-- `χ` is dual to the dotted cups. -/
  cup_chi : ∀ l < (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
    ∀ l' < (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
    FoamEq k n (weightLabels n lam) [] []
      (dottedCupFoam n k lam i l' * χ l) (if l' = l then 1 else 0)

variable {n k lam i}

/-- The sideways crossing of one colour is a foam. -/
theorem sameSigmaFoam_mem :
    sameSigmaFoam n k lam i ∈ foamCells k n (weightLabels n lam)
      (rungWord n [(1, i), (-1, i)] lam) (rungWord n [(-1, i), (1, i)] lam) :=
  diagramFoam_mem sigma_mem_cells

/-- A dotted cap is a foam. -/
theorem dottedCapFoam_mem (l : ℕ) :
    dottedCapFoam n k lam i l ∈ foamCells k n (weightLabels n lam)
      (rungWord n [(1, i), (-1, i)] lam) [] := by
  refine diagramFoam_mem (y := []) (mul_mem_cells (y := [(1, i), (-1, i)]) (pow_mem_cells ?_ l) ?_)
  <;> refine ι_mem_cells ⟨rfl, ?_, rfl, rfl⟩ <;>
    simp [Gen.dot, Gen.counit, Gen.dom, Gen.cod, Gen.reg, wordAct_cons, wordAct_nil, act]

/-- A dotted cup is a foam. -/
theorem dottedCupFoam_mem (l : ℕ) :
    dottedCupFoam n k lam i l ∈ foamCells k n (weightLabels n lam) []
      (rungWord n [(-1, i), (1, i)] lam) := by
  refine diagramFoam_mem (x := []) (mul_mem_cells (y := [(-1, i), (1, i)]) ?_ (pow_mem_cells ?_ l))
  <;> refine ι_mem_cells ⟨rfl, ?_, rfl, rfl⟩ <;>
    simp [Gen.dot, Gen.unit, Gen.dom, Gen.cod, Gen.reg, wordAct_cons, wordAct_nil, act]

variable (n k) (ψ : Fin (m - 1) → (Fin m → ℤ) → FoamCell k)
  (φ χ : Fin (m - 1) → (Fin m → ℤ) → ℕ → FoamCell k)

/-- The foams of the generators of Rouquier's 2-category: those of a foamation, the inverse
sideways crossings of two colours and the given inverses of `ρ_{i,λ}`. -/
def rouquierImage :
    Gen (Fin (m - 1)) (Fin m → ℤ) (InvGen (QuantumGroup.ReductiveDatum.gl m).coroot) → FoamCell k
  | Sum.inl (i, lam) => generatorFoam k (Gen.dot i lam)
  | Sum.inr (Sum.inl (i, j, lam)) => generatorFoam k (Gen.cross i j lam)
  | Sum.inr (Sum.inr (Sum.inl (i, lam))) => generatorFoam k (Gen.unit i lam)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, lam)))) => generatorFoam k (Gen.counit i lam)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, lam))))) =>
      if i = j then ψ i lam else psiFoam n k i j lam
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(i, lam), l⟩))))) => φ i lam l
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(i, lam), l⟩))))) => χ i lam l

variable {n k ψ φ χ}

/-- The foam of a dot. -/
theorem rouquierImage_dot (j : Fin (m - 1)) (mu : Fin m → ℤ) :
    rouquierImage n k ψ φ χ (Gen.dot j mu) = generatorFoam k (Gen.dot j mu) := rfl

/-- The foam of a crossing. -/
theorem rouquierImage_cross (i j : Fin (m - 1)) (mu : Fin m → ℤ) :
    rouquierImage n k ψ φ χ (Gen.cross i j mu) = generatorFoam k (Gen.cross i j mu) := rfl

/-- The foam of a unit. -/
theorem rouquierImage_unit (j : Fin (m - 1)) (mu : Fin m → ℤ) :
    rouquierImage n k ψ φ χ (Gen.unit j mu) = generatorFoam k (Gen.unit j mu) := rfl

/-- The foam of a counit. -/
theorem rouquierImage_counit (j : Fin (m - 1)) (mu : Fin m → ℤ) :
    rouquierImage n k ψ φ χ (Gen.counit j mu) = generatorFoam k (Gen.counit j mu) := rfl

variable (hρ : ∀ i lam, IsRhoInverse n k lam i (ψ i lam) (φ i lam) (χ i lam))
include hρ

/-- The foams of the generators go between their ladders. -/
theorem rouquierImage_mem
    (g : Gen (Fin (m - 1)) (Fin m → ℤ) (InvGen (QuantumGroup.ReductiveDatum.gl m).coroot))
    (hd : WordBounded n (g.dom (invDom _)) (g.reg (invReg _)))
    (hc : WordBounded n (g.cod (invCod _)) (g.reg (invReg _))) :
    rouquierImage n k ψ φ χ g ∈ foamCells k n (weightLabels n (g.reg (invReg _)))
      (rungWord n (g.dom (invDom _)) (g.reg (invReg _)))
      (rungWord n (g.cod (invCod _)) (g.reg (invReg _))) := by
  rcases g with ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨i, lam⟩ | ⟨i, lam⟩ | ⟨i, j, lam⟩ | ⟨⟨i, lam⟩, l⟩ |
    ⟨⟨i, lam⟩, l⟩
  · exact foamationImage_mem (Gen.dot i lam) hd hc
  · exact foamationImage_mem (Gen.cross i j lam) hd hc
  · exact foamationImage_mem (Gen.unit i lam) hd hc
  · exact foamationImage_mem (Gen.counit i lam) hd hc
  · simp only [rouquierImage]
    split_ifs with h
    · subst h
      exact (hρ i lam).psi_mem
    · exact psiFoam_mem
  · exact (hρ i lam).phi_mem l l.2
  · exact (hρ i lam).chi_mem l l.2

omit hρ in
/-- The foams of dots and dotted caps and cups in Rouquier's 2-category. -/
theorem genFoam_rouquier_dotted (l : ℕ) :
    genFoam n k (Gen.dom (invDom _)) (Gen.cod (invCod _)) (rouquierImage n k ψ φ χ) lam
        (gen k (glRoot m) lam [] (Gen.dot i) [(-1, i)]) ^ l *
      genFoam n k (Gen.dom (invDom _)) (Gen.cod (invCod _)) (rouquierImage n k ψ φ χ) lam
        (gen k (glRoot m) lam [] (Gen.counit i) []) = dottedCapFoam n k lam i l ∧
    genFoam n k (Gen.dom (invDom _)) (Gen.cod (invCod _)) (rouquierImage n k ψ φ χ) lam
        (gen k (glRoot m) lam [] (Gen.unit i) []) *
      genFoam n k (Gen.dom (invDom _)) (Gen.cod (invCod _)) (rouquierImage n k ψ φ χ) lam
        (gen k (glRoot m) lam [(-1, i)] (Gen.dot i) []) ^ l = dottedCupFoam n k lam i l := by
  rw [genFoam_gen_dot rouquierImage_dot, genFoam_gen_dot rouquierImage_dot,
    genFoam_gen_unit rouquierImage_unit, genFoam_gen_counit rouquierImage_counit]
  simp only [dottedCapFoam, dottedCupFoam, map_mul, map_pow, and_self]

omit hρ in
/-- The foam of a sideways crossing in Rouquier's 2-category. -/
theorem genFoam_rouquier_sigma (i j : Fin (m - 1)) :
    genFoam n k (Gen.dom (invDom _)) (Gen.cod (invCod _)) (rouquierImage n k ψ φ χ) lam
        (sigma k (glRoot m) lam i j) =
      diagramFoam n k lam (sigma k (glRoot m) lam i j) := by
  simp only [sigma, map_mul]
  rw [genFoam_gen_unit rouquierImage_unit, genFoam_gen_cross rouquierImage_cross,
    genFoam_gen_counit rouquierImage_counit]

/-- The foams of the further generators of one colour. -/
theorem genFoam_rouquier_extra (i : Fin (m - 1)) :
    FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam)
        (rungWord n [(1, i), (-1, i)] lam)
        (genFoam n k (Gen.dom (invDom _)) (Gen.cod (invCod _)) (rouquierImage n k ψ φ χ) lam
          (psi k (QuantumGroup.ReductiveDatum.gl m).coroot lam i i)) (ψ i lam) ∧
      (∀ l : Fin ((QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
        FoamEq k n (weightLabels n lam) [] (rungWord n [(1, i), (-1, i)] lam)
          (genFoam n k (Gen.dom (invDom _)) (Gen.cod (invCod _)) (rouquierImage n k ψ φ χ) lam
            (phi k (QuantumGroup.ReductiveDatum.gl m).coroot lam i l)) (φ i lam l)) ∧
      ∀ l : Fin (-(QuantumGroup.ReductiveDatum.gl m).coroot i lam).toNat,
        FoamEq k n (weightLabels n lam) (rungWord n [(-1, i), (1, i)] lam) []
          (genFoam n k (Gen.dom (invDom _)) (Gen.cod (invCod _)) (rouquierImage n k ψ φ χ) lam
            (chi k (QuantumGroup.ReductiveDatum.gl m).coroot lam i l)) (χ i lam l) := by
  have eψ : rouquierImage n k ψ φ χ (Gen.extra (Sum.inl (i, i, lam))) = ψ i lam := if_pos rfl
  refine ⟨?_, fun l => ?_, fun l => ?_⟩
  · have := genFoam_alone (img := rouquierImage n k ψ φ χ) (dom := Gen.dom (invDom _))
      (cod := Gen.cod (invCod _)) (lam := lam) (n := n) (g := Gen.extra (Sum.inl (i, i, lam)))
      (by rw [eψ]; exact (hρ i lam).psi_mem)
    rwa [eψ] at this
  · exact genFoam_alone (img := rouquierImage n k ψ φ χ) (dom := Gen.dom (invDom _))
      (cod := Gen.cod (invCod _)) (g := Gen.extra (Sum.inr (Sum.inl ⟨(i, lam), l⟩)))
      ((hρ i lam).phi_mem l l.2)
  · exact genFoam_alone (img := rouquierImage n k ψ φ χ) (dom := Gen.dom (invDom _))
      (cod := Gen.cod (invCod _)) (g := Gen.extra (Sum.inr (Sum.inr ⟨(i, lam), l⟩)))
      ((hρ i lam).chi_mem l l.2)

/-- **All relations of Rouquier's 2-category go to relations of foams.** -/
theorem genFoam_rouquier_rel (mu : Fin m → ℤ) (x y : List (Letter (Fin (m - 1))))
    (σ : PreCell k (Letter (Fin (m - 1)))
      (Gen (Fin (m - 1)) (Fin m → ℤ) (InvGen (QuantumGroup.ReductiveDatum.gl m).coroot)))
    (hx : WordBounded n x mu) (hy : WordBounded n y mu)
    (hσ : σ ∈ coreRel k (glRoot m) (glQ k m) mu x y ∪
      invRel k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot mu x y) :
    FoamEq k n (weightLabels n mu) (rungWord n x mu) (rungWord n y mu)
      (genFoam n k (Gen.dom (invDom _)) (Gen.cod (invCod _)) (rouquierImage n k ψ φ χ) mu σ) 0 := by
  rcases hσ with hσ | hσ
  · exact genFoam_coreRel rouquierImage_dot rouquierImage_cross rouquierImage_unit
      rouquierImage_counit hx hy hσ
  rcases hσ with ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, j, hij, rfl, rfl, rfl⟩ | ⟨i, rfl, rfl, rfl⟩ |
    ⟨i, rfl, rfl, rfl⟩ | ⟨i, l, rfl, rfl, rfl⟩ | ⟨i, l, rfl, rfl, rfl⟩ |
    ⟨i, l, l', hl, rfl, rfl, rfl⟩ | ⟨i, l, rfl, rfl, rfl⟩ | ⟨i, l, rfl, rfl, rfl⟩ |
    ⟨i, l, rfl, rfl, rfl⟩ | ⟨i, l, l', hl, rfl, rfl, rfl⟩ | ⟨i, l, rfl, rfl, rfl⟩
  · exact genFoam_sigma_psi rouquierImage_unit rouquierImage_cross rouquierImage_counit hij
      (if_neg hij) hx
  · exact genFoam_psi_sigma rouquierImage_unit rouquierImage_cross rouquierImage_counit hij
      (if_neg hij)
      ((wordBounded_EF_iff_FE hij).2 hx)
  all_goals
    obtain ⟨eψ, eφ, eχ⟩ := genFoam_rouquier_extra hρ (lam := mu) i
    have H := hρ i mu
  · simp only [map_sub, map_add, map_sum, map_mul, map_pow, map_one, genFoam_rouquier_sigma,
      (genFoam_rouquier_dotted (ψ := ψ) (φ := φ) (χ := χ) (i := i) (lam := mu) _).1]
    refine ((FoamEq.add (FoamEq.mul_left sameSigmaFoam_mem eψ)
      (FoamEq.sum _ fun l _ => FoamEq.mul_left (dottedCapFoam_mem _) (eφ l))).sub
      (FoamEq.refl 1)).trans ?_
    rw [Fin.sum_univ_eq_sum_range fun l => dottedCapFoam n k mu i l * φ i mu l]
    exact (H.sigma_psi.sub (FoamEq.refl 1)).trans (.of_eq (sub_self _))
  · simp only [map_sub, map_add, map_sum, map_mul, map_pow, map_one, genFoam_rouquier_sigma,
      mul_assoc, (genFoam_rouquier_dotted (ψ := ψ) (φ := φ) (χ := χ) (i := i) (lam := mu) _).2]
    refine ((FoamEq.add (eψ.mul_right sameSigmaFoam_mem)
      (FoamEq.sum _ fun l _ => (eχ l).mul_right (dottedCupFoam_mem _))).sub
      (FoamEq.refl 1)).trans ?_
    rw [Fin.sum_univ_eq_sum_range fun l => χ i mu l * dottedCupFoam n k mu i l]
    exact (H.psi_sigma.sub (FoamEq.refl 1)).trans (.of_eq (sub_self _))
  · simp only [map_mul, map_pow, mul_assoc,
      (genFoam_rouquier_dotted (ψ := ψ) (φ := φ) (χ := χ) (i := i) (lam := mu) _).1]
    exact (eψ.mul_right (dottedCapFoam_mem _)).trans (H.psi_cap l l.2)
  · simp only [map_mul, genFoam_rouquier_sigma]
    exact ((eφ l).mul_right sameSigmaFoam_mem).trans (H.phi_sigma l l.2)
  · simp only [map_mul, map_pow, mul_assoc,
      (genFoam_rouquier_dotted (ψ := ψ) (φ := φ) (χ := χ) (i := i) (lam := mu) _).1]
    exact ((eφ l').mul_right (dottedCapFoam_mem _)).trans
      ((H.phi_cap l' l'.2 l l.2).trans (.of_eq (if_neg (Fin.val_injective.ne hl))))
  · simp only [map_sub, map_mul, map_pow, map_one, mul_assoc,
      (genFoam_rouquier_dotted (ψ := ψ) (φ := φ) (χ := χ) (i := i) (lam := mu) _).1]
    exact ((((eφ l).mul_right (dottedCapFoam_mem _)).trans
      ((H.phi_cap l l.2 l l.2).trans (.of_eq (if_pos rfl)))).sub (FoamEq.refl 1)).trans
      (.of_eq (sub_self _))
  · simp only [map_mul, genFoam_rouquier_sigma]
    exact (FoamEq.mul_left sameSigmaFoam_mem (eχ l)).trans (H.sigma_chi l l.2)
  · simp only [map_mul, map_pow,
      (genFoam_rouquier_dotted (ψ := ψ) (φ := φ) (χ := χ) (i := i) (lam := mu) _).2]
    exact (FoamEq.mul_left (dottedCupFoam_mem _) eψ).trans (H.cup_psi l l.2)
  · simp only [map_mul, map_pow,
      (genFoam_rouquier_dotted (ψ := ψ) (φ := φ) (χ := χ) (i := i) (lam := mu) _).2]
    exact (FoamEq.mul_left (dottedCupFoam_mem _) (eχ l')).trans
      ((H.cup_chi l' l'.2 l l.2).trans (.of_eq (if_neg (Fin.val_injective.ne hl))))
  · simp only [map_sub, map_mul, map_pow, map_one,
      (genFoam_rouquier_dotted (ψ := ψ) (φ := φ) (χ := χ) (i := i) (lam := mu) _).2]
    exact (((FoamEq.mul_left (dottedCupFoam_mem _) (eχ l)).trans
      ((H.cup_chi l l.2 l l.2).trans (.of_eq (if_pos rfl)))).sub (FoamEq.refl 1)).trans
      (.of_eq (sub_self _))

end FoamCat
