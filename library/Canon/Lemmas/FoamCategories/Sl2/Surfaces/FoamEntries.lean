/-
The entries of foams between drawn sl2 ladders.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.Universal

/-!
# Entries of foams between ladders

A foam between two webs has a matrix, with an entry for each pair of families of heights of the two
webs.  The values of its closures are bilinear in this matrix.  The entries of the surface of a
composite of elementary foams are those of its evaluation on coloured ladders.

* `FoamCat.Sl2.foamEntry`: the entries with values for the pigments.
* `FoamCat.Sl2.map_polynomialValue_stack_stack`: closures.
* `FoamCat.Sl2.Draws.foamEntry_eq`: the entries of composites of elementary foams.
* `FoamCat.Sl2.cellEntry`, `FoamCat.Sl2.map_surfaceValue_eq_sum`: combinations of them.
* `FoamCat.Sl2.entryMap`: the operator on coloured ladders of a foam that changes nothing outside.
-/

open PresentedBicategory GlFoam GlFoam.Brick FoamBetween
open Finsupp (single)
open MvPolynomial (X)

noncomputable section

namespace FoamCat.Sl2

set_option maxSynthPendingDepth 3

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ : Labels m}
  {p q : Rows m} {H₀ H : ℤ × ℤ →₀ ℤ}
  {g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2}

/-- The entry of the matrix of a foam at two families of heights, with values for the pigments. -/
def foamEntry (φ : MvPolynomial (Fin 2) ℤ →+* K) (W : FoamBetween (web H₀) (web H))
    (b₀ : HeightFamily H₀ 2) (b : HeightFamily H 2) : K :=
  specialValue φ (colourMatrix 2 W (familyColouring H₀ b₀.1) (familyColouring H b.1))

/-- The colour vector of a stack through the entries of the upper foam. -/
theorem specialValue_colourVector_stack (hφ : φ (X 0) ≠ φ (X 1))
    (A : FoamBetween PlaneWeb.empty (web H₀)) (W : FoamBetween (web H₀) (web H))
    (b : HeightFamily H 2) : specialValue φ (colourVector 2 (A.stack W) (familyColouring H b.1)) =
      ∑ b₀ : HeightFamily H₀ 2, specialValue φ (colourVector 2 A (familyColouring H₀ b₀.1)) *
        foamEntry φ W b₀ b := by
  have hφ' := injective_of_ne hφ
  have h : colourVector 2 (A.stack W) (familyColouring H b.1) = ∑ b₀ : HeightFamily H₀ 2,
      colourVector 2 A (familyColouring H₀ b₀.1) *
        colourMatrix 2 W (familyColouring H₀ b₀.1) (familyColouring H b.1) :=
    (congrFun (FoamBetween.colourVector_stack A W) _).trans
      (sum_colourVector_mul A fun γ => colourMatrix 2 W γ (familyColouring H b.1))
  have hv := fun b₀ : HeightFamily H₀ 2 =>
    colourVector_mem_specialisable hφ' A (familyColouring H₀ b₀.1)
  have hW := fun b₀ : HeightFamily H₀ 2 => colourMatrix_mem_specialisable hφ' W
    (familyColouring H₀ b₀.1) (familyColouring H b.1)
  rw [h, specialValue_sum fun b₀ _ => mul_mem (hv b₀) (hW b₀)]
  exact Finset.sum_congr rfl fun b₀ _ => specialValue_mul (hv b₀) (hW b₀)

/-- **The value of a closure** is bilinear in the entries. -/
theorem map_polynomialValue_stack_stack (hφ : φ (X 0) ≠ φ (X 1))
    (A : FoamBetween PlaneWeb.empty (web H₀)) (W : FoamBetween (web H₀) (web H))
    (B : FoamBetween (web H) PlaneWeb.empty) :
    φ (((A.stack W).stack B).toDecoratedFoam.polynomialValue 2 ℤ).1 =
      ∑ b₀ : HeightFamily H₀ 2, ∑ b : HeightFamily H 2,
        specialValue φ (colourVector 2 A (familyColouring H₀ b₀.1)) * foamEntry φ W b₀ b *
          specialValue φ (colourCovector 2 B (familyColouring H b.1)) := by
  have hφ' := injective_of_ne hφ
  have h := (algebraMap_polynomialValue_int (A.stack W) B).trans
    (sum_colourVector_mul (A.stack W) (colourCovector 2 B))
  have hv := fun b : HeightFamily H 2 =>
    colourVector_mem_specialisable hφ' (A.stack W) (familyColouring H b.1)
  have hc := fun b : HeightFamily H 2 =>
    colourCovector_mem_specialisable hφ' B (familyColouring H b.1)
  rw [← specialValue_algebraMap φ, Finset.sum_comm]
  refine (congrArg (specialValue φ) h).trans ((specialValue_sum fun b _ =>
    mul_mem (hv b) (hc b)).trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [specialValue_mul (hv b) (hc b), specialValue_colourVector_stack hφ, Finset.sum_mul]

/-- The factor between the entries of a foam and its operator on coloured ladders. -/
def ladderGauge (φ : MvPolynomial (Fin 2) ℤ →+* K)
    (g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2) (p : Rows m) (b : HeightFamily H 2) :
    K :=
  specialValue φ (g H b) * rowGauge (φ (X 0) - φ (X 1)) b.1 p 0

/-- The factor is not zero. -/
theorem ladderGauge_ne_zero (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g) (p : Rows m)
    (b : HeightFamily H 2) : ladderGauge φ g p b ≠ 0 :=
  mul_ne_zero (hg.isSpecialUnit (injective_of_ne hφ) b).2
    (rowGauge_ne_zero (sub_ne_zero.2 hφ) _ _ _)

open Classical in
/-- The combination of coloured ladders of a foam. -/
theorem foamVector_eq_sum (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g)
    (A : FoamBetween PlaneWeb.empty (web H)) (p : Rows m) (o : Fin 2 → ℤ × ℤ →₀ ℤ) :
    foamVector φ g A p o = ∑ b : HeightFamily H 2, if IsOutside m p.length o b.1 then
      single (rowPath b.1 p 0) (specialValue φ (colourVector 2 A (familyColouring H b.1)) *
        ladderGauge φ g p b) else 0 := by
  have hφ' := injective_of_ne hφ
  exact Finset.sum_congr rfl fun b _ => if_congr Iff.rfl (congrArg (single _)
    ((congrArg (· * _) (specialValue_mul (colourVector_mem_specialisable hφ' A _)
      (hg.isSpecialUnit hφ' b).1)).trans (mul_assoc _ _ _))) rfl

/-- The coefficient of a coloured ladder. -/
theorem foamVector_rowPath (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g) (hH : Shows ℓ p H)
    (A : FoamBetween PlaneWeb.empty (web H)) (b : HeightFamily H 2) :
    foamVector φ g A p b.1 (rowPath b.1 p 0) =
      specialValue φ (colourVector 2 A (familyColouring H b.1)) * ladderGauge φ g p b :=
  (foamVector_apply hH A b).trans ((congrArg (· * _) (specialValue_mul
    (colourVector_mem_specialisable (injective_of_ne hφ) A _)
      (hg.isSpecialUnit (injective_of_ne hφ) b).1)).trans (mul_assoc _ _ _))

/-- The colour vectors of foams into a web span all functions on its families of heights. -/
theorem span_colourVector_eq_top (hφ : φ (X 0) ≠ φ (X 1)) (H : ℤ × ℤ →₀ ℤ) :
    Submodule.span K (Set.range fun (A : FoamBetween PlaneWeb.empty (web H))
      (b : HeightFamily H 2) => specialValue φ (colourVector 2 A (familyColouring H b.1))) = ⊤ :=
  span_family_eq_top ((hasIntegralSplitting_web 2 H).span_eq_top (injective_of_ne hφ)).1
    (w := fun _ => 1) (fun _ => one_ne_zero) fun _ _ _ => (mul_one _).symm

/-- **The entries of composites of elementary foams** are those of the evaluation. -/
theorem Draws.foamEntry_eq (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0) (hg : IsGauge g)
    {d : List (Layer (Rung m) (Gen m))} {n : SymPoly 2 ℤ} {T : Continuation H₀ H}
    (h : Draws ℓ p q d n T) {D : FoamBetween (web H₀) (web H)}
    (hD : ∀ A : FoamBetween PlaneWeb.empty (web H₀),
      colourVector 2 (T _ A) = colourVector 2 (A.stack D))
    {b₀ : HeightFamily H₀ 2} {b : HeightFamily H 2} (hb : IsOutside m p.length b₀.1 b.1) :
    φ n.1 * foamEntry φ D b₀ b * ladderGauge φ g q b = ladderGauge φ g p b₀ *
      Colouring.evaluation (dotVar φ) (d.map (FreeAlgebra.ι ℤ)).prod (single (rowPath b₀.1 p 0) 1)
        (rowPath b.1 q 0) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : HeightFamily H₀ 2 → K, ∀ a, r a = if IsOutside m p.length b.1 a.1 then
      ladderGauge φ g p a * Colouring.evaluation (dotVar φ) (d.map (FreeAlgebra.ι ℤ)).prod
        (single (rowPath a.1 p 0) 1) (rowPath b.1 q 0) else 0 := ⟨_, fun _ => rfl⟩
  let L₁ : (HeightFamily H₀ 2 → K) →ₗ[K] K := ∑ a : HeightFamily H₀ 2,
    (φ n.1 * foamEntry φ D a b * ladderGauge φ g q b) • LinearMap.proj a
  let L₂ : (HeightFamily H₀ 2 → K) →ₗ[K] K := ∑ a : HeightFamily H₀ 2, r a • LinearMap.proj a
  have hL : L₁ = L₂ := LinearMap.ext_on_range (span_colourVector_eq_top hφ H₀) fun A => by
    have e := congrArg (· (rowPath b.1 q 0)) (h.foamVector_eq hφ h0 hg A b.1)
    simp only [Finsupp.smul_apply, smul_eq_mul] at e
    have e₁ : foamVector φ g (T _ A) q b.1 (rowPath b.1 q 0) =
        (∑ a : HeightFamily H₀ 2, specialValue φ (colourVector 2 A (familyColouring H₀ a.1)) *
          foamEntry φ D a b) * ladderGauge φ g q b :=
      (foamVector_rowPath hφ hg h.shows _ b).trans (congrArg (· * _) ((congrArg (specialValue φ)
        (congrFun (hD A) _)).trans (specialValue_colourVector_stack hφ A D b)))
    have e₂ : Colouring.evaluation (dotVar φ) (d.map (FreeAlgebra.ι ℤ)).prod
        (foamVector φ g A p b.1) (rowPath b.1 q 0) =
          ∑ a : HeightFamily H₀ 2, r a *
            specialValue φ (colourVector 2 A (familyColouring H₀ a.1)) := by
      rw [foamVector_eq_sum hφ hg, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hr]
      split_ifs
      · rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
        ring
      · simp
    rw [e₁, e₂] at e
    simp only [L₁, L₂, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [← e, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have := DFunLike.congr_fun hL (Pi.single b₀ 1)
  have hb' : IsOutside m p.length b.1 b₀.1 := fun x i j hij => (hb x i j hij).symm
  simp only [L₁, L₂, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] at this
  rw [this, hr, if_pos hb']

open Classical in
/-- The entries of a combination of elementary foams between two families of heights. -/
def cellEntry (φ : MvPolynomial (Fin 2) ℤ →+* K)
    (g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2) (c : Cell m) (p q : Rows m)
    (b₀ : HeightFamily H₀ 2) (b : HeightFamily H 2) : K :=
  if IsOutside m p.length b₀.1 b.1 then ladderGauge φ g p b₀ *
    Colouring.evaluation (dotVar φ) c (single (rowPath b₀.1 p 0) 1) (rowPath b.1 q 0) /
      ladderGauge φ g q b else 0

/-- **The values of a combination** are bilinear in its entries. -/
theorem map_surfaceValue_eq_sum {θ : Polynomial ℤ →+* K}
    (hθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (hφ : φ (X 0) ≠ φ (X 1))
    (h0 : φ (X 0) + φ (X 1) = 0) (hg : IsGauge g) {c : Cell m} {ψ}
    (h : (c, ψ) ∈ surfaceValues ℓ p q H₀ H)
    (A : FoamBetween PlaneWeb.empty (web H₀)) (B : FoamBetween (web H) PlaneWeb.empty) :
    θ (ψ A B) = ∑ b₀ : HeightFamily H₀ 2, ∑ b : HeightFamily H 2,
      specialValue φ (colourVector 2 A (familyColouring H₀ b₀.1)) * cellEntry φ g c p q b₀ b *
        specialValue φ (colourCovector 2 B (familyColouring H b.1)) := by
  classical
  have hφ' := injective_of_ne hφ
  rw [map_surfaceValue hθ hφ h0 hg h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hu := hg.isSpecialUnit hφ' b
  have hB : specialValue φ (colourCovector 2 B (familyColouring H b.1) / g H b) =
      specialValue φ (colourCovector 2 B (familyColouring H b.1)) * (specialValue φ (g H b))⁻¹ :=
    (congrArg (specialValue φ) (div_eq_mul_inv _ _)).trans
      ((specialValue_mul (colourCovector_mem_specialisable hφ' B _) hu.inv.1).trans
        (congrArg _ hu.specialValue_inv))
  rw [hB, foamVector_eq_sum hφ hg, map_sum, Finsupp.finsetSum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₀ _ => ?_
  have hsymm : IsOutside m p.length b.1 b₀.1 ↔ IsOutside m p.length b₀.1 b.1 :=
    ⟨fun h x i j hij => (h x i j hij).symm, fun h x i j hij => (h x i j hij).symm⟩
  rw [cellEntry, if_congr hsymm rfl rfl]
  split_ifs
  · rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    generalize ladderGauge φ g p b₀ = t
    rw [ladderGauge]
    have h₁ := hu.2
    have h₂ := rowGauge_ne_zero (sub_ne_zero.2 hφ) b.1 q 0
    field_simp
  · simp

/-- The entries of composites of elementary foams. -/
theorem Draws.cellEntry_eq (hφ : φ (X 0) ≠ φ (X 1)) (h0 : φ (X 0) + φ (X 1) = 0) (hg : IsGauge g)
    {d : List (Layer (Rung m) (Gen m))} {n : SymPoly 2 ℤ} {T : Continuation H₀ H}
    (h : Draws ℓ p q d n T) {D : FoamBetween (web H₀) (web H)}
    (hD : ∀ A : FoamBetween PlaneWeb.empty (web H₀),
      colourVector 2 (T _ A) = colourVector 2 (A.stack D))
    {b₀ : HeightFamily H₀ 2} {b : HeightFamily H 2} (hb : IsOutside m p.length b₀.1 b.1) :
    cellEntry φ g (d.map (FreeAlgebra.ι ℤ)).prod p q b₀ b = φ n.1 * foamEntry φ D b₀ b := by
  rw [cellEntry, if_pos hb, ← h.foamEntry_eq hφ h0 hg hD hb,
    mul_div_cancel_right₀ _ (ladderGauge_ne_zero hφ hg q b)]

/-- The values of a foam whose entries are those of combinations of elementary foams. -/
theorem map_value_eq_sum {θ : Polynomial ℤ →+* K}
    (hθ : ∀ s : SymPoly 2 ℤ, φ s.1 = θ (oppositeValue s)) (hφ : φ (X 0) ≠ φ (X 1))
    (h0 : φ (X 0) + φ (X 1) = 0) (hg : IsGauge g) {n : ℕ} {e : Fin n → Cell m} {σ : Fin n → K}
    {ψ : Fin n → FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty →
      Polynomial ℤ} (he : ∀ i, (e i, ψ i) ∈ surfaceValues ℓ p q H₀ H)
    {W : FoamBetween (web H₀) (web H)}
    (hW : ∀ b₀ b, foamEntry φ W b₀ b = ∑ i, σ i * cellEntry φ g (e i) p q b₀ b)
    (A : FoamBetween PlaneWeb.empty (web H₀)) (B : FoamBetween (web H) PlaneWeb.empty) :
    φ (((A.stack W).stack B).toDecoratedFoam.polynomialValue 2 ℤ).1 = ∑ i, σ i * θ (ψ i A B) := by
  rw [map_polynomialValue_stack_stack hφ]
  simp only [map_surfaceValue_eq_sum hθ hφ h0 hg (he _), hW, Finset.mul_sum, Finset.sum_mul]
  refine ((Finset.sum_congr rfl fun b₀ _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b₀ _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Families that are the same as a third one outside are the same outside. -/
theorem IsOutside.trans_symm {L : ℕ} {o a b : Fin 2 → ℤ × ℤ →₀ ℤ} (ha : IsOutside m L o a)
    (hb : IsOutside m L o b) : IsOutside m L a b := fun x i j hij =>
  (hb x i j hij).trans (ha x i j hij).symm

open Classical in
/-- The operator of a foam on coloured ladders, for the heights `o` outside the ladder. -/
def entryMap (φ : MvPolynomial (Fin 2) ℤ →+* K)
    (g : ∀ H : ℤ × ℤ →₀ ℤ, HeightFamily H 2 → RatFunInt 2) (V : FoamBetween (web H₀) (web H))
    (p q : Rows m) (o : Fin 2 → ℤ × ℤ →₀ ℤ) :
    (List (Colouring m) →₀ K) →ₗ[K] (List (Colouring m) →₀ K) :=
  Finsupp.lift (List (Colouring m) →₀ K) K (List (Colouring m)) fun r =>
    ∑ b₀ : HeightFamily H₀ 2 with IsOutside m p.length o b₀.1 ∧ rowPath b₀.1 p 0 = r,
      ∑ b : HeightFamily H 2 with IsOutside m q.length o b.1,
        single (rowPath b.1 q 0) (foamEntry φ V b₀ b * ladderGauge φ g q b / ladderGauge φ g p b₀)

open Classical in
/-- The operator on the coloured ladder of a family. -/
theorem entryMap_single (hH : Shows ℓ p H₀) (V : FoamBetween (web H₀) (web H))
    {o : Fin 2 → ℤ × ℤ →₀ ℤ} {b₀ : HeightFamily H₀ 2} (hb₀ : IsOutside m p.length o b₀.1) :
    entryMap φ g V p q o (single (rowPath b₀.1 p 0) 1) =
      ∑ b : HeightFamily H 2 with IsOutside m q.length o b.1, single (rowPath b.1 q 0)
        (foamEntry φ V b₀ b * ladderGauge φ g q b / ladderGauge φ g p b₀) := by
  have h : (Finset.univ.filter fun a : HeightFamily H₀ 2 => IsOutside m p.length o a.1 ∧
      rowPath a.1 p 0 = rowPath b₀.1 p 0) = {b₀} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => eq_of_rowPath_eq hH (hb₀.trans_symm h.1) h.2, by rintro rfl; exact ⟨hb₀, rfl⟩⟩
  rw [entryMap, Finsupp.lift_apply, Finsupp.sum_single_index (by simp), one_smul, h,
    Finset.sum_singleton]

/-- **The operator of a foam** that joins only families that are equal outside. -/
theorem entryMap_foamVector (hφ : φ (X 0) ≠ φ (X 1)) (hg : IsGauge g) (hH : Shows ℓ p H₀)
    (hpq : p.length = q.length) {V : FoamBetween (web H₀) (web H)}
    (hV : ∀ b₀ b, foamEntry φ V b₀ b ≠ 0 → IsOutside m p.length b₀.1 b.1)
    (A : FoamBetween PlaneWeb.empty (web H₀)) (o : Fin 2 → ℤ × ℤ →₀ ℤ) :
    entryMap φ g V p q o (foamVector φ g A p o) = foamVector φ g (A.stack V) q o := by
  classical
  have h₁ : entryMap φ g V p q o (foamVector φ g A p o) = ∑ b₀ : HeightFamily H₀ 2,
      ∑ b : HeightFamily H 2, if IsOutside m q.length o b.1 then single (rowPath b.1 q 0)
        (specialValue φ (colourVector 2 A (familyColouring H₀ b₀.1)) * foamEntry φ V b₀ b *
          ladderGauge φ g q b) else 0 := by
    rw [foamVector_eq_sum hφ hg, map_sum]
    refine Finset.sum_congr rfl fun b₀ _ => ?_
    split_ifs with hb₀
    · rw [← Finsupp.smul_single_one, map_smul, entryMap_single hH V hb₀, Finset.sum_filter,
        Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs
      · have := ladderGauge_ne_zero hφ hg p b₀
        rw [Finsupp.smul_single']
        congr 1
        field_simp
      · exact smul_zero _
    · rw [map_zero]
      refine (Finset.sum_eq_zero fun b _ => ?_).symm
      split_ifs with hb
      · rw [show foamEntry φ V b₀ b = 0 by
          by_contra h
          have := hV b₀ b h
          exact hb₀ fun x i j hij => (this x i j hij).symm.trans (hb x i j (hpq ▸ hij))]
        simp
      · rfl
  rw [h₁, foamVector_eq_sum hφ hg, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [← Finsupp.single_finsetSum, ← Finset.sum_mul]
    congr 2
    exact (specialValue_colourVector_stack hφ A V b).symm
  · exact Finset.sum_const_zero

end FoamCat.Sl2
