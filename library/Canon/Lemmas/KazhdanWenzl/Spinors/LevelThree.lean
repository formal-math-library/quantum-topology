/-
The category of `so(7)` at level three with its spinors is not determined by the braiding of the
vector representation.
-/
import Canon.Lemmas.KazhdanWenzl.Spinors.OddClasses
import Canon.Lemmas.KazhdanWenzl.Spinors.Parity
import Canon.Lemmas.KazhdanWenzl.Spinors.VectorSquare
import Canon.Lemmas.TensorCat.OrthogonalLevel.GaussSumAlcove
import Canon.Lemmas.TensorCat.OrthogonalLevel.VectorFamily
import Canon.Lemmas.Tilting.LowRank.FrobeniusPerron

/-!
# Spinors and the eigenvalues of the braiding

At a root of unity the eigenvalues of the braiding of the vector representation determine the part
that this representation generates in the category of an orthogonal quantum group
(`TubaWenzl.braiding_eigenvalues_determine`). They do not determine the whole category. That of
`so(7)` at level three has thirteen simple objects, all of them self-dual. Five of them are spinors.
As this number is odd, the braiding and its negative on two spinors are not equivalent.

* `TubaWenzl.not_braiding_eigenvalues_determine_spinors`: the counterexample.
-/

open CategoryTheory Limits MonoidalCategory TensorCat Tilting QuantumGroup
  QuantumGroup.CartanDatum QuantumGroup.CartanDatum.FiniteTypes

namespace TubaWenzl

/-- The weights of `so(7)` at level three. -/
theorem mem_alcove_typeB_three_iff (x : Fin 3 → ℤ) :
    x ∈ (typeB 3).alcove 16 ↔ (∀ i, 0 ≤ x i) ∧ x 0 + 2 * x 1 + x 2 ≤ 3 := by
  have h := OrthogonalLevel.mem_alcove_typeB_iff (n := 1) (κ := 8) x
  rw [lacingNumber_typeB] at h
  refine h.trans (and_congr_right fun _ => ?_)
  have h0 := weightCoord_eq_add (x + (typeB 3).rho) 0 1 rfl
  have h1 := weightCoord_eq_add (x + (typeB 3).rho) 1 2 rfl
  have h2 := weightCoord_last (x + (typeB 3).rho) 2 rfl
  simp only [Pi.add_apply, rho] at h0 h1 h2
  rw [h0, h1, h2]
  omega

/-- The vector representation of `so(7)` exists at level three. -/
theorem vectorWeight_mem_alcove_three : vectorWeight .B 3 ∈ (typeB 3).alcove 16 := by
  refine (mem_alcove_typeB_three_iff _).2 ⟨fun i => ?_, by decide⟩
  fin_cases i <;> decide

/-- At level three `so(7)` has five spinors. -/
theorem card_spinors_three {l : ℕ} (hl : l = 16) :
    Nat.card {x : (typeB 3).alcove l // Odd (x.1 2)} = 5 := by
  subst hl
  let F : Finset (Fin 3 → ℤ) := {![0, 0, 1], ![1, 0, 1], ![2, 0, 1], ![0, 1, 1], ![0, 0, 3]}
  have hF : ∀ x : Fin 3 → ℤ, (x ∈ (typeB 3).alcove 16 ∧ Odd (x 2)) ↔ x ∈ F := by
    intro x
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, x = ![a, b, c] := ⟨x 0, x 1, x 2, by
      funext i; fin_cases i <;> rfl⟩
    rw [mem_alcove_typeB_three_iff, Int.odd_iff]
    simp [F, Fin.forall_fin_succ]
    omega
  rw [Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∈ (typeB 3).alcove 16)
    fun x => Odd (x 2)).trans (Equiv.subtypeEquivRight hF)), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  decide

/-- The square of the vector representation of `so(7)` at level three. -/
theorem exists_hasThreeSummandSquare_typeB {ζ : ℂˣ} (hζ : orderOf (ζ ^ 2) = 16)
    {V : quantumGroupCategory (typeB 3) ζ}
    (hV : quantumGroupCategory.HasHighestWeight (typeB 3) ζ (vectorWeight .B 3) V) :
    ∃ Y Z W, HasThreeSummandSquare V Y Z ∧ IsHookObject V W := by
  have hC : (typeB 3).IsSimple := isSimple_typeB
  have hmem := hζ.symm ▸ vectorWeight_mem_alcove_three
  have hVs : Simple V := hV.simple hC hmem
  have hF := (quantumGroupCategory.exists_simple_family hC _ hmem).1
  obtain ⟨two, M, L, ho, -, hL⟩ := exists_isVectorSublabelling_typeB (n := 3) (by decide)
    (C := typeB 3) rfl hC hmem hV
  obtain ⟨rfl, rfl⟩ : two = true ∧ M = 3 := by
    rw [hζ] at ho
    cases two
    · rw [if_neg (by decide)] at ho
      omega
    · rw [if_pos rfl] at ho
      exact ⟨rfl, by omega⟩
  have hL' : IsVectorSublabelling (A := quantumGroupCategory (typeB 3) ζ)
    (weightsB 3 true 3) {x | x 2 ≠ 0} L V := hL
  exact hL'.exists_square

/-- Up to isomorphism the category of `so(7)` at level three has an odd number of odd simple
objects, the spinors, and all its simple objects are self-dual. -/
theorem exists_grading_three {s : ℂˣ} (hs : orderOf ((s ^ (typeB 3).index) ^ 2) = 16)
    [IsFusion ℂ (quantumGroupCategory (typeB 3) (s ^ (typeB 3).index))]
    {V : quantumGroupCategory (typeB 3) (s ^ (typeB 3).index)}
    (hV : quantumGroupCategory.HasHighestWeight (typeB 3) (s ^ (typeB 3).index)
      (vectorWeight .B 3) V) :
    ∃ γ : TensorCat.Grading (Multiplicative (ZMod 2))
        (quantumGroupCategory (typeB 3) (s ^ (typeB 3).index)),
      (∀ a : TensorCat.SimpleClass (quantumGroupCategory (typeB 3) (s ^ (typeB 3).index)),
        Module.finrank ℂ (𝟙_ _ ⟶ a.out ⊗ a.out) = 1) ∧
      Odd (Nat.card {a : TensorCat.SimpleClass (quantumGroupCategory (typeB 3)
        (s ^ (typeB 3).index)) // γ.component (Multiplicative.ofAdd 1) a.out}) ∧
      γ.component (Multiplicative.ofAdd 0) V := by
  have h2 : 2 ∣ orderOf ((s ^ (typeB 3).index) ^ 2) := by rw [hs]; decide
  have hκ : 2 * 3 ≤ orderOf ((s ^ (typeB 3).index) ^ 2) / 2 + 1 := by rw [hs]; decide
  obtain ⟨γ, φ, hφ, hγ⟩ := exists_spinorGrading (n := 3) (by decide) h2 hκ
  refine ⟨γ, fun a => finrank_unit_hom_tensor_self_typeB (by decide) h2 hκ a.out, ?_, ?_⟩
  · rw [← Nat.card_congr (φ.subtypeEquiv fun x => ?_), card_spinors_three hs]
    · decide
    · refine Iff.trans ?_ (hγ x _).symm
      rw [Int.odd_iff, Multiplicative.ofAdd.injective.eq_iff, ← Int.cast_one (R := ZMod 2),
        ZMod.intCast_eq_intCast_iff]
      exact Iff.rfl
  · have hmem := hs.symm ▸ vectorWeight_mem_alcove_three
    obtain ⟨e⟩ := (hφ ⟨_, hmem⟩).nonempty_iso isSimple_typeB _ hV
    exact γ.of_iso e ((hγ ⟨_, hmem⟩ _).2 rfl)

/-- The vector representation of `so(7)` at level three. -/
theorem exists_vector_three : ∃ (s : ℂˣ)
    (V : quantumGroupCategory (typeB 3) (s ^ (typeB 3).index)),
    orderOf ((s ^ (typeB 3).index) ^ 2) = 16 ∧
      quantumGroupCategory.HasHighestWeight (typeB 3) (s ^ (typeB 3).index)
        (vectorWeight .B 3) V := by
  have hC : (typeB 3).IsSimple := isSimple_typeB
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, orderOf ((s ^ (typeB 3).index) ^ 2) = 16 := by
    have h := orderOf_of_eq_exp (typeB 3) hC (κ := 8) (by rw [dualCoxeterNumber_typeB]; decide)
      (s := Units.mk0 _ (Complex.exp_ne_zero _)) rfl
    exact ⟨_, h.2.trans (by rw [lacingNumber_typeB])⟩
  have hmem := hs.symm ▸ vectorWeight_mem_alcove_three
  obtain ⟨hF, T, hT, -⟩ := quantumGroupCategory.exists_simple_family hC _ hmem
  exact ⟨s, (quantumGroupCategory.functor _ _).obj (T (vectorWeight .B 3)), hs, _,
    (hT _ hmem).1, ⟨Iso.refl _⟩⟩

/-- **With the spinors the eigenvalues of the braiding do not determine the category.** The
Grothendieck ring of the whole category of `so(7)` at level three, the semisimple quotient for a
quantum group of type `B` at a root of unity, has two braided categorifications in which the
objects `X` and `X'` of the class of the vector representation have squares with three matching
summands, the same eigenvalues `a`, `b`, `c` of the braiding and the same self-duality scalar `d`,
but which are not braided equivalent: with the spinors the assertion of
`TubaWenzl.braiding_eigenvalues_determine` is false. -/
theorem not_braiding_eigenvalues_determine_spinors :
    ∃ (s : ℂˣ) (V : quantumGroupCategory (typeB 3) (s ^ (typeB 3).index)),
      orderOf ((s ^ (typeB 3).index) ^ 2) = 16 ∧
      quantumGroupCategory.HasHighestWeight (typeB 3) (s ^ (typeB 3).index) (vectorWeight .B 3) V ∧
      (∃ W, IsHookObject V W) ∧
      ∃ (𝒞 𝒞' : BraidedCategorification.{0, 1, 0, 1} ℂ (GrothendieckRing.simpleClasses
        (quantumGroupCategory (typeB 3) (s ^ (typeB 3).index))))
        (X Y Z : 𝒞.C) (X' Y' Z' : 𝒞'.C) (a b c d : ℂ),
        𝒞.iso.1 (GrothendieckRing.mk V) = GrothendieckRing.mk X ∧
        𝒞'.iso.1 (GrothendieckRing.mk V) = GrothendieckRing.mk X' ∧
        𝒞.iso.1.symm (GrothendieckRing.mk Y) = 𝒞'.iso.1.symm (GrothendieckRing.mk Y') ∧
        𝒞.iso.1.symm (GrothendieckRing.mk Z) = 𝒞'.iso.1.symm (GrothendieckRing.mk Z') ∧
        (Simple X ∧ Simple Y ∧ Simple Z ∧ IsEmpty (Y ≅ Z) ∧ IsEmpty (Y ≅ 𝟙_ 𝒞.C) ∧
          IsEmpty (Z ≅ 𝟙_ 𝒞.C) ∧ Nonempty (X ⊗ X ≅ 𝟙_ 𝒞.C ⊞ (Y ⊞ Z))) ∧
        (Simple X' ∧ Simple Y' ∧ Simple Z' ∧ IsEmpty (Y' ≅ Z') ∧ IsEmpty (Y' ≅ 𝟙_ 𝒞'.C) ∧
          IsEmpty (Z' ≅ 𝟙_ 𝒞'.C) ∧ Nonempty (X' ⊗ X' ≅ 𝟙_ 𝒞'.C ⊞ (Y' ⊞ Z'))) ∧
        (rSymbol ℂ X X (𝟙_ 𝒞.C) = a • LinearMap.id ∧ rSymbol ℂ X X Y = b • LinearMap.id ∧
          rSymbol ℂ X X Z = c • LinearMap.id) ∧
        (rSymbol ℂ X' X' (𝟙_ 𝒞'.C) = a • LinearMap.id ∧ rSymbol ℂ X' X' Y' = b • LinearMap.id ∧
          rSymbol ℂ X' X' Z' = c • LinearMap.id) ∧
        IsSelfDualityScalar ℂ X d ∧ IsSelfDualityScalar ℂ X' d ∧
        ∀ (F : 𝒞.C ⥤ 𝒞'.C) [F.Braided], ¬ IsBraidedEquivalence ℂ F := by
  refine exists_vector_three.elim fun s h => h.elim fun V h => ?_
  have hC : (typeB 3).IsSimple := isSimple_typeB
  have hF := (quantumGroupCategory.exists_simple_family hC _
    (h.1.symm ▸ vectorWeight_mem_alcove_three)).1
  refine (quantumGroupCategory.exists_isRMatrixRibbon_isRibbon _ hC.1 s).elim fun _ _ =>
    (exists_grading_three h.1 h.2).elim fun γ hγ =>
      (exists_hasThreeSummandSquare_typeB h.1 h.2).elim fun Y h' => h'.elim fun Z h' =>
        h'.elim fun W hW => ?_
  exact ⟨s, V, h.1, h.2, ⟨W, hW.2⟩, exists_not_isBraidedEquivalence γ hγ.1 hγ.2.1 hγ.2.2 hW.1⟩

end TubaWenzl
