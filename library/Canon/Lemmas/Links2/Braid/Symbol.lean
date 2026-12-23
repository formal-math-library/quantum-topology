import Canon.Lemmas.Braid.DiagramClass
import Canon.Lemmas.Braid.VassilievAugmentation

/-!
# The values of a Vassiliev invariant of braids on chord diagrams

Let `v` be a Vassiliev invariant of order at most `k` of the braids with permutation `s`. The value
of `v` on a singular braid with permutation `s` and `k` double points is the value at its chord
diagram of a linear map on horizontal chord diagrams.

* `Braid.exists_apply_chordDiagram_eq_skeinExtension`: this linear map.
* `Braid.exists_toPerm_eq_chordDiagram_eq_ofWord`: every word of chords is the chord diagram of a
  singular braid with prescribed permutation.
-/

namespace Braid

open ChordDiagram GroupAlgebra MonoidAlgebra SingularBraidMonoid

variable {R : Type*} [CommRing R] {n : ℕ} {A : Type*} [AddCommGroup A] [Module R A]

/-- Every word of chords is the chord diagram of a singular braid with prescribed permutation. -/
theorem exists_toPerm_eq_chordDiagram_eq_ofWord (R : Type*) [CommRing R] (s : Equiv.Perm (Fin n))
    (w : List (Chord n)) : ∃ x : SingularBraidMonoid n, SingularBraidMonoid.toPerm n x = s ∧
      x.doublePoints = w.length ∧ chordDiagram R n x = HorizontalAlgebra.ofWord R w := by
  obtain ⟨x, hx₁, hx₂, hx₃⟩ := exists_singular_chordDiagram_eq_ofWord R w
  obtain ⟨b, hb⟩ := BraidGroup.toPerm_surjective n s
  exact ⟨x * ofBraid n b, by rw [map_mul, hx₁, one_mul, toPerm_ofBraid, hb], by
    rw [doublePoints_mul, doublePoints_ofBraid, add_zero, hx₂], by
    rw [chordDiagram_mul_ofBraid, hx₃]⟩

/-- The linear extension of a function on braids to the group algebra. -/
private noncomputable def linearExtension (R : Type*) [CommRing R] [Module R A]
    (v : BraidGroup n → A) : MonoidAlgebra R (BraidGroup n) →ₗ[R] A :=
  Finsupp.linearCombination R v ∘ₗ (coeffLinearEquiv R).toLinearMap

private theorem linearExtension_single (v : BraidGroup n → A) (b : BraidGroup n) (r : R) :
    linearExtension R v (single b r) = r • v b := by
  simp [linearExtension]

/-- The extension by the skein relation is the linear extension, over every ring. -/
private theorem linearExtension_desingularize (v : BraidGroup n → A) (x : SingularBraidMonoid n) :
    linearExtension R v (desingularize R n x) = skeinExtension v x := by
  have h₁ : desingularize R n x =
      mapRingHom (BraidGroup n) (Int.castRingHom R) (desingularize ℤ n x) := by
    induction x using SingularBraidMonoid.induction_on with
    | one => simp
    | braid b x ih => simp [ih]
    | tau i x ih => simp [ih, desingularize_τ]
  have h₂ : ∀ z : MonoidAlgebra ℤ (BraidGroup n),
      linearExtension R v (mapRingHom (BraidGroup n) (Int.castRingHom R) z) =
        Finsupp.linearCombination ℤ v z.coeff := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | single b r => simp [linearExtension_single, Int.cast_smul_eq_zsmul]
  rw [h₁, h₂, skeinExtension]

/-- The value of a Vassiliev invariant of order at most `k` on the singular braids with `k` double
points is the value of a linear map at their chord diagrams. -/
theorem exists_apply_chordDiagram_eq_skeinExtension (R : Type*) [CommRing R] [Module R A]
    {s : Equiv.Perm (Fin n)} {k : ℕ} {v : BraidGroup n → A} (hv : IsVassilievOn s k v) :
    ∃ W : HorizontalAlgebra R n →ₗ[R] A, ∀ x : SingularBraidMonoid n,
      SingularBraidMonoid.toPerm n x = s → x.doublePoints = k →
        W (chordDiagram R n x) = skeinExtension v x := by
  obtain ⟨b, hb⟩ := BraidGroup.toPerm_surjective n s
  let g : MonoidAlgebra R ↥(PureBraidGroup n) →ₗ[R] A := linearExtension R v ∘ₗ
    LinearMap.mulRight R (single b 1) ∘ₗ (subgroupIncl R (PureBraidGroup n)).toLinearMap
  have hg : ∀ (x : SingularBraidMonoid n) (y : MonoidAlgebra R ↥(PureBraidGroup n)),
      desingularize R n x = subgroupIncl R (PureBraidGroup n) y →
        g y = skeinExtension v (x * ofBraid n b) := by
    intro x y hy
    rw [← linearExtension_desingularize (R := R), map_mul, hy, desingularize_ofBraid]
    rfl
  have hI : ((augmentationIdealB R ↥(PureBraidGroup n) ^ (k + 1)).restrictScalars R).submoduleOf
      ((augmentationIdealB R ↥(PureBraidGroup n) ^ k).restrictScalars R) ≤
        LinearMap.ker (g.domRestrict _) := by
    rintro ⟨y, _⟩ hy
    have hy' : y ∈ augPow R ↥(PureBraidGroup n) (k + 1) := by
      rw [← augmentationIdeal_pow_restrictScalars]
      exact hy
    have hle : augPow R ↥(PureBraidGroup n) (k + 1) ≤ LinearMap.ker g := by
      rw [← span_singular_eq_augPow]
      refine Submodule.span_le.2 ?_
      rintro z ⟨x, hx, hxk, hz⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hg x z hz.symm]
      exact hv _ (by rw [map_mul, hx, one_mul, toPerm_ofBraid, hb]) (by simp [hxk])
    exact hle hy'
  have hk : ∀ x : SingularBraidMonoid n, x.doublePoints = k →
      chordDiagram R n x ∈ HorizontalAlgebra.gradedPart R n k := by
    rintro x rfl
    exact chordDiagram_mem_gradedPart R x
  refine ⟨Submodule.liftQ _ (g.domRestrict _) hI ∘ₗ diagramClass R n k ∘ₗ
    DirectSum.component R ℕ (fun i => ↥(HorizontalAlgebra.gradedPart R n i)) k ∘ₗ
      (DirectSum.decomposeLinearEquiv (HorizontalAlgebra.gradedPart R n)).toLinearMap,
    fun x hx hxk => ?_⟩
  have hx' : SingularBraidMonoid.toPerm n (x * ofBraid n b⁻¹) = 1 := by
    rw [map_mul, toPerm_ofBraid, map_inv, hx, hb, mul_inv_cancel]
  have hxk' : (x * ofBraid n b⁻¹).doublePoints = k := by simp [hxk]
  obtain ⟨y, hy, hyx⟩ := exists_subgroupIncl_eq_desingularize R hx'
  have hy' : y ∈ (augmentationIdealB R ↥(PureBraidGroup n) ^ k).restrictScalars R := by
    rw [augmentationIdeal_pow_restrictScalars, ← hxk']
    exact hy
  have h := diagramClass_chordDiagram hx' hxk' ⟨chordDiagram R n x, hk x hxk⟩ ⟨y, hy'⟩
    (chordDiagram_mul_ofBraid R x b⁻¹).symm hyx.symm
  have hd : DirectSum.decompose (HorizontalAlgebra.gradedPart R n) (chordDiagram R n x) k =
      (⟨chordDiagram R n x, hk x hxk⟩ : ↥(HorizontalAlgebra.gradedPart R n k)) :=
    Subtype.ext (DirectSum.decompose_of_mem_same _ (hk x hxk))
  change Submodule.liftQ _ (g.domRestrict _) hI (diagramClass R n k
    (DirectSum.decompose (HorizontalAlgebra.gradedPart R n) (chordDiagram R n x) k)) = _
  rw [hd, h, Submodule.liftQ_apply]
  change g y = _
  rw [hg _ y hyx, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

end Braid
