/-
Both sides of the comparison for the empty diagram.
-/
import Canon.FoamCategories.ColouredHomology
import Canon.Lemmas.FoamCategories.Comparison.KilledDiagram
import Canon.Lemmas.FoamCategories.Invariance.KilledWords
import Mathlib.Algebra.Homology.CochainComplexOpposite

/-!
# The empty diagram

The complex of the empty diagram is the identity in degree `0`, and its coloured homology is the
field in parity and degrees `0`.  So scalar functors with the values of a graded space on the
identity have on it the coloured homology tensor that space.

* `FoamCat.nonempty_totalHomology_of_isEmpty`: the homology of no factors.
* `FoamCat.nonempty_colouredKRHomology_nil`: **the coloured homology of the empty diagram**.
* `FoamCat.nonempty_homology_killedDiagram_nil`: **the image of its complex**.
* `FoamCat.exists_colouredHomology_nil`: **the comparison for the empty diagram**.
-/

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits HomologicalComplex
  PresentedBicategory KacMoody MvPolynomial
open scoped ZeroObject

noncomputable section

namespace FoamCat

variable {k : Type} [Field k]

section Factors

open ColouredKR

variable {σ : Type} [IsEmpty σ] {m : ℕ} (F : Fin m → Factor k σ)

/-- **The homology of no factors** is the field in parity and degrees `0`. -/
theorem nonempty_totalHomology_of_isEmpty (hm : m = 0) (wt : σ → ℤ) (ε : ZMod 2) (i j : ℤ) :
    Nonempty (totalHomology F wt ε i j ≃ₗ[k]
      ({_u : Unit // ε = 0 ∧ i = 0 ∧ j = 0} → k)) := by
  subst hm
  have hd : totalD F = 0 := Finsupp.lhom_ext fun g p => by simp [totalD]
  have hδ : totalDelta F = 0 := Finsupp.lhom_ext fun g p => by simp [totalDelta]
  have hB : coboundaries F wt ε i j = ⊥ := by simp [coboundaries, hd, hδ]
  have hC : cocycles F wt ε i j = totalPiece F wt ε i j := by
    simp [cocycles, hd, hδ]
  let g₀ : ∀ l, (F l).Gen := fun l => l.elim0
  have hg : ∀ g : ∀ l, (F l).Gen, g = g₀ := fun g => funext fun l => l.elim0
  by_cases h : ε = 0 ∧ i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h
    let f : k →ₗ[k] Total F ⧸ coboundaries F wt 0 0 0 :=
      (coboundaries F wt 0 0 0).mkQ ∘ₗ
        (Finsupp.lsingle g₀ ∘ₗ Algebra.linearMap k (MvPolynomial σ k))
    have hf : ∀ c, f c ∈ (cocycles F wt 0 0 0).map (coboundaries F wt 0 0 0).mkQ := fun c => by
      refine Submodule.mem_map_of_mem ?_
      rw [hC]
      intro g
      exact ⟨fun hn => absurd (by simp) hn,
        by simpa [hg g] using isWeightedHomogeneous_C wt c⟩
    have hbij : Function.Bijective (f.codRestrict _ hf) := by
      constructor
      · intro c c' hcc
        have := congrArg Subtype.val hcc
        simp only [LinearMap.codRestrict_apply, f, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.eq, hB, Submodule.mem_bot, sub_eq_zero] at this
        simpa using this
      · rintro ⟨q, hq⟩
        obtain ⟨x, -, rfl⟩ := Submodule.mem_map.1 hq
        refine ⟨constantCoeff (x g₀), Subtype.ext (congrArg (Submodule.mkQ _) ?_)⟩
        refine Finsupp.ext fun g => ?_
        rw [hg g]
        exact (Finsupp.single_eq_same).trans (eq_C_of_isEmpty (x g₀)).symm
    let _ : Unique {_u : Unit // (0 : ZMod 2) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0} :=
      uniqueOfSubsingleton ⟨(), rfl, rfl, rfl⟩
    exact ⟨(LinearEquiv.ofBijective _ hbij).symm.trans
      (LinearEquiv.funUnique {_u : Unit // (0 : ZMod 2) = 0 ∧ (0 : ℤ) = 0 ∧ (0 : ℤ) = 0} k k).symm⟩
  · have hzero : ∀ q ∈ (cocycles F wt ε i j).map (coboundaries F wt ε i j).mkQ, q = 0 := by
      rintro q hq
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hq
      rw [hC] at hx
      suffices x = 0 by rw [this, map_zero]
      refine Finsupp.ext fun g => ?_
      rw [hg g, Finsupp.zero_apply]
      by_contra h0
      have hp : ε = 0 ∧ i = 0 := by
        by_contra hn
        exact h0 ((hx g₀).1 fun hs => hn ⟨by simpa [eq_comm] using hs.1,
          by simpa [eq_comm] using hs.2⟩)
      have hj := (hx g₀).2
      rw [eq_C_of_isEmpty (x g₀)] at hj h0
      have := (isWeightedHomogeneous_C wt (constantCoeff (x g₀))).inj_right h0 hj
      simp at this
      exact h ⟨hp.1, hp.2, this.symm⟩
    have : IsEmpty {_u : Unit // ε = 0 ∧ i = 0 ∧ j = 0} := ⟨fun u => h u.2⟩
    have : Subsingleton (totalHomology F wt ε i j) :=
      ⟨fun q q' => Subtype.ext ((hzero _ q.2).trans (hzero _ q'.2).symm)⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

variable [CharZero k] {n : ℕ}

/-- **The coloured homology of the empty diagram.** -/
theorem nonempty_colouredKRHomology_nil {D : LinkDiagram n} (hD : D.1 = []) (ε : ZMod 2)
    (i j : ℤ) : Nonempty (colouredKRHomology k D ε i j ≃ₗ[k]
      ({_u : Unit // ε = 0 ∧ i = 0 ∧ j = 0} → k)) := by
  obtain ⟨ls, hls⟩ := D
  obtain rfl : ls = [] := hD
  have : IsEmpty (Σ p : Point (⟨[], hls⟩ : LinkDiagram n), Fin (pointColour _ p)) :=
    ⟨fun x => by
      obtain ⟨⟨r, q⟩, -⟩ := x
      obtain rfl : r = 0 := Fin.ext (Nat.lt_one_iff.1 r.isLt)
      exact q.elim0⟩
  exact nonempty_totalHomology_of_isEmpty _ rfl _ ε i j

end Factors

variable [CharZero k] {n s : ℕ}

omit [CharZero k] in
/-- **The image of the complex of the empty diagram**: the value at the identity in degree `0`. -/
theorem nonempty_homology_killedDiagram_nil {D : LinkDiagram n} (hD : D.1 = [])
    (G : (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n))))ᵒᵖ ⥤ ModuleCat.{0} k) [G.Additive]
    (i : ℤ) :
    Nonempty (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((CochainComplex.opEquivalence _).functor.obj
        (Opposite.op (killedDiagram k s D).1))).homology i ≃ₗ[k]
      ({_u : Unit // i = 0} → G.obj (Opposite.op (killedWord (k := k) n []
        (stageWeight s ([] : List (Strand n))) (stageWeight s []) rfl 0)))) := by
  obtain ⟨ls, hls⟩ := D
  obtain rfl : ls = [] := hD
  have : HasZeroObject (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n)))) :=
    hasZeroObject_of_hasFiniteBiproducts _
  set K := (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((CochainComplex.opEquivalence _).functor.obj
      (Opposite.op (killedDiagram k s (⟨[], hls⟩ : LinkDiagram n)).1)) with hK
  have hz : ∀ l : ℤ, l ≠ 0 → IsZero (K.X l) := fun l hl =>
    G.map_isZero (isZero_single_obj_X (ComplexShape.up ℤ) 0 (𝟙 _) (-l) (by omega)).op
  have hd : ∀ l l' : ℤ, K.d l l' = 0 := fun l l' => by
    by_cases h : l = 0
    · by_cases h' : l' = 0
      · exact K.shape _ _ (by simp [h, h'])
      · exact (hz l' h').eq_of_tgt _ _
    · exact (hz l h).eq_of_src _ _
  let e : K.homology i ≅ K.X i :=
    (K.isoHomologyπ (i - 1) i ((ComplexShape.up ℤ).prev_eq' (by simp)) (hd _ _)).symm ≪≫
      K.iCyclesIso i (i + 1) ((ComplexShape.up ℤ).next_eq' (by simp)) (hd _ _)
  by_cases hi : i = 0
  · subst hi
    let e₀ : K.X 0 ≅ G.obj (Opposite.op (killedWord (k := k) n []
        (stageWeight s ([] : List (Strand n))) (stageWeight s []) rfl 0)) :=
      G.mapIso (((singleObjXSelf (ComplexShape.up ℤ) 0 (𝟙 _)).trans
        (eqToIso (killedWord_nil (k := k) _).symm)).op.symm)
    let _ : Unique {_u : Unit // (0 : ℤ) = 0} := uniqueOfSubsingleton ⟨(), rfl⟩
    exact ⟨(e ≪≫ e₀).toLinearEquiv.trans
      (LinearEquiv.funUnique {_u : Unit // (0 : ℤ) = 0} k _).symm⟩
  · have : IsEmpty {_u : Unit // i = 0} := ⟨fun u => hi u.2⟩
    have : Subsingleton (K.homology i) :=
      ModuleCat.subsingleton_of_isZero ((hz i hi).of_iso e)
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

/-- **The comparison for the empty diagram**: functors with values of a graded space on the
identity give its complex the coloured homology tensor that space, with no move of the degrees. -/
theorem exists_colouredHomology_nil {D : LinkDiagram n} (hD : D.1 = []) {B : Type} (d : B → ℤ)
    (G : ℤ → (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
      killedWeight n (stageWeight s ([] : List (Strand n))))ᵒᵖ ⥤ ModuleCat.{0} k)
    [∀ j, (G j).Additive]
    (hunit : ∀ j t, Nonempty ((G j).obj (Opposite.op (killedWord (k := k) n []
      (stageWeight s ([] : List (Strand n))) (stageWeight s []) rfl t)) ≃ₗ[k]
        ({c // j - d c = -t} → k))) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (w : W → ℤ), ∀ i j, Nonempty
      ((∀ e, (((G (j - w e)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((CochainComplex.opEquivalence _).functor.obj
          (Opposite.op (killedDiagram k s D).1))).homology i) ≃ₗ[k]
        ∀ e c, colouredKRHomology k D 0 (i - 0) (j - w e - d c - 0) ×
          colouredKRHomology k D 1 (i - 0) (j - w e - d c - 0)) := by
  refine ⟨Unit, inferInstance, inferInstance, fun _ => 0, fun i j => ?_⟩
  obtain ⟨e⟩ := nonempty_homology_killedDiagram_nil (s := s) hD (G (j - 0)) i
  obtain ⟨u⟩ := hunit (j - 0) 0
  have hKR := fun ε c => nonempty_colouredKRHomology_nil (k := k) hD ε (i - 0) (j - 0 - d c - 0)
  let split : ({_u : Unit // i = 0} → {c // j - 0 - d c = -0} → k) ≃ₗ[k]
      ∀ c, ({_u : Unit // (0 : ZMod 2) = 0 ∧ i - 0 = 0 ∧ j - 0 - d c - 0 = 0} → k) ×
        ({_u : Unit // (1 : ZMod 2) = 0 ∧ i - 0 = 0 ∧ j - 0 - d c - 0 = 0} → k) :=
    { toFun := fun f c =>
        (fun h => f ⟨(), by simpa using h.2.2.1⟩ ⟨c, by simpa using h.2.2.2⟩, 0)
      map_add' := fun f g => funext fun c => Prod.ext rfl (add_zero _).symm
      map_smul' := fun r f => funext fun c => Prod.ext rfl (smul_zero r).symm
      invFun := fun g h c =>
        (g c.1).1 ⟨(), rfl, by simpa using h.2, by simpa using c.2⟩
      left_inv := fun f => rfl
      right_inv := fun g => funext fun c => Prod.ext rfl
        (funext fun h => absurd h.2.1 (by decide)) }
  exact ⟨LinearEquiv.piCongrRight fun _ =>
    ((e.trans (LinearEquiv.piCongrRight fun _ => u)).trans split).trans
      (LinearEquiv.piCongrRight fun c => ((hKR 0 c).some.prodCongr (hKR 1 c).some).symm)⟩

end FoamCat

end
