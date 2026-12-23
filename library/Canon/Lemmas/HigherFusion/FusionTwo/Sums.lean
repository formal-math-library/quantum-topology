/-
Direct sums of simple objects in finite semisimple 2-categories.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-!
# Direct sums of simple objects

Every finite family of simple objects of a finite semisimple 2-category has a direct sum, and two
objects decomposed into simple objects are equivalent when the summands correspond up to
equivalence.

## Main definitions and results

* `HigherFusion.SimpleSummands.ofFamily`: decompositions with prescribed summands.
* `HigherFusion.exists_simpleSummands_family`: every finite family of simple objects has a sum.
* `HigherFusion.SimpleSummands.equivalent_of_equiv`: decompositions with matching summands.
-/

universe w w' v u

open CategoryTheory Bicategory Limits

noncomputable section

namespace HigherFusion

variable {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
  (hB : IsFiniteSemisimpleTwoCategory B k)

omit [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B] in
/-- A composite out of a biproduct with all parts zero but one is that part. -/
theorem nonempty_biproduct_iso {a b : B} {n : ℕ} (F : Fin n → (a ⟶ b)) [HasBiproduct F]
    (i : Fin n) (h : ∀ j, j ≠ i → IsZero (F j)) : Nonempty (⨁ F ≅ F i) := by
  refine ⟨⟨biproduct.π F i, biproduct.ι F i, ?_, biproduct.ι_π_self F i⟩⟩
  refine biproduct.hom_ext' _ _ fun j => ?_
  by_cases hj : j = i
  · subst hj
    simp
  · exact (h j hj).eq_of_src _ _

include k in
/-- Sums of 1-morphisms into and out of decomposed objects compose diagonally. -/
theorem nonempty_diagonal {X Y Z : B} {n : ℕ} {c : Fin n → B} {d : Fin n → B} {e : Fin n → B}
    (ρ : ∀ i, X ⟶ c i) (u : ∀ i, c i ⟶ d i) (ι : ∀ i, d i ⟶ Y)
    (ρ' : ∀ i, Y ⟶ d i) (u' : ∀ i, d i ⟶ e i) (ι' : ∀ i, e i ⟶ Z)
    (unit : ∀ i, Nonempty (ι i ≫ ρ' i ≅ 𝟙 (d i)))
    (orth : ∀ i j, i ≠ j → IsZero (ι i ≫ ρ' j))
    [HasFiniteBiproducts (X ⟶ Y)] [HasFiniteBiproducts (Y ⟶ Z)] [HasFiniteBiproducts (X ⟶ Z)] :
    Nonempty ((⨁ fun i => (ρ i ≫ u i) ≫ ι i) ≫ (⨁ fun j => ρ' j ≫ (u' j ≫ ι' j)) ≅
      ⨁ fun i => ρ i ≫ (u i ≫ u' i) ≫ ι' i) := by
  have := fun (a : B) {p q : B} (f : p ⟶ q) => postcomp_additive k a f
  have := fun (a : B) {p q : B} (f : p ⟶ q) => precomp_additive k a f
  let P := fun j => ρ' j ≫ (u' j ≫ ι' j)
  let Q := fun i => (ρ i ≫ u i) ≫ ι i
  refine ⟨(postcomp X (⨁ P)).mapBiproduct Q ≪≫ biproduct.mapIso fun i => ?_⟩
  refine (precomp Z (Q i)).mapBiproduct P ≪≫ ?_
  have h : ∀ j, j ≠ i → IsZero ((precomp Z (Q i)).obj (P j)) := fun j hj =>
    (isZero_comp_left k (isZero_comp_right k (ρ i ≫ u i) (orth i j (Ne.symm hj)))
      (u' j ≫ ι' j)).of_iso
      ((α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _) _)
  exact (nonempty_biproduct_iso ((precomp Z (Q i)).obj ∘ P) i h).some ≪≫
    ((α_ _ _ _).symm ≪≫
      whiskerRightIso (α_ _ _ _ ≪≫ whiskerLeftIso _ (unit i).some ≪≫ ρ_ _) (u' i ≫ ι' i) ≪≫
      α_ _ _ _ ≪≫ whiskerLeftIso (ρ i) (α_ _ _ _).symm)

include hB

/-- Two objects decomposed into simple objects are equivalent when the summands correspond up to
equivalence. -/
theorem SimpleSummands.equivalent_of_equiv {X Y : B} (D : SimpleSummands X) (E : SimpleSummands Y)
    (σ : Fin D.n ≃ Fin E.n) (h : ∀ i, Equivalent B (D.obj i) (E.obj (σ i))) :
    Equivalent B X Y := by
  have := fun a b : B => (hB.isFiniteSemisimple a b).1.toHasFiniteBiproducts
  choose u u' hu using h
  have hE : Nonempty ((⨁ fun i => E.ρ (σ i) ≫ E.ι (σ i)) ≅ 𝟙 Y) :=
    ⟨biproduct.reindex σ (fun j => E.ρ j ≫ E.ι j) ≪≫
      (biproduct.uniqueUpToIso _ E.isBilimit).symm ≪≫ E.ptIso⟩
  have hD : Nonempty ((⨁ fun i => D.ρ i ≫ D.ι i) ≅ 𝟙 X) :=
    ⟨(biproduct.uniqueUpToIso _ D.isBilimit).symm ≪≫ D.ptIso⟩
  obtain ⟨d⟩ := nonempty_diagonal (k := k) D.ρ u (fun i => E.ι (σ i)) (fun i => E.ρ (σ i)) u' D.ι
    (fun i => ⟨E.unit (σ i)⟩) fun i j hij => E.orth _ _ (σ.injective.ne hij)
  obtain ⟨e⟩ := nonempty_diagonal (k := k) (fun i => E.ρ (σ i)) u' D.ι D.ρ u (fun i => E.ι (σ i))
    (fun i => ⟨D.unit i⟩) D.orth
  let f := ⨁ fun i => (D.ρ i ≫ u i) ≫ E.ι (σ i)
  let g := ⨁ fun i => E.ρ (σ i) ≫ (u' i ≫ D.ι i)
  refine ⟨f, g, ⟨hD.some.symm ≪≫ biproduct.mapIso (fun i => ?_) ≪≫ d.symm⟩, ⟨?_⟩⟩
  · exact whiskerLeftIso (D.ρ i) ((λ_ _).symm ≪≫ whiskerRightIso (hu i).1.some _)
  · refine whiskerRightIso (biproduct.mapIso fun i => (α_ _ _ _).symm) f ≪≫
      whiskerLeftIso _ (biproduct.mapIso fun i => α_ _ _ _) ≪≫ e ≪≫
      biproduct.mapIso (fun i => ?_) ≪≫ hE.some
    exact whiskerLeftIso _ (whiskerRightIso (hu i).2.some _ ≪≫ λ_ _)

omit [LocallyLinear k B] hB in
/-- A decomposition with prescribed summands: inclusions, projections and a biproduct. -/
def SimpleSummands.ofFamily {X : B} {n : ℕ} (c : Fin n → B) (ι : ∀ i, c i ⟶ X)
    (ρ : ∀ i, X ⟶ c i) (hc : ∀ i, Simple (𝟙 (c i))) (unit : ∀ i, ι i ≫ ρ i ≅ 𝟙 (c i))
    (orth : ∀ i j, i ≠ j → IsZero (ι i ≫ ρ j)) [HasFiniteBiproducts (X ⟶ X)]
    (e : (⨁ fun i => ρ i ≫ ι i) ≅ 𝟙 X) : SimpleSummands X :=
  ⟨n, c, ι, ρ, hc, unit, orth, biproduct.bicone _, biproduct.isBilimit _, e⟩

/-- Every finite family of simple objects has a direct sum. -/
theorem exists_simpleSummands_family {n : ℕ} (c : Fin n → B) (hc : ∀ i, Simple (𝟙 (c i))) :
    ∃ (X : B) (D : SimpleSummands X) (h : D.n = n),
      ∀ i, Equivalent B (D.obj i) (c (Fin.cast h i)) := by
  have := fun a b : B => (hB.isFiniteSemisimple a b).1.toHasFiniteBiproducts
  have := hB.hasFiniteDirectSums
  induction n with
  | zero =>
    obtain ⟨Z, hZ⟩ := HasFiniteDirectSums.exists_isZero (B := B)
    refine ⟨Z, SimpleSummands.ofFamily c (fun i => i.elim0) (fun i => i.elim0) hc
      (fun i => i.elim0) (fun i => i.elim0) ?_, rfl, fun i => i.elim0⟩
    exact IsZero.iso (IsZero.iff_id_eq_zero _ |>.2 <| biproduct.hom_ext' _ _ fun i => i.elim0) hZ
  | succ n ih =>
    obtain ⟨X, D, hn, hD⟩ := ih (fun i => c i.succ) fun i => hc _
    obtain ⟨S⟩ := HasFiniteDirectSums.nonempty_binaryDirectSum (c 0) X
    let o : Fin (D.n + 1) → B := Fin.cons (c 0) D.obj
    let ι : ∀ i, o i ⟶ S.pt := Fin.cons (α := fun i => o i ⟶ S.pt) S.ι₁ fun i => D.ι i ≫ S.ι₂
    let ρ : ∀ i, S.pt ⟶ o i := Fin.cons (α := fun i => S.pt ⟶ o i) S.π₁ fun i => S.π₂ ≫ D.ρ i
    have ho : ∀ i, Simple (𝟙 (o i)) := fun i => by
      cases i using Fin.cases with
      | zero => exact hc 0
      | succ i => exact D.simple i
    have unit : ∀ i, Nonempty (ι i ≫ ρ i ≅ 𝟙 (o i)) := fun i => by
      cases i using Fin.cases with
      | zero => exact ⟨S.ιπ₁⟩
      | succ i => exact ⟨α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
          whiskerRightIso S.ιπ₂ _ ≪≫ λ_ _) ≪≫ D.unit i⟩
    have orth : ∀ i j, i ≠ j → IsZero (ι i ≫ ρ j) := fun i j hij => by
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact (isZero_comp_left k S.isZero_ι₁_π₂ _).of_iso (α_ _ _ _).symm
      | succ i =>
        cases j using Fin.cases with
        | zero => exact (isZero_comp_right k _ S.isZero_ι₂_π₁).of_iso (α_ _ _ _)
        | succ j =>
          exact (D.orth i j fun h => hij (h ▸ rfl)).of_iso
            (α_ _ _ _ ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
              whiskerRightIso S.ιπ₂ _ ≪≫ λ_ _))
    -- the identity of the sum
    have := fun (p : B) {q r : B} (f : q ⟶ r) => postcomp_additive k p f
    have := fun (p : B) {q r : B} (f : q ⟶ r) => precomp_additive k p f
    let b : Bicone fun i => ρ i ≫ ι i :=
      biproduct.bicone _
    let mid : (⨁ fun i => ρ (Fin.succ i) ≫ ι (Fin.succ i)) ≅ S.π₂ ≫ S.ι₂ :=
      biproduct.mapIso (fun i => (α_ _ _ _ ≪≫ whiskerLeftIso S.π₂ (α_ _ _ _).symm)) ≪≫
        ((postcomp X S.ι₂ ⋙ precomp S.pt S.π₂).mapBiproduct fun i => D.ρ i ≫ D.ι i).symm ≪≫
        (postcomp X S.ι₂ ⋙ precomp S.pt S.π₂).mapIso
          ((biproduct.uniqueUpToIso _ D.isBilimit).symm ≪≫ D.ptIso) ≪≫
        whiskerLeftIso S.π₂ (λ_ S.ι₂)
    let piZ := biproduct.π (fun i => ρ i ≫ ι i) 0
    let i₀ := biproduct.ι (fun i => ρ i ≫ ι i) 0
    let πR : (⨁ fun i => ρ i ≫ ι i) ⟶ S.π₂ ≫ S.ι₂ :=
      biproduct.lift (fun i : Fin D.n => biproduct.π (fun i => ρ i ≫ ι i) i.succ) ≫ mid.hom
    let iR : S.π₂ ≫ S.ι₂ ⟶ ⨁ fun i => ρ i ≫ ι i :=
      mid.inv ≫ biproduct.desc fun i : Fin D.n => biproduct.ι (fun i => ρ i ≫ ι i) i.succ
    have h0 : iR ≫ piZ = 0 := by
      simp only [iR, piZ, Category.assoc]
      rw [show biproduct.desc (fun i : Fin D.n => biproduct.ι (fun i => ρ i ≫ ι i) i.succ) ≫
          biproduct.π _ 0 = 0 from biproduct.hom_ext' _ _ fun i => by
            simp [biproduct.ι_π_ne _ (Fin.succ_ne_zero i)], comp_zero]
    have h1 : iR ≫ πR = 𝟙 _ := by
      simp only [iR, πR, Category.assoc]
      rw [show biproduct.desc (fun i : Fin D.n => biproduct.ι (fun i => ρ i ≫ ι i) i.succ) ≫
          biproduct.lift (fun i : Fin D.n => biproduct.π (fun i => ρ i ≫ ι i) i.succ) ≫ mid.hom =
          mid.hom from ?_, Iso.inv_hom_id]
      rw [← Category.assoc]
      convert Category.id_comp mid.hom
      refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_
      simp [biproduct.ι_π, Fin.succ_inj]
    have h2 : i₀ ≫ πR = 0 := by
      simp only [i₀, πR]
      rw [← Category.assoc, show biproduct.ι _ 0 ≫
          biproduct.lift (fun i : Fin D.n => biproduct.π (fun i => ρ i ≫ ι i) i.succ) = 0 from
        biproduct.hom_ext _ _ fun i => by
          simp [biproduct.ι_π_ne _ (Ne.symm (Fin.succ_ne_zero i))], zero_comp]
    let bb : BinaryBicone (S.π₁ ≫ S.ι₁) (S.π₂ ≫ S.ι₂) :=
      { pt := ⨁ fun i => ρ i ≫ ι i, fst := piZ, snd := πR, inl := i₀, inr := iR
        inl_fst := biproduct.ι_π_self _ 0
        inl_snd := h2
        inr_fst := h0
        inr_snd := h1 }
    have htot : piZ ≫ i₀ + πR ≫ iR = 𝟙 (⨁ fun i => ρ i ≫ ι i) := by
      rw [← biproduct.total, Fin.sum_univ_succ]
      simp [piZ, i₀, πR, iR, biproduct.lift_desc]
    have : HasBinaryBiproduct (S.π₁ ≫ S.ι₁) (S.π₂ ≫ S.ι₂) :=
      HasBinaryBiproduct.mk ⟨S.bicone, S.isBilimit⟩
    exact ⟨S.pt, SimpleSummands.ofFamily o ι ρ ho (fun i => (unit i).some) orth
        ((biprod.uniqueUpToIso _ _ (isBinaryBilimitOfTotal bb htot)) ≪≫
          (biprod.uniqueUpToIso _ _ S.isBilimit).symm ≪≫ S.biconeIso),
      congrArg (· + 1) hn, fun i => by
        cases i using Fin.cases with
        | zero => exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩
        | succ i => exact hD i⟩

end HigherFusion
