/-
Normalised decompositions of objects into direct sums.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ModificationLinear
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SplitTransformation
import Canon.Lemmas.HigherFusion.FusionTwo.Sums

/-!
# Normalised decompositions

A decomposition of an object of a linear 2-category into a finite family is normalised when the
2-cells into the summands make each projection left adjoint to its inclusion.  Every direct sum
has one, whiskering with the inclusions is then jointly fully faithful, and a family of
equivalences between two decomposed objects adds up to an equivalence.

* `HigherFusion.Reduction.SumData`: normalised decompositions.
* `HigherFusion.Reduction.nonempty_sumData`: direct sums have one.
* `HigherFusion.Reduction.SumData.whiskerLeft_injective`,
  `HigherFusion.Reduction.SumData.exists_whiskerLeft_eq`: 2-cells out of the sum.
-/

universe w w' v u

open CategoryTheory Bicategory Limits

noncomputable section

namespace HigherFusion.Reduction

variable (k : Type w) [Field k] {M : Type u} [Bicategory.{w', v} M]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] [LocallyLinear k M]

/-- A normalised decomposition of `X` into the family `c`. -/
structure SumData {n : ℕ} (c : Fin n → M) (X : M) where
  /-- The inclusions. -/
  ι (i : Fin n) : c i ⟶ X
  /-- The projections. -/
  π (i : Fin n) : X ⟶ c i
  /-- An inclusion followed by its projection. -/
  unit (i : Fin n) : ι i ≫ π i ≅ 𝟙 (c i)
  orth {i j : Fin n} (h : i ≠ j) : IsZero (ι i ≫ π j)
  /-- The 2-cells into the summands. -/
  inc (i : Fin n) : 𝟙 X ⟶ π i ≫ ι i
  /-- The 2-cells out of the summands. -/
  proj (i : Fin n) : π i ≫ ι i ⟶ 𝟙 X
  total : ∑ i, inc i ≫ proj i = 𝟙 (𝟙 X)
  normal (i : Fin n) : ι i ◁ inc i =
    (ρ_ (ι i)).hom ≫ (λ_ (ι i)).inv ≫ (unit i).inv ▷ ι i ≫ (α_ _ _ _).hom

variable {k} {n : ℕ} {c : Fin n → M} {X : M} (E : SumData c X)

namespace SumData

include k in
/-- An inclusion followed by another summand is zero. -/
theorem isZero_ι_summand {i j : Fin n} (h : i ≠ j) : IsZero (E.ι i ≫ E.π j ≫ E.ι j) :=
  (isZero_comp_left k (E.orth h) _).of_iso (α_ _ _ _).symm

include k in
/-- The 2-cell out of a summand at its inclusion. -/
theorem whiskerLeft_proj (i : Fin n) : E.ι i ◁ E.proj i =
    (α_ _ _ _).inv ≫ (E.unit i).hom ▷ E.ι i ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
  have h : E.ι i ◁ E.inc i ≫ E.ι i ◁ E.proj i = 𝟙 (E.ι i ≫ 𝟙 X) := by
    rw [← Bicategory.whiskerLeft_id, ← E.total, whiskerLeft_finset_sum k,
      ← Bicategory.whiskerLeft_comp]
    refine Eq.symm (Finset.sum_eq_single i (fun j _ hj ↦ ?_) fun h ↦ ?_)
    swap; · exact absurd (Finset.mem_univ i) h
    rw [Bicategory.whiskerLeft_comp, (E.isZero_ι_summand (k := k) hj.symm).eq_of_tgt
      (E.ι i ◁ E.inc j) 0, zero_comp]
  rw [E.normal i] at h
  rw [← cancel_epi ((ρ_ (E.ι i)).hom ≫ (λ_ (E.ι i)).inv ≫ (E.unit i).inv ▷ E.ι i ≫
    (α_ _ _ _).hom)]
  simp only [Category.assoc] at h ⊢
  rw [h]
  simp

include k E in
/-- Whiskering with the inclusions is jointly faithful. -/
theorem whiskerLeft_injective {d : M} {x y : X ⟶ d} {σ σ' : x ⟶ y}
    (h : ∀ i, E.ι i ◁ σ = E.ι i ◁ σ') : σ = σ' := by
  have key : ∀ τ : x ⟶ y, τ = ∑ i, (λ_ x).inv ≫ E.inc i ▷ x ≫ (α_ _ _ _).hom ≫
      E.π i ◁ E.ι i ◁ τ ≫ (α_ _ _ _).inv ≫ E.proj i ▷ y ≫ (λ_ y).hom := fun τ ↦ by
    calc τ = (λ_ x).inv ≫ (∑ i, E.inc i ≫ E.proj i) ▷ x ≫ 𝟙 X ◁ τ ≫ (λ_ y).hom := by
          rw [E.total]; simp
      _ = _ := by
          rw [finset_sum_whiskerRight k, Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [comp_whiskerRight_assoc, ← whisker_exchange_assoc]
          simp
  rw [key σ, key σ']
  simp only [h]

include k E in
/-- Whiskering with the inclusions is jointly full. -/
theorem exists_whiskerLeft_eq {d : M} {x y : X ⟶ d} (θ : ∀ i, E.ι i ≫ x ⟶ E.ι i ≫ y) :
    ∃ σ : x ⟶ y, ∀ i, E.ι i ◁ σ = θ i := by
  refine ⟨∑ i, (λ_ x).inv ≫ E.inc i ▷ x ≫ (α_ _ _ _).hom ≫ E.π i ◁ θ i ≫
    (α_ _ _ _).inv ≫ E.proj i ▷ y ≫ (λ_ y).hom, fun i ↦ ?_⟩
  rw [whiskerLeft_finset_sum k]
  refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) fun h ↦ absurd (Finset.mem_univ i) h).trans ?_
  · simp only [Bicategory.whiskerLeft_comp]
    rw [(isZero_comp_left k (E.isZero_ι_summand (k := k) hj.symm) x |>.of_iso
      (α_ _ _ _).symm).eq_of_tgt (E.ι i ◁ E.inc j ▷ x) 0, zero_comp, comp_zero]
  · calc _ = 𝟙 _ ⊗≫ (E.ι i ◁ E.inc i) ▷ x ⊗≫ (E.ι i ≫ E.π i) ◁ θ i ⊗≫
          (E.ι i ◁ E.proj i) ▷ y ⊗≫ 𝟙 _ := by bicategory
      _ = 𝟙 _ ⊗≫ (E.unit i).inv ▷ (E.ι i ≫ x) ⊗≫ ((E.ι i ≫ E.π i) ◁ θ i ≫
          (E.unit i).hom ▷ (E.ι i ≫ y)) ⊗≫ 𝟙 _ := by
          rw [E.normal i, E.whiskerLeft_proj (k := k) i]; bicategory
      _ = 𝟙 _ ⊗≫ ((E.unit i).inv ≫ (E.unit i).hom) ▷ (E.ι i ≫ x) ⊗≫ θ i ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = _ := by rw [Iso.inv_hom_id]; bicategory

include k E in
/-- Invertible 2-cells on the inclusions come from one. -/
theorem exists_iso_whiskerLeft_eq {d : M} {x y : X ⟶ d} (θ : ∀ i, E.ι i ≫ x ≅ E.ι i ≫ y) :
    ∃ σ : x ≅ y, ∀ i, E.ι i ◁ σ.hom = (θ i).hom := by
  obtain ⟨σ, hσ⟩ := E.exists_whiskerLeft_eq (k := k) fun i ↦ (θ i).hom
  obtain ⟨σ', hσ'⟩ := E.exists_whiskerLeft_eq (k := k) fun i ↦ (θ i).inv
  exact ⟨⟨σ, σ', E.whiskerLeft_injective (k := k) fun i ↦ by simp [hσ, hσ'],
    E.whiskerLeft_injective (k := k) fun i ↦ by simp [hσ, hσ']⟩, hσ⟩

include k in
/-- The 2-cell into a summand retracts the one out of it. -/
theorem proj_inc_self (i : Fin n) : E.proj i ≫ E.inc i = 𝟙 _ := by
  refine E.whiskerLeft_injective (k := k) fun l ↦ ?_
  by_cases hl : l = i
  · subst hl
    rw [Bicategory.whiskerLeft_comp, E.whiskerLeft_proj (k := k) l, E.normal l]
    simp
  · exact (E.isZero_ι_summand (k := k) hl).eq_of_src _ _

include k in
/-- The 2-cells between two summands vanish. -/
theorem proj_inc {i j : Fin n} (h : i ≠ j) : E.proj i ≫ E.inc j = 0 := by
  refine E.whiskerLeft_injective (k := k) fun l ↦ ?_
  by_cases hl : l = i
  · subst hl
    exact (E.isZero_ι_summand (k := k) h).eq_of_tgt _ _
  · exact (E.isZero_ι_summand (k := k) hl).eq_of_src _ _

include k in
/-- The identity is the biproduct of the summands. -/
theorem nonempty_biproduct_iso_id [HasFiniteBiproducts (X ⟶ X)] :
    Nonempty ((⨁ fun i ↦ E.π i ≫ E.ι i) ≅ 𝟙 X) := by
  have hr (i j : Fin n) : E.proj i ≫ E.inc j =
      if h : i = j then eqToHom (by rw [h]) else 0 := by
    by_cases h : i = j
    · subst h
      simpa using E.proj_inc_self (k := k) i
    · rw [dif_neg h]
      exact E.proj_inc (k := k) h
  exact ⟨(biproduct.uniqueUpToIso _ (isBilimitOfTotal
    ({ pt := 𝟙 X, π := E.inc, ι := E.proj, ι_π := fun i j ↦ by convert hr i j } :
      Bicone fun i ↦ E.π i ≫ E.ι i) E.total)).symm⟩

end SumData

/-- The pair of two objects. -/
abbrev pairOf (X₁ X₂ : M) : Fin 2 → M := Fin.cons X₁ (Fin.cons X₂ Fin.elim0)

include k in
/-- A direct sum of two objects has a normalised decomposition. -/
theorem nonempty_sumData {X₁ X₂ : M} (S : BinaryDirectSum X₁ X₂) :
    Nonempty (SumData (pairOf X₁ X₂) S.pt) := by
  let u₁ : 𝟙 S.pt ⟶ S.π₁ ≫ S.ι₁ := S.biconeIso.inv ≫ S.bicone.fst
  let d₁ : S.π₁ ≫ S.ι₁ ⟶ 𝟙 S.pt := S.bicone.inl ≫ S.biconeIso.hom
  let u₂ : 𝟙 S.pt ⟶ S.π₂ ≫ S.ι₂ := S.biconeIso.inv ≫ S.bicone.snd
  let d₂ : S.π₂ ≫ S.ι₂ ⟶ 𝟙 S.pt := S.bicone.inr ≫ S.biconeIso.hom
  have hb : S.bicone.fst ≫ S.bicone.inl + S.bicone.snd ≫ S.bicone.inr = 𝟙 S.bicone.pt :=
    S.isBilimit.isLimit.hom_ext fun j ↦ by rcases j with ⟨_ | _⟩ <;> simp
  have htot : u₁ ≫ d₁ + u₂ ≫ d₂ = 𝟙 (𝟙 S.pt) := by
    simp only [u₁, d₁, u₂, d₂, Category.assoc]
    rw [← Preadditive.comp_add, ← Category.assoc, ← Category.assoc S.bicone.snd,
      ← Preadditive.add_comp, hb]
    simp
  have r₁ : d₁ ≫ u₁ = 𝟙 _ := by simp [u₁, d₁]
  have r₂ : d₂ ≫ u₂ = 𝟙 _ := by simp [u₂, d₂]
  have z₁ : IsZero (S.ι₁ ≫ S.π₂ ≫ S.ι₂) :=
    (isZero_comp_left k S.isZero_ι₁_π₂ _).of_iso (α_ _ _ _).symm
  have z₂ : IsZero (S.ι₂ ≫ S.π₁ ≫ S.ι₁) :=
    (isZero_comp_left k S.isZero_ι₂_π₁ _).of_iso (α_ _ _ _).symm
  have e₁ : S.ι₁ ◁ u₁ ≫ S.ι₁ ◁ d₁ = 𝟙 _ := by
    have h := congrArg (S.ι₁ ◁ ·) htot
    simp only [LocallyLinear.whiskerLeft_add (k := k), Bicategory.whiskerLeft_comp,
      Bicategory.whiskerLeft_id, z₁.eq_of_tgt (S.ι₁ ◁ u₂) 0, zero_comp, add_zero] at h
    exact h
  have e₂ : S.ι₂ ◁ u₂ ≫ S.ι₂ ◁ d₂ = 𝟙 _ := by
    have h := congrArg (S.ι₂ ◁ ·) htot
    simp only [LocallyLinear.whiskerLeft_add (k := k), Bicategory.whiskerLeft_comp,
      Bicategory.whiskerLeft_id, z₂.eq_of_tgt (S.ι₂ ◁ u₁) 0, zero_comp, zero_add] at h
    exact h
  let x₁ : S.ι₁ ≅ S.ι₁ :=
    (ρ_ _).symm ≪≫ ⟨S.ι₁ ◁ u₁, S.ι₁ ◁ d₁, e₁,
      by rw [← Bicategory.whiskerLeft_comp, r₁, Bicategory.whiskerLeft_id]⟩ ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso S.ιπ₁ S.ι₁ ≪≫ λ_ _
  let x₂ : S.ι₂ ≅ S.ι₂ :=
    (ρ_ _).symm ≪≫ ⟨S.ι₂ ◁ u₂, S.ι₂ ◁ d₂, e₂,
      by rw [← Bicategory.whiskerLeft_comp, r₂, Bicategory.whiskerLeft_id]⟩ ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso S.ιπ₂ S.ι₂ ≪≫ λ_ _
  have norm : ∀ {Y Z : M} {ι : Y ⟶ Z} {π : Z ⟶ Y} (u : 𝟙 Z ⟶ π ≫ ι) (e : ι ≫ π ≅ 𝟙 Y)
      (x : ι ≅ ι), x.hom = (ρ_ _).inv ≫ ι ◁ u ≫ (α_ _ _ _).inv ≫ e.hom ▷ ι ≫ (λ_ _).hom →
      ι ◁ (u ≫ π ◁ x.inv) = (ρ_ ι).hom ≫ (λ_ ι).inv ≫ e.inv ▷ ι ≫ (α_ _ _ _).hom :=
    fun {Y Z ι π} u e x hx ↦ by
      have hu : ι ◁ u = (ρ_ ι).hom ≫ x.hom ≫ (λ_ ι).inv ≫ e.inv ▷ ι ≫ (α_ _ _ _).hom := by
        rw [hx]; simp
      have ex : e.inv ▷ ι ≫ (α_ ι π ι).hom ≫ ι ◁ π ◁ x.inv =
          𝟙 Y ◁ x.inv ≫ e.inv ▷ ι ≫ (α_ ι π ι).hom := by
        rw [← associator_naturality_right, whisker_exchange_assoc]
      rw [Bicategory.whiskerLeft_comp, hu]
      simp [ex]
  refine ⟨{
    ι := Fin.cons S.ι₁ (Fin.cons S.ι₂ fun i ↦ i.elim0)
    π := Fin.cons S.π₁ (Fin.cons S.π₂ fun i ↦ i.elim0)
    unit := Fin.cons S.ιπ₁ (Fin.cons S.ιπ₂ fun i ↦ i.elim0)
    orth := fun {i j} h ↦ ?_
    inc := Fin.cons (u₁ ≫ S.π₁ ◁ x₁.inv) (Fin.cons (u₂ ≫ S.π₂ ◁ x₂.inv) fun i ↦ i.elim0)
    proj := Fin.cons (S.π₁ ◁ x₁.hom ≫ d₁) (Fin.cons (S.π₂ ◁ x₂.hom ≫ d₂) fun i ↦ i.elim0)
    total := ?_
    normal := ?_ }⟩
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl h, S.isZero_ι₁_π₂, S.isZero_ι₂_π₁, absurd rfl h]
  · refine (Fin.sum_univ_two _).trans ?_
    change (u₁ ≫ S.π₁ ◁ x₁.inv) ≫ S.π₁ ◁ x₁.hom ≫ d₁ +
      (u₂ ≫ S.π₂ ◁ x₂.inv) ≫ S.π₂ ◁ x₂.hom ≫ d₂ = 𝟙 _
    simp only [Category.assoc, ← Bicategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      Bicategory.whiskerLeft_id, Category.id_comp]
    exact htot
  · refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0)
    · exact norm u₁ S.ιπ₁ x₁ (by simp [x₁])
    · exact norm u₂ S.ιπ₂ x₂ (by simp [x₂])

end HigherFusion.Reduction
