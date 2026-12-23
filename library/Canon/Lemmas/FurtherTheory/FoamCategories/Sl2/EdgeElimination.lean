/-
Gaussian elimination of complexes whose summands are joined in pairs.
-/
import Canon.Lemmas.MatrixFactorization.Cancellation
import Canon.Lemmas.MatrixFactorization.SplittingRefine
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
# Elimination along edges

The summands of a split complex come in pairs, the first of each pair is itself a sum of two, and
the differential joins one of its two parts to the second of the pair by an isomorphism, in one of
the two directions. If no differential is possible between the other parts, for reasons of degree,
the complex is homotopy equivalent to their sum.

* `FurtherTheory.LinkValues.nonempty_homotopyEquiv_of_edges`: the homotopy equivalence.
* `FurtherTheory.LinkValues.sumSplitting`: the splitting of a sum of two split complexes.
-/

open CategoryTheory Limits MatrixFactorization

noncomputable section

namespace FurtherTheory.LinkValues

section Pairs

variable {C : Type*} [Category C] [Preadditive C] {X Y : CochainComplex C ℤ} {K J : Type}
  [Fintype K] [Fintype J]

/-- **Gaussian elimination down to summands without differential**: pairs of summands joined by
isomorphisms are removed, and no differential is left between the others for reasons of degree. -/
theorem nonempty_homotopyEquiv_of_pairs (S : Splitting X (K ⊕ (J ⊕ J))) (S' : Splitting Y K)
    (α : ∀ k, S'.obj k ≅ S.obj (.inl k)) (hdeg : ∀ k, S'.deg k = S.deg (.inl k))
    (hK : ∀ k k', S.deg (.inl k') ≠ S.deg (.inl k) + 1)
    (hJ : ∀ j, S.deg (.inr (.inr j)) = S.deg (.inr (.inl j)) + 1)
    (h₀ : ∀ j j', j ≠ j' → S.mat (.inr (.inl j)) (.inr (.inr j')) = 0)
    (h₁ : ∀ j, IsIso (S.mat (.inr (.inl j)) (.inr (.inr j)))) :
    Nonempty (HomotopyEquiv X Y) := by
  classical
  let Ψ : ∀ b a : J, S.obj (.inr (.inr b)) ⟶ S.obj (.inr (.inl a)) := fun b a =>
    if h : b = a then inv (S.mat (.inr (.inl b)) (.inr (.inr b))) ≫ eqToHom (by rw [h]) else 0
  have hΨ : ∀ j, Ψ j j = inv (S.mat (.inr (.inl j)) (.inr (.inr j))) := fun j => by simp [Ψ]
  have hΨ' : ∀ b a, b ≠ a → Ψ b a = 0 := fun b a h => dif_neg h
  refine S.nonempty_homotopyEquiv_of_cancel S' α hdeg Ψ (fun a a' => ?_) (fun b b' => ?_)
    fun k k' => ?_
  · rw [Finset.sum_eq_single a' (fun b _ h => by rw [hΨ' b a' h, comp_zero]) (by simp), hΨ]
    by_cases h : a = a'
    · subst h
      rw [IsIso.hom_inv_id, S.delta_self]
    · rw [h₀ _ _ h, zero_comp, S.delta_of_ne (by simpa using h)]
  · rw [Finset.sum_eq_single b (fun a _ h => by rw [hΨ' b a h.symm, zero_comp]) (by simp), hΨ]
    by_cases h : b = b'
    · subst h
      rw [IsIso.inv_hom_id, S.delta_self]
    · rw [h₀ _ _ h, comp_zero, S.delta_of_ne (by simpa using h)]
  · rw [S'.mat_eq_zero (by rw [hdeg, hdeg]; exact hK k k'), zero_comp, comp_zero,
      S.mat_eq_zero (hK k k'), zero_sub, eq_comm, neg_eq_zero]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun a _ => ?_
    by_cases h : b = a
    · subst h
      by_cases h' : S.deg (.inr (.inr b)) = S.deg (.inl k) + 1
      · rw [S.mat_eq_zero (t := .inr (.inl b)) (t' := .inl k'), comp_zero, comp_zero]
        have := hK k k'
        have := hJ b
        omega
      · rw [S.mat_eq_zero h', zero_comp]
    · rw [hΨ' b a h, zero_comp, comp_zero]

end Pairs

section Edges

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
  {X Y : CochainComplex C ℤ} {A : Type} [Fintype A]

/-- The pieces of the summands of a complex with a pair of summands for each `a : A`, the first of
which is split in two. -/
def Piece (x : A × Bool) : Type := cond x.2 Unit Bool

instance : ∀ x : A × Bool, Fintype (Piece x)
  | (_, true) => inferInstanceAs (Fintype Unit)
  | (_, false) => inferInstanceAs (Fintype Bool)

/-- The splitting into the pieces. -/
def pieces (S : Splitting X (A × Bool)) {U L : A → C} (α : ∀ a, S.obj (a, false) ≅ U a ⊞ L a) :
    Splitting X (Σ x : A × Bool, Piece x) :=
  S.refine (fun x => match x with
      | (a, true) => fun _ => S.obj (a, true)
      | (a, false) => fun b : Bool => cond b (L a) (U a))
    (fun x => match x with
      | (a, true) => fun _ => 𝟙 (S.obj (a, true))
      | (a, false) => fun b : Bool => match b with
        | true => biprod.inr ≫ (α a).inv
        | false => biprod.inl ≫ (α a).inv)
    (fun x => match x with
      | (a, true) => fun _ => 𝟙 (S.obj (a, true))
      | (a, false) => fun b : Bool => match b with
        | true => (α a).hom ≫ biprod.snd
        | false => (α a).hom ≫ biprod.fst)
    (fun x => match x with
      | (_, true) => fun _ => Category.id_comp _
      | (a, false) => fun b : Bool => match b with
        | true => by simp
        | false => by simp)
    (fun x => match x with
      | (_, true) => fun _ _ h => absurd rfl h
      | (a, false) => fun b b' : Bool => match b, b' with
        | true, true => fun h => absurd rfl h
        | false, false => fun h => absurd rfl h
        | true, false => fun _ => by simp
        | false, true => fun _ => by simp)
    fun x => match x with
      | (_, true) => (Fintype.sum_unique (ι := Unit) _).trans (Category.id_comp _)
      | (a, false) => (Fintype.sum_bool _).trans (by
          have h := congrArg (fun z => (α a).hom ≫ z ≫ (α a).inv)
            (biprod.total (X := U a) (Y := L a))
          simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
            Iso.hom_inv_id] at h ⊢
          rw [add_comm]
          exact h)

/-- **Gaussian elimination along edges**: for each `a` the part `L a` of the first summand and the
second summand are joined by an isomorphism, in one of the two directions, which starts in the
degree `μ a`. What is left are the parts `U a`. -/
theorem nonempty_homotopyEquiv_of_edges (S : Splitting X (A × Bool)) {U L : A → C}
    (α : ∀ a, S.obj (a, false) ≅ U a ⊞ L a) (S' : Splitting Y A) (β : ∀ a, S'.obj a ≅ U a)
    (hdeg : ∀ a, S'.deg a = S.deg (a, false)) (hU : ∀ a a', S'.deg a' ≠ S'.deg a + 1)
    {μ : A → ℤ} (hμ : Function.Injective μ)
    (h : ∀ a, (S.deg (a, false) = μ a ∧ S.deg (a, true) = μ a + 1 ∧
        IsIso (biprod.inr ≫ (α a).inv ≫ S.mat (a, false) (a, true))) ∨
      (S.deg (a, true) = μ a ∧ S.deg (a, false) = μ a + 1 ∧
        IsIso (S.mat (a, true) (a, false) ≫ (α a).hom ≫ biprod.snd))) :
    Nonempty (HomotopyEquiv X Y) := by
  classical
  let up : A → Σ x : A × Bool, Piece x := fun a =>
    if S.deg (a, false) = μ a then ⟨(a, true), ()⟩ else ⟨(a, false), true⟩
  let dn : A → Σ x : A × Bool, Piece x := fun a =>
    if S.deg (a, false) = μ a then ⟨(a, false), true⟩ else ⟨(a, true), ()⟩
  let f : A ⊕ (A ⊕ A) ≃ Σ x : A × Bool, Piece x :=
    { toFun := Sum.elim (fun a => ⟨(a, false), false⟩) (Sum.elim dn up)
      invFun := fun x => match x with
        | ⟨(a, false), b⟩ => cond (show Bool from b)
            (if S.deg (a, false) = μ a then .inr (.inl a) else .inr (.inr a)) (.inl a)
        | ⟨(a, true), _⟩ => if S.deg (a, false) = μ a then .inr (.inr a) else .inr (.inl a)
      left_inv := by
        rintro (a | a | a)
        · rfl
        · by_cases ha : S.deg (a, false) = μ a <;> simp [dn, ha]
        · by_cases ha : S.deg (a, false) = μ a <;> simp [up, ha]
      right_inv := by
        rintro ⟨⟨a, _ | _⟩, b⟩
        · cases b
          · rfl
          · by_cases ha : S.deg (a, false) = μ a <;> simp [up, dn, ha]
        · by_cases ha : S.deg (a, false) = μ a <;> simp [up, dn, ha] <;> rfl }
  let S₂ := (pieces S α).reindex f.symm
  have hd : ∀ x, S₂.deg x = S.deg (f x).1 := fun x => rfl
  have hdn : ∀ a, S₂.deg (.inr (.inl a)) = μ a := fun a => by
    rw [hd]
    show S.deg (dn a).1 = _
    by_cases ha : S.deg (a, false) = μ a
    · simp only [dn, ha, if_true]
    · simp only [dn, ha, if_false]
      exact ((h a).resolve_left fun h => ha h.1).1
  have hup : ∀ a, S₂.deg (.inr (.inr a)) = μ a + 1 := fun a => by
    rw [hd]
    show S.deg (up a).1 = _
    by_cases ha : S.deg (a, false) = μ a
    · simp only [up, ha, if_true]
      exact ((h a).resolve_right fun h => by omega).2.1
    · simp only [up, ha, if_false]
      exact ((h a).resolve_left fun h => ha h.1).2.1
  refine nonempty_homotopyEquiv_of_pairs S₂ S' β hdeg (fun a a' => ?_)
    (fun a => by rw [hdn, hup]) (fun a a' haa' => S₂.mat_eq_zero ?_) fun a => ?_
  · have := hU a a'
    rwa [hdeg, hdeg] at this
  · rw [hdn, hup]
    exact fun h => haa' (hμ (by omega))
  · show IsIso ((pieces S α).mat (dn a) (up a))
    by_cases ha : S.deg (a, false) = μ a
    · have := ((h a).resolve_right fun h => by omega).2.2
      rw [show dn a = ⟨(a, false), true⟩ from if_pos ha, show up a = ⟨(a, true), ()⟩ from if_pos ha]
      refine (congrArg IsIso ?_).mpr this
      exact (S.refine_mat ..).trans ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
        (Category.assoc _ _ _))
    · have := ((h a).resolve_left fun h => ha h.1).2.2
      rw [show dn a = ⟨(a, true), ()⟩ from if_neg ha, show up a = ⟨(a, false), true⟩ from if_neg ha]
      exact (congrArg IsIso ((S.refine_mat ..).trans (Category.id_comp _))).mpr this

end Edges

section Sum

variable {C : Type*} [Category C] [Preadditive C] {X Y : CochainComplex C ℤ} {K J : Type}
  [Fintype K] [Fintype J] [HasBinaryBiproduct X Y]

/-- Maps between complexes that compose to a third do so in every degree. -/
theorem comp_f_eq {X Y Z : CochainComplex C ℤ} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h)
    (k : ℤ) {A B : C} (i : A ⟶ X.X k) (q : Z.X k ⟶ B) :
    (i ≫ f.f k) ≫ g.f k ≫ q = i ≫ h.f k ≫ q := by
  simp [← e]

/-- The splitting of the sum of two split complexes. -/
def sumSplitting (S : Splitting X K) (S' : Splitting Y J) : Splitting (X ⊞ Y) (K ⊕ J) where
  obj := Sum.elim S.obj S'.obj
  deg := Sum.elim S.deg S'.deg
  ι k t := match t with
    | .inl t => S.ι k t ≫ (biprod.inl : X ⟶ X ⊞ Y).f k
    | .inr t => S'.ι k t ≫ (biprod.inr : Y ⟶ X ⊞ Y).f k
  π k t := match t with
    | .inl t => (biprod.fst : X ⊞ Y ⟶ X).f k ≫ S.π k t
    | .inr t => (biprod.snd : X ⊞ Y ⟶ Y).f k ≫ S'.π k t
  ι_π_self t := by
    rcases t with t | t
    exacts [(comp_f_eq biprod.inl_fst _ _ _).trans
        ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (S.ι_π_self t)),
      (comp_f_eq biprod.inr_snd _ _ _).trans
        ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (S'.ι_π_self t))]
  ι_π_of_ne k t t' h := by
    rcases t with t | t <;> rcases t' with t' | t'
    exacts [(comp_f_eq biprod.inl_fst _ _ _).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
        (S.ι_π_of_ne k t t' fun h' => h (by rw [h']))),
      (comp_f_eq biprod.inl_snd _ _ _).trans ((congrArg (_ ≫ ·) zero_comp).trans comp_zero),
      (comp_f_eq biprod.inr_fst _ _ _).trans ((congrArg (_ ≫ ·) zero_comp).trans comp_zero),
      (comp_f_eq biprod.inr_snd _ _ _).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
        (S'.ι_π_of_ne k t t' fun h' => h (by rw [h'])))]
  ι_eq_zero k t h := by
    rcases t with t | t
    exacts [(congrArg (· ≫ _) (S.ι_eq_zero k t h)).trans zero_comp,
      (congrArg (· ≫ _) (S'.ι_eq_zero k t h)).trans zero_comp]
  π_eq_zero k t h := by
    rcases t with t | t
    exacts [(congrArg (_ ≫ ·) (S.π_eq_zero k t h)).trans comp_zero,
      (congrArg (_ ≫ ·) (S'.π_eq_zero k t h)).trans comp_zero]
  sum_π_ι k := by
    have h₁ : ∑ t, ((biprod.fst : X ⊞ Y ⟶ X).f k ≫ S.π k t) ≫ S.ι k t ≫
        (biprod.inl : X ⟶ X ⊞ Y).f k = (biprod.fst ≫ biprod.inl : X ⊞ Y ⟶ _).f k := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp only [← Category.assoc (S.π k _), ← Preadditive.sum_comp, S.sum_π_ι, Category.id_comp,
        HomologicalComplex.comp_f]
    have h₂ : ∑ t, ((biprod.snd : X ⊞ Y ⟶ Y).f k ≫ S'.π k t) ≫ S'.ι k t ≫
        (biprod.inr : Y ⟶ X ⊞ Y).f k = (biprod.snd ≫ biprod.inr : X ⊞ Y ⟶ _).f k := by
      simp only [Category.assoc, ← Preadditive.comp_sum]
      simp only [← Category.assoc (S'.π k _), ← Preadditive.sum_comp, S'.sum_π_ι, Category.id_comp,
        HomologicalComplex.comp_f]
    exact (Fintype.sum_sum_type _).trans ((congrArg₂ (· + ·) h₁ h₂).trans
      (congrArg (fun z => z.f k) (biprod.total (X := X) (Y := Y))))

end Sum

section Summands

/-- A map out of a summand, read through isomorphisms. -/
theorem isIso_summand {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
    {O O' W R U L : V} (φ : O ≅ W) (ψ : W ≅ U ⊞ L) (φ' : O' ≅ R) {f : W ⟶ R}
    (h : IsIso (biprod.inr ≫ ψ.inv ≫ f)) :
    IsIso (biprod.inr ≫ (φ ≪≫ ψ).inv ≫ φ.hom ≫ f ≫ φ'.inv) := by
  have e : biprod.inr ≫ (φ ≪≫ ψ).inv ≫ φ.hom ≫ f ≫ φ'.inv =
      (biprod.inr ≫ ψ.inv ≫ f) ≫ φ'.inv := by simp
  rw [e]
  infer_instance

/-- A map into a summand, read through isomorphisms. -/
theorem isIso_summand' {V : Type*} [Category V] [Preadditive V] [HasBinaryBiproducts V]
    {O O' W R U L : V} (φ : O ≅ W) (ψ : W ≅ U ⊞ L) (φ' : O' ≅ R) {f : R ⟶ W}
    (h : IsIso (f ≫ ψ.hom ≫ biprod.snd)) :
    IsIso ((φ'.hom ≫ f ≫ φ.inv) ≫ (φ ≪≫ ψ).hom ≫ biprod.snd) := by
  have e : (φ'.hom ≫ f ≫ φ.inv) ≫ (φ ≪≫ ψ).hom ≫ biprod.snd =
      φ'.hom ≫ f ≫ ψ.hom ≫ biprod.snd := by simp
  rw [e]
  infer_instance

end Summands

end FurtherTheory.LinkValues

end
