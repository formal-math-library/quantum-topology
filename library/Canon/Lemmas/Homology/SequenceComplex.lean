/-
A sequence of objects as a chain complex of formal sums with one summand in each degree.
-/
import Canon.Lemmas.Homology.ContractibleRange
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# The complex of a sequence

A sequence `X 0 ⟶ X 1 ⟶ ⋯` with composites zero is a chain complex of formal sums, `X k` being
the only summand in the degree `-k`.

## Main definitions and results

* `CategoryTheory.Mat_.sequenceComplex`: the complex.
* `CategoryTheory.Mat_.isContractibleOn_map_sequenceComplex`: maps backwards with
  `d h + h d = 1` contract its image under an additive functor.
-/

open CategoryTheory Limits

noncomputable section

namespace CategoryTheory.Mat_

universe v u

variable {V : Type u} [Category.{v} V] [Preadditive V]

/-- The position `k` with `k = -p`, if there is one. -/
abbrev SequenceIndex (p : ℤ) : Type := {k : ℕ // (k : ℤ) = -p}

instance (p : ℤ) : Subsingleton (SequenceIndex p) :=
  ⟨fun a b => Subtype.ext (Int.ofNat.inj (a.2.trans b.2.symm))⟩

/-- There is at most one position. -/
@[instance_reducible]
def sequenceIndexFintype (p : ℤ) : Fintype (SequenceIndex p) :=
  @Fintype.ofFinite _ Finite.of_subsingleton

attribute [local instance] sequenceIndexFintype

/-- The formal sum in the degree `p`. -/
def sequenceObj (X : ℕ → V) (p : ℤ) : Mat_ V := ⟨SequenceIndex p, fun k => X k.1⟩

variable (X : ℕ → V) (δ : ∀ k, X k ⟶ X (k + 1))

/-- The matrix of the differential. -/
def sequenceD (p q : ℤ) : sequenceObj X p ⟶ sequenceObj X q :=
  fun k l => if h : l.1 = k.1 + 1 then δ k.1 ≫ eqToHom (congrArg X h.symm) else 0

/-- The only entry of the differential. -/
theorem sequenceD_apply {p q : ℤ} (k : SequenceIndex p) (hk : ((k.1 + 1 : ℕ) : ℤ) = -q) :
    sequenceD X δ p q k ⟨k.1 + 1, hk⟩ = δ k.1 :=
  (dif_pos rfl).trans (Category.comp_id _)

/-- **The complex of a sequence.** -/
def sequenceComplex (hδ : ∀ k, δ k ≫ δ (k + 1) = 0) : ChainComplex (Mat_ V) ℤ where
  X := sequenceObj X
  d := sequenceD X δ
  shape p q hpq := by
    funext k l
    refine dif_neg fun h => hpq ?_
    have hk : (k.1 : ℤ) = -p := k.2
    have hl : (l.1 : ℤ) = -q := l.2
    change q + 1 = p
    omega
  d_comp_d' p q r _ _ := by
    funext k l
    refine (comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun m _ => ?_)
    obtain ⟨m, hm⟩ := m
    obtain ⟨l, hl⟩ := l
    by_cases h : m = k.1 + 1
    · subst h
      by_cases h' : l = k.1 + 1 + 1
      · subst h'
        exact (congrArg₂ (· ≫ ·) (sequenceD_apply X δ k hm)
          (sequenceD_apply X δ ⟨k.1 + 1, hm⟩ hl)).trans (hδ k.1)
      · exact (congrArg (_ ≫ ·) (dif_neg h')).trans comp_zero
    · exact (congrArg (· ≫ _) (dif_neg h)).trans zero_comp

section Contraction

universe u'

variable {W : Type u'} [Category.{v} W] [Preadditive W] (F : V ⥤ W) [F.Additive]
  (h : ∀ k, F.obj (X (k + 1)) ⟶ F.obj (X k))

/-- The matrix of a contraction. -/
def sequenceS (p q : ℤ) : F.mapMat_.obj (sequenceObj X p) ⟶ F.mapMat_.obj (sequenceObj X q) :=
  fun k l => if e : k.1 = l.1 + 1 then
    eqToHom (congrArg (fun m => F.obj (X m)) e) ≫ h l.1 else 0

/-- The only entry of the contraction. -/
theorem sequenceS_apply {p q : ℤ} (l : SequenceIndex q) (hl : ((l.1 + 1 : ℕ) : ℤ) = -p) :
    sequenceS X F h p q ⟨l.1 + 1, hl⟩ l = h l.1 :=
  (dif_pos rfl).trans (Category.id_comp _)

/-- **A contraction of the sequence contracts its complex.** -/
theorem isContractibleOn_map_sequenceComplex [F.mapMat_.PreservesZeroMorphisms] (hδ : ∀ k, δ k ≫
    δ (k + 1) = 0)
    (h0 : F.map (δ 0) ≫ h 0 = 𝟙 _)
    (hs : ∀ k, h k ≫ F.map (δ k) + F.map (δ (k + 1)) ≫ h (k + 1) = 𝟙 _) :
    ((F.mapMat_.mapHomologicalComplex (ComplexShape.down ℤ)).obj
      (sequenceComplex X δ hδ)).IsContractibleOn Set.univ := by
  refine ⟨sequenceS X F h, fun i _ => ?_⟩
  suffices key : ∀ q r : ℤ, q = i - 1 → r = i + 1 →
      F.mapMat_.map (sequenceD X δ i q) ≫ sequenceS X F h q i +
          sequenceS X F h i r ≫ F.mapMat_.map (sequenceD X δ r i) =
        𝟙 (F.mapMat_.obj (sequenceObj X i)) from
    (HomologicalComplex.nullHomotopicMap_f_apply _ i).trans
      (key _ _ (ChainComplex.next ℤ i) (ChainComplex.prev ℤ i))
  rintro q r rfl rfl
  funext a b
  obtain rfl : a = b := Subsingleton.elim (α := SequenceIndex i) a b
  obtain ⟨k, hk⟩ := a
  refine Eq.trans ?_ (id_apply_self (F.mapMat_.obj (sequenceObj X i)) (⟨k,
      hk⟩ : SequenceIndex i)).symm
  have hk' : ((k + 1 : ℕ) : ℤ) = -(i - 1) := by push_cast; omega
  have hout : (F.mapMat_.map (sequenceD X δ i (i - 1)) ≫ sequenceS X F h (i - 1) i) ⟨k, hk⟩
      ⟨k, hk⟩ = F.map (δ k) ≫ h k := by
    refine (comp_apply _ _ _ _).trans ((Fintype.sum_eq_single (⟨k + 1, hk'⟩ : SequenceIndex (i - 1))
      fun m hm => absurd (Subsingleton.elim (α := SequenceIndex (i - 1)) m _) hm).trans ?_)
    exact congrArg₂ (· ≫ ·) (congrArg F.map (sequenceD_apply X δ ⟨k, hk⟩ hk'))
      (sequenceS_apply X F h ⟨k, hk⟩ hk')
  cases k with
  | zero =>
    have hin : (sequenceS X F h i (i + 1) ≫ F.mapMat_.map (sequenceD X δ (i + 1) i)) ⟨0, hk⟩
        ⟨0, hk⟩ = 0 := by
      refine (comp_apply _ _ _ _).trans (Finset.sum_eq_zero fun m _ => ?_)
      obtain ⟨m, hm⟩ := m
      omega
    refine (congrArg₂ (· + ·) hout hin).trans ?_
    exact (add_zero _).trans h0
  | succ k =>
    have hk'' : (k : ℤ) = -(i + 1) := by push_cast at hk; omega
    have hin : (sequenceS X F h i (i + 1) ≫ F.mapMat_.map (sequenceD X δ (i + 1) i)) ⟨k + 1, hk⟩
        ⟨k + 1, hk⟩ = h k ≫ F.map (δ k) := by
      refine (comp_apply _ _ _ _).trans ((Fintype.sum_eq_single (⟨k, hk''⟩ : SequenceIndex (i + 1))
        fun m hm => absurd (Subsingleton.elim (α := SequenceIndex (i + 1)) m _) hm).trans ?_)
      exact congrArg₂ (· ≫ ·) (sequenceS_apply X F h ⟨k, hk''⟩ hk)
        (congrArg F.map (sequenceD_apply X δ ⟨k, hk''⟩ hk))
    refine (congrArg₂ (· + ·) hout hin).trans ?_
    exact (add_comm _ _).trans (hs k)

end Contraction

end CategoryTheory.Mat_

end
