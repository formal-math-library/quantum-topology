/-
A 2-functor to sl_2 foams that is not additive.
-/
import Canon.FoamCategories.Sl2.FoamTwoCategory
import Canon.FoamCategories.Sl2.QuantumSl
import Canon.Lemmas.FoamCategories.PresentedFunctor.IdempotentLift
import Canon.Lemmas.FoamCategories.PresentedFunctor.ImageValues
import Canon.Lemmas.FoamCategories.Sl2.EndBottom
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.ParameterZero
import Canon.Lemmas.FoamCategories.Sl2.StateSpace
import Mathlib.Tactic

/-!
# The tensor square of a formal sum

For `m = 0` there are no diagrams but multiples of identities, so a 1-morphism of `U̇_Q(sl_0)` is a
free graded module `V`. The 2-functor `V ↦ V ⊗ V`, the second factor without its grading, goes to
the foams without uprights. It takes every shifted identity to itself and is not additive: it takes
twice a 2-morphism to four times its image.

* `FoamCat.Sl2.TensorSquare.squarePre`: the 2-functor on `U_Q(sl_0)`.
* `FoamCat.Sl2.TensorSquare.square`: its extension to `U̇_Q(sl_0)`.
* `FoamCat.Sl2.TensorSquare.square_not_linear`: it is not additive.
-/

namespace FoamCat.Sl2.TensorSquare

open CategoryTheory Bicategory Limits PresentedBicategory

noncomputable section

/-! ### Scalars of the source -/

abbrev KCell := PreCell ℤ (KacMoody.Letter (Fin (0 - 1)))
  (KacMoody.Gen (Fin (0 - 1)) (Fin (0 - 1) → ℤ) (KacMoody.LeftGen (Fin (0 - 1)) (Fin (0 - 1) → ℤ)))

def ε : KCell →ₐ[ℤ] ℤ := FreeAlgebra.lift ℤ fun _ => 0

theorem ε_whisk (u v : List (KacMoody.Letter (Fin (0 - 1)))) (m : KCell) :
    ε (whisk ℤ u v m) = ε m := by
  have h : ε.comp (whisk ℤ u v) = ε := by
    apply FreeAlgebra.hom_ext
    funext l
    simp [ε]
  exact DFunLike.congr_fun h m

variable {a b c d : SlDiagrams ℤ 0}

instance instIsEmptyNode : IsEmpty (Fin (0 - 1)) := inferInstanceAs (IsEmpty (Fin 0))

instance instIsEmptyGen : IsEmpty (KacMoody.Gen (Fin (0 - 1)) (Fin (0 - 1) → ℤ)
    (KacMoody.LeftGen (Fin (0 - 1)) (Fin (0 - 1) → ℤ))) :=
  ⟨fun g => by rcases g with g | g | g | g | g | g <;> exact isEmptyElim (α := Fin (0 - 1)) g.1⟩

theorem ideal_le_ker {x : Fin (0 - 1) → ℤ} {u v : List (KacMoody.Letter (Fin (0 - 1)))} {m : KCell}
    (h : m ∈ PresentedBicategory.ideal ℤ (KacMoody.act (slRoot 0))
      (KacMoody.Gen.reg KacMoody.leftReg) (KacMoody.Gen.dom KacMoody.leftDom)
      (KacMoody.Gen.cod KacMoody.leftCod)
      (fun lam x y => KacMoody.coreRel ℤ (slRoot 0) (slQ ℤ 0) lam x y ∪
        KacMoody.extendedRel ℤ (slRoot 0) (slCoroot 0) (slBubble ℤ 0) lam x y) x u v) :
    ε m = 0 := by
  induction h using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨p, q, x', y', ρ, α, β, hρ, -, -, -, rfl⟩ := hm
    rw [map_mul, map_mul, ε_whisk]
    rcases hρ with hρ | ⟨_, g, _⟩
    · exfalso
      revert hρ
      simp [KacMoody.coreRel, KacMoody.extendedRel]
    · exact isEmptyElim g
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- The scalar of a diagram of the source. -/
def scalar {f g : a ⟶ b} (η : f ⟶ g) : ℤ :=
  ε (exists_cell η).choose

theorem scalar_cell {f g : a ⟶ b} (m : KCell)
    (hm : m ∈ PresentedBicategory.cells ℤ (KacMoody.act (slRoot 0))
      (KacMoody.Gen.reg KacMoody.leftReg) (KacMoody.Gen.dom KacMoody.leftDom)
      (KacMoody.Gen.cod KacMoody.leftCod) a.as f.1 g.1) :
    scalar (cell f g m hm) = ε m := by
  obtain ⟨hn, e⟩ := (exists_cell (cell f g m hm)).choose_spec
  have h := ideal_le_ker (cell_eq_cell_iff.1 e)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

theorem scalar_add {f g : a ⟶ b} (η θ : f ⟶ g) : scalar (η + θ) = scalar η + scalar θ := by
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  obtain ⟨n, hn, rfl⟩ := exists_cell θ
  exact (congrArg scalar (cell_add hm hn).symm).trans ((scalar_cell _ _).trans
    ((map_add ε m n).trans (congrArg₂ (· + ·) (scalar_cell _ hm).symm (scalar_cell _ hn).symm)))

def scalarHom (f g : a ⟶ b) : (f ⟶ g) →+ ℤ := AddMonoidHom.mk' scalar scalar_add

theorem scalar_zero (f g : a ⟶ b) : scalar (0 : f ⟶ g) = 0 := (scalarHom f g).map_zero

theorem scalar_id (f : a ⟶ b) : scalar (𝟙 f) = 1 := by
  exact (congrArg scalar (id_eq_cell f)).trans ((scalar_cell _ _).trans (map_one ε))

theorem scalar_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    scalar (η ≫ θ) = scalar η * scalar θ := by
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  obtain ⟨n, hn, rfl⟩ := exists_cell θ
  exact (congrArg scalar (cell_comp_cell hm hn)).trans ((scalar_cell _ _).trans
    ((map_mul ε m n).trans (congrArg₂ (· * ·) (scalar_cell _ hm).symm (scalar_cell _ hn).symm)))

theorem scalar_eqToHom {f g : a ⟶ b} (h : f = g) : scalar (eqToHom h) = 1 := by
  subst h
  exact scalar_id f

theorem scalar_whiskerLeft (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    scalar (f ◁ η) = scalar η := by
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  exact (congrArg scalar (whiskerLeft_cell f hm)).trans ((scalar_cell _ _).trans
    ((ε_whisk _ _ m).trans (scalar_cell _ hm).symm))

theorem scalar_whiskerRight {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    scalar (η ▷ h) = scalar η := by
  obtain ⟨m, hm, rfl⟩ := exists_cell η
  exact (congrArg scalar (cell_whiskerRight h hm)).trans ((scalar_cell _ _).trans
    ((ε_whisk _ _ m).trans (scalar_cell _ hm).symm))

theorem ε_eq_zero_of_ne
    {m : KCell} {gdeg : KacMoody.Gen (Fin (0 - 1)) (Fin (0 - 1) → ℤ)
      (KacMoody.LeftGen (Fin (0 - 1)) (Fin (0 - 1) → ℤ)) → ℤ} {n : ℤ} (hn : n ≠ 0)
    (hm : m ∈ PreCell.homogeneousPart ℤ gdeg n) : ε m = 0 := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, rfl, rfl⟩ := hm
    cases d with
    | nil => exact absurd rfl hn
    | cons l d => exact isEmptyElim l.2.1
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

/-- A 2-morphism between shifted 1-morphisms with different shifts has the scalar zero. -/
theorem shift_eq_of_scalar {x y : Shifted (SlDiagrams ℤ 0)} {f g : x ⟶ y} (η : f ⟶ g)
    (h : scalar η.1 ≠ 0) : f.shift = g.shift := by
  by_contra hne
  obtain ⟨m, hm, hdeg, e⟩ := (mem_grading_deg_iff _ (fun _ _ _ _ hρ _ => by
    exfalso
    revert hρ
    simp [KacMoody.coreRel, KacMoody.extendedRel])).1 η.2
  exact h ((congrArg scalar e.symm).trans
    ((scalar_cell m hm).trans (ε_eq_zero_of_ne (sub_ne_zero.2 hne) hdeg)))

/-- The Kronecker symbol. -/
def δ {α : Type} (i j : α) : ℤ := open scoped Classical in if i = j then 1 else 0

theorem δ_self {α : Type} (i : α) : δ i i = 1 := if_pos rfl

theorem δ_ne {α : Type} {i j : α} (h : i ≠ j) : δ i j = 0 := if_neg h

theorem eq_of_δ {α : Type} {i j : α} (h : δ i j ≠ 0) : i = j := by
  by_contra e
  exact h (δ_ne e)

theorem δ_prod {α β : Type} (i j : α × β) : δ i j = δ i.1 j.1 * δ i.2 j.2 := by
  obtain ⟨a, b⟩ := i
  obtain ⟨c, d⟩ := j
  by_cases h₁ : a = c
  · subst h₁
    by_cases h₂ : b = d
    · subst h₂
      simp [δ_self]
    · simp [δ_self, δ_ne h₂, δ_ne (show (a, b) ≠ (a, d) by simpa using h₂)]
  · simp [δ_ne h₁, δ_ne (show (a, b) ≠ (c, d) by simp [h₁])]

theorem δ_symm {α : Type} (i j : α) : δ i j = δ j i := by
  by_cases h : i = j
  · rw [h]
  · rw [δ_ne h, δ_ne (Ne.symm h)]

theorem sum_δ_left {α : Type} [Fintype α] (a : α) (f : α → ℤ) : ∑ j, δ a j * f j = f a := by
  rw [Finset.sum_eq_single a (fun j _ hj => by rw [δ_ne (Ne.symm hj), zero_mul]) (by simp),
    δ_self, one_mul]

theorem sum_δ_right {α : Type} [Fintype α] (a : α) (f : α → ℤ) : ∑ j, f j * δ a j = f a := by
  rw [← sum_δ_left a f]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem δ_equiv {α β : Type} (e : α ≃ β) (i j : α) : δ (e i) (e j) = δ i j := by
  by_cases h : i = j
  · rw [h, δ_self, δ_self]
  · rw [δ_ne h, δ_ne (e.injective.ne h)]

/-! ### Scalar matrices of the target -/

/-- The empty sequence of labels. -/
abbrev noLabels : Option (Labels 0) := some finZeroElim

/-- The only object used in the target. -/
abbrev pt : Foam 0 := (⟨PresentedBicategory.mk noLabels⟩ : Shifted _)

/-- Its diagram object. -/
abbrev pt₀ : FoamDiagrams 0 := (FormalSums.as (C := Shifted (FoamDiagrams 0)) pt).as

/-- The empty ladder. -/
abbrev e₀ : pt₀ ⟶ pt₀ := homMk [] rfl

/-- A sum of shifts of the empty ladder. -/
abbrev O (ι : Type) [Fintype ι] (t : ι → ℤ) : pt ⟶ pt := ⟨ι, fun i => Shifted.shift e₀ (t i)⟩

/-- A scalar between two shifts of the empty ladder, nonzero only between equal shifts. -/
def sc (c : ℤ) (t u : ℤ) : Shifted.shift e₀ t ⟶ Shifted.shift e₀ u :=
  ⟨if t = u then c • 𝟙 e₀ else 0, by
    split_ifs with h
    · exact zsmul_mem (Grading.mem_of_eq (by simp [h]) (Grading.id_mem e₀)) c
    · exact zero_mem _⟩

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {t : ι → ℤ} {u : κ → ℤ} {v : μ → ℤ}

/-- A matrix of scalars. -/
def scMat (t : ι → ℤ) (u : κ → ℤ) (c : ι → κ → ℤ) : O ι t ⟶ O κ u :=
  fun i j => sc (c i j) (t i) (u j)

theorem scMat_congr {c d : ι → κ → ℤ} (h : ∀ i j, t i = u j → c i j = d i j) :
    scMat t u c = scMat t u d := by
  funext i j
  refine Subtype.ext ?_
  simp only [scMat, sc]
  split_ifs with e
  · rw [h i j e]
  · rfl

theorem scMat_comp (c : ι → κ → ℤ) (d : κ → μ → ℤ)
    (hc : ∀ i j, c i j ≠ 0 → t i = u j) :
    scMat t u c ≫ scMat u v d = scMat t v fun i l => ∑ j, c i j * d j l := by
  funext i l
  refine Subtype.ext ?_
  rw [Mat_.comp_apply, AddSubgroup.val_finsetSum]
  show ∑ j, (scMat t u c i j).1 ≫ (scMat u v d j l).1 = _
  simp only [scMat, sc]
  by_cases e : t i = v l
  · rw [if_pos e]
    refine Eq.trans ?_
      (Finset.sum_smul (f := fun j => c i j * d j l) (x := 𝟙 e₀) (s := Finset.univ)).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h₁ : t i = u j
    · rw [if_pos h₁, if_pos (h₁.symm.trans e), Preadditive.zsmul_comp, Category.id_comp, smul_smul]
    · rw [if_neg h₁, zero_comp, not_ne_iff.1 (mt (hc i j) h₁), zero_mul, zero_smul]
  · rw [if_neg e]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases h₁ : t i = u j
    · rw [if_neg (fun h => e (h₁.trans h)), comp_zero]
    · rw [if_neg h₁, zero_comp]

theorem scMat_id : scMat t t (fun i j => δ i j) = 𝟙 (O ι t) := by
  funext i j
  refine Subtype.ext ?_
  simp only [scMat, sc]
  by_cases h : i = j
  · subst h
    rw [δ_self, if_pos rfl, one_smul]
    exact (congrArg Subtype.val (Mat_.id_apply_self (O ι t :) i)).symm
  · rw [δ_ne h, zero_smul, ite_self]
    exact (congrArg Subtype.val (Mat_.id_apply_of_ne (O ι t :) _ _ h)).symm

/-- Horizontal composition of scalars multiplies them. -/
theorem hcomp_sc {c c' : ℤ} {t t' u u' : ℤ} (hc : c ≠ 0 → t = t') (hc' : c' ≠ 0 → u = u') :
    (hcomp₂B (sc c t t') (sc c' u u')).1 = (sc (c * c') (t + u) (t' + u')).1 := by
  show (sc c t t').1 ▷ e₀ ≫ e₀ ◁ (sc c' u u').1 = _
  simp only [sc]
  by_cases h : t = t'
  · subst h
    by_cases h' : u = u'
    · subst h'
      rw [if_pos rfl, if_pos rfl, if_pos rfl,
        show e₀ ◁ (c' • 𝟙 e₀) = c' • (e₀ ◁ 𝟙 e₀) from map_zsmul (AddMonoidHom.mk' (e₀ ◁ ·)
          (LocallyPreadditive.whiskerLeft_add e₀)) c' (𝟙 e₀),
        show (c • 𝟙 e₀) ▷ e₀ = c • (𝟙 e₀ ▷ e₀) from map_zsmul (AddMonoidHom.mk' (· ▷ e₀)
          (fun x y => LocallyPreadditive.add_whiskerRight x y e₀)) c (𝟙 e₀),
        whiskerLeft_id, id_whiskerRight, Preadditive.zsmul_comp, Category.id_comp, smul_smul]
      rfl
    · rw [if_pos rfl, if_neg h', if_neg (fun e => h' (by omega))]
      exact (congrArg (_ ≫ ·) (map_zero (AddMonoidHom.mk' (e₀ ◁ ·)
        (LocallyPreadditive.whiskerLeft_add e₀)))).trans comp_zero
  · rw [if_neg h, not_ne_iff.1 (mt hc h), zero_mul, zero_smul, ite_self]
    exact (congrArg (· ≫ _) (map_zero (AddMonoidHom.mk' (· ▷ e₀)
      (fun x y => LocallyPreadditive.add_whiskerRight x y e₀)))).trans zero_comp

variable {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {t' : ι' → ℤ} {u' : κ' → ℤ}

/-- The sum of two families of shifts. -/
abbrev tAdd (t : ι → ℤ) (u : κ → ℤ) : ι × κ → ℤ := fun p => t p.1 + u p.2

theorem scMat_hcomp (c : ι → ι' → ℤ) (d : κ → κ' → ℤ)
    (hc : ∀ i j, c i j ≠ 0 → t i = t' j) (hd : ∀ i j, d i j ≠ 0 → u i = u' j) :
    (matCompMap (scMat t t' c) (scMat u u' d) : O ι t ≫ O κ u ⟶ O ι' t' ≫ O κ' u') =
      scMat (tAdd t u) (tAdd t' u') fun p q => c p.1 q.1 * d p.2 q.2 :=
  funext fun p => funext fun q => Subtype.ext (hcomp_sc (hc p.1 q.1) (hd p.2 q.2))

theorem scMat_whiskerLeft (d : κ → κ' → ℤ) (hd : ∀ i j, d i j ≠ 0 → u i = u' j) :
    O ι t ◁ scMat u u' d =
      scMat (tAdd t u) (tAdd t u') fun p q => (δ p.1 q.1) * d p.2 q.2 := by
  have h := scMat_hcomp (t := t) (t' := t) (u := u) (u' := u')
    (fun i j : ι => δ i j) d (fun i j h => by rw [eq_of_δ h]) hd
  rw [scMat_id] at h
  exact h

theorem scMat_whiskerRight (c : ι → ι' → ℤ) (hc : ∀ i j, c i j ≠ 0 → t i = t' j) :
    scMat t t' c ▷ O κ u =
      scMat (tAdd t u) (tAdd t' u) fun p q => c p.1 q.1 * (δ p.2 q.2) := by
  have h := scMat_hcomp (t := t) (t' := t') (u := u) (u' := u)
    c (fun i j : κ => δ i j) hc (fun i j h => by rw [eq_of_δ h])
  rw [scMat_id] at h
  exact h

theorem scMat_associator :
    (α_ (O ι t) (O κ u) (O μ v)).hom =
      scMat (tAdd (tAdd t u) v) (tAdd t (tAdd u v)) fun p q =>
        (δ p.1.1 q.1) * (δ p.1.2 q.2.1) *
          (δ p.2 q.2.2) := by
  funext p q
  refine Subtype.ext ?_
  show ((hcomp₂B (hcomp₂B ((𝟙 (O ι t :) : _) p.1.1 q.1) ((𝟙 (O κ u :) : _) p.1.2 q.2.1))
    ((𝟙 (O μ v :) : _) p.2 q.2.2)).1 ≫ (α_ e₀ e₀ e₀).hom) = _
  rw [← scMat_id, ← scMat_id, ← scMat_id]
  have hid : (α_ e₀ e₀ e₀).hom = 𝟙 e₀ := rfl
  rw [hid]
  refine (Category.comp_id _).trans ?_
  have hn : ∀ {ν : Type} {w : ν → ℤ} (i j : ν),
      (δ i j) ≠ 0 → w i = w j := fun i j h => by rw [eq_of_δ h]
  have h₂ := Subtype.ext_iff.2 (hcomp_sc (hn (w := t) p.1.1 q.1) (hn (w := u) p.1.2 q.2.1))
  rw [show hcomp₂B (scMat t t (fun i j => δ i j) p.1.1 q.1)
      (scMat u u (fun i j => δ i j) p.1.2 q.2.1) = _ from h₂]
  refine (hcomp_sc (fun h => ?_) (hn p.2 q.2.2)).trans ?_
  · rw [mul_ne_zero_iff] at h
    rw [hn _ _ h.1 (w := t), hn _ _ h.2 (w := u)]
  · simp [scMat, sc, add_assoc]
    rfl

theorem scMat_leftUnitor :
    (λ_ (O ι t)).hom = scMat (tAdd (fun _ : PUnit => 0) t) t
      fun p q => δ p.2 q := by
  funext p q
  refine Subtype.ext ?_
  show (λ_ e₀).hom ≫ ((𝟙 (O ι t :) : _) p.2 q).1 = _
  rw [← scMat_id]
  refine (Category.id_comp _).trans ?_
  simp [scMat, sc]
  rfl

theorem scMat_rightUnitor :
    (ρ_ (O ι t)).hom = scMat (tAdd t (fun _ : PUnit => 0)) t
      fun p q => δ p.1 q := by
  funext p q
  refine Subtype.ext ?_
  show (ρ_ e₀).hom ≫ ((𝟙 (O ι t :) : _) p.1 q).1 = _
  rw [← scMat_id]
  refine (Category.id_comp _).trans ?_
  simp [scMat, sc]

/-! ### The squaring functor -/

section Source

variable {A B C D : CategorifiedSl ℤ 0} {M M' M'' : A ⟶ B} {N N' : B ⟶ C} {K : C ⟶ D}

/-- The shifts of the summands. -/
abbrev shifts (M : A ⟶ B) : M.ι → ℤ := fun i => (M.X i).shift

/-- The scalars of a matrix of foams. -/
def sMat (φ : M ⟶ M') (i : M.ι) (j : M'.ι) : ℤ := scalar (φ i j).1

theorem sMat_shift (φ : M ⟶ M') (i : M.ι) (j : M'.ι) (h : sMat φ i j ≠ 0) :
    shifts M i = shifts M' j := shift_eq_of_scalar (φ i j) h

theorem sMat_id (M : A ⟶ B) (i j : M.ι) : sMat (𝟙 M) i j = δ i j := by
  by_cases h : i = j
  · subst h
    rw [δ_self]
    exact (congrArg (fun η => scalar (Subtype.val η)) (Mat_.id_apply_self (M :) i)).trans
      (scalar_id _)
  · rw [δ_ne h]
    exact (congrArg (fun η => scalar (Subtype.val η)) (Mat_.id_apply_of_ne (M :) _ _ h)).trans
      (scalar_zero _ _)

theorem sMat_comp (φ : M ⟶ M') (ψ : M' ⟶ M'') (i : M.ι) (l : M''.ι) :
    sMat (φ ≫ ψ) i l = ∑ j, sMat φ i j * sMat ψ j l := by
  refine Eq.trans (congrArg scalar (AddSubgroup.val_finsetSum _ _ _)) ?_
  refine Eq.trans (map_sum (scalarHom _ _) _ _) (Finset.sum_congr rfl fun j _ => ?_)
  exact scalar_comp _ _

theorem scalar_hcomp {x y z : Shifted (SlDiagrams ℤ 0)} {f f' : x ⟶ y} {g g' : y ⟶ z}
    (η : f ⟶ f') (θ : g ⟶ g') : scalar (hcomp₂B η θ).1 = scalar η.1 * scalar θ.1 := by
  show scalar (η.1 ▷ g.1 ≫ f'.1 ◁ θ.1) = _
  rw [scalar_comp, scalar_whiskerRight, scalar_whiskerLeft]

theorem sMat_whiskerLeft (M : A ⟶ B) (ψ : N ⟶ N') (p : (M ≫ N).ι) (q : (M ≫ N').ι) :
    sMat (M ◁ ψ) p q = (δ p.1 q.1) * sMat ψ p.2 q.2 :=
  (scalar_hcomp _ _).trans (congrArg (· * sMat ψ p.2 q.2) (sMat_id M p.1 q.1))

theorem sMat_whiskerRight (φ : M ⟶ M') (N : B ⟶ C) (p : (M ≫ N).ι) (q : (M' ≫ N).ι) :
    sMat (φ ▷ N) p q = sMat φ p.1 q.1 * (δ p.2 q.2) :=
  (scalar_hcomp _ _).trans (congrArg (sMat φ p.1 q.1 * ·) (sMat_id N p.2 q.2))

theorem scalar_associator {x y z w : SlDiagrams ℤ 0} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w) :
    scalar (α_ f g h).hom = 1 :=
  scalar_eqToHom (PresentedBicategory.comp_assoc' f g h)

theorem scalar_leftUnitor {x y : SlDiagrams ℤ 0} (f : x ⟶ y) : scalar (λ_ f).hom = 1 :=
  scalar_eqToHom (PresentedBicategory.id_comp' f)

theorem scalar_rightUnitor {x y : SlDiagrams ℤ 0} (f : x ⟶ y) : scalar (ρ_ f).hom = 1 :=
  scalar_eqToHom (PresentedBicategory.comp_id' f)

theorem sMat_associator (M : A ⟶ B) (N : B ⟶ C) (K : C ⟶ D) (p : ((M ≫ N) ≫ K).ι)
    (q : (M ≫ N ≫ K).ι) :
    sMat (α_ M N K).hom p q = (δ p.1.1 q.1) * (δ p.1.2 q.2.1) *
      (δ p.2 q.2.2) := by
  show scalar ((hcomp₂B (hcomp₂B ((𝟙 M : M ⟶ M) p.1.1 q.1) ((𝟙 N : N ⟶ N) p.1.2 q.2.1))
    ((𝟙 K : K ⟶ K) p.2 q.2.2)).1 ≫ (α_ _ _ _).hom) = _
  rw [scalar_comp, scalar_hcomp, scalar_hcomp]
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·) (sMat_id M _ _) (sMat_id N _ _))
    (sMat_id K _ _)) (scalar_associator _ _ _)).trans (mul_one _)

theorem sMat_leftUnitor (M : A ⟶ B) (p : (𝟙 A ≫ M).ι) (q : M.ι) :
    sMat (λ_ M).hom p q = δ p.2 q := by
  show scalar ((λ_ _).hom ≫ ((𝟙 M : M ⟶ M) p.2 q).1) = _
  rw [scalar_comp]
  exact (congrArg₂ (· * ·) (scalar_leftUnitor _) (sMat_id M _ _)).trans (one_mul _)

theorem sMat_rightUnitor (M : A ⟶ B) (p : (M ≫ 𝟙 B).ι) (q : M.ι) :
    sMat (ρ_ M).hom p q = δ p.1 q := by
  show scalar ((ρ_ _).hom ≫ ((𝟙 M : M ⟶ M) p.1 q).1) = _
  rw [scalar_comp]
  exact (congrArg₂ (· * ·) (scalar_rightUnitor _) (sMat_id M _ _)).trans (one_mul _)

/-- Two copies of the indices, with the shifts of the first. -/
abbrev sqShifts (M : A ⟶ B) : M.ι × M.ι → ℤ := fun p => shifts M p.1

/-- The square of a 1-morphism. -/
abbrev sqObj (M : A ⟶ B) : pt ⟶ pt := O (M.ι × M.ι) (sqShifts M)

/-- The square of a matrix. -/
def sqMap (φ : M ⟶ M') : sqObj M ⟶ sqObj M' :=
  scMat _ _ fun p q => sMat φ p.1 q.1 * sMat φ p.2 q.2

theorem sq_ne (φ : M ⟶ M') (p : M.ι × M.ι) (q : M'.ι × M'.ι)
    (h : sMat φ p.1 q.1 * sMat φ p.2 q.2 ≠ 0) : sqShifts M p = sqShifts M' q :=
  sMat_shift φ _ _ (mul_ne_zero_iff.1 h).1

theorem delta_ne {ι κ : Type} [Fintype ι] [Fintype κ] {t : ι → ℤ} {u : κ → ℤ}
    (e : ι → κ) (h : ∀ i, t i = u (e i)) (i : ι) (j : κ)
    (hne : (δ (e i) (j)) ≠ 0) : t i = u j := by
  rw [← eq_of_δ hne, h]

/-- Reindexing along a bijection of the summands. -/
def reindex {ι κ : Type} [Fintype ι] [Fintype κ] {t : ι → ℤ} {u : κ → ℤ} (e : ι ≃ κ)
    (h : ∀ i, t i = u (e i)) : O ι t ≅ O κ u where
  hom := scMat t u fun i j => δ (e i) (j)
  inv := scMat u t fun j i => δ (e i) (j)
  hom_inv_id := by
    rw [scMat_comp _ _ (delta_ne e h), ← scMat_id]
    refine scMat_congr fun i i' _ => ?_
    rw [sum_δ_left, δ_equiv, δ_symm]
  inv_hom_id := by
    rw [scMat_comp _ _ (fun j i h' => (delta_ne e h i j h').symm), ← scMat_id]
    refine scMat_congr fun j j' _ => ?_
    rw [← e.symm.sum_comp (fun i => δ (e i) j * δ (e i) j')]
    simp only [Equiv.apply_symm_apply]
    rw [← sum_δ_left j (fun k => δ k j')]
    exact Finset.sum_congr rfl fun k _ => by rw [δ_symm k j]

theorem reindex_hom_comp {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {t : ι → ℤ}
    {u : κ → ℤ} {v : μ → ℤ} (e : ι ≃ κ) (h : ∀ i, t i = u (e i)) (d : κ → μ → ℤ) :
    (reindex e h).hom ≫ scMat u v d = scMat t v fun i l => d (e i) l := by
  rw [reindex, scMat_comp _ _ (delta_ne e h)]
  exact scMat_congr fun i l _ => sum_δ_left _ _

theorem comp_reindex_inv {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {t : ι → ℤ}
    {u : κ → ℤ} {v : μ → ℤ} (e : ι ≃ κ) (h : ∀ i, t i = u (e i)) (c : μ → κ → ℤ)
    (hc : ∀ l j, c l j ≠ 0 → v l = u j) :
    scMat v u c ≫ (reindex e h).inv = scMat v t fun l i => c l (e i) := by
  rw [reindex, scMat_comp _ _ hc]
  exact scMat_congr fun l i _ => sum_δ_right _ _

theorem left_ne {ι κ κ' : Type} {t : ι → ℤ} {u : κ → ℤ} {u' : κ' → ℤ}
    (d : κ → κ' → ℤ) (hd : ∀ i j, d i j ≠ 0 → u i = u' j) (p : ι × κ) (q : ι × κ')
    (h : (δ p.1 q.1) * d p.2 q.2 ≠ 0) :
    t p.1 + u p.2 = t q.1 + u' q.2 := by
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
  rw [eq_of_δ h₁, hd _ _ h₂]

theorem right_ne {ι ι' κ : Type} {t : ι → ℤ} {t' : ι' → ℤ} {u : κ → ℤ}
    (c : ι → ι' → ℤ) (hc : ∀ i j, c i j ≠ 0 → t i = t' j) (p : ι × κ) (q : ι' × κ)
    (h : c p.1 q.1 * (δ p.2 q.2) ≠ 0) :
    t p.1 + u p.2 = t' q.1 + u q.2 := by
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
  rw [eq_of_δ h₂, hc _ _ h₁]

end Source

/-- The comparison of the square of a composite. -/
abbrev sqComp {A B C : CategorifiedSl ℤ 0} (M : A ⟶ B) (N : B ⟶ C) :
    sqObj (M ≫ N) ≅ sqObj M ≫ sqObj N :=
  reindex (t := sqShifts (M ≫ N)) (u := tAdd (sqShifts M) (sqShifts N))
    (Equiv.prodProdProdComm M.ι N.ι M.ι N.ι) fun _ => rfl

theorem sqId_shifts (p : PUnit × PUnit) :
    (fun _ : PUnit × PUnit => (0 : ℤ)) p = (fun _ : PUnit => (0 : ℤ)) (Equiv.prodPUnit PUnit p) :=
  rfl

/-- The comparison of the square of an identity. -/
abbrev sqId : O (PUnit × PUnit) (fun _ => (0 : ℤ)) ≅ O PUnit (fun _ => (0 : ℤ)) :=
  reindex (t := fun _ : PUnit × PUnit => (0 : ℤ)) (u := fun _ : PUnit => (0 : ℤ))
    (Equiv.prodPUnit PUnit) sqId_shifts

theorem reindex_conj {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    {t : ι → ℤ} {u : κ → ℤ} {t' : ι' → ℤ} {u' : κ' → ℤ} (e : ι ≃ κ) (h : ∀ i, t i = u (e i))
    (e' : ι' ≃ κ') (h' : ∀ i, t' i = u' (e' i)) (d : κ → κ' → ℤ)
    (hd : ∀ j l, d j l ≠ 0 → u j = u' l) :
    (reindex e h).hom ≫ scMat u u' d ≫ (reindex e' h').inv =
      scMat t t' fun i l => d (e i) (e' l) := by
  rw [comp_reindex_inv e' h' d hd, reindex_hom_comp e h]

theorem sq_whiskerLeft {A B C : CategorifiedSl ℤ 0} (M : A ⟶ B) {N N' : B ⟶ C} (ψ : N ⟶ N') :
    sqMap (M ◁ ψ) = (sqComp M N).hom ≫ sqObj M ◁ sqMap ψ ≫ (sqComp M N').inv := by
  rw [sqMap, sqMap, scMat_whiskerLeft _ (sq_ne ψ)]
  refine Eq.trans ?_ (reindex_conj (t := sqShifts (M ≫ N))
    (u := tAdd (sqShifts M) (sqShifts N)) (t' := sqShifts (M ≫ N'))
    (u' := tAdd (sqShifts M) (sqShifts N')) (Equiv.prodProdProdComm M.ι N.ι M.ι N.ι) (fun _ => rfl)
    (Equiv.prodProdProdComm M.ι N'.ι M.ι N'.ι) (fun _ => rfl)
    (fun p q => (δ p.1 q.1) * (sMat ψ p.2.1 q.2.1 * sMat ψ p.2.2 q.2.2))
    fun j l hjl => left_ne _ (sq_ne ψ) j l hjl).symm
  refine scMat_congr fun p q _ => ?_
  show sMat (M ◁ ψ) p.1 q.1 * sMat (M ◁ ψ) p.2 q.2 =
    δ (p.1.1, p.2.1) (q.1.1, q.2.1) * (sMat ψ p.1.2 q.1.2 * sMat ψ p.2.2 q.2.2)
  rw [sMat_whiskerLeft, sMat_whiskerLeft, δ_prod]
  ring

theorem sq_whiskerRight {A B C : CategorifiedSl ℤ 0} {M M' : A ⟶ B} (φ : M ⟶ M') (N : B ⟶ C) :
    sqMap (φ ▷ N) = (sqComp M N).hom ≫ sqMap φ ▷ sqObj N ≫ (sqComp M' N).inv := by
  rw [sqMap, sqMap, scMat_whiskerRight _ (sq_ne φ)]
  refine Eq.trans ?_ (reindex_conj (t := sqShifts (M ≫ N))
    (u := tAdd (sqShifts M) (sqShifts N)) (t' := sqShifts (M' ≫ N))
    (u' := tAdd (sqShifts M') (sqShifts N)) (Equiv.prodProdProdComm M.ι N.ι M.ι N.ι) (fun _ => rfl)
    (Equiv.prodProdProdComm M'.ι N.ι M'.ι N.ι) (fun _ => rfl)
    (fun p q => (sMat φ p.1.1 q.1.1 * sMat φ p.1.2 q.1.2) * (δ p.2 q.2))
    fun j l hjl => right_ne _ (sq_ne φ) j l hjl).symm
  refine scMat_congr fun p q _ => ?_
  show sMat (φ ▷ N) p.1 q.1 * sMat (φ ▷ N) p.2 q.2 =
    sMat φ p.1.1 q.1.1 * sMat φ p.2.1 q.2.1 * δ (p.1.2, p.2.2) (q.1.2, q.2.2)
  rw [sMat_whiskerRight, sMat_whiskerRight, δ_prod]
  ring

section Reindexing

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {t : ι → ℤ} {u : κ → ℤ} {v : μ → ℤ}

theorem reindex_trans (e : ι ≃ κ) (h : ∀ i, t i = u (e i)) (e' : κ ≃ μ)
    (h' : ∀ i, u i = v (e' i)) :
    (reindex e h).hom ≫ (reindex e' h').hom =
      (reindex (t := t) (u := v) (e.trans e') fun i => (h i).trans (h' _)).hom := by
  show (reindex e h).hom ≫ scMat u v (fun i j => δ (e' i) j) = _
  exact reindex_hom_comp e h _

theorem reindex_inv (e : ι ≃ κ) (h : ∀ i, t i = u (e i)) :
    (reindex e h).inv =
      (reindex (t := u) (u := t) e.symm fun j => by rw [h, e.apply_symm_apply]).hom := by
  refine scMat_congr fun j i _ => ?_
  rw [← δ_equiv e (e.symm j) i, e.apply_symm_apply, δ_symm]

theorem reindex_whiskerRight (e : ι ≃ κ) (h : ∀ i, t i = u (e i)) :
    (reindex e h).hom ▷ O μ v =
      (reindex (t := tAdd t v) (u := tAdd u v) (e.prodCongr (Equiv.refl μ))
        fun p => congrArg (· + v p.2) (h p.1)).hom := by
  show scMat t u (fun i j => δ (e i) j) ▷ O μ v = _
  rw [scMat_whiskerRight _ (delta_ne e h)]
  exact scMat_congr fun p q _ => (δ_prod ((e.prodCongr (Equiv.refl μ)) p) q).symm

theorem reindex_whiskerLeft (e : ι ≃ κ) (h : ∀ i, t i = u (e i)) :
    O μ v ◁ (reindex e h).hom =
      (reindex (t := tAdd v t) (u := tAdd v u) ((Equiv.refl μ).prodCongr e)
        fun p => congrArg (v p.1 + ·) (h p.2)).hom := by
  show O μ v ◁ scMat t u (fun i j => δ (e i) j) = _
  rw [scMat_whiskerLeft _ (delta_ne e h)]
  exact scMat_congr fun p q _ => (δ_prod (((Equiv.refl μ).prodCongr e) p) q).symm

theorem associator_eq_reindex :
    (α_ (O ι t) (O κ u) (O μ v)).hom = (reindex (t := tAdd (tAdd t u) v)
      (u := tAdd t (tAdd u v)) (Equiv.prodAssoc ι κ μ) fun _ => add_assoc _ _ _).hom := by
  rw [scMat_associator]
  refine scMat_congr fun p q _ => ?_
  rw [δ_prod ((Equiv.prodAssoc ι κ μ) p) q, δ_prod ((Equiv.prodAssoc ι κ μ) p).2 q.2, ← mul_assoc]
  rfl

theorem leftUnitor_eq_reindex :
    (λ_ (O ι t)).hom = (reindex (t := tAdd (fun _ : PUnit => 0) t) (u := t)
      (Equiv.punitProd ι) fun _ => zero_add _).hom :=
  scMat_leftUnitor

theorem rightUnitor_eq_reindex :
    (ρ_ (O ι t)).hom = (reindex (t := tAdd t (fun _ : PUnit => 0)) (u := t)
      (Equiv.prodPUnit ι) fun _ => add_zero _).hom :=
  scMat_rightUnitor

end Reindexing

theorem reindex_trans₅ {α₀ α₁ α₂ α₃ α₄ α₅ : Type} [Fintype α₀] [Fintype α₁] [Fintype α₂]
    [Fintype α₃] [Fintype α₄] [Fintype α₅] {s₀ : α₀ → ℤ} {s₁ : α₁ → ℤ} {s₂ : α₂ → ℤ} {s₃ : α₃ → ℤ}
    {s₄ : α₄ → ℤ} {s₅ : α₅ → ℤ} (e₁ : α₀ ≃ α₁) (h₁ : ∀ i, s₀ i = s₁ (e₁ i)) (e₂ : α₁ ≃ α₂)
    (h₂ : ∀ i, s₁ i = s₂ (e₂ i)) (e₃ : α₂ ≃ α₃) (h₃ : ∀ i, s₂ i = s₃ (e₃ i)) (e₄ : α₃ ≃ α₄)
    (h₄ : ∀ i, s₃ i = s₄ (e₄ i)) (e₅ : α₄ ≃ α₅) (h₅ : ∀ i, s₄ i = s₅ (e₅ i)) :
    (reindex e₁ h₁).hom ≫ (reindex e₂ h₂).hom ≫ (reindex e₃ h₃).hom ≫ (reindex e₄ h₄).hom ≫
      (reindex e₅ h₅).hom = scMat s₀ s₅ fun p q => δ (e₅ (e₄ (e₃ (e₂ (e₁ p))))) q := by
  rw [reindex_trans e₄ h₄ e₅ h₅, reindex_trans, reindex_trans, reindex_trans]
  rfl

theorem reindex_trans₃ {α₀ α₁ α₂ α₃ : Type} [Fintype α₀] [Fintype α₁] [Fintype α₂]
    [Fintype α₃] {s₀ : α₀ → ℤ} {s₁ : α₁ → ℤ} {s₂ : α₂ → ℤ} {s₃ : α₃ → ℤ}
    (e₁ : α₀ ≃ α₁) (h₁ : ∀ i, s₀ i = s₁ (e₁ i)) (e₂ : α₁ ≃ α₂) (h₂ : ∀ i, s₁ i = s₂ (e₂ i))
    (e₃ : α₂ ≃ α₃) (h₃ : ∀ i, s₂ i = s₃ (e₃ i)) :
    (reindex e₁ h₁).hom ≫ (reindex e₂ h₂).hom ≫ (reindex e₃ h₃).hom =
      scMat s₀ s₃ fun p q => δ (e₃ (e₂ (e₁ p))) q := by
  rw [reindex_trans e₂ h₂ e₃ h₃, reindex_trans]
  rfl

section Coherence

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (t : ι → ℤ) (u : κ → ℤ) (v : μ → ℤ)

/-- The shifts of a square. -/
abbrev sqT {ι : Type} (t : ι → ℤ) : ι × ι → ℤ := fun p => t p.1

omit [Fintype ι] [Fintype κ] in
theorem cmp_shifts (p : (ι × κ) × (ι × κ)) :
    sqT (tAdd t u) p = tAdd (sqT t) (sqT u) (Equiv.prodProdProdComm ι κ ι κ p) := rfl

/-- The comparison of squares on indices. -/
abbrev cmp :
    O ((ι × κ) × (ι × κ)) (sqT (tAdd t u)) ≅ O ((ι × ι) × (κ × κ)) (tAdd (sqT t) (sqT u)) :=
  reindex (t := sqT (tAdd t u)) (u := tAdd (sqT t) (sqT u))
    (Equiv.prodProdProdComm ι κ ι κ) (cmp_shifts t u)

theorem coherence_associator :
    (cmp (tAdd t u) v).hom ≫ (cmp t u).hom ▷ O (μ × μ) (sqT v) ≫
      (α_ (O (ι × ι) (sqT t)) (O (κ × κ) (sqT u)) (O (μ × μ) (sqT v))).hom ≫
        O (ι × ι) (sqT t) ◁ (cmp u v).inv ≫ (cmp t (tAdd u v)).inv =
      scMat (sqT (tAdd (tAdd t u) v)) (sqT (tAdd t (tAdd u v))) fun p q =>
        δ (((p.1.1.1, (p.1.1.2, p.1.2)), (p.2.1.1, (p.2.1.2, p.2.2))) :
          (ι × (κ × μ)) × (ι × (κ × μ))) q := by
  rw [associator_eq_reindex]
  unfold cmp
  erw [reindex_inv, reindex_inv, reindex_whiskerRight, reindex_whiskerLeft]
  exact reindex_trans₅ _ _ _ _ _ _ _ _ _ _

theorem coherence_leftUnitor :
    (cmp (fun _ : PUnit => (0 : ℤ)) t).hom ≫ sqId.hom ▷ O (ι × ι) (sqT t) ≫
      (λ_ (O (ι × ι) (sqT t))).hom =
      scMat (sqT (tAdd (fun _ : PUnit => (0 : ℤ)) t)) (sqT t) fun p q =>
        δ ((p.1.2, p.2.2) : ι × ι) q := by
  rw [leftUnitor_eq_reindex]
  unfold cmp sqId
  erw [reindex_whiskerRight]
  exact reindex_trans₃ _ _ _ _ _ _

theorem coherence_rightUnitor :
    (cmp t (fun _ : PUnit => (0 : ℤ))).hom ≫ O (ι × ι) (sqT t) ◁ sqId.hom ≫
      (ρ_ (O (ι × ι) (sqT t))).hom =
      scMat (sqT (tAdd t (fun _ : PUnit => (0 : ℤ)))) (sqT t) fun p q =>
        δ ((p.1.1, p.2.1) : ι × ι) q := by
  rw [rightUnitor_eq_reindex]
  unfold cmp sqId
  erw [reindex_whiskerLeft]
  exact reindex_trans₃ _ _ _ _ _ _

end Coherence

theorem sq_associator {A B C D : CategorifiedSl ℤ 0} (M : A ⟶ B) (N : B ⟶ C) (K : C ⟶ D) :
    sqMap (α_ M N K).hom = (sqComp (M ≫ N) K).hom ≫ (sqComp M N).hom ▷ sqObj K ≫
      (α_ (sqObj M) (sqObj N) (sqObj K)).hom ≫ sqObj M ◁ (sqComp N K).inv ≫
        (sqComp M (N ≫ K)).inv := by
  refine Eq.trans ?_ (coherence_associator (shifts M) (shifts N) (shifts K)).symm
  refine scMat_congr fun p q _ => ?_
  rw [sMat_associator, sMat_associator, δ_prod, δ_prod, δ_prod (_, _, _) q.2, δ_prod (_, _) q.1.2,
    δ_prod (_, _) q.2.2]
  ring

theorem sq_leftUnitor {A B : CategorifiedSl ℤ 0} (M : A ⟶ B) :
    sqMap (λ_ M).hom = (sqComp (𝟙 A) M).hom ≫ sqId.hom ▷ sqObj M ≫ (λ_ (sqObj M)).hom := by
  refine Eq.trans ?_ (coherence_leftUnitor (shifts M)).symm
  refine scMat_congr fun p q _ => ?_
  rw [sMat_leftUnitor, sMat_leftUnitor, δ_prod]

theorem sq_rightUnitor {A B : CategorifiedSl ℤ 0} (M : A ⟶ B) :
    sqMap (ρ_ M).hom = (sqComp M (𝟙 B)).hom ≫ sqObj M ◁ sqId.hom ≫ (ρ_ (sqObj M)).hom := by
  refine Eq.trans ?_ (coherence_rightUnitor (shifts M)).symm
  refine scMat_congr fun p q _ => ?_
  rw [sMat_rightUnitor, sMat_rightUnitor, δ_prod]

/-- The 2-functor `V ↦ V ⊗ V`, the second factor without its grading: it is not additive. -/
def squarePre : Pseudofunctor (CategorifiedSl ℤ 0) (Foam 0) where
  obj _ := pt
  map M := sqObj M
  map₂ φ := sqMap φ
  map₂_id M := by
    rw [sqMap, ← scMat_id]
    refine scMat_congr fun p q _ => ?_
    rw [sMat_id, sMat_id, δ_prod]
  map₂_comp φ ψ := by
    rw [sqMap, sqMap, sqMap, scMat_comp _ _ (sq_ne φ)]
    refine scMat_congr fun p q _ => ?_
    rw [sMat_comp, sMat_comp, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  mapId _ := sqId
  mapComp M N := sqComp M N
  map₂_whisker_left M _ _ ψ := sq_whiskerLeft M ψ
  map₂_whisker_right φ N := sq_whiskerRight φ N
  map₂_associator M N K := sq_associator M N K
  map₂_left_unitor M := sq_leftUnitor M
  map₂_right_unitor M := sq_rightUnitor M

theorem sqMap_two_smul {A B : CategorifiedSl ℤ 0} {M M' : A ⟶ B} (φ : M ⟶ M') :
    sqMap ((2 : ℤ) • φ) = (4 : ℤ) • sqMap φ := by
  funext p q
  refine Subtype.ext ?_
  have e : ∀ i j, sMat ((2 : ℤ) • φ) i j = 2 * sMat φ i j := fun i j =>
    (map_zsmul (scalarHom _ _) 2 (φ i j).1).trans (smul_eq_mul _ _)
  show (sc (sMat ((2 : ℤ) • φ) p.1 q.1 * sMat ((2 : ℤ) • φ) p.2 q.2) _ _).1 =
    (4 : ℤ) • (sc (sMat φ p.1 q.1 * sMat φ p.2 q.2) _ _).1
  simp only [sc, e]
  split_ifs
  · rw [smul_smul]
    congr 1
    ring
  · rw [smul_zero]

/-- The counter-model. -/
def square [∀ a b : Foam 0, IsIdempotentComplete (a ⟶ b)] : Pseudofunctor (UdotSl ℤ 0) (Foam 0) :=
  idempotentLift squarePre

theorem two_zsmul_id_ne : (2 : ℤ) • 𝟙 (𝟙 pt) ≠ 0 := by
  intro h
  refine Colouring.smul_one_notMem_relationsZero (ℓ := (finZeroElim : Labels 0))
    (fun j => j.elim0) (fun c hc => bottom_of_mem_foamCells hc) (two_ne_zero (α := ℤ))
    (foamIdeal_le_zeroIdeal ?_)
  have hid : (2 : ℤ) • 𝟙 (Shifted.shift e₀ 0) = 0 :=
    (Mat_.embedding _).map_injective (by
      rw [Functor.map_zsmul, CategoryTheory.Functor.map_id, Functor.map_zero]
      exact h)
  exact (cell_eq_zero_iff (R := relations) (f := e₀) (g := e₀)
    (hm := Submodule.smul_mem _ (2 : ℤ) (one_mem_cells _ []))).1
      ((cell_smul (2 : ℤ) _).trans (congrArg Subtype.val hid))

theorem mapHom_smul {B D : Type*} [Bicategory B] [Bicategory D] [∀ a b : D, Preadditive (a ⟶ b)]
    {F : Pseudofunctor B D} {a b : B} {f g : a ⟶ b} {p : f ⟶ f} {q : g ⟶ g}
    (S : IdempotentImage F p) (T : IdempotentImage F q) {φ φ' : f ⟶ g} {k : ℤ}
    (h : F.map₂ φ' = k • F.map₂ φ) : S.mapHom T φ' = k • S.mapHom T φ := by
  simp [IdempotentImage.mapHom, h]

theorem lift_two_smul {B D : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Bicategory D]
    [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, IsIdempotentComplete (a ⟶ b)]
    (F : Pseudofunctor B D) {a b : LocalIdempotentCompletion B} {P Q : a ⟶ b} (φ φ' : P ⟶ Q)
    {k : ℤ} (h : F.map₂ φ'.f = k • F.map₂ φ.f) :
    (idempotentLift F).map₂ φ' = k • (idempotentLift F).map₂ φ :=
  mapHom_smul (IdempotentImage.ofKaroubi F P) (IdempotentImage.ofKaroubi F Q) h

theorem zsmul_f {a b : UdotSl ℤ 0} {P Q : a ⟶ b} (φ : P ⟶ Q) (n : ℤ) :
    (n • φ).f = n • φ.f :=
  map_zsmul (AddMonoidHom.mk' (fun x : P ⟶ Q => x.f) fun _ _ => rfl) n φ

theorem square_two_smul [∀ a b : Foam 0, IsIdempotentComplete (a ⟶ b)] {a b : UdotSl ℤ 0}
    {P Q : a ⟶ b} (φ : P ⟶ Q) : square.map₂ ((2 : ℤ) • φ) = (4 : ℤ) • square.map₂ φ := by
  unfold square
  refine lift_two_smul squarePre φ _ ?_
  rw [zsmul_f]
  exact sqMap_two_smul φ.f

theorem square_not_linear [∀ a b : Foam 0, IsIdempotentComplete (a ⟶ b)]
    (a : UdotSl ℤ 0) : square.map₂ ((2 : ℤ) • 𝟙 (𝟙 a)) ≠ (2 : ℤ) • square.map₂ (𝟙 (𝟙 a)) := by
  intro h
  rw [square_two_smul, square.map₂_id] at h
  have h₂ : (2 : ℤ) • 𝟙 (square.map (𝟙 a)) = 0 := by
    have e : ((2 : ℤ) + 2) • 𝟙 (square.map (𝟙 a)) = (2 : ℤ) • 𝟙 (square.map (𝟙 a)) := h
    rwa [add_smul, add_eq_right] at e
  refine two_zsmul_id_ne ?_
  have e := congrArg (fun η => (square.mapId a).inv ≫ η ≫ (square.mapId a).hom) h₂
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.id_comp, Iso.inv_hom_id,
    zero_comp, comp_zero] at e
  exact e

/-! ### Grading shifts -/

section Retracts

variable {E : Type*} [Category E] {X Y A B : E} {i : X ⟶ A} {j : A ⟶ X} {k : Y ⟶ B}
  {l : B ⟶ Y} (hij : i ≫ j = 𝟙 X) (hkl : k ≫ l = 𝟙 Y) {u : A ≅ B}

/-- Retracts of isomorphic objects with the same idempotent are isomorphic. -/
@[simps]
def retractIso (h : u.hom ≫ l ≫ k = j ≫ i ≫ u.hom) : X ≅ Y where
  hom := i ≫ u.hom ≫ l
  inv := k ≫ u.inv ≫ j
  hom_inv_id := by
    have : (i ≫ u.hom ≫ l) ≫ k ≫ u.inv ≫ j = i ≫ (u.hom ≫ l ≫ k) ≫ u.inv ≫ j := by simp
    rw [this, h]
    simp [hij]
  inv_hom_id := by
    have : (k ≫ u.inv ≫ j) ≫ i ≫ u.hom ≫ l = k ≫ u.inv ≫ (j ≫ i ≫ u.hom) ≫ l := by simp
    rw [this, ← h]
    simp [hkl]

/-- The isomorphisms of retracts are natural. -/
theorem retractIso_naturality {X' Y' A' B' : E} {i' : X' ⟶ A'} {j' : A' ⟶ X'} {k' : Y' ⟶ B'}
    {l' : B' ⟶ Y'} {u' : A' ≅ B'} (hij : i ≫ j = 𝟙 X) (hkl' : k' ≫ l' = 𝟙 Y')
    (h : u.hom ≫ l ≫ k = j ≫ i ≫ u.hom) (h' : u'.hom ≫ l' ≫ k' = j' ≫ i' ≫ u'.hom)
    {φ : A ⟶ A'} {ψ : B ⟶ B'} (hφ : φ ≫ u'.hom = u.hom ≫ ψ) :
    (i ≫ φ ≫ j') ≫ i' ≫ u'.hom ≫ l' = (i ≫ u.hom ≫ l) ≫ k ≫ ψ ≫ l' := by
  have e₁ : (i ≫ φ ≫ j') ≫ i' ≫ u'.hom ≫ l' = i ≫ φ ≫ (j' ≫ i' ≫ u'.hom) ≫ l' := by simp
  have e₂ : (i ≫ u.hom ≫ l) ≫ k ≫ ψ ≫ l' = i ≫ (u.hom ≫ l ≫ k) ≫ ψ ≫ l' := by simp
  rw [e₁, e₂, ← h', h]
  simp [hkl', reassoc_of% hij, reassoc_of% hφ]

end Retracts

open Idempotents in
/-- A functor that takes images of idempotents commutes with translations. -/
def imageShiftIso {C E : Type*} [Category C] [Category E] {G : C ⥤ E} {L : Karoubi C ⥤ E}
    (incl : ∀ P, L.obj P ⟶ G.obj P.X) (proj : ∀ P, G.obj P.X ⟶ L.obj P)
    (hip : ∀ P, incl P ≫ proj P = 𝟙 _) (hpi : ∀ P, proj P ≫ incl P = G.map P.p)
    (hL : ∀ {P Q} (φ : P ⟶ Q), L.map φ = incl P ≫ G.map φ.f ≫ proj Q)
    {S : C ⥤ C} {T : E ⥤ E} (e : S ⋙ G ≅ G ⋙ T) :
    (functorExtension₂ C C).obj S ⋙ L ≅ L ⋙ T :=
  let Z (P : Karoubi C) := ((functorExtension₂ C C).obj S).obj P
  have h (P : Karoubi C) : (e.app P.X).hom ≫ T.map (proj P) ≫ T.map (incl P) =
      proj (Z P) ≫ incl (Z P) ≫ (e.app P.X).hom := by
    rw [← T.map_comp, hpi]
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (e.app P.X).hom) (hpi (Z P))).trans
      (e.hom.naturality P.p))).symm
  have hT (P : Karoubi C) : T.map (incl P) ≫ T.map (proj P) = 𝟙 _ := by
    rw [← T.map_comp, hip, T.map_id]
  NatIso.ofComponents (fun P => retractIso (hip (Z P)) (hT P) (h P)) fun {P Q} φ => by
    refine Eq.trans ?_ ((retractIso_naturality (hip (Z P)) (hT Q) (h P) (h Q)
      (e.hom.naturality φ.f)).trans ?_)
    · exact congrArg (· ≫ _) (hL _)
    · refine congrArg (_ ≫ ·) ?_
      exact ((congrArg T.map (hL φ)).trans (by rw [T.map_comp, T.map_comp]; rfl)).symm

/-- An object of diagrams under the formal sums. -/
abbrev sumObj (A : Shifted (SlDiagrams ℤ 0)) : CategorifiedSl ℤ 0 := A

/-- An object of diagrams under the formal sums and idempotents. -/
abbrev udotObj (A : Shifted (SlDiagrams ℤ 0)) : UdotSl ℤ 0 := A

theorem translation_val {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
    {a b : Shifted B} (s : ℤ) {f g : a ⟶ b} (η : f ⟶ g) :
    (((Shifted.translation a b s).map η).1 : f.hom ⟶ g.hom) = η.1 :=
  rfl

theorem scMat_translation {ι κ : Type} [Fintype ι] [Fintype κ] {t : ι → ℤ} {u : κ → ℤ}
    (c : ι → κ → ℤ) (s : ℤ) :
    (Shifted.translation (FormalSums.as pt) (FormalSums.as pt) s).mapMat_.map (scMat t u c) =
      scMat (fun i => t i + s) (fun j => u j + s) c := by
  funext i j
  refine Subtype.ext ?_
  show (sc (c i j) (t i) (u j)).1 = (sc (c i j) (t i + s) (u j + s)).1
  simp only [sc, add_left_inj]

theorem sMat_translation {A B : Shifted (SlDiagrams ℤ 0)} {M M' : sumObj A ⟶ sumObj B} (s : ℤ)
    (φ : M ⟶ M') (i : M.ι) (j : M'.ι) :
    sMat (A := sumObj A) (B := sumObj B) ((Shifted.translation A B s).mapMat_.map φ) i j =
      sMat φ i j :=
  congrArg scalar (translation_val s (φ i j))

/-- A translation of the shifts changes no scalar. -/
theorem sqMap_translation {A B : Shifted (SlDiagrams ℤ 0)} {M M' : sumObj A ⟶ sumObj B} (s : ℤ)
    (φ : M ⟶ M') :
    sqMap (A := sumObj A) (B := sumObj B) ((Shifted.translation A B s).mapMat_.map φ) =
      (Shifted.translation (FormalSums.as pt) (FormalSums.as pt) s).mapMat_.map (sqMap φ) :=
  (scMat_congr fun p q _ => congrArg₂ (· * ·) (sMat_translation s φ p.1 q.1)
    (sMat_translation s φ p.2 q.2)).trans (scMat_translation _ s).symm

/-- The tensor square of formal sums commutes with the grading shifts. -/
def squarePreShiftIso (A B : Shifted (SlDiagrams ℤ 0)) (t : ℤ) :
    ((Shifted.translation A B t).mapMat_ : (sumObj A ⟶ sumObj B) ⥤ (sumObj A ⟶ sumObj B)) ⋙
        squarePre.mapFunctor (sumObj A) (sumObj B) ≅
      squarePre.mapFunctor (sumObj A) (sumObj B) ⋙
        (Shifted.translation (FormalSums.as pt) (FormalSums.as pt) t).mapMat_ :=
  NatIso.ofComponents (fun _ => Iso.refl (sqObj _)) fun φ =>
    (Category.comp_id _).trans ((sqMap_translation t φ).trans (Category.id_comp _).symm)

/-- The tensor square commutes with the grading shifts. -/
def squareShiftIso [∀ a b : Foam 0, IsIdempotentComplete (a ⟶ b)] (A B : Shifted (SlDiagrams ℤ 0))
    (t : ℤ) :
    ((Idempotents.functorExtension₂ _ _).obj (Shifted.translation A B t).mapMat_ :
        (udotObj A ⟶ udotObj B) ⥤ (udotObj A ⟶ udotObj B)) ⋙
          square.mapFunctor (udotObj A) (udotObj B) ≅
      square.mapFunctor (udotObj A) (udotObj B) ⋙
        (Shifted.translation (FormalSums.as pt) (FormalSums.as pt) t).mapMat_ :=
  let S (P : udotObj A ⟶ udotObj B) := IdempotentImage.ofKaroubi squarePre P
  imageShiftIso (fun P => (S P).incl) (fun P => (S P).proj) (fun P => (S P).incl_proj)
    (fun P => (S P).proj_incl) (fun _ => rfl) (squarePreShiftIso A B t)

/-! ### The values on words -/

/-- The same into the image of an identity 1-morphism. -/
theorem isoMap_unit {B D : Type*} [Bicategory B] [Bicategory D] {F : Pseudofunctor B D} {a : B}
    {f : a ⟶ a} {p : f ⟶ f} (S : IdempotentImage F p) (E : IdempotentImage F (𝟙 (𝟙 a)))
    (hp : F.map₂ p = 𝟙 (F.map f)) {Z : F.obj a ⟶ F.obj a} (L : F.map f ≅ Z) (φ : f ⟶ 𝟙 a) :
    (S.isoMap hp ≪≫ L).inv ≫ S.mapHom E φ ≫ E.unitIso.hom =
      L.inv ≫ F.map₂ φ ≫ (F.mapId a).hom := by
  simp [IdempotentImage.mapHom, IdempotentImage.unitIso, IdempotentImage.isoMap,
    reassoc_of% E.proj_incl, reassoc_of% S.proj_incl, hp]

/-- The same into the image of a composite. -/
theorem isoMap_comp {B D : Type*} [Bicategory B] [Bicategory D] {F : Pseudofunctor B D}
    {a b c : B} {e : a ⟶ c} {f : a ⟶ b} {g : b ⟶ c} {r : e ⟶ e} {p : f ⟶ f} {q : g ⟶ g}
    (R : IdempotentImage F r) (S : IdempotentImage F p) (T : IdempotentImage F q)
    (U : IdempotentImage F (hcomp₂ p q)) (hr : F.map₂ r = 𝟙 (F.map e))
    (hp : F.map₂ p = 𝟙 (F.map f)) (hq : F.map₂ q = 𝟙 (F.map g))
    {Z : F.obj a ⟶ F.obj c} {X : F.obj a ⟶ F.obj b} {Y : F.obj b ⟶ F.obj c}
    (L : F.map e ≅ Z) (Lf : F.map f ≅ X) (Lg : F.map g ≅ Y) (φ : e ⟶ f ≫ g) :
    (R.isoMap hr ≪≫ L).inv ≫ R.mapHom U φ ≫ (IdempotentImage.compIso S T U).hom ≫
        (S.isoMap hp ≪≫ Lf).hom ▷ T.obj ≫ X ◁ (T.isoMap hq ≪≫ Lg).hom =
      L.inv ≫ F.map₂ φ ≫ (F.mapComp f g).hom ≫ hcomp₂ Lf.hom Lg.hom := by
  have hU : F.map₂ (hcomp₂ p q) = 𝟙 (F.map (f ≫ g)) := by
    rw [map₂_hcomp₂, hp, hq, hcomp₂_id, Category.id_comp, Iso.hom_inv_id]
  show _ ≫ _ ≫ _ ≫ hcomp₂ (S.isoMap hp ≪≫ Lf).hom (T.isoMap hq ≪≫ Lg).hom = _
  simp only [IdempotentImage.mapHom, IdempotentImage.compIso, IdempotentImage.isoMap,
    Iso.trans_inv, Iso.trans_hom, Category.assoc, hcomp₂_comp_hcomp₂,
    reassoc_of% S.proj_incl, reassoc_of% T.proj_incl, reassoc_of% R.proj_incl,
    reassoc_of% U.proj_incl, hp, hq, hr, hU, Category.id_comp]

section Values

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] {t : ι → ℤ} {u : κ → ℤ} {v : μ → ℤ}

/-- The matrix all of whose entries are `1`. -/
abbrev allOnes (t : ι → ℤ) (u : κ → ℤ) : O ι t ⟶ O κ u := scMat t u fun _ _ => 1

theorem scMat_eq_allOnes [Subsingleton κ] (e : ι ≃ κ) :
    scMat t u (fun i j => δ (e i) j) = allOnes t u :=
  scMat_congr fun i j _ => by rw [Subsingleton.elim (e i) j, δ_self]

theorem allOnes_hom [Subsingleton κ] (e : ι ≃ κ) (h : ∀ i, t i = u (e i)) :
    (reindex e h).hom = allOnes t u :=
  scMat_eq_allOnes e

theorem allOnes_inv [Subsingleton κ] (e : ι ≃ κ) (h : ∀ i, t i = u (e i)) :
    (reindex e h).inv = allOnes u t :=
  scMat_congr fun j i _ => by rw [Subsingleton.elim (e i) j, δ_self]

theorem allOnes_hcomp {ι' κ' : Type} [Fintype ι'] [Fintype κ'] {t' : ι' → ℤ} {u' : κ' → ℤ}
    [Subsingleton κ] [Subsingleton κ'] (e : ι ≃ κ) (h : ∀ i, t i = u (e i)) (e' : ι' ≃ κ')
    (h' : ∀ i, t' i = u' (e' i)) :
    hcomp₂ (reindex e h).hom (reindex e' h').hom = allOnes (tAdd t t') (tAdd u u') := by
  show (reindex e h).hom ▷ _ ≫ _ ◁ (reindex e' h').hom = _
  rw [reindex_whiskerRight, reindex_whiskerLeft]
  exact (reindex_trans _ _ _ _).trans (allOnes_hom _ _)

theorem allOnes_comp [Unique κ] (a : ℤ) :
    allOnes (fun _ : ι => a) (fun _ : κ => a) ≫ allOnes (fun _ : κ => a) (fun _ : μ => a) =
      allOnes (fun _ : ι => a) fun _ : μ => a := by
  rw [scMat_comp _ _ fun _ _ _ => rfl]
  exact scMat_congr fun i l _ => by simp

instance : Unique (PUnit.{1} × PUnit.{1}) :=
  ⟨⟨(⟨⟩, ⟨⟩)⟩, fun _ => Subsingleton.elim _ _⟩

instance : Unique ((PUnit.{1} × PUnit.{1}) × (PUnit.{1} × PUnit.{1})) :=
  ⟨⟨((⟨⟩, ⟨⟩), (⟨⟩, ⟨⟩))⟩, fun _ => Subsingleton.elim _ _⟩

instance : Unique (PUnit.{1} × (PUnit.{1} × PUnit.{1})) :=
  ⟨⟨(⟨⟩, (⟨⟩, ⟨⟩))⟩, fun _ => Subsingleton.elim _ _⟩

end Values

theorem hcomp₂_eqToHom {a b c : Foam 0} {f f' : a ⟶ b} {g g' : b ⟶ c} (h : f = f') (h' : g = g') :
    hcomp₂ (eqToHom h) (eqToHom h') = eqToHom (congrArg₂ (· ≫ ·) h h') := by
  subst h h'
  simp

end

end FoamCat.Sl2.TensorSquare
