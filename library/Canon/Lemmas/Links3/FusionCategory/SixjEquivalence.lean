import Canon.Lemmas.FSymbol.Equivalence
import Canon.Published3.FusionCategory.MatrixCategory
import Canon.Lemmas.Links3.FusionCategory.SixjSymbols
import Canon.Lemmas.Links3.TensorCat.SixjBiproducts
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The two forms of the fusion category of a system of F-symbols

Over a field the fusion category of a system `T` of F-symbols has two forms: the category
`T.MatrixCat` of families of labels and matrices, and the category `T.sixjSymbols.Cat` of families
of vector spaces. They are equivalent as monoidal categories, since both have splitting bases with
the F-symbols of `T`. -/

universe v u

open CategoryTheory MonoidalCategory Limits TensorProduct

noncomputable section

namespace Published3.FSymbolSystem

open SixjSymbols

variable {k : Type v} [Field k] {S : Type u} [Fintype S] [DecidableEq S] (T : FSymbolSystem k S)

/-- The ground field at the label `a` and zero at the other labels. -/
def line (a : S) : T.sixjSymbols.Cat where
  space c := ULift.{u} (PLift (c = a)) → k

/-- The vector `1` at the label of a line. -/
def gen (a : S) : (T.line a).space a :=
  fun _ => 1

variable {T}

/-- The value of a vector of a line: its only coordinate at the label of the line, and zero at the
other labels. -/
def coord (a c : S) : (T.line a).space c →ₗ[k] k where
  toFun x := ∑ p : ULift.{u} (PLift (c = a)), x p
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' _ _ := (Finset.mul_sum ..).symm

theorem coord_self {a : S} (x : (T.line a).space a) : coord a a x = x ⟨⟨rfl⟩⟩ :=
  Fintype.sum_subsingleton _ (⟨⟨rfl⟩⟩ : ULift.{u} (PLift (a = a)))

theorem eq_smul_gen {a : S} (x : (T.line a).space a) : x = coord a a x • T.gen a := by
  rw [coord_self]
  exact funext fun _ => (mul_one _).symm

theorem coord_gen (a : S) : coord a a (T.gen a) = 1 :=
  coord_self _

theorem line_eq_zero {a c : S} (h : c ≠ a) (x : (T.line a).space c) : x = 0 :=
  funext fun h' => absurd h'.down.down h

/-- Morphisms out of a line agree if they agree on its vector `1`. -/
theorem line_hom_ext {a : S} {A : T.sixjSymbols.Cat} {f g : T.line a ⟶ A}
    (h : f a (T.gen a) = g a (T.gen a)) : f = g :=
  funext fun c => LinearMap.ext fun x => by
    by_cases hc : c = a
    · subst hc
      rw [eq_smul_gen x, map_smul, map_smul, h]
    · rw [line_eq_zero hc x, map_zero, map_zero]

/-- The morphism out of a line with a given value on its vector `1`. -/
def ofVec {a : S} {A : T.sixjSymbols.Cat} (x : A.space a) : T.line a ⟶ A :=
  fun c => if h : c = a then (coord a c).smulRight (h ▸ x) else 0

theorem ofVec_gen {a : S} {A : T.sixjSymbols.Cat} (x : A.space a) : ofVec x a (T.gen a) = x := by
  rw [ofVec, dif_pos rfl, LinearMap.smulRight_apply, coord_gen, one_smul]

/-- The morphism into a line given by a linear form. -/
def ofForm {a : S} {A : T.sixjSymbols.Cat} (φ : A.space a →ₗ[k] k) : A ⟶ T.line a :=
  fun _ => LinearMap.pi fun h => h.down.down ▸ φ

theorem ofForm_self {a : S} {A : T.sixjSymbols.Cat} (φ : A.space a →ₗ[k] k) (x : A.space a) :
    ofForm φ a x = φ x • T.gen a :=
  funext fun _ => (mul_one _).symm

/-! ### The basis vectors -/

/-- The only basis vector of an allowed splitting. -/
def splitting {a b c : S} (h : T.N a b c) : T.sixjSymbols.V a b c :=
  PLift.up h

theorem allowed {a b c : S} (ξ : T.sixjSymbols.V a b c) : T.N a b c :=
  PLift.down ξ

theorem eq_splitting {a b c : S} (ξ : T.sixjSymbols.V a b c) : ξ = splitting (allowed ξ) :=
  rfl

/-- The basis vector of the splitting space of `c` into `a` and `b`. -/
def lineV (a b c : S) : T.line c ⟶ T.line a ⊗ T.line b :=
  if h : T.N a b c then
    ofVec (split (A := T.line a) (B := T.line b) (splitting h) (T.gen a ⊗ₜ T.gen b))
  else 0

theorem lineV_gen {a b c : S} (h : T.N a b c) : (lineV a b c : T.line c ⟶ _) c (T.gen c) =
    split (A := T.line a) (B := T.line b) (splitting h) (T.gen a ⊗ₜ T.gen b) := by
  rw [lineV, dif_pos h]
  exact ofVec_gen _

/-- The dual basis vector. -/
def lineW (a b c : S) : T.line a ⊗ T.line b ⟶ T.line c :=
  fun _ => desc fun a' b' _ => LinearMap.pi fun _ =>
    TensorProduct.lift ((LinearMap.mul k k).compl₁₂ (coord a a') (coord b b'))

theorem lineW_split {a b c a' b' c' : S} (ξ : T.sixjSymbols.V a' b' c') (x : (T.line a).space a')
    (y : (T.line b).space b') :
    (lineW a b c : T.line a ⊗ T.line b ⟶ _) c' (split ξ (x ⊗ₜ y)) =
      fun _ => coord a a' x * coord b b' y :=
  desc_split _ ξ (x ⊗ₜ y)

/-- The basis vector followed by its dual is the identity. -/
theorem lineV_comp_lineW {a b c : S} (h : T.N a b c) :
    (lineV a b c : T.line c ⟶ _) ≫ lineW a b c = 𝟙 (T.line c) := by
  refine line_hom_ext ?_
  change lineW a b c c (lineV a b c c (T.gen c)) = T.gen c
  rw [lineV_gen h, lineW_split, coord_gen, coord_gen, one_mul]
  rfl

/-- The basis vectors decompose the product of two lines. -/
theorem sum_lineW_comp_lineV (a b : S) :
    ∑ c, (lineW a b c : T.line a ⊗ T.line b ⟶ _) ≫ lineV a b c = 𝟙 (T.line a ⊗ T.line b) := by
  refine funext fun c' => split_ext fun a' b' ξ x y => ?_
  rw [SixjSymbols.sum_apply, Finset.sum_eq_single c']
  · change lineV a b c' c' (lineW a b c' c' (split ξ (x ⊗ₜ y))) = split ξ (x ⊗ₜ y)
    rw [lineW_split]
    by_cases ha : a' = a
    · by_cases hb : b' = b
      · subst ha hb
        rw [show (fun _ => coord a' a' x * coord b' b' y : (T.line c').space c') =
          (coord a' a' x * coord b' b' y) • T.gen c' from funext fun _ => (mul_one _).symm,
          map_smul, lineV_gen (allowed ξ), ← eq_splitting]
        conv_rhs => rw [eq_smul_gen x, eq_smul_gen y, TensorProduct.smul_tmul_smul, map_smul]
      · rw [line_eq_zero hb y, map_zero, mul_zero, TensorProduct.tmul_zero, map_zero]
        exact map_zero _
    · rw [line_eq_zero ha x, map_zero, zero_mul, TensorProduct.zero_tmul, map_zero]
      exact map_zero _
  · intro c _ hc
    change lineV a b c c' (lineW a b c c' (split ξ (x ⊗ₜ y))) = 0
    rw [line_eq_zero (Ne.symm hc) (lineW a b c c' _), map_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

variable (T) in
/-- The lines and their basis vectors realise the fusion rules. -/
def lineRealization : FSymbol.Realization k T.sixjSymbols.Cat T.N where
  X := T.line
  v := lineV
  w := lineW
  coeff a f := coord a a (f a (T.gen a))
  v_eq_zero _ _ _ h := dif_neg h
  w_eq_zero a b c h := by
    refine funext fun c' => split_ext fun a' b' ξ x y => (lineW_split ξ x y).trans ?_
    refine funext fun h' => ?_
    obtain ⟨⟨rfl⟩⟩ := h'
    by_cases ha : a' = a
    · by_cases hb : b' = b
      · subst ha hb
        exact absurd (allowed ξ) h
      · rw [line_eq_zero hb y, map_zero, mul_zero]
        rfl
    · rw [line_eq_zero ha x, map_zero, zero_mul]
      rfl
  v_w _ _ _ := lineV_comp_lineW
  sum_w_v := sum_lineW_comp_lineV
  hom_eq_zero a b h f := line_hom_ext (line_eq_zero h _)
  eq_coeff_smul a f := line_hom_ext (eq_smul_gen _)
  coeff_smul_id a r := by
    change coord a a (r • T.gen a) = r
    rw [map_smul, coord_gen, smul_eq_mul, mul_one]

/-- The value of the dual basis vector on a product of vectors `1`. -/
theorem coord_lineW (a b c c' : S) (ξ : T.sixjSymbols.V a b c') :
    coord c c' ((lineW a b c : T.line a ⊗ T.line b ⟶ _) c'
      (split ξ (T.gen a ⊗ₜ T.gen b))) = if c' = c then 1 else 0 := by
  rw [lineW_split, coord_gen, coord_gen, one_mul]
  split_ifs with h
  · subst h
    exact coord_self _
  · rw [line_eq_zero h (fun _ => 1), map_zero]

theorem id_gen (a : S) : (𝟙 (T.line a) : T.line a ⟶ T.line a) a (T.gen a) = T.gen a :=
  rfl

/-- The F-symbols of the lines and their basis vectors are those of the system. -/
theorem lineRealization_fSymbol : T.lineRealization.fSymbol = T.F := by
  funext a b c d e f
  by_cases h : T.N e c d ∧ T.N a b e
  · change coord d d (lineW a f d d (SixjSymbols.tensorHom (𝟙 (T.line a)) (lineW b c f) d
      (associatorHom (T.line a) (T.line b) (T.line c) d
        (SixjSymbols.tensorHom (lineV a b e) (𝟙 (T.line c)) d (lineV e c d d (T.gen d)))))) = _
    rw [lineV_gen h.1, tensorHom_split, lineV_gen h.2, id_gen,
      associatorHom_split, map_sum, map_sum, map_sum]
    have key : ∀ r : Σ f, T.sixjSymbols.V a f d × T.sixjSymbols.V b c f,
        coord d d (lineW a f d d (SixjSymbols.tensorHom (𝟙 (T.line a)) (lineW b c f) d
          (T.sixjSymbols.F a b c d ⟨e, splitting h.2, splitting h.1⟩ r •
            split r.2.1 (T.gen a ⊗ₜ split r.2.2 (T.gen b ⊗ₜ T.gen c))))) =
          if r.1 = f then T.F a b c d e f else 0 := by
      intro r
      rw [map_smul, map_smul, map_smul, tensorHom_split, id_gen, lineW_split,
        coord_gen, one_mul, coord_lineW]
      refine (congrArg (_ • ·) (coord_self _)).trans ?_
      split_ifs with hf
      · subst hf
        exact mul_one _
      · exact mul_zero _
    rw [Finset.sum_congr rfl fun r _ => key r]
    by_cases h' : T.N a f d ∧ T.N b c f
    · rw [Finset.sum_eq_single ⟨f, splitting h'.1, splitting h'.2⟩, if_pos rfl]
      · rintro ⟨f', ξ, η⟩ _ hr
        refine if_neg fun hf => hr ?_
        subst hf
        rfl
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · by_contra hne
        have hs := T.F_support a b c d e f (Ne.symm hne)
        exact h' ⟨hs.2.2.2, hs.2.2.1⟩
      · rintro ⟨f', ξ, η⟩ _
        refine if_neg fun hf => h' ?_
        subst hf
        exact ⟨allowed ξ, allowed η⟩
  · have h0 : T.F a b c d e f = 0 := by
      by_contra hne
      have hs := T.F_support a b c d e f hne
      exact h ⟨hs.2.1, hs.1⟩
    rw [h0]
    exact T.lineRealization.fSymbol_supported.eq_zero fun hs => h ⟨hs.2.1, hs.1⟩

/-- The basis vectors of the products with the vacuum are the unit isomorphisms. -/
theorem lineRealization_isUnital :
    T.lineRealization.IsUnital T.vacuum
      (Iso.refl (T.line T.vacuum) : 𝟙_ T.sixjSymbols.Cat ≅ _) where
  fusion_left := T.vacuum_left
  fusion_right := T.vacuum_right
  v_left a := by
    refine line_hom_ext ((lineV_gen ((T.vacuum_left a a).2 rfl)).trans ?_)
    exact (tensorHom_split (𝟙 (T.line T.vacuum)) (𝟙 (T.line a))
      (splitting ((T.vacuum_left a a).2 rfl)) (T.gen T.vacuum) (T.gen a)).symm
  v_right a := by
    refine line_hom_ext ((lineV_gen ((T.vacuum_right a a).2 rfl)).trans ?_)
    exact (tensorHom_split (𝟙 (T.line a)) (𝟙 (T.line T.vacuum))
      (splitting ((T.vacuum_right a a).2 rfl)) (T.gen a) (T.gen T.vacuum)).symm

/-- A vector followed by a linear form is the value of the form at the vector. -/
theorem ofVec_comp_ofForm {a : S} {A : T.sixjSymbols.Cat} (x : A.space a) (φ : A.space a →ₗ[k] k) :
    ofVec x ≫ ofForm φ = φ x • 𝟙 (T.line a) := by
  refine line_hom_ext ?_
  change ofForm φ a (ofVec x a (T.gen a)) = φ x • T.gen a
  rw [ofVec_gen, ofForm_self]

/-- A linear form followed by a vector, at the label of the two. -/
theorem ofForm_comp_ofVec_self {a : S} {A B : T.sixjSymbols.Cat} (φ : A.space a →ₗ[k] k)
    (y : B.space a) (x : A.space a) : (ofForm φ ≫ ofVec y) a x = φ x • y := by
  change ofVec y a (ofForm φ a x) = φ x • y
  rw [ofForm_self, map_smul, ofVec_gen]

/-- A linear form followed by a vector is zero at the other labels. -/
theorem ofForm_comp_ofVec_of_ne {a c : S} (h : c ≠ a) {A B : T.sixjSymbols.Cat}
    (φ : A.space a →ₗ[k] k) (y : B.space a) (x : A.space c) : (ofForm φ ≫ ofVec y) c x = 0 := by
  change ofVec y c (ofForm φ c x) = 0
  rw [line_eq_zero h (ofForm φ c x), map_zero]

/-- Every object is a finite direct sum of lines. -/
theorem lineRealization_generates : T.lineRealization.Generates := by
  intro A
  let b : ∀ a, Module.Basis (Fin (Module.finrank k (A.space a))) k (A.space a) :=
    fun a => Module.finBasis k (A.space a)
  let e := Fintype.equivFin (Σ a, Fin (Module.finrank k (A.space a)))
  have h : ∀ p q : Σ a, Fin (Module.finrank k (A.space a)), p ≠ q →
      ofVec (b p.1 p.2) ≫ ofForm ((b q.1).coord q.2) = 0 := by
    rintro ⟨a, i⟩ ⟨a', j⟩ hpq
    by_cases ha : a = a'
    · subst ha
      have hij : i ≠ j := fun h => hpq (by rw [h])
      rw [ofVec_comp_ofForm, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (Ne.symm hij), zero_smul]
    · exact T.lineRealization.hom_eq_zero a a' ha _
  have h' : ∀ p : Σ a, Fin (Module.finrank k (A.space a)),
      ofVec (b p.1 p.2) ≫ ofForm ((b p.1).coord p.2) = 𝟙 (T.line p.1) := fun p => by
    rw [ofVec_comp_ofForm, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      one_smul]
  refine ⟨_, fun i => (e.symm i).1, fun i => ofVec (b _ (e.symm i).2),
    fun i => ofForm ((b _).coord (e.symm i).2), fun i => h' _,
    fun i j hij => h _ _ fun hp => hij (e.symm.injective hp), ?_⟩
  · refine (Equiv.sum_comp e.symm fun p : Σ a, Fin (Module.finrank k (A.space a)) =>
      ofForm ((b p.1).coord p.2) ≫ ofVec (b p.1 p.2)).trans ?_
    refine funext fun c => LinearMap.ext fun x => ?_
    rw [SixjSymbols.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single c]
    · exact (Finset.sum_congr rfl fun i _ => ofForm_comp_ofVec_self _ _ x).trans ((b c).sum_repr x)
    · exact fun a _ ha => Finset.sum_eq_zero fun i _ => ofForm_comp_ofVec_of_ne (Ne.symm ha) _ _ x
    · exact fun h => absurd (Finset.mem_univ _) h

variable (T) in
/-- The two forms of the fusion category of a system of F-symbols are equivalent: a linear monoidal
equivalence carries the family with the only member `a` to the ground field at the label `a`. -/
theorem exists_matrixCat_equivalence :
    ∃ (G : T.MatrixCat ⥤ T.sixjSymbols.Cat) (_ : G.Monoidal) (_ : G.Additive),
      G.Linear k ∧ G.IsEquivalence ∧
        ∀ a, Nonempty (G.obj (FusionMat.unitObj (k := k) a) ≅ T.line a) :=
  FSymbol.exists_monoidal_equivalence (C := T.MatrixCat) (FusionMat.realization T.coherent)
    T.lineRealization
    ((FusionMat.realization_fSymbol T.coherent).trans lineRealization_fSymbol.symm)
    (FusionMat.realization_isUnital T.coherent) lineRealization_isUnital
    (FusionMat.realization_generates T.coherent) lineRealization_generates

end Published3.FSymbolSystem
