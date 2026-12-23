/-
A family of cycles of degree zero whose square is not null.
-/
import Canon.Lemmas.DerivedGeometry.AnimatedDG.RelativeClassTwo
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ChainFiller

/-!
# A family of cycles of degree zero whose square is not null

Two cycles `e₁, e₂` of degree one of a commutative dg algebra give a family of cycles of degree
zero over the classifying space of `k × k`. Its value on a simplex is `e₁ ⊗ A + e₂ ⊗ B`, for `A`
and `B` the closed one-forms of the two coordinates of the simplex. On a torus in that space the
square of the family is a multiple of `e₁ e₂` times the class of the triangle, so the squared
family is not null unless that product is exact.

## Main results

* `NonClassicalClause.classOf_torusFamily_scaledSquare_ne`: the square is not null.
-/

universe u

open CategoryTheory Simplicial Opposite DerivedGeometry
open DerivedGeometry.PolynomialForm (vertexCoordinate coordinateMap)

noncomputable section

namespace LanglandsStatement.LocalSystemsP1.NonClassicalClause

section cocycles

variable (M : Type u) [AddCommGroup M]

/-- The simplicial set of additive functions on the pairs of vertices of a simplex. -/
def cocycleSpace : SSet.{u} where
  obj d := {f : Fin (d.unop.len + 1) → Fin (d.unop.len + 1) → M //
    ∀ i j l, f i l = f i j + f j l}
  map θ := ↾fun f => ⟨fun i j => f.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j),
    fun _ _ _ => f.2 _ _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {M}

/-- The simplex with given values at the vertices. -/
def ofVertices {n : ℕ} (P : Fin (n + 1) → M) : (cocycleSpace M) _⦋n⦌ :=
  ⟨fun i j => P j - P i, fun _ _ _ => (sub_add_sub_cancel' _ _ _).symm⟩

/-- A face of a triangle. -/
theorem δ_ofVertices (j : Fin 3) (P : Fin 3 → M) :
    (cocycleSpace M).map (SimplexCategory.δ j).op (ofVertices (n := 2) P) =
      ofVertices (n := 1) ![0, P (j.succAbove 1) - P (j.succAbove 0)] := by
  refine Subtype.ext (funext fun i => funext fun l => ?_)
  show P (j.succAbove l) - P (j.succAbove i) = _
  fin_cases i <;> fin_cases l <;> simp [ofVertices]

/-- The vertices of the triangle with two given sides. -/
def sides (p q : M) : Fin 3 → M :=
  ![0, p, p + q]

/-- The signs of the triangles of the torus. -/
def torusSign : Fin 6 → ℤ :=
  ![1, -1, -1, 1, 1, -1]

/-- The triangles of the torus spanned by two elements, with the degenerate ones that make the
boundary vanish. -/
def torusTriangle (a b : M) : Fin 6 → (cocycleSpace M) _⦋2⦌ :=
  ![ofVertices (sides a b), ofVertices (sides b a), ofVertices (sides 0 b),
    ofVertices (sides 0 a), ofVertices (sides b 0), ofVertices (sides a 0)]

/-- The torus has no boundary. -/
theorem sum_torusSign_δ (a b : M) (j : Fin 3) (A : Type u) [AddCommGroup A]
    (F : (cocycleSpace M) _⦋1⦌ → A) :
    ∑ i, torusSign i • F ((cocycleSpace M).map (SimplexCategory.δ j).op (torusTriangle a b i)) =
      0 := by
  simp only [torusTriangle, torusSign, Fin.sum_univ_six, Matrix.cons_val, δ_ofVertices, one_smul,
    neg_smul]
  fin_cases j <;> simp [sides, Fin.succAbove, add_comm]

end cocycles

variable {k : Type u} [CommRing k]

section forms

variable {m n : ℕ}

/-- The one-form with given values at the vertices. -/
def vertexForm (g : Fin (m + 1) → k) : PolynomialForm k m :=
  ∑ j, g j • PolynomialForm.d
    (algebraMap (MvPolynomial (Fin m) k) (PolynomialForm k m) (vertexCoordinate j))

theorem d_vertexForm (g : Fin (m + 1) → k) : PolynomialForm.d (vertexForm g) = 0 := by
  simp [vertexForm, PolynomialForm.d_d]

theorem vertexForm_mem (g : Fin (m + 1) → k) :
    vertexForm g ∈ PolynomialForm.deg k m (-1) :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ <| by
    refine PolynomialForm.mem_deg_iff.2 (Or.inr ⟨1, by simp, ?_⟩)
    rw [PolynomialForm.d_algebraMap]
    show _ ∈ LinearMap.range (ExteriorAlgebra.ι (MvPolynomial (Fin m) k)
      (M := Fin m → MvPolynomial (Fin m) k)) ^ 1
    rw [pow_one]
    exact LinearMap.mem_range_self _ _

/-- A constant does not change the form. -/
theorem vertexForm_add_const (g : Fin (m + 1) → k) (c : k) :
    vertexForm (fun j => c + g j) = vertexForm g := by
  simp only [vertexForm, add_smul, Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum,
    PolynomialForm.sum_vertexCoordinate, PolynomialForm.d_algebraMap, PolynomialForm.gradient_one]
  simp

/-- The form of the values pulls back to the form of the values composed with the map. -/
theorem pullback_vertexForm (θ : Fin (n + 1) → Fin (m + 1)) (g : Fin (m + 1) → k) :
    PolynomialForm.pullback θ (vertexForm g) = vertexForm (g ∘ θ) := by
  simp only [vertexForm, map_sum, map_smul, PolynomialForm.pullback_d,
    PolynomialForm.pullback_algebraMap, PolynomialForm.coordinateMap_vertexCoordinate,
    Finset.smul_sum, Function.comp_apply]
  rw [← Finset.sum_fiberwise Finset.univ θ fun i => g (θ i) • PolynomialForm.d
    (algebraMap (MvPolynomial (Fin n) k) (PolynomialForm k n) (vertexCoordinate i))]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.1 hi).2]

/-- The form of the values at the vertices of the triangle. -/
theorem vertexForm_two (g : Fin 3 → k) (hg : g 0 = 0) :
    vertexForm g = g 1 • PolynomialForm.dt (0 : Fin 2) + g 2 • PolynomialForm.dt (1 : Fin 2) := by
  rw [vertexForm, Fin.sum_univ_three, hg, zero_smul, zero_add, PolynomialForm.dt_eq_d,
    PolynomialForm.dt_eq_d]
  rfl

/-- The product of the forms of two families of values on the triangle. -/
theorem vertexForm_two_mul (g h : Fin 3 → k) (hg : g 0 = 0) (hh : h 0 = 0) :
    vertexForm g * vertexForm h = (g 1 * h 2 - g 2 * h 1) •
      (PolynomialForm.dt (0 : Fin 2) * PolynomialForm.dt (1 : Fin 2)) := by
  have hsw : (PolynomialForm.dt (1 : Fin 2) * PolynomialForm.dt (0 : Fin 2) : PolynomialForm k 2) =
      -(PolynomialForm.dt (0 : Fin 2) * PolynomialForm.dt (1 : Fin 2)) :=
    eq_neg_iff_add_eq_zero.2 (ExteriorAlgebra.ι_add_mul_swap _ _)
  have hsq : ∀ i : Fin 2, (PolynomialForm.dt i * PolynomialForm.dt i : PolynomialForm k 2) = 0 :=
    fun i => ExteriorAlgebra.ι_sq_zero _
  rw [vertexForm_two g hg, vertexForm_two h hh, add_mul, mul_add, mul_add]
  simp only [smul_mul_smul_comm, hsq, hsw, smul_zero, smul_neg, zero_add, add_zero, sub_smul]
  abel

end forms

variable {S : CommDGAlgCat.{u} k} {e₁ e₂ : S.obj.carrier} (he₁ : e₁ ∈ S.obj.deg 1)
  (hd₁ : S.obj.d e₁ = 0) (he₂ : e₂ ∈ S.obj.deg 1) (hd₂ : S.obj.d e₂ = 0)

/-- The pullback of a form with one coefficient. -/
theorem formsAlgMap_formTerm {a b : SimplexCategoryᵒᵖ} (θ : a ⟶ b) (c : S.obj.carrier)
    (w : PolynomialForm k a.unop.len) :
    (formsAlgMap S θ).toAlgHom (formTerm S a.unop.len c w) =
      formTerm S b.unop.len c (PolynomialForm.pullback θ.unop.toOrderHom w) :=
  CommDGAlgCat.tensorMapLinear_tm (𝟙 S) ((polynomialForms k).map θ) c w

theorem formTerm_closed_mem (e : S.obj.carrier) {m : ℕ} (he : e ∈ S.obj.deg 1)
    (g : Fin (m + 1) → k) :
    formTerm S m e (vertexForm g) ∈ (formsAlg S (op ⦋m⦌)).deg 0 := by
  simpa using formTerm_mem S he (vertexForm_mem g)

theorem d_formTerm_closed (e : S.obj.carrier) {m : ℕ} (hd : S.obj.d e = 0)
    (g : Fin (m + 1) → k) :
    (formsAlg S (op ⦋m⦌)).d (formTerm S m e (vertexForm g)) = 0 := by
  rw [d_formTerm, hd, d_vertexForm, formTerm_zero, add_zero, formTerm, TensorProduct.zero_tmul,
    map_zero]

/-- The family of cycles of two cycles of degree one. -/
def torusFamily : cocycleSpace (k × k) ⟶ cycleSpace S where
  app d := ↾fun f => mkCycle S (d := d)
    (formTerm S d.unop.len e₁ (vertexForm fun j => (f.1 0 j).1) +
      formTerm S d.unop.len e₂ (vertexForm fun j => (f.1 0 j).2))
    (add_mem (formTerm_closed_mem e₁ he₁ _) (formTerm_closed_mem e₂ he₂ _))
    ((map_add _ _ _).trans (by
      rw [d_formTerm_closed e₁ hd₁, d_formTerm_closed e₂ hd₂, add_zero]))
  naturality d e θ := by
    ext f
    refine cycle_ext S (Eq.symm ?_)
    refine (cycleVal_map S θ _).trans
      ((map_add (formsAlgMap S θ).toAlgHom _ _).trans (congrArg₂ (· + ·) ?_ ?_))
    · refine (formsAlgMap_formTerm θ _ _).trans (congrArg (formTerm S e.unop.len e₁) ?_)
      rw [pullback_vertexForm]
      refine (congrArg vertexForm (funext fun j => ?_)).trans
        (vertexForm_add_const _ (f.1 0 (θ.unop.toOrderHom 0)).1)
      exact congrArg Prod.fst (f.2 0 (θ.unop.toOrderHom 0) (θ.unop.toOrderHom j))
    · refine (formsAlgMap_formTerm θ _ _).trans (congrArg (formTerm S e.unop.len e₂) ?_)
      rw [pullback_vertexForm]
      refine (congrArg vertexForm (funext fun j => ?_)).trans
        (vertexForm_add_const _ (f.1 0 (θ.unop.toOrderHom 0)).2)
      exact congrArg Prod.snd (f.2 0 (θ.unop.toOrderHom 0) (θ.unop.toOrderHom j))

/-- A multiple of the square, on the cycles. -/
def scaledSquare (c : k) : cycleSpace S ⟶ cycleSpace S where
  app d := ↾fun (z : CommDGAlgCat.zeroCycles ((tensorForms S).obj d)) =>
    (show (cycleSpace S).obj d from c • (z * z))
  naturality d e θ := by
    ext z
    refine cycle_ext S (Eq.symm ?_)
    exact (map_smul (formsAlgMap S θ).toAlgHom c _).trans
      (congrArg (c • ·) (map_mul (formsAlgMap S θ).toAlgHom _ _))

/-- The value of a multiple of the square. -/
theorem cycleVal_scaledSquare (c : k) {d : SimplexCategoryᵒᵖ} (z : (cycleSpace S).obj d) :
    cycleVal S ((scaledSquare c).app d z) = c • (cycleVal S z * cycleVal S z) :=
  rfl

/-- The value of the family. -/
theorem cycleVal_torusFamily {m : ℕ} (f : (cocycleSpace (k × k)) _⦋m⦌) :
    cycleVal S ((torusFamily he₁ hd₁ he₂ hd₂).app _ f) =
      formTerm S m e₁ (vertexForm fun j => (f.1 0 j).1) +
        formTerm S m e₂ (vertexForm fun j => (f.1 0 j).2) :=
  rfl

include he₁ he₂ in
/-- The square of the value on a triangle. -/
theorem square_torus_value (g h : Fin 3 → k) (hg : g 0 = 0) (hh : h 0 = 0) :
    (formTerm S 2 e₁ (vertexForm g) + formTerm S 2 e₂ (vertexForm h)) *
        (formTerm S 2 e₁ (vertexForm g) + formTerm S 2 e₂ (vertexForm h)) =
      (g 1 * h 2 - g 2 * h 1) • formTerm S 2 ((-2 : k) • (e₁ * e₂))
        (PolynomialForm.dt (0 : Fin 2) * PolynomialForm.dt (1 : Fin 2)) := by
  have hmul : ∀ (a b : S.obj.carrier), b ∈ S.obj.deg 1 → ∀ (x y : Fin 3 → k),
      formTerm S 2 a (vertexForm x) * formTerm S 2 b (vertexForm y) =
        -formTerm S 2 (a * b) (vertexForm x * vertexForm y) := fun a b hb x y => by
    refine (CommDGAlgCat.tm_mul (A := S) (B := (polynomialForms k).obj (op ⦋2⦌)) a _
      (vertexForm_mem x) hb).trans ?_
    simp
    rfl
  have hswap : e₂ * e₁ = -(e₁ * e₂) := by
    simpa using S.property he₂ he₁
  have hsq : ∀ x : Fin 3 → k, x 0 = 0 → vertexForm x * vertexForm x = 0 := fun x hx => by
    rw [vertexForm_two_mul x x hx hx, mul_comm, sub_self, zero_smul]
  rw [add_mul, mul_add, mul_add, hmul e₁ e₁ he₁, hmul e₁ e₂ he₂, hmul e₂ e₁ he₁,
    hmul e₂ e₂ he₂, hsq g hg, hsq h hh, hswap, vertexForm_two_mul g h hg hh,
    vertexForm_two_mul h g hh hg]
  apply (formsCoefficients S 2).injective
  simp only [map_add, map_neg, map_smul, formsCoefficients_formTerm, formTerm_zero, map_zero,
    TensorProduct.tmul_smul, TensorProduct.neg_tmul, ← TensorProduct.smul_tmul']
  module

include he₁ hd₁ he₂ hd₂ in
/-- The squared family is not null, unless the multiple of the product is exact. -/
theorem classOf_torusFamily_scaledSquare_ne [Algebra ℚ k] {c : k}
    (hne : ∀ b : S.obj.carrier, S.obj.d b ≠ (-2 * c) • (e₁ * e₂)) :
    classOf _ (torusFamily he₁ hd₁ he₂ hd₂ ≫ scaledSquare c) ≠
      classOf _ (torusFamily he₁ hd₁ he₂ hd₂ ≫ scaledSquare 0) := by
  intro h
  obtain ⟨G, hG, hface⟩ := exists_filler_of_classOf_eq torusSign
    (torusTriangle ((1 : k), (0 : k)) (0, 1)) (sum_torusSign_δ _ _) h.symm
  have hcyc : S.obj.d ((-2 * c) • (e₁ * e₂)) = 0 := by
    rw [map_smul, S.obj.d_mul e₂ he₁, hd₁, hd₂]
    simp
  have hval : ∀ (r : k) (p q : k × k),
      cycleVal S ((torusFamily he₁ hd₁ he₂ hd₂ ≫ scaledSquare r).app _
          (ofVertices (sides p q))) =
        r • (p.1 * q.2 - q.1 * p.2) • formTerm S 2 ((-2 : k) • (e₁ * e₂))
          (PolynomialForm.dt (0 : Fin 2) * PolynomialForm.dt (1 : Fin 2)) := fun r p q => by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, cycleVal_scaledSquare,
      cycleVal_torusFamily, square_torus_value he₁ he₂ _ _ ?_ ?_]
    refine congrArg (r • ·) (congrArg (· • _) ?_)
    · simp [ofVertices, sides]
      ring
    · simp [ofVertices, sides]
    · simp [ofVertices, sides]
  obtain ⟨b, hb⟩ := exists_primitive_of_filler (n := 2) hcyc hG fun j => by
    refine (hface j).trans (if_congr Iff.rfl ?_ rfl)
    simp only [torusSign, torusTriangle, Fin.sum_univ_six, Matrix.cons_val, hval]
    apply (formsCoefficients S 2).injective
    simp only [map_add, map_sub, map_smul, map_zsmul, formsCoefficients_formTerm,
      Prod.fst_zero, Prod.snd_zero, PolynomialForm.relativeClass_two, TensorProduct.tmul_smul,
      ← TensorProduct.smul_tmul']
    module
  exact hne b hb

end LanglandsStatement.LocalSystemsP1.NonClassicalClause

end
