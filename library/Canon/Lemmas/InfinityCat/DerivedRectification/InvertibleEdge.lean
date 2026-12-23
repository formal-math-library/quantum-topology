import Canon.InfinityCat.DerivedCategory
import Canon.Lemmas.InfinityCat.DerivedCategory.FibrantReplacement
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Mathlib.Algebra.Homology.DerivedCategory.KInjective

/-!
# Invertible edges of the derived infinity-category

A quasi-isomorphism of fibrant complexes is a homotopy equivalence, and a homotopy is a triangle
of the differential graded nerve, so an edge of the derived infinity-category given by a
quasi-isomorphism is invertible.
-/

universe v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet CochainComplex.HomComplex

noncomputable section

namespace InfinityCat.DerivedRectification

open DGNerve EnrichedDGCategory

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Vertices of the nerve are determined by their objects. -/
theorem simplex_zero_ext {x y : Simplex ℤ (ChainComplex A ℤ) 0} (h : x.obj = y.obj) : x = y := by
  obtain ⟨xobj, xf, xself, xzero, xd, xs⟩ := x
  obtain ⟨yobj, yf, yself, yzero, yd, ys⟩ := y
  obtain rfl : xobj = yobj := h
  refine Simplex.ext_of_f rfl (heq_of_eq ?_)
  funext m i j c hc
  cases m with
  | zero =>
    obtain rfl : j = i := Subsingleton.elim (α := Fin 1) _ _
    exact (xself _ _ hc).trans (yself _ _ hc).symm
  | succ m =>
    have hn : ¬ IsStrictChain i j c := fun hs => hs.lt.ne (Subsingleton.elim (α := Fin 1) _ _)
    exact (xzero m i j c hc hn).trans (yzero m i j c hc hn).symm

/-- The only chain from `0` to `1` without interior entries. -/
theorem isChain_zero_one : IsChain (n := 1) 0 1 (Fin.elim0 : Fin 0 → Fin 2) :=
  ⟨by decide, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩

/-- An edge is determined by its ends and its value. -/
theorem simplex_one_ext {x y : Simplex ℤ (ChainComplex A ℤ) 1} (hobj : x.obj = y.obj)
    (h : HEq (x.f 0 0 1 Fin.elim0 isChain_zero_one) (y.f 0 0 1 Fin.elim0 isChain_zero_one)) :
    x = y := by
  obtain ⟨xobj, xf, xself, xzero, xd, xs⟩ := x
  obtain ⟨yobj, yf, yself, yzero, yd, ys⟩ := y
  obtain rfl : xobj = yobj := hobj
  refine Simplex.ext_of_f rfl (heq_of_eq ?_)
  funext m i j c hc
  cases m with
  | zero =>
    obtain rfl : c = Fin.elim0 := funext fun a => a.elim0
    rcases eq_or_lt_of_le hc.le with rfl | hlt
    · exact (xself i _ hc).trans (yself i _ hc).symm
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 :=
        (show ∀ i j : Fin 2, i < j → i = 0 ∧ j = 1 by decide) i j hlt
      exact eq_of_heq h
  | succ m =>
    have hn : ¬ IsStrictChain i j c := fun hs =>
      (show ∀ i x j : Fin 2, ¬ (i < x ∧ x < j) by decide) i (c 0) j ⟨hs.left_lt 0, hs.lt_right 0⟩
    exact (xzero m i j c hc hn).trans (yzero m i j c hc hn).symm

section Triangle

variable {a b d : ChainComplex A ℤ}

/-- The vertices of a triangle. -/
abbrev triangleObj (a b d : ChainComplex A ℤ) (i : Fin 3) : ChainComplex A ℤ :=
  match i with
  | 0 => a
  | 1 => b
  | 2 => d

/-- The values of a triangle on chains without interior entries. -/
def triangleZero (φ : reindexUp A a ⟶ reindexUp A b) (ψ : reindexUp A b ⟶ reindexUp A d)
    (χ : reindexUp A a ⟶ reindexUp A d) : ∀ i j : Fin 3,
      Cochain (reindexUp A (triangleObj a b d i)) (reindexUp A (triangleObj a b d j)) 0 :=
  fun i j => match i, j with
  | 0, 0 => Cochain.ofHom (𝟙 _)
  | 1, 1 => Cochain.ofHom (𝟙 _)
  | 2, 2 => Cochain.ofHom (𝟙 _)
  | 0, 1 => Cochain.ofHom φ
  | 1, 2 => Cochain.ofHom ψ
  | 0, 2 => Cochain.ofHom χ
  | 1, 0 => 0
  | 2, 0 => 0
  | 2, 1 => 0

/-- The values of a triangle on chains with one interior entry. -/
def triangleOne (z : Cochain (reindexUp A a) (reindexUp A d) (-1)) : ∀ (i : Fin 3) (_ : Fin 3)
    (j : Fin 3), Cochain (reindexUp A (triangleObj a b d i)) (reindexUp A (triangleObj a b d j)) (-1) :=
  fun i x j => match i, x, j with
  | 0, 1, 2 => z
  | _, _, _ => 0

/-- The values of a triangle. -/
def triangleValue (φ : reindexUp A a ⟶ reindexUp A b) (ψ : reindexUp A b ⟶ reindexUp A d)
    (χ : reindexUp A a ⟶ reindexUp A d) (z : Cochain (reindexUp A a) (reindexUp A d) (-1)) :
    ∀ (m : ℕ) (i j : Fin 3) (_ : Fin m → Fin 3),
      Cochain (reindexUp A (triangleObj a b d i)) (reindexUp A (triangleObj a b d j)) (-(m : ℤ)) :=
  fun m i j c => match m, i, j, c with
  | 0, i, j, _ => triangleZero φ ψ χ i j
  | 1, i, j, c => triangleOne z i (c 0) j
  | _ + 2, _, _, _ => 0

/-- A homotopy is a triangle of the differential graded nerve. -/
def triangle (φ : reindexUp A a ⟶ reindexUp A b) (ψ : reindexUp A b ⟶ reindexUp A d)
    (χ : reindexUp A a ⟶ reindexUp A d) (z : Cochain (reindexUp A a) (reindexUp A d) (-1))
    (hz : δ (-1) 0 z = Cochain.ofHom (φ ≫ ψ) - Cochain.ofHom χ) :
    Simplex ℤ (ChainComplex A ℤ) 2 where
  obj := triangleObj a b d
  f m i j c _ := triangleValue φ ψ χ z m i j c
  f_self i c _ := by
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  f_eq_zero m i j c h hn := by
    match m, i, j, c, h, hn with
    | 0, i, j, c, h, hn =>
      change triangleOne z i (c 0) j = 0
      have : ¬ (i = 0 ∧ c 0 = 1 ∧ j = 2) := fun ⟨h₁, h₂, h₃⟩ =>
        hn ⟨h₁ ▸ h₃ ▸ by decide, fun s t hst => absurd hst (Fin.subsingleton_one.elim s t ▸ lt_irrefl _),
          fun t => by rw [Fin.fin_one_eq_zero t, h₁, h₂]; decide,
          fun t => by rw [Fin.fin_one_eq_zero t, h₃, h₂]; decide⟩
      generalize c 0 = x at this ⊢
      match i, x, j, this with
      | 0, 1, 2, this => exact absurd ⟨rfl, rfl, rfl⟩ this
      | 1, _, _, _ => rfl
      | 2, _, _, _ => rfl
      | 0, 0, _, _ => rfl
      | 0, 2, _, _ => rfl
      | 0, 1, 0, _ => rfl
      | 0, 1, 1, _ => rfl
    | m + 1, _, _, _, _, _ => rfl
  d_f_zero i j _ _ _ := by
    change δ (-((0 : ℕ) : ℤ)) 1 (triangleZero φ ψ χ i j) = 0
    match i, j with
    | 0, 0 => exact δ_ofHom _
    | 1, 1 => exact δ_ofHom _
    | 2, 2 => exact δ_ofHom _
    | 0, 1 => exact δ_ofHom _
    | 1, 2 => exact δ_ofHom _
    | 0, 2 => exact δ_ofHom _
    | 1, 0 => exact δ_zero _ _
    | 2, 0 => exact δ_zero _ _
    | 2, 1 => exact δ_zero _ _
  d_f_succ m i j c h hs := by
    obtain rfl : m = 0 := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact h0
      · exact absurd ⟨hs.left_lt ⟨0, by omega⟩, hs.strictMono (show (⟨0, by omega⟩ : Fin (m + 1)) <
          ⟨1, by omega⟩ from Fin.mk_lt_mk.2 Nat.zero_lt_one), hs.lt_right ⟨1, by omega⟩⟩
          ((show ∀ i x y j : Fin 3, ¬ (i < x ∧ x < y ∧ y < j) by decide) i _ _ j)
    obtain ⟨hi, hc, hj⟩ : i = 0 ∧ c 0 = 1 ∧ j = 2 :=
      (show ∀ i x j : Fin 3, i < x → x < j → i = 0 ∧ x = 1 ∧ j = 2 by decide) i (c 0) j
        (hs.left_lt 0) (hs.lt_right 0)
    subst hi hj
    obtain rfl : c = fun _ => 1 := funext fun t => by rw [Fin.fin_one_eq_zero t]; exact hc
    refine Eq.trans ?_ (Fin.sum_univ_one _).symm
    refine hz.trans ((neg_sub _ _).symm.trans ?_)
    rw [Cochain.ofHom_comp]
    exact ((Units.smul_def _ _).trans (neg_one_zsmul _)).symm

end Triangle

/-- A vertex of the derived infinity-category with K-injective reindexing. -/
theorem isKInjective_vertex (x : (derivedInfinityCategory A) _⦋1⦌) (i : Fin 2) :
    (reindexUp A (DGNerve.Simplex.obj x.1 i)).IsKInjective :=
  ((isFibrantComplex_iff_isKInjective _).1 (x.2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).1

/-- An edge of the derived infinity-category whose value is a quasi-isomorphism is invertible. -/
theorem isInvertibleEdge_of_value [Quasicategory (derivedInfinityCategory A)]
    (e : (derivedInfinityCategory A) _⦋1⦌)
    (φ : reindexUp A (DGNerve.Simplex.obj e.1 0) ⟶ reindexUp A (DGNerve.Simplex.obj e.1 1))
    [QuasiIso φ]
    (hφ : DGNerve.Simplex.f e.1 0 0 1 Fin.elim0 isChain_zero_one = Cochain.ofHom φ) :
    (derivedInfinityCategory A).IsInvertibleEdge e := by
  have h₀ := isKInjective_vertex e 0
  have h₁ := isKInjective_vertex e 1
  obtain ⟨E, hE⟩ := (CochainComplex.IsKInjective.quasiIso_iff φ).1 inferInstance
  obtain ⟨z, hz⟩ := Cochain.equivHomotopy _ _ E.homotopyHomInvId
  obtain ⟨w, hw⟩ := Cochain.equivHomotopy _ _ E.homotopyInvHomId
  have hz' : δ (-1) 0 z = Cochain.ofHom (φ ≫ E.inv) - Cochain.ofHom (𝟙 _) := by
    rw [← hE, hz, add_sub_cancel_right]
  have hw' : δ (-1) 0 w = Cochain.ofHom (E.inv ≫ φ) - Cochain.ofHom (𝟙 _) := by
    rw [← hE, hw, add_sub_cancel_right]
  let D := derivedInfinityCategory A
  have hmem : ∀ (T : Simplex ℤ (ChainComplex A ℤ) 2),
      (∀ k, IsFibrantComplex A (T.obj k)) →
      T ∈ (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ)) {x | IsFibrantComplex A (x.obj 0)}).obj
        (op ⦋2⦌) := fun T hT w => hT (w.toOrderHom 0)
  have hf : ∀ i : Fin 2, IsFibrantComplex A (DGNerve.Simplex.obj e.1 i) :=
    fun i => e.2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
  let τ : D _⦋2⦌ := ⟨triangle φ E.inv (𝟙 _) z hz', hmem _ fun k =>
    match k with
    | 0 => hf 0
    | 1 => hf 1
    | 2 => hf 0⟩
  let τ' : D _⦋2⦌ := ⟨triangle E.inv φ (𝟙 _) w hw', hmem _ fun k =>
    match k with
    | 0 => hf 1
    | 1 => hf 0
    | 2 => hf 1⟩
  have hvert : ∀ {v w : D _⦋0⦌}, DGNerve.Simplex.obj v.1 = DGNerve.Simplex.obj w.1 → v = w :=
    fun h => Subtype.ext (simplex_zero_ext h)
  let g : Edge (D.δ 0 e) (D.δ 1 e) := Edge.mk (D.δ 0 τ)
    (hvert (funext fun i => by fin_cases i; rfl)) (hvert (funext fun i => by fin_cases i; rfl))
  let l : Edge (D.δ 0 e) (D.δ 1 e) := Edge.mk (D.δ 2 τ')
    (hvert (funext fun i => by fin_cases i; rfl)) (hvert (funext fun i => by fin_cases i; rfl))
  refine isInvertibleEdge_of_left_right (Edge.mk' e) (g := g) (h := l)
    (Edge.CompStruct.mk τ ?_ rfl ?_) (Edge.CompStruct.mk τ' rfl ?_ ?_)
  · exact Subtype.ext (simplex_one_ext (funext fun i => by fin_cases i <;> rfl)
      (heq_of_eq hφ.symm))
  · exact Subtype.ext (simplex_one_ext (funext fun i => by fin_cases i <;> rfl)
      (heq_of_eq (DGNerve.Simplex.f_self e.1 0 _ _).symm))
  · exact Subtype.ext (simplex_one_ext (funext fun i => by fin_cases i <;> rfl)
      (heq_of_eq hφ.symm))
  · exact Subtype.ext (simplex_one_ext (funext fun i => by fin_cases i <;> rfl)
      (heq_of_eq (DGNerve.Simplex.f_self e.1 1 _ _).symm))

end InfinityCat.DerivedRectification
