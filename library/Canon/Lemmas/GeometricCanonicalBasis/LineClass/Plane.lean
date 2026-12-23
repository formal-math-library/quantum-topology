import Canon.Lemmas.GeometricCanonicalBasis.LineClass.Slope
import Canon.Lemmas.GeometricCanonicalBasis.LinePair

/-!
# Free planes

Let `e` be the sum of two orthogonal lines. The plane `e` is free if it is the image of a free
module of rank two, so if `e = v w` with `w v = 1`. This is the case near every point. The pairs of
lines with sum `e` are then the lines in the free module of rank two.

## Main results

* `IsLinePair.exists_isOpenImmersion`: planes are free near every point.
* `IsLinePairScheme.of_isPullback`: the scheme of pairs of lines after a base change.
* `IsLinePairScheme.isUniversalLine`: the pairs of lines in a free plane.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ι : Type} [Fintype ι] {S X X' U : Scheme.{u}}

section Algebra

variable {R : Type*} [CommRing R] {e g g' : Matrix ι ι R} {v : Matrix ι (Fin 2) R}
  {w : Matrix (Fin 2) ι R}

/-- The plane is free if a diagonal entry of each of the two lines is invertible. -/
theorem IsLinePair.exists_mul_eq (h : IsLinePair e g g') {a b : ι} (ha : IsUnit (g a a))
    (hb : IsUnit (g' b b)) :
    ∃ (v : Matrix ι (Fin 2) R) (w : Matrix (Fin 2) ι R), w * v = 1 ∧ v * w = e := by
  obtain ⟨x, hx⟩ := ha.exists_left_inv
  obtain ⟨y, hy⟩ := hb.exists_left_inv
  refine ⟨.of fun i ↦ ![g i a, g' i b], .of ![fun i ↦ x * g a i, fun i ↦ y * g' b i], ?_, ?_⟩
  · ext i j
    have h₁ := congrFun (congrFun h.isLine_left.mul_self a) a
    have h₂ := congrFun (congrFun h.isLine_right.mul_self b) b
    have h₃ := congrFun (congrFun h.mul_eq_zero a) b
    have h₄ := congrFun (congrFun h.mul_eq_zero' b) a
    rw [Matrix.mul_apply] at h₁ h₂ h₃ h₄
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, mul_assoc, ← Finset.mul_sum, h₁, h₂, h₃, h₄, hx, hy]
  · ext i j
    have h₁ := h.isLine_left.1 i a j a
    have h₂ := h.isLine_right.1 i b j b
    rw [← h.add_eq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply]
    simp
    linear_combination -x * h₁ - y * h₂ + g i j * hx + g' i j * hy

/-- A line in a free plane as a line in the free module of rank two. -/
theorem IsLinePair.isLine_mul_mul (h : IsLinePair (v * w) g g') : IsLine (w * g * v) := by
  classical
  exact h.isLine_left.of_mul_eq (by rw [Matrix.mul_assoc, h.mul_right])

/-- A line in a free plane is the image of the corresponding line in the free module of rank two. -/
theorem IsLinePair.mul_mul_mul_mul (h : IsLinePair (v * w) g g') : v * (w * g * v) * w = g := by
  have h₁ : v * (w * g * v) * w = v * w * g * (v * w) := by simp only [Matrix.mul_assoc]
  rw [h₁, h.mul_left, h.mul_right]

/-- The complement of a line in the free module of rank two. -/
theorem IsLine.one_sub {h : Matrix (Fin 2) (Fin 2) R} (hh : IsLine h) : IsLine (1 - h) := by
  rw [isLine_fin_two_iff] at hh ⊢
  simp
  exact ⟨by linear_combination -hh.1, by linear_combination hh.2 - hh.1⟩

/-- A line in the free module of rank two and its complement. -/
theorem IsLine.isLinePair {h : Matrix (Fin 2) (Fin 2) R} (hh : IsLine h) (e : w * v = 1) :
    IsLinePair (v * w) (v * h * w) (v * (1 - h) * w) := by
  classical
  have key {a b : Matrix (Fin 2) (Fin 2) R} (hab : a * b = 0) : v * a * w * (v * b * w) = 0 := by
    have h₁ : v * a * w * (v * b * w) = v * a * (w * v) * b * w := by simp only [Matrix.mul_assoc]
    rw [h₁, e, Matrix.mul_one, Matrix.mul_assoc v, hab, Matrix.mul_zero, Matrix.zero_mul]
  refine ⟨hh.of_mul_eq (by rw [Matrix.mul_assoc, e, Matrix.mul_one]),
    hh.one_sub.of_mul_eq (by rw [Matrix.mul_assoc, e, Matrix.mul_one]), key ?_, key ?_, ?_⟩
  · rw [mul_sub, mul_one, hh.mul_self, sub_self]
  · rw [sub_mul, one_mul, hh.mul_self, sub_self]
  · rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]

/-- A homomorphism of rings keeps inverse pairs of matrices. -/
theorem map_mul_map_eq_one {R' : Type*} [CommRing R'] (h : w * v = 1) (φ : R →+* R') :
    w.map φ * v.map φ = 1 := by
  rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero φ) (map_one φ)]

end Algebra

/-- The inverse image of a matrix of functions along a composition. -/
theorem map_map_appTop {m n : Type*} {X Y Z : Scheme.{u}} (M : Matrix m n Γ(X, ⊤)) (f : Y ⟶ X)
    (g : Z ⟶ Y) : (M.map f.appTop).map g.appTop = M.map (g ≫ f).appTop := by
  rw [Scheme.Hom.comp_appTop]
  rfl

variable {e g g' : Matrix ι ι Γ(S, ⊤)} {q : X ⟶ S} {f f' : Matrix ι ι Γ(X, ⊤)}

/-- Near every point the plane is free. -/
theorem IsLinePair.exists_isOpenImmersion (h : IsLinePair e g g') (x : S) :
    ∃ (U : Scheme.{u}) (j : U ⟶ S) (v : Matrix ι (Fin 2) Γ(U, ⊤)) (w : Matrix (Fin 2) ι Γ(U, ⊤)),
      IsOpenImmersion j ∧ x ∈ Set.range j ∧ w * v = 1 ∧ v * w = e.map j.appTop := by
  have key {f : Matrix ι ι Γ(S, ⊤)} (hf : IsLine f) : ∃ a, x ∈ S.basicOpen (f a a) := by
    refine exists_mem_basicOpen_of_sum_mul_eq_one (x := fun _ ↦ 1) ?_ x
    simp only [one_mul]
    exact hf.2
  obtain ⟨a, ha⟩ := key h.isLine_left
  obtain ⟨b, hb⟩ := key h.isLine_right
  let U := S.basicOpen (g a a) ⊓ S.basicOpen (g' b b)
  obtain ⟨v, w, h₁, h₂⟩ := (h.map U.ι.appTop.hom).exists_mul_eq (a := a) (b := b)
    (isUnit_appTop_ι (U.range_ι.le.trans Set.inter_subset_left))
    (isUnit_appTop_ι (U.range_ι.le.trans Set.inter_subset_right))
  exact ⟨U, U.ι, v, w, inferInstance, U.range_ι.ge ⟨ha, hb⟩, h₁, h₂⟩

/-- The scheme of pairs of lines after a base change. -/
theorem IsLinePairScheme.of_isPullback (hq : IsLinePairScheme e q f f') {g : X' ⟶ X} {q' : X' ⟶ U}
    {j : U ⟶ S} (sq : IsPullback g q' q j) :
    IsLinePairScheme (e.map j.appTop) q' (f.map g.appTop) (f'.map g.appTop) where
  isLinePair := by
    have h := hq.isLinePair.map g.appTop.hom
    rwa [map_map_appTop, sq.w, ← map_map_appTop] at h
  existsUnique T t a b h := by
    rw [map_map_appTop] at h
    obtain ⟨m, ⟨h₁, h₂, h₃⟩, h₄⟩ := hq.existsUnique (t ≫ j) h
    refine ⟨sq.lift m t h₁, ⟨sq.lift_snd _ _ _, ?_, ?_⟩, fun m' h' ↦ sq.hom_ext ?_ ?_⟩
    · rw [map_map_appTop, sq.lift_fst, h₂]
    · rw [map_map_appTop, sq.lift_fst, h₃]
    · obtain ⟨h₅, h₆⟩ := h'
      rw [map_map_appTop, map_map_appTop] at h₆
      rw [sq.lift_fst]
      exact h₄ _ ⟨by rw [Category.assoc, sq.w, ← Category.assoc, h₅], h₆⟩
    · rw [sq.lift_snd, h'.1]

/-- The pairs of lines in a free plane are the lines in the free module of rank two. -/
theorem IsLinePairScheme.isUniversalLine (hq : IsLinePairScheme e q f f')
    {v : Matrix ι (Fin 2) Γ(S, ⊤)} {w : Matrix (Fin 2) ι Γ(S, ⊤)} (h₁ : w * v = 1)
    (h₂ : v * w = e) : IsUniversalLine q (w.map q.appTop * f * v.map q.appTop) where
  isLine := by
    have h := hq.isLinePair
    rw [← h₂, Matrix.map_mul] at h
    exact h.isLine_mul_mul
  existsUnique T t h hh := by
    have e₁ : w.map t.appTop * v.map t.appTop = 1 := map_mul_map_eq_one h₁ t.appTop.hom
    have e₂ : v.map t.appTop * w.map t.appTop = e.map t.appTop := by rw [← Matrix.map_mul, h₂]
    have h₃ (m : T ⟶ X) : (w.map q.appTop * f * v.map q.appTop).map m.appTop =
        w.map (m ≫ q).appTop * f.map m.appTop * v.map (m ≫ q).appTop := by
      rw [Matrix.map_mul, Matrix.map_mul, map_map_appTop, map_map_appTop]
    have hp := hh.isLinePair e₁
    obtain ⟨m, ⟨h₄, h₅, h₆⟩, h₇⟩ := hq.existsUnique t (e₂ ▸ hp)
    refine ⟨m, ⟨h₄, ?_⟩, fun m' ⟨h₄', h₅'⟩ ↦ ?_⟩
    · refine (h₃ m).trans ?_
      rw [h₄, h₅]
      simp only [Matrix.mul_assoc, e₁, Matrix.mul_one]
      rw [← Matrix.mul_assoc, e₁, Matrix.one_mul]
    · have h₈ := hq.isLinePair.map m'.appTop.hom
      rw [map_map_appTop, h₄', ← e₂] at h₈
      have h₉ : f.map m'.appTop = v.map t.appTop * h * w.map t.appTop := by
        rw [← h₅', h₃, h₄', h₈.mul_mul_mul_mul]
      exact h₇ m' ⟨h₄', h₉, add_left_cancel ((h₉ ▸ h₈.add_eq).trans hp.add_eq.symm)⟩

end ComparisonTheorems.GeometricCanonicalBasis
