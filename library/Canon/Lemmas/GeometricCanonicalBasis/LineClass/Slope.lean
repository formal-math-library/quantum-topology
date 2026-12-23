import Canon.Lemmas.GeometricCanonicalBasis.LineScheme
import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLine

/-!
# Lines in a free module of rank two and the projective line

A line in a free module of rank two with a complement is an idempotent matrix of size two and rank
one. Its image is a point of the projective line, and the complements of a given line form an affine
line. So the scheme of lines is a bundle of affine lines over the projective line.

## Main definitions

* `ProjectiveLine.IsSlope`: the point of the projective line that belongs to a matrix.

## Main results

* `ProjectiveLine.exists_isSlope`: every idempotent matrix of rank one has an image.
* `ProjectiveLine.IsSlope.exists_isPullback`: the scheme of lines over an affine line in the
  projective line.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {S T X Y P : Scheme.{u}}

/-- Morphisms agree if they agree wherever one of two coprime functions is invertible. -/
theorem hom_ext_of_isUnit {x y : Γ(T, ⊤)} (h : IsCoprime x y) {m m' : T ⟶ Y}
    (h' : ∀ {W : Scheme.{u}} (g : W ⟶ T), IsUnit (g.appTop x) ∨ IsUnit (g.appTop y) →
      g ≫ m = g ≫ m') : m = m' :=
  hom_ext_of_range_union (basicOpen_union_of_isCoprime h)
    (h' _ (.inl (isUnit_appTop_ι (T.basicOpen x).range_ι.le)))
    (h' _ (.inr (isUnit_appTop_ι (T.basicOpen y).range_ι.le)))

/-- Functions agree if they agree wherever one of two coprime functions is invertible. -/
theorem appTop_ext_of_isUnit {x y : Γ(T, ⊤)} (h : IsCoprime x y) {m m' : Γ(T, ⊤)}
    (h' : ∀ {W : Scheme.{u}} (g : W ⟶ T), IsUnit (g.appTop x) ∨ IsUnit (g.appTop y) →
      g.appTop m = g.appTop m') : m = m' :=
  affinePoint_injective (s := 𝟙 T) (hom_ext_of_isUnit h fun g hg ↦ by
    rw [comp_affinePoint, comp_affinePoint, h' g hg])

/-- Lines in a free module of rank two. -/
theorem isLine_fin_two_iff {R : Type*} [CommRing R] {h : Matrix (Fin 2) (Fin 2) R} :
    IsLine h ↔ h 0 0 + h 1 1 = 1 ∧ h 0 0 * h 1 1 = h 0 1 * h 1 0 := by
  refine ⟨fun hh ↦ ⟨(Fin.sum_univ_two _).symm.trans hh.2, hh.1 0 1 0 1⟩, fun hh ↦
    ⟨fun i i' j j' ↦ ?_, (Fin.sum_univ_two _).trans hh.1⟩⟩
  fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;> simp [mul_comm] <;>
    first | linear_combination hh.2 | linear_combination -hh.2

/-- Exchange of the two coordinates. -/
theorem IsUniversalLine.submatrix {q : X ⟶ S} {h : Matrix (Fin 2) (Fin 2) Γ(X, ⊤)}
    (hq : IsUniversalLine q h) : IsUniversalLine q (h.submatrix Fin.rev Fin.rev) := by
  have key {R : Type u} [CommRing R] {h : Matrix (Fin 2) (Fin 2) R} (hh : IsLine h) :
      IsLine (h.submatrix Fin.rev Fin.rev) := by
    rw [isLine_fin_two_iff] at hh ⊢
    exact ⟨(add_comm _ _).trans hh.1, (mul_comm _ _).trans (hh.2.trans (mul_comm _ _))⟩
  refine ⟨key hq.isLine, fun T t g hg ↦ ?_⟩
  obtain ⟨m, ⟨hm, hm'⟩, huniq⟩ := hq.existsUnique t (key hg)
  refine ⟨m, ⟨hm, ?_⟩, fun m' h' ↦ huniq m' ⟨h'.1, ?_⟩⟩
  · change (h.map m.appTop).submatrix Fin.rev Fin.rev = g
    rw [hm']
    ext i j
    simp
  · rw [← h'.2]
    ext i j
    simp

namespace ProjectiveLine

variable {f : P ⟶ S} (L : ProjectiveLine f)

/-- `π` is the image of the matrix with rows `a`, `b` and `c`, `d`, as a point of the projective
line. -/
def IsSlope (q : X ⟶ S) (a b c d : Γ(X, ⊤)) (π : X ⟶ P) : Prop :=
  ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ X) (r : Γ(T, ⊤)), t ≫ π = affinePoint (t ≫ q) r ≫ L.z ↔
    t.appTop c = r * t.appTop a ∧ t.appTop d = r * t.appTop b

variable {L} {q : X ⟶ S} {a b c d : Γ(X, ⊤)} {π : X ⟶ P}

/-- A point is the image of an idempotent matrix of rank one if it is the slope of the first column
where `a` is invertible, and the slope of the second column where `d` is. -/
theorem isSlope_aux (h₁ : a + d = 1) (h₂ : a * d = b * c)
    (hz : ∀ {T : Scheme.{u}} (t : T ⟶ X) (r : Γ(T, ⊤)), IsUnit (t.appTop a) →
      t.appTop c = r * t.appTop a → t ≫ π = affinePoint (t ≫ q) r ≫ L.z)
    (hw : ∀ {T : Scheme.{u}} (t : T ⟶ X) (r : Γ(T, ⊤)), IsUnit (t.appTop d) →
      t.appTop b = r * t.appTop d → t ≫ π = affinePoint (t ≫ q) r ≫ L.w) :
    L.IsSlope q a b c d π := by
  have key {T : Scheme.{u}} (t : T ⟶ X) (r : Γ(T, ⊤))
      (h : IsUnit (t.appTop a) ∨ IsUnit (t.appTop d)) : t ≫ π = affinePoint (t ≫ q) r ≫ L.z ↔
        t.appTop c = r * t.appTop a ∧ t.appTop d = r * t.appTop b := by
    have h₂' := congr(t.appTop $h₂)
    rw [map_mul, map_mul] at h₂'
    obtain h | h := h
    · refine ⟨fun e ↦ ?_, fun e ↦ hz t r h e.1⟩
      obtain ⟨a', ha⟩ := h.exists_right_inv
      have e' := hz t (t.appTop c * a') h (by linear_combination -t.appTop c * ha)
      rw [e, cancel_mono] at e'
      obtain rfl := affinePoint_injective e'
      exact ⟨by linear_combination -t.appTop c * ha, by
        linear_combination a' * h₂' - t.appTop d * ha⟩
    · obtain ⟨d', hd⟩ := h.exists_right_inv
      rw [hw t (t.appTop b * d') h (by linear_combination -t.appTop b * hd), eq_comm, L.eq_iff]
      exact ⟨fun e ↦ ⟨by linear_combination -t.appTop c * e - r * d' * h₂' + r * t.appTop a * hd,
        by linear_combination -t.appTop d * e + r * t.appTop b * hd⟩,
        fun e ↦ by linear_combination hd - d' * e.2⟩
  intro T t r
  have hc : IsCoprime (t.appTop a) (t.appTop d) :=
    ⟨1, 1, by rw [one_mul, one_mul, ← map_add, h₁, map_one]⟩
  have hg {W : Scheme.{u}} (g : W ⟶ T) : g ≫ affinePoint (t ≫ q) r ≫ L.z =
      affinePoint ((g ≫ t) ≫ q) (g.appTop r) ≫ L.z := by
    rw [← Category.assoc, comp_affinePoint, Category.assoc]
  have hg' {W : Scheme.{u}} (g : W ⟶ T) (x : Γ(X, ⊤)) : g.appTop (t.appTop x) =
      (g ≫ t).appTop x := by
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  constructor
  · intro e
    have e' {W : Scheme.{u}} (g : W ⟶ T)
        (hu : IsUnit (g.appTop (t.appTop a)) ∨ IsUnit (g.appTop (t.appTop d))) :=
      (key (g ≫ t) (g.appTop r) (by rwa [← hg', ← hg'])).1 (by rw [← hg, ← e, Category.assoc])
    constructor <;> refine appTop_ext_of_isUnit hc fun g hu ↦ ?_ <;> rw [map_mul, hg', hg']
    · exact (e' g hu).1
    · exact (e' g hu).2
  · intro e
    refine hom_ext_of_isUnit hc fun g hu ↦ ?_
    rw [hg, ← Category.assoc, key _ _ (by rwa [← hg', ← hg']), ← hg', ← hg', ← hg', ← hg', e.1, e.2,
      map_mul, map_mul]
    exact ⟨rfl, rfl⟩

/-- A point that is the slope of a column where `a` is invertible is so after every base change. -/
theorem comp_eq_of_basicOpen {L : ProjectiveLine f} {a' : Γ(X.basicOpen a, ⊤)}
    (ha : (X.basicOpen a).ι.appTop a * a' = 1) (hπ : (X.basicOpen a).ι ≫ π =
      affinePoint ((X.basicOpen a).ι ≫ q) ((X.basicOpen a).ι.appTop c * a') ≫ L.z) (t : T ⟶ X)
    (r : Γ(T, ⊤)) (h : IsUnit (t.appTop a)) (e : t.appTop c = r * t.appTop a) :
    t ≫ π = affinePoint (t ≫ q) r ≫ L.z := by
  obtain ⟨l, rfl⟩ : ∃ l, t = l ≫ (X.basicOpen a).ι := ⟨IsOpenImmersion.lift (X.basicOpen a).ι t
    ((range_subset_of_isUnit h).trans (X.basicOpen a).range_ι.ge), by simp⟩
  rw [Category.assoc, hπ, ← Category.assoc, comp_affinePoint, Category.assoc]
  congr 2
  have ha' := congr(l.appTop $ha)
  rw [map_mul, map_one] at ha'
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at e
  rw [map_mul, e, mul_assoc, ha', mul_one]

/-- The image of an idempotent matrix of rank one. -/
theorem exists_isSlope (L : ProjectiveLine f) (q : X ⟶ S) (h₁ : a + d = 1) (h₂ : a * d = b * c) :
    ∃ π : X ⟶ P, π ≫ f = q ∧ L.IsSlope q a b c d π ∧ L.symm.IsSlope q d c b a π := by
  have hc : IsCoprime a d := ⟨1, 1, by linear_combination h₁⟩
  obtain ⟨a', ha⟩ := (isUnit_appTop_ι (X.basicOpen a).range_ι.le).exists_right_inv
  obtain ⟨d', hd⟩ := (isUnit_appTop_ι (X.basicOpen d).range_ι.le).exists_right_inv
  obtain ⟨π, hz, hw⟩ := exists_glue (basicOpen_union_of_isCoprime hc)
    (affinePoint ((X.basicOpen a).ι ≫ q) ((X.basicOpen a).ι.appTop c * a') ≫ L.z)
    (affinePoint ((X.basicOpen d).ι ≫ q) ((X.basicOpen d).ι.appTop b * d') ≫ L.w) (by
      intro W i j hij
      rw [← Category.assoc, ← Category.assoc, comp_affinePoint, comp_affinePoint, ← Category.assoc,
        hij, Category.assoc, L.eq_iff, map_mul, map_mul]
      have ha := congr(i.appTop $ha)
      have hd := congr(j.appTop $hd)
      have hij' (t : Γ(X, ⊤)) : i.appTop ((X.basicOpen a).ι.appTop t) =
          j.appTop ((X.basicOpen d).ι.appTop t) := by
        have := congr(($hij).appTop t)
        rwa [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at this
      have h₂ := congr(j.appTop ((X.basicOpen d).ι.appTop $h₂))
      simp only [map_mul, map_one, hij'] at *
      linear_combination -i.appTop a' * j.appTop d' * h₂ + j.appTop d' *
        j.appTop ((X.basicOpen d).ι.appTop d) * ha + hd)
  have hz' {T : Scheme.{u}} (t : T ⟶ X) (r : Γ(T, ⊤)) := comp_eq_of_basicOpen ha hz t r
  have hw' {T : Scheme.{u}} (t : T ⟶ X) (r : Γ(T, ⊤)) :=
    comp_eq_of_basicOpen (L := L.symm) hd hw t r
  refine ⟨π, hom_ext_of_range_union (basicOpen_union_of_isCoprime hc) ?_ ?_,
    isSlope_aux h₁ h₂ hz' hw', isSlope_aux ((add_comm _ _).trans h₁) ?_ hw' hz'⟩
  · rw [← Category.assoc, hz, Category.assoc, L.z_comp, AffineSpace.homOfVector_over]
  · rw [← Category.assoc, hw, Category.assoc, L.w_comp, AffineSpace.homOfVector_over]
  · linear_combination h₂

/-- The scheme of lines is an affine line over the first affine line in the projective line. -/
theorem IsSlope.exists_isPullback {h : Matrix (Fin 2) (Fin 2) Γ(X, ⊤)} (hq : IsUniversalLine q h)
    (hπ : L.IsSlope q (h 0 0) (h 0 1) (h 1 0) (h 1 1) π) (w : π ≫ f = q) :
    ∃ e, IsPullback e (𝔸(PUnit.{u + 1}; 𝔸(PUnit.{u + 1}; S)) ↘ _) π L.z := by
  set A := 𝔸(PUnit.{u + 1}; S)
  set p := 𝔸(PUnit.{u + 1}; A) ↘ A
  set r := p.appTop (AffineSpace.coord S PUnit.unit)
  set s := AffineSpace.coord A PUnit.unit
  obtain ⟨e, ⟨he, he'⟩, -⟩ := hq.existsUnique (p ≫ A ↘ S)
    (f := !![1 - r * s, s; r * (1 - r * s), r * s]) (isLine_fin_two_iff.2 (by
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      exact ⟨by ring, by ring⟩))
  have he₀₀ : e.appTop (h 0 0) = 1 - r * s := congr($he' 0 0)
  have he₀₁ : e.appTop (h 0 1) = s := congr($he' 0 1)
  have he₁₀ : e.appTop (h 1 0) = r * (1 - r * s) := congr($he' 1 0)
  have he₁₁ : e.appTop (h 1 1) = r * s := congr($he' 1 1)
  have hw : e ≫ π = p ≫ L.z := by
    rw [(hπ e r).2 (by rw [he₀₀, he₀₁, he₁₀, he₁₁]; exact ⟨rfl, rfl⟩), he]
    congr 1
    exact (eq_affinePoint p).symm
  refine ⟨e, ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
    (fun c ↦ affinePoint c.snd (c.fst.appTop (h 0 1))) (fun c ↦ ?_) (fun c ↦ ?_)
      fun c m h₁ h₂ ↦ ?_⟩⟩⟩
  · have h₁ : c.fst ≫ q = c.snd ≫ A ↘ S := by
      rw [← w, ← Category.assoc, c.condition, Category.assoc, L.z_comp]
    set R := c.snd.appTop (AffineSpace.coord S PUnit.unit)
    set m := affinePoint c.snd (c.fst.appTop (h 0 1))
    have hm : m ≫ p = c.snd := AffineSpace.homOfVector_over _ _
    have hr : m.appTop r = R := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hm]
    have hs : m.appTop s = c.fst.appTop (h 0 1) := affinePoint_appTop _ _
    have h₂ := (hπ c.fst R).1 (by
      rw [c.condition, h₁]
      congr 1
      exact eq_affinePoint c.snd)
    have h₃ := isLine_fin_two_iff.1 (hq.isLine.map c.fst.appTop.hom)
    refine (hq.existsUnique (c.fst ≫ q) (hq.isLine.map c.fst.appTop.hom)).unique ⟨?_, ?_⟩
      ⟨rfl, rfl⟩
    · rw [Category.assoc, he, ← Category.assoc, hm, h₁]
    · obtain ⟨h₃, -⟩ := h₃
      simp only [Matrix.map_apply] at h₃
      ext i j
      rw [Scheme.Hom.comp_appTop]
      fin_cases i <;> fin_cases j
      · change m.appTop (e.appTop (h 0 0)) = c.fst.appTop (h 0 0)
        rw [he₀₀, map_sub, map_mul, map_one, hr, hs, ← h₂.2]
        exact sub_eq_of_eq_add h₃.symm
      · change m.appTop (e.appTop (h 0 1)) = c.fst.appTop (h 0 1)
        rw [he₀₁, hs]
      · change m.appTop (e.appTop (h 1 0)) = c.fst.appTop (h 1 0)
        rw [he₁₀, map_mul, map_sub, map_mul, map_one, hr, hs, ← h₂.2, h₂.1]
        exact congrArg (R * ·) (sub_eq_of_eq_add h₃.symm)
      · change m.appTop (e.appTop (h 1 1)) = c.fst.appTop (h 1 1)
        rw [he₁₁, map_mul, hr, hs, ← h₂.2]
  · exact AffineSpace.homOfVector_over _ _
  · rw [eq_affinePoint m, h₂, ← h₁, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, he₀₁]

/-- Inverse images of a matrix. -/
theorem IsSlope.comp {q : X ⟶ S} {π : X ⟶ P} (h : L.IsSlope q a b c d π) (m : Y ⟶ X) :
    L.IsSlope (m ≫ q) (m.appTop a) (m.appTop b) (m.appTop c) (m.appTop d) (m ≫ π) := by
  intro W t r
  simpa only [Category.assoc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h (t ≫ m) r

/-- Base change of the projective line. -/
theorem IsSlope.baseChange {g : T ⟶ S} {g' : Y ⟶ P} {f' : Y ⟶ T} (sq : IsPullback g' f' f g)
    {q : X ⟶ T} {π : X ⟶ Y} (w : π ≫ f' = q) (h : L.IsSlope (q ≫ g) a b c d (π ≫ g')) :
    (L.baseChange sq).IsSlope q a b c d π := by
  intro W t r
  rw [← h t r, ← Category.assoc t q, ← affinePoint_liftLine sq L.z_comp, ← Category.assoc]
  refine ⟨fun e ↦ by rw [e]; rfl, fun e ↦ sq.hom_ext e ?_⟩
  rw [Category.assoc, w, Category.assoc, (L.baseChange sq).z_comp, AffineSpace.homOfVector_over]

end ProjectiveLine

end ComparisonTheorems.GeometricCanonicalBasis
