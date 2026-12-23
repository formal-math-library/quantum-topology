import Canon.Lemmas.GeometricCanonicalBasis.ClassLocal
import Canon.Lemmas.GeometricCanonicalBasis.LineClass.Plane
import Canon.Lemmas.GeometricCanonicalBasis.LineClass.Point
import Canon.Lemmas.GeometricCanonicalBasis.LinePairScheme
import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLineClass

/-!
# The cohomology of the lines in a plane

Let `q : X ⟶ S` be the scheme of the pairs of lines `f` and `f'` whose sum is a given plane. Then
`1` and the class of `f` are a basis of the cohomology of `X` over `S`, and the sum of the classes
of `f` and `f'` comes from `S`.

Near a point of `S` the plane is free, and `X` is a bundle of affine lines over the projective line.
So the class of `f` is a multiple of the class that comes from the projective line over the base
field. The multiple is not zero because some line has a nonzero class.

## Main results

* `LineClass.isClassBasis`: the cohomology of `X` over `S`.
* `LineClass.exists_cls_add_cls`: the sum of the classes of `f` and `f'`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

open AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k]

/-- The map from the lines in a free module of rank two to the projective line does not change the
cohomology. -/
theorem ProjectiveLine.isIso_constantUnit_of_isSlope [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)
    {S X P : Scheme.{u}} [IsLocallyNoetherian S] (s : S ⟶ Spec (.of k)) {f : P ⟶ S}
    (L : ProjectiveLine f) {q : X ⟶ S} {π : X ⟶ P} {h : Matrix (Fin 2) (Fin 2) Γ(X, ⊤)}
    (hq : IsUniversalLine q h) (w : π ≫ f = q)
    (hz : L.IsSlope q (h 0 0) (h 0 1) (h 1 0) (h 1 1) π)
    (hw : L.symm.IsSlope q (h 1 1) (h 1 0) (h 0 1) (h 0 0) π) : IsIso (constantUnit ℓ π) := by
  have := L.isProper
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨e, he⟩ := hz.exists_isPullback hq w
  obtain ⟨e', he'⟩ := IsSlope.exists_isPullback hq.submatrix hw w
  have hA := isIso_constantUnit_line (ℓ := ℓ) hℓ (𝔸(PUnit.{u + 1}; S) ↘ S ≫ s)
  refine isIso_of_forall_exists _ fun x ↦ ?_
  obtain hx | hx := (L.range_union ▸ Set.mem_univ x : x ∈ Set.range L.z ∪ Set.range L.w)
  · exact ⟨_, L.z, inferInstance, hx, (isIso_map_constantUnit_iff he).2 hA⟩
  · exact ⟨_, L.w, inferInstance, hx, (isIso_map_constantUnit_iff he').2 hA⟩

/-- Two free planes that meet in a line. -/
theorem exists_freePlanes (k : Type*) [CommRing k] {ι : Type*} [Fintype ι]
    (hι : 3 ≤ Fintype.card ι) : ∃ (v v' : Matrix ι (Fin 2) k) (w w' : Matrix (Fin 2) ι k)
      (d : Matrix (Fin 2) (Fin 2) k), IsLine d ∧ w * v = 1 ∧ w' * v' = 1 ∧ w * v' = d ∧ w' * v = d ∧
        v * d = v' * d ∧ d * w = d * w' := by
  classical
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 3) (by simpa using hι)
  let σ := i ∘ ![0, 1]
  let τ := i ∘ ![0, 2]
  have key (σ τ : Fin 2 → ι) : (1 : Matrix ι ι k).submatrix σ id *
      (1 : Matrix ι ι k).submatrix id τ = (1 : Matrix ι ι k).submatrix σ τ := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul]
  refine ⟨(1 : Matrix ι ι k).submatrix id σ, (1 : Matrix ι ι k).submatrix id τ,
    (1 : Matrix ι ι k).submatrix σ id, (1 : Matrix ι ι k).submatrix τ id, !![1, 0; 0, 0],
    by simp [isLine_fin_two_iff], (key _ _).trans ?_, (key _ _).trans ?_, (key _ _).trans ?_,
    (key _ _).trans ?_, ?_, ?_⟩
  rotate_right 2
  · ext a b
    fin_cases b <;> simp [Matrix.mul_apply, Matrix.one_apply, σ, τ] <;> rfl
  · ext a b
    fin_cases a <;> simp [Matrix.mul_apply, Matrix.one_apply, σ, τ] <;> rfl
  all_goals
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.one_apply, σ, τ]

/-- A line in the first of two free planes that meet in the line `d`, and the complement of `d` in
the second one. -/
theorem isLinePair_of_freePlanes {R : Type*} [CommRing R] {ι : Type} [Fintype ι]
    {v v' : Matrix ι (Fin 2) R} {w w' : Matrix (Fin 2) ι R} {d h : Matrix (Fin 2) (Fin 2) R}
    (hd : IsLine d) (hh : IsLine h) (h₁ : w * v = 1) (h₂ : w' * v' = 1) (h₃ : w * v' = d)
    (h₄ : w' * v = d) : IsLinePair (v * h * w + v' * (1 - d) * w') (v * h * w)
      (v' * (1 - d) * w') := by
  refine ⟨(hh.isLinePair h₁).isLine_left, (hd.isLinePair h₂).isLine_right, ?_, ?_, rfl⟩
  · have h₅ : v * h * w * (v' * (1 - d) * w') = v * h * (w * v' * (1 - d)) * w' := by
      simp only [Matrix.mul_assoc]
    rw [h₅, h₃, mul_sub, mul_one, hd.mul_self, sub_self, Matrix.mul_zero, Matrix.zero_mul]
  · have h₅ : v' * (1 - d) * w' * (v * h * w) = v' * ((1 - d) * (w' * v)) * h * w := by
      simp only [Matrix.mul_assoc]
    rw [h₅, h₄, sub_mul, one_mul, hd.mul_self, sub_self, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.zero_mul]

namespace LineClass

variable {ι : Type} [Fintype ι] {c : LineClass ℓ k ι} {T : Scheme.{u}} (t : T ⟶ Spec (.of k))

/-- The class of a line in a free module of rank two does not depend on the embedding of this
module. -/
theorem IsInvariant.cls_mul_mul (hc : c.IsInvariant) {h : Matrix (Fin 2) (Fin 2) Γ(T, ⊤)}
    (hh : IsLine h) {v v' : Matrix ι (Fin 2) Γ(T, ⊤)} {w w' : Matrix (Fin 2) ι Γ(T, ⊤)}
    (e : w * v = 1) (e' : w' * v' = 1) : c.cls t (v' * h * w') = c.cls t (v * h * w) := by
  classical
  have h₁ : v' * w * (v * h * w) * (v * w') = v' * h * w' := by
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc w v, e, Matrix.one_mul]
  have h₂ : v * h * w * (v * w') * (v' * w) = v * h * w := by
    simp only [Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc w v, ← Matrix.mul_assoc w' v', e, e', Matrix.one_mul]
  rw [← h₁]
  exact hc t _ _ _ (hh.isLinePair e).isLine_left h₂

/-- Inverse images of classes of lines in a constant plane. -/
theorem pullbackClass_cls_mul_mul {T' : Scheme.{u}} (m : T' ⟶ T)
    {h : Matrix (Fin 2) (Fin 2) Γ(T, ⊤)} (hh : IsLine h) {v : Matrix ι (Fin 2) k}
    {w : Matrix (Fin 2) ι k} (e : w * v = 1) :
    pullbackClass m (c.cls t (v.map ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop).hom * h *
      w.map ((Scheme.ΓSpecIso (.of k)).inv ≫ t.appTop).hom)) =
    c.cls (m ≫ t) (v.map ((Scheme.ΓSpecIso (.of k)).inv ≫ (m ≫ t).appTop).hom * h.map m.appTop *
      w.map ((Scheme.ΓSpecIso (.of k)).inv ≫ (m ≫ t).appTop).hom) := by
  rw [c.pullbackClass_cls m t (hh.isLinePair (map_mul_map_eq_one e _)).isLine_left,
    Matrix.map_mul, Matrix.map_mul]
  rfl

variable [IsAlgClosed k]

/-- The class of a constant line vanishes. -/
theorem cls_constant (c : LineClass ℓ k ι) {f : Matrix ι ι Γ(Spec (.of k), ⊤)} (hf : IsLine f) :
    c.cls t (f.map t.appTop) = 0 := by
  have h := c.pullbackClass_cls t (𝟙 _) hf
  rw [Category.comp_id, show c.cls (𝟙 _) f = 0 from constant_hom_shift_eq_zero ℓ two_ne_zero _,
    pullbackClass_zero] at h
  exact h.symm

variable (hℓ : (ℓ : k) ≠ 0) (hc : c.IsNontrivial) (hc' : c.IsInvariant)

include hℓ hc hc'

/-- The cohomology of the scheme of lines in a free module of rank two. -/
theorem isClassBasis_of_isUniversalLine {S X : Scheme.{u}} [IsLocallyNoetherian S]
    (s : S ⟶ Spec (.of k)) {q : X ⟶ S} {h : Matrix (Fin 2) (Fin 2) Γ(X, ⊤)}
    (hq : IsUniversalLine q h) {v : Matrix ι (Fin 2) Γ(X, ⊤)} {w : Matrix (Fin 2) ι Γ(X, ⊤)}
    (e : w * v = 1) : IsClassBasis q (c.cls (q ≫ s) (v * h * w)) := by
  obtain ⟨T, t, g, v₀, w₀, hg, e₀, hne⟩ := hc
  obtain ⟨J, j, h₀, -, -, hj⟩ := exists_isUniversalLine (Fin 2) (Spec (.of k))
  obtain ⟨P₀, f₀, ⟨L₀⟩⟩ := exists_projectiveLine (Spec (.of k))
  obtain ⟨y, hy⟩ := exists_isClassBasis (ℓ := ℓ) hℓ L₀
  obtain ⟨hh₁, hh₂⟩ := isLine_fin_two_iff.1 hj.isLine
  obtain ⟨π₀, hπ₀, hz, hw⟩ := L₀.exists_isSlope j hh₁ hh₂
  have := L₀.isIso_constantUnit_of_isSlope (ℓ := ℓ) hℓ (𝟙 _) hj hπ₀ hz hw
  obtain ⟨x, hx⟩ := (bijective_pullbackClass (ℓ := ℓ) π₀).2
    (c.cls j (v₀.map ((Scheme.ΓSpecIso (.of k)).inv ≫ j.appTop).hom * h₀ *
      w₀.map ((Scheme.ΓSpecIso (.of k)).inv ≫ j.appTop).hom))
  obtain ⟨b, rfl⟩ := (hy (𝟙 _) f₀ (𝟙 P₀) (.of_horiz_isIso ⟨by simp⟩)).exists_eq_smul two_ne_zero x
  rw [pullbackClass_smul, pullbackClass_comp, Category.comp_id] at hx
  have hb : b ≠ 0 := by
    rintro rfl
    obtain ⟨m, ⟨rfl, rfl⟩, -⟩ := hj.existsUnique t hg
    refine hne ((pullbackClass_cls_mul_mul j m hj.isLine e₀).symm.trans ?_)
    rw [← hx, zero_smul, pullbackClass_zero]
  obtain ⟨m, ⟨hm, rfl⟩, -⟩ := hj.existsUnique (q ≫ s) hq.isLine
  have sq := IsPullback.of_hasPullback f₀ s
  let π : X ⟶ Limits.pullback f₀ s := pullback.lift (m ≫ π₀) q (by rw [Category.assoc, hπ₀, hm])
  have hπ : π ≫ pullback.fst f₀ s = m ≫ π₀ := pullback.lift_fst _ _ _
  have hπ' : π ≫ pullback.snd f₀ s = q := pullback.lift_snd _ _ _
  have hz' := hz.comp m
  have hw' := hw.comp m
  rw [hm, ← hπ] at hz' hw'
  have hz'' := hz'.baseChange sq hπ'
  have hw'' := hw'.baseChange sq hπ'
  have := (L₀.baseChange sq).isIso_constantUnit_of_isSlope (ℓ := ℓ) hℓ s hq hπ' hz'' hw''
  have h₁ := (hy s _ _ sq).comp π hπ'
  rw [pullbackClass_comp, hπ, ← pullbackClass_comp] at h₁
  have h₂ : c.cls (q ≫ s) (v * h₀.map m.appTop * w) =
      b • pullbackClass m (pullbackClass π₀ y) := by
    rw [← pullbackClass_smul, hx, pullbackClass_cls_mul_mul j m hj.isLine e₀, hm]
    exact hc'.cls_mul_mul _ hq.isLine (map_mul_map_eq_one e₀ _) e
  exact h₂ ▸ h₁.smul hb

section Plane

variable {S X : Scheme.{u}} [IsLocallyNoetherian S] (s : S ⟶ Spec (.of k))
  {e g g' : Matrix ι ι Γ(S, ⊤)} {q : X ⟶ S} {f f' : Matrix ι ι Γ(X, ⊤)} (hg : IsLinePair e g g')
  (hq : IsLinePairScheme e q f f')

include hg hq

/-- The cohomology of the scheme of pairs of lines in a plane. -/
theorem isClassBasis : IsClassBasis q (c.cls (q ≫ s) f) := by
  refine isClassBasis_of_forall_exists fun x ↦ ?_
  obtain ⟨U, j, v, w, hj, hx, h₁, h₂⟩ := hg.exists_isOpenImmersion x
  have sq := IsPullback.of_hasPullback q j
  have hU := hq.of_isPullback sq
  refine ⟨U, _, j, _, _, hj, hx, sq, ?_⟩
  have : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
  have h₃ := hU.isLinePair
  rw [← h₂, Matrix.map_mul] at h₃
  have h₄ := isClassBasis_of_isUniversalLine hℓ hc hc' (j ≫ s) (hU.isUniversalLine h₁ h₂)
    (map_mul_map_eq_one h₁ (pullback.snd q j).appTop.hom)
  rw [c.pullbackClass_cls _ _ hq.isLinePair.isLine_left, ← Category.assoc, sq.w, Category.assoc]
  exact h₃.mul_mul_mul_mul ▸ h₄

end Plane

variable (hι : 3 ≤ Fintype.card ι)

include hι

/-- The classes of two complementary lines in a free module of rank two. -/
theorem cls_add_cls_eq_zero {h : Matrix (Fin 2) (Fin 2) Γ(T, ⊤)} (hh : IsLine h)
    {v : Matrix ι (Fin 2) Γ(T, ⊤)} {w : Matrix (Fin 2) ι Γ(T, ⊤)} (e : w * v = 1) :
    c.cls t (v * h * w) + c.cls t (v * (1 - h) * w) = 0 := by
  obtain ⟨v₀, v₁, w₀, w₁, d, hd, h₀₀, h₁₁, h₀₁, h₁₀, hv, hw⟩ := exists_freePlanes k hι
  obtain ⟨J, j, h₀, hj₁, _, hj⟩ := exists_isUniversalLine (Fin 2) (Spec (.of k))
  have : IsAffine J := isAffine_of_isAffineHom j
  have : IsLocallyNoetherian J := LocallyOfFiniteType.isLocallyNoetherian j
  let φ : k →+* Γ(J, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ j.appTop).hom
  have e₁₁ := map_mul_map_eq_one h₁₁ φ
  have hg := isLinePair_of_freePlanes (hd.map φ) hj.isLine (map_mul_map_eq_one h₀₀ φ) e₁₁
    (by rw [← Matrix.map_mul, h₀₁]) (by rw [← Matrix.map_mul, h₁₀])
  obtain ⟨X, q, f, f', -, hq⟩ := exists_isLinePairScheme J
    (v₀.map φ * h₀ * w₀.map φ + v₁.map φ * (1 - d.map φ) * w₁.map φ)
  obtain ⟨⟨a, b⟩, hab⟩ := ((isClassBasis hℓ hc hc' j hg hq).bijective (add_zero 2)).2
    (c.cls (q ≫ j) f')
  have hu := isClassBasis_of_isUniversalLine hℓ hc hc' (𝟙 _) hj (map_mul_map_eq_one h₀₀ φ)
  obtain ⟨β, rfl⟩ := hu.exists_eq_smul_id two_ne_zero b
  have key {T : Scheme.{u}} (y : T ⟶ J) {A B : Matrix ι ι Γ(T, ⊤)} (h : IsLinePair
      ((v₀.map φ * h₀ * w₀.map φ + v₁.map φ * (1 - d.map φ) * w₁.map φ).map y.appTop) A B) :
      c.cls (y ≫ j) B = pullbackClass y a + β • c.cls (y ≫ j) A := by
    obtain ⟨m, ⟨rfl, rfl, rfl⟩, -⟩ := hq.existsUnique y h
    have h₁ := congrArg (pullbackClass m) hab
    simp only [pullbackClass_smul, pullbackClass_one, ShiftedHom.smul_comp,
      ShiftedHom.mk₀_id_comp, pullbackClass_add, pullbackClass_comp,
      c.pullbackClass_cls _ _ hq.isLinePair.isLine_left,
      c.pullbackClass_cls _ _ hq.isLinePair.isLine_right, ← Category.assoc] at h₁
    exact h₁.symm
  have hB : c.cls j (v₁.map φ * (1 - d.map φ) * w₁.map φ) = 0 := by
    refine Eq.trans (congrArg _ ?_) (cls_constant j c
      ((hd.isLinePair h₁₁).isLine_right.map (Scheme.ΓSpecIso (.of k)).inv.hom))
    refine Eq.trans ?_ (Matrix.map_map (M := v₁ * (1 - d) * w₁)
      (f := (Scheme.ΓSpecIso (.of k)).inv.hom) (g := j.appTop)).symm
    change _ = (v₁ * (1 - d) * w₁).map φ
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_sub _ (map_sub φ),
      Matrix.map_one _ (map_zero φ) (map_one φ)]
  have h₁ := key (𝟙 J) (A := v₀.map φ * h₀ * w₀.map φ) (B := v₁.map φ * (1 - d.map φ) * w₁.map φ)
    (by simpa using hg)
  have h₂ := key (𝟙 J) (B := v₀.map φ * h₀ * w₀.map φ) (A := v₁.map φ * (1 - d.map φ) * w₁.map φ)
    (by simpa using hg.symm)
  rw [Category.comp_id] at hu
  rw [Category.id_comp, hB] at h₁ h₂
  rw [smul_zero, add_zero] at h₂
  rw [← h₂, ← one_smul (PadicAlgCl ℓ) (c.cls j (v₀.map φ * h₀ * w₀.map φ)), smul_smul, ← add_smul,
    mul_one] at h₁
  obtain rfl : β = -1 := by
    refine (eq_neg_of_add_eq_zero_right ?_)
    by_contra hβ
    exact hu.ne_zero ((smul_eq_zero_iff_right hβ).1 h₁.symm)
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := hj.existsUnique (𝟙 _) (hd.map (Scheme.ΓSpecIso (.of k)).inv.hom)
  have hφ {m n : Type} (M : Matrix m n k) : (M.map φ).map (j ≫ p).appTop = M.map φ := by
    change M.map ((Scheme.ΓSpecIso (.of k)).inv ≫ j.appTop ≫ (j ≫ p).appTop).hom = M.map φ
    rw [← Scheme.Hom.comp_appTop, Category.assoc, hp, Category.comp_id]
  have hφ' : h₀.map (j ≫ p).appTop = d.map φ := by
    rw [← map_map_appTop]
    exact congrArg (Matrix.map · j.appTop) hp'
  have h₃ := key (j ≫ p) (A := v₁.map φ * h₀ * w₁.map φ) (B := v₁.map φ * (1 - h₀) * w₁.map φ) (by
    have : (v₀.map φ * h₀ * w₀.map φ + v₁.map φ * (1 - d.map φ) * w₁.map φ).map (j ≫ p).appTop =
        v₁.map φ * w₁.map φ := by
      rw [Matrix.map_add _ (map_add (j ≫ p).appTop.hom), Matrix.map_mul, Matrix.map_mul,
        Matrix.map_mul, Matrix.map_mul, hφ, hφ, hφ, hφ, hφ',
        Matrix.map_sub _ (map_sub (j ≫ p).appTop.hom),
        Matrix.map_one _ (map_zero (j ≫ p).appTop.hom) (map_one (j ≫ p).appTop.hom), hφ]
      rw [← Matrix.map_mul, hv, Matrix.map_mul, Matrix.mul_assoc, ← Matrix.map_mul, hw,
        Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel,
        Matrix.mul_one]
    rw [this]
    exact hj.isLine.isLinePair e₁₁)
  rw [← pullbackClass_comp, show pullbackClass p a = 0 from
    constant_hom_shift_eq_zero ℓ two_ne_zero _, pullbackClass_zero, zero_add, Category.assoc, hp,
    Category.comp_id, neg_smul, one_smul] at h₃
  obtain ⟨m, ⟨rfl, rfl⟩, -⟩ := hj.existsUnique t hh
  have hm : 1 - h₀.map m.appTop = (1 - h₀).map m.appTop := by
    rw [Matrix.map_sub _ (map_sub m.appTop.hom),
      Matrix.map_one _ (map_zero m.appTop.hom) (map_one m.appTop.hom)]
  have hj' := hj.isLine.one_sub
  rw [hc'.cls_mul_mul (m ≫ j) hh (map_mul_map_eq_one h₁₁ _) e, hm,
    hc'.cls_mul_mul (m ≫ j) (hj'.map m.appTop.hom) (map_mul_map_eq_one h₁₁ _) e,
    ← pullbackClass_cls_mul_mul j m hj.isLine h₁₁, ← pullbackClass_cls_mul_mul j m hj' h₁₁,
    ← pullbackClass_add]
  exact (congrArg (pullbackClass m) (h₃ ▸ add_neg_cancel _)).trans (pullbackClass_zero m)

/-- The classes of two lines in a free plane. -/
theorem cls_add_cls_of_isLinePair {g g' : Matrix ι ι Γ(T, ⊤)} {v : Matrix ι (Fin 2) Γ(T, ⊤)}
    {w : Matrix (Fin 2) ι Γ(T, ⊤)} (e : w * v = 1) (h : IsLinePair (v * w) g g') :
    c.cls t g + c.cls t g' = 0 := by
  have h₁ := cls_add_cls_eq_zero t hℓ hc hc' hι h.isLine_mul_mul e
  have h₂ := h.mul_mul_mul_mul
  have h₃ : v * (1 - w * g * v) * w = g' := by
    rw [Matrix.mul_sub, Matrix.sub_mul, h₂, Matrix.mul_one, ← h.add_eq, add_sub_cancel_left]
  rwa [h₂, h₃] at h₁

/-- The sum of the classes of two lines in a plane comes from the base. -/
theorem exists_cls_add_cls {S X : Scheme.{u}} [IsLocallyNoetherian S] (s : S ⟶ Spec (.of k))
    {e g g' : Matrix ι ι Γ(S, ⊤)} {q : X ⟶ S} {f f' : Matrix ι ι Γ(X, ⊤)} (hg : IsLinePair e g g')
    (hq : IsLinePairScheme e q f f') : ∃ a : ShiftedHom (constant ℓ S) (constant ℓ S) (2 : ℤ),
      c.cls (q ≫ s) f + c.cls (q ≫ s) f' = pullbackClass q a := by
  obtain ⟨⟨a, b⟩, hab⟩ := ((isClassBasis hℓ hc hc' s hg hq).bijective (add_zero 2)).2
    (c.cls (q ≫ s) f + c.cls (q ≫ s) f')
  dsimp only at hab
  have hb : b = 0 := eq_zero_of_forall_exists fun x ↦ by
    obtain ⟨U, j, v, w, hj, hx, h₁, h₂⟩ := hg.exists_isOpenImmersion x
    refine ⟨U, j, hj, hx, ?_⟩
    have sq := IsPullback.of_hasPullback q j
    have hU := hq.of_isPullback sq
    have : IsLocallyNoetherian U := isLocallyNoetherian_of_isOpenImmersion j
    have hp := hU.isLinePair
    rw [← h₂, Matrix.map_mul] at hp
    have h₃ := congrArg (pullbackClass (pullback.fst q j)) hab
    rw [pullbackClass_add, pullbackClass_add, pullbackClass_mul, pullbackClass_comp,
      pullbackClass_comp, c.pullbackClass_cls _ _ hq.isLinePair.isLine_left,
      c.pullbackClass_cls _ _ hq.isLinePair.isLine_right, sq.w, ← Category.assoc, sq.w,
      Category.assoc, ← pullbackClass_comp, ← pullbackClass_comp,
      cls_add_cls_of_isLinePair _ hℓ hc hc' hι
        (map_mul_map_eq_one h₁ (pullback.snd q j).appTop.hom) hp] at h₃
    refine congrArg Prod.snd (((isClassBasis hℓ hc hc' (j ≫ s) (hg.map j.appTop.hom) hU).bijective
      (add_zero 2)).1 (a₁ := (pullbackClass j a, pullbackClass j b)) (a₂ := (0, 0)) (h₃.trans ?_))
    simp [pullbackClass_zero]
  refine ⟨a, hab.symm.trans ?_⟩
  rw [hb, pullbackClass_zero, ShiftedHom.zero_comp, add_zero]

end LineClass

end ComparisonTheorems.GeometricCanonicalBasis
