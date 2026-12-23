import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClass.FirstOrder
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClass.LiftedPoints

/-!
# A bounding cochain of the obstruction cocycle splits the logarithmic differential

Let a point of the scheme over an algebra where a rational function is regular and one where its
inverse is regular have a common restriction.  On the first order thickenings of the three
algebras the obstruction cocycle of the standard projections vanishes except on one pair, where
it is the logarithmic differential of the function.  So a cochain bounding it writes that
differential as the difference of differentials of the two algebras plus an exact one.

## Main results

* `RankOne.exists_logDifferential_eq`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite TrivSqZeroExt IsNilpotent
open KaehlerDifferential (D)

noncomputable section

namespace RankOne

attribute [local instance] differentialsOpposite isCentralScalar_differentials
  isScalarTower_differentials

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Matrices

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The projection onto the line through `(1 : s)`. -/
abbrev regularMatrix (s : R) : Matrix (Fin 2) (Fin 2) R := !![1, s; 0, 0]

/-- The projection onto the line through `(v : 1)`. -/
abbrev inverseMatrix (v : R) : Matrix (Fin 2) (Fin 2) R := !![0, 0; v, 1]

/-- The first standard projection maps to the first standard projection. -/
theorem map_regularMatrix {F : Type u} [FunLike F R S] [RingHomClass F R S] (φ : F) (s : R) :
    (regularMatrix s).map φ = regularMatrix (φ s) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The second standard projection maps to the second standard projection. -/
theorem map_inverseMatrix {F : Type u} [FunLike F R S] [RingHomClass F R S] (φ : F) (v : R) :
    (inverseMatrix v).map φ = inverseMatrix (φ v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Traces of products of the first projections. -/
theorem trace_regularMatrix_mul (s t u : R) :
    (regularMatrix s * regularMatrix u).trace = 1 ∧
      (regularMatrix s * regularMatrix t * regularMatrix u).trace = 1 := by
  constructor <;> simp [Matrix.trace_fin_two]

/-- Traces of products of both projections. -/
theorem trace_inverseMatrix_mul (s t v w : R) :
    (regularMatrix s * inverseMatrix w).trace = s * w ∧
      (regularMatrix s * inverseMatrix v * inverseMatrix w).trace = s * w ∧
      (regularMatrix s * regularMatrix t * inverseMatrix w).trace = t * w := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.trace_fin_two]

end Matrices

section Thickening

variable {A : CommAlgCat.{u} k} [Algebra.FiniteType k A]
  (p : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X)

/-- An algebra with a point as a point of the de Rham space. -/
abbrev basePoint : CurvePoints X :=
  liftedPoint (A := A) A inferInstance (AlgHom.id k A) p

/-- Its first order thickening. -/
abbrev firstOrderPoint : CurvePoints X :=
  liftedPoint (A := A) (FirstOrder k A) finiteType_firstOrder (firstInclusion k A) p

end Thickening

variable {W₁ W₂ : X.left.Opens} {a : Γ(X.left, W₁)} {b : Γ(X.left, W₂)}

/-- Two maps of points with projections agree when their maps of algebras do. -/
theorem projected_hom_ext {x y : ProjectedPoints a b} {f g : x ⟶ y}
    (h : f.hom.1.hom.hom = g.hom.1.hom.hom) : f = g :=
  InducedCategory.hom_ext (CategoryOfElements.ext _ _ _ (ObjectProperty.hom_ext _
    (CommAlgCat.hom_ext h)))

variable [Algebra ℚ k] {A₁ A₂ A₃ : CommAlgCat.{u} k} [Algebra.FiniteType k A₁]
  [Algebra.FiniteType k A₂] [Algebra.FiniteType k A₃]
  {p₁ : (algSpec (CommRingCat.of k)).obj (op A₁) ⟶ X}
  {p₂ : (algSpec (CommRingCat.of k)).obj (op A₂) ⟶ X}
  {p₃ : (algSpec (CommRingCat.of k)).obj (op A₃) ⟶ X}
  {r₁ : A₁ ⟶ A₃} (hp₁ : (algSpec (CommRingCat.of k)).map r₁.op ≫ p₁ = p₃)
  {r₂ : A₂ ⟶ A₃} (hp₂ : (algSpec (CommRingCat.of k)).map r₂.op ≫ p₂ = p₃)
  {α : A₁} {β : A₂} (hαβ : r₁.hom α * r₂.hom β = 1)
  (hM₁ : IsLineProjection ((algPointMap p₁).app W₁ a) ((algPointMap p₁).app W₂ b)
    (spectrumGlobal (regularMatrix α)))
  (hM₂ : IsLineProjection ((algPointMap p₂).app W₁ a) ((algPointMap p₂).app W₂ b)
    (spectrumGlobal (inverseMatrix β)))
  (hM₃ : IsLineProjection ((algPointMap p₃).app W₁ a) ((algPointMap p₃).app W₂ b)
    (spectrumGlobal (regularMatrix (r₁.hom α))))

include hp₁ hp₂ hαβ hM₁ hM₂ hM₃ in
/-- **A cochain bounding the obstruction cocycle splits the logarithmic differential.** -/
theorem exists_logDifferential_eq
    {c : ∀ {x y z : ProjectedPoints a b}, (x ⟶ y) → (y ⟶ z) → (projectedAlgebras a b).obj z}
    (hc : ∀ {x y z : ProjectedPoints a b} (f : x ⟶ y) (g : y ⟶ z), IsNilpotent (c f g) ∧
      let _ : Algebra ℚ ((projectedAlgebras a b).obj z) :=
        Algebra.compHom _ (algebraMap ℚ k)
      exp (c f g) *
          (projection z * (projection x).map ((projectedAlgebras a b).map (f ≫ g)).hom).trace =
        (projection z * (projection y).map ((projectedAlgebras a b).map g).hom *
          (projection x).map ((projectedAlgebras a b).map (f ≫ g)).hom).trace)
    {t : ∀ {x y : ProjectedPoints a b}, (x ⟶ y) → (projectedAlgebras a b).obj y}
    (ht : ∀ {x y z : ProjectedPoints a b} (f : x ⟶ y) (g : y ⟶ z),
      c f g = ((projectedAlgebras a b).map g).hom (t f) - t (f ≫ g) + t g) :
    ∃ (ω₁ : Ω[A₁⁄k]) (ω₂ : Ω[A₂⁄k]) (g : A₃), r₁.hom α • D k A₃ (r₂.hom β) =
      differentialMap r₂.hom ω₂ - differentialMap r₁.hom ω₁ + D k A₃ g := by
  have d₁ : (regularMatrix α).trace = 1 ∧ (regularMatrix α).det = 0 := by
    simp [Matrix.trace_fin_two]
  have d₂ : (inverseMatrix β).trace = 1 ∧ (inverseMatrix β).det = 0 := by
    simp [Matrix.trace_fin_two]
  have d₃ : (regularMatrix (r₁.hom α)).trace = 1 ∧ (regularMatrix (r₁.hom α)).det = 0 := by
    simp [Matrix.trace_fin_two]
  let T₁ : ProjectedPoints a b :=
    ⟨basePoint p₁, _, isPointProjection_liftedPoint d₁.1 d₁.2 hM₁⟩
  let J₁ : ProjectedPoints a b :=
    ⟨firstOrderPoint p₁, _, isPointProjection_liftedPoint d₁.1 d₁.2 hM₁⟩
  let T₂ : ProjectedPoints a b :=
    ⟨basePoint p₂, _, isPointProjection_liftedPoint d₂.1 d₂.2 hM₂⟩
  let J₂ : ProjectedPoints a b :=
    ⟨firstOrderPoint p₂, _, isPointProjection_liftedPoint d₂.1 d₂.2 hM₂⟩
  let T₃ : ProjectedPoints a b :=
    ⟨basePoint p₃, _, isPointProjection_liftedPoint d₃.1 d₃.2 hM₃⟩
  let J₃ : ProjectedPoints a b :=
    ⟨firstOrderPoint p₃, _, isPointProjection_liftedPoint d₃.1 d₃.2 hM₃⟩
  have hinr : ∀ {A : CommAlgCat.{u} k} (w : Ω[A⁄k]),
      IsNilpotent (inr w : FirstOrder k A) := fun w => ⟨2, by rw [sq, inr_mul_inr]⟩
  have hid : ∀ {A : CommAlgCat.{u} k} (p : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X),
      (algSpec (CommRingCat.of k)).map (𝟙 A).op ≫ p = p := fun p => by
    rw [op_id, CategoryTheory.Functor.map_id, Category.id_comp]
  let i₁ : T₁ ⟶ J₁ := InducedCategory.homMk <|
    liftedHom (firstInclusion k A₁) (𝟙 A₁) (hid p₁) fun x => ⟨1, by simp⟩
  let i₂ : T₁ ⟶ J₁ := InducedCategory.homMk <|
    liftedHom (secondInclusion k A₁) (𝟙 A₁) (hid p₁) fun x => by
      simpa [secondInclusion_apply] using hinr (D k A₁ x)
  let i₁' : T₂ ⟶ J₂ := InducedCategory.homMk <|
    liftedHom (firstInclusion k A₂) (𝟙 A₂) (hid p₂) fun x => ⟨1, by simp⟩
  let i₂' : T₂ ⟶ J₂ := InducedCategory.homMk <|
    liftedHom (secondInclusion k A₂) (𝟙 A₂) (hid p₂) fun x => by
      simpa [secondInclusion_apply] using hinr (D k A₂ x)
  let j₁ : T₃ ⟶ J₃ := InducedCategory.homMk <|
    liftedHom (firstInclusion k A₃) (𝟙 A₃) (hid p₃) fun x => ⟨1, by simp⟩
  let j₂ : T₃ ⟶ J₃ := InducedCategory.homMk <|
    liftedHom (secondInclusion k A₃) (𝟙 A₃) (hid p₃) fun x => by
      simpa [secondInclusion_apply] using hinr (D k A₃ x)
  let ρ₁ : T₁ ⟶ T₃ := InducedCategory.homMk <|
    liftedHom r₁.hom r₁ hp₁ fun x => ⟨1, by simp⟩
  let ρ₂ : T₂ ⟶ T₃ := InducedCategory.homMk <|
    liftedHom r₂.hom r₂ hp₂ fun x => ⟨1, by simp⟩
  let h₁ : J₁ ⟶ J₃ := InducedCategory.homMk <|
    liftedHom (firstOrderMap r₁.hom) r₁ hp₁ fun x =>
      ⟨1, by rw [firstOrderMap_firstInclusion, sub_self, pow_one]⟩
  let h₂ : J₂ ⟶ J₃ := InducedCategory.homMk <|
    liftedHom (firstOrderMap r₂.hom) r₂ hp₂ fun x =>
      ⟨1, by rw [firstOrderMap_firstInclusion, sub_self, pow_one]⟩
  have e₁₁ : i₁ ≫ h₁ = ρ₁ ≫ j₁ :=
    projected_hom_ext (AlgHom.ext (firstOrderMap_firstInclusion r₁.hom))
  have e₁₂ : i₂ ≫ h₁ = ρ₁ ≫ j₂ :=
    projected_hom_ext (AlgHom.ext (firstOrderMap_secondInclusion r₁.hom))
  have e₂₁ : i₁' ≫ h₂ = ρ₂ ≫ j₁ :=
    projected_hom_ext (AlgHom.ext (firstOrderMap_firstInclusion r₂.hom))
  have e₂₂ : i₂' ≫ h₂ = ρ₂ ≫ j₂ :=
    projected_hom_ext (AlgHom.ext (firstOrderMap_secondInclusion r₂.hom))
  let algQ : Algebra ℚ (FirstOrder k A₃) :=
    Algebra.compHom _ (algebraMap ℚ k)
  -- the cocycle on pairs landing in the thickening of the common restriction
  have hzero : ∀ {x y : ProjectedPoints a b} (f : x ⟶ y) (g : y ⟶ J₃) (τ : FirstOrder k A₃),
      IsUnit τ →
      (projection J₃ * (projection x).map ((projectedAlgebras a b).map (f ≫ g)).hom).trace = τ →
      (projection J₃ * (projection y).map ((projectedAlgebras a b).map g).hom *
          (projection x).map ((projectedAlgebras a b).map (f ≫ g)).hom).trace = τ →
      c f g = 0 := by
    intro x y f g τ hτ hden hnum
    obtain ⟨hn, h⟩ := hc f g
    rw [hden, hnum] at h
    exact exp_injOn (A := FirstOrder k A₃) hn IsNilpotent.zero
      ((hτ.mul_right_cancel (h.trans (one_mul τ).symm)).trans
        (IsNilpotent.exp_zero (A := FirstOrder k A₃)).symm)
  let x₁ : FirstOrder k A₃ := firstInclusion k A₃ (r₁.hom α)
  have hP : projection J₃ = regularMatrix x₁ := map_regularMatrix (firstInclusion k A₃) _
  -- first square
  have hreg : ∀ {x y : ProjectedPoints a b} (f : x ⟶ y) (g : y ⟶ J₃)
      (s u : FirstOrder k A₃),
      (projection y).map ((projectedAlgebras a b).map g).hom = regularMatrix s →
      (projection x).map ((projectedAlgebras a b).map (f ≫ g)).hom = regularMatrix u →
      c f g = 0 := fun f g s u hy hx => hzero f g 1 isUnit_one
        (by rw [hP, hx]; exact (trace_regularMatrix_mul x₁ s u).1)
        (by rw [hP, hy, hx]; exact (trace_regularMatrix_mul x₁ s u).2)
  have hmm : ∀ {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] (φ : R → S) (ψ : S → T)
      (M : Matrix (Fin 2) (Fin 2) R), (M.map φ).map ψ = M.map (ψ ∘ φ) := fun φ ψ M => rfl
  have z₁ : ∀ (i : T₁ ⟶ J₁), c i h₁ = 0 := fun i =>
    hreg i h₁ _ _ (by
      change (((regularMatrix α).map (firstInclusion k A₁)).map (firstOrderMap r₁.hom)) = _
      rw [map_regularMatrix, map_regularMatrix]) (by
      change ((regularMatrix α).map (AlgHom.id k A₁)).map
        ((firstOrderMap r₁.hom).comp i.hom.1.hom.hom) = _
      rw [map_regularMatrix, map_regularMatrix])
  have z₁' : ∀ (j : T₃ ⟶ J₃), c ρ₁ j = 0 := fun j =>
    hreg ρ₁ j _ _ (by
      change ((regularMatrix (r₁.hom α)).map (AlgHom.id k A₃)).map j.hom.1.hom.hom = _
      rw [map_regularMatrix, map_regularMatrix]) (by
      change ((regularMatrix α).map (AlgHom.id k A₁)).map (j.hom.1.hom.hom.comp r₁.hom) = _
      rw [map_regularMatrix, map_regularMatrix])
  -- second square
  have hu : IsUnit (r₁.hom α) := IsUnit.of_mul_eq_one _ hαβ
  have hu' : IsUnit (r₂.hom β) := IsUnit.of_mul_eq_one_right _ hαβ
  have hinv : ∀ φ : A₂ →ₐ[k] FirstOrder k A₃, (∀ x, (φ x).fst = r₂.hom x) →
      IsUnit (x₁ * φ β) := fun φ hφ => by
    rw [isUnit_iff_isUnit_fst, fst_mul, hφ]
    simp [x₁, hu, hu']
  have z₂ : ∀ (i : T₂ ⟶ J₂), (∀ x, (i.hom.1.hom.hom x).fst = x) → c i h₂ = 0 := fun i hi => by
    have hy : (projection J₂).map ((projectedAlgebras a b).map h₂).hom =
        inverseMatrix (firstOrderMap r₂.hom (firstInclusion k A₂ β)) := by
      change (((inverseMatrix β).map (firstInclusion k A₂)).map (firstOrderMap r₂.hom)) = _
      rw [map_inverseMatrix, map_inverseMatrix]
    have hx : (projection T₂).map ((projectedAlgebras a b).map (i ≫ h₂)).hom =
        inverseMatrix (((firstOrderMap r₂.hom).comp i.hom.1.hom.hom) β) := by
      change ((inverseMatrix β).map (AlgHom.id k A₂)).map
        ((firstOrderMap r₂.hom).comp i.hom.1.hom.hom) = _
      rw [map_inverseMatrix, map_inverseMatrix]
      rfl
    refine hzero i h₂ _ (hinv ((firstOrderMap r₂.hom).comp i.hom.1.hom.hom) fun x => ?_)
      (by rw [hP, hx]; exact (trace_inverseMatrix_mul x₁ 0 0 _).1)
      (by rw [hP, hy, hx]; exact (trace_inverseMatrix_mul x₁ 0 _ _).2.1)
    simp [firstOrderMap, hi]
  have hone : x₁ * firstInclusion k A₃ (r₂.hom β) = 1 :=
    (map_mul _ _ _).symm.trans ((congrArg _ hαβ).trans (map_one _))
  have z₂' : c ρ₂ j₁ = 0 := by
    have hy : (projection T₃).map ((projectedAlgebras a b).map j₁).hom = regularMatrix x₁ := by
      change ((regularMatrix (r₁.hom α)).map (AlgHom.id k A₃)).map (firstInclusion k A₃) = _
      rw [map_regularMatrix, map_regularMatrix]
      rfl
    have hx : (projection T₂).map ((projectedAlgebras a b).map (ρ₂ ≫ j₁)).hom =
        inverseMatrix (firstInclusion k A₃ (r₂.hom β)) := by
      change ((inverseMatrix β).map (AlgHom.id k A₂)).map
        ((firstInclusion k A₃).comp r₂.hom) = _
      rw [map_inverseMatrix, map_inverseMatrix]
      rfl
    exact hzero ρ₂ j₁ 1 isUnit_one
      ((congrArg Matrix.trace (congrArg₂ (· * ·) hP hx)).trans
        ((trace_inverseMatrix_mul x₁ 0 0 _).1.trans hone))
      ((congrArg Matrix.trace (congrArg₂ (· * ·) (congrArg₂ (· * ·) hP hy) hx)).trans
        ((trace_inverseMatrix_mul x₁ x₁ 0 _).2.2.trans hone))
  let ε : FirstOrder k A₃ := inr (r₁.hom α • D k A₃ (r₂.hom β))
  have hval : c ρ₂ j₂ = -ε := by
    have hy : (projection T₃).map ((projectedAlgebras a b).map j₂).hom =
        regularMatrix (secondInclusion k A₃ (r₁.hom α)) := by
      change ((regularMatrix (r₁.hom α)).map (AlgHom.id k A₃)).map (secondInclusion k A₃) = _
      rw [map_regularMatrix, map_regularMatrix]
      rfl
    have hx : (projection T₂).map ((projectedAlgebras a b).map (ρ₂ ≫ j₂)).hom =
        inverseMatrix (secondInclusion k A₃ (r₂.hom β)) := by
      change ((inverseMatrix β).map (AlgHom.id k A₂)).map
        ((secondInclusion k A₃).comp r₂.hom) = _
      rw [map_inverseMatrix, map_inverseMatrix]
      rfl
    obtain ⟨hn, h⟩ := hc ρ₂ j₂
    have hd : (projection J₃ *
        (projection T₂).map ((projectedAlgebras a b).map (ρ₂ ≫ j₂)).hom).trace =
          x₁ * secondInclusion k A₃ (r₂.hom β) :=
      (congrArg Matrix.trace (congrArg₂ (· * ·) hP hx)).trans
        (trace_inverseMatrix_mul x₁ 0 0 _).1
    have hn₁ : (projection J₃ * (projection T₃).map ((projectedAlgebras a b).map j₂).hom *
        (projection T₂).map ((projectedAlgebras a b).map (ρ₂ ≫ j₂)).hom).trace =
          (1 : FirstOrder k A₃) :=
      (congrArg Matrix.trace (congrArg₂ (· * ·) (congrArg₂ (· * ·) hP hy) hx)).trans
        ((trace_inverseMatrix_mul x₁ _ 0 _).2.2.trans
          ((map_mul _ _ _).symm.trans ((congrArg _ hαβ).trans (map_one _))))
    rw [hd, hn₁] at h
    have hε : ε ^ 2 = 0 := by rw [sq, inr_mul_inr]
    have hxy : x₁ * secondInclusion k A₃ (r₂.hom β) = 1 + ε :=
      TrivSqZeroExt.ext (by simp [x₁, ε, secondInclusion_apply, hαβ])
        (by simp [x₁, ε, secondInclusion_apply])
    rw [hxy, ← exp_eq_one_add hε] at h
    refine exp_injOn (A := FirstOrder k A₃) hn ⟨2, by rw [neg_sq, hε]⟩ ?_
    refine (IsNilpotent.isUnit_exp ⟨2, hε⟩).mul_right_cancel (h.trans ?_)
    exact (exp_neg_mul_exp_self (a := ε) ⟨2, hε⟩).symm
  have s₁ := coboundary_square (B := projectedAlgebras a b) ht e₁₁ e₁₂
  rw [z₁, z₁, z₁', z₁'] at s₁
  have s₂ := coboundary_square (B := projectedAlgebras a b) ht e₂₁ e₂₂
  rw [z₂ i₁' (fun x => fst_inl Ω[A₂⁄k] x), z₂ i₂' (fun x => by
    change (inl x + inr (D k A₂ x) : FirstOrder k A₂).fst = x
    simp), z₂', hval] at s₂
  let u₁ : FirstOrder k A₁ := t i₂ - t i₁
  let u₂ : FirstOrder k A₂ := t i₂' - t i₁'
  let g₁ : A₃ := t ρ₁
  let g₂ : A₃ := t ρ₂
  let w₃ : FirstOrder k A₃ := t j₂ - t j₁
  have q₁ : (0 : FirstOrder k A₃) = firstOrderMap r₁.hom u₁ -
      (secondInclusion k A₃ g₁ - firstInclusion k A₃ g₁) - w₃ :=
    (by simp : (0 : FirstOrder k A₃) = 0 - 0 - (0 - 0)).trans s₁
  have q₂ : ε = firstOrderMap r₂.hom u₂ -
      (secondInclusion k A₃ g₂ - firstInclusion k A₃ g₂) - w₃ :=
    (by simp : ε = 0 - 0 - (-ε - 0)).trans s₂
  refine ⟨u₁.snd, u₂.snd, g₁ - g₂, ?_⟩
  have t₁ := congrArg TrivSqZeroExt.snd q₁
  have t₂ := congrArg TrivSqZeroExt.snd q₂
  simp only [ε, snd_inr, TrivSqZeroExt.snd_zero, TrivSqZeroExt.snd_sub, snd_firstOrderMap,
    secondInclusion_apply, inlAlgHom_apply, TrivSqZeroExt.snd_add, snd_inl, zero_add,
    sub_zero] at t₁ t₂
  have e : w₃.snd = differentialMap r₁.hom u₁.snd - D k A₃ g₁ := (sub_eq_zero.1 t₁.symm).symm
  rw [t₂, e, map_sub]
  abel

end RankOne

end
