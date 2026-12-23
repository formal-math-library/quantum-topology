import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
import Mathlib.RingTheory.IsTensorProduct

/-!
# Coproducts of points and pushouts of algebras

In a prestack in groupoids, let `c` be a coproduct of a point `a₀` and a point `b`, and `c'` one
of `a₀` and a point `b'` under `b`.  Then the algebra of `c'` is the pushout of that of `c` along
the map of algebras from `b` to `b'`.

## Main results

* `DerivedGeometry.ClassicalPrestack.isPushout_map_of_coproduct`,
  `DerivedGeometry.ClassicalPrestack.algebraIsPushout_map_of_coproduct`: the pushout.
-/

noncomputable section

universe u

open CategoryTheory
open scoped TensorProduct

/-- A pushout square of algebras over `k`, as a pushout of algebras over its corner. -/
theorem CommAlgCat.algebraIsPushout_of_isPushout {k : Type u} [CommRing k]
    {A A' B B' : CommAlgCat.{u} k} {f : A ⟶ A'} {g : A ⟶ B} {i : A' ⟶ B'} {j : B ⟶ B'}
    (h : IsPushout f g i j) [Algebra A A'] [Algebra A B] [Algebra A' B'] [Algebra B B']
    [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B']
    (hf : algebraMap A A' = f.hom.toRingHom) (hg : algebraMap A B = g.hom.toRingHom)
    (hi : algebraMap A' B' = i.hom.toRingHom) (hj : algebraMap B B' = j.hom.toRingHom) :
    Algebra.IsPushout A A' B B' := by
  have : IsScalarTower k A A' :=
    IsScalarTower.of_algebraMap_eq fun r => ((congr($hf _)).trans (f.hom.commutes r)).symm
  have : IsScalarTower k A B :=
    IsScalarTower.of_algebraMap_eq fun r => ((congr($hg _)).trans (g.hom.commutes r)).symm
  let φ : A' ⊗[A] B →ₐ[A'] B' := Algebra.TensorProduct.lift (Algebra.ofId A' B')
    (IsScalarTower.toAlgHom A B B') fun _ _ => Commute.all _ _
  let P := CommAlgCat.of k (A' ⊗[A] B)
  let ι : A' ⟶ P := CommAlgCat.ofHom (Algebra.TensorProduct.includeLeft (S := k))
  let κ : B ⟶ P := CommAlgCat.ofHom (Algebra.TensorProduct.includeRight.restrictScalars k)
  have hc : f ≫ ι = g ≫ κ := by
    ext a
    change f.hom a ⊗ₜ[A] (1 : B) = (1 : A') ⊗ₜ[A] g.hom a
    rw [show f.hom a = algebraMap A A' a from (congr($hf a)).symm,
      show g.hom a = algebraMap A B a from (congr($hg a)).symm, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  let d := h.desc ι κ hc
  have hd₁ : ∀ x, d.hom (i.hom x) = x ⊗ₜ[A] (1 : B) := fun x =>
    congr($(h.inl_desc ι κ hc).hom x)
  have hd₂ : ∀ y, d.hom (j.hom y) = (1 : A') ⊗ₜ[A] y := fun y =>
    congr($(h.inr_desc ι κ hc).hom y)
  have hφ : ∀ x y, φ (x ⊗ₜ[A] y) = i.hom x * j.hom y := fun x y => by
    rw [Algebra.TensorProduct.lift_tmul]
    exact congrArg₂ (· * ·) congr($hi x) congr($hj y)
  have hdφ : ∀ z, d.hom (φ z) = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul x y =>
      rw [hφ, map_mul, hd₁, hd₂]
      exact (Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).trans (by rw [mul_one, one_mul])
    | add x y hx hy => simp only [map_add, hx, hy]
  let φk : A' ⊗[A] B →ₐ[k] B' := { φ.toRingHom with
    commutes' := fun r => by
      change φ (algebraMap k A' r ⊗ₜ[A] (1 : B)) = _
      rw [hφ, map_one, mul_one, i.hom.commutes] }
  have hφd : d ≫ (CommAlgCat.ofHom φk : P ⟶ B') = 𝟙 B' := h.hom_ext
    (by
      ext x
      change φ (d.hom (i.hom x)) = i.hom x
      rw [hd₁, hφ, map_one, mul_one])
    (by
      ext y
      change φ (d.hom (j.hom y)) = j.hom y
      rw [hd₂, hφ, map_one, one_mul])
  exact ⟨IsBaseChange.of_equiv (AlgEquiv.ofBijective φ
    ⟨Function.LeftInverse.injective hdφ, fun b => ⟨d.hom b, congr($(hφd).hom b)⟩⟩).toLinearEquiv
    fun y => (hφ 1 y).trans (by rw [map_one, one_mul]; exact congr($hj y).symm)⟩

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] (X : ClassicalPrestack k)

/-- **Coproducts with a fixed point carry maps of points to pushouts of algebras.** -/
theorem isPushout_map_of_coproduct {a₀ b b' c c' : X.obj} {m₀ : a₀ ⟶ c} {m₁ : b ⟶ c}
    {m₀' : a₀ ⟶ c'} {m₁' : b' ⟶ c'}
    (huniv : ∀ {y : X.obj} (f : a₀ ⟶ y) (g : b ⟶ y), ∃! s : c ⟶ y, m₀ ≫ s = f ∧ m₁ ≫ s = g)
    (huniv' : ∀ {y : X.obj} (f : a₀ ⟶ y) (g : b' ⟶ y), ∃! s : c' ⟶ y, m₀' ≫ s = f ∧ m₁' ≫ s = g)
    (t : b ⟶ b') (t₀ : c ⟶ c') (h₀ : m₀ ≫ t₀ = m₀') (h₁ : m₁ ≫ t₀ = t ≫ m₁') :
    IsPushout (X.p.map t) (X.p.map m₁) (X.p.map m₁') (X.p.map t₀) := by
  have key : ∀ {S : CommAlgCat.{u} k} (u : X.p.obj b' ⟶ S) (v : X.p.obj c ⟶ S),
      X.p.map t ≫ u = X.p.map m₁ ≫ v →
        ∃! d : X.p.obj c' ⟶ S, X.p.map m₁' ≫ d = u ∧ X.p.map t₀ ≫ d = v := by
    intro S u v huv
    obtain ⟨y, ν, e, hν⟩ := X.exists_lift_iso c v
    obtain ⟨χ, hχ, htχ⟩ := X.exists_factor t (m₁ ≫ ν) (u ≫ e.hom) (by
      rw [X.p.map_comp, hν, reassoc_of% huv])
    obtain ⟨s, ⟨hs₀, hs₁⟩, hsu⟩ := huniv' (m₀ ≫ ν) χ
    have hts : t₀ ≫ s = ν := (huniv (m₀ ≫ ν) (m₁ ≫ ν)).unique
      ⟨by rw [← Category.assoc, h₀, hs₀],
        by rw [← Category.assoc, h₁, Category.assoc, hs₁, htχ]⟩ ⟨rfl, rfl⟩
    refine ⟨X.p.map s ≫ e.inv, ⟨?_, ?_⟩, fun d ⟨hd₁, hd₂⟩ => ?_⟩
    · rw [← Category.assoc, ← X.p.map_comp, hs₁, hχ, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · rw [← Category.assoc, ← X.p.map_comp, hts, hν, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    · obtain ⟨y', s₀, e', hs₀'⟩ := X.exists_lift_iso c' d
      obtain ⟨r, hr, hrν⟩ := X.exists_factor (t₀ ≫ s₀) ν (e'.inv ≫ e.hom) (by
        rw [X.p.map_comp, hs₀', hν, ← hd₂]
        simp only [Category.assoc, Iso.hom_inv_id_assoc])
      have hs' : X.p.map (s₀ ≫ r) = d ≫ e.hom := by
        rw [X.p.map_comp, hs₀', hr, Category.assoc, Iso.hom_inv_id_assoc]
      have : m₁' ≫ s₀ ≫ r = χ := X.hom_ext_of_factor t
        (by rw [X.p.map_comp, hs', ← Category.assoc, hd₁, hχ])
        (by rw [htχ, ← hrν, ← reassoc_of% h₁, Category.assoc])
      rw [← hsu (s₀ ≫ r) ⟨by rw [← h₀, Category.assoc, ← hrν, Category.assoc], this⟩, hs',
        Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine ⟨⟨by rw [← X.p.map_comp, ← X.p.map_comp, h₁]⟩,
    ⟨Limits.PushoutCocone.isColimitAux' _ fun s => ?_⟩⟩
  refine ⟨(key s.inl s.inr s.condition).choose,
    (key s.inl s.inr s.condition).choose_spec.1.1,
    (key s.inl s.inr s.condition).choose_spec.1.2, fun {m} h₁' h₂' =>
    (key s.inl s.inr s.condition).choose_spec.2 m ⟨h₁', h₂'⟩⟩

/-- **Coproducts with a fixed point carry maps of points to base changes of algebras.** -/
theorem algebraIsPushout_map_of_coproduct {a₀ b b' c c' : X.obj} {m₀ : a₀ ⟶ c} {m₁ : b ⟶ c}
    {m₀' : a₀ ⟶ c'} {m₁' : b' ⟶ c'}
    (huniv : ∀ {y : X.obj} (f : a₀ ⟶ y) (g : b ⟶ y), ∃! s : c ⟶ y, m₀ ≫ s = f ∧ m₁ ≫ s = g)
    (huniv' : ∀ {y : X.obj} (f : a₀ ⟶ y) (g : b' ⟶ y), ∃! s : c' ⟶ y, m₀' ≫ s = f ∧ m₁' ≫ s = g)
    (t : b ⟶ b') (t₀ : c ⟶ c') (h₀ : m₀ ≫ t₀ = m₀') (h₁ : m₁ ≫ t₀ = t ≫ m₁')
    [Algebra (X.p.obj b) (X.p.obj b')] [Algebra (X.p.obj b) (X.p.obj c)]
    [Algebra (X.p.obj b') (X.p.obj c')] [Algebra (X.p.obj c) (X.p.obj c')]
    [Algebra (X.p.obj b) (X.p.obj c')] [IsScalarTower (X.p.obj b) (X.p.obj b') (X.p.obj c')]
    [IsScalarTower (X.p.obj b) (X.p.obj c) (X.p.obj c')]
    (hf : algebraMap (X.p.obj b) (X.p.obj b') = (X.p.map t).hom.toRingHom)
    (hg : algebraMap (X.p.obj b) (X.p.obj c) = (X.p.map m₁).hom.toRingHom)
    (hi : algebraMap (X.p.obj b') (X.p.obj c') = (X.p.map m₁').hom.toRingHom)
    (hj : algebraMap (X.p.obj c) (X.p.obj c') = (X.p.map t₀).hom.toRingHom) :
    Algebra.IsPushout (X.p.obj b) (X.p.obj b') (X.p.obj c) (X.p.obj c') :=
  CommAlgCat.algebraIsPushout_of_isPushout
    (isPushout_map_of_coproduct X huniv huniv' t t₀ h₀ h₁) hf hg hi hj

end DerivedGeometry.ClassicalPrestack

end
