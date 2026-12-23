import Canon.InfinityCat.DeltaCut
import Canon.Lemmas.CategoryTheory.FiberedCategory.PullbackFunctor
import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalActionDual
import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy
import Canon.Lemmas.InfinityCat.Operators.Basic

/-!
# Words over the cut functor

Let `𝒜` be the pullback of a category of operators `P : E ⥤ Fin_*` along the cut functor from
`Δᵒᵖ`, the situation of the homotopy categories of a symmetric monoidal infinity-category and of
its underlying monoidal one.  Objects over `[n]` are words for the action on left-tensored
categories, and arrows of `E` over the images of maps of `Δ` that keep both ends give morphisms of
words.

## Main definitions and results

* `InfinityCat.DualWords.word`: the word of an object over `[n]`.
* `InfinityCat.DualWords.lift`: the arrow of `𝒜` given by one of `E` over a map of `Δ`.
* `InfinityCat.DualWords.valueMap_triangle`: when a composite of actions of words is an identity.
* `InfinityCat.DualWords.exists_pairMap`, `InfinityCat.DualWords.exists_tripleMap`: arrows into
  tuples from their components.
-/

universe u v w w'

open CategoryTheory Simplicial Opposite
open CategoryTheory.SegalAction
open InfinityCat.HomotopyAction (ordinal vertexHom IsLastVertex)

namespace InfinityCat.DualWords

/-- The arrow of `Δᵒᵖ` of a map of `Δ`. -/
abbrev ordHom {m n : ℕ} (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) : ordinal.{u} m ⟶ ordinal n :=
  Quiver.Hom.op (show DeltaN.of.{u} (fun _ : Fin 1 => ⦋n⦌) ⟶ DeltaN.of fun _ => ⦋m⦌ from
    fun _ => g)

/-- A map of `Δ` carries the vertices. -/
theorem ordHom_comp_vertexHom {m n : ℕ} (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) (i : Fin (n + 1)) :
    ordHom.{u} g ≫ vertexHom n i = vertexHom m (g.toOrderHom i) :=
  congrArg ordHom (SimplexCategory.const_comp ⦋0⦌ g i)

variable {𝒜 : Type w} [Category.{v} 𝒜] {q : 𝒜 ⥤ (DeltaN.{u} 1)ᵒᵖ}

/-- The word of an object over `[n]`: the first and the last vertex. -/
def word {n : ℕ} (a : 𝒜) (ha : q.obj a = ordinal n) : Word q (ordinal 0) IsLastVertex where
  obj := a
  s := eqToHom ha ≫ vertexHom.{u} n 0
  t := eqToHom ha ≫ vertexHom.{u} n (Fin.last n)
  mem := by
    refine ⟨n, ?_⟩
    generalize q.obj a = d at ha
    subst ha
    rw [eqToHom_refl, Category.id_comp]

/-- An arrow over a map of `Δ`, followed by a vertex. -/
theorem map_comp_vertex {m n : ℕ} {a b : 𝒜} (ha : q.obj a = ordinal m) (hb : q.obj b = ordinal n)
    (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) (φ : a ⟶ b) [q.IsHomLift (ordHom g) φ]
    (i : Fin (n + 1)) :
    q.map φ ≫ eqToHom hb ≫ vertexHom n i = eqToHom ha ≫ vertexHom m (g.toOrderHom i) := by
  rw [IsHomLift.fac' q (ordHom g) φ, Category.assoc, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, ordHom_comp_vertexHom]

/-- An arrow over a map of `Δ` that keeps both ends is a morphism of words. -/
def wordHom {m n : ℕ} {a b : 𝒜} (ha : q.obj a = ordinal m) (hb : q.obj b = ordinal n)
    (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) (φ : a ⟶ b) [q.IsHomLift (ordHom g) φ]
    (h₀ : g.toOrderHom 0 = 0) (h₁ : g.toOrderHom (Fin.last n) = Fin.last m) :
    word a ha ⟶ word b hb where
  hom := φ
  comp_s := (map_comp_vertex ha hb g φ 0).trans (by rw [h₀]; rfl)
  comp_t := (map_comp_vertex ha hb g φ (Fin.last n)).trans (by rw [h₁]; rfl)

/-- An arrow that is strongly cocartesian over some arrow is so over its image. -/
theorem isStronglyCocartesian_map_self {R S : (DeltaN.{u} 1)ᵒᵖ} (f : R ⟶ S) {a b : 𝒜} (φ : a ⟶ b)
    [h : q.IsStronglyCocartesian f φ] : q.IsStronglyCocartesian (q.map φ) φ := by
  subst_hom_lift q f φ
  exact h

/-- Two cocartesian arrows over maps of `Δ` that share an end give a cut of words. -/
def wordCut {l m n : ℕ} {a b c : 𝒜} (ha : q.obj a = ordinal l) (hb : q.obj b = ordinal m)
    (hc : q.obj c = ordinal n) (g₁ : (⦋m⦌ : SimplexCategory) ⟶ ⦋l⦌)
    (g₂ : (⦋n⦌ : SimplexCategory) ⟶ ⦋l⦌) (φ₁ : a ⟶ b) (φ₂ : a ⟶ c)
    (h₁ : q.IsStronglyCocartesian (ordHom g₁) φ₁) (h₂ : q.IsStronglyCocartesian (ordHom g₂) φ₂)
    (e₀ : g₁.toOrderHom 0 = 0) (e₁ : g₁.toOrderHom (Fin.last m) = g₂.toOrderHom 0)
    (e₂ : g₂.toOrderHom (Fin.last n) = Fin.last l) : Cut (word a ha) (word b hb) (word c hc) where
  left := φ₁
  right := φ₂
  left_s := (map_comp_vertex ha hb g₁ φ₁ 0).trans (by rw [e₀]; rfl)
  left_t := (map_comp_vertex ha hb g₁ φ₁ (Fin.last m)).trans
    (by rw [e₁]; exact (map_comp_vertex ha hc g₂ φ₂ 0).symm)
  right_t := (map_comp_vertex ha hc g₂ φ₂ (Fin.last n)).trans (by rw [e₂]; rfl)
  cocartesian_left := isStronglyCocartesian_map_self (ordHom g₁) φ₁
  cocartesian_right := isStronglyCocartesian_map_self (ordHom g₂) φ₂

section Pullback

variable {E : Type w'} [Category.{v} E] {P : E ⥤ FinPtd.{u}} {Φ : 𝒜 ⥤ E}
  (hΦ : IsPullbackFunctor Φ q (DeltaN.cut.{u} 1) P)

/-- The arrow of `𝒜` given by an arrow of `E` over a map of `Δ`. -/
noncomputable def lift {m n : ℕ} {a b : 𝒜} (ha : q.obj a = ordinal m) (hb : q.obj b = ordinal n)
    (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) (ψ : Φ.obj a ⟶ Φ.obj b)
    (hψ : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom g)) ψ) : a ⟶ b :=
  (hΦ.existsUnique_hom (ordHom g) ha hb ψ hψ).exists.choose

section Lift

variable {m n : ℕ} {a b : 𝒜} (ha : q.obj a = ordinal m) (hb : q.obj b = ordinal n)
  (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) (ψ : Φ.obj a ⟶ Φ.obj b)
  (hψ : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom g)) ψ)

instance isHomLift_lift : q.IsHomLift (ordHom g) (lift hΦ ha hb g ψ hψ) :=
  (hΦ.existsUnique_hom (ordHom g) ha hb ψ hψ).exists.choose_spec.1

@[simp]
theorem map_lift : Φ.map (lift hΦ ha hb g ψ hψ) = ψ :=
  (hΦ.existsUnique_hom (ordHom g) ha hb ψ hψ).exists.choose_spec.2

/-- The arrow given by a strongly cocartesian one is strongly cocartesian. -/
theorem isStronglyCocartesian_lift
    (h : P.IsStronglyCocartesian ((DeltaN.cut.{u} 1).map (ordHom g)) ψ) :
    q.IsStronglyCocartesian (ordHom g) (lift hΦ ha hb g ψ hψ) :=
  hΦ.isStronglyCocartesian _ _ inferInstance (by rwa [map_lift])

end Lift

include hΦ in
/-- The arrow given by an identity is the identity. -/
theorem lift_id {n : ℕ} {a : 𝒜} (ha : q.obj a = ordinal n)
    (h : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom (𝟙 (⦋n⦌ : SimplexCategory)))) (𝟙 (Φ.obj a))) :
    lift hΦ ha ha (𝟙 ⦋n⦌) (𝟙 (Φ.obj a)) h = 𝟙 a :=
  hΦ.hom_ext (ordHom (𝟙 (⦋n⦌ : SimplexCategory))) inferInstance (IsHomLift.id ha)
    (by rw [map_lift, Φ.map_id])

/-- Composites of arrows given by arrows of `E` agree when both components do. -/
theorem lift_comp_eq {k l m n : ℕ} {a b b' c : 𝒜} (ha : q.obj a = ordinal k)
    (hb : q.obj b = ordinal l) (hb' : q.obj b' = ordinal m) (hc : q.obj c = ordinal n)
    {g₁ : (⦋l⦌ : SimplexCategory) ⟶ ⦋k⦌} {g₂ : (⦋n⦌ : SimplexCategory) ⟶ ⦋l⦌}
    {g₁' : (⦋m⦌ : SimplexCategory) ⟶ ⦋k⦌} {g₂' : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌}
    {ψ₁ : Φ.obj a ⟶ Φ.obj b} {ψ₂ : Φ.obj b ⟶ Φ.obj c} {ψ₁' : Φ.obj a ⟶ Φ.obj b'}
    {ψ₂' : Φ.obj b' ⟶ Φ.obj c} (h₁ : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom g₁)) ψ₁)
    (h₂ : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom g₂)) ψ₂)
    (h₁' : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom g₁')) ψ₁')
    (h₂' : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom g₂')) ψ₂')
    (hg : g₂ ≫ g₁ = g₂' ≫ g₁') (e : ψ₁ ≫ ψ₂ = ψ₁' ≫ ψ₂') :
    lift hΦ ha hb g₁ ψ₁ h₁ ≫ lift hΦ hb hc g₂ ψ₂ h₂ =
      lift hΦ ha hb' g₁' ψ₁' h₁' ≫ lift hΦ hb' hc g₂' ψ₂' h₂' := by
  refine hΦ.hom_ext (ordHom g₁ ≫ ordHom g₂) inferInstance ?_
    (by simp only [Φ.map_comp, map_lift, e])
  rw [show ordHom.{u} g₁ ≫ ordHom g₂ = ordHom g₁' ≫ ordHom g₂' from congrArg ordHom hg]
  infer_instance

/-- A composite of arrows given by arrows of `E` is the identity when both components are. -/
theorem lift_comp_eq_id {m n : ℕ} {a b : 𝒜} (ha : q.obj a = ordinal m) (hb : q.obj b = ordinal n)
    {g₁ : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌} {g₂ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌}
    {ψ₁ : Φ.obj a ⟶ Φ.obj b} {ψ₂ : Φ.obj b ⟶ Φ.obj a}
    (h₁ : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom g₁)) ψ₁)
    (h₂ : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom g₂)) ψ₂)
    (hg : g₂ ≫ g₁ = 𝟙 ⦋m⦌) (e : ψ₁ ≫ ψ₂ = 𝟙 _) :
    lift hΦ ha hb g₁ ψ₁ h₁ ≫ lift hΦ hb ha g₂ ψ₂ h₂ = 𝟙 a := by
  refine hΦ.hom_ext (ordHom g₁ ≫ ordHom g₂) inferInstance ?_
    (by simp only [Φ.map_comp, map_lift, e, Φ.map_id])
  rw [show ordHom.{u} g₁ ≫ ordHom g₂ = 𝟙 (ordinal m) from congrArg ordHom hg]
  exact IsHomLift.id ha

/-- A composite of arrows given by arrows of `E` is given by the composite. -/
theorem lift_comp {k l n : ℕ} {a b c : 𝒜} (ha : q.obj a = ordinal k) (hb : q.obj b = ordinal l)
    (hc : q.obj c = ordinal n) {g₁ : (⦋l⦌ : SimplexCategory) ⟶ ⦋k⦌}
    {g₂ : (⦋n⦌ : SimplexCategory) ⟶ ⦋l⦌} {g : (⦋n⦌ : SimplexCategory) ⟶ ⦋k⦌}
    {ψ₁ : Φ.obj a ⟶ Φ.obj b} {ψ₂ : Φ.obj b ⟶ Φ.obj c} {ψ : Φ.obj a ⟶ Φ.obj c}
    (h₁ : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom g₁)) ψ₁)
    (h₂ : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom g₂)) ψ₂)
    (h : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom g)) ψ)
    (hg : g₂ ≫ g₁ = g) (e : ψ₁ ≫ ψ₂ = ψ) :
    lift hΦ ha hb g₁ ψ₁ h₁ ≫ lift hΦ hb hc g₂ ψ₂ h₂ = lift hΦ ha hc g ψ h := by
  refine hΦ.hom_ext (ordHom g₁ ≫ ordHom g₂) inferInstance ?_
    (by simp only [Φ.map_comp, map_lift, e])
  rw [show ordHom.{u} g₁ ≫ ordHom g₂ = ordHom g from congrArg ordHom hg]
  infer_instance

/-- The morphism of words given by an arrow of `E` over a map of `Δ` that keeps both ends. -/
noncomputable def liftHom {m n : ℕ} {a b : 𝒜} (ha : q.obj a = ordinal m) (hb : q.obj b = ordinal n)
    (g : (⦋n⦌ : SimplexCategory) ⟶ ⦋m⦌) (ψ : Φ.obj a ⟶ Φ.obj b)
    (hψ : P.IsHomLift ((DeltaN.cut.{u} 1).map (ordHom g)) ψ) (h₀ : g.toOrderHom 0 = 0)
    (h₁ : g.toOrderHom (Fin.last n) = Fin.last m) : word a ha ⟶ word b hb :=
  wordHom ha hb g (lift hΦ ha hb g ψ hψ) h₀ h₁

end Pullback

section Triangle

variable {𝒳 : Type w'} [Category.{v} 𝒳] {r : 𝒳 ⥤ 𝒜} {o : (DeltaN.{u} 1)ᵒᵖ}
  {T : ∀ ⦃d : (DeltaN.{u} 1)ᵒᵖ⦄, (d ⟶ o) → Prop} (hr : IsTensored q r o T)

/-- A composite of actions of morphisms of words as in a triangle identity is an identity. -/
theorem valueMap_triangle {A X U V : Word q o T} {κ : A ⟶ U} {μ : X ⟶ U} {ν : X ⟶ V}
    {υ : A ⟶ V} {k : U ⟶ A} {l : V ⟶ A} (hκ : κ ≫ k = 𝟙 A) (hυ : υ ≫ l = 𝟙 A)
    (h : μ ≫ k = ν ≫ l) (m : (r ⋙ q).Fiber o) [IsIso (valueMap hr μ (𝟙 m))]
    [IsIso (valueMap hr υ (𝟙 m))] :
    valueMap hr κ (𝟙 m) ≫ inv (valueMap hr μ (𝟙 m)) ≫ valueMap hr ν (𝟙 m) ≫
      inv (valueMap hr υ (𝟙 m)) = 𝟙 _ := by
  have hl : inv (valueMap hr υ (𝟙 m)) = valueMap hr l (𝟙 m) :=
    IsIso.inv_eq_of_hom_inv_id (by rw [valueMap_comp, hυ, Category.comp_id, valueMap_id])
  have hk : inv (valueMap hr μ (𝟙 m)) ≫ valueMap hr ν (𝟙 m) ≫ valueMap hr l (𝟙 m) =
      valueMap hr k (𝟙 m) := by
    rw [IsIso.inv_comp_eq, valueMap_comp, valueMap_comp, h]
  rw [hl, hk, valueMap_comp, hκ, Category.comp_id, valueMap_id]

end Triangle

section Tuples

variable {E : Type w'} [Category.{v} E] {P : E ⥤ FinPtd.{u}}
  (hP : Operators.IsOperatorCategory P)
include hP

/-- An arrow into a pair from its two components. -/
theorem exists_pairMap {p x y b : E} {π : ∀ i : Fin 2, p ⟶ ![x, y] i}
    (hπ : IsOperatorTuple P π) (φ : P.obj b ⟶ FinPtd.of 2) (f₀ : b ⟶ x) (f₁ : b ⟶ y)
    (h₀ : P.IsHomLift (φ ≫ FinPtd.rho.{u} 2 0) f₀) (h₁ : P.IsHomLift (φ ≫ FinPtd.rho.{u} 2 1) f₁) :
    ∃ h : b ⟶ p, P.IsHomLift φ h ∧ h ≫ π 0 = f₀ ∧ h ≫ π 1 = f₁ := by
  have := (hπ 0).toIsHomLift
  obtain ⟨h, ⟨hh, e⟩, -⟩ := hP.existsUnique_components π
    (IsHomLift.domain_eq P (FinPtd.rho.{u} 2 0) (π 0)) hπ b φ
    (fun i => match i with
      | 0 => f₀
      | 1 => f₁) (fun i => match i with
      | 0 => h₀
      | 1 => h₁)
  exact ⟨h, hh, e 0, e 1⟩

/-- An arrow into a triple from its three components. -/
theorem exists_tripleMap {p x y z b : E} {π : ∀ i : Fin 3, p ⟶ ![x, y, z] i}
    (hπ : IsOperatorTuple P π) (φ : P.obj b ⟶ FinPtd.of 3) (f₀ : b ⟶ x) (f₁ : b ⟶ y) (f₂ : b ⟶ z)
    (h₀ : P.IsHomLift (φ ≫ FinPtd.rho.{u} 3 0) f₀) (h₁ : P.IsHomLift (φ ≫ FinPtd.rho.{u} 3 1) f₁)
    (h₂ : P.IsHomLift (φ ≫ FinPtd.rho.{u} 3 2) f₂) :
    ∃ h : b ⟶ p, P.IsHomLift φ h ∧ h ≫ π 0 = f₀ ∧ h ≫ π 1 = f₁ ∧ h ≫ π 2 = f₂ := by
  have := (hπ 0).toIsHomLift
  obtain ⟨h, ⟨hh, e⟩, -⟩ := hP.existsUnique_components π
    (IsHomLift.domain_eq P (FinPtd.rho.{u} 3 0) (π 0)) hπ b φ
    (fun i => match i with
      | 0 => f₀
      | 1 => f₁
      | 2 => f₂) (fun i => match i with
      | 0 => h₀
      | 1 => h₁
      | 2 => h₂)
  exact ⟨h, hh, e 0, e 1, e 2⟩

end Tuples

end InfinityCat.DualWords
