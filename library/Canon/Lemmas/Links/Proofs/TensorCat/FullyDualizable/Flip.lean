import Canon.Bridge.Proofs.TensorCat.TC.Cells
import Canon.Lemmas.FusionFieldTheory.Converse.Regular
import Canon.Other.Proofs.HigherCategory.TensorMorita.Dualizable

/-!
# The centre and flips of a bimodule category

Let `E` be a bimodule category between `C` and `D`, and let `E'` be the same category as a left
module category over the product of `C` and the monoidal opposite of `D`. Then bimodule
transformations between the actions of two objects of the Drinfeld centre of `C` are the same on `E`
and on `E'`. So a morphism of the centre with a von Neumann regular action on `E'` has one on `E`.

## Main results

* `Published.Links.IsFullyDualizable.exists_comp_comp_eq_of_flip`
-/

namespace Published.Links.IsFullyDualizable

open CategoryTheory MonoidalCategory TensorCat TensorCat.FinBimodCat

open TensorCat.FinTensorCat (vect)

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w v u

section Coherence

variable {A B M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction B M]
  [BimoduleCategory A B M]

/-- A morphism `z ⊗ c ⟶ c ⊗ z` moves `z` past `c` in the object `(c ⊙ₗ m) ⊙ᵣ d`. -/
def exchangeFirst {z c : A} (β : z ⊗ c ⟶ c ⊗ z) (m : M) (d : B) :
    z ⊙ₗ ((c ⊙ₗ m) ⊙ᵣ d) ⟶ (c ⊙ₗ (z ⊙ₗ m)) ⊙ᵣ d :=
  (BimoduleCategory.middleAssocIso z (c ⊙ₗ m) d).inv ≫
    ((αₗ z c m).inv ≫ β ⊵ₗ m ≫ (αₗ c z m).hom) ⊵ᵣ d

/-- Moving `z` past `c` agrees with the exchange of the pairs `(z, 𝟙)` and `(c, d)`. -/
theorem exchangeFirst_coherence {z c : A} (β : z ⊗ c ⟶ c ⊗ z) (m : M) (d : B) :
    ((β ⊵ₗ m) ⊵ᵣ (d ⊗ 𝟙_ B) ≫ ((c ⊗ z) ⊙ₗ m) ⊴ᵣ ((ρ_ d).hom ≫ (λ_ d).inv)) ≫
        (αᵣ ((c ⊗ z) ⊙ₗ m) (𝟙_ B) d).hom ≫ ((αₗ c z m).hom ⊵ᵣ 𝟙_ B ≫
          (BimoduleCategory.middleAssocIso c (z ⊙ₗ m) (𝟙_ B)).hom) ⊵ᵣ d =
      ((αᵣ ((z ⊗ c) ⊙ₗ m) d (𝟙_ B)).hom ≫ ((αₗ z c m).hom ⊵ᵣ d ≫
          (BimoduleCategory.middleAssocIso z (c ⊙ₗ m) d).hom) ⊵ᵣ 𝟙_ B) ≫
        (ρᵣ (z ⊙ₗ ((c ⊙ₗ m) ⊙ᵣ d))).hom ≫ exchangeFirst β m d ≫
          (c ⊴ₗ (ρᵣ (z ⊙ₗ m)).inv) ⊵ᵣ d := by
  have h₁ : ((c ⊗ z) ⊙ₗ m) ⊴ᵣ (λ_ d).inv ≫ (αᵣ ((c ⊗ z) ⊙ₗ m) (𝟙_ B) d).hom =
      (ρᵣ ((c ⊗ z) ⊙ₗ m)).inv ⊵ᵣ d := by
    rw [← cancel_epi (((c ⊗ z) ⊙ₗ m) ⊴ᵣ (λ_ d).hom),
      MonoidalRightAction.actionHomRight_hom_inv_assoc, MonoidalRightAction.actionHom_leftUnitor,
      Category.assoc, MonoidalRightAction.hom_inv_actionHomLeft, Category.comp_id]
  have h₂ : (BimoduleCategory.middleAssocIso c (z ⊙ₗ m) (𝟙_ B)).hom =
      (ρᵣ (c ⊙ₗ (z ⊙ₗ m))).hom ≫ c ⊴ₗ (ρᵣ (z ⊙ₗ m)).inv := by
    rw [← BimoduleCategory.triangle_right, Category.assoc,
      MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]
  have h₃ : (αᵣ ((z ⊗ c) ⊙ₗ m) d (𝟙_ B)).hom ≫ (ρᵣ _).hom = ((z ⊗ c) ⊙ₗ m) ⊴ᵣ (ρ_ d).hom :=
    (MonoidalRightAction.actionHom_rightUnitor d _).symm
  have h₄ : (ρᵣ ((c ⊗ z) ⊙ₗ m)).inv ≫ (αₗ c z m).hom ⊵ᵣ 𝟙_ B =
      (αₗ c z m).hom ≫ (ρᵣ (c ⊙ₗ (z ⊙ₗ m))).inv :=
    MonoidalRightAction.actionUnitIso_inv_naturality _
  rw [MonoidalRightAction.actionHomRight_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, ← MonoidalRightAction.actionUnitIso_hom_naturality_assoc, reassoc_of% h₃,
    ← MonoidalRightAction.action_exchange_assoc, h₂]
  simp only [exchangeFirst, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
    Iso.hom_inv_id_assoc]
  rw [reassoc_of% h₄, Iso.inv_hom_id_assoc]

/-- Moving `z` past `c` when the object on the right is the unit. -/
theorem exchangeFirst_unit_right {z c : A} (β : z ⊗ c ⟶ c ⊗ z) (m : M) :
    exchangeFirst β m (𝟙_ B) ≫ (ρᵣ (c ⊙ₗ (z ⊙ₗ m))).hom =
      z ⊴ₗ (ρᵣ[B] (c ⊙ₗ m)).hom ≫ (αₗ z c m).inv ≫ β ⊵ₗ m ≫ (αₗ c z m).hom := by
  have h : (BimoduleCategory.middleAssocIso z (c ⊙ₗ m) (𝟙_ B)).inv ≫ (ρᵣ _).hom =
      z ⊴ₗ (ρᵣ[B] (c ⊙ₗ m)).hom := by
    rw [← BimoduleCategory.triangle_right, Iso.inv_hom_id_assoc]
  rw [exchangeFirst, Category.assoc, ← MonoidalRightAction.actionUnitIso_hom_naturality,
    reassoc_of% h]

/-- Moving `z` past the unit. -/
theorem exchangeFirst_unit_left {z : A} {β : z ⊗ 𝟙_ A ⟶ 𝟙_ A ⊗ z}
    (hβ : β = (ρ_ z).hom ≫ (λ_ z).inv) (m : M) (d : B) :
    exchangeFirst β m d ≫ (λₗ (z ⊙ₗ m)).hom ⊵ᵣ d =
      z ⊴ₗ ((λₗ[A] m).hom ⊵ᵣ d) ≫ (BimoduleCategory.middleAssocIso z m d).inv := by
  have h₁ : ((αₗ z (𝟙_ A) m).inv ≫ β ⊵ₗ m ≫ (αₗ (𝟙_ A) z m).hom) ≫ (λₗ (z ⊙ₗ m)).hom =
      z ⊴ₗ (λₗ[A] m).hom := by
    rw [Category.assoc, Category.assoc, ← MonoidalLeftAction.leftUnitor_actionHom,
      ← MonoidalLeftAction.comp_actionHomLeft, hβ, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, MonoidalLeftAction.rightUnitor_actionHom, Iso.inv_hom_id_assoc]
  have h₂ : (BimoduleCategory.middleAssocIso z (𝟙_ A ⊙ₗ m) d).inv ≫ (z ⊴ₗ (λₗ[A] m).hom) ⊵ᵣ d =
      z ⊴ₗ ((λₗ[A] m).hom ⊵ᵣ d) ≫ (BimoduleCategory.middleAssocIso z m d).inv :=
    (BimoduleCategory.actionHomRight_middleAssocIso_inv z (λₗ[A] m).hom d).symm
  rw [exchangeFirst, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft, h₁, h₂]

/-- A natural family of morphisms `y ⊙ₗ m ⟶ x ⊙ₗ m` compatible with moving `y` and `x` past the
objects `c` in `(c ⊙ₗ m) ⊙ᵣ d` is compatible with each of the two actions. -/
theorem linear_of_exchangeFirst {x y : A} {βx : ∀ c : A, x ⊗ c ⟶ c ⊗ x}
    {βy : ∀ c : A, y ⊗ c ⟶ c ⊗ y} (hx : βx (𝟙_ A) = (ρ_ x).hom ≫ (λ_ x).inv)
    (hy : βy (𝟙_ A) = (ρ_ y).hom ≫ (λ_ y).inv) {s : ∀ m : M, y ⊙ₗ m ⟶ x ⊙ₗ m}
    (hs : ∀ {m m' : M} (g : m ⟶ m'), y ⊴ₗ g ≫ s m' = s m ≫ x ⊴ₗ g)
    (h : ∀ (c : A) (m : M) (d : B), exchangeFirst (βy c) m d ≫ (c ⊴ₗ s m) ⊵ᵣ d =
      s ((c ⊙ₗ m) ⊙ᵣ d) ≫ exchangeFirst (βx c) m d) :
    (∀ (c : A) (m : M), ((αₗ y c m).inv ≫ βy c ⊵ₗ m ≫ (αₗ c y m).hom) ≫ c ⊴ₗ s m =
      s (c ⊙ₗ m) ≫ (αₗ x c m).inv ≫ βx c ⊵ₗ m ≫ (αₗ c x m).hom) ∧
    ∀ (m : M) (d : B), (BimoduleCategory.middleAssocIso y m d).inv ≫ s m ⊵ᵣ d =
      s (m ⊙ᵣ d) ≫ (BimoduleCategory.middleAssocIso x m d).inv := by
  refine ⟨fun c m => ?_, fun m d => ?_⟩
  · have h₁ := exchangeFirst_unit_right (B := B) (βy c) m
    have h₂ := exchangeFirst_unit_right (B := B) (βx c) m
    rw [← cancel_epi (y ⊴ₗ (ρᵣ[B] (c ⊙ₗ m)).hom), ← Category.assoc, ← h₁, Category.assoc,
      MonoidalRightAction.actionUnitIso_hom_naturality, reassoc_of% h, h₂, reassoc_of% hs]
  · have h₁ := exchangeFirst_unit_left hy m d
    have h₂ := exchangeFirst_unit_left hx m d
    rw [← cancel_epi (y ⊴ₗ ((λₗ[A] m).hom ⊵ᵣ d)), ← reassoc_of% h₁, reassoc_of% hs, ← h₂,
      ← reassoc_of% h, ← MonoidalRightAction.comp_actionHomLeft,
      ← MonoidalRightAction.comp_actionHomLeft, MonoidalLeftAction.actionUnitIso_hom_naturality]

end Coherence

/-- A commutative pentagon with three of its sides inverted. -/
theorem comp_inv_comp_inv_eq {V : Type*} [Category V] {a b b' t r s : V} (i₀ : a ≅ b)
    {n : b ⟶ b'} {n' : b' ⟶ b} (hn : n' ≫ n = 𝟙 b') {α : b' ⟶ t} {A : a ⟶ r} (i₁ : r ≅ s)
    {j : s ⟶ t} {j' : t ⟶ s} (hj : j ≫ j' = 𝟙 s) (h : i₀.hom ≫ n ≫ α = A ≫ i₁.hom ≫ j) :
    α ≫ j' ≫ i₁.inv = n' ≫ i₀.inv ≫ A := by
  have h' : A = i₀.hom ≫ n ≫ α ≫ j' ≫ i₁.inv := by
    rw [← Category.assoc n, ← Category.assoc i₀.hom, h]
    simp only [Category.assoc]
    rw [reassoc_of% hj, Iso.hom_inv_id, Category.comp_id]
  rw [h', Iso.inv_hom_id_assoc, reassoc_of% hn]

/-- A commutative hexagon with two sides read through a further isomorphism. -/
theorem comp_comp_eq_of_unit {V : Type*} [Category V] {a b c d c' l a' a'' : V} {δ : a ⟶ b}
    {u' : b ⟶ c} {v' : c ⟶ d} {u : a ⟶ a'} {v : a' ⟶ a''} {t : a'' ⟶ d}
    (h₁ : δ ≫ u' ≫ v' = u ≫ v ≫ t) {s : d ⟶ l} {w : c ⟶ c'} {v'' : c' ⟶ l}
    (h₂ : v' ≫ s = w ≫ v'') {U : b ⟶ c'} (hU : U = u' ≫ w) {r : V} {V' : a' ⟶ r} {f : r ⟶ l}
    {g : a'' ⟶ r} (hV : V' = v ≫ g) (hs : t ≫ s = g ≫ f) : δ ≫ U ≫ v'' = u ≫ V' ≫ f := by
  have h := congrArg (· ≫ s) h₁
  simp only [Category.assoc] at h
  rw [hU, hV, Category.assoc, Category.assoc, ← h₂, h, hs]

/-- A face of a cube commutes if the other five do and an edge is an epimorphism. -/
theorem comp_eq_of_cube {V : Type*} [Category V] {a b c d a' b' c' d' : V} {t : a ⟶ b}
    {t' : a' ⟶ b'} {γ : a ⟶ a'} {γ' : b ⟶ b'} {u : a ⟶ c} (hu : Epi u) {u' : a' ⟶ c'} {v : b ⟶ d}
    {v' : b' ⟶ d'} {f : c ⟶ d} {f' : c' ⟶ d'} {s : c ⟶ c'} {s' : d ⟶ d'}
    (h₁ : t ≫ v = u ≫ f) (h₂ : t' ≫ v' = u' ≫ f') (h₃ : t ≫ γ' = γ ≫ t')
    (h₄ : u ≫ s = γ ≫ u') (h₅ : v ≫ s' = γ' ≫ v') : f ≫ s' = s ≫ f' := by
  rw [← cancel_epi u, ← reassoc_of% h₁, h₅, reassoc_of% h₃, h₂, reassoc_of% h₄]

section Flip

variable {k : Type w} [Field k] {C D P : FinTensorCat.{w, w, w + 1} k}
  (Q : FinTensorCat.Product C D.mop P) {E : FinBimodCat k C D} {E' : FinBimodCat k P (vect k)}
  (e : E.carrier ≌ E'.carrier)
  (iso : ∀ (c : C.carrier) (d : D.carrier) (m : E.carrier),
    e.functor.obj ((c ⊙ₗ m) ⊙ᵣ d) ≅
      Q.functor.obj (c, MonoidalOpposite.mop d) ⊙ₗ e.functor.obj m)

/-- The comparison on objects `z ⊙ₗ m`. -/
noncomputable def flipLeftIso (z : C.carrier) (m : E.carrier) :
    e.functor.obj (z ⊙ₗ m) ≅
      Q.functor.obj (z, MonoidalOpposite.mop (𝟙_ D.carrier)) ⊙ₗ e.functor.obj m :=
  e.functor.mapIso (ρᵣ (z ⊙ₗ m)).symm ≪≫ iso z (𝟙_ D.carrier) m

variable (h : @Canon.IsLeftFlipComparison k _ C.toOther D.toOther P.toOther Q.functor Q.monoidal
  E.toOther E'.toOther e iso)

include h in
/-- The comparisons of a flip, inverted, and the associators of the actions. -/
theorem flip_associativity (c c' : C.carrier) (d d' : D.carrier) (m : E.carrier) :
    (αₗ (Q.functor.obj (c, MonoidalOpposite.mop d)) (Q.functor.obj (c', MonoidalOpposite.mop d'))
          (e.functor.obj m)).hom ≫
        Q.functor.obj (c, MonoidalOpposite.mop d) ⊴ₗ (iso c' d' m).inv ≫
          (iso c d ((c' ⊙ₗ m) ⊙ᵣ d')).inv =
      Functor.LaxMonoidal.μ Q.functor (c, MonoidalOpposite.mop d) (c', MonoidalOpposite.mop d') ⊵ₗ
          e.functor.obj m ≫ (iso (c ⊗ c') (d' ⊗ d) m).inv ≫
        e.functor.map ((αᵣ ((c ⊗ c') ⊙ₗ m) d' d).hom ≫ ((αₗ c c' m).hom ⊵ᵣ d' ≫
          (BimoduleCategory.middleAssocIso c (c' ⊙ₗ m) d').hom) ⊵ᵣ d) := by
  have h₄ : (iso (c ⊗ c') (d' ⊗ d) m).hom ≫
        Functor.OplaxMonoidal.δ Q.functor (c, MonoidalOpposite.mop d)
          (c', MonoidalOpposite.mop d') ⊵ₗ e.functor.obj m ≫
        (αₗ (Q.functor.obj (c, MonoidalOpposite.mop d))
          (Q.functor.obj (c', MonoidalOpposite.mop d')) (e.functor.obj m)).hom =
      e.functor.map ((αᵣ ((c ⊗ c') ⊙ₗ m) d' d).hom ≫ ((αₗ c c' m).hom ⊵ᵣ d' ≫
          (BimoduleCategory.middleAssocIso c (c' ⊙ₗ m) d').hom) ⊵ᵣ d) ≫
        (iso c d ((c' ⊙ₗ m) ⊙ᵣ d')).hom ≫
          Q.functor.obj (c, MonoidalOpposite.mop d) ⊴ₗ (iso c' d' m).hom :=
    h.2.2.2.1 c c' d d' m
  refine comp_inv_comp_inv_eq _ ?_ _ ?_ h₄
  · rw [← MonoidalLeftAction.comp_actionHomLeft, Functor.Monoidal.μ_δ]
    exact MonoidalLeftAction.id_actionHomLeft _ _
  · exact MonoidalLeftAction.actionHomRight_hom_inv _ _

include h in
/-- The comparisons of a flip are natural in the pair of acting objects. -/
theorem flip_naturality_left {c c' : C.carrier} {d d' : D.carrier} (f : c ⟶ c') (g : d ⟶ d')
    (m : E.carrier) :
    Q.functor.map (Prod.mkHom f g.mop) ⊵ₗ e.functor.obj m ≫ (iso c' d' m).inv =
      (iso c d m).inv ≫ e.functor.map ((f ⊵ₗ m) ⊵ᵣ d ≫ (c' ⊙ₗ m) ⊴ᵣ g) := by
  have h₁ : e.functor.map ((f ⊵ₗ m) ⊵ᵣ d) ≫ (iso c' d m).hom = (iso c d m).hom ≫
      Q.functor.map (Prod.mkHom f (𝟙 (MonoidalOpposite.mop d))) ⊵ₗ e.functor.obj m := h.1 f d m
  have h₂ : e.functor.map ((c' ⊙ₗ m) ⊴ᵣ g) ≫ (iso c' d' m).hom = (iso c' d m).hom ≫
      Q.functor.map (Prod.mkHom (𝟙 c') g.mop) ⊵ₗ e.functor.obj m := h.2.1 c' g m
  have h₀ : Q.functor.map (Prod.mkHom f (𝟙 (MonoidalOpposite.mop d))) ≫
      Q.functor.map (Prod.mkHom (𝟙 c') g.mop) = Q.functor.map (Prod.mkHom f g.mop) := by
    rw [← Functor.map_comp]
    exact congrArg Q.functor.map (Prod.ext (Category.comp_id f) (Category.id_comp g.mop))
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, Functor.map_comp, Category.assoc, h₂,
    reassoc_of% h₁, ← h₀, MonoidalLeftAction.comp_actionHomLeft]

include h in
/-- Along a flip, the half-braiding of `X ⊠ 𝟙` moves `X` past `c` in `(c ⊙ₗ m) ⊙ᵣ d`. -/
theorem δₗ_actCenter_flip (X : DrinfeldCenter C.carrier) (c : C.carrier) (d : D.carrier)
    (m : E.carrier) :
    δₗ (E'.actCenter.obj (Q.centerLift.obj X)).toFunctor
          (Q.functor.obj (c, MonoidalOpposite.mop d)) (e.functor.obj m) ≫
        Q.functor.obj (c, MonoidalOpposite.mop d) ⊴ₗ
            (iso ((DrinfeldCenter.forget C.carrier).obj X) (𝟙_ D.carrier) m).inv ≫
          (iso c d (((DrinfeldCenter.forget C.carrier).obj X ⊙ₗ m) ⊙ᵣ 𝟙_ D.carrier)).inv =
      Q.functor.obj ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ D.mop.carrier) ⊴ₗ
          (iso c d m).inv ≫
        (iso ((DrinfeldCenter.forget C.carrier).obj X) (𝟙_ D.carrier) ((c ⊙ₗ m) ⊙ᵣ d)).inv ≫
          e.functor.map ((ρᵣ _).hom ≫ exchangeFirst (DrinfeldCenter.halfBraiding X c).hom m d ≫
            (c ⊴ₗ (ρᵣ ((DrinfeldCenter.forget C.carrier).obj X ⊙ₗ m)).inv) ⊵ᵣ d) := by
  have hβ : (DrinfeldCenter.halfBraiding (Q.centerLift.obj X)
      (Q.functor.obj (c, MonoidalOpposite.mop d))).hom = _ :=
    Q.centerLiftBraiding_β_hom X c (MonoidalOpposite.mop d)
  rw [δₗ_actCenter, hβ]
  refine FusionFieldTheory.exchange_comp _ _ _ _ (Functor.Monoidal.δ_μ Q.functor _ _) _ _ _ _ _ _
    _ _ _ _
    (flip_associativity Q e iso h ((DrinfeldCenter.forget C.carrier).obj X) c (𝟙_ D.carrier) d m)
    (flip_associativity Q e iso h c ((DrinfeldCenter.forget C.carrier).obj X) d (𝟙_ D.carrier) m)
    (flip_naturality_left Q e iso h (DrinfeldCenter.halfBraiding X c).hom
      ((ρ_ d).hom ≫ (λ_ d).inv) m) ?_
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg e.functor.map (exchangeFirst_coherence _ m d)

include h in
/-- The comparisons of a flip are natural in the object acted on. -/
theorem flip_naturality_right (c : C.carrier) (d : D.carrier) {m m' : E.carrier} (g : m ⟶ m') :
    (iso c d m).inv ≫ e.functor.map ((c ⊴ₗ g) ⊵ᵣ d) =
      Q.functor.obj (c, MonoidalOpposite.mop d) ⊴ₗ e.functor.map g ≫ (iso c d m').inv := by
  have h₃ : e.functor.map ((c ⊴ₗ g) ⊵ᵣ d) ≫ (iso c d m').hom = (iso c d m).hom ≫
      Q.functor.obj (c, MonoidalOpposite.mop d) ⊴ₗ e.functor.map g := h.2.2.1 c d g
  rw [Iso.eq_comp_inv, Category.assoc, h₃, Iso.inv_hom_id_assoc]

include h in
/-- The comparison on objects `z ⊙ₗ m` is natural in `m`. -/
theorem flipLeftIso_naturality (z : C.carrier) {m m' : E.carrier} (g : m ⟶ m') :
    Q.functor.obj (z, MonoidalOpposite.mop (𝟙_ D.carrier)) ⊴ₗ e.functor.map g ≫
        (flipLeftIso Q e iso z m').inv =
      (flipLeftIso Q e iso z m).inv ≫ e.functor.map (z ⊴ₗ g) := by
  have h₃ := flip_naturality_right Q e iso h z (𝟙_ D.carrier) g
  simp only [flipLeftIso, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc]
  rw [← Functor.map_comp, MonoidalRightAction.actionUnitIso_hom_naturality, Functor.map_comp,
    reassoc_of% h₃]

include h in
/-- Along a flip, the half-braiding of `X ⊠ 𝟙` moves `X` past `c` in `(c ⊙ₗ m) ⊙ᵣ d`. -/
theorem δₗ_actCenter_flipLeftIso (X : DrinfeldCenter C.carrier) (c : C.carrier) (d : D.carrier)
    (m : E.carrier) :
    δₗ (E'.actCenter.obj (Q.centerLift.obj X)).toFunctor
          (Q.functor.obj (c, MonoidalOpposite.mop d)) (e.functor.obj m) ≫
        Q.functor.obj (c, MonoidalOpposite.mop d) ⊴ₗ
            (flipLeftIso Q e iso ((DrinfeldCenter.forget C.carrier).obj X) m).inv ≫
          (iso c d ((DrinfeldCenter.forget C.carrier).obj X ⊙ₗ m)).inv =
      Q.functor.obj ((DrinfeldCenter.forget C.carrier).obj X, 𝟙_ D.mop.carrier) ⊴ₗ
          (iso c d m).inv ≫
        (flipLeftIso Q e iso ((DrinfeldCenter.forget C.carrier).obj X) ((c ⊙ₗ m) ⊙ᵣ d)).inv ≫
          e.functor.map (exchangeFirst (DrinfeldCenter.halfBraiding X c).hom m d) := by
  refine comp_comp_eq_of_unit (δₗ_actCenter_flip Q e iso h X c d m)
    (flip_naturality_right Q e iso h c d
      (ρᵣ[D.carrier] ((DrinfeldCenter.forget C.carrier).obj X ⊙ₗ m)).hom)
    (MonoidalLeftAction.actionHomRight_comp _ _ _) (g := e.functor.map (ρᵣ[D.carrier] _).hom) rfl ?_
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg e.functor.map ?_
  simp only [Category.assoc, ← MonoidalRightAction.comp_actionHomLeft,
    ← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id]
  rw [MonoidalLeftAction.actionHomRight_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id]

include h in
/-- A 3-morphism between the actions of `Y ⊠ 𝟙` and `X ⊠ 𝟙` on a flip of a bimodule category is
a 3-morphism between the actions of `Y` and `X`. -/
theorem exists_hom_of_flip {X Y : DrinfeldCenter C.carrier}
    (γ : E'.actCenter.obj (Q.centerLift.obj Y) ⟶ E'.actCenter.obj (Q.centerLift.obj X)) :
    ∃ s : E.actCenter.obj Y ⟶ E.actCenter.obj X, ∀ m : E.carrier,
      (flipLeftIso Q e iso ((DrinfeldCenter.forget C.carrier).obj Y) m).inv ≫
          e.functor.map (s.1.app m) =
        γ.1.app (e.functor.obj m) ≫
          (flipLeftIso Q e iso ((DrinfeldCenter.forget C.carrier).obj X) m).inv := by
  let x := (DrinfeldCenter.forget C.carrier).obj X
  let y := (DrinfeldCenter.forget C.carrier).obj Y
  let s (m : E.carrier) : y ⊙ₗ m ⟶ x ⊙ₗ m := e.functor.preimage
    ((flipLeftIso Q e iso y m).hom ≫ γ.1.app (e.functor.obj m) ≫ (flipLeftIso Q e iso x m).inv)
  have hs (m : E.carrier) : (flipLeftIso Q e iso y m).inv ≫ e.functor.map (s m) =
      γ.1.app (e.functor.obj m) ≫ (flipLeftIso Q e iso x m).inv := by
    rw [Functor.map_preimage]
    exact Iso.inv_hom_id_assoc _ _
  have nat {m m' : E.carrier} (g : m ⟶ m') : y ⊴ₗ g ≫ s m' = s m ≫ x ⊴ₗ g := by
    refine e.functor.map_injective ?_
    rw [Functor.map_comp, Functor.map_comp]
    exact comp_eq_of_cube inferInstance (flipLeftIso_naturality Q e iso h y g)
      (flipLeftIso_naturality Q e iso h x g) (γ.1.naturality (e.functor.map g)) (hs m) (hs m')
  have hlin : ∀ (c : C.carrier) (m : E.carrier) (d : D.carrier),
      exchangeFirst (DrinfeldCenter.halfBraiding Y c).hom m d ≫ (c ⊴ₗ s m) ⊵ᵣ d =
        s ((c ⊙ₗ m) ⊙ᵣ d) ≫ exchangeFirst (DrinfeldCenter.halfBraiding X c).hom m d :=
    fun c m d => by
    refine e.functor.map_injective ?_
    rw [Functor.map_comp, Functor.map_comp]
    refine comp_eq_of_cube ?_ ((δₗ_actCenter_flipLeftIso Q e iso h Y c d m).trans
      (Category.assoc _ _ _).symm) ((δₗ_actCenter_flipLeftIso Q e iso h X c d m).trans
      (Category.assoc _ _ _).symm) (γ.2.1 (Q.functor.obj (c, MonoidalOpposite.mop d)) _) ?_ ?_
    · have hi (p : P.carrier) : Epi (p ⊴ₗ (iso c d m).inv) := inferInstance
      have hj : Epi (flipLeftIso Q e iso y ((c ⊙ₗ m) ⊙ᵣ d)).inv := inferInstance
      exact @epi_comp _ _ _ _ _ _ (hi _) _ hj
    · have h₁ := γ.1.naturality (iso c d m).inv
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hs _)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₁).trans (Category.assoc _ _ _))
    · have h₁ := flip_naturality_right Q e iso h c d (s m)
      have h₂ := congrArg (Q.functor.obj (c, MonoidalOpposite.mop d) ⊴ₗ ·) (hs m)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        (Eq.trans (congrArg (· ≫ _) ?_) (Category.assoc _ _ _))
      exact (MonoidalLeftAction.actionHomRight_comp _ _ _).symm.trans
        (h₂.trans (MonoidalLeftAction.actionHomRight_comp _ _ _))
  obtain ⟨hl, hr⟩ := linear_of_exchangeFirst (show Center C.carrier from X).2.β_unit_hom
    (show Center C.carrier from Y).2.β_unit_hom nat hlin
  exact ⟨⟨{ app := s, naturality := fun _ _ g => nat g }, hl, hr⟩, hs⟩

include h in
/-- The comparison on objects `z ⊙ₗ m` is natural in `z`. -/
theorem flipLeftIso_naturality_left {z z' : C.carrier} (f : z ⟶ z') (m : E.carrier) :
    Q.functor.map (Prod.mkHom f (𝟙 (𝟙_ D.carrier)).mop) ⊵ₗ e.functor.obj m ≫
        (flipLeftIso Q e iso z' m).inv =
      (flipLeftIso Q e iso z m).inv ≫ e.functor.map (f ⊵ₗ m) := by
  have h₁ := flip_naturality_left Q e iso h f (𝟙 (𝟙_ D.carrier)) m
  rw [MonoidalRightAction.actionHomRight_id, Category.comp_id] at h₁
  simp only [flipLeftIso, Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Category.assoc]
  rw [← Functor.map_comp, MonoidalRightAction.actionUnitIso_hom_naturality, Functor.map_comp,
    reassoc_of% h₁]

include h in
/-- If the action of `φ ⊠ 𝟙` on a flip of a bimodule category is regular, so is the action of the
morphism `φ` of the centre. -/
theorem exists_comp_comp_eq_of_flip {X Y : DrinfeldCenter C.carrier} (φ : X ⟶ Y)
    (hφ : ∃ ξ : E'.actCenter.obj (Q.centerLift.obj Y) ⟶ E'.actCenter.obj (Q.centerLift.obj X),
      E'.actCenter.map (Q.centerLift.map φ) ≫ ξ ≫ E'.actCenter.map (Q.centerLift.map φ) =
        E'.actCenter.map (Q.centerLift.map φ)) :
    ∃ ξ : E.actCenter.obj Y ⟶ E.actCenter.obj X,
      E.actCenter.map φ ≫ ξ ≫ E.actCenter.map φ = E.actCenter.map φ := by
  obtain ⟨γ, hγ⟩ := hφ
  obtain ⟨s, hs⟩ := exists_hom_of_flip Q e iso h γ
  refine ⟨s, BimoduleFunctor.hom_ext (NatTrans.ext (funext fun m => e.functor.map_injective ?_))⟩
  have hφ := flipLeftIso_naturality_left Q e iso h ((DrinfeldCenter.forget C.carrier).map φ) m
  have h₁ := FusionFieldTheory.conj_comp_comp_eq
    (flipLeftIso Q e iso ((DrinfeldCenter.forget C.carrier).obj X) m).symm
    (flipLeftIso Q e iso ((DrinfeldCenter.forget C.carrier).obj Y) m).symm hφ (hs m).symm
    (congrArg (fun t => t.1.app (e.functor.obj m)) hγ)
  exact ((e.functor.map_comp _ _).trans (congrArg (_ ≫ ·) (e.functor.map_comp _ _))).trans h₁

end Flip

end Published.Links.IsFullyDualizable
