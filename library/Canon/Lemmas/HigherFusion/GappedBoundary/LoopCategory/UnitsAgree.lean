/-
The two units of a category of double loops.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.GridMaps

/-!
# The units of double loops agree

When a braided category is compared with the endomorphisms of the identity of an object, both
products have comparisons of the unit with the identity. The left unit laws and the interchange
force them to agree: on a two by two grid of identities the interchange says that their ratio is
its own square.

* `HigherFusion.unit_eq_of_interchange`: two unital products on one object that interchange through
  the braiding have one unit.
* `HigherFusion.unitIso_eq_of_interchange`: the agreement.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory BraidedCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion

section Algebra

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- Two products on `o` that are unital for `u` and for `v` and interchange through the braiding
have the same unit. -/
theorem unit_eq_of_interchange [BraidedCategory B] {o : B} (u v : 𝟙_ B ≅ o) (τ η : o ⊗ o ⟶ o)
    (hu : (λ_ o).hom = u.hom ▷ o ≫ τ) (hv : (λ_ o).hom = v.hom ▷ o ≫ η)
    (e : (η ⊗ₘ η) ≫ τ = tensorμ o o o o ≫ (τ ⊗ₘ τ) ≫ η) : u.hom = v.hom := by
  let s : 𝟙_ B ⟶ 𝟙_ B := u.hom ≫ v.inv
  have hτ : (u.hom ⊗ₘ u.hom) ≫ τ = (λ_ (𝟙_ B)).hom ≫ u.hom := by
    rw [tensorHom_def', Category.assoc, ← hu, leftUnitor_naturality]
  have hη : (u.hom ⊗ₘ u.hom) ≫ η = (λ_ (𝟙_ B)).hom ≫ s ≫ u.hom := by
    have hs : u.hom = s ≫ v.hom := by simp [s]
    conv_lhs => rw [show (u.hom ⊗ₘ u.hom) = (s ⊗ₘ u.hom) ≫ (v.hom ▷ o) by
      rw [tensorHom_def' s, Category.assoc, ← comp_whiskerRight, ← hs, ← tensorHom_def']]
    rw [Category.assoc, ← hv, tensorHom_def, Category.assoc, leftUnitor_naturality,
      unitors_equal, rightUnitor_naturality_assoc]
  have hμ : tensorμ (𝟙_ B) (𝟙_ B) (𝟙_ B) (𝟙_ B) ≫ ((λ_ (𝟙_ B)).hom ⊗ₘ (λ_ (𝟙_ B)).hom) =
      (λ_ (𝟙_ B)).hom ▷ (𝟙_ B ⊗ 𝟙_ B) ≫ (λ_ (𝟙_ B ⊗ 𝟙_ B)).hom := by
    rw [tensor_left_unitality, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  have he := congrArg (((u.hom ⊗ₘ u.hom) ⊗ₘ (u.hom ⊗ₘ u.hom)) ≫ ·) e
  simp only [tensorHom_comp_tensorHom_assoc, tensorμ_natural_assoc, hτ, hη] at he
  simp only [← tensorHom_comp_tensorHom, Category.assoc] at he
  have hc : (λ_ (𝟙_ B)).hom ▷ (𝟙_ B ⊗ 𝟙_ B) ≫ (λ_ (𝟙_ B ⊗ 𝟙_ B)).hom =
      ((λ_ (𝟙_ B)).hom ⊗ₘ (λ_ (𝟙_ B)).hom) := by monoidal
  have hs : (s ⊗ₘ s) ≫ (λ_ (𝟙_ B)).hom = (λ_ (𝟙_ B)).hom ≫ s ≫ s := by
    rw [tensorHom_def, Category.assoc, leftUnitor_naturality, unitors_equal,
      rightUnitor_naturality_assoc]
  rw [hτ, hη, reassoc_of% hs, reassoc_of% hμ, reassoc_of% hc, cancel_epi, cancel_epi] at he
  have hs₁ : s = 𝟙 _ := by
    have : s ≫ u.hom = u.hom := (cancel_epi s).1 he
    exact (cancel_mono u.hom).1 (by simp [this])
  rw [← Category.id_comp v.hom, ← hs₁]
  simp [s]

/-- An interchange whose eight objects are one object is an interchange of operations on it. -/
theorem interchange_of_conj [BraidedCategory B] {o W X Y Z P Q R S U : B} (τ η : o ⊗ o ⟶ o)
    (hW : W = o) (hX : X = o) (hY : Y = o) (hZ : Z = o) (hP : P = o) (hQ : Q = o) (hR : R = o)
    (hS : S = o) (hU : U = o) {a₁ : W ⊗ X ⟶ P} {a₂ : Y ⊗ Z ⟶ Q} {a₃ : P ⊗ Q ⟶ R}
    {a₄ : W ⊗ Y ⟶ S} {a₅ : X ⊗ Z ⟶ U} {a₆ : S ⊗ U ⟶ R}
    (h₁ : a₁ = (eqToHom hW ⊗ₘ eqToHom hX) ≫ η ≫ eqToHom hP.symm)
    (h₂ : a₂ = (eqToHom hY ⊗ₘ eqToHom hZ) ≫ η ≫ eqToHom hQ.symm)
    (h₃ : a₃ = (eqToHom hP ⊗ₘ eqToHom hQ) ≫ τ ≫ eqToHom hR.symm)
    (h₄ : a₄ = (eqToHom hW ⊗ₘ eqToHom hY) ≫ τ ≫ eqToHom hS.symm)
    (h₅ : a₅ = (eqToHom hX ⊗ₘ eqToHom hZ) ≫ τ ≫ eqToHom hU.symm)
    (h₆ : a₆ = (eqToHom hS ⊗ₘ eqToHom hU) ≫ η ≫ eqToHom hR.symm)
    (e : (a₁ ⊗ₘ a₂) ≫ a₃ = tensorμ W X Y Z ≫ (a₄ ⊗ₘ a₅) ≫ a₆) :
    (η ⊗ₘ η) ≫ τ = tensorμ o o o o ≫ (τ ⊗ₘ τ) ≫ η := by
  subst hW hX hY hZ hP hQ hR hS hU
  simpa [h₁, h₂, h₃, h₄, h₅, h₆] using e

/-- A left unitor at an object equal to `o` is one at `o`. -/
theorem leftUnitor_of_conj {o X P : B} (τ : o ⊗ o ⟶ o) (u : 𝟙_ B ⟶ o) (hP : P = o) (hX : X = o)
    {f : 𝟙_ B ⟶ P} {a : P ⊗ X ⟶ X} (hf : f = u ≫ eqToHom hP.symm)
    (ha : a = (eqToHom hP ⊗ₘ eqToHom hX) ≫ τ ≫ eqToHom hX.symm)
    (hl : (λ_ X).hom = f ▷ X ≫ a) : (λ_ o).hom = u ▷ o ≫ τ := by
  subst hP hX
  simpa [hf, ha] using hl

end Algebra

/-- Components of a natural transformation at equal objects. -/
theorem app_eq_conj {B : Type w} [Category.{v} B] {C : Type*} [Category C] {F G : C ⥤ B}
    (α : F ⟶ G) {S S' : C} (h : S = S') :
    α.app S = eqToHom (congrArg F.obj h) ≫ α.app S' ≫ eqToHom (congrArg G.obj h.symm) := by
  subst h
  simp

section Values

variable {n : ℕ} {B : Type w} [Category.{v} B] {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}

variable [MonoidalCategory B]

/-- The comparison of a composite at a chain with image `S`, read at objects equal to `o`. -/
theorem compositeIsoAt_conj {Y : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj}
    {G : hoCat (Y.homSpace y y) ⥤ B}
    (τ : (edgeFunctor Y y G (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor Y y G (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
      edgeFunctor Y y G (SimplexCategory.δ (1 : Fin 3)))
    {o : B} {S : hoCat (endChainSpace Y y ⦋2⦌)}
    (h₀ : (edgeFunctor Y y G (SimplexCategory.δ (0 : Fin 3))).obj S = o)
    (h₂ : (edgeFunctor Y y G (SimplexCategory.δ (2 : Fin 3))).obj S = o)
    (h₁ : (edgeFunctor Y y G (SimplexCategory.δ (1 : Fin 3))).obj S = o)
    {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) {T : hoCat (endChainSpace Y y a)}
    (hT : (hoCat.map (endChainsMap y φ)).obj T = S)
    (kp : (edgeFunctor Y y G p).obj T = o) (kq : (edgeFunctor Y y G q).obj T = o)
    (kr : (edgeFunctor Y y G r).obj T = o) :
    (compositeIsoAt Y y G τ φ hp hq hr T).hom =
      (eqToHom kp ⊗ₘ eqToHom kq) ≫
        ((eqToHom h₀.symm ⊗ₘ eqToHom h₂.symm) ≫ τ.hom.app S ≫ eqToHom h₁) ≫
          eqToHom kr.symm := by
  subst hT
  simp [compositeIsoAt, edgeCompIso, tensorHom_comp_tensorHom_assoc]

/-- The comparison along `x` at a grid with image `S`, read at objects equal to `o`. -/
theorem horizontalIsoAt_conj
    {G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B}
    (η : (cellFunctor X x G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X x G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
      cellFunctor X x G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))
    {o : B} {S : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)}
    (h₂ : (cellFunctor X x G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).obj S = o)
    (h₀ : (cellFunctor X x G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).obj S = o)
    (h₁ : (cellFunctor X x G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)).obj S = o)
    {a b : SimplexCategory} (φ : ⦋2⦌ ⟶ a) (g : ⦋1⦌ ⟶ b) {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) {T : hoCat (gridSpace X x a b)}
    (hT : (hoCat.map (gridMap X x φ g)).obj T = S)
    (kp : (cellFunctor X x G p g).obj T = o) (kq : (cellFunctor X x G q g).obj T = o)
    (kr : (cellFunctor X x G r g).obj T = o) :
    (horizontalIsoAt X x G η φ g hp hq hr T).hom =
      (eqToHom kp ⊗ₘ eqToHom kq) ≫
        ((eqToHom h₂.symm ⊗ₘ eqToHom h₀.symm) ≫ η.hom.app S ≫ eqToHom h₁) ≫
          eqToHom kr.symm := by
  subst hT
  simp [horizontalIsoAt, cellCompIso, tensorHom_comp_tensorHom_assoc]

end Values

section Units

variable {n : ℕ} {B : Type w} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
  {G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B}

/-- The left unit laws of composition along the identity and along `x`, with the interchange, force
the two comparisons of the unit to agree. -/
theorem unitIso_eq_of_interchange
    (τ : (edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor B ≅
      edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.δ (1 : Fin 3)))
    (uτ : (Functor.const (hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋0⦌))).obj (𝟙_ B) ≅
      edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.σ (0 : Fin 1)))
    (hl : ∀ T : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋1⦌),
      (λ_ ((edgeFunctor (X.homSpace x x) (X.idHom x) G (𝟙 ⦋1⦌)).obj T)).hom =
        ((uτ.hom.app ((hoCat.map (endChainsMap (X.idHom x)
              (SimplexCategory.δ (0 : Fin 2)))).obj T) ≫
            (edgeCompIso (X.homSpace x x) (X.idHom x) G (SimplexCategory.δ (0 : Fin 2))
              rfl T).inv) ▷
              (edgeFunctor (X.homSpace x x) (X.idHom x) G (𝟙 ⦋1⦌)).obj T) ≫
          (compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (SimplexCategory.σ (1 : Fin 2))
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    (η : (cellFunctor X x G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X x G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
      cellFunctor X x G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))
    (uη : (Functor.const (hoCat (gridSpace X x ⦋0⦌ ⦋1⦌))).obj (𝟙_ B) ≅
      cellFunctor X x G (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌))
    (hhl : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
      (λ_ ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
        ((uη.hom.app
              ((hoCat.map (gridMap X x (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
            (cellCompIso X x G (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌) rfl
              (Category.id_comp _) T).inv) ▷
              (cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T) ≫
          (horizontalIsoAt X x G η (SimplexCategory.σ (0 : Fin 2)) (𝟙 ⦋1⦌)
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    (hI : ∀ T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌),
      ((horizontalIsoAt X x G η (𝟙 ⦋2⦌) (SimplexCategory.δ (0 : Fin 3))
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom ⊗ₘ
          (horizontalIsoAt X x G η (𝟙 ⦋2⦌) (SimplexCategory.δ (2 : Fin 3))
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom) ≫
        (compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌)
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
          ((hoCat.map (gridColumn X x (SimplexCategory.δ (1 : Fin 3)))).obj T)).hom =
      tensorμ ((cellFunctor X x G (SimplexCategory.δ (2 : Fin 3))
            (SimplexCategory.δ (0 : Fin 3))).obj T)
          ((cellFunctor X x G (SimplexCategory.δ (0 : Fin 3))
            (SimplexCategory.δ (0 : Fin 3))).obj T)
          ((cellFunctor X x G (SimplexCategory.δ (2 : Fin 3))
            (SimplexCategory.δ (2 : Fin 3))).obj T)
          ((cellFunctor X x G (SimplexCategory.δ (0 : Fin 3))
            (SimplexCategory.δ (2 : Fin 3))).obj T) ≫
        ((compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌)
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
            ((hoCat.map (gridColumn X x (SimplexCategory.δ (2 : Fin 3)))).obj T)).hom ⊗ₘ
          (compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌)
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
            ((hoCat.map (gridColumn X x (SimplexCategory.δ (0 : Fin 3)))).obj T)).hom) ≫
          (horizontalIsoAt X x G η (𝟙 ⦋2⦌) (SimplexCategory.δ (1 : Fin 3))
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom)
    (T : hoCat (gridSpace X x ⦋0⦌ ⦋0⦌)) :
    uτ.hom.app ((hoCat.map (gridColumn X x (SimplexCategory.σ (0 : Fin 1)))).obj T) =
      uη.hom.app ((hoCat.map (gridMap X x (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1)))).obj T) ≫
        (cellCompIso X x G (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1)) (Category.comp_id _)
          (Category.id_comp _) T).inv := by
  let π := fun a : SimplexCategory => SimplexCategory.const a ⦋0⦌ 0
  let D := fun a b : SimplexCategory => (hoCat.map (gridMap X x (π a) (π b))).obj T
  let C := fun b : SimplexCategory => (hoCat.map (endChainsMap (X.idHom x) (π b))).obj
    ((hoCat.map (gridColumn X x (SimplexCategory.σ (0 : Fin 1)))).obj T)
  let o := (cellFunctor X x G (SimplexCategory.σ (0 : Fin 1))
    (SimplexCategory.σ (0 : Fin 1))).obj T
  have hπ : ∀ {a b : SimplexCategory} (φ : a ⟶ b), φ ≫ π b = π a := fun _ =>
    Subsingleton.elim _ _
  have ce : ∀ {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a) (g : ⦋1⦌ ⟶ b),
      (cellFunctor X x G f g).obj (D a b) = o := fun f g =>
    cellFunctor_obj_map_gridMap G _ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _) T
  have hD : ∀ {a a' b b' : SimplexCategory} (φ : a' ⟶ a) (ψ : b' ⟶ b),
      (hoCat.map (gridMap X x φ ψ)).obj (D a b) = D a' b' := fun φ ψ =>
    map_gridMap_obj_map_gridMap _ φ _ ψ (hπ φ) (hπ ψ) T
  have hC : ∀ {a b : SimplexCategory} (f : ⦋1⦌ ⟶ a),
      (hoCat.map (gridColumn X x f)).obj (D a b) = C b := fun f =>
    map_gridColumn_obj_map_gridMap _ _ (Subsingleton.elim _ _) T
  have ev : ∀ {b : SimplexCategory} (g : ⦋1⦌ ⟶ b),
      (edgeFunctor (X.homSpace x x) (X.idHom x) G g).obj (C b) = o := fun {b} g =>
    (congrArg (edgeFunctor (X.homSpace x x) (X.idHom x) G g).obj
      (hC (a := ⦋1⦌) (b := b) (𝟙 ⦋1⦌)).symm).trans (ce (𝟙 ⦋1⦌) g)
  have hE : ∀ {b b' : SimplexCategory} (ψ : b' ⟶ b),
      (hoCat.map (endChainsMap (X.idHom x) ψ)).obj (C b) = C b' := fun {b b'} ψ =>
    ((congrArg (hoCat.map (endChainsMap (X.idHom x) ψ)).obj
        (hC (a := ⦋1⦌) (b := b) (𝟙 ⦋1⦌)).symm).trans
      (map_gridColumn_obj_map_gridMap (𝟙 ⦋1⦌) ψ (Category.comp_id _) _).symm).trans
      ((congrArg (hoCat.map (gridColumn X x (𝟙 ⦋1⦌))).obj (hD (𝟙 ⦋1⦌) ψ)).trans (hC _))
  let τ₀ : o ⊗ o ⟶ o :=
    (eqToHom (ev (SimplexCategory.δ (0 : Fin 3))).symm ⊗ₘ
        eqToHom (ev (SimplexCategory.δ (2 : Fin 3))).symm) ≫
      τ.hom.app (C ⦋2⦌) ≫ eqToHom (ev (SimplexCategory.δ (1 : Fin 3)))
  let η₀ : o ⊗ o ⟶ o :=
    (eqToHom (ce (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).symm ⊗ₘ
        eqToHom (ce (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)).symm) ≫
      η.hom.app (D ⦋2⦌ ⦋1⦌) ≫ eqToHom (ce (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))
  let u : 𝟙_ B ≅ o := uτ.app (C ⦋0⦌) ≪≫ eqToIso (ev (SimplexCategory.σ (0 : Fin 1)))
  let v : 𝟙_ B ≅ o :=
    uη.app (D ⦋0⦌ ⦋1⦌) ≪≫ eqToIso (ce (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌))
  have h : u.hom = v.hom := by
    refine unit_eq_of_interchange u v τ₀ η₀ ?_ ?_ ?_
    · refine leftUnitor_of_conj _ _ (ev _) (ev _) ?_ (compositeIsoAt_conj τ (ev _) (ev _)
        (ev _) (SimplexCategory.σ (1 : Fin 2)) _ _ _ (hE _) (ev _) (ev _) (ev _))
        (hl (C ⦋1⦌))
      rw [app_eq_conj uτ.hom (hE (SimplexCategory.δ (0 : Fin 2)))]
      simp [edgeCompIso, u]
    · refine leftUnitor_of_conj _ _ (ce _ _) (ce _ _) ?_ (horizontalIsoAt_conj η
        (ce _ _) (ce _ _) (ce _ _) (SimplexCategory.σ (0 : Fin 2)) (𝟙 _) _ _ _
        (hD _ _) (ce _ _) (ce _ _) (ce _ _)) (hhl (D ⦋1⦌ ⦋1⦌))
      rw [app_eq_conj uη.hom (hD (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋1⦌))]
      simp [cellCompIso, v]
    · have hor := fun g : ⦋1⦌ ⟶ ⦋2⦌ => horizontalIsoAt_conj η
        (ce (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)) (ce (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌))
        (ce (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)) (𝟙 ⦋2⦌) g (Category.comp_id _)
        (Category.comp_id _) (Category.comp_id _) (hD (𝟙 ⦋2⦌) g)
        (ce (SimplexCategory.δ (2 : Fin 3)) g) (ce (SimplexCategory.δ (0 : Fin 3)) g)
        (ce (SimplexCategory.δ (1 : Fin 3)) g)
      have ver := fun f : ⦋1⦌ ⟶ ⦋2⦌ => compositeIsoAt_conj τ
        (ev (SimplexCategory.δ (0 : Fin 3))) (ev (SimplexCategory.δ (2 : Fin 3)))
        (ev (SimplexCategory.δ (1 : Fin 3))) (𝟙 ⦋2⦌) (Category.comp_id _) (Category.comp_id _)
        (Category.comp_id _)
        ((congrArg (hoCat.map (endChainsMap (X.idHom x) (𝟙 ⦋2⦌))).obj (hC f)).trans (hE (𝟙 ⦋2⦌)))
        (ce f (SimplexCategory.δ (0 : Fin 3))) (ce f (SimplexCategory.δ (2 : Fin 3)))
        (ce f (SimplexCategory.δ (1 : Fin 3)))
      exact interchange_of_conj τ₀ η₀
        (ce (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ (0 : Fin 3)))
        (ce (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.δ (0 : Fin 3)))
        (ce (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ (2 : Fin 3)))
        (ce (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.δ (2 : Fin 3)))
        (ce (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (0 : Fin 3)))
        (ce (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (2 : Fin 3)))
        (ce (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.δ (1 : Fin 3)))
        (ce (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ (1 : Fin 3)))
        (ce (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.δ (1 : Fin 3)))
        (hor (SimplexCategory.δ (0 : Fin 3))) (hor (SimplexCategory.δ (2 : Fin 3)))
        (ver (SimplexCategory.δ (1 : Fin 3))) (ver (SimplexCategory.δ (2 : Fin 3)))
        (ver (SimplexCategory.δ (0 : Fin 3))) (hor (SimplexCategory.δ (1 : Fin 3)))
        (hI (D ⦋2⦌ ⦋2⦌))
  have e0 : C ⦋0⦌ = (hoCat.map (gridColumn X x (SimplexCategory.σ (0 : Fin 1)))).obj T := by
    have e : π ⦋0⦌ = 𝟙 _ := Subsingleton.elim _ _
    simp only [C, e]
    rw [show endChainsMap (X.idHom x) (𝟙 ⦋0⦌) = 𝟙 _ from (endChains _ _).map_id (op ⦋0⦌),
      hoCat.map_id, Functor.id_obj]
  have e1 : D ⦋0⦌ ⦋1⦌ =
      (hoCat.map (gridMap X x (𝟙 ⦋0⦌) (SimplexCategory.σ (0 : Fin 1)))).obj T := by
    simp only [D, show π ⦋0⦌ = 𝟙 _ from Subsingleton.elim _ _,
      show π ⦋1⦌ = SimplexCategory.σ (0 : Fin 1) from Subsingleton.elim _ _]
  simp only [u, v, Iso.trans_hom, Iso.app_hom, eqToIso.hom] at h
  rw [app_eq_conj uτ.hom e0, app_eq_conj uη.hom e1] at h
  simp only [cellCompIso, eqToIso.inv, Functor.const_obj_obj, eqToHom_refl, Category.id_comp,
    Category.assoc, eqToHom_trans] at h ⊢
  have hh := congrArg (· ≫ eqToHom ((ev (SimplexCategory.σ (0 : Fin 1))).symm.trans
    (congrArg (edgeFunctor (X.homSpace x x) (X.idHom x) G
      (SimplexCategory.σ (0 : Fin 1))).obj e0))) h
  simp only [eqToHom_refl, eqToHom_trans, Category.assoc, Category.comp_id] at hh
  exact hh

end Units

end HigherFusion

end
