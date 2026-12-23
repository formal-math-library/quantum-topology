/-
The interchange of the units of the two compositions of double loops.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.CompositeAt
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.UnitsAgree

/-!
# Composites of units

Let a braided category be compared with the endomorphisms of the identity of an object. Each of the
two compositions preserves the units of the other one. This need not be asked: on a two by two grid
whose rows are all equal, or whose columns are, the left unit law and the interchange say that the
defect of the composite of two units is its own square.

* `FurtherNotions.LoopUnits.tensorHom_comp_eq_of_rows`, `tensorHom_comp_eq_of_columns`: the algebra.
* `FurtherNotions.LoopUnits.unitIso_tensorHom_comp_horizontalIsoAt`: the composite along `x` of two
  units of the composition along the identity of `x`.
* `FurtherNotions.LoopUnits.horizontalUnitIso_tensorHom_comp`: the composite along the identity of `x`
  of two units of the composition along `x`.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory BraidedCategory HigherCat
  HigherCat.NUpleSimplicialSpace HigherFusion

noncomputable section

namespace FurtherNotions.LoopUnits

section Algebra

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- A product with left unit `u` multiplies two copies of `u` to `u`. -/
theorem tensorHom_comp_of_leftUnitor {a : B} (u : 𝟙_ B ⟶ a) (τ : a ⊗ a ⟶ a)
    (h : (λ_ a).hom = u ▷ a ≫ τ) : (u ⊗ₘ u) ≫ τ = (λ_ (𝟙_ B)).hom ≫ u := by
  rw [tensorHom_def', Category.assoc, ← h, leftUnitor_naturality]

/-- A product with left unit `u` multiplies two multiples of `u` by one scalar `s` to the multiple
by its square. -/
theorem smul_tensorHom_comp_of_leftUnitor {a : B} (s : 𝟙_ B ⟶ 𝟙_ B) (u : 𝟙_ B ⟶ a)
    (τ : a ⊗ a ⟶ a) (h : (λ_ a).hom = u ▷ a ≫ τ) :
    (s ⊗ₘ s) ≫ (u ⊗ₘ u) ≫ τ = (λ_ (𝟙_ B)).hom ≫ s ≫ s ≫ u := by
  rw [tensorHom_comp_of_leftUnitor u τ h, tensorHom_def, Category.assoc,
    leftUnitor_naturality_assoc, unitors_equal, rightUnitor_naturality_assoc]

variable [BraidedCategory B]

/-- Exchanging the middle factors of four units changes nothing. -/
theorem tensorμ_unit_comp :
    tensorμ (𝟙_ B) (𝟙_ B) (𝟙_ B) (𝟙_ B) ≫ ((λ_ (𝟙_ B)).hom ⊗ₘ (λ_ (𝟙_ B)).hom) =
      ((λ_ (𝟙_ B)).hom ⊗ₘ (λ_ (𝟙_ B)).hom) := by
  have h : tensorμ (𝟙_ B) (𝟙_ B) (𝟙_ B) (𝟙_ B) ≫ ((λ_ (𝟙_ B)).hom ⊗ₘ (λ_ (𝟙_ B)).hom) =
      (λ_ (𝟙_ B)).hom ▷ (𝟙_ B ⊗ 𝟙_ B) ≫ (λ_ (𝟙_ B ⊗ 𝟙_ B)).hom := by
    rw [tensor_left_unitality, ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight,
      Category.id_comp]
  rw [h]
  monoidal

variable {a b c : B} (u : 𝟙_ B ≅ a) (v : 𝟙_ B ≅ b) (w : 𝟙_ B ≅ c)

/-- An invertible product of `a` and `b` that is multiplicative for unital products sends the
units to the unit. -/
theorem tensorHom_comp_eq_of_rows {τ : a ⊗ a ⟶ a} {τ' : b ⊗ b ⟶ b} {τ'' : c ⊗ c ⟶ c}
    (hu : (λ_ a).hom = u.hom ▷ a ≫ τ) (hv : (λ_ b).hom = v.hom ▷ b ≫ τ')
    (hw : (λ_ c).hom = w.hom ▷ c ≫ τ'') (h : a ⊗ b ≅ c)
    (e : (h.hom ⊗ₘ h.hom) ≫ τ'' = tensorμ a b a b ≫ (τ ⊗ₘ τ') ≫ h.hom) :
    (u.hom ⊗ₘ v.hom) ≫ h.hom = (λ_ (𝟙_ B)).hom ≫ w.hom := by
  let s : 𝟙_ B ⟶ 𝟙_ B := (λ_ (𝟙_ B)).inv ≫ (u.hom ⊗ₘ v.hom) ≫ h.hom ≫ w.inv
  have hs : (u.hom ⊗ₘ v.hom) ≫ h.hom = (λ_ (𝟙_ B)).hom ≫ s ≫ w.hom := by simp [s]
  have he := congrArg (((u.hom ⊗ₘ v.hom) ⊗ₘ (u.hom ⊗ₘ v.hom)) ≫ ·) e
  simp only [tensorHom_comp_tensorHom_assoc, tensorμ_natural_assoc, hs,
    tensorHom_comp_of_leftUnitor _ _ hu, tensorHom_comp_of_leftUnitor _ _ hv] at he
  simp only [← tensorHom_comp_tensorHom, Category.assoc] at he
  rw [smul_tensorHom_comp_of_leftUnitor s _ _ hw, hs, reassoc_of% (tensorμ_unit_comp (B := B)),
    cancel_epi, cancel_epi, cancel_epi] at he
  rw [hs, he]

/-- An invertible product of `a` and `b` that preserves unital products on the two sides sends the
units to the unit. -/
theorem tensorHom_comp_eq_of_columns {η : a ⊗ a ⟶ a} {η' : b ⊗ b ⟶ b} {η'' : c ⊗ c ⟶ c}
    (hu : (λ_ a).hom = u.hom ▷ a ≫ η) (hv : (λ_ b).hom = v.hom ▷ b ≫ η')
    (hw : (λ_ c).hom = w.hom ▷ c ≫ η'') (h : a ⊗ b ≅ c)
    (e : (η ⊗ₘ η') ≫ h.hom = tensorμ a a b b ≫ (h.hom ⊗ₘ h.hom) ≫ η'') :
    (u.hom ⊗ₘ v.hom) ≫ h.hom = (λ_ (𝟙_ B)).hom ≫ w.hom := by
  let s : 𝟙_ B ⟶ 𝟙_ B := (λ_ (𝟙_ B)).inv ≫ (u.hom ⊗ₘ v.hom) ≫ h.hom ≫ w.inv
  have hs : (u.hom ⊗ₘ v.hom) ≫ h.hom = (λ_ (𝟙_ B)).hom ≫ s ≫ w.hom := by simp [s]
  have he := congrArg (((u.hom ⊗ₘ u.hom) ⊗ₘ (v.hom ⊗ₘ v.hom)) ≫ ·) e
  simp only [tensorHom_comp_tensorHom_assoc, tensorμ_natural_assoc, hs,
    tensorHom_comp_of_leftUnitor _ _ hu, tensorHom_comp_of_leftUnitor _ _ hv] at he
  simp only [← tensorHom_comp_tensorHom, Category.assoc] at he
  rw [smul_tensorHom_comp_of_leftUnitor s _ _ hw, hs, reassoc_of% (tensorμ_unit_comp (B := B)),
    cancel_epi, cancel_epi, cancel_epi] at he
  rw [hs, ← he]

/-- An interchange read at equal objects. -/
theorem interchange_of_eq {W X Y Z P Q R S U W' X' Y' Z' P' Q' R' S' U' : B} (hW : W = W')
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hP : P = P') (hQ : Q = Q') (hR : R = R')
    (hS : S = S') (hU : U = U') {a₁ : W ⊗ X ⟶ P} {a₂ : Y ⊗ Z ⟶ Q} {a₃ : P ⊗ Q ⟶ R}
    {a₄ : W ⊗ Y ⟶ S} {a₅ : X ⊗ Z ⟶ U} {a₆ : S ⊗ U ⟶ R} {b₁ : W' ⊗ X' ⟶ P'} {b₂ : Y' ⊗ Z' ⟶ Q'}
    {b₃ : P' ⊗ Q' ⟶ R'} {b₄ : W' ⊗ Y' ⟶ S'} {b₅ : X' ⊗ Z' ⟶ U'} {b₆ : S' ⊗ U' ⟶ R'}
    (h₁ : a₁ = (eqToHom hW ⊗ₘ eqToHom hX) ≫ b₁ ≫ eqToHom hP.symm)
    (h₂ : a₂ = (eqToHom hY ⊗ₘ eqToHom hZ) ≫ b₂ ≫ eqToHom hQ.symm)
    (h₃ : a₃ = (eqToHom hP ⊗ₘ eqToHom hQ) ≫ b₃ ≫ eqToHom hR.symm)
    (h₄ : a₄ = (eqToHom hW ⊗ₘ eqToHom hY) ≫ b₄ ≫ eqToHom hS.symm)
    (h₅ : a₅ = (eqToHom hX ⊗ₘ eqToHom hZ) ≫ b₅ ≫ eqToHom hU.symm)
    (h₆ : a₆ = (eqToHom hS ⊗ₘ eqToHom hU) ≫ b₆ ≫ eqToHom hR.symm)
    (e : (a₁ ⊗ₘ a₂) ≫ a₃ = tensorμ W X Y Z ≫ (a₄ ⊗ₘ a₅) ≫ a₆) :
    (b₁ ⊗ₘ b₂) ≫ b₃ = tensorμ W' X' Y' Z' ≫ (b₄ ⊗ₘ b₅) ≫ b₆ := by
  subst hW hX hY hZ hP hQ hR hS hU
  simpa [h₁, h₂, h₃, h₄, h₅, h₆] using e

end Algebra

section Units

open SimplexCategory (δ σ)

variable {n : ℕ} {B : Type w} [Category.{v} B]

/-- Images of a chain of endomorphisms under two maps of simplices. -/
theorem map_endChainsMap_obj_map_endChainsMap {Y : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj}
    {a b c : SimplexCategory} (φ : b ⟶ a) (ψ : c ⟶ b) {χ : c ⟶ a} (h : ψ ≫ φ = χ)
    (T : hoCat (endChainSpace Y y a)) :
    (hoCat.map (endChainsMap y ψ)).obj ((hoCat.map (endChainsMap y φ)).obj T) =
      (hoCat.map (endChainsMap y χ)).obj T := by
  subst h
  rw [← Functor.comp_obj, ← hoCat.map_comp,
    show endChainsMap y (ψ ≫ φ) = endChainsMap y φ ≫ endChainsMap y ψ from
      (endChains Y y).map_comp φ.op ψ.op]

/-- The identity map of simplices does not change a chain. -/
theorem map_id_endChainsMap_obj {Y : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj}
    {a : SimplexCategory} (S : hoCat (endChainSpace Y y a)) :
    (hoCat.map (endChainsMap y (𝟙 a))).obj S = S := by
  rw [show endChainsMap y (𝟙 a) = 𝟙 _ from (endChains Y y).map_id (op a), hoCat.map_id,
    Functor.id_obj]

section Chains

variable {Y : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj} {G : hoCat (Y.homSpace y y) ⥤ B}

/-- The value at an edge of an image is the value at the image edge. -/
theorem edgeFunctor_obj_map_endChainsMap {a b : SimplexCategory} (φ : b ⟶ a) {f : ⦋1⦌ ⟶ b}
    {c : ⦋1⦌ ⟶ a} (h : f ≫ φ = c) (T : hoCat (endChainSpace Y y a)) :
    (edgeFunctor Y y G f).obj ((hoCat.map (endChainsMap y φ)).obj T) =
      (edgeFunctor Y y G c).obj T := by
  subst h
  rw [edgeFunctor, edgeFunctor, ← endChainsMap_comp_chainEdge, hoCat.map_comp]
  rfl

variable [MonoidalCategory B] (τ : (edgeFunctor Y y G (δ (0 : Fin 3))).prod'
      (edgeFunctor Y y G (δ (2 : Fin 3))) ⋙ tensor B ≅
    edgeFunctor Y y G (δ (1 : Fin 3)))

/-- The comparison of a composite read at the image of the chain in the triangle. -/
theorem compositeIsoAt_hom {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a}
    (hp : δ (0 : Fin 3) ≫ φ = p) (hq : δ (2 : Fin 3) ≫ φ = q)
    (hr : δ (1 : Fin 3) ≫ φ = r) (T : hoCat (endChainSpace Y y a))
    {S : hoCat (endChainSpace Y y ⦋2⦌)} (hS : (hoCat.map (endChainsMap y φ)).obj T = S)
    (ea : (edgeFunctor Y y G p).obj T = (edgeFunctor Y y G (δ (0 : Fin 3))).obj S)
    (eb : (edgeFunctor Y y G q).obj T = (edgeFunctor Y y G (δ (2 : Fin 3))).obj S)
    (er : (edgeFunctor Y y G (δ (1 : Fin 3))).obj S =
      (edgeFunctor Y y G r).obj T) :
    (compositeIsoAt Y y G τ φ hp hq hr T).hom =
      (eqToHom ea ⊗ₘ eqToHom eb) ≫ τ.hom.app S ≫ eqToHom er := by
  subst hS
  simp [compositeIsoAt, edgeCompIso]

/-- The comparison of a composite at an image is that at the image triangle. -/
theorem compositeIsoAt_map_endChainsMap {a b : SimplexCategory} (ψ : b ⟶ a) (φ : ⦋2⦌ ⟶ b)
    {p q r : ⦋1⦌ ⟶ b} {φ' : ⦋2⦌ ⟶ a} {p' q' r' : ⦋1⦌ ⟶ a} (hφ : φ ≫ ψ = φ')
    (hp : δ (0 : Fin 3) ≫ φ = p) (hq : δ (2 : Fin 3) ≫ φ = q)
    (hr : δ (1 : Fin 3) ≫ φ = r)
    (hp' : δ (0 : Fin 3) ≫ φ' = p') (hq' : δ (2 : Fin 3) ≫ φ' = q')
    (hr' : δ (1 : Fin 3) ≫ φ' = r') (T : hoCat (endChainSpace Y y a))
    {S : hoCat (endChainSpace Y y b)} (hS : (hoCat.map (endChainsMap y ψ)).obj T = S)
    (ea : (edgeFunctor Y y G p).obj S = (edgeFunctor Y y G p').obj T)
    (eb : (edgeFunctor Y y G q).obj S = (edgeFunctor Y y G q').obj T)
    (er : (edgeFunctor Y y G r').obj T = (edgeFunctor Y y G r).obj S) :
    (compositeIsoAt Y y G τ φ hp hq hr S).hom =
      (eqToHom ea ⊗ₘ eqToHom eb) ≫ (compositeIsoAt Y y G τ φ' hp' hq' hr' T).hom ≫
        eqToHom er := by
  subst hS
  have k : ∀ {f : ⦋1⦌ ⟶ ⦋2⦌} {c : ⦋1⦌ ⟶ a}, f ≫ φ' = c → (edgeFunctor Y y G c).obj T =
      (edgeFunctor Y y G f).obj ((hoCat.map (endChainsMap y φ')).obj T) := fun h =>
    (edgeFunctor_obj_map_endChainsMap φ' h T).symm
  rw [compositeIsoAt_hom τ φ hp hq hr _ (map_endChainsMap_obj_map_endChainsMap ψ φ hφ T)
      (ea.trans (k hp')) (eb.trans (k hq')) ((k hr').symm.trans er),
    compositeIsoAt_hom τ φ' hp' hq' hr' T rfl (k hp') (k hq') (k hr').symm]
  simp [tensorHom_comp_tensorHom_assoc]

/-- The left unit law at a chain of equal objects: the product of the identity with itself. -/
theorem leftUnitor_of_const
    (uτ : (Functor.const (hoCat (endChainSpace Y y ⦋0⦌))).obj (𝟙_ B) ≅
      edgeFunctor Y y G (σ (0 : Fin 1)))
    (hl : ∀ T : hoCat (endChainSpace Y y ⦋1⦌),
      (λ_ ((edgeFunctor Y y G (𝟙 ⦋1⦌)).obj T)).hom =
        ((uτ.hom.app ((hoCat.map (endChainsMap y (δ (0 : Fin 2)))).obj T) ≫
            (edgeCompIso Y y G (δ (0 : Fin 2)) rfl T).inv) ▷
              (edgeFunctor Y y G (𝟙 ⦋1⦌)).obj T) ≫
          (compositeIsoAt Y y G τ (σ (1 : Fin 2))
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    {φ : ⦋2⦌ ⟶ ⦋0⦌} {hp : δ (0 : Fin 3) ≫ φ = σ (0 : Fin 1)}
    {hq : δ (2 : Fin 3) ≫ φ = σ (0 : Fin 1)}
    {hr : δ (1 : Fin 3) ≫ φ = σ (0 : Fin 1)}
    (S : hoCat (endChainSpace Y y ⦋0⦌)) :
    (λ_ ((edgeFunctor Y y G (σ (0 : Fin 1))).obj S)).hom =
      (uτ.app S).hom ▷ (edgeFunctor Y y G (σ (0 : Fin 1))).obj S ≫
        (compositeIsoAt Y y G τ φ hp hq hr S).hom := by
  have h₁ : (hoCat.map (endChainsMap y (δ (0 : Fin 2)))).obj
      ((hoCat.map (endChainsMap y (σ (0 : Fin 1)))).obj S) = S := by
    rw [map_endChainsMap_obj_map_endChainsMap _ _ (Subsingleton.elim _ (𝟙 ⦋0⦌)),
      map_id_endChainsMap_obj]
  have ev : ∀ f : ⦋1⦌ ⟶ ⦋1⦌, (edgeFunctor Y y G f).obj
      ((hoCat.map (endChainsMap y (σ (0 : Fin 1)))).obj S) =
        (edgeFunctor Y y G (σ (0 : Fin 1))).obj S := fun f =>
    edgeFunctor_obj_map_endChainsMap _ (Subsingleton.elim _ _) S
  refine leftUnitor_of_conj _ _ (ev _) (ev _) ?_ (compositeIsoAt_map_endChainsMap τ
    (σ (0 : Fin 1)) (σ (1 : Fin 2)) (Subsingleton.elim _ φ)
    _ _ _ hp hq hr S rfl (ev _) (ev _) (ev _).symm) (hl _)
  rw [app_eq_conj uτ.hom h₁]
  simp [edgeCompIso]

end Chains

section Grids

variable [MonoidalCategory B] {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
  {G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B}
  (η : (cellFunctor X x G (δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
      (cellFunctor X x G (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
    cellFunctor X x G (δ (1 : Fin 3)) (𝟙 ⦋1⦌))
  (uη : (Functor.const (hoCat (gridSpace X x ⦋0⦌ ⦋1⦌))).obj (𝟙_ B) ≅
    cellFunctor X x G (σ (0 : Fin 1)) (𝟙 ⦋1⦌))

/-- The unit of composition along `x` at a row of a grid of identities along `x`. -/
def rowUnitIso {b : SimplexCategory} (g : ⦋1⦌ ⟶ b) (T : hoCat (gridSpace X x ⦋0⦌ b)) :
    𝟙_ B ≅ (cellFunctor X x G (σ (0 : Fin 1)) g).obj T :=
  uη.app ((hoCat.map (gridMap X x (𝟙 ⦋0⦌) g)).obj T) ≪≫
    (cellCompIso X x G (𝟙 ⦋0⦌) g (Category.comp_id _) (Category.id_comp _) T).symm

/-- The left unit law along `x` at a row of identities along `x`. -/
theorem horizontalLeftUnitor_of_const
    (hhl : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
      (λ_ ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
        ((uη.hom.app ((hoCat.map (gridMap X x (δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
            (cellCompIso X x G (δ (1 : Fin 2)) (𝟙 ⦋1⦌) rfl (Category.id_comp _) T).inv) ▷
              (cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T) ≫
          (horizontalIsoAt X x G η (σ (0 : Fin 2)) (𝟙 ⦋1⦌)
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    {φ : ⦋2⦌ ⟶ ⦋0⦌} {hp : δ (2 : Fin 3) ≫ φ = σ (0 : Fin 1)}
    {hq : δ (0 : Fin 3) ≫ φ = σ (0 : Fin 1)}
    {hr : δ (1 : Fin 3) ≫ φ = σ (0 : Fin 1)}
    {b : SimplexCategory} (g : ⦋1⦌ ⟶ b) (T : hoCat (gridSpace X x ⦋0⦌ b)) :
    (λ_ ((cellFunctor X x G (σ (0 : Fin 1)) g).obj T)).hom =
      (rowUnitIso uη g T).hom ▷ _ ≫ (horizontalIsoAt X x G η φ g hp hq hr T).hom := by
  have ce : ∀ f : ⦋1⦌ ⟶ ⦋1⦌, (cellFunctor X x G f (𝟙 ⦋1⦌)).obj
      ((hoCat.map (gridMap X x (σ (0 : Fin 1)) g)).obj T) =
        (cellFunctor X x G (σ (0 : Fin 1)) g).obj T := fun f =>
    cellFunctor_obj_map_gridMap G _ _ (Subsingleton.elim _ _) (Category.id_comp g) T
  refine leftUnitor_of_conj _ _ (ce _) (ce _) ?_ (horizontalIsoAt_map_gridMap η
    (σ (0 : Fin 1)) g (σ (0 : Fin 2)) (𝟙 ⦋1⦌)
    (Subsingleton.elim _ φ) (Category.id_comp g) _ _ _ hp hq hr T (ce _) (ce _) (ce _).symm) (hhl _)
  rw [app_eq_conj uη.hom (map_gridMap_obj_map_gridMap (σ (0 : Fin 1))
    (δ (1 : Fin 2)) g (𝟙 ⦋1⦌) (Subsingleton.elim _ (𝟙 ⦋0⦌)) (Category.id_comp g) T)]
  simp [cellCompIso, rowUnitIso]

end Grids

section Loops

variable [MonoidalCategory B] [BraidedCategory B] {X : NUpleSimplicialSpace.{u} (n + 3)}
  {x : X.Obj} {G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B}
  (τ : (edgeFunctor (X.homSpace x x) (X.idHom x) G (δ (0 : Fin 3))).prod'
      (edgeFunctor (X.homSpace x x) (X.idHom x) G (δ (2 : Fin 3))) ⋙ tensor B ≅
    edgeFunctor (X.homSpace x x) (X.idHom x) G (δ (1 : Fin 3)))
  (η : (cellFunctor X x G (δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
      (cellFunctor X x G (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
    cellFunctor X x G (δ (1 : Fin 3)) (𝟙 ⦋1⦌))
  (hI : ∀ T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌),
    ((horizontalIsoAt X x G η (𝟙 ⦋2⦌) (δ (0 : Fin 3))
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom ⊗ₘ
        (horizontalIsoAt X x G η (𝟙 ⦋2⦌) (δ (2 : Fin 3))
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom) ≫
      (compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌)
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
        ((hoCat.map (gridColumn X x (δ (1 : Fin 3)))).obj T)).hom =
    tensorμ ((cellFunctor X x G (δ (2 : Fin 3)) (δ (0 : Fin 3))).obj T)
        ((cellFunctor X x G (δ (0 : Fin 3)) (δ (0 : Fin 3))).obj T)
        ((cellFunctor X x G (δ (2 : Fin 3)) (δ (2 : Fin 3))).obj T)
        ((cellFunctor X x G (δ (0 : Fin 3)) (δ (2 : Fin 3))).obj T) ≫
      ((compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌)
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
          ((hoCat.map (gridColumn X x (δ (2 : Fin 3)))).obj T)).hom ⊗ₘ
        (compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (𝟙 ⦋2⦌)
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
          ((hoCat.map (gridColumn X x (δ (0 : Fin 3)))).obj T)).hom) ≫
        (horizontalIsoAt X x G η (𝟙 ⦋2⦌) (δ (1 : Fin 3))
          (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom)

include hI

/-- The left unit law and the interchange force composition along `x` to preserve the units of
composition along the identity of `x`. -/
theorem unitIso_tensorHom_comp_horizontalIsoAt
    (uτ : (Functor.const (hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋0⦌))).obj (𝟙_ B) ≅
      edgeFunctor (X.homSpace x x) (X.idHom x) G (σ (0 : Fin 1)))
    (hl : ∀ T : hoCat (endChainSpace (X.homSpace x x) (X.idHom x) ⦋1⦌),
      (λ_ ((edgeFunctor (X.homSpace x x) (X.idHom x) G (𝟙 ⦋1⦌)).obj T)).hom =
        ((uτ.hom.app ((hoCat.map (endChainsMap (X.idHom x) (δ (0 : Fin 2)))).obj T) ≫
            (edgeCompIso (X.homSpace x x) (X.idHom x) G (δ (0 : Fin 2)) rfl T).inv) ▷
              (edgeFunctor (X.homSpace x x) (X.idHom x) G (𝟙 ⦋1⦌)).obj T) ≫
          (compositeIsoAt (X.homSpace x x) (X.idHom x) G τ (σ (1 : Fin 2))
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    (T : hoCat (gridSpace X x ⦋2⦌ ⦋0⦌)) :
    (uτ.hom.app ((hoCat.map (gridColumn X x (δ (2 : Fin 3)))).obj T) ⊗ₘ
        uτ.hom.app ((hoCat.map (gridColumn X x (δ (0 : Fin 3)))).obj T)) ≫
      (horizontalIsoAt X x G η (𝟙 ⦋2⦌) (σ (0 : Fin 1))
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom =
    (λ_ (𝟙_ B)).hom ≫ uτ.hom.app ((hoCat.map (gridColumn X x (δ (1 : Fin 3)))).obj T) := by
  let π : ⦋2⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋2⦌ ⦋0⦌ 0
  have hπ : ∀ g : ⦋1⦌ ⟶ ⦋2⦌, g ≫ π = σ (0 : Fin 1) := fun _ => Subsingleton.elim _ _
  have ce : ∀ f g : ⦋1⦌ ⟶ ⦋2⦌, (cellFunctor X x G f g).obj
      ((hoCat.map (gridMap X x (𝟙 ⦋2⦌) π)).obj T) =
        (cellFunctor X x G f (σ (0 : Fin 1))).obj T := fun f g =>
    cellFunctor_obj_map_gridMap G _ _ (Category.comp_id f) (hπ g) T
  have hor := fun g : ⦋1⦌ ⟶ ⦋2⦌ => horizontalIsoAt_map_gridMap η (𝟙 ⦋2⦌) π (𝟙 ⦋2⦌) g
    (Category.comp_id _) (hπ g) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T (ce _ g) (ce _ g)
    (ce _ g).symm
  have ver := fun f : ⦋1⦌ ⟶ ⦋2⦌ => compositeIsoAt_map_endChainsMap τ π (𝟙 ⦋2⦌)
    (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (hπ _) (hπ _) (hπ _) ((hoCat.map (gridColumn X x f)).obj T)
    (map_gridColumn_obj_map_gridMap _ _ (Category.comp_id f) T).symm (ce f _) (ce f _) (ce f _).symm
  have e := interchange_of_eq (ce (δ (2 : Fin 3)) (δ (0 : Fin 3)))
    (ce (δ (0 : Fin 3)) (δ (0 : Fin 3))) (ce (δ (2 : Fin 3)) (δ (2 : Fin 3)))
    (ce (δ (0 : Fin 3)) (δ (2 : Fin 3)))
    (ce (δ (1 : Fin 3)) (δ (0 : Fin 3))) (ce (δ (1 : Fin 3)) (δ (2 : Fin 3)))
    (ce (δ (1 : Fin 3)) (δ (1 : Fin 3))) (ce (δ (2 : Fin 3)) (δ (1 : Fin 3)))
    (ce (δ (0 : Fin 3)) (δ (1 : Fin 3))) (hor (δ (0 : Fin 3))) (hor (δ (2 : Fin 3)))
    (ver (δ (1 : Fin 3))) (ver (δ (2 : Fin 3))) (ver (δ (0 : Fin 3))) (hor (δ (1 : Fin 3))) (hI _)
  exact tensorHom_comp_eq_of_rows (uτ.app ((hoCat.map (gridColumn X x (δ (2 : Fin 3)))).obj T))
    (uτ.app ((hoCat.map (gridColumn X x (δ (0 : Fin 3)))).obj T))
    (uτ.app ((hoCat.map (gridColumn X x (δ (1 : Fin 3)))).obj T))
    (leftUnitor_of_const τ uτ hl _) (leftUnitor_of_const τ uτ hl _)
    (leftUnitor_of_const τ uτ hl _) (horizontalIsoAt X x G η (𝟙 ⦋2⦌) (σ (0 : Fin 1))
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T) e

/-- The left unit law along `x` and the interchange force composition along the identity of `x` to
preserve the units of composition along `x`. -/
theorem horizontalUnitIso_tensorHom_comp
    (uη : (Functor.const (hoCat (gridSpace X x ⦋0⦌ ⦋1⦌))).obj (𝟙_ B) ≅
      cellFunctor X x G (σ (0 : Fin 1)) (𝟙 ⦋1⦌))
    (hhl : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
      (λ_ ((cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
        ((uη.hom.app ((hoCat.map (gridMap X x (δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
            (cellCompIso X x G (δ (1 : Fin 2)) (𝟙 ⦋1⦌) rfl (Category.id_comp _) T).inv) ▷
              (cellFunctor X x G (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T) ≫
          (horizontalIsoAt X x G η (σ (0 : Fin 2)) (𝟙 ⦋1⦌)
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    (T : hoCat (gridSpace X x ⦋0⦌ ⦋2⦌)) :
    ((uη.hom.app ((hoCat.map (gridMap X x (𝟙 ⦋0⦌) (δ (0 : Fin 3)))).obj T) ≫
          (cellCompIso X x G (𝟙 ⦋0⦌) _ (Category.comp_id _) (Category.id_comp _) T).inv) ⊗ₘ
        (uη.hom.app ((hoCat.map (gridMap X x (𝟙 ⦋0⦌) (δ (2 : Fin 3)))).obj T) ≫
          (cellCompIso X x G (𝟙 ⦋0⦌) _ (Category.comp_id _) (Category.id_comp _) T).inv)) ≫
      τ.hom.app ((hoCat.map (gridColumn X x (σ (0 : Fin 1)))).obj T) =
    (λ_ (𝟙_ B)).hom ≫
      uη.hom.app ((hoCat.map (gridMap X x (𝟙 ⦋0⦌) (δ (1 : Fin 3)))).obj T) ≫
        (cellCompIso X x G (𝟙 ⦋0⦌) _ (Category.comp_id _) (Category.id_comp _) T).inv := by
  let π : ⦋2⦌ ⟶ ⦋0⦌ := SimplexCategory.const ⦋2⦌ ⦋0⦌ 0
  have hπ : ∀ f : ⦋1⦌ ⟶ ⦋2⦌, f ≫ π = σ (0 : Fin 1) := fun _ => Subsingleton.elim _ _
  have ce : ∀ f g : ⦋1⦌ ⟶ ⦋2⦌, (cellFunctor X x G f g).obj
      ((hoCat.map (gridMap X x π (𝟙 ⦋2⦌))).obj T) =
        (cellFunctor X x G (σ (0 : Fin 1)) g).obj T := fun f g =>
    cellFunctor_obj_map_gridMap G _ _ (hπ f) (Category.comp_id g) T
  have hor := fun g : ⦋1⦌ ⟶ ⦋2⦌ => horizontalIsoAt_map_gridMap η π (𝟙 ⦋2⦌) (𝟙 ⦋2⦌) g
    (Category.id_comp _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) (hπ _) (hπ _) (hπ _) T (ce _ g) (ce _ g) (ce _ g).symm
  have ver := fun f : ⦋1⦌ ⟶ ⦋2⦌ => compositeIsoAt_hom τ (𝟙 ⦋2⦌) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) _
    (S := (hoCat.map (gridColumn X x (σ (0 : Fin 1)))).obj T)
    (((congrArg (hoCat.map (endChainsMap (X.idHom x) (𝟙 ⦋2⦌))).obj
      (map_gridColumn_obj_map_gridMap π (𝟙 ⦋2⦌) (hπ f) T)).trans
        (map_endChainsMap_obj_map_endChainsMap _ _ (Category.comp_id _) _)).trans
          (map_id_endChainsMap_obj _)) (ce f _) (ce f _) (ce f _).symm
  have e := interchange_of_eq (ce (δ (2 : Fin 3)) (δ (0 : Fin 3)))
    (ce (δ (0 : Fin 3)) (δ (0 : Fin 3))) (ce (δ (2 : Fin 3)) (δ (2 : Fin 3)))
    (ce (δ (0 : Fin 3)) (δ (2 : Fin 3)))
    (ce (δ (1 : Fin 3)) (δ (0 : Fin 3))) (ce (δ (1 : Fin 3)) (δ (2 : Fin 3)))
    (ce (δ (1 : Fin 3)) (δ (1 : Fin 3))) (ce (δ (2 : Fin 3)) (δ (1 : Fin 3)))
    (ce (δ (0 : Fin 3)) (δ (1 : Fin 3))) (hor (δ (0 : Fin 3))) (hor (δ (2 : Fin 3)))
    (ver (δ (1 : Fin 3))) (ver (δ (2 : Fin 3))) (ver (δ (0 : Fin 3))) (hor (δ (1 : Fin 3))) (hI _)
  let h : (cellFunctor X x G (σ (0 : Fin 1)) (δ (0 : Fin 3))).obj T ⊗
      (cellFunctor X x G (σ (0 : Fin 1)) (δ (2 : Fin 3))).obj T ≅
        (cellFunctor X x G (σ (0 : Fin 1)) (δ (1 : Fin 3))).obj T :=
    τ.app ((hoCat.map (gridColumn X x (σ (0 : Fin 1)))).obj T)
  have := tensorHom_comp_eq_of_columns (rowUnitIso uη (δ (0 : Fin 3)) T)
    (rowUnitIso uη (δ (2 : Fin 3)) T) (rowUnitIso uη (δ (1 : Fin 3)) T)
    (horizontalLeftUnitor_of_const η uη hhl _ T) (horizontalLeftUnitor_of_const η uη hhl _ T)
    (horizontalLeftUnitor_of_const η uη hhl _ T) h e
  simp only [rowUnitIso, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, h] at this
  exact this

end Loops

section Constructor

variable [MonoidalCategory B] [BraidedCategory B] {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}

/-- Comparisons of the endomorphisms of the identity of `x` and comparisons for composition along
`x` that interchange exhibit `B` as the category of double loops at `x`: that the units of the two
compositions agree follows. -/
def ofInterchange (toEndComparisons : EndComparisons (X.homSpace x x) (X.idHom x) B)
    (horizontalIso : (cellFunctor X x toEndComparisons.realize (δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
        (cellFunctor X x toEndComparisons.realize (δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
      cellFunctor X x toEndComparisons.realize (δ (1 : Fin 3)) (𝟙 ⦋1⦌))
    (horizontalUnitIso : (Functor.const (hoCat (gridSpace X x ⦋0⦌ ⦋1⦌))).obj (𝟙_ B) ≅
      cellFunctor X x toEndComparisons.realize (σ (0 : Fin 1)) (𝟙 ⦋1⦌))
    (horizontalLeftUnitor_eq : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
      (λ_ ((cellFunctor X x toEndComparisons.realize (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
        ((horizontalUnitIso.hom.app
              ((hoCat.map (gridMap X x (δ (1 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
            (cellCompIso X x toEndComparisons.realize (δ (1 : Fin 2)) (𝟙 ⦋1⦌) rfl
              (Category.id_comp _) T).inv) ▷ _) ≫
          (horizontalIsoAt X x toEndComparisons.realize horizontalIso (σ (0 : Fin 2)) (𝟙 ⦋1⦌)
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    (horizontalRightUnitor_eq : ∀ T : hoCat (gridSpace X x ⦋1⦌ ⦋1⦌),
      (ρ_ ((cellFunctor X x toEndComparisons.realize (𝟙 ⦋1⦌) (𝟙 ⦋1⦌)).obj T)).hom =
        (_ ◁ (horizontalUnitIso.hom.app
              ((hoCat.map (gridMap X x (δ (0 : Fin 2)) (𝟙 ⦋1⦌))).obj T) ≫
            (cellCompIso X x toEndComparisons.realize (δ (0 : Fin 2)) (𝟙 ⦋1⦌) rfl
              (Category.id_comp _) T).inv)) ≫
          (horizontalIsoAt X x toEndComparisons.realize horizontalIso (σ (1 : Fin 2)) (𝟙 ⦋1⦌)
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    (horizontalAssociator_eq : ∀ T : hoCat (gridSpace X x ⦋3⦌ ⦋1⦌),
      (α_ _ _ _).hom ≫
        (_ ◁ (horizontalIsoAt X x toEndComparisons.realize horizontalIso (δ (0 : Fin 4)) (𝟙 ⦋1⦌)
            (r := δ (1 : Fin 3) ≫ δ (0 : Fin 4)) rfl rfl rfl T).hom) ≫
          (horizontalIsoAt X x toEndComparisons.realize horizontalIso (δ (2 : Fin 4)) (𝟙 ⦋1⦌)
            (p := δ (2 : Fin 3) ≫ δ (3 : Fin 4)) (r := δ (1 : Fin 3) ≫ δ (2 : Fin 4))
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) rfl T).hom =
      ((horizontalIsoAt X x toEndComparisons.realize horizontalIso (δ (3 : Fin 4)) (𝟙 ⦋1⦌)
            (q := δ (2 : Fin 3) ≫ δ (0 : Fin 4)) (r := δ (1 : Fin 3) ≫ δ (3 : Fin 4))
            rfl (by ext i; fin_cases i <;> rfl) rfl T).hom ▷ _) ≫
        (horizontalIsoAt X x toEndComparisons.realize horizontalIso (δ (1 : Fin 4)) (𝟙 ⦋1⦌)
            (q := δ (0 : Fin 3) ≫ δ (0 : Fin 4))
            (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
            (by ext i; fin_cases i <;> rfl) T).hom)
    (interchange_eq : ∀ T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌),
      ((horizontalIsoAt X x toEndComparisons.realize horizontalIso (𝟙 ⦋2⦌) (δ (0 : Fin 3))
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom ⊗ₘ
          (horizontalIsoAt X x toEndComparisons.realize horizontalIso (𝟙 ⦋2⦌) (δ (2 : Fin 3))
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom) ≫
        toEndComparisons.tensorIso.hom.app
          ((hoCat.map (gridColumn X x (δ (1 : Fin 3)))).obj T) =
      tensorμ ((cellFunctor X x toEndComparisons.realize (δ (2 : Fin 3)) (δ (0 : Fin 3))).obj T)
          ((cellFunctor X x toEndComparisons.realize (δ (0 : Fin 3)) (δ (0 : Fin 3))).obj T)
          ((cellFunctor X x toEndComparisons.realize (δ (2 : Fin 3)) (δ (2 : Fin 3))).obj T)
          ((cellFunctor X x toEndComparisons.realize (δ (0 : Fin 3)) (δ (2 : Fin 3))).obj T) ≫
        (toEndComparisons.tensorIso.hom.app
            ((hoCat.map (gridColumn X x (δ (2 : Fin 3)))).obj T) ⊗ₘ
          toEndComparisons.tensorIso.hom.app
            ((hoCat.map (gridColumn X x (δ (0 : Fin 3)))).obj T)) ≫
          (horizontalIsoAt X x toEndComparisons.realize horizontalIso (𝟙 ⦋2⦌) (δ (1 : Fin 3))
            (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) T).hom) :
    GridComparisons X x B where
  toEndComparisons
  horizontalIso
  horizontalUnitIso
  horizontalLeftUnitor_eq
  horizontalRightUnitor_eq
  horizontalAssociator_eq
  unit_eq := unitIso_eq_of_interchange _ _ toEndComparisons.leftUnitor_eq _ _
    horizontalLeftUnitor_eq fun T => by simpa only [compositeIsoAt_id] using interchange_eq T
  interchange_unit_eq := unitIso_tensorHom_comp_horizontalIsoAt _ _
    (fun T => by simpa only [compositeIsoAt_id] using interchange_eq T) _
    toEndComparisons.leftUnitor_eq
  unit_interchange_eq := horizontalUnitIso_tensorHom_comp _ _
    (fun T => by simpa only [compositeIsoAt_id] using interchange_eq T) _ horizontalLeftUnitor_eq
  interchange_eq

end Constructor

end Units

end FurtherNotions.LoopUnits

end
