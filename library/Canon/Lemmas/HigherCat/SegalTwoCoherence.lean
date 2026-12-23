import Canon.HigherCat.SegalHorizontalComposition

/-!
# Coherence of horizontal composition in an n-fold Segal space

The associator of a tetrahedron is expressed by the cells of its faces; the pentagon follows
from the simplices with five vertices and the triangle identity from the degenerate tetrahedra,
both transported along the Segal equivalences.

## Main statements

* `HigherCat.NUpleSimplicialSpace.associator_tetrahedron`.
* `HigherCat.NUpleSimplicialSpace.horizontal_pentagon`, `horizontal_triangle`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)

/-- An arrow followed by a 2-morphism. -/
noncomputable abbrev whiskerL {x y z : X.Obj} (f : ArrowCat X x y) {g g' : ArrowCat X y z}
    (η : g ⟶ g') :
    (horizontalComp hX x y z).obj (f, g) ⟶ (horizontalComp hX x y z).obj (f, g') :=
  (horizontalComp hX x y z).map ((𝟙 f, η) : (f, g) ⟶ (f, g'))

/-- A 2-morphism followed by an arrow. -/
noncomputable abbrev whiskerR {x y z : X.Obj} {f f' : ArrowCat X x y} (η : f ⟶ f')
    (g : ArrowCat X y z) :
    (horizontalComp hX x y z).obj (f, g) ⟶ (horizontalComp hX x y z).obj (f', g) :=
  (horizontalComp hX x y z).map ((η, 𝟙 g) : (f, g) ⟶ (f', g))

/-- Whiskering on the left preserves identities. -/
theorem whiskerL_id {x y z : X.Obj} (f : ArrowCat X x y) (g : ArrowCat X y z) :
    whiskerL hX f (𝟙 g) = 𝟙 _ :=
  (horizontalComp hX x y z).map_id (f, g)

/-- Whiskering on the right preserves identities. -/
theorem whiskerR_id {x y z : X.Obj} (f : ArrowCat X x y) (g : ArrowCat X y z) :
    whiskerR hX (𝟙 f) g = 𝟙 _ :=
  (horizontalComp hX x y z).map_id (f, g)

/-- Whiskering on the left preserves composites. -/
theorem whiskerL_comp {x y z : X.Obj} (f : ArrowCat X x y) {g g' g'' : ArrowCat X y z}
    (η : g ⟶ g') (θ : g' ⟶ g'') :
    whiskerL hX f (η ≫ θ) = whiskerL hX f η ≫ whiskerL hX f θ := by
  rw [← Functor.map_comp]
  congr 1

/-- Whiskering on the right preserves composites. -/
theorem whiskerR_comp {x y z : X.Obj} {f f' f'' : ArrowCat X x y} (η : f ⟶ f') (θ : f' ⟶ f'')
    (g : ArrowCat X y z) :
    whiskerR hX (η ≫ θ) g = whiskerR hX η g ≫ whiskerR hX θ g := by
  rw [← Functor.map_comp]
  congr 1

/-- Whiskering an isomorphism on the right gives an isomorphism. -/
theorem isIso_whiskerR {x y z : X.Obj} {f f' : ArrowCat X x y} (η : f ⟶ f') [IsIso η]
    (g : ArrowCat X y z) : IsIso (whiskerR hX η g) :=
  ⟨whiskerR hX (inv η) g, by rw [← whiskerR_comp, IsIso.hom_inv_id, whiskerR_id],
    by rw [← whiskerR_comp, IsIso.inv_hom_id, whiskerR_id]⟩

/-- Whiskering an isomorphism on the left gives an isomorphism. -/
theorem isIso_whiskerL {x y z : X.Obj} (f : ArrowCat X x y) {g g' : ArrowCat X y z} (η : g ⟶ g')
    [IsIso η] : IsIso (whiskerL hX f η) :=
  ⟨whiskerL hX f (inv η), by rw [← whiskerL_comp, IsIso.hom_inv_id, whiskerL_id],
    by rw [← whiskerL_comp, IsIso.inv_hom_id, whiskerL_id]⟩

/-- The two whiskerings commute. -/
theorem whiskerL_whiskerR {x y z : X.Obj} {f f' : ArrowCat X x y} (η : f ⟶ f')
    {g g' : ArrowCat X y z} (θ : g ⟶ g') :
    whiskerL hX f θ ≫ whiskerR hX η g' = whiskerR hX η g ≫ whiskerL hX f' θ := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The component of the associator at three arrows. -/
noncomputable abbrev assocApp {w x y z : X.Obj} (f : ArrowCat X w x) (g : ArrowCat X x y)
    (h : ArrowCat X y z) :
    (horizontalComp hX w y z).obj ((horizontalComp hX w x y).obj (f, g), h) ≅
      (horizontalComp hX w x z).obj (f, (horizontalComp hX x y z).obj (g, h)) :=
  (associatorNatIso hX w x y z).app ((f, g), h)

/-- Naturality of the associator in the first arrow. -/
theorem assocApp_naturality₁ {w x y z : X.Obj} {f f' : ArrowCat X w x} (η : f ⟶ f')
    (g : ArrowCat X x y) (h : ArrowCat X y z) :
    whiskerR hX (whiskerR hX η g) h ≫ (assocApp hX f' g h).hom =
      (assocApp hX f g h).hom ≫ whiskerR hX η ((horizontalComp hX x y z).obj (g, h)) := by
  refine ((associatorNatIso hX w x y z).hom.naturality
    (((η, 𝟙 g), 𝟙 h) : ((f, g), h) ⟶ ((f', g), h))).trans ?_
  refine congrArg (fun t => (assocApp hX f g h).hom ≫ (horizontalComp hX w x z).map t) ?_
  exact Prod.ext rfl ((horizontalComp hX x y z).map_id (g, h))

/-- Naturality of the associator in the second arrow. -/
theorem assocApp_naturality₂ {w x y z : X.Obj} (f : ArrowCat X w x) {g g' : ArrowCat X x y}
    (η : g ⟶ g') (h : ArrowCat X y z) :
    whiskerR hX (whiskerL hX f η) h ≫ (assocApp hX f g' h).hom =
      (assocApp hX f g h).hom ≫ whiskerL hX f (whiskerR hX η h) :=
  (associatorNatIso hX w x y z).hom.naturality
    (((𝟙 f, η), 𝟙 h) : ((f, g), h) ⟶ ((f, g'), h))

/-- Naturality of the associator in the third arrow. -/
theorem assocApp_naturality₃ {w x y z : X.Obj} (f : ArrowCat X w x) (g : ArrowCat X x y)
    {h h' : ArrowCat X y z} (η : h ⟶ h') :
    whiskerL hX ((horizontalComp hX w x y).obj (f, g)) η ≫ (assocApp hX f g h').hom =
      (assocApp hX f g h).hom ≫ whiskerL hX f (whiskerL hX g η) := by
  refine Eq.trans ?_ ((associatorNatIso hX w x y z).hom.naturality
    (((𝟙 f, 𝟙 g), η) : ((f, g), h) ⟶ ((f, g), h')))
  refine congrArg (fun t => (horizontalComp hX w y z).map t ≫ (assocApp hX f g h').hom) ?_
  exact Prod.ext ((horizontalComp hX w x y).map_id (f, g)).symm rfl

/-- The cell of the triangle on `i`, `j`, `k` of a simplex `p` with named edges. -/
noncomputable def cellAt {m : ℕ} (a : Fin (m + 1) → X.Obj) (p : FibreCat X a)
    {i j k : Fin (m + 1)} (hij : i ≤ j) (hjk : j ≤ k) {f : ArrowCat X (a i) (a j)}
    {g : ArrowCat X (a j) (a k)} {e : ArrowCat X (a i) (a k)}
    (h₁ : (X.edgeFunctor a i j hij).obj p = f) (h₂ : (X.edgeFunctor a j k hjk).obj p = g)
    (h₃ : (X.edgeFunctor a i k (hij.trans hjk)).obj p = e) :
    e ≅ (horizontalComp hX (a i) (a j) (a k)).obj (f, g) :=
  compCell hX ((X.triangleFunctor a i j k hij hjk).obj p)
    ((Functor.congr_obj (X.triangleFunctor_firstEdge a i j k hij hjk) p).trans h₁)
    ((Functor.congr_obj (X.triangleFunctor_secondEdge a i j k hij hjk) p).trans h₂)
    ((Functor.congr_obj (X.triangleFunctor_longEdge a i j k hij hjk) p).trans h₃)

/-- The components of the isomorphism of two bracketings. -/
theorem bracketIso_hom_app {D A B C E F G : Type*} [Category D] [Category A] [Category B]
    [Category C] [Category E] [Category F] [Category G] {P₁ : A × B ⥤ E} {Q₁ : E × C ⥤ G}
    {P₂ : B × C ⥤ F} {Q₂ : A × F ⥤ G} {a : D ⥤ A} {b : D ⥤ B} {c : D ⥤ C} {e : D ⥤ E}
    {f : D ⥤ F} {g : D ⥤ G} (α : e ≅ a.prod' b ⋙ P₁) (β : g ≅ e.prod' c ⋙ Q₁)
    (γ : g ≅ a.prod' f ⋙ Q₂) (δ : f ≅ b.prod' c ⋙ P₂) (q : D)
    {α' : e.obj q ≅ P₁.obj (a.obj q, b.obj q)} {β' : g.obj q ≅ Q₁.obj (e.obj q, c.obj q)}
    {γ' : g.obj q ≅ Q₂.obj (a.obj q, f.obj q)} {δ' : f.obj q ≅ P₂.obj (b.obj q, c.obj q)}
    (hα : α.app q = α') (hβ : β.app q = β') (hγ : γ.app q = γ') (hδ : δ.app q = δ') :
    (bracketIso α β γ δ).hom.app q =
      Q₁.map ((α'.inv, 𝟙 (c.obj q)) :
          (P₁.obj (a.obj q, b.obj q), c.obj q) ⟶ (e.obj q, c.obj q)) ≫
        β'.inv ≫ γ'.hom ≫
        Q₂.map ((𝟙 (a.obj q), δ'.hom) :
          (a.obj q, f.obj q) ⟶ (a.obj q, P₂.obj (b.obj q, c.obj q))) := by
  subst hα hβ hγ hδ
  rfl

/-- The components of the isomorphism of a tetrahedron are the cells of its faces. -/
theorem tetrahedronIso_hom_app (w x y z : X.Obj) (q : FibreCat X ![w, x, y, z]) :
    (tetrahedronIso hX w x y z).hom.app q =
      whiskerR hX (compCell (x := w) (y := x) (z := y) hX
          ((X.triangleFunctor ![w, x, y, z] 0 1 2 (by decide) (by decide)).obj q)
          (Functor.congr_obj (X.triangleFunctor_firstEdge ![w, x, y, z] 0 1 2 _ _) q)
          (Functor.congr_obj (X.triangleFunctor_secondEdge ![w, x, y, z] 0 1 2 _ _) q)
          (Functor.congr_obj (X.triangleFunctor_longEdge ![w, x, y, z] 0 1 2 _ _) q)).inv
        ((X.edgeFunctor ![w, x, y, z] 2 3 (by decide)).obj q) ≫
      (compCell (x := w) (y := y) (z := z) hX
          ((X.triangleFunctor ![w, x, y, z] 0 2 3 (by decide) (by decide)).obj q)
          (Functor.congr_obj (X.triangleFunctor_firstEdge ![w, x, y, z] 0 2 3 _ _) q)
          (Functor.congr_obj (X.triangleFunctor_secondEdge ![w, x, y, z] 0 2 3 _ _) q)
          (Functor.congr_obj (X.triangleFunctor_longEdge ![w, x, y, z] 0 2 3 _ _) q)).inv ≫
      (compCell (x := w) (y := x) (z := z) hX
          ((X.triangleFunctor ![w, x, y, z] 0 1 3 (by decide) (by decide)).obj q)
          (Functor.congr_obj (X.triangleFunctor_firstEdge ![w, x, y, z] 0 1 3 _ _) q)
          (Functor.congr_obj (X.triangleFunctor_secondEdge ![w, x, y, z] 0 1 3 _ _) q)
          (Functor.congr_obj (X.triangleFunctor_longEdge ![w, x, y, z] 0 1 3 _ _) q)).hom ≫
      whiskerL hX ((X.edgeFunctor ![w, x, y, z] 0 1 (by decide)).obj q)
        (compCell (x := x) (y := y) (z := z) hX
          ((X.triangleFunctor ![w, x, y, z] 1 2 3 (by decide) (by decide)).obj q)
          (Functor.congr_obj (X.triangleFunctor_firstEdge ![w, x, y, z] 1 2 3 _ _) q)
          (Functor.congr_obj (X.triangleFunctor_secondEdge ![w, x, y, z] 1 2 3 _ _) q)
          (Functor.congr_obj (X.triangleFunctor_longEdge ![w, x, y, z] 1 2 3 _ _) q)).hom := by
  delta tetrahedronIso
  exact bracketIso_hom_app _ _ _ _ q (cellNatIso_app hX _ _ _ _ q) (cellNatIso_app hX _ _ _ _ q)
    (cellNatIso_app hX _ _ _ _ q) (cellNatIso_app hX _ _ _ _ q)

/-- An isomorphism and a split monomorphism followed by their inverses cancel. -/
theorem iso_hom_comp_cancel {C : Type*} [Category C] {A B B' R : C} (a : A ≅ B) (b : B ⟶ B')
    (b' : B' ⟶ B) (h : b ≫ b' = 𝟙 B) (r : A ⟶ R) :
    a.hom ≫ b ≫ b' ≫ a.inv ≫ r = r := by
  rw [reassoc_of% h, Iso.hom_inv_id_assoc]

/-- The associator at the three edges of a tetrahedron is the isomorphism of the tetrahedron. -/
theorem assocApp_threeEdges (w x y z : X.Obj) (q : FibreCat X ![w, x, y, z]) :
    (assocApp (w := w) (x := x) (y := y) (z := z) hX
        ((X.edgeFunctor ![w, x, y, z] 0 1 (by decide)).obj q)
        ((X.edgeFunctor ![w, x, y, z] 1 2 (by decide)).obj q)
        ((X.edgeFunctor ![w, x, y, z] 2 3 (by decide)).obj q)).hom =
      (tetrahedronIso hX w x y z).hom.app q :=
  have := isEquivalence_threeEdges hX w x y z
  congrArg (fun η => η.app q) (((Functor.whiskeringLeft _ _ _).obj
    (X.threeEdges w x y z)).map_preimage (tetrahedronIso hX w x y z).hom)

/-- The cells of two faces cancel against their inverses. -/
theorem cells_cancel {w x y z : X.Obj} {f₀₁ : ArrowCat X w x} {f₁₂ : ArrowCat X x y}
    {f₂₃ : ArrowCat X y z} {f₀₂ : ArrowCat X w y} {f₁₃ : ArrowCat X x z} {f₀₃ : ArrowCat X w z}
    (c₁ : f₀₃ ≅ (horizontalComp hX w y z).obj (f₀₂, f₂₃))
    (c₃ : f₀₂ ≅ (horizontalComp hX w x y).obj (f₀₁, f₁₂))
    (c₂ : f₀₃ ≅ (horizontalComp hX w x z).obj (f₀₁, f₁₃))
    (c₀ : f₁₃ ≅ (horizontalComp hX x y z).obj (f₁₂, f₂₃)) :
    c₁.hom ≫ whiskerR hX c₃.hom f₂₃ ≫
        whiskerR hX c₃.inv f₂₃ ≫ c₁.inv ≫ c₂.hom ≫ whiskerL hX f₀₁ c₀.hom =
      c₂.hom ≫ whiskerL hX f₀₁ c₀.hom := by
  refine iso_hom_comp_cancel _ _ _ ?_ _
  rw [← whiskerR_comp, Iso.hom_inv_id, whiskerR_id]

/-- The cells of the four faces of a tetrahedron determine the associator. -/
theorem associator_tetrahedron {w x y z : X.Obj} (q : FibreCat X ![w, x, y, z])
    {t₃ : FibreCat X ![w, x, y]} {t₂ : FibreCat X ![w, x, z]} {t₁ : FibreCat X ![w, y, z]}
    {t₀ : FibreCat X ![x, y, z]}
    (e₃ : t₃ = (X.triangleFunctor ![w, x, y, z] 0 1 2 (by decide) (by decide)).obj q)
    (e₂ : t₂ = (X.triangleFunctor ![w, x, y, z] 0 1 3 (by decide) (by decide)).obj q)
    (e₁ : t₁ = (X.triangleFunctor ![w, x, y, z] 0 2 3 (by decide) (by decide)).obj q)
    (e₀ : t₀ = (X.triangleFunctor ![w, x, y, z] 1 2 3 (by decide) (by decide)).obj q)
    {f₀₁ : ArrowCat X w x} {f₁₂ : ArrowCat X x y} {f₂₃ : ArrowCat X y z}
    {f₀₂ : ArrowCat X w y} {f₁₃ : ArrowCat X x z} {f₀₃ : ArrowCat X w z}
    (a₁ : (X.firstEdge w x y).obj t₃ = f₀₁) (a₂ : (X.secondEdge w x y).obj t₃ = f₁₂)
    (a₃ : (X.longEdge w x y).obj t₃ = f₀₂) (b₁ : (X.firstEdge w x z).obj t₂ = f₀₁)
    (b₂ : (X.secondEdge w x z).obj t₂ = f₁₃) (b₃ : (X.longEdge w x z).obj t₂ = f₀₃)
    (c₁ : (X.firstEdge w y z).obj t₁ = f₀₂) (c₂ : (X.secondEdge w y z).obj t₁ = f₂₃)
    (c₃ : (X.longEdge w y z).obj t₁ = f₀₃) (d₁ : (X.firstEdge x y z).obj t₀ = f₁₂)
    (d₂ : (X.secondEdge x y z).obj t₀ = f₂₃) (d₃ : (X.longEdge x y z).obj t₀ = f₁₃) :
    (compCell hX t₁ c₁ c₂ c₃).hom ≫ whiskerR hX (compCell hX t₃ a₁ a₂ a₃).hom f₂₃ ≫
        (assocApp hX f₀₁ f₁₂ f₂₃).hom =
      (compCell hX t₂ b₁ b₂ b₃).hom ≫ whiskerL hX f₀₁ (compCell hX t₀ d₁ d₂ d₃).hom := by
  subst e₃ e₂ e₁ e₀
  have g₁ : (X.edgeFunctor ![w, x, y, z] 0 1 (by decide)).obj q = f₀₁ :=
    (Functor.congr_obj (X.triangleFunctor_firstEdge ![w, x, y, z] 0 1 2 (by decide) (by decide))
      q).symm.trans a₁
  subst g₁
  have g₂ : (X.edgeFunctor ![w, x, y, z] 1 2 (by decide)).obj q = f₁₂ :=
    (Functor.congr_obj (X.triangleFunctor_secondEdge ![w, x, y, z] 0 1 2 (by decide) (by decide))
      q).symm.trans a₂
  subst g₂
  have g₃ : (X.edgeFunctor ![w, x, y, z] 0 2 (by decide)).obj q = f₀₂ :=
    (Functor.congr_obj (X.triangleFunctor_longEdge ![w, x, y, z] 0 1 2 (by decide) (by decide))
      q).symm.trans a₃
  subst g₃
  have g₄ : (X.edgeFunctor ![w, x, y, z] 2 3 (by decide)).obj q = f₂₃ :=
    (Functor.congr_obj (X.triangleFunctor_secondEdge ![w, x, y, z] 0 2 3 (by decide) (by decide))
      q).symm.trans c₂
  subst g₄
  have g₅ : (X.edgeFunctor ![w, x, y, z] 1 3 (by decide)).obj q = f₁₃ :=
    (Functor.congr_obj (X.triangleFunctor_secondEdge ![w, x, y, z] 0 1 3 (by decide) (by decide))
      q).symm.trans b₂
  subst g₅
  have g₆ : (X.edgeFunctor ![w, x, y, z] 0 3 (by decide)).obj q = f₀₃ :=
    (Functor.congr_obj (X.triangleFunctor_longEdge ![w, x, y, z] 0 2 3 (by decide) (by decide))
      q).symm.trans c₃
  subst g₆
  rw [assocApp_threeEdges hX w x y z q, tetrahedronIso_hom_app hX w x y z q]
  exact cells_cancel hX _ _ _ _

/-- The cells of a tetrahedron inside a simplex with any number of vertices determine the
associator. -/
theorem associator_cellAt {m : ℕ} (a : Fin (m + 1) → X.Obj) (p : FibreCat X a)
    {i j k l : Fin (m + 1)} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l)
    {fij : ArrowCat X (a i) (a j)} {fjk : ArrowCat X (a j) (a k)}
    {fkl : ArrowCat X (a k) (a l)} {fik : ArrowCat X (a i) (a k)}
    {fjl : ArrowCat X (a j) (a l)} {fil : ArrowCat X (a i) (a l)}
    (eij : (X.edgeFunctor a i j hij).obj p = fij) (ejk : (X.edgeFunctor a j k hjk).obj p = fjk)
    (ekl : (X.edgeFunctor a k l hkl).obj p = fkl)
    (eik : (X.edgeFunctor a i k (hij.trans hjk)).obj p = fik)
    (ejl : (X.edgeFunctor a j l (hjk.trans hkl)).obj p = fjl)
    (eil : (X.edgeFunctor a i l ((hij.trans hjk).trans hkl)).obj p = fil) :
    (cellAt hX a p (hij.trans hjk) hkl eik ekl eil).hom ≫
        whiskerR hX (cellAt hX a p hij hjk eij ejk eik).hom fkl ≫
        (assocApp hX fij fjk fkl).hom =
      (cellAt hX a p hij (hjk.trans hkl) eij ejl eil).hom ≫
        whiskerL hX fij (cellAt hX a p hjk hkl ejk ekl ejl).hom := by
  let φ : ⦋3⦌ ⟶ ⦋m⦌ := SimplexCategory.Hom.mk
    ⟨![i, j, k, l], Fin.monotone_iff_le_succ.2 fun t => by
      fin_cases t
      exacts [hij, hjk, hkl]⟩
  have hφ : ∀ t, (![a i, a j, a k, a l] : Fin 4 → X.Obj) t = a (φ.toOrderHom t) := fun t => by
    fin_cases t <;> rfl
  exact associator_tetrahedron hX ((X.faceFunctor φ hφ).obj p)
    (Functor.congr_obj (X.faceFunctor_comp (by ext t; fin_cases t <;> rfl) hφ _ _) p).symm
    (Functor.congr_obj (X.faceFunctor_comp (by ext t; fin_cases t <;> rfl) hφ _ _) p).symm
    (Functor.congr_obj (X.faceFunctor_comp (by ext t; fin_cases t <;> rfl) hφ _ _) p).symm
    (Functor.congr_obj (X.faceFunctor_comp (by ext t; fin_cases t <;> rfl) hφ _ _) p).symm
    _ _ _ _ _ _ _ _ _ _ _ _

/-- The pentagon on the chain of edges of a simplex with five vertices. -/
theorem pentagon_simplex (a : Fin 5 → X.Obj) (p : FibreCat X a) {f : ArrowCat X (a 0) (a 1)}
    {g : ArrowCat X (a 1) (a 2)} {h : ArrowCat X (a 2) (a 3)} {k : ArrowCat X (a 3) (a 4)}
    (ef : (X.edgeFunctor a 0 1 (by decide)).obj p = f)
    (eg : (X.edgeFunctor a 1 2 (by decide)).obj p = g)
    (eh : (X.edgeFunctor a 2 3 (by decide)).obj p = h)
    (ek : (X.edgeFunctor a 3 4 (by decide)).obj p = k) :
    whiskerR hX (assocApp hX f g h).hom k ≫
        (assocApp hX f ((horizontalComp hX _ _ _).obj (g, h)) k).hom ≫
          whiskerL hX f (assocApp hX g h k).hom =
      (assocApp hX ((horizontalComp hX _ _ _).obj (f, g)) h k).hom ≫
        (assocApp hX f g ((horizontalComp hX _ _ _).obj (h, k))).hom := by
  let c₀₁₂ := cellAt hX a p (by decide : (0 : Fin 5) ≤ 1) (by decide : (1 : Fin 5) ≤ 2) ef eg rfl
  let c₁₂₃ := cellAt hX a p (by decide : (1 : Fin 5) ≤ 2) (by decide : (2 : Fin 5) ≤ 3) eg eh rfl
  let c₂₃₄ := cellAt hX a p (by decide : (2 : Fin 5) ≤ 3) (by decide : (3 : Fin 5) ≤ 4) eh ek rfl
  let c₀₂₃ := cellAt hX a p (by decide : (0 : Fin 5) ≤ 2) (by decide : (2 : Fin 5) ≤ 3) rfl eh rfl
  let c₀₃₄ := cellAt hX a p (by decide : (0 : Fin 5) ≤ 3) (by decide : (3 : Fin 5) ≤ 4) rfl ek rfl
  let c₀₁₃ := cellAt hX a p (by decide : (0 : Fin 5) ≤ 1) (by decide : (1 : Fin 5) ≤ 3) ef rfl rfl
  let c₁₃₄ := cellAt hX a p (by decide : (1 : Fin 5) ≤ 3) (by decide : (3 : Fin 5) ≤ 4) rfl ek rfl
  let c₀₁₄ := cellAt hX a p (by decide : (0 : Fin 5) ≤ 1) (by decide : (1 : Fin 5) ≤ 4) ef rfl rfl
  let c₁₂₄ := cellAt hX a p (by decide : (1 : Fin 5) ≤ 2) (by decide : (2 : Fin 5) ≤ 4) eg rfl rfl
  let c₀₂₄ := cellAt hX a p (by decide : (0 : Fin 5) ≤ 2) (by decide : (2 : Fin 5) ≤ 4) rfl rfl rfl
  have q₀₁₂₃ : c₀₂₃.hom ≫ whiskerR hX c₀₁₂.hom h ≫ (assocApp hX f g h).hom =
      c₀₁₃.hom ≫ whiskerL hX f c₁₂₃.hom := associator_cellAt hX a p _ _ _ ef eg eh rfl rfl rfl
  have q₀₁₃₄ : c₀₃₄.hom ≫ whiskerR hX c₀₁₃.hom k ≫ (assocApp hX f _ k).hom =
      c₀₁₄.hom ≫ whiskerL hX f c₁₃₄.hom := associator_cellAt hX a p _ _ _ ef rfl ek rfl rfl rfl
  have q₁₂₃₄ : c₁₃₄.hom ≫ whiskerR hX c₁₂₃.hom k ≫ (assocApp hX g h k).hom =
      c₁₂₄.hom ≫ whiskerL hX g c₂₃₄.hom := associator_cellAt hX a p _ _ _ eg eh ek rfl rfl rfl
  have q₀₂₃₄ : c₀₃₄.hom ≫ whiskerR hX c₀₂₃.hom k ≫ (assocApp hX _ h k).hom =
      c₀₂₄.hom ≫ whiskerL hX _ c₂₃₄.hom := associator_cellAt hX a p _ _ _ rfl eh ek rfl rfl rfl
  have q₀₁₂₄ : c₀₂₄.hom ≫ whiskerR hX c₀₁₂.hom _ ≫ (assocApp hX f g _).hom =
      c₀₁₄.hom ≫ whiskerL hX f c₁₂₄.hom := associator_cellAt hX a p _ _ _ ef eg rfl rfl rfl rfl
  have := isIso_whiskerR hX c₀₂₃.hom k
  have := isIso_whiskerR hX c₀₁₂.hom h
  have := isIso_whiskerR hX (whiskerR hX c₀₁₂.hom h) k
  have hP : IsIso (c₀₃₄.hom ≫ whiskerR hX c₀₂₃.hom k ≫
      whiskerR hX (whiskerR hX c₀₁₂.hom h) k) := inferInstance
  rw [← cancel_epi (c₀₃₄.hom ≫ whiskerR hX c₀₂₃.hom k ≫
    whiskerR hX (whiskerR hX c₀₁₂.hom h) k)]
  calc (c₀₃₄.hom ≫ whiskerR hX c₀₂₃.hom k ≫ whiskerR hX (whiskerR hX c₀₁₂.hom h) k) ≫
        whiskerR hX (assocApp hX f g h).hom k ≫
          (assocApp hX f ((horizontalComp hX _ _ _).obj (g, h)) k).hom ≫
            whiskerL hX f (assocApp hX g h k).hom
      = c₀₃₄.hom ≫ whiskerR hX (c₀₁₃.hom ≫ whiskerL hX f c₁₂₃.hom) k ≫
          (assocApp hX f ((horizontalComp hX _ _ _).obj (g, h)) k).hom ≫
            whiskerL hX f (assocApp hX g h k).hom := by
        rw [← q₀₁₂₃]; simp only [whiskerR_comp, Category.assoc]
    _ = (c₀₃₄.hom ≫ whiskerR hX c₀₁₃.hom k ≫ (assocApp hX f _ k).hom) ≫
          whiskerL hX f (whiskerR hX c₁₂₃.hom k ≫ (assocApp hX g h k).hom) := by
        simp only [whiskerR_comp, whiskerL_comp, Category.assoc,
          reassoc_of% assocApp_naturality₂ hX f c₁₂₃.hom k]
    _ = c₀₁₄.hom ≫ whiskerL hX f (c₁₃₄.hom ≫ whiskerR hX c₁₂₃.hom k ≫
          (assocApp hX g h k).hom) := by
        rw [q₀₁₃₄]; simp only [whiskerL_comp, Category.assoc]
    _ = (c₀₁₄.hom ≫ whiskerL hX f c₁₂₄.hom) ≫ whiskerL hX f (whiskerL hX g c₂₃₄.hom) := by
        rw [q₁₂₃₄]; simp only [whiskerL_comp, Category.assoc]
    _ = c₀₂₄.hom ≫ (whiskerR hX c₀₁₂.hom _ ≫
          whiskerL hX ((horizontalComp hX _ _ _).obj (f, g)) c₂₃₄.hom) ≫
            (assocApp hX f g _).hom := by
        rw [← q₀₁₂₄]; simp only [Category.assoc, assocApp_naturality₃]
    _ = (c₀₂₄.hom ≫ whiskerL hX _ c₂₃₄.hom) ≫
          whiskerR hX c₀₁₂.hom ((horizontalComp hX _ _ _).obj (h, k)) ≫
            (assocApp hX f g _).hom := by
        rw [← whiskerL_whiskerR]; simp only [Category.assoc]
    _ = (c₀₃₄.hom ≫ whiskerR hX c₀₂₃.hom k ≫ whiskerR hX (whiskerR hX c₀₁₂.hom h) k) ≫
          (assocApp hX ((horizontalComp hX _ _ _).obj (f, g)) h k).hom ≫
            (assocApp hX f g _).hom := by
        rw [← q₀₂₃₄]
        simp only [Category.assoc, reassoc_of% assocApp_naturality₁ hX c₀₁₂.hom h k]

/-! ### The pentagon -/

/-- Two morphisms are equal when isomorphisms intertwine them with two equal morphisms. -/
theorem eq_of_intertwined {C : Type*} [Category C] {A A' B B' : C} (e : A ⟶ A') [IsIso e]
    (e' : B ⟶ B') {s t : A ⟶ B} {s' t' : A' ⟶ B'} (hs : e ≫ s' = s ≫ e')
    (ht : e ≫ t' = t ≫ e') (h : s = t) : s' = t' := by
  rw [← cancel_epi e, hs, ht, h]

/-- The composite of associators on the left side of the pentagon. -/
noncomputable abbrev pentagonLeft {v w x y z : X.Obj} (f : ArrowCat X v w) (g : ArrowCat X w x)
    (h : ArrowCat X x y) (k : ArrowCat X y z) :=
  whiskerR hX (assocApp hX f g h).hom k ≫
    (assocApp hX f ((horizontalComp hX w x y).obj (g, h)) k).hom ≫
      whiskerL hX f (assocApp hX g h k).hom

/-- The composite of associators on the right side of the pentagon. -/
noncomputable abbrev pentagonRight {v w x y z : X.Obj} (f : ArrowCat X v w) (g : ArrowCat X w x)
    (h : ArrowCat X x y) (k : ArrowCat X y z) :=
  (assocApp hX ((horizontalComp hX v w x).obj (f, g)) h k).hom ≫
    (assocApp hX f g ((horizontalComp hX x y z).obj (h, k))).hom

/-- The pentagon passes along an isomorphism of the first arrow. -/
theorem pentagon_of_iso₁ {v w x y z : X.Obj} {f : ArrowCat X v w} {g : ArrowCat X w x}
    {h : ArrowCat X x y} {k : ArrowCat X y z} {f' : ArrowCat X v w} (e : f ≅ f')
    (H : pentagonLeft hX f g h k = pentagonRight hX f g h k) :
    pentagonLeft hX f' g h k = pentagonRight hX f' g h k := by
  have := isIso_whiskerR hX e.hom g
  have := isIso_whiskerR hX (whiskerR hX e.hom g) h
  have := isIso_whiskerR hX (whiskerR hX (whiskerR hX e.hom g) h) k
  refine eq_of_intertwined (whiskerR hX (whiskerR hX (whiskerR hX e.hom g) h) k)
    (whiskerR hX e.hom _) ?_ ?_ H
  · simp only [pentagonLeft, Category.assoc]
    rw [← Category.assoc, ← whiskerR_comp, assocApp_naturality₁, whiskerR_comp, Category.assoc,
      reassoc_of% assocApp_naturality₁ hX e.hom ((horizontalComp hX w x y).obj (g, h)) k,
      whiskerL_whiskerR]
  · simp only [pentagonRight, Category.assoc]
    rw [reassoc_of% assocApp_naturality₁ hX (whiskerR hX e.hom g) h k, assocApp_naturality₁]

/-- The pentagon passes along an isomorphism of the second arrow. -/
theorem pentagon_of_iso₂ {v w x y z : X.Obj} {f : ArrowCat X v w} {g : ArrowCat X w x}
    {h : ArrowCat X x y} {k : ArrowCat X y z} {g' : ArrowCat X w x} (e : g ≅ g')
    (H : pentagonLeft hX f g h k = pentagonRight hX f g h k) :
    pentagonLeft hX f g' h k = pentagonRight hX f g' h k := by
  have := isIso_whiskerL hX f e.hom
  have := isIso_whiskerR hX (whiskerL hX f e.hom) h
  have := isIso_whiskerR hX (whiskerR hX (whiskerL hX f e.hom) h) k
  refine eq_of_intertwined (whiskerR hX (whiskerR hX (whiskerL hX f e.hom) h) k)
    (whiskerL hX f (whiskerR hX e.hom _)) ?_ ?_ H
  · simp only [pentagonLeft, Category.assoc]
    rw [← Category.assoc, ← whiskerR_comp, assocApp_naturality₂, whiskerR_comp, Category.assoc,
      reassoc_of% assocApp_naturality₂ hX f (whiskerR hX e.hom h) k, ← whiskerL_comp,
      assocApp_naturality₁, whiskerL_comp]
  · simp only [pentagonRight, Category.assoc]
    rw [reassoc_of% assocApp_naturality₁ hX (whiskerL hX f e.hom) h k, assocApp_naturality₂]

/-- The pentagon passes along an isomorphism of the third arrow. -/
theorem pentagon_of_iso₃ {v w x y z : X.Obj} {f : ArrowCat X v w} {g : ArrowCat X w x}
    {h : ArrowCat X x y} {k : ArrowCat X y z} {h' : ArrowCat X x y} (e : h ≅ h')
    (H : pentagonLeft hX f g h k = pentagonRight hX f g h k) :
    pentagonLeft hX f g h' k = pentagonRight hX f g h' k := by
  have := isIso_whiskerL hX ((horizontalComp hX v w x).obj (f, g)) e.hom
  have := isIso_whiskerR hX (whiskerL hX ((horizontalComp hX v w x).obj (f, g)) e.hom) k
  refine eq_of_intertwined
    (whiskerR hX (whiskerL hX ((horizontalComp hX v w x).obj (f, g)) e.hom) k)
    (whiskerL hX f (whiskerL hX g (whiskerR hX e.hom _))) ?_ ?_ H
  · simp only [pentagonLeft, Category.assoc]
    rw [← Category.assoc, ← whiskerR_comp, assocApp_naturality₃, whiskerR_comp, Category.assoc,
      reassoc_of% assocApp_naturality₂ hX f (whiskerL hX g e.hom) k, ← whiskerL_comp,
      assocApp_naturality₂, whiskerL_comp]
  · simp only [pentagonRight, Category.assoc]
    rw [reassoc_of% assocApp_naturality₂ hX ((horizontalComp hX v w x).obj (f, g)) e.hom k,
      assocApp_naturality₃]

/-- The pentagon passes along an isomorphism of the fourth arrow. -/
theorem pentagon_of_iso₄ {v w x y z : X.Obj} {f : ArrowCat X v w} {g : ArrowCat X w x}
    {h : ArrowCat X x y} {k : ArrowCat X y z} {k' : ArrowCat X y z} (e : k ≅ k')
    (H : pentagonLeft hX f g h k = pentagonRight hX f g h k) :
    pentagonLeft hX f g h k' = pentagonRight hX f g h k' := by
  have := isIso_whiskerL hX
    ((horizontalComp hX v x y).obj ((horizontalComp hX v w x).obj (f, g), h)) e.hom
  refine eq_of_intertwined (whiskerL hX
    ((horizontalComp hX v x y).obj ((horizontalComp hX v w x).obj (f, g), h)) e.hom)
    (whiskerL hX f (whiskerL hX g (whiskerL hX h e.hom))) ?_ ?_ H
  · simp only [pentagonLeft, Category.assoc]
    rw [reassoc_of% whiskerL_whiskerR hX (assocApp hX f g h).hom e.hom,
      reassoc_of% assocApp_naturality₃ hX f ((horizontalComp hX w x y).obj (g, h)) e.hom,
      ← whiskerL_comp, assocApp_naturality₃, whiskerL_comp]
  · simp only [pentagonRight, Category.assoc]
    rw [reassoc_of% assocApp_naturality₃ hX ((horizontalComp hX v w x).obj (f, g)) h e.hom,
      assocApp_naturality₃]

/-- The pentagon on arrows isomorphic to the four edges of a simplex with five vertices. -/
theorem pentagon_of_edges (a : Fin 5 → X.Obj) (p : FibreCat X a) {f : ArrowCat X (a 0) (a 1)}
    {g : ArrowCat X (a 1) (a 2)} {h : ArrowCat X (a 2) (a 3)} {k : ArrowCat X (a 3) (a 4)}
    (ef : (X.edgeFunctor a 0 1 (by decide)).obj p ≅ f)
    (eg : (X.edgeFunctor a 1 2 (by decide)).obj p ≅ g)
    (eh : (X.edgeFunctor a 2 3 (by decide)).obj p ≅ h)
    (ek : (X.edgeFunctor a 3 4 (by decide)).obj p ≅ k) :
    pentagonLeft hX f g h k = pentagonRight hX f g h k :=
  pentagon_of_iso₄ hX ek (pentagon_of_iso₃ hX eh (pentagon_of_iso₂ hX eg (pentagon_of_iso₁ hX ef
    (pentagon_simplex hX a p rfl rfl rfl rfl))))

/-- The pentagon for all chains of four arrows: every chain is, up to isomorphisms of its
arrows, that of a simplex with five vertices, and both sides are natural. -/
theorem horizontal_pentagon {v w x y z : X.Obj} (f : ArrowCat X v w) (g : ArrowCat X w x)
    (h : ArrowCat X x y) (k : ArrowCat X y z) :
    pentagonLeft hX f g h k = pentagonRight hX f g h k := by
  have key : ∀ (a : Fin 5 → X.Obj) {v' w' x' y' z' : X.Obj}, a 0 = v' → a 1 = w' → a 2 = x' →
      a 3 = y' → a 4 = z' → ∀ (f' : ArrowCat X v' w') (g' : ArrowCat X w' x')
        (h' : ArrowCat X x' y') (k' : ArrowCat X y' z'),
        pentagonLeft hX f' g' h' k' = pentagonRight hX f' g' h' k' := by
    rintro a _ _ _ _ _ rfl rfl rfl rfl rfl f' g' h' k'
    obtain ⟨p, ⟨ef⟩, ⟨eg⟩, ⟨eh⟩, ⟨ek⟩⟩ := exists_fourEdges_iso hX a f' g' h' k'
    exact pentagon_of_edges hX a p ef eg eh ek
  exact @key ![v, w, x, y, z] v w x y z rfl rfl rfl rfl rfl f g h k

/-! ### The triangle -/

/-- The components of an isomorphism of unitor shape. -/
theorem unitorShape_hom_app {D A B C : Type*} [Category D] [Category A] [Category B] [Category C]
    {F F' : D ⥤ A} {G G' : D ⥤ B} {H : D ⥤ C} {P : A × B ⥤ C} (u : F ≅ F') (v : G ≅ G')
    (c : H ≅ F'.prod' G' ⋙ P) (d : D) {u' : F.obj d ≅ F'.obj d} {v' : G.obj d ≅ G'.obj d}
    {c' : H.obj d ≅ P.obj (F'.obj d, G'.obj d)} (hu : u.app d = u') (hv : v.app d = v')
    (hc : c.app d = c') :
    (unitorShape u v c).hom.app d =
      P.map ((u'.hom, v'.hom) : (F.obj d, G.obj d) ⟶ (F'.obj d, G'.obj d)) ≫ c'.inv := by
  subst hu hv hc
  rfl

/-- The components of the cell of a degenerate triangle `0, 0, 1`. -/
theorem leftDegenerateCell_app {x y : X.Obj} (f : ArrowCat X x y)
    (h₁ : (X.firstEdge x x y).obj ((leftDegenerate X x y).obj f) =
      (X.degenerateEdge x).obj ((X.vertexFunctor ![x, y] 0).obj f))
    (h₂ : (X.secondEdge x x y).obj ((leftDegenerate X x y).obj f) = f)
    (h₃ : (X.longEdge x x y).obj ((leftDegenerate X x y).obj f) = f) :
    (leftDegenerateCell hX x y).app f = compCell hX ((leftDegenerate X x y).obj f) h₁ h₂ h₃ := by
  delta leftDegenerateCell
  exact cellNatIso_app hX (leftDegenerate X x y) _ _ _ f

/-- The components of the cell of a degenerate triangle `0, 1, 1`. -/
theorem rightDegenerateCell_app {x y : X.Obj} (f : ArrowCat X x y)
    (h₁ : (X.firstEdge x y y).obj ((rightDegenerate X x y).obj f) = f)
    (h₂ : (X.secondEdge x y y).obj ((rightDegenerate X x y).obj f) =
      (X.degenerateEdge y).obj ((X.vertexFunctor ![x, y] 1).obj f))
    (h₃ : (X.longEdge x y y).obj ((rightDegenerate X x y).obj f) = f) :
    (rightDegenerateCell hX x y).app f = compCell hX ((rightDegenerate X x y).obj f) h₁ h₂ h₃ := by
  delta rightDegenerateCell
  exact cellNatIso_app hX (rightDegenerate X x y) _ _ _ f

/-- The left unitor of an arrow is the inverse of the cell of its degenerate triangle, after the
isomorphism of the unit with the degenerate edge. -/
theorem leftUnitor_hom_app {x y : X.Obj} (f : ArrowCat X x y) {t : FibreCat X ![x, x, y]}
    {v : FibreCat X ![x]} (ht : t = (leftDegenerate X x y).obj f)
    (hv : v = (X.vertexFunctor ![x, y] 0).obj f)
    (h₁ : (X.firstEdge x x y).obj t = (X.degenerateEdge x).obj v)
    (h₂ : (X.secondEdge x x y).obj t = f) (h₃ : (X.longEdge x x y).obj t = f) :
    (leftUnitorNatIso hX x y).hom.app f =
      whiskerR hX (unitIso hX v).hom f ≫ (compCell hX t h₁ h₂ h₃).inv := by
  subst ht hv
  delta leftUnitorNatIso
  have hu : (unitNatIso hX (X.vertexFunctor ![x, y] 0)).app f =
      unitIso hX ((X.vertexFunctor ![x, y] 0).obj f) := Iso.ext rfl
  have h := unitorShape_hom_app (unitNatIso hX (X.vertexFunctor ![x, y] 0)) (Iso.refl _)
    (leftDegenerateCell hX x y) f (v' := Iso.refl f) hu (Iso.ext rfl)
    (leftDegenerateCell_app hX f h₁ h₂ h₃)
  exact h

/-- The right unitor of an arrow is the inverse of the cell of its degenerate triangle, after
the isomorphism of the unit with the degenerate edge. -/
theorem rightUnitor_hom_app {x y : X.Obj} (f : ArrowCat X x y) {t : FibreCat X ![x, y, y]}
    {v : FibreCat X ![y]} (ht : t = (rightDegenerate X x y).obj f)
    (hv : v = (X.vertexFunctor ![x, y] 1).obj f)
    (h₁ : (X.firstEdge x y y).obj t = f)
    (h₂ : (X.secondEdge x y y).obj t = (X.degenerateEdge y).obj v)
    (h₃ : (X.longEdge x y y).obj t = f) :
    (rightUnitorNatIso hX x y).hom.app f =
      whiskerL hX f (unitIso hX v).hom ≫ (compCell hX t h₁ h₂ h₃).inv := by
  subst ht hv
  delta rightUnitorNatIso
  have hu : (unitNatIso hX (X.vertexFunctor ![x, y] 1)).app f =
      unitIso hX ((X.vertexFunctor ![x, y] 1).obj f) := Iso.ext rfl
  have h := unitorShape_hom_app (Iso.refl _) (unitNatIso hX (X.vertexFunctor ![x, y] 1))
    (rightDegenerateCell hX x y) f (u' := Iso.refl f) (Iso.ext rfl) hu
    (rightDegenerateCell_app hX f h₁ h₂ h₃)
  exact h

/-- The triangle identity from the cells of the degenerate triangles on two arrows, with a
degenerate edge `d` isomorphic to the unit. -/
theorem triangle_of_cells {x y z : X.Obj} {f : ArrowCat X x y} {g : ArrowCat X y z}
    {d : ArrowCat X y y} (u : unitArrow X y ≅ d)
    (c₀₁₁ : f ≅ (horizontalComp hX x y y).obj (f, d))
    (c₁₁₂ : g ≅ (horizontalComp hX y y z).obj (d, g))
    (q : whiskerR hX c₀₁₁.hom g ≫ (assocApp hX f d g).hom = whiskerL hX f c₁₁₂.hom)
    {l : (horizontalComp hX y y z).obj (unitArrow X y, g) ⟶ g}
    {r : (horizontalComp hX x y y).obj (f, unitArrow X y) ⟶ f}
    (hl : l = whiskerR hX u.hom g ≫ c₁₁₂.inv) (hr : r = whiskerL hX f u.hom ≫ c₀₁₁.inv) :
    (assocApp hX f (unitArrow X y) g).hom ≫ whiskerL hX f l = whiskerR hX r g := by
  rw [hl, hr, whiskerL_comp, whiskerR_comp, ← Category.assoc, ← assocApp_naturality₂,
    Category.assoc]
  refine congrArg (fun t => _ ≫ t) ?_
  have := isIso_whiskerR hX c₀₁₁.hom g
  rw [← cancel_epi (whiskerR hX c₀₁₁.hom g), ← Category.assoc, q, ← whiskerL_comp, Iso.hom_inv_id,
    whiskerL_id, ← whiskerR_comp, Iso.hom_inv_id, whiskerR_id]

/-- The triangle identity on the two edges of a simplex with three vertices. -/
theorem triangle_simplex (a : Fin 3 → X.Obj) (p : FibreCat X a) {f : ArrowCat X (a 0) (a 1)}
    {g : ArrowCat X (a 1) (a 2)} (ef : (X.edgeFunctor a 0 1 (by decide)).obj p = f)
    (eg : (X.edgeFunctor a 1 2 (by decide)).obj p = g) :
    (assocApp hX f (unitArrow X (a 1)) g).hom ≫
        whiskerL hX f ((leftUnitorNatIso hX (a 1) (a 2)).hom.app g) =
      whiskerR hX ((rightUnitorNatIso hX (a 0) (a 1)).hom.app f) g := by
  have hself : (X.edgeFunctor a 1 1 le_rfl).obj p =
      (X.degenerateEdge (a 1)).obj ((X.vertexFunctor a 1).obj p) :=
    Functor.congr_obj (X.edgeFunctor_self a 1) p
  let c₀₁₂ := cellAt hX a p (by decide : (0 : Fin 3) ≤ 1) (by decide : (1 : Fin 3) ≤ 2) ef eg rfl
  let c₀₁₁ := cellAt hX a p (by decide : (0 : Fin 3) ≤ 1) (le_refl 1) ef hself ef
  let c₁₁₂ := cellAt hX a p (le_refl 1) (by decide : (1 : Fin 3) ≤ 2) hself eg eg
  have q : c₀₁₂.hom ≫ whiskerR hX c₀₁₁.hom g ≫ (assocApp hX f _ g).hom =
      c₀₁₂.hom ≫ whiskerL hX f c₁₁₂.hom := associator_cellAt hX a p _ _ _ ef hself eg ef eg rfl
  rw [cancel_epi] at q
  have h01 : (0 : Fin 3) ≤ 1 := by decide
  have h12 : (1 : Fin 3) ≤ 2 := by decide
  have hl := leftUnitor_hom_app hX g
    (t := (X.triangleFunctor a 1 1 2 le_rfl h12).obj p)
    (v := (X.vertexFunctor a 1).obj p)
    (by rw [← eg]; exact (Functor.congr_obj (X.edgeFunctor_triangle_left a 1 2 h12) p).symm)
    (by rw [← eg]; exact (Functor.congr_obj (X.edgeFunctor_vertex_zero a 1 2 h12) p).symm)
    ((Functor.congr_obj (X.triangleFunctor_firstEdge a 1 1 2 le_rfl h12) p).trans hself)
    ((Functor.congr_obj (X.triangleFunctor_secondEdge a 1 1 2 le_rfl h12) p).trans eg)
    ((Functor.congr_obj (X.triangleFunctor_longEdge a 1 1 2 le_rfl h12) p).trans eg)
  have hr := rightUnitor_hom_app hX f
    (t := (X.triangleFunctor a 0 1 1 h01 le_rfl).obj p)
    (v := (X.vertexFunctor a 1).obj p)
    (by rw [← ef]; exact (Functor.congr_obj (X.edgeFunctor_triangle_right a 0 1 h01) p).symm)
    (by rw [← ef]; exact (Functor.congr_obj (X.edgeFunctor_vertex_one a 0 1 h01) p).symm)
    ((Functor.congr_obj (X.triangleFunctor_firstEdge a 0 1 1 h01 le_rfl) p).trans ef)
    ((Functor.congr_obj (X.triangleFunctor_secondEdge a 0 1 1 h01 le_rfl) p).trans hself)
    ((Functor.congr_obj (X.triangleFunctor_longEdge a 0 1 1 h01 le_rfl) p).trans ef)
  exact triangle_of_cells hX (unitIso hX ((X.vertexFunctor a 1).obj p)) c₀₁₁ c₁₁₂ q hl hr

/-- The triangle identity passes along isomorphisms of the two arrows. -/
theorem triangle_of_iso {x y z : X.Obj} {f₀ f : ArrowCat X x y} {g₀ g : ArrowCat X y z}
    (ef : f₀ ≅ f) (eg : g₀ ≅ g)
    (H : (assocApp hX f₀ (unitArrow X y) g₀).hom ≫
      whiskerL hX f₀ ((leftUnitorNatIso hX y z).hom.app g₀) =
        whiskerR hX ((rightUnitorNatIso hX x y).hom.app f₀) g₀) :
    (assocApp hX f (unitArrow X y) g).hom ≫
        whiskerL hX f ((leftUnitorNatIso hX y z).hom.app g) =
      whiskerR hX ((rightUnitorNatIso hX x y).hom.app f) g := by
  have nl : whiskerL hX (unitArrow X y) eg.hom ≫ (leftUnitorNatIso hX y z).hom.app g =
      (leftUnitorNatIso hX y z).hom.app g₀ ≫ eg.hom :=
    (leftUnitorNatIso hX y z).hom.naturality eg.hom
  have nr : whiskerR hX ef.hom (unitArrow X y) ≫ (rightUnitorNatIso hX x y).hom.app f =
      (rightUnitorNatIso hX x y).hom.app f₀ ≫ ef.hom :=
    (rightUnitorNatIso hX x y).hom.naturality ef.hom
  have := isIso_whiskerR hX ef.hom (unitArrow X y)
  have := isIso_whiskerR hX (whiskerR hX ef.hom (unitArrow X y)) g₀
  have := isIso_whiskerL hX ((horizontalComp hX x y y).obj (f, unitArrow X y)) eg.hom
  have b₁ : (assocApp hX f (unitArrow X y) g₀).hom ≫
      whiskerL hX f ((leftUnitorNatIso hX y z).hom.app g₀) =
        whiskerR hX ((rightUnitorNatIso hX x y).hom.app f) g₀ := by
    refine eq_of_intertwined (whiskerR hX (whiskerR hX ef.hom (unitArrow X y)) g₀)
      (whiskerR hX ef.hom g₀) ?_ ?_ H
    · rw [← Category.assoc, assocApp_naturality₁, Category.assoc, Category.assoc,
        ← whiskerL_whiskerR]
      rfl
    · rw [← whiskerR_comp, nr, whiskerR_comp]
  refine eq_of_intertwined (whiskerL hX ((horizontalComp hX x y y).obj (f, unitArrow X y)) eg.hom)
    (whiskerL hX f eg.hom) ?_ ?_ b₁
  · rw [← Category.assoc, assocApp_naturality₃, Category.assoc, Category.assoc, ← whiskerL_comp,
      nl, whiskerL_comp]
  · rw [whiskerL_whiskerR]
    rfl

/-- The triangle identity for all pairs of arrows. -/
theorem horizontal_triangle {x y z : X.Obj} (f : ArrowCat X x y) (g : ArrowCat X y z) :
    (assocApp hX f (unitArrow X y) g).hom ≫
        whiskerL hX f ((leftUnitorNatIso hX y z).hom.app g) =
      whiskerR hX ((rightUnitorNatIso hX x y).hom.app f) g := by
  have := isEquivalence_twoEdges hX x y z
  obtain ⟨p, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := X.twoEdges x y z) (f, g)
  have key : ∀ (a : Fin 3 → X.Obj) {x' y' z' : X.Obj}, a 0 = x' → a 1 = y' → a 2 = z' →
      ∀ (q : FibreCat X a) {f' : ArrowCat X x' y'} {g' : ArrowCat X y' z'},
        HEq ((X.edgeFunctor a 0 1 (by decide)).obj q) f' →
        HEq ((X.edgeFunctor a 1 2 (by decide)).obj q) g' →
        (assocApp hX f' (unitArrow X y') g').hom ≫
            whiskerL hX f' ((leftUnitorNatIso hX y' z').hom.app g') =
          whiskerR hX ((rightUnitorNatIso hX x' y').hom.app f') g' := by
    rintro a _ _ _ rfl rfl rfl q _ _ ⟨⟩ ⟨⟩
    exact triangle_simplex hX a q rfl rfl
  exact triangle_of_iso hX ((CategoryTheory.Prod.fst _ _).mapIso e)
    ((CategoryTheory.Prod.snd _ _).mapIso e)
    (@key ![x, y, z] x y z rfl rfl rfl p _ _ HEq.rfl HEq.rfl)

end NUpleSimplicialSpace

end HigherCat
