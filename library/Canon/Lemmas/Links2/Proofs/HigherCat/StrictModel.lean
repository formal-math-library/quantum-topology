import Canon.Lemmas.Links2.Proofs.HigherCat.StrictCells
import Canon.Lemmas.Links2.Proofs.HigherCat.TriangleModel
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.DualsHcomp

/-!
# Strict triangles in the bicategory of the pinned space

The triangles and tetrahedra of an injectively fibrant n-fold Segal space with objects as vertices
form a calculus of triangles. Through the pinned space they are composites and associators in its
bicategory.

## Main results

* `Published2.Links.HigherCat.strictModel`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLurie
open MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismLow.DimensionTwo.DualPart
open Canon.MultiSimplicialSpace

namespace Published2.Links.HigherCat

variable {n : ℕ} {X : Canon.MultiSimplicialSpace.{0} (n + 2)} {a c : ℕ}
  {P P' : Canon.MultiSimplicialSpace.{0} (n + 1)} {v : Fin (a + 1) → X.Object}
  {v' : Fin (c + 1) → X.Object}

/-- An object of a space over a level, in the pinned space. -/
noncomputable abbrev pinPoint {ψ : P ⟶ X.slice.obj (op ⦋a⦌)} (h : HasVertices ψ v) (p : P.Object) :
    levelPoint (pinned (firstTwo X)) a :=
  ((pins ψ h).app (op ⦋0⦌)).app (op ⦋0⦌) (lineObject p)

/-- Parts of simplices, in the pinned space. -/
theorem levelMap_pinPoint {ψ : P ⟶ X.slice.obj (op ⦋a⦌)} {h : HasVertices ψ v}
    {ψ' : P' ⟶ X.slice.obj (op ⦋c⦌)} {h' : HasVertices ψ' v'} (θ : ⦋c⦌ ⟶ ⦋a⦌)
    (hv : v ∘ θ.toOrderHom = v') {p : P.Object} {p' : P'.Object}
    (e : subsimplex θ (p.map ψ) = p'.map ψ') :
    levelMap θ (pinPoint h p) = pinPoint h' p' := by
  refine map_pins θ hv ?_
  exact (map_degenerate (ψ ≫ X.slice.map θ.op) p _).trans
    ((congrArg (degenerate · _) e).trans (map_degenerate ψ' p' _).symm)

variable {x y z : X.Object} {p : (Hom x y).Object} {q : (Hom y z).Object} {r : (Hom x z).Object}
  {σ : X.Simplices 2}

/-- A triangle in the pinned space. -/
noncomputable abbrev pinTriangle (hσ : IsComposite p q r σ) : levelPoint (pinned (firstTwo X)) 2 :=
  pinPoint (hasVertices_chainι ![x, y, z]) (triangleObject hσ)

variable (hr : ∀ a, IsSegalSpace ((firstTwo X).obj a))
  (hc : ∀ b, IsSegalSpace (firstTwo X ⋙ (evaluation _ _).obj b))

/-- The sides of a triangle in the pinned space. -/
theorem edgeOf_pinTriangle (hσ : IsComposite p q r σ) :
    edgeOf (pinned (firstTwo X)) (pinTriangle hσ) 0 1 = (strictArr hr hc p).edge ∧
      edgeOf (pinned (firstTwo X)) (pinTriangle hσ) 1 2 = (strictArr hr hc q).edge ∧
      edgeOf (pinned (firstTwo X)) (pinTriangle hσ) 0 2 = (strictArr hr hc r).edge := by
  refine ⟨levelMap_pinPoint _ ?_ ?_, levelMap_pinPoint _ ?_ ?_, levelMap_pinPoint _ ?_ ?_⟩
  · ext i; fin_cases i <;> rfl
  · exact (congrArg (subsimplex · σ) (by decide)).trans hσ.1
  · ext i; fin_cases i <;> rfl
  · exact (congrArg (subsimplex · σ) (by decide)).trans hσ.2.1
  · ext i; fin_cases i <;> rfl
  · exact (congrArg (subsimplex · σ) (by decide)).trans hσ.2.2

/-- A triangle is the triangle on its three vertices. -/
theorem triangleOf_vertices {W : SimplicialObject (SimplicialObject SSet.{u})}
    (T : levelPoint W 2) : triangleOf W T 0 1 2 = T := by
  refine (congrArg (fun θ : ⦋2⦌ ⟶ ⦋2⦌ => levelMap θ T)
    (show _ = 𝟙 (⦋2⦌ : SimplexCategory) by decide)).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app
    (W.map_id (op ⦋2⦌)) (op ⦋0⦌)) (op ⦋0⦌)) T

/-- A triangle with the sides `p`, `q` and `r`, as a cell from `r` to the composite. -/
noncomputable def pinTriangleCell (hσ : IsComposite p q r σ) :
    (strictArr hr hc r).point ⟶ (compArr (strictArr hr hc p) (strictArr hr hc q)).point :=
  triangleCell (i := 0) (j := 1) (k := 2) (by decide) (by decide)
    (edgeOf_pinTriangle hr hc hσ).1 (edgeOf_pinTriangle hr hc hσ).2.1
    (edgeOf_pinTriangle hr hc hσ).2.2

instance (hσ : IsComposite p q r σ) : IsIso (pinTriangleCell hr hc hσ) :=
  inferInstanceAs (IsIso (triangleCell _ _ _ _ _))

variable {p' : (Hom x y).Object} {q' : (Hom y z).Object} {r' : (Hom x z).Object}
  {σ' : X.Simplices 2}

/-- Horizontal composites of 2-morphisms along triangles are those of their cells. -/
theorem strictCell_comp_pinTriangleCell {hσ : IsComposite p q r σ} {hσ' : IsComposite p' q' r' σ'}
    {f : (Hom p p').Object} {g : (Hom q q').Object} {k : (Hom r r').Object}
    (H : IsHComp hσ hσ' f g k) :
    strictCell hr hc (SSet.π₀.mk k) ≫ pinTriangleCell hr hc hσ' =
      pinTriangleCell hr hc hσ ≫
        horCell (strictCell hr hc (SSet.π₀.mk f)) (strictCell hr hc (SSet.π₀.mk g)) := by
  obtain ⟨W, hs, ht, hf, hg, hk⟩ := H
  let h := isMarked_pinned hr hc
  let e := ((pins (chainι (a := ⦋2⦌) ![x, y, z]) (hasVertices_chainι _)).app (op ⦋1⦌)).app
    (op ⦋0⦌) W
  have es : edgeSource (pinned (firstTwo X) _⦋2⦌) e = pinTriangle hσ :=
    (edgeSource_map _ _).trans (congrArg _ hs)
  have et : edgeTarget (pinned (firstTwo X) _⦋2⦌) e = pinTriangle hσ' :=
    (edgeTarget_map _ _).trans (congrArg _ ht)
  let w : h.isPinned.Cell (triangleOf _ (pinTriangle hσ) 0 1 2)
      (triangleOf _ (pinTriangle hσ') 0 1 2) :=
    HoPoint.edgeHom e (es.trans (triangleOf_vertices _).symm)
      (et.trans (triangleOf_vertices _).symm)
  have key := face_comp_triangleCell (h := h) (i := 0) (j := 1) (k := 2) (i' := 0) (j' := 1)
    (k' := 2) (hij := by decide) (hjk := by decide) (hij' := by decide) (hjk' := by decide)
    (e₂ := (edgeOf_pinTriangle hr hc hσ).1) (e₀ := (edgeOf_pinTriangle hr hc hσ).2.1)
    (e₁ := (edgeOf_pinTriangle hr hc hσ).2.2) (e₂' := (edgeOf_pinTriangle hr hc hσ').1)
    (e₀' := (edgeOf_pinTriangle hr hc hσ').2.1) (e₁' := (edgeOf_pinTriangle hr hc hσ').2.2) w
  have face_eq : ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) {s t : X.Object} (_ : ![x, y, z] ∘ θ.toOrderHom = ![s, t])
      {m m' : (Hom s t).Object} (u : (Hom m m').Object)
      (_ : ((chainι (a := ⦋2⦌) ![x, y, z] ≫ X.slice.map θ.op).app
          (op ((Canon.MultiSimplex.cons n).obj (⦋1⦌, Canon.MultiSimplex.zero n)))).app (op ⦋0⦌) W =
        ((homι s t).app
          (op ((Canon.MultiSimplex.cons n).obj (⦋1⦌, Canon.MultiSimplex.zero n)))).app (op ⦋0⦌) u.1)
      hs' ht', h.isPinned.face θ hs' ht' w = strictCell hr hc (SSet.π₀.mk u) := by
    intro θ s t hv m m' u hu hs' ht'
    refine HoPoint.arrow_injective ?_
    rw [IsPinned.arrow_face, arrow_strictCell_mk, HoPoint.arrow_edgeHom, HoArrow.map_ofEdge]
    exact congrArg HoArrow.ofEdge (map_pins θ hv hu)
  have h₁ := face_eq (SimplexCategory.δ 1) (s := x) (t := z) (by ext i; fin_cases i <;> rfl) k
    (congrArg (((homι x z).app _).app (op ⦋0⦌)) hk)
  have h₂ := face_eq (SimplexCategory.δ 2) (s := x) (t := y) (by ext i; fin_cases i <;> rfl) f
    (congrArg (((homι x y).app _).app (op ⦋0⦌)) hf)
  have h₀ := face_eq (SimplexCategory.δ 0) (s := y) (t := z) (by ext i; fin_cases i <;> rfl) g
    (congrArg (((homι y z).app _).app (op ⦋0⦌)) hg)
  rw [h₁, h₂, h₀] at key
  exact key

/-- The degenerate edges at the ends of a morphism are its identities. -/
theorem edgeOf_strictArr (p : (Hom x y).Object) :
    edgeOf (pinned (firstTwo X)) (strictArr hr hc p).edge 0 0 =
        (strictArr hr hc (identity x)).edge ∧
      edgeOf (pinned (firstTwo X)) (strictArr hr hc p).edge 1 1 =
        (strictArr hr hc (identity y)).edge := by
  have key : ∀ (i : Fin 2) {s : X.Object} {θ : ⦋1⦌ ⟶ ⦋1⦌},
      θ = SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ i →
      ![x, y] i = s → subsimplex θ p.1 = (identity s).1 := by
    rintro i _ _ rfl rfl
    refine (subsimplex_subsimplex _ _ p.1).symm.trans
      ((congrArg (subsimplex _) (simplexVertex_hom p i)).trans ?_)
    fin_cases i
    · exact map_degenerate_self x _
    · exact map_degenerate_self y _
  refine ⟨levelMap_pinPoint _ ?_ (key 0 (by decide) rfl), levelMap_pinPoint _ ?_
    (key 1 (by decide) rfl)⟩ <;>
  · ext i; fin_cases i <;> rfl

/-- The identity of an object, compared with the identity of its mark. -/
noncomputable def strictUnit (x : X.Object) :
    (strictArr hr hc (identity x)).point ⟶ (idArr (strictObj hr hc x)).point :=
  degenerateToId (edgeOf_strictArr hr hc (identity x)).1

instance (x : X.Object) : IsIso (strictUnit hr hc x) :=
  inferInstanceAs (IsIso (degenerateToId _))

/-- The degenerate triangles on the left are inverse left unitors. -/
theorem pinTriangleCell_left (q : (Hom x y).Object) :
    pinTriangleCell hr hc (leftTriangle q).2 ≫
        horCell (strictUnit hr hc x) (𝟙 (strictArr hr hc q).point) ≫
          (leftUnitorIso (strictArr hr hc q)).hom = 𝟙 _ := by
  have e : triangleOf (pinned (firstTwo X)) (pinTriangle (leftTriangle q).2) 0 1 2 =
      triangleOf (pinned (firstTwo X)) (strictArr hr hc q).edge 0 0 1 :=
    (triangleOf_vertices _).trans (levelMap_pinPoint _ (by ext i; fin_cases i <;> rfl)
      (congrArg (subsimplex · q.1) (by decide))).symm
  rw [pinTriangleCell, triangleCell_congr (hij' := le_rfl) (hjk' := by decide)
    (e₂' := (edgeOf_strictArr hr hc q).1) (e₀' := edgeOf_self _) (e₁' := edgeOf_self _) e,
    strictUnit, degenerateToId_congr _ (edgeOf_strictArr hr hc q).1]
  exact triangleCell_left _ _

/-- The degenerate triangles on the right are inverse right unitors. -/
theorem pinTriangleCell_right (p : (Hom x y).Object) :
    pinTriangleCell hr hc (rightTriangle p).2 ≫
        horCell (𝟙 (strictArr hr hc p).point) (strictUnit hr hc y) ≫
          (rightUnitorIso (strictArr hr hc p)).hom = 𝟙 _ := by
  have e : triangleOf (pinned (firstTwo X)) (pinTriangle (rightTriangle p).2) 0 1 2 =
      triangleOf (pinned (firstTwo X)) (strictArr hr hc p).edge 0 1 1 :=
    (triangleOf_vertices _).trans (levelMap_pinPoint _ (by ext i; fin_cases i <;> rfl)
      (congrArg (subsimplex · p.1) (by decide))).symm
  rw [pinTriangleCell, triangleCell_congr (hij' := by decide) (hjk' := le_rfl)
    (e₂' := edgeOf_self _) (e₀' := (edgeOf_strictArr hr hc p).2) (e₁' := edgeOf_self _) e,
    strictUnit, degenerateToId_congr _ (edgeOf_strictArr hr hc p).2]
  exact triangleCell_right _ _

/-- The associator compares the two ways of cutting a tetrahedron into triangles. -/
theorem pinTriangleCell_assoc {w : X.Object} {s : (Hom z w).Object} {pq : (Hom x z).Object}
    {qs : (Hom y w).Object} {r : (Hom x w).Object} {t₀ t₁ t₂ t₃ : X.Simplices 2}
    (h₀ : IsComposite q s qs t₀) (h₁ : IsComposite pq s r t₁) (h₂ : IsComposite p qs r t₂)
    (h₃ : IsComposite p q pq t₃) {T : X.Simplices 3} (e₀ : face 0 T = t₀) (e₁ : face 1 T = t₁)
    (e₂ : face 2 T = t₂) (e₃ : face 3 T = t₃) :
    pinTriangleCell hr hc h₁ ≫
        horCell (pinTriangleCell hr hc h₃) (𝟙 (strictArr hr hc s).point) ≫
          (assocIso (strictArr hr hc p) (strictArr hr hc q) (strictArr hr hc s)).hom =
      pinTriangleCell hr hc h₂ ≫
        horCell (𝟙 (strictArr hr hc p).point) (pinTriangleCell hr hc h₀) := by
  have hT : ∀ i, simplexVertex i T =
      objectSimplex (![x, y, z, w] i) (Canon.MultiSimplex.zero (n + 1)) := fun i => by
    fin_cases i
    · exact simplexVertex_of_part e₃ 0 (h₃.simplexVertex_eq 0)
    · exact simplexVertex_of_part e₃ 1 (h₃.simplexVertex_eq 1)
    · exact simplexVertex_of_part e₃ 2 (h₃.simplexVertex_eq 2)
    · exact simplexVertex_of_part e₀ 2 (h₀.simplexVertex_eq 2)
  let T' : (chainSpace (a := ⦋3⦌) ![x, y, z, w]).Object :=
    ⟨T, mem_chainSubcomplex_of_simplexVertex hT⟩
  let ω := pinPoint (hasVertices_chainι (a := 3) ![x, y, z, w]) T'
  have tri : ∀ {i j k : Fin 4} {x' y' z' : X.Object} {p' : (Hom x' y').Object}
      {q' : (Hom y' z').Object} {r' : (Hom x' z').Object} {t : X.Simplices 2}
      (ht : IsComposite p' q' r' t), ![x, y, z, w] ∘
        (SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k) le_sup_left le_sup_left).toOrderHom =
          ![x', y', z'] →
      subsimplex (SimplexCategory.mkOfLeComp i (i ⊔ j) (i ⊔ j ⊔ k) le_sup_left le_sup_left) T = t →
      triangleOf (pinned (firstTwo X)) (pinTriangle ht) 0 1 2 =
        triangleOf (pinned (firstTwo X)) ω i j k := fun ht hv e =>
    (triangleOf_vertices _).trans (levelMap_pinPoint
      (h := hasVertices_chainι (a := 3) ![x, y, z, w]) (h' := hasVertices_chainι _) _ hv
      (p := T') (p' := triangleObject ht) e).symm
  have edge : ∀ {i j : Fin 4} {x' y' : X.Object} {p' : (Hom x' y').Object}, ![x, y, z, w] ∘
        (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).toOrderHom = ![x', y'] →
      subsimplex (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left) T = p'.1 →
      edgeOf (pinned (firstTwo X)) ω i j = (strictArr hr hc p').edge := fun hv e =>
    levelMap_pinPoint (h := hasVertices_chainι (a := 3) ![x, y, z, w]) _ hv (p := T') e
  have e₀₁ : edgeOf _ ω 0 1 = (strictArr hr hc p).edge := edge (by ext i; fin_cases i <;> rfl)
    ((subsimplex_of_part e₃ (η := SimplexCategory.δ (2 : Fin 3)) (by decide)).trans h₃.1)
  have e₁₂ : edgeOf _ ω 1 2 = (strictArr hr hc q).edge := edge (by ext i; fin_cases i <;> rfl)
    ((subsimplex_of_part e₃ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans h₃.2.1)
  have e₂₃ : edgeOf _ ω 2 3 = (strictArr hr hc s).edge := edge (by ext i; fin_cases i <;> rfl)
    ((subsimplex_of_part e₀ (η := SimplexCategory.δ (0 : Fin 3)) (by decide)).trans h₀.2.1)
  have e₀₂ : edgeOf _ ω 0 2 = (strictArr hr hc pq).edge := edge (by ext i; fin_cases i <;> rfl)
    ((subsimplex_of_part e₃ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans h₃.2.2)
  have e₁₃ : edgeOf _ ω 1 3 = (strictArr hr hc qs).edge := edge (by ext i; fin_cases i <;> rfl)
    ((subsimplex_of_part e₀ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans h₀.2.2)
  have e₀₃ : edgeOf _ ω 0 3 = (strictArr hr hc r).edge := edge (by ext i; fin_cases i <;> rfl)
    ((subsimplex_of_part e₁ (η := SimplexCategory.δ (1 : Fin 3)) (by decide)).trans h₁.2.2)
  have k₀ : pinTriangleCell hr hc h₀ = triangleCell (by decide) (by decide) e₁₂ e₂₃ e₁₃ :=
    triangleCell_congr (tri h₀ (by ext i; fin_cases i <;> rfl)
      ((congrArg (subsimplex · T) (by decide)).trans e₀))
  have k₁ : pinTriangleCell hr hc h₁ = triangleCell (by decide) (by decide) e₀₂ e₂₃ e₀₃ :=
    triangleCell_congr (tri h₁ (by ext i; fin_cases i <;> rfl)
      ((congrArg (subsimplex · T) (by decide)).trans e₁))
  have k₂ : pinTriangleCell hr hc h₂ = triangleCell (by decide) (by decide) e₀₁ e₁₃ e₀₃ :=
    triangleCell_congr (tri h₂ (by ext i; fin_cases i <;> rfl)
      ((congrArg (subsimplex · T) (by decide)).trans e₂))
  have k₃ : pinTriangleCell hr hc h₃ = triangleCell (by decide) (by decide) e₀₁ e₁₂ e₀₂ :=
    triangleCell_congr (tri h₃ (by ext i; fin_cases i <;> rfl)
      ((congrArg (subsimplex · T) (by decide)).trans e₃))
  rw [k₀, k₁, k₂, k₃]
  exact triangleCell_assoc (hij := by decide) (hjk := by decide) (hkt := by decide)

/-- The identity of an object, as an isomorphism. -/
noncomputable def strictUnitIso (x : X.Object) :
    strictArr hr hc (identity x) ≅ idArr (strictObj hr hc x) :=
  isoOfCell (asIso (strictUnit hr hc x))

/-- A triangle, as an isomorphism. -/
noncomputable def pinTriangleIso (hσ : IsComposite p q r σ) :
    strictArr hr hc r ≅ compArr (strictArr hr hc p) (strictArr hr hc q) :=
  isoOfCell (asIso (pinTriangleCell hr hc hσ))

variable (hX : Canon.IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)

/-- The calculus of triangles of an n-fold Segal space, in the bicategory of its pinned space. -/
noncomputable def strictModel :
    TriangleModel (triangleCalculus hX hN) (MarkedBicat (isMarked_pinned hr hc)) where
  obj := strictObj hr hc
  hom := strictHom hr hc hX hN
  unit := strictUnitIso hr hc
  tri := fun t => pinTriangleIso hr hc t.2
  hcomp_tri := fun {x y z p p' q q' r r'} t t' φ ψ => by
    obtain ⟨f, rfl⟩ := φ.mk_surjective
    obtain ⟨g, rfl⟩ := ψ.mk_surjective
    obtain ⟨k, H⟩ := exists_isHComp hX hN.isSegalSpace_direction_zero t.2 t'.2 f g
    refine (congrArg (· ≫ pinTriangleCell hr hc t'.2)
      (congrArg (strictCell hr hc) (hcompClass_eq hX hN H))).trans
        ((strictCell_comp_pinTriangleCell hr hc H).trans ?_)
    refine congrArg (pinTriangleCell hr hc t.2 ≫ ·) ?_
    exact ((horCell_comp _ _ _ _).trans
      (congrArg₂ horCell (Category.comp_id _) (Category.id_comp _))).symm
  left_tri := fun q => pinTriangleCell_left hr hc q
  right_tri := fun p => pinTriangleCell_right hr hc p
  assoc_tri := fun {x y z w p q s pq qs r t₀ t₁ t₂ t₃} ⟨T, e₀, e₁, e₂, e₃⟩ =>
    pinTriangleCell_assoc hr hc t₀.2 t₁.2 t₂.2 t₃.2 e₀ e₁ e₂ e₃

end Published2.Links.HigherCat
