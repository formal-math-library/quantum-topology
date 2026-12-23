import Canon.Lemmas.InfinityCat.CoherentThreeSimplex
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.StrictArrows
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# Homotopic commutative squares of a simplicial category

Let two commutative squares from `ψ : R ⟶ B` to `i : T ⟶ Y` have the same class as edges of the
arrows of the coherent nerve.  Then there are homotopies `v` of their sides `R ⟶ T` and `H` of their
sides `B ⟶ Y` whose two images in the maps from `R` to `Y` are homotopic relative to their ends.

## Main results

* `CoherentNerve.ofNerve_mk₂`: a strict chain of two maps is the triangle with constant homotopy.
* `CoherentNerve.exists_homotopies_of_strictArrows`: the homotopies.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SimplicialCategory SSet

noncomputable section

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The constant edge at a map ends at the map. -/
theorem δ_constSimplex {P Q : C} (f : P ⟶ Q) (i : Fin 2) :
    (sHom P Q).δ i (constSimplex f (op ⦋1⦌)) = homEquiv' P Q f :=
  (map_constSimplex f (SimplexCategory.δ i).op).trans (constSimplex_zero f)

/-- A strict chain of two maps is their triangle with the constant homotopy. -/
theorem ofNerve_mk₂ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f g) =
      triangle f g (constSimplex (f ≫ g) (op ⦋1⦌)) (δ_constSimplex (f ≫ g) 0) := by
  obtain ⟨e, he, -, hS⟩ := exists_triangle_of_faces
    ((ofNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) f g (f ≫ g)
    ((δ_naturality_apply (ofNerve C) 2 _).symm.trans (congrArg _ (nerve.δ₂_mk₂_eq f g)))
    ((δ_naturality_apply (ofNerve C) 0 _).symm.trans (congrArg _ (nerve.δ₀_mk₂_eq f g)))
    ((δ_naturality_apply (ofNerve C) 1 _).symm.trans (congrArg _ (nerve.δ₁_mk₂_eq f g)))
  obtain ⟨-, -, h⟩ := triangle_eq_imp (he := δ_zero_twoCell _) (he' := he)
    ((eq_triangle (ofOrderFunctor (down.{v} 2 ⋙ ComposableArrows.mk₂ f g))).symm.trans hS)
  rw [hS]
  congr 1
  rw [← h]
  rfl

/-- A map out of a product restricted along a map of the second factor, on simplices. -/
theorem whiskerLeft_comp_app {K A B E : SSet.{w}} (g : A ⟶ B) (Φ : K ⊗ B ⟶ E)
    {n : SimplexCategoryᵒᵖ} (x : K.obj n) (y : A.obj n) :
    (K ◁ g ≫ Φ).app n ((x, y) : (K ⊗ A).obj n) = Φ.app n ((x, g.app n y) : (K ⊗ B).obj n) :=
  rfl

/-- The faces of a composite of edges of maps. -/
theorem δ_sComp {P Q U : C} {x : (sHom P Q) _⦋1⦌} {y : (sHom Q U) _⦋1⦌} {f : P ⟶ Q} {g : Q ⟶ U}
    (l : Fin 2) (hx : (sHom P Q).δ l x = homEquiv' P Q f)
    (hy : (sHom Q U).δ l y = homEquiv' Q U g) :
    (sHom P U).δ l (sComp x y) = homEquiv' P U (f ≫ g) := by
  refine (sComp_map (SimplexCategory.δ l).op x y).trans ((congrArg₂ sComp hx hy).trans ?_)
  rw [← constSimplex_zero, ← constSimplex_zero, sComp_constSimplex, constSimplex_zero]

variable {R T B Y : C} {ψ : R ⟶ B} {i : T ⟶ Y}

/-- The edge of a commutative square. -/
def squareEdge (a : Arrow.mk ψ ⟶ Arrow.mk i) :
    Edge ((strictArrows C).app (op ⦋0⦌) (ComposableArrows.mk₀ (Arrow.mk ψ)))
      ((strictArrows C).app (op ⦋0⦌) (ComposableArrows.mk₀ (Arrow.mk i))) :=
  (nerve.edgeMk a).map (strictArrows C)

/-- The vertices of a simplex of the square shape. -/
abbrev shapePoint {n : ℕ} (r : Fin (n + 1) →o Fin 2) (t : Fin (n + 1) →o Fin 3) :
    ((Δ[1] : SSet.{w}) ⊗ Δ[2]) _⦋n⦌ :=
  (SSet.stdSimplex.objMk r, SSet.stdSimplex.objMk t)

/-- The edge of an identity square is the identity edge. -/
theorem squareEdge_id (i : T ⟶ Y) : squareEdge (𝟙 (Arrow.mk i)) = Edge.id _ :=
  (congrArg (Edge.map · (strictArrows C)) (nerve.edgeMk_id _)).trans (Edge.map_id _ _)

/-- The image of a commutative square in the homotopy category of arrows. -/
abbrev squareClass (a : Arrow.mk ψ ⟶ Arrow.mk i) :=
  (InfinityCat.nerveClasses (strictArrows C)).map a

variable [Quasicategory (SimplicialNerve C)]

/-- **Homotopic squares.** -/
theorem exists_homotopies_of_strictArrows (a b : Arrow.mk ψ ⟶ Arrow.mk i)
    (h : squareClass a = squareClass b) :
    ∃ (v : Edge (X := sHom R T) (homEquiv' R T a.left) (homEquiv' R T b.left))
      (H : Edge (X := sHom B Y) (homEquiv' B Y a.right) (homEquiv' B Y b.right))
      (P Q : (sHom R Y) _⦋0⦌) (p q : Edge P Q),
      p.edge = sComp (constSimplex ψ (op ⦋1⦌)) H.edge ∧
        q.edge = sComp v.edge (constSimplex i (op ⦋1⦌)) ∧
          Truncated.HomotopyCategory.homMk p.toTruncated =
            Truncated.HomotopyCategory.homMk q.toTruncated := by
  obtain ⟨c⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (squareEdge b)
    (Edge.id _) (squareEdge a)).2
    (((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans
      h.symm)
  let Φ : (Δ[1] : SSet.{max u v}) ⊗ Δ[2] ⟶ SimplicialNerve C :=
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm c.simplex)
  let F := InfinityCat.arrowsEvaluation C ≫ ofNerve C
  -- On a side of the shape the diagram is that of a square.
  have side : ∀ (m : Fin 3) (x : (nerve (Arrow C)) _⦋1⦌),
      ((ihom (Δ[1] : SSet.{max u v})).obj (SimplicialNerve C)).δ m c.simplex =
        (strictArrows C).app (op ⦋1⦌) x →
      ∀ {n : ℕ} (r : Fin (n + 1) →o Fin 2) (t : Fin (n + 1) →o Fin 2) (t' : Fin (n + 1) →o Fin 3)
        (_ : ∀ l, t' l = m.succAbove (t l)),
        Φ.app (op ⦋n⦌) (shapePoint.{max u v} r t') = F.app (op ⦋n⦌) (SSet.stdSimplex.objMk r,
          (SSet.yonedaEquiv.symm x).app (op ⦋n⦌) (SSet.stdSimplex.objMk t)) := by
    intro m x hm n r t t' ht
    have h' : (Δ[1] : SSet.{max u v}) ◁ SSet.stdSimplex.δ m ≫ Φ =
        (Δ[1] : SSet.{max u v}) ◁ SSet.yonedaEquiv.symm x ≫ F := by
      rw [← uncurry_natural_left, SSet.δ_comp_yonedaEquiv_symm, hm, ← uncurry_curry
        ((Δ[1] : SSet.{max u v}) ◁ SSet.yonedaEquiv.symm x ≫ F), curry_natural_left]
      exact congrArg MonoidalClosed.uncurry (SSet.yonedaEquiv.injective (by
        rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl))
    refine (congrArg (Φ.app (op ⦋n⦌)) (Prod.ext rfl (SSet.stdSimplex.ext _ _ ht) :
      shapePoint.{max u v} r t' = (SSet.stdSimplex.objMk r,
        (SSet.stdSimplex.δ m).app (op ⦋n⦌) (SSet.stdSimplex.objMk t)))).trans ?_
    refine (whiskerLeft_comp_app (SSet.stdSimplex.δ m) Φ _ _).symm.trans ?_
    rw [h']
    exact whiskerLeft_comp_app (SSet.yonedaEquiv.symm x) F _ _
  have sideA := fun {n : ℕ} => side 1 (ComposableArrows.mk₁ a) c.d₁ (n := n)
  have sideB := fun {n : ℕ} => side 2 (ComposableArrows.mk₁ b) c.d₂ (n := n)
  have sideI := fun {n : ℕ} => side 0 (ComposableArrows.mk₁ (𝟙 (Arrow.mk i)))
    (c.d₀.trans (congrArg Edge.edge (squareEdge_id i)).symm) (n := n)
  have hδ : ∀ {n : ℕ} (r : Fin (n + 2) →o Fin 2) (t : Fin (n + 2) →o Fin 3) (l : Fin (n + 2)),
      (SimplicialNerve C).δ l (Φ.app (op ⦋n + 1⦌) (shapePoint.{max u v} r t)) =
        Φ.app (op ⦋n⦌) (shapePoint.{max u v} (r.comp (Fin.succAboveOrderEmb l).toOrderHom)
          (t.comp (Fin.succAboveOrderEmb l).toOrderHom)) := fun r t l =>
    (SSet.δ_naturality_apply Φ l _).symm.trans (congrArg (Φ.app _)
      (Prod.ext (SSet.stdSimplex.ext _ _ fun _ => rfl) (SSet.stdSimplex.ext _ _ fun _ => rfl)))
  let o₂ (x y : Fin 2) (h : x ≤ y) : Fin 2 →o Fin 2 := ⟨![x, y], Fin.monotone_iff_le_succ.2
    fun l => by fin_cases l; exact h⟩
  have mono : ∀ {n m : ℕ} (w : Fin (n + 1) → Fin m), (∀ l : Fin n, w l.castSucc ≤ w l.succ) →
      Monotone w := fun w h => Fin.monotone_iff_le_succ.2 h
  let face (r : Fin 3 → Fin 2) (t : Fin 3 → Fin 3) (hr : Monotone r := by exact mono _ (by decide))
      (ht : Monotone t := by exact mono _ (by decide)) :=
    Φ.app (op ⦋2⦌) (shapePoint.{max u v} ⟨r, hr⟩ ⟨t, ht⟩)
  let W := face ![0, 1, 1] ![0, 1, 2]
  let U := face ![0, 0, 1] ![0, 1, 2]
  let V := face ![0, 0, 0] ![0, 1, 2]
  let G := face ![1, 1, 1] ![0, 1, 2]
  have hrefl : ∀ {X X' : C} {f g : X ⟶ X'}, f = g → f = eqToHom rfl ≫ g ≫ eqToHom rfl :=
    fun h => h.trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨eH, heH, heH', hG⟩ := exists_triangle_of_faces G b.right (𝟙 Y) a.right
    ((hδ _ _ 2).trans ((sideB _ (o₂ 0 1 (by decide)) _ (fun l => by fin_cases l <;> rfl)).trans
      (congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₁ rfl rfl (hrefl ?_)
        exact Category.id_comp _))))
    ((hδ _ _ 0).trans ((sideI _ (o₂ 0 1 (by decide)) _ (fun l => by fin_cases l <;> rfl)).trans
      (congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₁ rfl rfl (hrefl ?_)
        exact Category.id_comp _))))
    ((hδ _ _ 1).trans ((sideA _ (o₂ 0 1 (by decide)) _ (fun l => by fin_cases l <;> rfl)).trans
      (congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₁ rfl rfl (hrefl ?_)
        exact Category.id_comp _))))
  obtain ⟨eV, heV, heV', hV⟩ := exists_triangle_of_faces V b.left (𝟙 T) a.left
    ((hδ _ _ 2).trans ((sideB _ (o₂ 0 1 (by decide)) _ (fun l => by fin_cases l <;> rfl)).trans
      (congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₁ rfl rfl (hrefl ?_)
        exact Category.id_comp _))))
    ((hδ _ _ 0).trans ((sideI _ (o₂ 0 1 (by decide)) _ (fun l => by fin_cases l <;> rfl)).trans
      (congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₁ rfl rfl (hrefl ?_)
        exact Category.id_comp _))))
    ((hδ _ _ 1).trans ((sideA _ (o₂ 0 1 (by decide)) _ (fun l => by fin_cases l <;> rfl)).trans
      (congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₁ rfl rfl (hrefl ?_)
        exact Category.id_comp _))))
  obtain ⟨eU, heU, heU', hU⟩ := exists_triangle_of_faces U b.left i (a.left ≫ i)
    ((hδ _ _ 2).trans ((sideB _ (o₂ 0 1 (by decide)) _ (fun l => by fin_cases l <;> rfl)).trans
      (congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₁ rfl rfl (hrefl ?_)
        exact Category.id_comp _))))
    ((hδ _ _ 0).trans ((sideI _ (o₂ 0 1 (by decide)) _ (fun l => by fin_cases l <;> rfl)).trans
      (congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₁ rfl rfl (hrefl ?_)
        exact Category.comp_id _))))
    ((hδ _ _ 1).trans ((sideA _ (o₂ 0 1 (by decide)) _ (fun l => by fin_cases l <;> rfl)).trans
      (congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₁ rfl rfl (hrefl ?_)
        exact a.w.symm))))
  obtain ⟨eW, heW, heW', hW⟩ := exists_triangle_of_faces W (ψ ≫ b.right) (𝟙 Y) (ψ ≫ a.right)
    ((hδ _ _ 2).trans ((sideB _ (o₂ 0 1 (by decide)) _ (fun l => by fin_cases l <;> rfl)).trans
      (congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₁ rfl rfl (hrefl ?_)
        rfl))))
    ((hδ _ _ 0).trans ((sideI _ (o₂ 0 1 (by decide)) _ (fun l => by fin_cases l <;> rfl)).trans
      (congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₁ rfl rfl (hrefl ?_)
        exact Category.id_comp _))))
    ((hδ _ _ 1).trans ((sideA _ (o₂ 0 1 (by decide)) _ (fun l => by fin_cases l <;> rfl)).trans
      (congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₁ rfl rfl (hrefl ?_)
        rfl))))
  let o₃ (x y z : Fin 2) (h : x ≤ y ∧ y ≤ z) : Fin 3 →o Fin 2 :=
    ⟨![x, y, z], Fin.monotone_iff_le_succ.2 fun l => by
      fin_cases l
      exacts [h.1, h.2]⟩
  let solid (r : Fin 4 → Fin 2) (t : Fin 4 → Fin 3) (hr : Monotone r := by exact mono _ (by decide))
      (ht : Monotone t := by exact mono _ (by decide)) :=
    Φ.app (op ⦋3⦌) (shapePoint.{max u v} ⟨r, hr⟩ ⟨t, ht⟩)
  have known : ∀ {r r' : Fin 3 →o Fin 2} {t t' : Fin 3 →o Fin 3}, (∀ l, r l = r' l) →
      (∀ l, t l = t' l) →
      Φ.app (op ⦋2⦌) (shapePoint.{max u v} r t) = Φ.app (op ⦋2⦌) (shapePoint.{max u v} r' t') :=
    fun hr ht => congrArg (Φ.app _) (Prod.ext (SSet.stdSimplex.ext _ _ hr)
      (SSet.stdSimplex.ext _ _ ht))
  have hcomm : ψ ≫ a.right = a.left ≫ i := a.w.symm
  have hcomm' : ψ ≫ b.right = b.left ≫ i := b.w.symm
  let P := homEquiv' R Y (ψ ≫ a.right)
  let Q := homEquiv' R Y (ψ ≫ b.right)
  let idAt (f : R ⟶ Y) : Edge (homEquiv' R Y f) (homEquiv' R Y f) :=
    Edge.mk (constSimplex f (op ⦋1⦌)) (δ_constSimplex f 1) (δ_constSimplex f 0)
  have idAt_eq : ∀ f : R ⟶ Y, Truncated.HomotopyCategory.homMk (idAt f).toTruncated = 𝟙 _ :=
    fun f => by
      have h₁ : idAt f = Edge.id _ := Edge.ext ((map_constSimplex f
        (SimplexCategory.σ (0 : Fin 1)).op).symm.trans (congrArg _ (constSimplex_zero f)))
      rw [h₁]
      exact Truncated.HomotopyCategory.homMk_id _
  let EH : Edge P Q := Edge.mk (sComp (constSimplex ψ (op ⦋1⦌)) eH)
    (δ_sComp 1 (δ_constSimplex ψ 1) heH')
    (δ_sComp 0 (δ_constSimplex ψ 0) (heH.trans (congrArg (homEquiv' B Y) (Category.comp_id _))))
  let EW : Edge P Q := Edge.mk eW heW' (heW.trans (congrArg (homEquiv' R Y) (Category.comp_id _)))
  let EU : Edge P Q := Edge.mk eU (heU'.trans (congrArg (homEquiv' R Y) hcomm.symm))
    (heU.trans (congrArg (homEquiv' R Y) hcomm'.symm))
  let EV : Edge P Q := Edge.mk (sComp eV (constSimplex i (op ⦋1⦌)))
    ((δ_sComp 1 heV' (δ_constSimplex i 1)).trans (congrArg (homEquiv' R Y) hcomm.symm))
    ((δ_sComp 0 (heV.trans (congrArg (homEquiv' R T) (Category.comp_id _)))
      (δ_constSimplex i 0)).trans (congrArg (homEquiv' R Y) hcomm'.symm))
  have r₁ := homMk_tetrahedron (solid ![0, 1, 1, 1] ![0, 0, 1, 2]) ψ b.right (𝟙 Y) (ψ ≫ b.right)
    a.right (h₀₁₂ := δ_constSimplex _ 0) (h₀₁₃ := δ_constSimplex _ 0) (h₀₂₃ := heW) (h₁₂₃ := heH)
    ((hδ _ _ 3).trans ((sideB _ (o₃ 0 0 1 (by decide)) _
      (fun l => by fin_cases l <;> rfl)).trans ((congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₂ rfl rfl rfl (hrefl ?_) (hrefl ?_) <;>
          first | exact Category.id_comp _ | exact Category.comp_id _)).trans
            (ofNerve_mk₂ ψ b.right))))
    ((hδ _ _ 2).trans ((sideA _ (o₃ 0 0 1 (by decide)) _
      (fun l => by fin_cases l <;> rfl)).trans ((congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₂ rfl rfl rfl (hrefl ?_) (hrefl ?_) <;>
          first | exact Category.id_comp _ | exact Category.comp_id _)).trans
            (ofNerve_mk₂ ψ a.right))))
    ((hδ _ _ 1).trans ((known (fun l => by fin_cases l <;> rfl)
      (fun l => by fin_cases l <;> rfl)).trans hW))
    ((hδ _ _ 0).trans ((known (fun l => by fin_cases l <;> rfl)
      (fun l => by fin_cases l <;> rfl)).trans hG))
    (idAt (ψ ≫ a.right)) EH EW (idAt (ψ ≫ b.right)) rfl rfl rfl
    ((congrArg (fun f => constSimplex f (op ⦋1⦌)) (Category.comp_id _).symm).trans
      (sComp_constSimplex _ _ _).symm)
  have r₂ := homMk_tetrahedron (solid ![0, 0, 1, 1] ![0, 1, 1, 2]) b.left i (𝟙 Y) (ψ ≫ b.right)
    i (h₀₁₂ := δ_constSimplex _ 0) (h₀₁₃ := heU) (h₀₂₃ := heW) (h₁₂₃ := δ_constSimplex _ 0)
    ((hδ _ _ 3).trans ((sideB _ (o₃ 0 1 1 (by decide)) _
      (fun l => by fin_cases l <;> rfl)).trans ((congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₂ rfl rfl rfl (hrefl ?_) (hrefl ?_) <;>
          first | exact Category.id_comp _ | exact Category.comp_id _)).trans
            (ofNerve_mk₂ b.left i))))
    ((hδ _ _ 2).trans ((known (fun l => by fin_cases l <;> rfl)
      (fun l => by fin_cases l <;> rfl)).trans hU))
    ((hδ _ _ 1).trans ((known (fun l => by fin_cases l <;> rfl)
      (fun l => by fin_cases l <;> rfl)).trans hW))
    ((hδ _ _ 0).trans ((sideI _ (o₃ 0 0 1 (by decide)) _
      (fun l => by fin_cases l <;> rfl)).trans ((congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₂ rfl rfl rfl (hrefl ?_) (hrefl ?_) <;>
          first | exact Category.id_comp _ | exact Category.comp_id _)).trans
            (ofNerve_mk₂ i (𝟙 Y)))))
    EU (idAt (ψ ≫ b.right)) EW (idAt (ψ ≫ b.right)) rfl
    ((congrArg (fun f => constSimplex f (op ⦋1⦌))
      (hcomm'.trans (congrArg (b.left ≫ ·) (Category.comp_id i).symm))).trans
      (sComp_constSimplex _ _ _).symm) rfl
    ((congrArg (fun f => constSimplex f (op ⦋1⦌)) (hcomm'.trans
      (Category.comp_id _).symm)).trans (sComp_constSimplex _ _ _).symm)
  have r₃ := homMk_tetrahedron (solid ![0, 0, 0, 1] ![0, 1, 2, 2]) b.left (𝟙 T) i a.left i
    (h₀₁₂ := heV) (h₀₁₃ := heU) (h₀₂₃ := δ_constSimplex _ 0) (h₁₂₃ := δ_constSimplex _ 0)
    ((hδ _ _ 3).trans ((known (fun l => by fin_cases l <;> rfl)
      (fun l => by fin_cases l <;> rfl)).trans hV))
    ((hδ _ _ 2).trans ((known (fun l => by fin_cases l <;> rfl)
      (fun l => by fin_cases l <;> rfl)).trans hU))
    ((hδ _ _ 1).trans ((sideA _ (o₃ 0 1 1 (by decide)) _
      (fun l => by fin_cases l <;> rfl)).trans ((congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₂ rfl rfl rfl (hrefl ?_) (hrefl ?_) <;>
          first | exact Category.id_comp _ | exact Category.comp_id _)).trans
            (ofNerve_mk₂ a.left i))))
    ((hδ _ _ 0).trans ((sideI _ (o₃ 0 1 1 (by decide)) _
      (fun l => by fin_cases l <;> rfl)).trans ((congrArg ((ofNerve C).app _) (by
        refine ComposableArrows.ext₂ rfl rfl rfl (hrefl ?_) (hrefl ?_) <;>
          first | exact Category.id_comp _ | exact Category.comp_id _)).trans
            (ofNerve_mk₂ (𝟙 T) i))))
    EU (idAt (ψ ≫ b.right)) (idAt (ψ ≫ a.right)) EV rfl
    ((congrArg (fun f => constSimplex f (op ⦋1⦌))
      (hcomm'.trans (congrArg (b.left ≫ ·) (Category.id_comp i).symm))).trans
      (sComp_constSimplex _ _ _).symm)
    (congrArg (fun f => constSimplex f (op ⦋1⦌)) hcomm) rfl
  rw [idAt_eq, idAt_eq, Category.id_comp, Category.comp_id] at r₁
  rw [idAt_eq, Category.comp_id, Category.comp_id] at r₂
  rw [idAt_eq, idAt_eq, Category.id_comp, Category.comp_id] at r₃
  exact ⟨Edge.mk eV heV' (heV.trans (congrArg (homEquiv' R T) (Category.comp_id _))),
    Edge.mk eH heH' (heH.trans (congrArg (homEquiv' B Y) (Category.comp_id _))),
    P, Q, EH, EV, rfl, rfl,
    r₁.trans (r₂.symm.trans r₃)⟩

end CoherentNerve

end
