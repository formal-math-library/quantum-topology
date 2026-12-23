/-
Comparisons of double loops with labelled objects whose degrees and labels add up.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.CompositeAt
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopCategory.LabelledLoops
import Canon.Lemmas.HigherFusion.GappedBoundary.GridBraiding
import Canon.Lemmas.FurtherNotions.LoopUnits.Interchange

/-!
# Double loops read additively in labelled objects

Where the double loops at an object are read in the labelled objects of a bicharacter so that the
degrees of objects and the labels of morphisms add up under composition, the labelled objects are
the category of double loops as a monoidal category, whatever the bicharacter is. If they add up
along the object as well, those of the trivial bicharacter are it as a braided category.

* `FurtherNotions.CircleModels.AddsUp`, `FurtherNotions.CircleModels.Vanishes`: the conditions.
* `FurtherNotions.CircleModels.endComparisons`: the comparisons for any bicharacter.
* `FurtherNotions.CircleModels.loopComparisons`: the comparisons for the trivial one.
* `FurtherNotions.CircleModels.bicharacter_eq_label_exchange`: the bicharacter is the label of an
  interchange.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace
  HigherFusion

noncomputable section

namespace FurtherNotions.CircleModels

variable {A B : Type u} [AddCommGroup A] [AddCommGroup B] {b : A →+ A →+ B}

section Sums

variable {D : Type w} [Category.{v} D]

/-- The degrees and the labels of two functors to labelled objects add up to those of a third. -/
structure AddsUp (P Q R : D ⥤ Labelled b) : Prop where
  deg : ∀ T, (P.obj T).deg + (Q.obj T).deg = (R.obj T).deg
  label : ∀ {T T'} (u : T ⟶ T'),
    Labelled.label (P.map u) + Labelled.label (Q.map u) = Labelled.label (R.map u)

/-- The degrees and the labels of a functor to labelled objects vanish. -/
structure Vanishes (R : D ⥤ Labelled b) : Prop where
  deg : ∀ T, (R.obj T).deg = 0
  label : ∀ {T T'} (u : T ⟶ T'), Labelled.label (R.map u) = 0

/-- The comparison of the tensor product of two functors with their sum. -/
def AddsUp.iso {P Q R : D ⥤ Labelled b} (h : AddsUp P Q R) :
    P.prod' Q ⋙ tensor (Labelled b) ≅ R :=
  NatIso.ofComponents (fun T => Labelled.isoMk 0 (h.deg T)) fun u => Labelled.hom_ext <| by
    simp [h.label u]

/-- The comparison of the tensor product of two functors with their sum has no label. -/
theorem AddsUp.label_iso {P Q R : D ⥤ Labelled b} (h : AddsUp P Q R) (T : D) :
    Labelled.label (h.iso.hom.app T) = 0 :=
  rfl

/-- Functors that add up do so after any functor into their source. -/
theorem AddsUp.comp {P Q R : D ⥤ Labelled b} (h : AddsUp P Q R) {D' : Type*} [Category D']
    (H : D' ⥤ D) : AddsUp (H ⋙ P) (H ⋙ Q) (H ⋙ R) :=
  ⟨fun _ => h.deg _, fun _ => h.label _⟩

/-- A functor that vanishes does so after any functor into its source. -/
theorem Vanishes.comp {R : D ⥤ Labelled b} (h : Vanishes R) {D' : Type*} [Category D']
    (H : D' ⥤ D) : Vanishes (H ⋙ R) :=
  ⟨fun _ => h.deg _, fun _ => h.label _⟩

/-- The comparison of the unit with a functor that vanishes. -/
def Vanishes.iso {R : D ⥤ Labelled b} (h : Vanishes R) :
    (Functor.const D).obj (𝟙_ (Labelled b)) ≅ R :=
  NatIso.ofComponents (fun T => Labelled.isoMk 0 (h.deg T).symm) fun u => Labelled.hom_ext <| by
    simp [h.label u]

/-- The comparison of the unit with a functor that vanishes has no label. -/
theorem Vanishes.label_iso {R : D ⥤ Labelled b} (h : Vanishes R) (T : D) :
    Labelled.label (h.iso.hom.app T) = 0 :=
  rfl

end Sums

variable {n : ℕ}

section Endomorphisms

variable {Y : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj}
  (G : hoCat (Y.homSpace y y) ⥤ Labelled b)

/-- The comparison of an edge of a subchain with the same edge of the chain has no label. -/
theorem label_edgeCompIso {a a' : SimplexCategory} (φ : a' ⟶ a) {f : ⦋1⦌ ⟶ a'} {g : ⦋1⦌ ⟶ a}
    (h : f ≫ φ = g) (T : hoCat (endChainSpace Y y a)) :
    Labelled.label (edgeCompIso Y y G φ h T).hom = 0 := by
  simp [edgeCompIso]

/-- A comparison through zero compares every composite through zero. -/
theorem label_compositeIsoAt {τ : (edgeFunctor Y y G (SimplexCategory.δ (0 : Fin 3))).prod'
      (edgeFunctor Y y G (SimplexCategory.δ (2 : Fin 3))) ⋙ tensor (Labelled b) ≅
        edgeFunctor Y y G (SimplexCategory.δ (1 : Fin 3))}
    (hτ : ∀ T, Labelled.label (τ.hom.app T) = 0) {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a)
    {p q r : ⦋1⦌ ⟶ a} (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    (T : hoCat (endChainSpace Y y a)) :
    Labelled.label (compositeIsoAt Y y G τ φ hp hq hr T).hom = 0 := by
  simp [compositeIsoAt, label_edgeCompIso, hτ]

/-- An endomorphism is composed with an identity before it through the comparison of the unit. -/
theorem label_tensorIso_unit_right (C : EndComparisons Y y (Labelled b))
    (T : hoCat (endChainSpace Y y ⦋1⦌)) :
    Labelled.label (C.tensorIso.hom.app
        ((hoCat.map (endChainsMap y (SimplexCategory.σ (0 : Fin 2)))).obj T)) =
      -Labelled.label (C.unitIso.hom.app
        ((hoCat.map (endChainsMap y (SimplexCategory.δ (1 : Fin 2)))).obj T)) :=
  eq_neg_of_add_eq_zero_right (Labelled.rightUnitor_labels (C.rightUnitor_eq T)
    (label_edgeCompIso _ _ _ T) (by simp [compositeIsoAt, label_edgeCompIso]))

/-- An endomorphism is composed with an identity after it through the comparison of the unit. -/
theorem label_tensorIso_unit_left (C : EndComparisons Y y (Labelled b))
    (T : hoCat (endChainSpace Y y ⦋1⦌)) :
    Labelled.label (C.tensorIso.hom.app
        ((hoCat.map (endChainsMap y (SimplexCategory.σ (1 : Fin 2)))).obj T)) =
      -Labelled.label (C.unitIso.hom.app
        ((hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 2)))).obj T)) :=
  eq_neg_of_add_eq_zero_right (Labelled.leftUnitor_labels (C.leftUnitor_eq T)
    (label_edgeCompIso _ _ _ T) (by simp [compositeIsoAt, label_edgeCompIso]))

/-- Where there is one chain of length zero, comparisons compose an endomorphism with an identity
alike on both sides. -/
theorem exists_label_tensorIso_eq [Subsingleton (hoCat (endChainSpace Y y ⦋0⦌))]
    (C : EndComparisons Y y (Labelled b)) : ∃ w : B, ∀ (i : Fin 2) (T),
      Labelled.label (C.tensorIso.hom.app
        ((hoCat.map (endChainsMap y (SimplexCategory.σ i))).obj T)) = w := by
  let S₀ : hoCat (endChainSpace Y y ⦋0⦌) := hoCat.mk (idChain _ _ _)
  refine ⟨-Labelled.label (C.unitIso.hom.app S₀), Fin.forall_fin_two.2 ⟨fun T => ?_, fun T => ?_⟩⟩
  · rw [label_tensorIso_unit_right, Subsingleton.elim ((hoCat.map _).obj T) S₀]
  · rw [label_tensorIso_unit_left, Subsingleton.elim ((hoCat.map _).obj T) S₀]

variable {G}

/-- The labelled objects are the endomorphisms of `y` under composition. -/
def endComparisons (hG : G.IsEquivalence)
    (h : AddsUp (edgeFunctor Y y G (SimplexCategory.δ (0 : Fin 3)))
      (edgeFunctor Y y G (SimplexCategory.δ (2 : Fin 3)))
      (edgeFunctor Y y G (SimplexCategory.δ (1 : Fin 3))))
    (h' : Vanishes (edgeFunctor Y y G (SimplexCategory.σ (0 : Fin 1)))) :
    EndComparisons Y y (Labelled b) where
  realize := G
  isEquivalence := hG
  tensorIso := h.iso
  unitIso := h'.iso
  associator_eq T := Labelled.associator_ext (label_compositeIsoAt G h.label_iso _ _ _ _ T)
    (label_compositeIsoAt G h.label_iso _ _ _ _ T)
    (label_compositeIsoAt G h.label_iso _ _ _ _ T)
    (label_compositeIsoAt G h.label_iso _ _ _ _ T) rfl
  leftUnitor_eq T := Labelled.leftUnitor_ext (h'.label_iso _) (label_edgeCompIso G _ _ T)
    (label_compositeIsoAt G h.label_iso _ _ _ _ T)
  rightUnitor_eq T := Labelled.rightUnitor_ext (h'.label_iso _) (label_edgeCompIso G _ _ T)
    (label_compositeIsoAt G h.label_iso _ _ _ _ T)

end Endomorphisms

section Loops

variable {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
  (G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ Labelled b)

/-- The comparison of a cell of a subgrid with the same cell of the grid has no label. -/
theorem label_cellCompIso {a a' b₀ b₁ : SimplexCategory} (φ : a' ⟶ a)
    (ψ : b₁ ⟶ b₀) {f : ⦋1⦌ ⟶ a'} {g : ⦋1⦌ ⟶ b₁} {f' : ⦋1⦌ ⟶ a} {g' : ⦋1⦌ ⟶ b₀}
    (hf : f ≫ φ = f') (hg : g ≫ ψ = g') (T : hoCat (gridSpace X x a b₀)) :
    Labelled.label (cellCompIso X x G φ ψ hf hg T).hom = 0 := by
  simp [cellCompIso]

/-- The label of an isomorphism between two without labels. -/
theorem label_trans_trans {P Q R S : Labelled b} (e : P ≅ Q) (f : Q ≅ R) (g : R ≅ S)
    (he : Labelled.label e.hom = 0) (hg : Labelled.label g.hom = 0) :
    Labelled.label (e ≪≫ f ≪≫ g).hom = Labelled.label f.hom := by
  simp [he, hg]

/-- A tensor product of inverses of isomorphisms without labels has none. -/
theorem label_symm_tensorIso_symm {P Q R S : Labelled b} (e : P ≅ Q) (f : R ≅ S)
    (he : Labelled.label e.hom = 0) (hf : Labelled.label f.hom = 0) :
    Labelled.label (e.symm ⊗ᵢ f.symm).hom = 0 := by
  simp [he, hf]

/-- The comparison of the rows of a grid at an edge is that of a column. -/
theorem label_rowIso (C : EndComparisons (X.homSpace x x) (X.idHom x) (Labelled b))
    (q : ⦋1⦌ ⟶ ⦋2⦌) (T : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)) :
    Labelled.label (C.rowIso q T).hom =
      Labelled.label (C.tensorIso.app ((hoCat.map (gridColumn X x q)).obj T)).hom :=
  label_trans_trans _ _ _ (label_symm_tensorIso_symm _ _ (label_cellCompIso C.realize _ _ _ _ T)
    (label_cellCompIso C.realize _ _ _ _ T)) (label_cellCompIso C.realize _ _ _ _ T)

/-- The label of an exchange of rows. -/
theorem label_exchange (C : EndComparisons (X.homSpace x x) (X.idHom x) (Labelled b))
    (q : ⦋1⦌ ⟶ ⦋2⦌) {T T' : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)}
    (ρ : (gridRow 0).obj T ≅ (gridRow 2).obj T') (σ : (gridRow 2).obj T ≅ (gridRow 0).obj T')
    (θ : (gridRow 1).obj T ≅ (gridRow 1).obj T') :
    Labelled.label (C.exchange q ρ σ θ).hom =
      Labelled.label (C.tensorIso.app ((hoCat.map (gridColumn X x q)).obj T)).hom -
        Labelled.label (C.tensorIso.app ((hoCat.map (gridColumn X x q)).obj T')).hom +
          (Labelled.label ((C.rowValue q).map θ.hom) - Labelled.label ((C.rowValue q).map σ.hom) -
            Labelled.label ((C.rowValue q).map ρ.hom)) := by
  rw [← label_rowIso, ← label_rowIso]
  have h {R S : hoCat (gridSpace X x ⦋2⦌ ⦋1⦌)} (e : R ≅ S) :
      Labelled.label ((C.rowValue q).map e.inv) = -Labelled.label ((C.rowValue q).map e.hom) :=
    Labelled.label_inv ((C.rowValue q).mapIso e)
  simp [EndComparisons.exchange, h]
  abel

/-- The exchange with an object of degree zero has no label. -/
theorem label_unitExchange {P : Labelled b} (h : P.deg = 0) (Q : Labelled b) :
    Labelled.label (unitExchange (Labelled.isoMk 0 h : P ≅ 𝟙_ (Labelled b)) Q).hom = 0 := by
  simp [unitExchange]

/-- An exchange of rows with units is the braiding when the exchanges with the units have no
label. -/
theorem exchange_eq_braiding [BraidedCategory (Labelled b)] (C : LoopComparisons X x (Labelled b))
    {T T' : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)}
    (ρ : (gridRow 0).obj T ≅ (gridRow 2).obj T') (σ : (gridRow 2).obj T ≅ (gridRow 0).obj T')
    (θ : (gridRow 1).obj T ≅ (gridRow 1).obj T')
    (hu : ((C.rowValue (SimplexCategory.δ 2)).obj ((gridRow 0).obj T)).deg = 0)
    (hv : ((C.rowValue (SimplexCategory.δ 0)).obj ((gridRow 2).obj T)).deg = 0)
    (h₂ : Labelled.label (C.exchange (SimplexCategory.δ 2) ρ σ θ).hom = 0)
    (h₀ : Labelled.label (C.exchange (SimplexCategory.δ 0) ρ σ θ).hom = 0) :
    C.exchange (SimplexCategory.δ 1) ρ σ θ = β_ _ _ :=
  C.exchange_eq_braiding ρ σ θ (Labelled.isoMk 0 hu) (Labelled.isoMk 0 hv)
    (Iso.ext (Labelled.hom_ext (h₂.trans (label_unitExchange hu _).symm)))
    (Iso.ext (Labelled.hom_ext (by simp [h₀, label_unitExchange hv])))

/-- The bicharacter of a category of double loops is the label of their interchange. -/
theorem bicharacter_eq_label_exchange (C : LoopComparisons X x (Labelled b))
    {T T' : hoCat (gridSpace X x ⦋2⦌ ⦋2⦌)}
    (ρ : (gridRow 0).obj T ≅ (gridRow 2).obj T') (σ : (gridRow 2).obj T ≅ (gridRow 0).obj T')
    (θ : (gridRow 1).obj T ≅ (gridRow 1).obj T')
    (hu : ((C.rowValue (SimplexCategory.δ 2)).obj ((gridRow 0).obj T)).deg = 0)
    (hv : ((C.rowValue (SimplexCategory.δ 0)).obj ((gridRow 2).obj T)).deg = 0)
    (h₂ : Labelled.label (C.exchange (SimplexCategory.δ 2) ρ σ θ).hom = 0)
    (h₀ : Labelled.label (C.exchange (SimplexCategory.δ 0) ρ σ θ).hom = 0) :
    b ((C.rowValue (SimplexCategory.δ 1)).obj ((gridRow 0).obj T)).deg
        ((C.rowValue (SimplexCategory.δ 1)).obj ((gridRow 2).obj T)).deg =
      Labelled.label (C.exchange (SimplexCategory.δ 1) ρ σ θ).hom := by
  rw [exchange_eq_braiding C ρ σ θ hu hv h₂ h₀, Labelled.label_braiding]

/-- A comparison along the object compares every composite through its value there. -/
theorem label_horizontalIsoAt (η : (cellFunctor X x G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
      (cellFunctor X x G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor (Labelled b) ≅
        cellFunctor X x G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))
    {a a' : SimplexCategory} (φ : ⦋2⦌ ⟶ a) (g : ⦋1⦌ ⟶ a') {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (T : hoCat (gridSpace X x a a')) :
    Labelled.label (horizontalIsoAt X x G η φ g hp hq hr T).hom =
      Labelled.label (η.hom.app ((hoCat.map (gridMap X x φ g)).obj T)) := by
  simp [horizontalIsoAt, label_cellCompIso]

/-- A comparison along the object through zero compares every composite through zero. -/
theorem label_horizontalIsoAt_eq_zero
    {η : (cellFunctor X x G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
      (cellFunctor X x G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor (Labelled b) ≅
        cellFunctor X x G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)}
    (hη : ∀ T, Labelled.label (η.hom.app T) = 0)
    {a a' : SimplexCategory} (φ : ⦋2⦌ ⟶ a) (g : ⦋1⦌ ⟶ a') {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (T : hoCat (gridSpace X x a a')) :
    Labelled.label (horizontalIsoAt X x G η φ g hp hq hr T).hom = 0 :=
  (label_horizontalIsoAt G η φ g hp hq hr T).trans (hη _)

variable {G}

/-- The labelled objects of the trivial bicharacter are the double loops at `x`. -/
def loopComparisons (hb : b = 0) (hG : G.IsEquivalence)
    (h : AddsUp (edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.δ (0 : Fin 3)))
      (edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.δ (2 : Fin 3)))
      (edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.δ (1 : Fin 3))))
    (h' : Vanishes (edgeFunctor (X.homSpace x x) (X.idHom x) G (SimplexCategory.σ (0 : Fin 1))))
    (k : AddsUp (cellFunctor X x G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌))
      (cellFunctor X x G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌))
      (cellFunctor X x G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌)))
    (k' : Vanishes (cellFunctor X x G (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌))) :
    GridComparisons X x (Labelled b) :=
  LoopUnits.ofInterchange (endComparisons hG h h') k.iso k'.iso
    (horizontalLeftUnitor_eq := fun T => Labelled.leftUnitor_ext (k'.label_iso _)
      (label_cellCompIso G _ _ _ _ T) (label_horizontalIsoAt_eq_zero G k.label_iso _ _ _ _ _ T))
    (horizontalRightUnitor_eq := fun T => Labelled.rightUnitor_ext (k'.label_iso _)
      (label_cellCompIso G _ _ _ _ T) (label_horizontalIsoAt_eq_zero G k.label_iso _ _ _ _ _ T))
    (horizontalAssociator_eq := fun T => Labelled.associator_ext
      (label_horizontalIsoAt_eq_zero G k.label_iso _ _ _ _ _ T)
      (label_horizontalIsoAt_eq_zero G k.label_iso _ _ _ _ _ T)
      (label_horizontalIsoAt_eq_zero G k.label_iso _ _ _ _ _ T)
      (label_horizontalIsoAt_eq_zero G k.label_iso _ _ _ _ _ T) rfl)
    (interchange_eq := fun T => Labelled.interchange_ext
      (label_horizontalIsoAt_eq_zero G k.label_iso _ _ _ _ _ T)
      (label_horizontalIsoAt_eq_zero G k.label_iso _ _ _ _ _ T) (h.label_iso _) (h.label_iso _)
      (h.label_iso _) (label_horizontalIsoAt_eq_zero G k.label_iso _ _ _ _ _ T) rfl rfl (by
        subst hb
        simp))

end Loops

end FurtherNotions.CircleModels
