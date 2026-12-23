import Canon.HigherFusion.Ribbon.BraidedTruncation
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.Lemmas.HigherFusion.Ribbon.SegalChains

/-!
# The comparisons of the product of a Segal object

The monoidal category of the chains of a Segal object with a trivial level of points is compared
with it: the tensor product of the two edges of a chain of two is its composite edge and the unit
is the degenerate edge, and the associator and unitors are these comparisons at chains.

## Main results

* `HigherFusion.IsSegalObject.edgeProduct`, `HigherFusion.IsSegalObject.edgeUnit`
* `HigherFusion.IsSegalObject.isAssociator`, `isLeftUnitor`, `isRightUnitor`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge

noncomputable section

namespace HigherFusion

section Transport

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Two composites of identities with one morphism out of a product agree. -/
theorem tensor_move {a b c a₀ b₀ c₀ a₁ b₁ c₁ a' b' c' : C} (f : a' ⊗ b' ⟶ c') (g : a₁ ⊗ b₁ ⟶ c₁)
    {pa : a₁ = a'} {pb : b₁ = b'} {pc : c₁ = c'}
    (h : (eqToHom pa ⊗ₘ eqToHom pb) ≫ f = g ≫ eqToHom pc) {ha : a = a₀} {hb : b = b₀}
    {ea : a₀ = a₁} {eb : b₀ = b₁} {ec : c₁ = c₀} {hc : c₀ = c} (ka : a = a') (kb : b = b')
    (kc : c' = c) :
    (eqToHom ha ⊗ₘ eqToHom hb) ≫ ((eqToHom ea ⊗ₘ eqToHom eb) ≫ g ≫ eqToHom ec) ≫ eqToHom hc =
      (eqToHom ka ⊗ₘ eqToHom kb) ≫ f ≫ eqToHom kc := by
  subst ha hb ea eb ec hc pa pb pc
  simp_all

/-- An expression of the left unitor with its identities collected. -/
theorem left_unit_move {w a d c : C} (z : 𝟙_ C ⟶ d) (s : d ⊗ a ⟶ c) (hw : w = a) (hc : c = w) :
    (𝟙 _ ⊗ₘ eqToHom hw) ≫ ((z ⊗ₘ 𝟙 a) ≫ s) ≫ eqToHom hc =
      (z ⊗ₘ eqToHom hw) ≫ s ≫ eqToHom hc := by
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

/-- An expression of the right unitor with its identities collected. -/
theorem right_unit_move {w a d c : C} (z : 𝟙_ C ⟶ d) (s : a ⊗ d ⟶ c) (hw : w = a) (hc : c = w) :
    (eqToHom hw ⊗ₘ 𝟙 _) ≫ ((𝟙 a ⊗ₘ z) ≫ s) ≫ eqToHom hc =
      (eqToHom hw ⊗ₘ z) ≫ s ≫ eqToHom hc := by
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id]

/-- An expression of the right unitor moved along equalities of the objects. -/
theorem rightUnitor_of_eq {w a d c d' : C} (hw : w = a) (hd : d = d') (hc : c = w)
    (z : 𝟙_ C ⟶ d') (s : a ⊗ d' ⟶ c) (h : (ρ_ w).hom = (eqToHom hw ⊗ₘ z) ≫ s ≫ eqToHom hc) :
    (ρ_ w).hom = (𝟙 w ⊗ₘ (z ≫ eqToHom hd.symm)) ≫
      (eqToHom hw ⊗ₘ eqToHom hd) ≫ s ≫ eqToHom hc := by
  subst hw hd
  simpa using h

/-- An expression of the left unitor moved along equalities of the objects. -/
theorem leftUnitor_of_eq_edge {w a d c d' : C} (hw : w = a) (hd : d = d') (hc : c = w)
    (z : 𝟙_ C ⟶ d') (s : d' ⊗ a ⟶ c) (h : (λ_ w).hom = (z ⊗ₘ eqToHom hw) ≫ s ≫ eqToHom hc) :
    (λ_ w).hom = ((z ≫ eqToHom hd.symm) ⊗ₘ 𝟙 w) ≫
      (eqToHom hd ⊗ₘ eqToHom hw) ≫ s ≫ eqToHom hc := by
  subst hw hd
  simpa using h

end Transport

/-- The left unitor of a chain diagram with its identities named. -/
theorem ChainDiagram.leftIso_hom_eq {P : ChainDiagram.{u, u}} (x : P.Underlying)
    (hw : x = (P.pr (𝟙 ⦋1⦌)).obj x) :
    (ChainDiagram.leftIso x).hom = ChainDiagram.tensorMap (𝟙 _) (eqToHom hw) ≫
      (ChainDiagram.leftAt (P := P) (SimplexCategory.σ (1 : Fin 2)) (SimplexCategory.δ (0 : Fin 2))
        ChainDiagram.edges_degenerate.1 ChainDiagram.edges_degenerate.2.1
        ChainDiagram.edges_degenerate.2.2.1 x).hom ≫ eqToHom hw.symm := by
  have e₁ : P.idIso.inv.app x = eqToHom hw :=
    eqToHom_app (congrArg Cat.Hom.toFunctor (P.diagram.map_id (op ⦋1⦌))).symm x
  have e₂ : P.idIso.hom.app x = eqToHom hw.symm :=
    eqToHom_app (congrArg Cat.Hom.toFunctor (P.diagram.map_id (op ⦋1⦌))) x
  rw [← e₁, ← e₂]
  rfl

/-- The right unitor of a chain diagram with its identities named. -/
theorem ChainDiagram.rightIso_hom_eq {P : ChainDiagram.{u, u}} (x : P.Underlying)
    (hw : x = (P.pr (𝟙 ⦋1⦌)).obj x) :
    (ChainDiagram.rightIso x).hom = ChainDiagram.tensorMap (eqToHom hw) (𝟙 _) ≫
      (ChainDiagram.rightAt (P := P) (SimplexCategory.σ (0 : Fin 2)) (SimplexCategory.δ (1 : Fin 2))
        ChainDiagram.edges_degenerate.2.2.2.1 ChainDiagram.edges_degenerate.2.2.2.2.1
        ChainDiagram.edges_degenerate.2.2.2.2.2 x).hom ≫ eqToHom hw.symm := by
  have e₁ : P.idIso.inv.app x = eqToHom hw :=
    eqToHom_app (congrArg Cat.Hom.toFunctor (P.diagram.map_id (op ⦋1⦌))).symm x
  have e₂ : P.idIso.hom.app x = eqToHom hw.symm :=
    eqToHom_app (congrArg Cat.Hom.toFunctor (P.diagram.map_id (op ⦋1⦌))) x
  rw [← e₁, ← e₂]
  rfl

variable {X : SimplicialObject (NUpleSimplicialSpace.{u} (0 + 1))} (hX : IsSegalObject X)

namespace IsSegalObject

/-- The monoidal category of the edges. -/
@[implicit_reducible]
def monoidal : MonoidalCategory (hoCat (X.obj (op ⦋1⦌))) :=
  hX.chains.monoidalCategory

/-- The functor of an edge in the diagram of chains is that of the reversed edge. -/
theorem pr_eq {m : ℕ} (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋m⦌) {f' : (⦋1⦌ : SimplexCategory) ⟶ ⦋m⦌}
    (h : SimplexCategory.rev.map f = f') : chainOperator X f' = hX.chains.pr f := by
  subst h
  rfl

/-- The comparison of the tensor product with the composite edge. -/
def edgeProduct : letI := hX.monoidal; EdgeProduct X :=
  letI := hX.monoidal
  tensorNatIsoOfEq (hX.pr_eq (SimplexCategory.δ (0 : Fin 3)) (SimplexCategory.rev_map_δ _))
    (hX.pr_eq (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.rev_map_δ _))
    (hX.pr_eq (SimplexCategory.δ (1 : Fin 3)) (SimplexCategory.rev_map_δ _))
    (NatIso.ofComponents (fun W => ChainDiagram.compIso (P := hX.chains) (𝟙 ⦋2⦌)
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) W)
      fun {_ _} f => ChainDiagram.compIso_naturality (P := hX.chains) (𝟙 ⦋2⦌)
        (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) f)

/-- The comparison of the tensor product at a triangle is the composition of the chains at it. -/
theorem edgeProduct_at {m : ℕ} (φ : (⦋2⦌ : SimplexCategory) ⟶ ⦋m⦌)
    {p q r : (⦋1⦌ : SimplexCategory) ⟶ ⦋m⦌} (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p)
    (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    (W : hX.chains.Level ⦋m⦌) {t : hoCat (X.obj (op ⦋2⦌))}
    (ht : t = (hX.chains.levelFunctor φ).obj W) {a b c : hoCat (X.obj (op ⦋1⦌))}
    {ha : a = (hoCat.map (X.δ 2)).obj t} {hb : b = (hoCat.map (X.δ 0)).obj t}
    {hc : (hoCat.map (X.δ 1)).obj t = c} (ka : a = (hX.chains.pr p).obj W)
    (kb : b = (hX.chains.pr q).obj W) (kc : (hX.chains.pr r).obj W = c) :
    letI := hX.monoidal
    (hX.edgeProduct.at t ha hb hc).hom = (eqToHom ka ⊗ₘ eqToHom kb) ≫
      (ChainDiagram.compIso (P := hX.chains) φ hp hq hr W).hom ≫ eqToHom kc := by
  let := hX.monoidal
  subst ht
  have h := ChainDiagram.compIso_levelFunctor (P := hX.chains) (𝟙 ⦋2⦌) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id (SimplexCategory.δ (1 : Fin 3))) φ φ
    (Category.id_comp φ) hp hq hr hp hq hr W
  rw [ChainDiagram.cmp_hom_app, ChainDiagram.cmp_hom_app, ChainDiagram.cmp_hom_app] at h
  exact tensor_move (C := hoCat (X.obj (op ⦋1⦌))) _ _ h (ha := ha) (hb := hb) (hc := hc)
    (ea := Functor.congr_obj (hX.pr_eq (SimplexCategory.δ (0 : Fin 3))
      (SimplexCategory.rev_map_δ _)) _)
    (eb := Functor.congr_obj (hX.pr_eq (SimplexCategory.δ (2 : Fin 3))
      (SimplexCategory.rev_map_δ _)) _)
    (ec := (Functor.congr_obj (hX.pr_eq (SimplexCategory.δ (1 : Fin 3))
      (SimplexCategory.rev_map_δ _)) _).symm) ka kb kc

/-- The comparison of the unit with the degenerate edges. -/
def edgeUnit : letI := hX.monoidal; EdgeUnit X :=
  letI := hX.monoidal
  NatIso.ofComponents (fun W => ChainDiagram.baseIso (P := hX.chains) (𝟙 ⦋0⦌)
      (Category.comp_id _) W) (fun {_ _} f => (Category.id_comp _).trans
        (ChainDiagram.baseIso_naturality (P := hX.chains) (𝟙 ⦋0⦌) (Category.comp_id _) f).symm) ≪≫
    eqToIso (hX.pr_eq (SimplexCategory.σ (0 : Fin 1)) (SimplexCategory.rev_map_σ _)).symm

/-- The comparison of the unit at a vertex is the degenerate edge there. -/
theorem edgeUnit_app {m : ℕ} (i : (⦋0⦌ : SimplexCategory) ⟶ ⦋m⦌)
    {c : (⦋1⦌ : SimplexCategory) ⟶ ⦋m⦌} (hc : SimplexCategory.σ (0 : Fin 1) ≫ i = c)
    (W : hX.chains.Level ⦋m⦌) {t : hoCat (X.obj (op ⦋0⦌))}
    (ht : t = (hX.chains.levelFunctor i).obj W)
    (k : (hX.chains.pr c).obj W = (hoCat.map (X.σ (0 : Fin 1))).obj t) :
    letI := hX.monoidal
    hX.edgeUnit.hom.app t =
      (ChainDiagram.baseIso (P := hX.chains) i hc W).hom ≫ eqToHom k := by
  let := hX.monoidal
  subst ht
  have h := ChainDiagram.baseIso_levelFunctor (P := hX.chains) (𝟙 ⦋0⦌) (Category.comp_id _) i i hc
    (Category.id_comp i) hc W
  rw [ChainDiagram.cmp_hom_app] at h
  refine (congrArg (_ ≫ ·) (eqToHom_app (hX.pr_eq (SimplexCategory.σ (0 : Fin 1))
    (SimplexCategory.rev_map_σ _)).symm ((hX.chains.levelFunctor i).obj W))).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ eqToHom k) h)
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (eqToHom_trans _ _))).symm

/-- **The associator is the comparison at chains of three.** -/
theorem isAssociator : letI := hX.monoidal; hX.edgeProduct.IsAssociator := by
  let := hX.monoidal
  intro t
  have h := ChainDiagram.assocIso_eq (P := hX.chains) (𝟙 ⦋3⦌) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) (Category.comp_id _) (Category.comp_id _) (Category.comp_id _)
    (Category.comp_id _) rfl rfl rfl ChainDiagram.edges_three.2.2.1 rfl rfl
    ChainDiagram.edges_three.2.1 ChainDiagram.edges_three.1 rfl
    ChainDiagram.edges_three.2.2.2.1 ChainDiagram.edges_three.2.2.2.2.1
    ChainDiagram.edges_three.2.2.2.2.2 t
  have key : ∀ (i : Fin 4), (hoCat.map (X.δ i)).obj t =
      (hX.chains.levelFunctor (SimplexCategory.δ i.rev)).obj t := fun i => by
    change (chainOperator X (SimplexCategory.δ i)).obj t =
      (chainOperator X (SimplexCategory.rev.map (SimplexCategory.δ i.rev))).obj t
    rw [SimplexCategory.rev_map_δ, Fin.rev_rev]
  have edge : ∀ (i : Fin 4) (j : Fin 3) (f : (⦋1⦌ : SimplexCategory) ⟶ ⦋3⦌),
      SimplexCategory.rev.map f = SimplexCategory.δ j ≫ SimplexCategory.δ i →
      (hoCat.map (X.δ j)).obj ((hoCat.map (X.δ i)).obj t) = (hX.chains.pr f).obj t :=
    fun i j f hf => by
      rw [← hX.pr_eq f hf, chainOperator_comp]
      rfl
  have a₀ := edge 3 2 ChainDiagram.e₀ (by decide)
  have a₁ := edge 3 0 ChainDiagram.e₁ (by decide)
  have a₂ := edge 1 0 ChainDiagram.e₂ (by decide)
  have a₀₁ := edge 3 1 ChainDiagram.e₀₁ (by decide)
  have a₁₂ := edge 2 0 ChainDiagram.e₁₂ (by decide)
  have a₀₁₂ := edge 2 1 ChainDiagram.e₀₁₂ (by decide)
  dsimp only
  erw [hX.edgeProduct_at (SimplexCategory.δ (3 : Fin 4)) ChainDiagram.edges_three.2.2.1 rfl rfl t
      (key 0) a₁ a₂ a₁₂.symm,
    hX.edgeProduct_at (SimplexCategory.δ (1 : Fin 4)) ChainDiagram.edges_three.2.2.2.1
      ChainDiagram.edges_three.2.2.2.2.1 ChainDiagram.edges_three.2.2.2.2.2 t
      (key 2) a₀ a₁₂ a₀₁₂.symm,
    hX.edgeProduct_at (SimplexCategory.δ (0 : Fin 4)) rfl rfl rfl t (key 3) a₀ a₁ a₀₁.symm,
    hX.edgeProduct_at (SimplexCategory.δ (2 : Fin 4)) ChainDiagram.edges_three.2.1
      ChainDiagram.edges_three.1 rfl t (key 1) a₀₁ a₂ a₀₁₂.symm]
  exact assoc_of_eq a₀ a₁ a₂ a₀₁ a₁₂ a₀₁₂ _ _ _ _ h

/-- **The left unitor is the comparison at a degenerate triangle.** -/
theorem isLeftUnitor :
    letI := hX.monoidal; hX.edgeProduct.IsLeftUnitor hX.edgeUnit := by
  let := hX.monoidal
  intro w
  have hi : (hoCat.map (X.δ (1 : Fin 2))).obj w =
      (hX.chains.levelFunctor (SimplexCategory.δ (0 : Fin 2))).obj w := by
    change (chainOperator X (SimplexCategory.δ (1 : Fin 2))).obj w =
      (chainOperator X (SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)))).obj w
    rw [SimplexCategory.rev_map_δ]
    rfl
  have ht : (hoCat.map (X.σ (0 : Fin 2))).obj w =
      (hX.chains.levelFunctor (SimplexCategory.σ (1 : Fin 2))).obj w := by
    change (chainOperator X (SimplexCategory.σ (0 : Fin 2))).obj w =
      (chainOperator X (SimplexCategory.rev.map (SimplexCategory.σ (1 : Fin 2)))).obj w
    rw [SimplexCategory.rev_map_σ]
    rfl
  have hd : (hoCat.map (X.σ (0 : Fin 1))).obj ((hoCat.map (X.δ (1 : Fin 2))).obj w) =
      (hX.chains.pr (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2))).obj w := by
    rw [← hX.pr_eq (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2))
      (f' := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2)) (by decide),
      chainOperator_comp]
    rfl
  have hw : w = (hX.chains.pr (𝟙 ⦋1⦌)).obj w := by
    rw [← hX.pr_eq (𝟙 ⦋1⦌) (f' := 𝟙 ⦋1⦌) (SimplexCategory.rev.map_id _), chainOperator, op_id,
      X.map_id, hoCat.map_id]
    rfl
  erw [hX.edgeProduct_at (SimplexCategory.σ (1 : Fin 2)) ChainDiagram.edges_degenerate.1
      ChainDiagram.edges_degenerate.2.1 ChainDiagram.edges_degenerate.2.2.1 w ht hd hw hw.symm,
    hX.edgeUnit_app (SimplexCategory.δ (0 : Fin 2)) rfl w hi hd.symm]
  refine leftUnitor_of_eq_edge hw hd hw.symm _ _ ?_
  exact (ChainDiagram.leftIso_hom_eq (P := hX.chains) w hw).trans
    (left_unit_move (C := hoCat (X.obj (op ⦋1⦌))) _ _ hw hw.symm)

/-- **The right unitor is the comparison at the other degenerate triangle.** -/
theorem isRightUnitor :
    letI := hX.monoidal; hX.edgeProduct.IsRightUnitor hX.edgeUnit := by
  let := hX.monoidal
  intro w
  have hi : (hoCat.map (X.δ (0 : Fin 2))).obj w =
      (hX.chains.levelFunctor (SimplexCategory.δ (1 : Fin 2))).obj w := by
    change (chainOperator X (SimplexCategory.δ (0 : Fin 2))).obj w =
      (chainOperator X (SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)))).obj w
    rw [SimplexCategory.rev_map_δ]
    rfl
  have ht : (hoCat.map (X.σ (1 : Fin 2))).obj w =
      (hX.chains.levelFunctor (SimplexCategory.σ (0 : Fin 2))).obj w := by
    change (chainOperator X (SimplexCategory.σ (1 : Fin 2))).obj w =
      (chainOperator X (SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 2)))).obj w
    rw [SimplexCategory.rev_map_σ]
    rfl
  have hd : (hoCat.map (X.σ (0 : Fin 1))).obj ((hoCat.map (X.δ (0 : Fin 2))).obj w) =
      (hX.chains.pr (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2))).obj w := by
    rw [← hX.pr_eq (SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2))
      (f' := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2)) (by decide),
      chainOperator_comp]
    rfl
  have hw : w = (hX.chains.pr (𝟙 ⦋1⦌)).obj w := by
    rw [← hX.pr_eq (𝟙 ⦋1⦌) (f' := 𝟙 ⦋1⦌) (SimplexCategory.rev.map_id _), chainOperator, op_id,
      X.map_id, hoCat.map_id]
    rfl
  erw [hX.edgeProduct_at (SimplexCategory.σ (0 : Fin 2)) ChainDiagram.edges_degenerate.2.2.2.1
      ChainDiagram.edges_degenerate.2.2.2.2.1 ChainDiagram.edges_degenerate.2.2.2.2.2 w ht hw hd
      hw.symm,
    hX.edgeUnit_app (SimplexCategory.δ (1 : Fin 2)) rfl w hi hd.symm]
  refine rightUnitor_of_eq hw hd hw.symm _ _ ?_
  exact (ChainDiagram.rightIso_hom_eq (P := hX.chains) w hw).trans
    (right_unit_move (C := hoCat (X.obj (op ⦋1⦌))) _ _ hw hw.symm)

end IsSegalObject

end HigherFusion

end
