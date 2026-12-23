import Canon.HigherCat.VertexFibre
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.SegalAssoc
import Canon.Lemmas.HigherCat.SegalComposition

/-!
# Fibres of the vertices: functoriality and the Segal equivalences

The maps of fibres compose. In an (n+1)-fold Segal space the fibres are n-fold Segal spaces, a
simplex with `m + 2` vertices is determined up to homotopy by its first edge and its face
opposite to the first vertex, and the fibre over one object is levelwise weakly contractible.

## Main statements

* `HigherCat.NUpleSimplicialSpace.vertexFibreMap_id`, `vertexFibreMap_comp`.
* `HigherCat.IsNFoldSegal.vertexFibre`.
* `HigherCat.IsNFoldSegal.isWeakEquivalence_lift_vertexFibreMap`: the Segal equivalence.
* `HigherCat.IsNFoldSegal.isWeakEquivalence_toPoint_vertexFibre`: one vertex.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

variable {n : ℕ}

namespace NUpleSimplicialSpace

variable (X : NUpleSimplicialSpace.{u} (n + 1))

/-- The vertices of the image of a simplex under a monotone map of vertices. -/
theorem vertices_comp_lift {l m : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) :
    X.vertices m ≫ nestedPower.lift l (fun i => nestedPower.proj m (φ.toOrderHom i)) =
      X.curry.map φ.op ≫ X.vertices l :=
  nestedPower.hom_ext l fun i => by
    simp only [vertices, Category.assoc, nestedPower.lift_proj, ← Functor.map_comp, ← op_comp,
      SimplexCategory.const_comp]

/-- Selecting among given objects by a monotone map of vertices. -/
theorem vertexPoint_comp_lift {l m : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) {a : Fin (m + 1) → X.Obj}
    {b : Fin (l + 1) → X.Obj} (h : ∀ i, b i = a (φ.toOrderHom i)) :
    X.vertexPoint a ≫ nestedPower.lift l (fun i => nestedPower.proj m (φ.toOrderHom i)) =
      𝟙 _ ≫ X.vertexPoint b :=
  nestedPower.hom_ext l fun i => by
    simp only [vertexPoint, Category.assoc, nestedPower.lift_proj, Category.id_comp, h]

/-- The identity of the vertices gives the identity of the fibre. -/
theorem vertexFibreMap_id {m : ℕ} (a : Fin (m + 1) → X.Obj) (h : ∀ i, a i = a i) :
    X.vertexFibreMap (𝟙 ⦋m⦌) h = 𝟙 (X.vertexFibre a) := by
  ext k : 2
  refine (hoPullback.hom_ext ?_ ?_ ?_ : _)
  · simp only [vertexFibreMap, hoPullbackFunctor.map]
    erw [hoPullback.map_fst, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · simp only [vertexFibreMap, hoPullbackFunctor.map]
    erw [hoPullback.map_snd]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · simp only [vertexFibreMap, hoPullbackFunctor.map]
    erw [hoPullback.map_path]
    have e : nestedPower.lift m (fun i => nestedPower.proj (Z := X.curry _⦋0⦌) m
        ((𝟙 ⦋m⦌ : ⦋m⦌ ⟶ ⦋m⦌).toOrderHom i)) = 𝟙 _ :=
      nestedPower.hom_ext m fun i => by
        rw [nestedPower.lift_proj, Category.id_comp]
        rfl
    rw [e]
    erw [NatTrans.id_app, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Maps of vertices act functorially on the fibres. -/
theorem vertexFibreMap_comp {k l m : ℕ} (φ : ⦋l⦌ ⟶ ⦋m⦌) (ψ : ⦋k⦌ ⟶ ⦋l⦌)
    {a : Fin (m + 1) → X.Obj} {b : Fin (l + 1) → X.Obj} {c : Fin (k + 1) → X.Obj}
    (h : ∀ i, b i = a (φ.toOrderHom i)) (h' : ∀ i, c i = b (ψ.toOrderHom i)) :
    X.vertexFibreMap φ h ≫ X.vertexFibreMap ψ h' =
      X.vertexFibreMap (ψ ≫ φ) fun i => (h' i).trans (h (ψ.toOrderHom i)) := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans ?_
  apply hoPullbackFunctor.map_congr
  · rw [← Functor.map_comp, ← op_comp]
  · exact Category.comp_id _
  · refine nestedPower.hom_ext k fun i => ?_
    simp only [Category.assoc, nestedPower.lift_proj]
    rfl

end NUpleSimplicialSpace

open NUpleSimplicialSpace

variable {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The powers of the level of objects of a fold Segal space are fold Segal spaces. -/
theorem IsNFoldSegal.nestedPower (hX : IsNFoldSegal X) :
    ∀ m : ℕ, IsNFoldSegal (HigherCat.nestedPower m (X.curry _⦋0⦌))
  | 0 => hX.curry_obj ⦋0⦌
  | m + 1 => isNFoldSegal_tensor (hX.curry_obj ⦋0⦌) (IsNFoldSegal.nestedPower hX m)

/-- The simplices with given vertices of a fold Segal space form a fold Segal space. -/
theorem IsNFoldSegal.vertexFibre (hX : IsNFoldSegal X) {m : ℕ} (a : Fin (m + 1) → X.Obj) :
    IsNFoldSegal (X.vertexFibre a) :=
  isNFoldSegal_hoPullbackFunctor _ _ (hX.curry_obj ⦋m⦌) (hX.nestedPower m)
    (isNFoldSegal_of_forall_isTerminal _ fun _ => ⟨SSet.stdSimplex.isTerminalObj₀⟩)

/-- The levels of the powers of the level of objects are Kan complexes. -/
theorem IsNFoldSegal.kanComplex_nestedPower (hX : IsNFoldSegal X)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    ∀ m : ℕ, SSet.KanComplex ((HigherCat.nestedPower m (X.curry _⦋0⦌)).obj k)
  | 0 => hX.1.kanComplex_obj 0 _
  | m + 1 => by
    have h₀ : SSet.KanComplex ((X.curry _⦋0⦌).obj k) := hX.1.kanComplex_obj 0 _
    have h₁ := IsNFoldSegal.kanComplex_nestedPower hX k m
    exact kanComplex_tensor ((X.curry _⦋0⦌).obj k)
      ((HigherCat.nestedPower m (X.curry _⦋0⦌)).obj k)

/-- The simplicial space `j ↦ X_{j, k}` of an (n+1)-fold Segal space is a Segal space. -/
theorem IsNFoldSegal.isSegalSpace_curry_comp_evaluation (hX : IsNFoldSegal X)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsSegalSpace (X.curry ⋙ (evaluation _ _).obj k) := by
  have e : sliceFunctor 0 ((consFunctor n).obj (⦋0⦌, k.unop)) =
      Prod.sectL SimplexCategory k.unop ⋙ consFunctor n := by
    refine Functor.pi_ext _ _ fun i => ?_
    refine Fin.cases rfl (fun i => ?_) i
    show (if i.succ = 0 then 𝟭 SimplexCategory
        else (Functor.const SimplexCategory).obj (k.unop i)) = _
    rw [if_neg (Fin.succ_ne_zero i)]
    rfl
  have h := hX.1 0 ((consFunctor n).obj (⦋0⦌, k.unop))
  unfold NUpleSimplicialSpace.slice at h
  rw [e] at h
  exact h

/-- The inclusion of the first edge. -/
theorem subinterval_one_left (m : ℕ) :
    SimplexCategory.subinterval (n := 1 + (m + 1)) 0 1 (by omega) ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : 1 + (m + 1) = m + 2)) =
      SimplexCategory.mkOfSucc (n := m + 2) 0 := by
  ext i
  fin_cases i <;> simp [SimplexCategory.subinterval, SimplexCategory.mkOfSucc,
    SimplexCategory.eqToHom_toOrderHom]

/-- The inclusion of the face opposite to the first vertex. -/
theorem subinterval_one_right (m : ℕ) :
    SimplexCategory.subinterval (n := 1 + (m + 1)) 1 (m + 1) le_rfl ≫
        eqToHom (congrArg SimplexCategory.mk (by omega : 1 + (m + 1) = m + 2)) =
      SimplexCategory.δ (n := m + 1) 0 := by
  ext i
  simp [SimplexCategory.subinterval, SimplexCategory.δ, SimplexCategory.eqToHom_toOrderHom,
    Fin.succAbove]
  rfl

/-- The Segal equivalence on fibres: in an (n+1)-fold Segal space a simplex with vertices
`a 0, …, a (m + 2)` is determined up to homotopy, at every level, by its edge from `a 0` to `a 1`
and its face opposite to `a 0`. -/
theorem IsNFoldSegal.isWeakEquivalence_lift_vertexFibreMap (hX : IsNFoldSegal X) {m : ℕ}
    {a : Fin (m + 3) → X.Obj} {b : Fin 2 → X.Obj} {c : Fin (m + 2) → X.Obj}
    (hb : ∀ i, b i = a ((SimplexCategory.mkOfSucc (n := m + 2) 0).toOrderHom i))
    (hc : ∀ i, c i = a ((SimplexCategory.δ (n := m + 1) 0).toOrderHom i))
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (lift ((X.vertexFibreMap (SimplexCategory.mkOfSucc (n := m + 2) 0) hb).app k)
      ((X.vertexFibreMap (SimplexCategory.δ (n := m + 1) 0) hc).app k)) := by
  let S := X.curry ⋙ (evaluation _ _).obj k
  have kS : ∀ j, SSet.KanComplex (S _⦋j⦌) := (hX.isSegalSpace_curry_comp_evaluation k).1
  have := kS (m + 2)
  have := kS 1
  have := kS (m + 1)
  have : SSet.KanComplex ((X.curry _⦋m + 2⦌).obj k) := kS (m + 2)
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj k) := kS 1
  have : SSet.KanComplex ((X.curry _⦋m + 1⦌).obj k) := kS (m + 1)
  have h₀ : SSet.KanComplex ((X.curry _⦋0⦌).obj k) := kS 0
  have := hX.kanComplex_nestedPower k m
  have key : ∀ {p : ℕ} (f : ⦋1⦌ ⟶ ⦋p⦌) (g : ⦋m + 1⦌ ⟶ ⦋p⦌),
      IsHomotopyPullback (S.map f.op) (S.map g.op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op) →
      ∀ {p' : ℕ} (hp : p = p') (f' : ⦋1⦌ ⟶ ⦋p'⦌) (g' : ⦋m + 1⦌ ⟶ ⦋p'⦌),
        f ≫ eqToHom (congrArg SimplexCategory.mk hp) = f' →
        g ≫ eqToHom (congrArg SimplexCategory.mk hp) = g' →
        IsHomotopyPullback (S.map f'.op) (S.map g'.op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op) := by
    intro p f g h p' hp f' g' hf hg
    subst hp
    simp only [eqToHom_refl, Category.comp_id] at hf hg
    subst hf hg
    exact h
  have sq := key _ _ ((hX.isSegalSpace_curry_comp_evaluation k).2 1 (m + 1))
    (by omega : 1 + (m + 1) = m + 2) _ _ (subinterval_one_left m) (subinterval_one_right m)
  have hw := sq.isWeakEquivalence_lift
  have ev₁ : S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op =
      (X.vertices 1).app k ≫ snd ((X.curry _⦋0⦌).obj k) ((X.curry _⦋0⦌).obj k) := by
    have e := congrArg (fun t => t.app k) (nestedPower.lift_proj 1
      (fun i => X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op) 1)
    exact e.symm.trans (congrArg (fun t => (X.vertices 1).app k ≫ t) (Category.comp_id _))
  have ev₂ : S.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op =
      (X.vertices (m + 1)).app k ≫
        fst ((X.curry _⦋0⦌).obj k) ((HigherCat.nestedPower m (X.curry _⦋0⦌)).obj k) :=
    (congrArg (fun t => t.app k) (nestedPower.lift_proj (m + 1)
      (fun i => X.curry.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ i).op) 0)).symm
  have general : ∀ (f : S _⦋1⦌ ⟶ S _⦋0⦌) (g : S _⦋m + 1⦌ ⟶ S _⦋0⦌),
      S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op = f →
      S.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op = g →
      ∃ w : S.map (SimplexCategory.mkOfSucc (n := m + 2) 0).op ≫ f =
          S.map (SimplexCategory.δ (n := m + 1) 0).op ≫ g,
        IsWeakEquivalence (hoPullback.lift w) := by
    intro f g hf hg
    subst hf hg
    exact ⟨sq.w, hw⟩
  obtain ⟨w, hw'⟩ := general _ _ ev₁ ev₂
  have c₁ : (nestedPower.lift 1 fun i => nestedPower.proj (Z := X.curry _⦋0⦌) (m + 2)
        ((SimplexCategory.mkOfSucc (n := m + 2) 0).toOrderHom i)) =
      lift (fst (X.curry _⦋0⦌) (HigherCat.nestedPower (m + 1) (X.curry _⦋0⦌)))
        (snd (X.curry _⦋0⦌) (HigherCat.nestedPower (m + 1) (X.curry _⦋0⦌)) ≫
          fst (X.curry _⦋0⦌) (HigherCat.nestedPower m (X.curry _⦋0⦌))) := by
    apply nestedPower.hom_ext 1
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [nestedPower.lift_proj]
      exact (lift_fst _ _).symm
    · rw [nestedPower.lift_proj]
      refine Eq.trans ?_ (congrArg (fun t => lift _ _ ≫ t) (Category.comp_id _)).symm
      exact (lift_snd _ _).symm
  have c₂ : (nestedPower.lift (m + 1) fun i => nestedPower.proj (Z := X.curry _⦋0⦌) (m + 2)
        ((SimplexCategory.δ (n := m + 1) 0).toOrderHom i)) =
      snd (X.curry _⦋0⦌) (HigherCat.nestedPower (m + 1) (X.curry _⦋0⦌)) :=
    nestedPower.hom_ext (m + 1) fun i => by
      rw [nestedPower.lift_proj]
      rfl
  have v₁ := X.vertices_comp_lift (SimplexCategory.mkOfSucc (n := m + 2) 0)
  have v₂ := X.vertices_comp_lift (SimplexCategory.δ (n := m + 1) 0)
  have p₁ := X.vertexPoint_comp_lift (SimplexCategory.mkOfSucc (n := m + 2) 0) hb
  have p₂ := X.vertexPoint_comp_lift (SimplexCategory.δ (n := m + 1) 0) hc
  rw [c₁] at v₁ p₁
  rw [c₂] at v₂ p₂
  have hfin := isWeakEquivalence_lift_hoPullback_map_of_hoPullback_lift
    (A := (X.curry _⦋0⦌).obj k) (M := (X.curry _⦋0⦌).obj k)
    (C := (HigherCat.nestedPower m (X.curry _⦋0⦌)).obj k)
    (e₁ := (X.vertices 1).app k) (e₂ := (X.vertices (m + 1)).app k)
    (d₁ := (X.curry.map (SimplexCategory.mkOfSucc (n := m + 2) 0).op).app k)
    (d₂ := (X.curry.map (SimplexCategory.δ (n := m + 1) 0).op).app k)
    (v := (X.vertices (m + 2)).app k) (w := w) hw' (congrArg (fun t => t.app k) v₁)
    (congrArg (fun t => t.app k) v₂) (congrArg (fun t => t.app k) p₁)
    (congrArg (fun t => t.app k) p₂)
  have f₁ : X.vertexFibreMap (SimplexCategory.mkOfSucc (n := m + 2) 0) hb =
      hoPullbackFunctor.map _ (𝟙 _) _ v₁ p₁ := hoPullbackFunctor.map_congr _ _ rfl rfl c₁
  have f₂ : X.vertexFibreMap (SimplexCategory.δ (n := m + 1) 0) hc =
      hoPullbackFunctor.map _ (𝟙 _) _ v₂ p₂ := hoPullbackFunctor.map_congr _ _ rfl rfl c₂
  rw [f₁, f₂]
  exact hfin

/-- The fibre over one object is levelwise weakly contractible. -/
theorem isWeakEquivalence_toPoint_vertexFibre (hX : IsNFoldSegal X) (a : Fin 1 → X.Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toPoint (X.vertexFibre a)).app k) := by
  have h₀ : SSet.KanComplex ((X.curry _⦋0⦌).obj k) := hX.1.kanComplex_obj 0 _
  have e : (X.vertices 0).app k = 𝟙 ((X.curry _⦋0⦌).obj k) := by
    show (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app k = _
    rw [SimplexCategory.const_eq_id, op_id, CategoryTheory.Functor.map_id]
    rfl
  have e' : (toPoint (X.vertexFibre a)).app k =
      hoPullback.snd ((X.vertices 0).app k) ((X.vertexPoint a).app k) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have : IsIso ((X.vertices 0).app k) := by
    rw [e]
    exact IsIso.id _
  rw [e']
  exact isWeakEquivalence_hoPullback_snd_of_isIso _ _

end HigherCat
