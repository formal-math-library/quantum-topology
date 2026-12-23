/-
Actions of monads commute with the maps of modules.
-/
import Canon.Lemmas.InfinityCat.Monadicity.ModuleAction
import Canon.Lemmas.InfinityCat.Monadicity.PairComparison
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Maps of modules commute with the actions

For an edge `φ : m ⟶ m'` of modules over a monad `T` the square formed by the actions, the
underlying edge of `φ` and its image under `T` commutes in the homotopy category.

## Main results

* `InfinityCat.Monadicity.exists_action_square`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

variable {C : SSet.{u}}

/-- A single entry is the product over its interval. -/
theorem segProd_of_eq_one {M : Type*} [Monoid M] {n : ℕ} (hn : n = 1) (x : Fin n → M) {a : ℕ}
    (ha : a = 0) : MonoidNerve.segProd x a n = x ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos hn.symm⟩ := by
  subst hn ha
  exact MonoidNerve.segProd_succ x 0 Nat.one_pos

/-- A face of the action that ends at `[1]`, under a simplex that ends at `[0]`: the marked entry
of the simplex restricts to the value of the endofunctor on that of the face. -/
theorem map_markedEntry_of_len {k l : SimplexCategory} (ψ : l ⟶ k)
    (s : RelativeNerveSimplex (evaluationDiagram C) k)
    (h₀ : (s.chain.obj (ψ.toOrderHom (Fin.last l.len))).len = 1)
    (hφ : (SmallDeltaOp.vertexMap (s.chain.map (homOfLE (Fin.le_last
      (ψ.toOrderHom (Fin.last l.len))))) (Fin.last _) : ℕ) = 0) :
    C.map ψ.op (markedEntry (k := op k) s) =
      ((s.family l ψ).1 ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos h₀.symm⟩).eval (s.family l ψ).2 := by
  have h := congrArg Prod.snd (s.compat k l ψ (𝟙 k))
  refine Eq.trans h.symm ?_
  have e : ψ ≫ 𝟙 k = ψ := Category.comp_id ψ
  have key : ∀ (θ : l ⟶ k), θ = ψ →
      ∀ (le : θ.toOrderHom (Fin.last l.len) ≤ Fin.last k.len),
      ((endofunctorMarkedMap C (SmallDeltaOp.vertexMap (s.chain.map (homOfLE le)))).app (op l)
        (s.family l θ)).2 =
      ((s.family l ψ).1 ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos h₀.symm⟩).eval (s.family l ψ).2 := by
    rintro θ rfl le
    exact congrArg (EndofunctorSimplex.eval · (s.family l θ).2)
      (segProd_of_eq_one h₀ (s.family l θ).1 hφ)
  exact key _ e _

/-- The only entry of a degenerate simplex over `[1]` is that of its vertex. -/
theorem family_map_const {k : SimplexCategory} (s : RelativeNerveSimplex (compositionDiagram C) ⦋0⦌)
    (h : (s.chain.obj 0).len = 1) :
    s.family k (SimplexCategory.const k ⦋0⦌ 0) ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos h.symm⟩ =
      EndofunctorSimplex.restrict (SimplexCategory.const k ⦋0⦌ 0).op
        (s.family ⦋0⦌ (𝟙 _) ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos h.symm⟩) := by
  have h' := s.compat ⦋0⦌ k (SimplexCategory.const k ⦋0⦌ 0) (𝟙 _)
  refine Eq.trans ?_ (congrFun h' _)
  refine Eq.symm ?_
  have e : SimplexCategory.const k ⦋0⦌ 0 ≫ 𝟙 _ = SimplexCategory.const k ⦋0⦌ 0 := Category.comp_id _
  refine (congrFun ((congrArg (fun g => ((compositionDiagram C).map g).app (op k) _)
    (s.chain.map_id 0)).trans (congrFun (congrArg DFunLike.coe (congrArg ConcreteCategory.hom
      (congrArg (fun φ : (compositionDiagram C).obj (s.chain.obj 0) ⟶ _ => φ.app (op k))
        ((compositionDiagram C).map_id (s.chain.obj 0))))) _)) _).trans ?_
  have key : ∀ (θ θ' : k ⟶ ⦋0⦌), θ = θ' → ∀ (i : Fin (s.chain.obj (θ.toOrderHom (Fin.last k.len))).len)
      (i' : Fin (s.chain.obj (θ'.toOrderHom (Fin.last k.len))).len), (i : ℕ) = i' →
      s.family k θ i = s.family k θ' i' := by
    rintro θ _ rfl i i' hi
    rw [Fin.ext hi]
  exact key _ _ e _ _ rfl

/-- A simplex of endofunctors restricted along the only operator acts as the map of its vertex. -/
theorem eval_restrict_const {k : SimplexCategory} (U : EndofunctorSimplex C (op ⦋0⦌))
    (x : C.obj (op k)) :
    (EndofunctorSimplex.restrict (SimplexCategory.const k ⦋0⦌ 0).op U).eval x =
      ((homVertexEquiv C C).symm U).app (op k) x := by
  refine congrArg (fun q => U.app q x) ?_
  exact Quiver.Hom.unop_inj (Subsingleton.elim _ _)

/-- The endofunctor of a monad is the entry of its value at `[1]`. -/
theorem monadEndofunctor_eq (T : (monads C) _⦋0⦌) (A : NDelta.{u} 1 ⟶ compositionTotal C)
    (hA : A = (homVertexEquiv _ _).symm T.1)
    (h : ((show RelativeNerveSimplex (compositionDiagram C) ⦋0⦌ from
      A.app _ (NDelta.corolla 1)).chain.obj 0).len = 1) :
    monadEndofunctor C T = (homVertexEquiv C C).symm
      ((show RelativeNerveSimplex (compositionDiagram C) ⦋0⦌ from
        A.app _ (NDelta.corolla 1)).family ⦋0⦌ (𝟙 _)
          ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos h.symm⟩) := by
  let val : ∀ t : RelativeNerveSimplex (compositionDiagram C) ⦋0⦌,
      (t.chain.obj (Fin.last 0)).len = 1 → (C ⟶ C) := fun t ht =>
    (homVertexEquiv C C).symm
      (t.family ⦋0⦌ (𝟙 _) (Fin.mk 0 (Nat.lt_of_lt_of_eq Nat.zero_lt_one ht.symm)))
  have key : ∀ t t', t = t' → ∀ ht ht', val t ht = val t' ht' := by
    rintro t t' rfl _ _
    rfl
  have hv : ((algebraForget (compositionMonoidal C)).app _ T).1 = A.app _ (NDelta.corolla 1) := by
    rw [hA]
    exact (congrArg _ ((homVertexEquiv _ _).apply_symm_apply T.1).symm).trans
      (evalVertex_homVertexEquiv _ (NDelta.corolla 1))
  exact key _ _ hv (len_eq_one_of_mem ((algebraForget (compositionMonoidal C)).app _ T) _) h

/-- The marked entry of a face is the component there. -/
theorem markedEntry_map {k l : SimplexCategory} (ψ : l ⟶ k)
    (s : RelativeNerveSimplex (evaluationDiagram C) k) :
    markedEntry (k := op l) ((evaluationTotal C).map ψ.op s) = (s.family l ψ).2 := by
  have key : ∀ θ : l ⟶ k, θ = ψ → (s.family l θ).2 = (s.family l ψ).2 := by
    rintro θ rfl
    rfl
  exact key _ (Category.id_comp ψ)

/-- The marked entry commutes with an operator after which no entry acts. -/
theorem map_markedEntry_of_full {k l : SimplexCategory} (ψ : l ⟶ k)
    (s : RelativeNerveSimplex (evaluationDiagram C) k)
    (hφ : (SmallDeltaOp.vertexMap (s.chain.map (homOfLE (Fin.le_last
      (ψ.toOrderHom (Fin.last l.len))))) (Fin.last _) : ℕ) =
        (s.chain.obj (ψ.toOrderHom (Fin.last l.len))).len) :
    C.map ψ.op (markedEntry (k := op k) s) = (s.family l ψ).2 := by
  refine Eq.trans (congrArg Prod.snd (s.compat k l ψ (𝟙 k))).symm ?_
  have key : ∀ (θ : l ⟶ k), θ = ψ →
      ∀ (le : θ.toOrderHom (Fin.last l.len) ≤ Fin.last k.len),
      ((endofunctorMarkedMap C (SmallDeltaOp.vertexMap (s.chain.map (homOfLE le)))).app (op l)
        (s.family l θ)).2 = (s.family l ψ).2 := by
    rintro θ rfl le
    change (MonoidNerve.segProd (s.family l θ).1 _ _).eval _ = _
    rw [hφ]
    exact congrArg (EndofunctorSimplex.eval · (s.family l θ).2)
      (MonoidNerve.segProd_self (M := EndofunctorSimplex C (op l)) _ _)
  exact key _ (Category.comp_id ψ) _

section Total

variable {K : SSet.{u}} {h : K ⟶ evaluationTotal C} {f : K ⟶ NDelta.{u} 1}
  {A : NDelta.{u} 1 ⟶ compositionTotal C}

/-- The chain of a value of a map into the action over `N(Δᵒᵖ)`. -/
theorem chain_app_down (hh : h ≫ evaluationAction C = f ≫ A)
    (hA : A ≫ compositionMonoidal C = 𝟙 _) {k : SimplexCategory} (z : K.obj (op k)) :
    (show RelativeNerveSimplex (evaluationDiagram C) k from h.app (op k) z).chain ⋙ AsSmall.down =
      f.app (op k) z := by
  have e : h ≫ (Export.relativeNerve.proj (evaluationDiagram C) ≫ SmallDeltaOp.toNDelta) = f := by
    rw [← evaluationAction_comp, ← Category.assoc, hh, Category.assoc, hA, Category.comp_id]
  exact congrArg (fun φ : K ⟶ NDelta.{u} 1 => φ.app (op k) z) e

/-- The marked entries of a map into the action commute with operators after which no entry
acts. -/
theorem map_markedEntry_app_of_full (hh : h ≫ evaluationAction C = f ≫ A)
    (hA : A ≫ compositionMonoidal C = 𝟙 _) {k l : SimplexCategory} (z : K.obj (op k)) (ψ : l ⟶ k)
    (hφ : ∀ c : ComposableArrows (DeltaN.{u} 1)ᵒᵖ k.len, c = f.app (op k) z →
      ((((ComposableArrows.map' c (ψ.toOrderHom (Fin.last l.len) : ℕ) k.len
        (Fin.le_last (ψ.toOrderHom (Fin.last l.len))) le_rfl)).unop 0).toOrderHom
          (Fin.last _) : ℕ) =
        ((c.obj (ψ.toOrderHom (Fin.last l.len))).unop.shape 0).len) :
    C.map ψ.op (markedEntry (h.app (op k) z)) = markedEntry (h.app (op l) (K.map ψ.op z)) := by
  refine (map_markedEntry_of_full ψ _ ?_).trans ((markedEntry_map ψ _).symm.trans
    (congrArg markedEntry (NatTrans.naturality_apply h ψ.op z).symm))
  exact hφ _ (chain_app_down hh hA z)

/-- A face of a map into the action that lies over `[1]`, under a simplex that ends at `[0]`. -/
theorem map_markedEntry_app_of_first (hh : h ≫ evaluationAction C = f ≫ A)
    (hA : A ≫ compositionMonoidal C = 𝟙 _) {k l : SimplexCategory} (z : K.obj (op k))
    (ψ : l ⟶ k)
    (hf : f.app (op l) (K.map ψ.op z) =
      (NDelta.{u} 1).map (SimplexCategory.const l ⦋0⦌ 0).op (NDelta.corolla 1))
    (hφ : (((ComposableArrows.map' (show ComposableArrows (DeltaN.{u} 1)ᵒᵖ k.len from
      f.app (op k) z) (ψ.toOrderHom (Fin.last l.len) : ℕ) k.len
        (Fin.le_last (ψ.toOrderHom (Fin.last l.len))) le_rfl)).unop 0).toOrderHom (Fin.last _) = 0)
    (hc : ((show RelativeNerveSimplex (compositionDiagram C) ⦋0⦌ from
      A.app _ (NDelta.corolla 1)).chain.obj 0).len = 1) :
    C.map ψ.op (markedEntry (h.app (op k) z)) =
      ((homVertexEquiv C C).symm ((show RelativeNerveSimplex (compositionDiagram C) ⦋0⦌ from
        A.app _ (NDelta.corolla 1)).family ⦋0⦌ (𝟙 _)
          ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos hc.symm⟩)).app (op l)
        (markedEntry (h.app (op l) (K.map ψ.op z))) := by
  let s : RelativeNerveSimplex (evaluationDiagram C) k := h.app (op k) z
  let a₀ : RelativeNerveSimplex (compositionDiagram C) ⦋0⦌ := A.app _ (NDelta.corolla 1)
  have hchain : s.chain ⋙ AsSmall.down = f.app (op k) z := chain_app_down hh hA z
  have hφ' : ∀ c : ComposableArrows (DeltaN.{u} 1)ᵒᵖ k.len, c = f.app (op k) z →
      ((((ComposableArrows.map' c (ψ.toOrderHom (Fin.last l.len) : ℕ) k.len
        (Fin.le_last (ψ.toOrderHom (Fin.last l.len))) le_rfl)).unop 0).toOrderHom
          (Fin.last _) : ℕ) = 0 := by
    rintro _ rfl
    exact congrArg Fin.val hφ
  have himg : (compositionTotal C).map ψ.op ((evaluationAction C).app (op k) s) =
      (compositionTotal C).map (SimplexCategory.const l ⦋0⦌ 0).op a₀ := by
    refine (congrArg ((compositionTotal C).map ψ.op)
      (congrArg (fun φ : K ⟶ compositionTotal C => φ.app (op k) z) hh)).trans ?_
    refine (NatTrans.naturality_apply (f ≫ A) ψ.op z).symm.trans ?_
    exact (congrArg (A.app (op l)) hf).trans (NatTrans.naturality_apply A _ _)
  have key : ∀ t t' : RelativeNerveSimplex (compositionDiagram C) l, t = t' →
      ∀ (i : Fin (t.chain.obj ((𝟙 l : l ⟶ l).toOrderHom (Fin.last l.len))).len)
        (i' : Fin (t'.chain.obj ((𝟙 l : l ⟶ l).toOrderHom (Fin.last l.len))).len),
        (i : ℕ) = i' → t.family l (𝟙 l) i = t'.family l (𝟙 l) i' := by
    rintro t _ rfl i i' hi
    rw [Fin.ext hi]
  have hlen : (s.chain.obj (ψ.toOrderHom (Fin.last l.len))).len = 1 :=
    (congrArg (fun t : RelativeNerveSimplex (compositionDiagram C) l =>
      (t.chain.obj (Fin.last l.len)).len) himg).trans hc
  have hU : (s.family l ψ).1 ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos hlen.symm⟩ =
      a₀.family l (SimplexCategory.const l ⦋0⦌ 0) ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos hc.symm⟩ := by
    have h₁ := key _ _ himg ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos hlen.symm⟩
      ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos hc.symm⟩ rfl
    have e₁ : ∀ θ : l ⟶ k, θ = ψ →
        ∀ (i : Fin (s.chain.obj (θ.toOrderHom (Fin.last l.len))).len)
          (i' : Fin (s.chain.obj (ψ.toOrderHom (Fin.last l.len))).len), (i : ℕ) = i' →
        (s.family l θ).1 i = (s.family l ψ).1 i' := by
      rintro θ rfl i i' hi
      rw [Fin.ext hi]
    have e₂ : ∀ θ : l ⟶ ⦋0⦌, θ = SimplexCategory.const l ⦋0⦌ 0 →
        ∀ (i : Fin (a₀.chain.obj (θ.toOrderHom (Fin.last l.len))).len)
          (i' : Fin (a₀.chain.obj ((SimplexCategory.const l ⦋0⦌ 0).toOrderHom
            (Fin.last l.len))).len), (i : ℕ) = i' →
        a₀.family l θ i = a₀.family l (SimplexCategory.const l ⦋0⦌ 0) i' := by
      rintro θ rfl i i' hi
      rw [Fin.ext hi]
    exact ((e₁ _ (Category.id_comp ψ) _ _ rfl).symm.trans h₁).trans
      (e₂ _ (Subsingleton.elim _ _) _ _ rfl)
  refine (map_markedEntry_of_len ψ s hlen ?_).trans ?_
  · exact hφ' _ hchain
  rw [hU, family_map_const a₀ hc, eval_restrict_const]
  refine congrArg _ ?_
  exact (markedEntry_map ψ s).symm.trans
    (congrArg markedEntry (NatTrans.naturality_apply h ψ.op z).symm)

end Total

section Modules

variable {T : (monads C) _⦋0⦌}

/-- The marked entry of a module over `[1]`. -/
def moduleInnerObject (T : (monads C) _⦋0⦌) (m : (monadModules C T) _⦋0⦌) : C _⦋0⦌ :=
  markedEntry (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m.1.1).app _
    (NDelta.corolla 1))

/-- The marked entry of a module at the map `[0] → [1]` onto the last vertex. -/
def moduleLastSimplex (T : (monads C) _⦋0⦌) (m : (monadModules C T) _⦋0⦌) : C _⦋1⦌ :=
  markedEntry (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m.1.1).app _
    (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge)

/-- An edge of modules as a family of values over `N(Δᵒᵖ)`. -/
def moduleEdgeMap {m m' : (monadModules C T) _⦋0⦌} (φ : Edge m m') :
    NDelta.{u} 1 ⊗ Δ[1] ⟶ evaluationTotal C :=
  uncurry (SSet.yonedaEquiv.symm φ.edge.1.1)

/-- Its endofunctors are the algebra of the monad. -/
theorem moduleEdgeMap_action {m m' : (monadModules C T) _⦋0⦌} (φ : Edge m m') :
    moduleEdgeMap φ ≫ evaluationAction C =
      fst _ _ ≫ (homVertexEquiv (NDelta.{u} 1) (compositionTotal C)).symm T.1 := by
  refine MonoidalClosed.curry_injective ?_
  rw [curry_fst_eq_const, Equiv.apply_symm_apply, moduleEdgeMap,
    ← MonoidalClosed.uncurry_natural_right, MonoidalClosed.curry_uncurry]
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  let ι := (fibre (leftModulesToAlgebras (compositionMonoidal C) (evaluationAction C)) T).ι
  have e : ι ≫ leftModulesToAlgebras (compositionMonoidal C) (evaluationAction C) =
      SSet.const T := fibre_ι_comp _ _
  exact (congrArg (fun ψ : monadModules C T ⟶ monads C => (ψ.app _ φ.edge).1) e).trans rfl

/-- The algebra of a monad is a section. -/
theorem homVertexEquiv_symm_comp (T : (monads C) _⦋0⦌) :
    (homVertexEquiv (NDelta.{u} 1) (compositionTotal C)).symm T.1 ≫ compositionMonoidal C =
      𝟙 _ :=
  ((vertex_mem_fullSubcomplex_iff _).1 T.2.2).1

/-- The value of an edge of modules at an end is that of the module there. -/
theorem moduleEdgeMap_end {m m' : (monadModules C T) _⦋0⦌} (φ : Edge m m') :
    ι₀ ≫ moduleEdgeMap φ = (homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m.1.1 ∧
      ι₁ ≫ moduleEdgeMap φ = (homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m'.1.1 := by
  let g := SSet.yonedaEquiv.symm φ.edge.1.1
  have h₀ : g.app _ (stdSimplex.obj₀Equiv.symm 0) = m.1.1 :=
    (yonedaEquiv_symm_app_zero _).trans (congrArg (fun x => x.1.1) φ.src_eq)
  have h₁ : g.app _ (stdSimplex.obj₀Equiv.symm 1) = m'.1.1 :=
    (yonedaEquiv_symm_app_one _).trans (congrArg (fun x => x.1.1) φ.tgt_eq)
  have key : ∀ v, (homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm (g.app _ v) =
      lift (𝟙 _) (SSet.const v) ≫ moduleEdgeMap φ := fun v => by
    have h := homVertexEquiv_symm_curry_app (moduleEdgeMap φ) v
    rw [moduleEdgeMap, MonoidalClosed.curry_uncurry] at h
    exact h
  exact ⟨(key _).symm.trans (congrArg _ h₀), (key _).symm.trans (congrArg _ h₁)⟩

/-- The value of an edge of modules over `[0]` is the underlying edge. -/
theorem moduleEdgeMap_underlying {m m' : (monadModules C T) _⦋0⦌} (φ : Edge m m') :
    markedEntry ((moduleEdgeMap φ).app (op ⦋1⦌)
        ((SSet.const (NDelta.pt fun _ => ⦋0⦌) : Δ[1] ⟶ NDelta.{u} 1).app _
          (SSet.yonedaEquiv (𝟙 _)), SSet.yonedaEquiv (𝟙 _))) =
      (monadModulesForget C T).app _ φ.edge := by
  rw [monadModulesForget_app]
  refine congrArg markedEntry ?_
  have h : moduleEdgeMap φ =
      NDelta.{u} 1 ◁ SSet.yonedaEquiv.symm φ.edge.1.1 ≫ (ihom.ev _).app _ :=
    MonoidalClosed.uncurry_eq _
  have e : lift (SSet.const (NDelta.pt fun _ => ⦋0⦌)) (𝟙 Δ[1]) ≫ moduleEdgeMap φ =
      SSet.yonedaEquiv.symm φ.edge.1.1 ≫
        evalVertex (evaluationTotal C) (NDelta.pt fun _ => ⦋0⦌) := by
    rw [h, evalVertex, comp_lift_assoc, comp_const, Category.comp_id, lift_whiskerLeft_assoc,
      Category.id_comp]
  refine (congrArg (fun ψ : Δ[1] ⟶ evaluationTotal C => ψ.app _ (SSet.yonedaEquiv (𝟙 _))) e).trans ?_
  exact congrArg ((evalVertex (evaluationTotal C) (NDelta.pt fun _ => ⦋0⦌)).app _)
    (SSet.yonedaEquiv.apply_symm_apply φ.edge.1.1)

/-- In a square of `N(Δᵒᵖ) × Δ[1]` over an edge `a` from `[1]` to `[0]` the faces of the marked
entries of the two triangles. -/
theorem marked_triangles {m m' : (monadModules C T) _⦋0⦌} (φ : Edge m m')
    (a : (NDelta.{u} 1) _⦋1⦌) (ha : (NDelta.{u} 1).δ 0 a = NDelta.pt fun _ => ⦋0⦌) :
    ∃ P Q : C _⦋2⦌, C.δ 1 P = C.δ 1 Q ∧
      P = markedEntry ((moduleEdgeMap φ).app (op ⦋2⦌)
        ((NDelta.{u} 1).σ 0 a, (Δ[1] : SSet.{u}).σ 1 (SSet.yonedaEquiv (𝟙 _)))) ∧
      C.δ 0 P = markedEntry (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm
        m'.1.1).app _ a) ∧
      C.δ 2 Q = markedEntry (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm
        m.1.1).app _ a) ∧
      C.δ 0 Q = (monadModulesForget C T).app _ φ.edge := by
  let top : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let zP : (NDelta.{u} 1 ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := ((NDelta.{u} 1).σ 0 a, (Δ[1] : SSet.{u}).σ 1 top)
  let zQ : (NDelta.{u} 1 ⊗ Δ[1] : SSet.{u}) _⦋2⦌ := ((NDelta.{u} 1).σ 1 a, (Δ[1] : SSet.{u}).σ 0 top)
  have hh := moduleEdgeMap_action φ
  have hA := homVertexEquiv_symm_comp T
  have full : ∀ (z : (NDelta.{u} 1 ⊗ Δ[1] : SSet.{u}) _⦋2⦌) (i : Fin 3),
      ((SimplexCategory.δ i).toOrderHom (Fin.last 1) = Fin.last 2) →
      C.δ i (markedEntry ((moduleEdgeMap φ).app (op ⦋2⦌) z)) =
        markedEntry ((moduleEdgeMap φ).app (op ⦋1⦌)
          ((NDelta.{u} 1 ⊗ Δ[1] : SSet.{u}).δ i z)) := fun z i hi =>
    map_markedEntry_app_of_full hh hA z (SimplexCategory.δ i) (fun c _ => by
      have key : ∀ (x : Fin 3), x = Fin.last 2 →
          ((((ComposableArrows.map' c (x : ℕ) 2 (Fin.le_last x) le_rfl)).unop 0).toOrderHom
            (Fin.last _) : ℕ) = ((c.obj x).unop.shape 0).len := by
        rintro _ rfl
        rw [show ComposableArrows.map' c 2 2 le_rfl le_rfl = 𝟙 _ from c.map_id _]
        rfl
      exact key _ hi)
  refine ⟨_, markedEntry ((moduleEdgeMap φ).app (op ⦋2⦌) zQ), ?_, rfl, ?_, ?_, ?_⟩
  · refine (full zP 1 rfl).trans (Eq.trans ?_ (full zQ 1 rfl).symm)
    refine congrArg (fun z => markedEntry ((moduleEdgeMap φ).app (op ⦋1⦌) z)) (Prod.ext ?_ ?_)
    · exact (δ_comp_σ_succ_apply (i := (0 : Fin 2)) a).trans
        (δ_comp_σ_self_apply (i := (1 : Fin 2)) a).symm
    · exact (δ_comp_σ_self_apply (i := (1 : Fin 2)) top).trans
        (δ_comp_σ_succ_apply (i := (0 : Fin 2)) top).symm
  · refine (full zP 0 rfl).trans ?_
    rw [← (moduleEdgeMap_end φ).2]
    refine congrArg (fun z => markedEntry ((moduleEdgeMap φ).app (op ⦋1⦌) z)) (Prod.ext ?_ ?_)
    · exact δ_comp_σ_self_apply (i := (0 : Fin 2)) a
    · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  · refine (map_markedEntry_app_of_full hh hA zQ (SimplexCategory.δ 2) ?_).trans ?_
    · rintro c rfl
      have hid : ComposableArrows.map' ((NDelta.{u} 1).σ 1 a) 1 2 (by decide) le_rfl = 𝟙 _ :=
        (show ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1 from a).map_id 1
      exact congrArg (fun g => ((g.unop 0).toOrderHom (Fin.last _) : ℕ)) hid
    rw [← (moduleEdgeMap_end φ).1]
    refine congrArg (fun z => markedEntry ((moduleEdgeMap φ).app (op ⦋1⦌) z)) (Prod.ext ?_ ?_)
    · exact δ_comp_σ_succ_apply (i := (1 : Fin 2)) a
    · exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  · refine (full zQ 0 rfl).trans (Eq.trans ?_ (moduleEdgeMap_underlying φ))
    refine congrArg (fun z => markedEntry ((moduleEdgeMap φ).app (op ⦋1⦌) z)) (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ (congrArg (fun v => (SSet.const v : Δ[1] ⟶ NDelta.{u} 1).app _ top) ha)
      refine ((NDelta.{u} 1).map_comp_apply _ _ a).symm.trans
        (Eq.trans ?_ ((NDelta.{u} 1).map_comp_apply _ _ a))
      exact congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => (NDelta.{u} 1).map g.op a)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))
    · exact δ_comp_σ_self_apply (i := (0 : Fin 2)) top

/-- The value of the algebra of a monad at `[1]` has one entry. -/
theorem len_homVertexEquiv_symm_corolla (T : (monads C) _⦋0⦌) :
    ((show RelativeNerveSimplex (compositionDiagram C) ⦋0⦌ from
      ((homVertexEquiv (NDelta.{u} 1) (compositionTotal C)).symm T.1).app _
        (NDelta.corolla 1)).chain.obj 0).len = 1 :=
  congrArg (fun φ : NDelta.{u} 1 ⟶ NDelta.{u} 1 =>
    (((φ.app _ (NDelta.corolla 1)).obj 0).unop.shape 0).len) (homVertexEquiv_symm_comp T)

/-- The endpoints of the edges of a module at the two maps `[0] → [1]`. -/
theorem module_edge_ends (m : (monadModules C T) _⦋0⦌) :
    (C.δ 1 (moduleActionSimplex T m) = (monadEndofunctor C T).app _ (moduleInnerObject T m) ∧
      C.δ 0 (moduleActionSimplex T m) = (monadModulesForget C T).app _ m) ∧
    C.δ 1 (moduleLastSimplex T m) = moduleInnerObject T m ∧
      C.δ 0 (moduleLastSimplex T m) = (monadModulesForget C T).app _ m := by
  let M : NDelta.{u} 1 ⟶ evaluationTotal C :=
    (homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm m.1.1
  let A := (homVertexEquiv (NDelta.{u} 1) (compositionTotal C)).symm T.1
  have hA := homVertexEquiv_symm_comp T
  have hh : M ≫ evaluationAction C = 𝟙 _ ≫ A := by
    rw [Category.id_comp]
    have h := congrArg (ι₀ ≫ ·) (moduleEdgeMap_action (Edge.id m))
    rw [reassoc_of% (moduleEdgeMap_end (Edge.id m)).1, ι₀_fst_assoc] at h
    exact h
  have hforget : markedEntry (M.app _ (NDelta.pt fun _ => ⦋0⦌)) =
      (monadModulesForget C T).app _ m := by
    rw [monadModulesForget_app]
    exact congrArg markedEntry ((evalVertex_homVertexEquiv M (NDelta.pt fun _ => ⦋0⦌)).symm.trans
      (congrArg _ ((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).apply_symm_apply m.1.1)))
  have hzero : ∀ a : (NDelta.{u} 1) _⦋1⦌, (NDelta.{u} 1).δ 0 a = NDelta.pt (fun _ => ⦋0⦌) →
      C.δ 0 (markedEntry (M.app _ a)) = (monadModulesForget C T).app _ m := fun a ha => by
    rw [← hforget, ← ha]
    refine map_markedEntry_app_of_full hh hA a (SimplexCategory.δ (0 : Fin 2)) fun c _ => ?_
    exact congrArg (fun g => ((g.unop 0).toOrderHom (Fin.last _) : ℕ)) (c.map_id (1 : Fin 2))
  refine ⟨⟨?_, hzero _ (Edge.tgt_eq _)⟩, ?_, hzero _ (Edge.tgt_eq _)⟩
  · let a : (NDelta.{u} 1) _⦋1⦌ := (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge
    have ha : (NDelta.{u} 1).δ 1 a = NDelta.corolla 1 := Edge.src_eq _
    have hf : (𝟙 (NDelta.{u} 1) : _ ⟶ _).app _ ((NDelta.{u} 1).δ 1 a) =
        (NDelta.{u} 1).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (NDelta.corolla 1) := by
      rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _]
      exact ha.trans ((NDelta.{u} 1).map_id_apply _ _).symm
    refine (map_markedEntry_app_of_first hh hA a (SimplexCategory.δ (1 : Fin 2)) hf rfl
      (len_homVertexEquiv_symm_corolla T)).trans ?_
    rw [← monadEndofunctor_eq T _ rfl (len_homVertexEquiv_symm_corolla T)]
    exact congrArg (fun v => (monadEndofunctor C T).app _ (markedEntry (M.app _ v))) ha
  · let a : (NDelta.{u} 1) _⦋1⦌ := (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge
    have ha : (NDelta.{u} 1).δ 1 a = NDelta.corolla 1 := Edge.src_eq _
    refine (map_markedEntry_app_of_full hh hA a (SimplexCategory.δ (1 : Fin 2)) ?_).trans
      (congrArg (fun v => markedEntry (M.app _ v)) ha)
    rintro c rfl
    rfl

/-- The action of a module, as an edge. -/
def moduleAction (T : (monads C) _⦋0⦌) (m : (monadModules C T) _⦋0⦌) :
    Edge ((monadEndofunctor C T).app _ (moduleInnerObject T m))
      ((monadModulesForget C T).app _ m) :=
  Edge.mk (moduleActionSimplex T m) (module_edge_ends m).1.1 (module_edge_ends m).1.2

/-- The edge of a module at the last vertex. -/
def moduleLast (T : (monads C) _⦋0⦌) (m : (monadModules C T) _⦋0⦌) :
    Edge (moduleInnerObject T m) ((monadModulesForget C T).app _ m) :=
  Edge.mk (moduleLastSimplex T m) (module_edge_ends m).2.1 (module_edge_ends m).2.2

/-- An edge of modules commutes with the actions and with the edges at the last vertex. -/
theorem exists_action_square [Quasicategory C] {m m' : (monadModules C T) _⦋0⦌} (φ : Edge m m') :
    ∃ ψ : Edge (moduleInnerObject T m) (moduleInnerObject T m'),
      Truncated.HomotopyCategory.homMk (moduleLast T m).toTruncated ≫
          Truncated.HomotopyCategory.homMk (φ.map (monadModulesForget C T)).toTruncated =
        Truncated.HomotopyCategory.homMk ψ.toTruncated ≫
          Truncated.HomotopyCategory.homMk (moduleLast T m').toTruncated ∧
      Truncated.HomotopyCategory.homMk (moduleAction T m).toTruncated ≫
          Truncated.HomotopyCategory.homMk (φ.map (monadModulesForget C T)).toTruncated =
        Truncated.HomotopyCategory.homMk (ψ.map (monadEndofunctor C T)).toTruncated ≫
          Truncated.HomotopyCategory.homMk (moduleAction T m').toTruncated := by
  let top : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  let h := moduleEdgeMap φ
  have hh := moduleEdgeMap_action φ
  have hA := homVertexEquiv_symm_comp T
  let v₁ : (NDelta.{u} 1) _⦋1⦌ :=
    (NDelta.{u} 1).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (NDelta.corolla 1)
  let p := markedEntry (h.app (op ⦋1⦌) (v₁, top))
  have hp : ∀ (i : Fin 2) (x : (monadModules C T) _⦋0⦌),
      (ι₀ ≫ h = (homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm x.1.1 ∧ i = 1) ∨
      (ι₁ ≫ h = (homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm x.1.1 ∧ i = 0) →
      C.δ i p = moduleInnerObject T x := by
    intro i x hx
    have hv : (NDelta.{u} 1).δ i v₁ = NDelta.corolla 1 := by
      refine ((NDelta.{u} 1).map_comp_apply _ _ (NDelta.corolla 1)).symm.trans ?_
      refine (congrArg (fun g : ⦋0⦌ ⟶ ⦋0⦌ => (NDelta.{u} 1).map g.op (NDelta.corolla 1))
        (Subsingleton.elim _ (𝟙 _))).trans ?_
      exact (NDelta.{u} 1).map_id_apply _ _
    refine (map_markedEntry_app_of_full hh hA ((v₁, top) : (NDelta.{u} 1 ⊗ Δ[1] : SSet.{u}) _⦋1⦌)
      (SimplexCategory.δ i) ?_).trans ?_
    · rintro c rfl
      have hid : ∀ (j : Fin 2), ComposableArrows.map' v₁ (j : ℕ) 1 (Fin.le_last j) le_rfl =
          𝟙 ((show ComposableArrows (DeltaN.{u} 1)ᵒᵖ 1 from v₁).obj j) := fun j =>
        (show ComposableArrows (DeltaN.{u} 1)ᵒᵖ 0 from NDelta.corolla 1).map_id 0
      exact congrArg (fun g => ((g.unop 0).toOrderHom (Fin.last _) : ℕ)) (hid _)
    rcases hx with ⟨he, rfl⟩ | ⟨he, rfl⟩ <;>
    · rw [moduleInnerObject, ← he]
      refine congrArg (fun z => markedEntry (h.app (op ⦋0⦌) z)) (Prod.ext hv ?_)
      exact SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl
  let ψ : Edge (moduleInnerObject T m) (moduleInnerObject T m') :=
    Edge.mk p (hp 1 m (Or.inl ⟨(moduleEdgeMap_end φ).1, rfl⟩))
      (hp 0 m' (Or.inr ⟨(moduleEdgeMap_end φ).2, rfl⟩))
  have key : ∀ (a : (NDelta.{u} 1) _⦋1⦌), (NDelta.{u} 1).δ 1 a = NDelta.corolla 1 →
      (NDelta.{u} 1).δ 0 a = NDelta.pt (fun _ => ⦋0⦌) →
      ∀ {z z' : C _⦋0⦌} (l : Edge z ((monadModulesForget C T).app _ m))
        (l' : Edge z' ((monadModulesForget C T).app _ m')) (w : Edge z z'),
        l.edge = markedEntry (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm
          m.1.1).app _ a) →
        l'.edge = markedEntry (((homVertexEquiv (NDelta.{u} 1) (evaluationTotal C)).symm
          m'.1.1).app _ a) →
        w.edge = C.δ 2 (markedEntry (h.app (op ⦋2⦌)
          ((NDelta.{u} 1).σ 0 a, (Δ[1] : SSet.{u}).σ 1 top))) →
        Truncated.HomotopyCategory.homMk l.toTruncated ≫
            Truncated.HomotopyCategory.homMk (φ.map (monadModulesForget C T)).toTruncated =
          Truncated.HomotopyCategory.homMk w.toTruncated ≫
            Truncated.HomotopyCategory.homMk l'.toTruncated := by
    intro a _ ha₀ z z' l l' w hl hl' hw
    obtain ⟨P, Q, hd, hP, hP₀, hQ₂, hQ₀⟩ := marked_triangles φ a ha₀
    have e₁ : C.δ 0 (C.δ 1 Q) = (monadModulesForget C T).app _ m' := by
      rw [← hd]
      refine Eq.trans ?_ l'.tgt_eq
      rw [hl', ← hP₀]
      exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl P)
    have e₀ : C.δ 1 (C.δ 1 Q) = z := by
      refine Eq.trans ?_ l.src_eq
      rw [hl, ← hQ₂]
      exact (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl Q).symm
    let k : Edge z ((monadModulesForget C T).app _ m') := Edge.mk (C.δ 1 Q) e₀ e₁
    have t₁ : Edge.CompStruct l (φ.map (monadModulesForget C T)) k :=
      Edge.CompStruct.mk Q (hQ₂.trans hl.symm) hQ₀ rfl
    have t₂ : Edge.CompStruct w l' k :=
      Edge.CompStruct.mk P (by rw [hw, hP]) (hP₀.trans hl'.symm) hd
    exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t₁⟩).trans
      ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t₂⟩).symm
  have hface : ∀ a : (NDelta.{u} 1) _⦋1⦌, (NDelta.{u} 1).δ 1 a = NDelta.corolla 1 →
      (NDelta.{u} 1 ⊗ Δ[1] : SSet.{u}).δ 2 ((NDelta.{u} 1).σ 0 a, (Δ[1] : SSet.{u}).σ 1 top) =
        (v₁, top) := fun a ha => by
    refine Prod.ext ?_ (δ_comp_σ_succ_apply (i := (1 : Fin 2)) top)
    refine Eq.trans ?_ (congrArg ((NDelta.{u} 1).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op) ha)
    refine ((NDelta.{u} 1).map_comp_apply _ _ a).symm.trans
      (Eq.trans ?_ ((NDelta.{u} 1).map_comp_apply _ _ a))
    exact congrArg (fun g : ⦋1⦌ ⟶ ⦋1⦌ => (NDelta.{u} 1).map g.op a)
      (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl)))
  refine ⟨ψ, key _ (Edge.src_eq _) (Edge.tgt_eq _) (moduleLast T m) (moduleLast T m') ψ rfl rfl ?_,
    key _ (Edge.src_eq _) (Edge.tgt_eq _) (moduleAction T m) (moduleAction T m')
      (ψ.map (monadEndofunctor C T)) rfl rfl ?_⟩
  · let a : (NDelta.{u} 1) _⦋1⦌ := (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2))).edge
    refine ((map_markedEntry_app_of_full hh hA
      (((NDelta.{u} 1).σ 0 a, (Δ[1] : SSet.{u}).σ 1 top) : (NDelta.{u} 1 ⊗ Δ[1] : SSet.{u}) _⦋2⦌)
      (SimplexCategory.δ (2 : Fin 3)) (by rintro c rfl; rfl)).trans ?_).symm
    exact congrArg (fun z => markedEntry (h.app (op ⦋1⦌) z)) (hface a (Edge.src_eq _))
  · let a : (NDelta.{u} 1) _⦋1⦌ := (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2))).edge
    let z : (NDelta.{u} 1 ⊗ Δ[1] : SSet.{u}) _⦋2⦌ :=
      ((NDelta.{u} 1).σ 0 a, (Δ[1] : SSet.{u}).σ 1 top)
    have hf : (fst (NDelta.{u} 1) Δ[1]).app _ ((NDelta.{u} 1 ⊗ Δ[1] : SSet.{u}).δ 2 z) =
        (NDelta.{u} 1).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op (NDelta.corolla 1) :=
      congrArg Prod.fst (hface a (Edge.src_eq _))
    refine ((map_markedEntry_app_of_first hh hA z (SimplexCategory.δ (2 : Fin 3)) hf rfl
      (len_homVertexEquiv_symm_corolla T)).trans ?_).symm
    rw [← monadEndofunctor_eq T _ rfl (len_homVertexEquiv_symm_corolla T)]
    exact congrArg (fun v => (monadEndofunctor C T).app _ (markedEntry (h.app (op ⦋1⦌) v)))
      (hface a (Edge.src_eq _))

end Modules

end InfinityCat.Monadicity
