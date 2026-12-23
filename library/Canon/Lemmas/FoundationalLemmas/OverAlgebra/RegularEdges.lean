import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.MonoidSection
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.Conjugation

/-!
# Edges of left modules between regular modules of a monoid

In the words with operations on a monoid `G` an edge of left modules over the identity of the
module colour has a component at each colour.

* `eval_naturality`, `component_naturality`: the components commute with the operations.
* `exists_leftModule_edge_twist`: for units `s 0` and `s 1` there is an edge of `LMod(C_m)`
  between regular modules with components `g ↦ s 0 * g * (s 0)⁻¹` on the algebra and
  `x ↦ s 0 * x * (s 1)⁻¹` on the module.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet

section Evaluation

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u})

/-- The functor of the vertex of a curried map over `x` is the map at `x`. -/
theorem functorAt_curry {A K D : SSet.{u}} (F : A ⊗ K ⟶ D) (x : K _⦋0⦌) :
    mapOfVertex ((curry F).app _ x) = lift (𝟙 A) (const x) ≫ F := by
  rw [mapOfVertex, ← yonedaEquiv_symm_comp, uncurry_natural_left, uncurry_curry,
    ← Category.assoc, lift_whiskerLeft, yonedaEquiv_symm_zero, comp_const]

/-- The evaluation of left modules at the letters of `LM^⊗`. -/
def leftModuleEval : lmNerve.{u} ⊗ (relativeLeftModuleOperad q : SSet.{u}) ⟶ C :=
  uncurry ((relativeLeftModuleOperad q).ι ≫ pullback.fst _ _)

/-- At a degenerate edge the evaluation is the functor of the module. -/
theorem leftModuleEval_degenerate (v : (relativeLeftModuleOperad q : SSet.{u}) _⦋0⦌)
    (l : lmNerve.{u} _⦋1⦌) :
    (leftModuleEval q).app _ (l, (relativeLeftModuleOperad q : SSet.{u}).σ 0 v) =
      (mapOfVertex ((pullback.fst _ _ : leftModuleFamily q ⟶ _).app _
        ((relativeLeftModuleOperad q).ι.app _ v))).app _ l := by
  have h : mapOfVertex ((curry (leftModuleEval q)).app _ v) =
      lift (𝟙 lmNerve.{u}) (const v) ≫ leftModuleEval q :=
    functorAt_curry _ v
  rw [leftModuleEval, curry_uncurry, ← leftModuleEval] at h
  refine Eq.trans ?_ (congrArg (fun φ : lmNerve.{u} ⟶ C => φ.app (op ⦋1⦌) l) h).symm
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (leftModuleEval q).app (op ⦋1⦌)
    ((l, (relativeLeftModuleOperad q : SSet.{u}).map r.op v) :
      (lmNerve.{u} ⊗ (relativeLeftModuleOperad q : SSet.{u}) : SSet.{u}) _⦋1⦌))
    (Subsingleton.elim _ _)

end Evaluation

variable {G : Type} [Monoid G]

/-- The nerve of the words with operations on `G`. -/
abbrev endTotal (V : Type) : SSet.{u} := SSet.uliftFunctor.{u}.obj (nerve (EndWord V))

/-- The operation of an edge at an output letter, on values at numbered letters; `1` beyond the
last output letter. -/
def value (e : (endTotal.{u} G) _⦋1⦌) (v : ℕ → G) (k : ℕ) : G :=
  if hk : k < e.down.right.word.n then e.down.hom.oper ⟨k, hk⟩ (fun i _ => v i.1) else 1

/-- The operations along a triangle compose. -/
theorem value_triangle (t : (endTotal.{u} G) _⦋2⦌) (v : ℕ → G) (k : ℕ) :
    value ((endTotal.{u} G).δ 1 t) v k =
      value ((endTotal.{u} G).δ 0 t) (value ((endTotal.{u} G).δ 2 t) v) k := by
  obtain ⟨t⟩ := t
  obtain ⟨x, y, z, f, g, rfl⟩ := ComposableArrows.mk₂_surjective t
  have h1 : (endTotal.{u} G).δ 1 (ULift.up (ComposableArrows.mk₂ f g)) =
      ULift.up (ComposableArrows.mk₁ (f ≫ g)) := congrArg ULift.up (nerve.δ₁_mk₂_eq f g)
  have h2 : (endTotal.{u} G).δ 2 (ULift.up (ComposableArrows.mk₂ f g)) =
      ULift.up (ComposableArrows.mk₁ f) := congrArg ULift.up (nerve.δ₂_mk₂_eq f g)
  have h0 : (endTotal.{u} G).δ 0 (ULift.up (ComposableArrows.mk₂ f g)) =
      ULift.up (ComposableArrows.mk₁ g) := congrArg ULift.up (nerve.δ₀_mk₂_eq f g)
  erw [h1, h2, h0]
  change (if hk : k < z.word.n then (f ≫ g).oper ⟨k, hk⟩ (fun i _ => v i.1) else 1) =
    if hk : k < z.word.n then g.oper ⟨k, hk⟩ (fun j _ =>
      if hj : j.1 < y.word.n then f.oper ⟨j.1, hj⟩ (fun i _ => v i.1) else 1) else 1
  split_ifs with hk
  · exact congrArg (g.oper ⟨k, hk⟩) (funext fun j => funext fun _ =>
      (dif_pos (c := j.1 < y.word.n) (t := fun hj => f.oper ⟨j.1, hj⟩ fun i _ => v i.1)
        (e := fun _ => 1) j.2).symm)
  · rfl

/-- The operation of a degenerate edge is the identity. -/
theorem value_σ (w : (endTotal.{u} G) _⦋0⦌) (v : ℕ → G) {k : ℕ} (hk : k < w.down.left.word.n) :
    value ((endTotal.{u} G).σ 0 w) v k = v k := by
  obtain ⟨w⟩ := w
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective w
  have h : (endTotal.{u} G).σ 0 (ULift.up (ComposableArrows.mk₀ x)) =
      ULift.up (ComposableArrows.mk₁ (𝟙 x)) := congrArg ULift.up (nerve.σ₀_mk₀_eq x)
  erw [h]
  exact dif_pos hk

/-- The operation of the edge of a product of words beside the module letter. -/
theorem value_slice {t t' : LM} (α : t ⟶ t') (v : ℕ → G) (k : ℕ) :
    value ((lift (𝟙 lmNerve.{u}) (const (rmVertex moduleRM)) ≫ prNerveMap ≫
        sectionNerve (EndWord.multiplication G)).app _ (lmEdge α)) v k =
      if hk : k < (BM.pr t' (RM.reverse.obj moduleRM)).n then
        (((BM.prFunctor.map ((α, 𝟙 (RM.reverse.obj moduleRM)) :
          (t, RM.reverse.obj moduleRM) ⟶ (t', RM.reverse.obj moduleRM))).toAss.fibre ⟨k, hk⟩).map
            fun i => v i.1).prod else 1 := by
  have h : (lift (𝟙 lmNerve.{u}) (const (rmVertex moduleRM)) ≫ prNerveMap ≫
      sectionNerve (EndWord.multiplication G)).app _ (lmEdge α) =
        (ULift.up (ComposableArrows.mk₁ ((EndWord.multiplication G).map
          (BM.prFunctor.map ((α, 𝟙 (RM.reverse.obj moduleRM)) :
            (t, RM.reverse.obj moduleRM) ⟶ (t', RM.reverse.obj moduleRM))))) :
          (endTotal.{u} G) _⦋1⦌) :=
    congrArg ULift.up (ComposableArrows.ext₁ rfl rfl (by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      refine congrArg (fun g => (EndWord.multiplication G).map (BM.prFunctor.map g)) ?_
      exact Prod.ext rfl (RM.reverse.map_id moduleRM)))
  rw [h]
  unfold value
  refine dite_congr rfl (fun hk => ?_) (fun _ => rfl)
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  exact dif_pos ((Ass.Hom.mem_fibre _ i _).1 hi)

/-- A left module whose functor is multiplication beside the module letter. -/
def IsRegular (v : (relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}) _⦋0⦌) : Prop :=
  mapOfVertex ((pullback.fst _ _ : leftModuleFamily (endOver.{u} G) ⟶ _).app _
      ((relativeLeftModuleOperad _).ι.app _ v)) =
    lift (𝟙 lmNerve.{u}) (const (rmVertex moduleRM)) ≫ prNerveMap ≫
      sectionNerve (EndWord.multiplication G)

/-- The component at a colour of an edge of left modules. -/
def component (e : (relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}) _⦋1⦌) (c : LM.Color)
    (x : G) : G :=
  value ((leftModuleEval _).app _ (lmNerve.{u}.σ 0 (lmVertex (LM.ofColor c)), e))
    (fun i => if i = 0 then x else 1) 0

/-- A map out of a product into the words with operations commutes with the operations: along
edges `a` and `e` the two composites have the same values. -/
theorem eval_naturality {K M : SSet.{u}} (ev : K ⊗ M ⟶ endTotal.{u} G) (a : K _⦋1⦌) (e : M _⦋1⦌)
    (v : ℕ → G) (k : ℕ) :
    value (ev.app _ (a, M.σ 0 (M.δ 0 e))) (value (ev.app _ (K.σ 0 (K.δ 1 a), e)) v) k =
      value (ev.app _ (K.σ 0 (K.δ 0 a), e)) (value (ev.app _ (a, M.σ 0 (M.δ 1 e))) v) k := by
  have key : ∀ (x : K _⦋2⦌) (b : M _⦋2⦌) (i : Fin 3),
      (endTotal.{u} G).δ i (ev.app _ (x, b)) = ev.app _ (K.δ i x, M.δ i b) :=
    fun x b i => (SSet.δ_naturality_apply ev i ((x, b) : (K ⊗ M : SSet.{u}) _⦋2⦌)).symm
  have e1 := value_triangle (ev.app _ (K.σ 0 a, M.σ 1 e)) v k
  have e2 := value_triangle (ev.app _ (K.σ 1 a, M.σ 0 e)) v k
  rw [key, key, key] at e1 e2
  have a1 : K.δ 1 (K.σ 0 a) = a := SSet.δ_comp_σ_succ_apply (i := 0) _
  have a2 : K.δ 2 (K.σ 0 a) = K.σ 0 (K.δ 1 a) :=
    SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _
  have a0 : K.δ 0 (K.σ 0 a) = a := SSet.δ_comp_σ_self_apply (i := 0) _
  have b1 : K.δ 1 (K.σ 1 a) = a := SSet.δ_comp_σ_self_apply (i := 1) _
  have b2 : K.δ 2 (K.σ 1 a) = a := SSet.δ_comp_σ_succ_apply (i := 1) _
  have b0 : K.δ 0 (K.σ 1 a) = K.σ 0 (K.δ 0 a) :=
    SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  have c1 : M.δ 1 (M.σ 1 e) = e := SSet.δ_comp_σ_self_apply (i := 1) _
  have c2 : M.δ 2 (M.σ 1 e) = e := SSet.δ_comp_σ_succ_apply (i := 1) _
  have c0 : M.δ 0 (M.σ 1 e) = M.σ 0 (M.δ 0 e) :=
    SSet.δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl _
  have d1 : M.δ 1 (M.σ 0 e) = e := SSet.δ_comp_σ_succ_apply (i := 0) _
  have d2 : M.δ 2 (M.σ 0 e) = M.σ 0 (M.δ 1 e) :=
    SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) _
  have d0 : M.δ 0 (M.σ 0 e) = e := SSet.δ_comp_σ_self_apply (i := 0) _
  rw [a1, a2, a0, c1, c2, c0] at e1
  rw [b1, b2, b0, d1, d2, d0] at e2
  exact e1.symm.trans e2

/-- The components of an edge between regular modules commute with the operations. -/
theorem component_naturality (e : (relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}) _⦋1⦌)
    (h0 : IsRegular ((relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}).δ 1 e))
    (h1 : IsRegular ((relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}).δ 0 e))
    {t t' : LM} (α : t ⟶ t') (v : ℕ → G) (k : ℕ) :
    value ((lift (𝟙 lmNerve.{u}) (const (rmVertex moduleRM)) ≫ prNerveMap ≫
        sectionNerve (EndWord.multiplication G)).app _ (lmEdge α))
        (value ((leftModuleEval _).app _ (lmNerve.{u}.σ 0 (lmVertex t), e)) v) k =
      value ((leftModuleEval _).app _ (lmNerve.{u}.σ 0 (lmVertex t'), e))
        (value ((lift (𝟙 lmNerve.{u}) (const (rmVertex moduleRM)) ≫ prNerveMap ≫
          sectionNerve (EndWord.multiplication G)).app _ (lmEdge α)) v) k := by
  let M : SSet.{u} := relativeLeftModuleOperad (endOver.{u} G)
  set ev := leftModuleEval (endOver.{u} G)
  have ht : lmNerve.{u}.δ 1 (lmEdge α) = lmVertex t ∧ lmNerve.{u}.δ 0 (lmEdge α) = lmVertex t' :=
    ⟨congrArg ULift.up (ComposableArrows.ext₀ rfl), congrArg ULift.up (ComposableArrows.ext₀ rfl)⟩
  have hend : ∀ w : M _⦋0⦌, IsRegular w → ev.app _ (lmEdge α, M.σ 0 w) =
      (lift (𝟙 lmNerve.{u}) (const (rmVertex moduleRM)) ≫ prNerveMap ≫
        sectionNerve (EndWord.multiplication G)).app _ (lmEdge α) := fun w hw =>
    (leftModuleEval_degenerate _ w _).trans
      (congrArg (fun φ : lmNerve.{u} ⟶ _ => φ.app (op ⦋1⦌) (lmEdge α)) hw)
  have h := eval_naturality ev (lmEdge α) e v k
  rwa [ht.1, ht.2, hend _ h0, hend _ h1] at h

/-! ### The edge of a twist -/

variable (s : Fin 2 → Gˣ)

/-- Twists by units compose by multiplying. -/
theorem twistMap_comp (a b : Fin 2 → Gˣ) (x : BM) :
    twistMap a x ≫ twistMap b x = twistMap (b * a) x :=
  EndWord.Hom.ext_of_eq (Category.comp_id _) fun j v => by
    change ↑(b (x.lo j)) * (↑(a (x.lo j)) * v j _ * ↑(a (x.hi j))⁻¹) * ↑(b (x.hi j))⁻¹ =
      ↑(b (x.lo j) * a (x.lo j)) * v j _ * ↑(b (x.hi j) * a (x.hi j))⁻¹
    simp [mul_assoc]

/-- The twist by ones is the identity. -/
theorem twistMap_one (x : BM) :
    twistMap (1 : Fin 2 → Gˣ) x = 𝟙 ((EndWord.multiplication G).obj x) :=
  EndWord.Hom.ext_of_eq rfl fun j v => by
    change ↑(1 : Gˣ) * v j _ * ↑(1 : Gˣ)⁻¹ = v j _
    simp

/-- The units of the two ends of the twist. -/
def ends : Fin 2 → (Fin 2 → Gˣ) := ![1, s]

/-- The twist as a functor on `BM^⊗ × [1]`. -/
def twistFunctor : BM × Fin 2 ⥤ EndWord G where
  obj p := (EndWord.multiplication G).obj p.1
  map {p q} f := (EndWord.multiplication G).map f.1 ≫ twistMap (ends s q.2 * (ends s p.2)⁻¹) q.1
  map_id p := by
    rw [mul_inv_cancel, twistMap_one, Category.comp_id]
    exact (EndWord.multiplication G).map_id _
  map_comp {p q r} f g := by
    change (EndWord.multiplication G).map (f.1 ≫ g.1) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, Category.assoc]
    refine congrArg ((EndWord.multiplication G).map f.1 ≫ ·) ?_
    rw [← Category.assoc, ← twistMap_naturality, Category.assoc, twistMap_comp]
    refine congrArg (fun a => (EndWord.multiplication G).map g.1 ≫ twistMap a r.1) ?_
    funext i
    simp [mul_assoc]

/-- The twist, on nerves. -/
def twistNerve : bmNerve.{u} ⊗ Δ[1] ⟶ endTotal.{u} G where
  app _ := TypeCat.ofHom fun a => ULift.up
    ((a.1.down.prod' (stdSimplex.asOrderHom a.2).monotone.functor) ⋙ twistFunctor s)
  naturality _ _ _ := rfl

/-- The twist lies over the projection to `BM^⊗`. -/
theorem twistNerve_over : twistNerve.{u} s ≫ endOver G = fst _ _ := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine congrArg ULift.up (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.comp_id _

/-- At either end the twist is multiplication. -/
theorem twistNerve_end (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 bmNerve.{u}) (const i) ≫ twistNerve s = sectionNerve (EndWord.multiplication G) := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine congrArg ULift.up (CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (EndWord.multiplication G).map (a.down.map f) ≫ twistMap (ends s _ * (ends s _)⁻¹) _ = _
  rw [show ∀ t t' : Fin 2, t = t' → ends s t * (ends s t')⁻¹ = 1 from
    fun t t' h => by rw [h, mul_inv_cancel], twistMap_one, Category.comp_id]
  · rfl
  · rfl

/-- For units there is an edge of left modules between regular modules whose components twist by
them: `g ↦ s 0 * g * (s 0)⁻¹` on the algebra and `x ↦ s 0 * x * (s 1)⁻¹` on the module. -/
theorem exists_leftModule_edge_twist :
    ∃ e : (relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}) _⦋1⦌,
      (relativeLeftModuleOperad.proj (endOver.{u} G)).app _ e =
        rmNerve.{u}.σ 0 (rmVertex moduleRM) ∧
      IsRegular ((relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}).δ 1 e) ∧
      IsRegular ((relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}).δ 0 e) ∧
      (∀ g, component e .a g = s 0 * g * ↑(s 0)⁻¹) ∧
      ∀ x, component e .m x = s 0 * x * ↑(s 1)⁻¹ := by
  set H : lmNerve.{u} ⊗ Δ[1] ⟶ endTotal.{u} G :=
    (lift (𝟙 lmNerve.{u}) (const (rmVertex moduleRM)) ≫ prNerveMap) ▷ Δ[1] ≫ twistNerve s with hH
  set l₁ : (Δ[1] : SSet.{u}) ⟶ leftModuleFamily (endOver.{u} G) :=
    pullback.lift (curry H) (const (rmVertex moduleRM)) (by
      rw [← curry_natural_right, hH, Category.assoc, twistNerve_over, whiskerRight_fst,
        ← curry_natural_left]
      refine congrArg curry ?_
      rw [← Category.assoc]
      refine congrArg (· ≫ prNerveMap) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [Category.assoc, lift_fst, Category.comp_id, whiskerLeft_fst]
      · rw [Category.assoc, lift_snd, comp_const, whiskerLeft_snd, comp_const]) with hl₁
  have hend : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, mapOfVertex ((pullback.fst _ _ :
      leftModuleFamily (endOver.{u} G) ⟶ _).app _ (l₁.app _ x)) =
        lift (𝟙 lmNerve.{u}) (const (rmVertex moduleRM)) ≫ prNerveMap ≫
          sectionNerve (EndWord.multiplication G) := fun x => by
    rw [← NatTrans.comp_app_apply, hl₁, pullback.lift_fst,
      functorAt_curry, hH, lift_whiskerRight_assoc, Category.id_comp,
      ← twistNerve_end s x]
    simp only [← Category.assoc]
    refine congrArg (· ≫ twistNerve s) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [lift_fst, Category.assoc, Category.comp_id]
    · simp only [lift_snd, Category.assoc, comp_const]
  have hle : Subcomplex.range l₁ ≤ relativeLeftModuleOperad (endOver.{u} G) :=
    le_sSup (by
      rintro _ ⟨x, rfl⟩ e he
      rw [hend x]
      exact ((monoidSection G).edge _
        (DisjointCopies.isInertOver_bmProj_pr moduleRM e he).1).1)
  set l := Subcomplex.lift l₁ hle with hl
  set d : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _) with hd
  have hι : ∀ {k} (y : (Δ[1] : SSet.{u}).obj k),
      (relativeLeftModuleOperad (endOver.{u} G)).ι.app _ (l.app _ y) = l₁.app _ y := fun y =>
    congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ leftModuleFamily (endOver.{u} G) => φ.app _ y)
      (Subcomplex.lift_ι _ hle)
  refine ⟨l.app _ d, ?_, ?_, ?_, ?_⟩
  · rw [relativeLeftModuleOperad.proj, NatTrans.comp_app_apply, hι, ← NatTrans.comp_app_apply,
      hl₁, pullback.lift_snd]
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => rmNerve.{u}.map r.op (rmVertex moduleRM))
      (Subsingleton.elim _ _)
  · rw [IsRegular, ← SSet.δ_naturality_apply, hι]
    exact hend _
  · rw [IsRegular, ← SSet.δ_naturality_apply, hι]
    exact hend _
  have hev : lmNerve.{u} ◁ l ≫ leftModuleEval (endOver.{u} G) = H := by
    rw [leftModuleEval, ← uncurry_natural_left, hl, Subcomplex.lift_ι_assoc, hl₁, pullback.lift_fst,
      uncurry_curry]
  have hval : ∀ (c : LM.Color) (y : G), component (l.app _ d) c y =
      ↑(s ((BM.pr (LM.ofColor c) (RM.reverse.obj moduleRM)).lo ⟨0, by cases c <;> decide⟩)) * y *
        ↑(s ((BM.pr (LM.ofColor c) (RM.reverse.obj moduleRM)).hi
          ⟨0, by cases c <;> decide⟩))⁻¹ := by
    intro c y
    have hn : 0 < (BM.pr (LM.ofColor c) (RM.reverse.obj moduleRM)).n := by cases c <;> decide
    have he : (leftModuleEval (endOver.{u} G)).app _
        (lmNerve.{u}.σ 0 (lmVertex (LM.ofColor c)), l.app _ d) =
        (ULift.up (ComposableArrows.mk₁ (twistMap s (BM.pr (LM.ofColor c)
          (RM.reverse.obj moduleRM)))) : (endTotal.{u} G) _⦋1⦌) := by
      refine (congrArg (fun φ : lmNerve.{u} ⊗ Δ[1] ⟶ endTotal.{u} G =>
        φ.app (op ⦋1⦌) (lmNerve.{u}.σ 0 (lmVertex (LM.ofColor c)), d)) hev).trans ?_
      refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      change (EndWord.multiplication G).map (BM.prFunctor.map _) ≫
        twistMap (ends s 1 * (ends s 0)⁻¹) _ = twistMap s _
      rw [show ends s 1 * (ends s 0)⁻¹ = s by simp [ends]]
      refine (congrArg (fun a => (EndWord.multiplication G).map a ≫ _) ?_).trans
        ((congrArg (· ≫ _) ((EndWord.multiplication G).map_id _)).trans (Category.id_comp _))
      refine (congrArg BM.prFunctor.map ?_).trans (BM.prFunctor.map_id _)
      exact Prod.ext rfl (RM.reverse.map_id moduleRM)
    rw [component, he]
    refine (dif_pos hn).trans ?_
    rfl
  refine ⟨fun g => (hval .a g).trans ?_, fun x => (hval .m x).trans ?_⟩ <;> rfl

end FoundationalLemmas.OverAlgebra

end
