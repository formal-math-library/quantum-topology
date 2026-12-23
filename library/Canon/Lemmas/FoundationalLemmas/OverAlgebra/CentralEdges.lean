import Canon.Lemmas.FoundationalLemmas.OverAlgebra.BimoduleEdges

/-!
# Multiplication by a central element as a morphism of bimodules

For an element `c` of a monoid `G` that commutes with all others, multiplying the value at each
module letter by `c` and leaving the algebra letters alone is natural in the word of `BM^⊗`.  So
it is a morphism of the regular left module over `G`, and of the regular bimodule, that keeps the
algebras fixed; it need not be invertible.

* `exists_leftModule_edge_mul`: an edge of `LMod_G(C_m)` with component `x ↦ x * c`.
* `exists_bimodule_edge_mul`: an edge of `RMod_G(LMod_G(C_m))` with component `x ↦ x * c`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet

variable {G : Type} [Monoid G] {c : G} (hc : ∀ g, g * c = c * g)

/-- The number of module steps from `p` to `r`. -/
abbrev span (p r : Fin 2) : ℕ := r.val - p.val

include hc in
/-- Along a chain the powers of `c` at the module letters collect at the end. -/
theorem prod_map_mul_pow (n : ℕ) {I : Type} (lo hi : I → Fin 2) (h : ∀ i, lo i ≤ hi i)
    (v : I → G) : ∀ (L : List I) (p r : Fin 2),
      BM.chain p (L.map fun i => (lo i, hi i)) = some r →
        p ≤ r ∧ (L.map fun i => v i * c ^ (n * span (lo i) (hi i))).prod =
          (L.map v).prod * c ^ (n * span p r) := by
  intro L
  induction L with
  | nil =>
    intro p r hL
    simp only [BM.chain, List.map_nil, List.foldlM_nil] at hL
    obtain rfl : p = r := Option.some_injective _ hL
    simp
  | cons i L ih =>
    intro p r hL
    simp only [BM.chain, List.map_cons, List.foldlM_cons] at hL
    split_ifs at hL with hp
    · obtain ⟨hle, hprod⟩ := ih (hi i) r hL
      subst hp
      refine ⟨(h i).trans hle, ?_⟩
      have hadd : n * span (lo i) r = n * span (lo i) (hi i) + n * span (hi i) r := by
        have h₁ : (lo i).val ≤ (hi i).val := h i
        have h₂ : (hi i).val ≤ r.val := hle
        rw [← Nat.mul_add]
        exact congrArg _ (by simp only [span]; omega)
      have hcomm : Commute (c ^ (n * span (lo i) (hi i))) (L.map v).prod :=
        (Commute.pow_right (hc _) _).symm
      simp only [List.map_cons, List.prod_cons, hprod, hadd, pow_add]
      simp only [mul_assoc]
      rw [← mul_assoc (c ^ _), hcomm.eq, mul_assoc]
    · simp at hL

variable (c) in
/-- The value at each module letter times `c ^ n`. -/
def mulMap (n : ℕ) (x : BM) : (EndWord.multiplication G).obj x ⟶ (EndWord.multiplication G).obj x :=
  ⟨𝟙 x, fun j v => v j rfl * c ^ (n * span (x.lo j) (x.hi j))⟩

include hc in
/-- It is natural in the word. -/
theorem mulMap_naturality (n : ℕ) {x y : BM} (f : x ⟶ y) :
    (EndWord.multiplication G).map f ≫ mulMap c n y =
      mulMap c n x ≫ (EndWord.multiplication G).map f :=
  EndWord.Hom.ext_of_eq ((Category.comp_id f).trans (Category.id_comp f).symm) fun k v => by
    change EndWord.fibreProd G f k _ * c ^ (n * span (y.lo k) (y.hi k)) =
      EndWord.fibreProd G f k fun i hi => _ * c ^ (n * span (x.lo i) (x.hi i))
    unfold EndWord.fibreProd
    rw [← (prod_map_mul_pow hc n x.lo x.hi x.lo_le_hi _ _ _ _ (f.chain k)).2]
    refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    simp only [dif_pos ((f.toAss.mem_fibre i k).1 hi)]

/-- Powers compose by adding. -/
theorem mulMap_comp (m n : ℕ) (x : BM) : mulMap c m x ≫ mulMap c n x = mulMap c (m + n) x :=
  EndWord.Hom.ext_of_eq (Category.comp_id _) fun j v => by
    change v j _ * c ^ (m * span _ _) * c ^ (n * span _ _) = v j _ * c ^ ((m + n) * span _ _)
    rw [mul_assoc, ← pow_add, Nat.add_mul]

/-- The power zero changes nothing. -/
theorem mulMap_zero (x : BM) : mulMap c 0 x = 𝟙 ((EndWord.multiplication G).obj x) :=
  EndWord.Hom.ext_of_eq rfl fun j v => by
    change v j _ * c ^ (0 * span _ _) = v j _
    simp

/-- A word with no module letter is left alone. -/
theorem mulMap_of_algebra (n : ℕ) {x : BM} (h : ∀ j, x.lo j = x.hi j) :
    mulMap c n x = 𝟙 ((EndWord.multiplication G).obj x) :=
  EndWord.Hom.ext_of_eq rfl fun j v => by
    change v j _ * c ^ (n * span _ _) = v j _
    simp [span, h j]

/-- The multiplication and its translate, as a functor on `BM^⊗ × [1]`. -/
def mulFunctor : BM × Fin 2 ⥤ EndWord G where
  obj p := (EndWord.multiplication G).obj p.1
  map {p q} f := (EndWord.multiplication G).map f.1 ≫ mulMap c (span p.2 q.2) q.1
  map_id p := by
    rw [show span p.2 p.2 = 0 from Nat.sub_self _, mulMap_zero, Category.comp_id]
    exact (EndWord.multiplication G).map_id _
  map_comp {p q r} f g := by
    change (EndWord.multiplication G).map (f.1 ≫ g.1) ≫ _ = _
    rw [Functor.map_comp, Category.assoc, Category.assoc]
    refine congrArg ((EndWord.multiplication G).map f.1 ≫ ·) ?_
    rw [← Category.assoc, ← mulMap_naturality hc, Category.assoc, mulMap_comp]
    refine congrArg (fun n => (EndWord.multiplication G).map g.1 ≫ mulMap c n r.1) ?_
    have h₁ : p.2.val ≤ q.2.val := leOfHom f.2
    have h₂ : q.2.val ≤ r.2.val := leOfHom g.2
    simp only [span]
    omega

/-- The functor on nerves. -/
def mulNerve : bmNerve.{u} ⊗ Δ[1] ⟶ endTotal.{u} G where
  app _ := TypeCat.ofHom fun a => ULift.up
    ((a.1.down.prod' (stdSimplex.asOrderHom a.2).monotone.functor) ⋙ mulFunctor hc)
  naturality _ _ _ := rfl

/-- It lies over the projection. -/
theorem mulNerve_over : mulNerve.{u} hc ≫ endOver G = fst _ _ := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine congrArg ULift.up (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Category.comp_id _

/-- At either end it is multiplication. -/
theorem mulNerve_end (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 bmNerve.{u}) (const i) ≫ mulNerve hc = sectionNerve (EndWord.multiplication G) := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine congrArg ULift.up (CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (EndWord.multiplication G).map (a.down.map f) ≫ mulMap c (span _ _) _ = _
  rw [show ∀ t t' : Fin 2, t = t' → span t t' = 0 from
    fun t t' h => h ▸ Nat.sub_self _, mulMap_zero, Category.comp_id]
  · rfl
  · rfl

/-- On the algebra letters it is the algebra. -/
theorem algColour_mulNerve (k : Fin 2) :
    bmAlgColour k ▷ Δ[1] ≫ mulNerve.{u} hc = fst _ _ ≫ algebraMapOf (EndWord.multiplication G) k := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun a => ?_
  refine congrArg ULift.up (CategoryTheory.Functor.ext (fun _ => rfl) fun p q f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (EndWord.multiplication G).map _ ≫ mulMap c _ ((BM.algColour k).obj _) = _
  rw [mulMap_of_algebra _ fun _ => rfl, Category.comp_id]
  rfl

/-- The functor on `LM^⊗` of the left modules `Pr(-, X)` and their translates. -/
abbrev mulDiagram : lmNerve.{u} ⊗ (rmNerve.{u} ⊗ Δ[1]) ⟶ endTotal.{u} G :=
  lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ prNerveMap) (snd _ _ ≫ snd _ _) ≫ mulNerve hc

/-- At either end the translates are the regular modules. -/
theorem mulDiagram_end (x : (rmNerve.{u} ⊗ Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 lmNerve.{u}) (const x) ≫ mulDiagram hc =
      lift (𝟙 lmNerve.{u}) (const x.1) ≫ prNerveMap ≫
        sectionNerve (EndWord.multiplication G) := by
  rw [← mulNerve_end hc x.2, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ mulNerve hc) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [Category.assoc, lift_fst, Category.comp_id]
    rw [← Category.assoc]
    refine congrArg (· ≫ prNerveMap) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, lift_fst]
    · simp only [Category.assoc, lift_snd, lift_snd_assoc, const_comp]
      rfl
  · simp only [Category.assoc, lift_snd, lift_snd_assoc, comp_const, const_comp]
    rfl

/-- The regular left modules and their translates, among all left modules. -/
def mulAllModules : rmNerve.{u} ⊗ Δ[1] ⟶ relativeLeftModuleOperad (endOver.{u} G) :=
  Subcomplex.lift (pullback.lift (curry (mulDiagram hc)) (fst _ _) (by
      rw [← curry_natural_right, Category.assoc, mulNerve_over, lift_fst, ← curry_natural_left]
      refine congrArg (fun φ => curry (φ ≫ prNerveMap))
        (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · rw [lift_fst, whiskerLeft_fst]
      · rw [lift_snd, whiskerLeft_snd]))
    (SSet.OverAlgebra.range_le_largestWith_zero _ fun x e he => by
      rw [← NatTrans.comp_app_apply, pullback.lift_fst, SSet.OverAlgebra.mapOfVertex_curry_app,
        mulDiagram_end]
      obtain ⟨x, -⟩ := x
      obtain ⟨x⟩ := x
      obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
      exact ((monoidSection G).edge _ (DisjointCopies.isInertOver_bmProj_pr X e he).1).1)

/-- The functor of the translates. -/
theorem mulAllModules_fst :
    mulAllModules.{u} hc ≫ (relativeLeftModuleOperad _).ι ≫ pullback.fst _ _ =
      curry (mulDiagram hc) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst _ _) (Subcomplex.lift_ι _ _)).trans (pullback.lift_fst _ _ _))

/-- The translates lie over the projection. -/
theorem mulAllModules_snd :
    mulAllModules.{u} hc ≫ (relativeLeftModuleOperad _).ι ≫ pullback.snd _ _ = fst _ _ :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.snd _ _) (Subcomplex.lift_ι _ _)).trans (pullback.lift_snd _ _ _))

/-- The regular left modules over `G` and their translates: the algebra stays fixed. -/
def mulModules :
    rmNerve.{u} ⊗ Δ[1] ⟶ leftModuleOperadOver (endOver.{u} G) (monoidAlgebra G 0) :=
  pullback.lift (mulAllModules hc) (fst _ _) (by
    refine (cancel_mono (minusAlgebraOperad (endOver.{u} G)).ι).1 (pullback.hom_ext ?_ ?_)
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift,
        Category.assoc, Subcomplex.lift_ι_assoc, pullback.lift_fst, monoidAlgebra,
        toHom_algebraOfSection]
      rw [reassoc_of% mulAllModules_fst hc, curry_pre_app, ← curry_natural_left, mulDiagram]
      refine congrArg curry ?_
      have h : assToLM.{u} ▷ (rmNerve.{u} ⊗ Δ[1]) ≫
          lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ prNerveMap) (snd _ _ ≫ snd _ _) =
          lift (assNerve.{u} ◁ (fst _ _ ≫ tauNerveMap) ≫ wedgeNerveMap) (snd _ _ ≫ snd _ _) ≫
            bmAlgColour 0 ▷ Δ[1] := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc,
            MonoidalCategory.whiskerLeft_comp]
          rw [← assToLM_whiskerRight_prNerveMap, ← Category.assoc, ← Category.assoc]
          refine congrArg (· ≫ prNerveMap) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
          · simp only [Category.assoc, lift_fst, whiskerRight_fst, whiskerLeft_fst_assoc]
          · simp only [Category.assoc, lift_snd, whiskerRight_snd, whiskerRight_snd_assoc,
              whiskerLeft_snd]
        · simp only [Category.assoc, lift_snd, whiskerRight_snd, whiskerRight_snd_assoc]
      rw [← Category.assoc, h]
      simp only [Category.assoc, algColour_mulNerve, lift_fst_assoc,
        MonoidalCategory.whiskerLeft_comp, algebraMapOf]
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift,
        Category.assoc, Category.comp_id, Subcomplex.lift_ι_assoc, pullback.lift_snd,
        relativeLeftModuleOperad.proj, mulAllModules_snd])

/-- They lie over the projection. -/
theorem mulModules_proj :
    mulModules.{u} hc ≫ leftModuleOperadOver.proj _ _ = fst _ _ :=
  pullback.lift_snd _ _ _

/-- The functors of their left modules. -/
theorem mulModules_fst :
    mulModules.{u} hc ≫ leftModuleOperadOver.toLeftModule _ _ ≫
      (relativeLeftModuleOperad _).ι ≫ pullback.fst _ _ = curry (mulDiagram hc) := by
  rw [mulModules, leftModuleOperadOver.toLeftModule, pullback.lift_fst_assoc, mulAllModules_fst]

/-- Their underlying modules: `Pr(m, -)` after the translate. -/
theorem mulModules_toModule :
    mulModules.{u} hc ≫ leftModuleOperadOver.toModule _ _ =
      prModuleSlice ▷ Δ[1] ≫ mulNerve hc := by
  rw [mulModules, leftModuleOperadOver.toModule, leftModuleOperadOver.toLeftModule,
    pullback.lift_fst_assoc, relativeLeftModuleOperad.forget, pullback.lift_fst,
    reassoc_of% mulAllModules_fst hc, ← Category.assoc (curry _), comp_lift,
    comp_const, Category.comp_id, ← Category.id_comp (curry _), ← lift_whiskerLeft,
    Category.assoc, whiskerLeft_curry_ihom_ev_app, mulDiagram, ← Category.assoc]
  refine congrArg (· ≫ mulNerve hc) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · simp only [Category.assoc, lift_fst, whiskerRight_fst]
    rw [prModuleSlice, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ prNerveMap) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, lift_fst, comp_const]
    · simp only [Category.assoc, lift_snd, lift_snd_assoc, Category.id_comp, Category.comp_id]
  · simp only [Category.assoc, lift_snd, lift_snd_assoc, whiskerRight_snd, Category.id_comp]

/-- The generic edge of `Δ[1]`. -/
abbrev oneEdge : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 _)

/-- The functor at an end of a translate of left modules is multiplication. -/
theorem mulAllModules_regular (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    IsRegular ((mulAllModules hc).app _ (rmVertex moduleRM, i)) := by
  exact (congrArg mapOfVertex (congrArg (fun φ : rmNerve.{u} ⊗ Δ[1] ⟶ _ =>
    φ.app (op ⦋0⦌) (rmVertex moduleRM, i)) (mulAllModules_fst hc))).trans
      ((SSet.OverAlgebra.mapOfVertex_curry_app _ _).trans (mulDiagram_end hc _))

/-- The translate at the module colour, as an edge of the words. -/
theorem value_mulNerve_module (w : BM) (hw : 0 < w.n) (hlo : w.lo ⟨0, hw⟩ = 0)
    (hhi : w.hi ⟨0, hw⟩ = 1) (v : ℕ → G) :
    value (G := G) ((mulNerve hc).app _
      ((bmNerve.{u}.σ 0 (bmVertex w), oneEdge) : (bmNerve.{u} ⊗ Δ[1] : SSet.{u}) _⦋1⦌)) v 0 =
      v 0 * c := by
  have h : (mulNerve hc).app _
      ((bmNerve.{u}.σ 0 (bmVertex w), oneEdge) : (bmNerve.{u} ⊗ Δ[1] : SSet.{u}) _⦋1⦌) =
      (ULift.up (ComposableArrows.mk₁ (mulMap c 1 w)) : (endTotal.{u} G) _⦋1⦌) := by
    refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    change (EndWord.multiplication G).map (𝟙 w) ≫ mulMap c 1 w = _
    exact (congrArg (· ≫ _) ((EndWord.multiplication G).map_id w)).trans (Category.id_comp _)
  rw [h]
  refine (dif_pos hw).trans ?_
  change v 0 * c ^ (1 * span (w.lo ⟨0, hw⟩) (w.hi ⟨0, hw⟩)) = v 0 * c
  rw [hlo, hhi]
  simp [span]

include hc in
/-- **A translate is a morphism of left modules over the algebra.**  Between regular modules of
`G` there is an edge of `LMod_G(C_m)` over the module colour with component `x ↦ x * c`. -/
theorem exists_leftModule_edge_mul :
    ∃ e : (leftModuleOperadOver (endOver.{u} G) (monoidAlgebra G 0)) _⦋1⦌,
      (leftModuleOperadOver.proj _ _).app _ e = rmNerve.{u}.σ 0 (rmVertex moduleRM) ∧
      IsRegular ((relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}).δ 1
        ((leftModuleOperadOver.toLeftModule _ _).app _ e)) ∧
      IsRegular ((relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}).δ 0
        ((leftModuleOperadOver.toLeftModule _ _).app _ e)) ∧
      ∀ x, component ((leftModuleOperadOver.toLeftModule _ _).app _ e) .m x = x * c := by
  set a : (rmNerve.{u} ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
    (rmNerve.{u}.σ 0 (rmVertex moduleRM), oneEdge) with ha
  have hto : mulModules.{u} hc ≫ leftModuleOperadOver.toLeftModule _ _ = mulAllModules hc :=
    pullback.lift_fst _ _ _
  have hfaces : ∀ k : Fin 2, (rmNerve.{u} ⊗ Δ[1] : SSet.{u}).δ k a =
      (rmVertex moduleRM, (Δ[1] : SSet.{u}).δ k oneEdge) :=
    Fin.forall_fin_two.2
      ⟨Prod.ext (SSet.δ_comp_σ_self_apply (S := rmNerve.{u}) (0 : Fin 1) _) rfl,
        Prod.ext (SSet.δ_comp_σ_succ_apply (S := rmNerve.{u}) (0 : Fin 1) _) rfl⟩
  refine ⟨(mulModules hc).app _ a,
    congrArg (fun φ : rmNerve.{u} ⊗ Δ[1] ⟶ rmNerve.{u} => φ.app (op ⦋1⦌) a)
      (mulModules_proj hc), ?_, ?_, fun x => ?_⟩
  · rw [← NatTrans.comp_app_apply, hto, ← SSet.δ_naturality_apply, hfaces]
    exact mulAllModules_regular hc _
  · rw [← NatTrans.comp_app_apply, hto, ← SSet.δ_naturality_apply, hfaces]
    exact mulAllModules_regular hc _
  · have hev : lmNerve.{u} ◁ mulAllModules hc ≫ leftModuleEval (endOver.{u} G) =
        mulDiagram hc := by
      rw [leftModuleEval, ← uncurry_natural_left, mulAllModules_fst, uncurry_curry]
    rw [← NatTrans.comp_app_apply, hto, component]
    refine Eq.trans (congrArg (fun z => value z _ 0)
      ((congrArg (fun φ : lmNerve.{u} ⊗ (rmNerve.{u} ⊗ Δ[1]) ⟶ endTotal.{u} G =>
        φ.app (op ⦋1⦌) (lmNerve.{u}.σ 0 (lmVertex (LM.ofColor .m)), a)) hev).trans ?_))
      ((value_mulNerve_module hc (BM.pr (LM.ofColor .m) (RM.reverse.obj moduleRM))
        (by decide) (by decide) (by decide) _).trans (by simp))
    refine congrArg (fun z => (mulNerve hc).app (op ⦋1⦌)
      ((z, oneEdge) : (bmNerve.{u} ⊗ Δ[1] : SSet.{u}) _⦋1⦌)) ?_
    refine Eq.trans ?_ (congrArg (bmNerve.{u}.σ 0) (congrArg ULift.up (ComposableArrows.ext₀
      (F := (prNerveMap.{u}.app _ ((lmVertex (LM.ofColor .m), rmVertex moduleRM) :
        (lmNerve.{u} ⊗ rmNerve.{u} : SSet.{u}) _⦋0⦌)).down) rfl)))
    refine Eq.trans ?_ (SSet.σ_naturality_apply prNerveMap 0
      ((lmVertex (LM.ofColor .m), rmVertex moduleRM) : (lmNerve.{u} ⊗ rmNerve.{u} : SSet.{u}) _⦋0⦌))
    rfl

/-- The functor at a vertex of a curried map is that map beside the vertex. -/
theorem homOfVertex_curry_eq {K W X : SSet.{u}} (Φ : K ⊗ W ⟶ X) (t : W _⦋0⦌) :
    homOfVertex ((curry Φ).app _ t) = lift (𝟙 K) (const t) ≫ Φ :=
  SSet.OverAlgebra.mapOfVertex_curry_app Φ t

/-- The right modules of the translates: a family over `Δ[1]`. -/
def mulRightModules : (Δ[1] : SSet.{u}) ⟶
    rightModuleObjects (leftModuleOperadOver.proj (endOver.{u} G) (monoidAlgebra G 0)) :=
  Subcomplex.lift (pullback.lift (curry (mulModules hc)) (stdSimplex.isTerminalObj₀.from _) (by
      rw [← curry_natural_right, mulModules_proj, ← comp_const (stdSimplex.isTerminalObj₀.from _),
        ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply, Category.comp_id]
      exact (congrArg curry (whiskerLeft_fst _ _).symm).trans (curry_natural_left _ _)))
    (SSet.OverAlgebra.range_le_largestWith_zero _ fun i e he => by
      have hend : lift (𝟙 rmNerve.{u}) (const i) ≫ mulModules hc =
          modulesOfSection.{u} (monoidSection G) := by
        have hproj : (lift (𝟙 rmNerve.{u}) (const i) ≫ mulModules hc) ≫
            leftModuleOperadOver.proj _ _ =
            modulesOfSection.{u} (monoidSection G) ≫ leftModuleOperadOver.proj _ _ := by
          rw [Category.assoc, mulModules_proj, lift_fst, modulesOfSection_proj]
        refine pullback.hom_ext ((cancel_mono (relativeLeftModuleOperad _).ι).1
          (pullback.hom_ext ?_ ?_)) hproj
        · have hfst : (lift (𝟙 rmNerve.{u}) (const i) ≫ mulModules hc) ≫
              leftModuleOperadOver.toLeftModule _ _ ≫ (relativeLeftModuleOperad _).ι ≫
                pullback.fst _ _ =
              modulesOfSection.{u} (monoidSection G) ≫ leftModuleOperadOver.toLeftModule _ _ ≫
                (relativeLeftModuleOperad _).ι ≫ pullback.fst _ _ := by
            rw [modulesOfSection_fst, Category.assoc, mulModules_fst, ← curry_natural_left]
            refine congrArg curry ?_
            rw [mulDiagram, ← mulNerve_end hc i, ← Category.assoc, ← Category.assoc]
            refine congrArg (· ≫ mulNerve hc) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
            · simp only [Category.assoc, lift_fst, Category.comp_id]
              rw [← Category.assoc]
              refine (congrArg (· ≫ prNerveMap) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)).trans
                (Category.id_comp _)
              · simp only [Category.assoc, lift_fst, whiskerLeft_fst, Category.id_comp]
              · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, lift_fst,
                  Category.comp_id, Category.id_comp]
            · simp only [Category.assoc, lift_snd, whiskerLeft_snd_assoc, comp_const]
          simp only [Category.assoc] at hfst ⊢
          exact hfst
        · have hsnd : ∀ {M : SSet.{u}} (φ : M ⟶ leftModuleOperadOver (endOver.{u} G)
                (monoidAlgebra G 0)),
              φ ≫ leftModuleOperadOver.toLeftModule _ _ ≫ (relativeLeftModuleOperad _).ι ≫
                pullback.snd _ _ = φ ≫ leftModuleOperadOver.proj _ _ := fun φ =>
            congrArg (φ ≫ ·) (leftModuleOperadOver.fst_proj _ _)
          have h := ((hsnd _).trans hproj).trans (hsnd (modulesOfSection.{u} (monoidSection G))).symm
          simp only [Category.assoc] at h ⊢
          exact h
      rw [relativeFunctorSpace.toHom, ← NatTrans.comp_app_apply, pullback.lift_fst,
        homOfVertex_curry_eq, hend]
      exact isInertOver_modulesOfSection.{u} (monoidSection G) e he)

/-- The functors of the right modules of the translates. -/
theorem mulRightModules_fst :
    mulRightModules.{u} hc ≫ (rightModuleObjects _).ι ≫ pullback.fst _ _ = curry (mulModules hc) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst _ _) (Subcomplex.lift_ι _ _)).trans (pullback.lift_fst _ _ _))

/-- The translates of the regular bimodule: the two algebras stay fixed. -/
def mulBimodules : (Δ[1] : SSet.{u}) ⟶
    bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1) :=
  pullback.lift (mulRightModules hc) (stdSimplex.isTerminalObj₀.from _) (by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, bimoduleAlgebraRestriction_fst, reassoc_of% mulRightModules_fst hc,
      curry_pre_app_assoc, ← curry_natural_right, Category.assoc, mulModules_toModule]
    have h : assToRM.{u} ▷ Δ[1] ≫ prModuleSlice ▷ Δ[1] ≫ mulNerve hc =
        fst _ _ ≫ algebraMapOf (EndWord.multiplication G) 1 := by
      rw [← MonoidalCategory.comp_whiskerRight_assoc, assToRM_prModuleSlice, algColour_mulNerve]
    rw [h, comp_const, const_comp]
    refine Eq.trans ?_ (curry_uncurry _)
    rw [uncurry_const]
    refine congrArg (fun φ => curry (fst assNerve.{u} Δ[1] ≫ φ)) ?_
    exact (toHom_algebraOfSection (monoidSection G) 1).symm)

include hc in
/-- **A translate is a morphism of bimodules.**  Between regular bimodules of `G` over `G` and
`G` there is an edge with component `x ↦ x * c`. -/
theorem exists_bimodule_edge_mul :
    ∃ e : (bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1)) _⦋1⦌,
      IsRegularBimodule
        ((bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1)).δ 1 e) ∧
      IsRegularBimodule
        ((bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1)).δ 0 e) ∧
      ∀ x, bimoduleComponent e x = x * c := by
  have hto : mulBimodules.{u} hc ≫ pullback.fst _ _ = mulRightModules hc := pullback.lift_fst _ _ _
  have hreg : ∀ i : (Δ[1] : SSet.{u}) _⦋0⦌, IsRegularBimodule ((mulBimodules hc).app _ i) := by
    intro i
    rw [IsRegularBimodule, relativeFunctorSpace.toHom, ← NatTrans.comp_app_apply,
      ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply]
    simp only [Category.assoc]
    rw [reassoc_of% hto, mulRightModules_fst, homOfVertex_curry_eq, Category.assoc,
      mulModules_toModule, ← mulNerve_end hc i, ← Category.assoc, ← Category.assoc]
    rw [← Category.assoc (lift _ (𝟙 rmNerve.{u}) ≫ prNerveMap)]
    refine congrArg (· ≫ mulNerve hc) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp only [Category.assoc, lift_fst, whiskerRight_fst, Category.comp_id,
        lift_fst_assoc, Category.id_comp, prModuleSlice]
    · simp only [Category.assoc, lift_snd, whiskerRight_snd, comp_const]
  refine ⟨(mulBimodules hc).app _ oneEdge, ?_, ?_, fun x => ?_⟩
  · rw [← SSet.δ_naturality_apply]
    exact hreg _
  · rw [← SSet.δ_naturality_apply]
    exact hreg _
  · have hev : rmNerve.{u} ◁ mulBimodules hc ≫
        bimoduleEval (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1) =
          prModuleSlice ▷ Δ[1] ≫ mulNerve hc := by
      rw [bimoduleEval, ← Category.assoc, ← uncurry_natural_left, reassoc_of% hto,
        mulRightModules_fst, uncurry_curry, mulModules_toModule]
    rw [bimoduleComponent]
    refine Eq.trans (congrArg (fun z => value z _ 0)
      ((congrArg (fun φ : rmNerve.{u} ⊗ Δ[1] ⟶ endTotal.{u} G =>
        φ.app (op ⦋1⦌) (rmNerve.{u}.σ 0 (rmVertex moduleRM), oneEdge)) hev).trans ?_))
      ((value_mulNerve_module hc (BM.pr (LM.ofColor .m) (RM.reverse.obj moduleRM))
        (by decide) (by decide) (by decide) _).trans (by simp))
    refine congrArg (fun z => (mulNerve hc).app (op ⦋1⦌)
      ((z, oneEdge) : (bmNerve.{u} ⊗ Δ[1] : SSet.{u}) _⦋1⦌)) ?_
    refine Eq.trans ?_ (congrArg (bmNerve.{u}.σ 0) (congrArg ULift.up (ComposableArrows.ext₀
      (F := (prModuleSlice.{u}.app _ (rmVertex moduleRM)).down) rfl)))
    refine Eq.trans ?_ (SSet.σ_naturality_apply prModuleSlice 0 (rmVertex moduleRM))
    rfl

end FoundationalLemmas.OverAlgebra

end
