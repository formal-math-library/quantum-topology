import Canon.Lemmas.InfinityCat.CommutativeModules.HornSimplex
import Canon.Lemmas.InfinityCat.CommutativeModules.SimplexMaps

/-!
# The initial part of a transport of modules

A module over the start of an edge of algebras and pointed finite sets gives values on the
semi-inert maps at the position `0`, and the algebras give values on null maps.  The arrows
between them are forced up to an inner anodyne extension.  This is the input from which a
transport is built by Kan extension (Lurie, *Higher algebra*, Theorem 3.4.4.3).

## Main definitions and results

* `InfinityCat.SemiInertOver.InitialPart`
* `InfinityCat.commutativeModules.edgeFamily_eq_toNerve`
* `InfinityCat.commutativeModules.exists_initialFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace SemiInertOver

variable {n : ℕ} (σ : ComposableArrows FinPtd.{u} n)

/-- The maps at the position `0` and the null ones. -/
abbrev InitialPart : Type u :=
  ObjectProperty.FullSubcategory fun a : SemiInertOver σ ↦ lev a = 0 ∨ IsNull a

end SemiInertOver

namespace commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}


/-- The chain of an edge is that of its module simplex. -/
theorem chain_edge (e : (commutativeModules q) _⦋1⦌) :
    CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm (edgeChain e) :=
  (SSet.yonedaEquiv.symm_apply_apply (CommutativeModuleSimplex.chain e)).symm

/-- The family of an edge is the map of its module simplex. -/
theorem edgeFamily_eq_toNerve (e : (commutativeModules q) _⦋1⦌) :
    edgeFamily q e = CommutativeModuleSimplex.toNerve e (chain_edge e) := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  obtain ⟨h, hv⟩ := value_map_eq (m := op ⦋1⦌) (k := m) e
    (stdSimplex.objEquiv ((SemiInertOver.toSimplex (edgeChain e)).app m z)).op
    ((nerveMap (SemiInertOver.toArrows (edgeChain e))).app m z) _
  refine Eq.trans hv (congrArg ((CommutativeModuleSimplex.map e).app m) (Subtype.ext ?_))
  exact Prod.ext (stdSimplex.ext _ _ fun _ ↦ rfl) rfl

/-- The algebras carry inert arrows at one position to coCartesian edges. -/
theorem isCoCartesianEdge_algebraPart {n : ℕ} {σ : ComposableArrows FinPtd.{u} n}
    (alg : (Δ[n] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}))
    {a b : SemiInertOver σ} (g : a ⟶ b) (hab : SemiInertOver.lev a = SemiInertOver.lev b)
    (hg : FinPtd.IsInert g.hom.right) :
    IsCoCartesianEdge q ((SemiInertOver.algebraPart alg).app _ (nerve.edgeMk g).edge) := by
  let t := (SemiInertOver.target σ).app _ (nerve.edgeMk g).edge
  let v : (Δ[n] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (SemiInertOver.lev a)
  have ev : (SemiInertOver.toSimplex σ).app _ (nerve.edgeMk g).edge =
      (Δ[n] : SSet.{u}).σ 0 v := by
    refine stdSimplex.ext _ _ fun k ↦ ?_
    fin_cases k
    · rfl
    · exact hab.symm
  have e : (SemiInertOver.algebraPart alg).app _ (nerve.edgeMk g).edge =
      (algebraSection q (alg.app _ v)).app _ t := by
    change (algebraEval q).app _ (alg.app _ ((SemiInertOver.toSimplex σ).app _ _), t) =
      (algebraEval q).app _ ((const (alg.app _ v) : NFin.{u} ⟶ _).app _ t, t)
    refine congrArg (fun w ↦ (algebraEval q).app _ (w, t)) ?_
    exact (congrArg (alg.app _) ev).trans ((NatTrans.naturality_apply alg _ v).trans (congrArg
      (fun β ↦ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).map β (alg.app _ v))
      (Quiver.Hom.unop_inj (Subsingleton.elim _ _))))
  rw [e]
  refine ((isOperadMap_algebraSection q (alg.app _ v)).2 t ⟨?_, isCoCartesianEdge_id t⟩).2
  exact hg

/-- **The initial part of a transport.**  A module over the start of an edge of algebras and
pointed sets gives a map on the maps at the position `0` and the null maps, with those values. -/
theorem exists_initialFamily [InnerFibration q] (x : (commutativeModules q) _⦋0⦌)
    (σ : ComposableArrows FinPtd.{u} 1)
    (alg : (Δ[1] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}))
    (hσ : NFin.{u}.δ 1 σ = (toFinPointed q).app _ x)
    (halg : stdSimplex.map (SimplexCategory.δ 1) ≫ alg = SSet.yonedaEquiv.symm
      ((toAlgebras q).app _ x)) :
    ∃ H : nerve (SemiInertOver.InitialPart σ) ⟶ C,
      H ≫ q = nerveMap (ObjectProperty.ι _) ≫ SemiInertOver.target σ ∧
      (∀ (a b : SemiInertOver.InitialPart σ) (g : a ⟶ b),
        SemiInertOver.lev a.obj = SemiInertOver.lev b.obj → FinPtd.IsInert g.hom.hom.right →
          IsCoCartesianEdge q (H.app _ (nerve.edgeMk g).edge)) ∧
      (∀ m (z : (nerve (SemiInertOver.InitialPart σ)).obj m),
        (∀ i, SemiInertOver.IsNull (((z : ComposableArrows _ m.unop.len).obj i).obj)) →
          H.app m z = (SemiInertOver.algebraPart alg).app m
            ((nerveMap (ObjectProperty.ι _)).app m z)) ∧
      ∀ m (z : (nerve (SemiInertOver.InitialPart σ)).obj m),
        (∀ i, SemiInertOver.lev (((z : ComposableArrows _ m.unop.len).obj i).obj) = 0) →
          ∀ h, H.app m z = value
            ((commutativeModules q).map (SimplexCategory.const m.unop ⦋0⦌ 0).op x)
            ((nerveMap (ObjectProperty.ι _ ⋙ SemiInertOver.toArrows σ)).app m z) h := by
  classical
  let arr : nerve (SemiInertOver σ × Fin 1) ⟶ semiInertArrows.{u} :=
    nerveMap (CategoryTheory.Prod.fst _ _ ⋙ SemiInertOver.toArrows σ)
  let A : (nerve (SemiInertOver σ × Fin 1)).Subcomplex :=
    KanExtension.within (fun a : SemiInertOver σ ↦ SemiInertOver.lev a = 0) 0
  let Nl := semiInertArrows.null.preimage arr
  let φ : (A : SSet.{u}) ⟶ commutativeModules q :=
    { app := fun m ↦ ↾fun _ ↦
        (commutativeModules q).map (SimplexCategory.const m.unop ⦋0⦌ 0).op x
      naturality := fun m m' α ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ by
        change (commutativeModules q).map (SimplexCategory.const m'.unop ⦋0⦌ 0).op x =
          (commutativeModules q).map α ((commutativeModules q).map
            (SimplexCategory.const m.unop ⦋0⦌ 0).op x)
        rw [← Functor.map_comp_apply]
        exact congrArg (fun β ↦ (commutativeModules q).map β x)
          (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) }
  have hφ : φ ≫ toFinPointed q = (A.ι ≫ arr) ≫ semiInertArrows.source := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine (NatTrans.naturality_apply (toFinPointed q) _ x).trans ?_
    rw [← hσ]
    have key : ∀ {a b a' b' : Fin 2} (g : a ⟶ b) (g' : a' ⟶ b'), a = a' → b = b' →
        HEq (σ.map g) (σ.map g') := by
      intro a b a' b' g g' ha hb
      subst ha hb
      rw [Subsingleton.elim g g']
    exact CategoryTheory.Functor.hext (fun i ↦ congrArg σ.obj (z.2 i).symm)
      fun i j f ↦ key _ _ (z.2 i).symm (z.2 j).symm
  have hle : SemiInertOver.hornPart σ 0 ≤ A ⊔ Nl := by
    rintro m z (⟨t, ht⟩ | h)
    · refine Or.inl fun i ↦ ?_
      by_contra hi
      exact ht i (Fin.eq_one_of_ne_zero _ hi) (Subsingleton.elim (α := Fin 1) _ _)
    · exact Or.inr h
  have hge : A ≤ SemiInertOver.hornPart σ 0 := fun m z hz ↦
    Or.inl ⟨0, fun i hi ↦ absurd ((hz i).symm.trans hi) zero_ne_one⟩
  let uN : (Nl : SSet.{u}) ⟶ C :=
    Nl.ι ≫ nerveMap (CategoryTheory.Prod.fst _ _) ≫ SemiInertOver.algebraPart alg
  have halgA : ∀ m z (hz : z ∈ A.obj m), (toAlgebras q).app m (φ.app m ⟨z, hz⟩) = alg.app m
      ((SemiInertOver.toSimplex σ).app m ((nerveMap (CategoryTheory.Prod.fst _ _)).app m z)) :=
    fun m z hz ↦ by
      refine (NatTrans.naturality_apply (toAlgebras q) _ x).trans ?_
      refine (congrArg (fun ψ ↦ ψ.app m (stdSimplex.objEquiv.symm
        (SimplexCategory.const m.unop ⦋0⦌ 0))) halg).symm.trans ?_
      exact congrArg (alg.app m) (stdSimplex.ext _ _ fun i ↦ (hz i).symm)
  obtain ⟨h, hhA, hhN⟩ := exists_glue A Nl (SemiInertOver.hornPart σ 0) hle
    (valueMap q φ (A.ι ≫ arr) hφ) uN fun m z hzA hzN ↦
      (value_of_mem_null (φ.app m ⟨z, hzA⟩) (arr.app m z) hzN _).trans
        (congrArg (fun a ↦ (algebraEval q).app m (a, semiInertArrows.target.app m (arr.app m z)))
          (halgA m z hzA))
  let D := SemiInertOver.hornInitialPart σ 0
  have sq : CommSq h (Subcomplex.homOfLE (le_sup_left : SemiInertOver.hornPart σ 0 ≤ D)) q
      (D.ι ≫ nerveMap (CategoryTheory.Prod.fst _ _) ≫ SemiInertOver.target σ) := ⟨by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ ↦ ?_
    rcases hle m hz with hzA | hzN
    · refine (congrArg (q.app m) (hhA m z hz hzA)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (valueMap_comp _ _ hφ) m) ⟨z, hzA⟩
    · refine (congrArg (q.app m) (hhN m z hz hzN)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (algebraEval_comp q) m) _⟩
  have := SemiInertOver.innerAnodyneExtensions_hornInitialPart (σ := σ) (k := 0) q
    (mem_innerFibrations q)
  let ψ : nerve (SemiInertOver.InitialPart σ) ⟶ (D : SSet.{u}) :=
    Subcomplex.lift (nerveMap (ObjectProperty.ι _ ⋙ Prod.sectL _ (0 : Fin (0 + 1)))) (by
      rintro m _ ⟨z, rfl⟩
      exact Or.inr fun i ↦ ((z : ComposableArrows _ _).obj i).property)
  have hlift : ∀ m (y : (SemiInertOver.hornPart σ 0 : SSet.{u}).obj m),
      sq.lift.app m ⟨y.1, Or.inl y.2⟩ = h.app m y :=
    fun m y ↦ ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m) y
  refine ⟨ψ ≫ sq.lift, (Category.assoc _ _ _).trans ((congrArg (ψ ≫ ·) sq.fac_right).trans rfl),
    ?_, ?_, ?_⟩
  · intro a b g hab hg
    let z : (nerve (SemiInertOver.InitialPart σ)) _⦋1⦌ := (nerve.edgeMk g).edge
    by_cases h₀ : SemiInertOver.lev a.obj = 0
    · have hz : (ψ.app _ z).1 ∈ A.obj (op ⦋1⦌) := fun i ↦ match i with
        | 0 => h₀
        | 1 => hab.symm.trans h₀
      refine (congrArg (IsCoCartesianEdge q)
        ((hlift _ ⟨_, hge _ hz⟩).trans (hhA _ _ (hge _ hz) hz))).mpr ?_
      have e : φ.app _ ⟨(ψ.app _ z).1, hz⟩ = (commutativeModules q).σ 0 x :=
        congrArg (fun β ↦ (commutativeModules q).map β x)
          (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
      refine (congrArg (IsCoCartesianEdge q) (value_congr e rfl _)).mpr ?_
      refine isCoCartesianEdge_value _ _ ?_ _
      exact hg
    · have hna : SemiInertOver.IsNull a.obj := a.property.resolve_left h₀
      have hnb : SemiInertOver.IsNull b.obj := b.property.resolve_left (hab ▸ h₀)
      have hz : (ψ.app _ z).1 ∈ Nl.obj (op ⦋1⦌) := fun i ↦ match i with
        | 0 => hna
        | 1 => hnb
      refine (congrArg (IsCoCartesianEdge q)
        ((hlift _ ⟨_, Or.inr hz⟩).trans (hhN _ _ (Or.inr hz) hz))).mpr ?_
      let v : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (SemiInertOver.lev a.obj)
      have e : (nerveMap (ObjectProperty.ι _ ⋙ Prod.sectL _ (0 : Fin (0 + 1)) ⋙
          CategoryTheory.Prod.fst _ _)).app (op ⦋1⦌) z = (nerve.edgeMk g.hom).edge :=
        ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
      change IsCoCartesianEdge q ((SemiInertOver.algebraPart alg).app _ ((nerveMap
        (ObjectProperty.ι _ ⋙ Prod.sectL _ (0 : Fin (0 + 1)) ⋙
          CategoryTheory.Prod.fst _ _)).app (op ⦋1⦌) z))
      rw [e]
      refine isCoCartesianEdge_algebraPart alg g.hom hab ?_
      exact hg
  · intro m z hz
    have hz' : (ψ.app m z).1 ∈ Nl.obj m := hz
    exact (hlift m ⟨_, Or.inr hz'⟩).trans (hhN m _ (Or.inr hz') hz')
  · intro m z hz hh
    have hz' : (ψ.app m z).1 ∈ A.obj m := hz
    exact (hlift m ⟨_, hge m hz'⟩).trans (hhA m _ (hge m hz') hz')

end commutativeModules

end InfinityCat
