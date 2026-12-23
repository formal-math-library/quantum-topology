import Canon.Lemmas.InfinityCat.CommutativeModules.InitialFamily

/-!
# Edges of modules from extensions of the initial part

A module over the start of an edge of algebras and pointed finite sets gives a family on the maps at
the position `0` and the null maps.  An extension of this family to all semi-inert maps which keeps
inert arrows is the family of an edge of modules over the given edge.

## Main results

* `InfinityCat.commutativeModules.exists_edge_of_extension`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- **An extension of the initial part is the family of an edge** of modules. -/
theorem exists_edge_of_extension [InnerFibration q] (x : (commutativeModules q) _⦋0⦌)
    (a : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋1⦌) (σ : ComposableArrows FinPtd.{u} 1)
    (ha : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).δ 1 a = (toAlgebras q).app _ x)
    (hσ : NFin.{u}.δ 1 σ = (toFinPointed q).app _ x) {P : (nerve (SemiInertOver σ) ⟶ C) → Prop}
    (h : ∀ H : nerve (SemiInertOver.InitialPart σ) ⟶ C,
      H ≫ q = nerveMap (ObjectProperty.ι _) ≫ SemiInertOver.target σ →
      (∀ (a b : SemiInertOver.InitialPart σ) (g : a ⟶ b),
        SemiInertOver.lev a.obj = SemiInertOver.lev b.obj → FinPtd.IsInert g.hom.hom.right →
          IsCoCartesianEdge q (H.app _ (nerve.edgeMk g).edge)) →
      (∀ m (z : (nerve (SemiInertOver.InitialPart σ)).obj m),
        (∀ i, SemiInertOver.IsNull (((z : ComposableArrows _ m.unop.len).obj i).obj)) →
          H.app m z = (SemiInertOver.algebraPart (SSet.yonedaEquiv.symm a)).app m
            ((nerveMap (ObjectProperty.ι _)).app m z)) →
      ∃ G, SemiInertOver.IsInertPreserving σ q G ∧ P G ∧
        nerveMap (ObjectProperty.ι _) ≫ G = H) :
    ∃ e : (commutativeModules q) _⦋1⦌, (commutativeModules q).δ 1 e = x ∧
      (toAlgebras q).app _ e = a ∧
      ∃ he : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm σ,
        P (CommutativeModuleSimplex.toNerve e he) := by
  let alg : (Δ[1] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    SSet.yonedaEquiv.symm a
  have halg : stdSimplex.map (SimplexCategory.δ 1) ≫ alg =
      SSet.yonedaEquiv.symm ((toAlgebras q).app _ x) := by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_naturality _ _).symm.trans ?_)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact ha
  obtain ⟨H, hHq, hHinert, hHnull, hHzero⟩ := exists_initialFamily x σ alg hσ halg
  obtain ⟨G, hG, hGP, hGH⟩ := h H hHq hHinert hHnull
  have hGH' : ∀ m (z : (nerve (SemiInertOver.InitialPart σ)).obj m),
      G.app m ((nerveMap (ObjectProperty.ι _)).app m z) = H.app m z :=
    fun m z ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hGH m) z
  let e : (commutativeModules q) _⦋1⦌ := CommutativeModuleSimplex.ofNerve alg G hG fun m z hz ↦ by
    let z' : ComposableArrows (SemiInertOver.InitialPart σ) m.unop.len :=
      ObjectProperty.lift _ (z : ComposableArrows (SemiInertOver σ) m.unop.len)
        fun i ↦ Or.inr (hz i)
    exact (hGH' m z').trans (hHnull m z' hz)
  have hech : CommutativeModuleSimplex.chain e = SSet.yonedaEquiv.symm σ := rfl
  have hGe : CommutativeModuleSimplex.toNerve e hech = G :=
    CommutativeModuleSimplex.toNerve_ofNerve _ _ _ _
  refine ⟨e, ?_, SSet.yonedaEquiv.apply_symm_apply a, hech, hGe ▸ hGP⟩
  let τ : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 1
  have hx : CommutativeModuleSimplex.chain x =
      SSet.yonedaEquiv.symm (τ.toOrderHom.monotone.functor ⋙ σ) := by
    refine ((SSet.yonedaEquiv.symm_apply_apply _).symm.trans ?_)
    exact congrArg SSet.yonedaEquiv.symm hσ.symm
  refine CommutativeModuleSimplex.eq_of_toNerve_eq (CommutativeModuleSimplex.chain_map e hech τ)
    hx ?_ ?_
  · exact halg.trans (SSet.yonedaEquiv.symm_apply_apply _)
  refine (CommutativeModuleSimplex.toNerve_map e hech τ).trans ?_
  rw [hGe]
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  let z₁ : ComposableArrows (SemiInertOver σ) m.unop.len :=
    (nerveMap (SemiInertOver.reindex σ τ.toOrderHom)).app m z
  have hz : ∀ i, SemiInertOver.lev (z₁.obj i) = 0 := fun i ↦ by
    change τ.toOrderHom (SemiInertOver.lev _) = 0
    rw [Subsingleton.elim (α := Fin 1) (SemiInertOver.lev _) 0]
    rfl
  let z' : ComposableArrows (SemiInertOver.InitialPart σ) m.unop.len :=
    ObjectProperty.lift _ z₁ fun i ↦ Or.inl (hz i)
  refine (hGH' m z').trans ?_
  have hh : (toFinPointed q).app m
      ((commutativeModules q).map (SimplexCategory.const m.unop ⦋0⦌ 0).op x) =
        semiInertArrows.source.app m
          ((nerveMap (ObjectProperty.ι _ ⋙ SemiInertOver.toArrows σ)).app m z') := by
    refine (NatTrans.naturality_apply (toFinPointed q) _ x).trans ?_
    rw [← hσ]
    have key : ∀ {a b a' b' : Fin 2} (g : a ⟶ b) (g' : a' ⟶ b'), a = a' → b = b' →
        HEq (σ.map g) (σ.map g') := by
      intro a b a' b' g g' ha hb
      subst ha hb
      rw [Subsingleton.elim g g']
    exact CategoryTheory.Functor.hext (fun i ↦ congrArg σ.obj (hz i).symm)
      fun i j f ↦ key _ _ (hz i).symm (hz j).symm
  refine (hHzero m z' hz hh).trans ?_
  obtain ⟨h', hv⟩ := value_map_eq (m := op ⦋0⦌) (k := m) x
    (SimplexCategory.const m.unop ⦋0⦌ 0).op _ hh
  refine hv.trans (congrArg ((CommutativeModuleSimplex.map x).app m) (Subtype.ext ?_))
  exact Prod.ext (stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _) rfl

end InfinityCat.commutativeModules
