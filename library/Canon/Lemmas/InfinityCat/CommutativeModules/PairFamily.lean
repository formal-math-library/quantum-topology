import Canon.Lemmas.InfinityCat.CommutativeModules.ProjInner

/-!
# Maps to modules as maps on semi-inert maps

A map `K ⟶ Mod(C)^⊗` over given algebras and pointed finite sets is a map on the semi-inert maps
out of the pointed sets of `K` that is given by the algebras on null maps and sends inert arrows
at each vertex to coCartesian edges (Lurie, *Higher algebra*, Construction 3.3.3.1).

## Main results

* `InfinityCat.commutativeModules.exists_ofPairs`
* `InfinityCat.commutativeModules.hom_ext_value`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {K : SSet.{u}}

/-- **A map on semi-inert maps gives a map to modules.** -/
theorem exists_ofPairs (c : K ⟶ NFin.{u})
    (a : K ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}))
    (H : (matchedPairs c semiInertArrows.source : SSet.{u}) ⟶ C)
    (hH : H ≫ q = (matchedPairs c semiInertArrows.source).ι ≫ snd _ _ ≫ semiInertArrows.target)
    (hnull : ∀ d (p : (matchedPairs c semiInertArrows.source : SSet.{u}).obj d),
      p.1.2 ∈ semiInertArrows.null.obj d →
        H.app d p = (algebraEval q).app d (a.app d p.1.1, semiInertArrows.target.app d p.1.2))
    (hinert : ∀ (t : K _⦋0⦌) (p : (matchedPairs c semiInertArrows.source : SSet.{u}) _⦋1⦌),
      p.1.1 = K.σ 0 t → NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
        IsCoCartesianEdge q (H.app _ p)) :
    ∃ φ : K ⟶ commutativeModules q, φ ≫ toFinPointed q = c ∧ φ ≫ toAlgebras q = a ∧
      ∀ d (k : K.obj d) (s : semiInertArrows.{u}.obj d) hx hp,
        value (φ.app d k) s hx = H.app d ⟨(k, s), hp⟩ := by
  let x : ∀ (d : SimplexCategoryᵒᵖ) (k : K.obj d), CommutativeModuleSimplex q d.unop := fun d k ↦
    { chain := SSet.yonedaEquiv.symm (k : K.obj (op d.unop)) ≫ c
      algebra := SSet.yonedaEquiv.symm (k : K.obj (op d.unop)) ≫ a
      map := matchedPairs.map (SSet.yonedaEquiv.symm (k : K.obj (op d.unop))) c
          semiInertArrows.source ≫ H
      map_proj := by rw [Category.assoc, hH]; rfl
      map_null := fun Δ p hp ↦ hnull Δ _ hp
      map_inert := fun v p hv hp ↦
        hinert ((SSet.yonedaEquiv.symm (k : K.obj (op d.unop))).app _ v) _
          ((congrArg ((SSet.yonedaEquiv.symm (k : K.obj (op d.unop))).app _) hv).trans
            (NatTrans.naturality_apply (SSet.yonedaEquiv.symm (k : K.obj (op d.unop)))
              (SimplexCategory.σ 0).op v)) hp }
  let φ : K ⟶ commutativeModules q :=
    { app := fun d ↦ ↾(x d)
      naturality := fun d d' α ↦ by
        refine ConcreteCategory.hom_ext _ _ fun k ↦ ?_
        have e : (SSet.yonedaEquiv.symm (K.map α k) : stdSimplex.obj d'.unop ⟶ K) =
            stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm k := by
          apply SSet.yonedaEquiv.injective
          rw [← SSet.yonedaEquiv_naturality]
          simp
        refine CommutativeModuleSimplex.ext ?_ ?_ fun Δ p p' h ↦ ?_
        · exact (congrArg (· ≫ c) e).trans (Category.assoc _ _ _)
        · exact (congrArg (· ≫ a) e).trans (Category.assoc _ _ _)
        · refine congrArg (H.app Δ) (Subtype.ext (Prod.ext ?_ (congrArg Prod.snd h :)))
          exact (congrArg (fun φ : stdSimplex.obj d'.unop ⟶ K ↦ φ.app Δ p.1.1) e).trans
            (congrArg (fun z ↦ (SSet.yonedaEquiv.symm k : stdSimplex.obj d.unop ⟶ K).app Δ
              ((stdSimplex.map α.unop).app Δ z.1)) h) }
  refine ⟨φ, ?_, ?_, fun d k s hx hp ↦ ?_⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm k ≫ c) = c.app d k
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm k ≫ a) = a.app d k
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · refine congrArg (H.app d) (Subtype.ext (Prod.ext ?_ rfl))
    exact SSet.yonedaEquiv.apply_symm_apply k

/-- Maps to modules with the same pointed sets, algebras and values are equal. -/
theorem hom_ext_value {φ ψ : K ⟶ commutativeModules q}
    (h₁ : φ ≫ toFinPointed q = ψ ≫ toFinPointed q) (h₂ : φ ≫ toAlgebras q = ψ ≫ toAlgebras q)
    (h : ∀ d (k : K.obj d) s hx hy, value (φ.app d k) s hx = value (ψ.app d k) s hy) : φ = ψ := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_
  change φ.app d k = ψ.app d k
  refine eq_of_value_eq (congrArg (fun f ↦ f.app d k) h₁) (congrArg (fun f ↦ f.app d k) h₂)
      fun e α s hx hy ↦ ?_
  have hx' := (congrArg ((toFinPointed q).app e) (NatTrans.naturality_apply φ α k)).trans hx
  have hy' := (congrArg ((toFinPointed q).app e) (NatTrans.naturality_apply ψ α k)).trans hy
  have e₁ := value_congr (s := s) (NatTrans.naturality_apply φ α k).symm rfl hx
  have e₃ := value_congr (s := s) (NatTrans.naturality_apply ψ α k) rfl hy'
  rw [e₁, h e (K.map α k) s hx' hy', e₃]

end InfinityCat.commutativeModules
