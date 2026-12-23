import Canon.Lemmas.InfinityCat.CommutativeModules.Admissible
import Canon.Lemmas.InfinityCat.CommutativeModules.OverNerve

/-!
# Module simplices as maps on the nerve of semi-inert maps

A simplex of modules over commutative algebras whose chain of pointed finite sets is `σ` is a
simplex of algebras together with a map on the nerve of the semi-inert maps over `σ` which is
given by the algebras on null maps and preserves inert arrows at each position.  Faces and
degeneracies correspond to restriction along the reindexing of the positions.

## Main definitions

* `InfinityCat.SemiInertOver.reindex`
* `InfinityCat.CommutativeModuleSimplex.toNerve`, `InfinityCat.CommutativeModuleSimplex.ofNerve`

## Main results

* `InfinityCat.CommutativeModuleSimplex.toNerve_ofNerve`
* `InfinityCat.CommutativeModuleSimplex.eq_of_toNerve_eq`
* `InfinityCat.CommutativeModuleSimplex.toNerve_map`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace SemiInertOver

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u} n}

variable (σ) in
/-- The semi-inert maps over a reindexed chain, as semi-inert maps over the chain. -/
def reindex {m : ℕ} (τ : Fin (m + 1) →o Fin (n + 1)) :
    SemiInertOver (τ.monotone.functor ⋙ σ) ⥤ SemiInertOver σ where
  obj a := ⟨{ left := τ a.obj.left, right := a.obj.right, hom := a.obj.hom }, a.property⟩
  map g := ObjectProperty.homMk
    { left := homOfLE (τ.monotone (leOfHom g.hom.left))
      right := g.hom.right
      w := g.hom.w }

/-- The algebras' part of a map on semi-inert maps: the algebra at the position, evaluated at the
target. -/
noncomputable def algebraPart {C : SSet.{u}} {q : C ⟶ NFin.{u}}
    (alg : (Δ[n] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})) :
    nerve (SemiInertOver σ) ⟶ C :=
  lift (toSimplex σ ≫ alg) (target σ) ≫ algebraEval q

end SemiInertOver

open SemiInertOver

namespace CommutativeModuleSimplex

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {n : ℕ} {σ : ComposableArrows FinPtd.{u} n}

/-- The map on the nerve of semi-inert maps of a module simplex. -/
noncomputable def toNerve (x : CommutativeModuleSimplex q ⦋n⦌)
    (h : x.chain = SSet.yonedaEquiv.symm σ) : nerve (SemiInertOver σ) ⟶ C :=
  toDomain σ ≫ Subcomplex.homOfLE (le_of_eq (congrArg (matchedPairs · semiInertArrows.source)
    h.symm)) ≫ x.map

variable (x : CommutativeModuleSimplex q ⦋n⦌) (h : x.chain = SSet.yonedaEquiv.symm σ)

/-- On null maps the map of a module simplex is given by the algebras. -/
theorem toNerve_of_isNull {m : SimplexCategoryᵒᵖ} (z : (nerve (SemiInertOver σ)).obj m)
    (hz : ∀ t, IsNull ((z : ComposableArrows (SemiInertOver σ) m.unop.len).obj t)) :
    (x.toNerve h).app m z = (algebraPart x.algebra).app m z :=
  x.map_null m _ hz

/-- The map of a module simplex lies over the targets and preserves inert arrows. -/
theorem isInertPreserving_toNerve : IsInertPreserving σ q (x.toNerve h) := by
  refine ⟨?_, fun a b g e hg ↦ ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app x.map_proj m) _
  · refine x.map_inert (stdSimplex.obj₀Equiv.symm (lev a)) _ ?_ hg
    refine stdSimplex.ext _ _ fun k ↦ ?_
    fin_cases k
    · rfl
    · exact e.symm

/-- A module simplex from algebras and a map on the nerve of semi-inert maps. -/
noncomputable def ofNerve
    (alg : (Δ[n] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}))
    (G : nerve (SemiInertOver σ) ⟶ C) (hG : IsInertPreserving σ q G)
    (hnull : ∀ m (z : (nerve (SemiInertOver σ)).obj m),
      (∀ t, IsNull ((z : ComposableArrows (SemiInertOver σ) m.unop.len).obj t)) →
        G.app m z = (algebraPart alg).app m z) :
    CommutativeModuleSimplex q ⦋n⦌ where
  chain := SSet.yonedaEquiv.symm σ
  algebra := alg
  map := ofDomain σ ≫ G
  map_proj := by
    rw [Category.assoc, hG.1]
    exact (Category.assoc (ofDomain σ) (nerveMap (toArrows σ)) semiInertArrows.target).symm.trans
      ((congrArg (· ≫ semiInertArrows.target) (ofDomain_toArrows σ)).trans (Category.assoc _ _ _))
  map_null m p hp := by
    have e₁ : (toSimplex σ).app m ((ofDomain σ).app m p) = p.1.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ofDomain_toSimplex σ) m) p
    have e₂ : (nerveMap (toArrows σ)).app m ((ofDomain σ).app m p) = p.1.2 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ofDomain_toArrows σ) m) p
    refine (hnull m ((ofDomain σ).app m p) ((congrArg (· ∈ semiInertArrows.null.obj m) e₂).mpr hp :)).trans ?_
    exact (congrArg₂ (fun a b ↦ (algebraEval q).app m (a, semiInertArrows.target.app m b))
      (congrArg (alg.app m) e₁) e₂ :)
  map_inert v p hv hp := by
    have e₁ : (toSimplex σ).app _ ((ofDomain σ).app _ p) = p.1.1 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ofDomain_toSimplex σ) _) p
    have e₂ : (nerveMap (toArrows σ)).app _ ((ofDomain σ).app _ p) = p.1.2 :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (ofDomain_toArrows σ) _) p
    change IsCoCartesianEdge q (G.app _ ((ofDomain σ).app _ p))
    rw [← e₂] at hp
    rw [hv] at e₁
    revert hp e₁
    generalize (ofDomain σ).app _ p = z
    intro hp e₁
    obtain ⟨a, b, g, rfl⟩ := ComposableArrows.mk₁_surjective z
    refine hG.2 a b g ?_ hp
    exact (congrArg (stdSimplex.asOrderHom · 0) e₁).trans
      (congrArg (stdSimplex.asOrderHom · 1) e₁).symm

/-- The map of the simplex given by algebras and a map is that map. -/
theorem toNerve_ofNerve (alg : (Δ[n] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}))
    (G : nerve (SemiInertOver σ) ⟶ C) (hG : IsInertPreserving σ q G)
    (hnull : ∀ m (z : (nerve (SemiInertOver σ)).obj m),
      (∀ t, IsNull ((z : ComposableArrows (SemiInertOver σ) m.unop.len).obj t)) →
        G.app m z = (algebraPart alg).app m z) :
    (ofNerve alg G hG hnull).toNerve rfl = G :=
  SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    (congrArg (G.app m)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (toDomain_ofDomain σ) m) z) :)

/-- Every value of a module simplex is one of its map on the nerve. -/
theorem exists_toNerve_eq {m : SimplexCategoryᵒᵖ}
    (p : (matchedPairs x.chain semiInertArrows.source : SSet.{u}).obj m) :
    ∃ z, ((toDomain σ).app m z).1 = p.1 ∧ x.map.app m p = (x.toNerve h).app m z := by
  obtain ⟨z, hz⟩ : ∃ z, ((toDomain σ).app m z).1 = p.1 := by
    have hp : (SSet.yonedaEquiv.symm σ : Δ[n] ⟶ NFin.{u}).app m p.1.1 =
        semiInertArrows.source.app m p.1.2 :=
      h ▸ (show x.chain.app m p.1.1 = semiInertArrows.source.app m p.1.2 from p.2)
    let p₀ : (matchedPairs (SSet.yonedaEquiv.symm σ : Δ[n] ⟶ NFin.{u})
        semiInertArrows.source : SSet.{u}).obj m := ⟨p.1, hp⟩
    have e : (ofDomain σ ≫ toDomain σ).app m p₀ = p₀ := by rw [ofDomain_toDomain]; rfl
    exact ⟨(ofDomain σ).app m p₀, congrArg Subtype.val e⟩
  exact ⟨z, hz, congrArg (x.map.app m) (Subtype.ext hz.symm)⟩

/-- Module simplices with the same chain, algebras and map on semi-inert maps are equal. -/
theorem eq_of_toNerve_eq {x y : CommutativeModuleSimplex q ⦋n⦌}
    (hx : x.chain = SSet.yonedaEquiv.symm σ) (hy : y.chain = SSet.yonedaEquiv.symm σ)
    (ha : x.algebra = y.algebra) (h : x.toNerve hx = y.toNerve hy) : x = y := by
  refine CommutativeModuleSimplex.ext (hx.trans hy.symm) ha fun m p p' hp ↦ ?_
  obtain ⟨z, hz⟩ := exists_toNerve_eq x hx p
  obtain ⟨z', hz'⟩ := exists_toNerve_eq y hy p'
  have hzz' : z = z' := by
    have := congrArg ((ofDomain σ).app m) (Subtype.ext (hz.1.trans (hp.trans hz'.1.symm)) :
      (toDomain σ).app m z = (toDomain σ).app m z')
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app (toDomain_ofDomain σ) m)
    exact (e z).symm.trans (this.trans (e z'))
  rw [hz.2, hz'.2, h, hzz']

include h in
/-- The chain of a face or degeneracy is the reindexed chain. -/
theorem chain_map {m : ℕ} (τ : ⦋m⦌ ⟶ ⦋n⦌) :
    CommutativeModuleSimplex.chain ((commutativeModules q).map τ.op x) =
      SSet.yonedaEquiv.symm (τ.toOrderHom.monotone.functor ⋙ σ) := by
  refine SSet.yonedaEquiv.injective (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋m⦌))
    ((stdSimplex.map τ).app _ (stdSimplex.objEquiv.symm (𝟙 _)))).trans ?_
  rfl

/-- Faces and degeneracies restrict along the reindexing. -/
theorem toNerve_map {m : ℕ} (τ : ⦋m⦌ ⟶ ⦋n⦌) :
    CommutativeModuleSimplex.toNerve ((commutativeModules q).map τ.op x) (chain_map x h τ) =
      nerveMap (reindex σ τ.toOrderHom) ≫ x.toNerve h := by
  refine SSet.hom_ext fun k ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  refine congrArg (x.map.app k) (Subtype.ext (Prod.ext ?_ rfl))
  exact stdSimplex.ext _ _ fun _ ↦ rfl

end CommutativeModuleSimplex

end InfinityCat
