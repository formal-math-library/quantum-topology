import Canon.HigherCat.LoopGamma
import Canon.Lemmas.FurtherProofs.WittPowers.Basic

/-!
# The arrows between two families of objects

Let `X` be an (n+1)-uple simplicial space and let `σ` and `τ` be two maps from a simplicial set
`S` to its space of objects. The arrows from `σ` to `τ` form an n-uple simplicial space over `S`,
whose fibre over a vertex `s` is the space of arrows from `σ s` to `τ s`. For a functor `D` from
Segal's category `Γ` and two maps from a functor `Q` out of `Γ` to the spaces of objects of `D`
these are the values of a functor out of `Γ`.

## Main definitions

* `FurtherProofs.RelativeLoops.arrowsOver σ τ`: the arrows from the family `σ` to the
  family `τ`.
* `FurtherProofs.RelativeLoops.arrowsOverMap`: their functoriality.
* `FurtherProofs.RelativeLoops.arrowsGamma σ τ`: the functor out of `Γ`.
* `FurtherProofs.RelativeLoops.relativeLoops φ`: all arrows between the objects given by `φ`.
* `FurtherProofs.RelativeLoops.ofLoop`: the looping of `D` at its unit as a part of them.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat NUpleSimplicialSpace WittPowers

section Arrows

variable {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} (n + 1)} {S T U : SSet.{u}}

/-- A map `σ` from a simplicial set to the space of objects of `X`, followed by the degeneracies
to all the levels `X_{0, k}`. -/
def family (σ : S ⟶ X.obj (op (zeroIndex (n + 1)))) :
    (Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj S ⟶ X.curry _⦋0⦌ where
  app k := σ ≫ X.map (toZero ((consFunctor n).obj (⦋0⦌, k.unop))).op
  naturality k k' φ := by
    have h : toZero ((consFunctor n).obj (⦋0⦌, k'.unop)) =
        (consFunctor n).map ((𝟙 ⦋0⦌, φ.unop) :
          ((⦋0⦌, k'.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋0⦌, k.unop)) ≫
        toZero ((consFunctor n).obj (⦋0⦌, k.unop)) := hom_zeroIndex_ext _ _
    refine (Category.id_comp _).trans ?_
    rw [h, op_comp, X.map_comp]
    exact (Category.assoc _ _ _).symm

/-- A map of (n+1)-uple simplicial spaces carries the degeneracies of a family of objects to
those of its image. -/
theorem family_comp_curryMap (f : X ⟶ Y) (s : S ⟶ T) {σ : S ⟶ X.obj (op (zeroIndex (n + 1)))}
    {σ' : T ⟶ Y.obj (op (zeroIndex (n + 1)))} (h : σ ≫ f.app (op (zeroIndex (n + 1))) = s ≫ σ') :
    family σ ≫ (curryMap f).app (op ⦋0⦌) = (Functor.const _).map s ≫ family σ' := by
  ext k : 2
  exact (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (f.naturality _)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans (Category.assoc _ _ _))))

/-- The n-uple simplicial space of arrows from the family `σ` to the family `τ` of objects of
`X`: its level `k` is the homotopy fibre product of `X_{1, k}` and the source of the two families
over `X_{0, k} × X_{0, k}`. -/
noncomputable def arrowsOver (σ τ : S ⟶ X.obj (op (zeroIndex (n + 1)))) :
    NUpleSimplicialSpace.{u} n :=
  hoPullbackFunctor
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (lift (family σ) (family τ))

/-- The map of spaces of arrows between families induced by a map of (n+1)-uple simplicial
spaces and a compatible map of the sources of the families. -/
noncomputable def arrowsOverMap (f : X ⟶ Y) (s : S ⟶ T)
    {σ τ : S ⟶ X.obj (op (zeroIndex (n + 1)))} {σ' τ' : T ⟶ Y.obj (op (zeroIndex (n + 1)))}
    (hσ : σ ≫ f.app (op (zeroIndex (n + 1))) = s ≫ σ')
    (hτ : τ ≫ f.app (op (zeroIndex (n + 1))) = s ≫ τ') : arrowsOver σ τ ⟶ arrowsOver σ' τ' :=
  hoPullbackFunctor.map ((curryMap f).app (op ⦋1⦌)) ((Functor.const _).map s)
    ((curryMap f).app (op ⦋0⦌) ⊗ₘ (curryMap f).app (op ⦋0⦌))
    (by ext : 1 <;> simp)
    (by ext : 1 <;> simp [family_comp_curryMap f s hσ, family_comp_curryMap f s hτ])

/-- The induced map depends only on the two maps. -/
theorem arrowsOverMap_congr {f g : X ⟶ Y} {s t : S ⟶ T}
    {σ τ : S ⟶ X.obj (op (zeroIndex (n + 1)))} {σ' τ' : T ⟶ Y.obj (op (zeroIndex (n + 1)))}
    (hfg : f = g) (hst : s = t) (hσ : σ ≫ f.app (op (zeroIndex (n + 1))) = s ≫ σ')
    (hτ : τ ≫ f.app (op (zeroIndex (n + 1))) = s ≫ τ')
    (hσ' : σ ≫ g.app (op (zeroIndex (n + 1))) = t ≫ σ')
    (hτ' : τ ≫ g.app (op (zeroIndex (n + 1))) = t ≫ τ') :
    arrowsOverMap f s hσ hτ = arrowsOverMap g t hσ' hτ' := by
  subst hfg hst
  rfl

/-- The identity maps induce the identity map. -/
theorem arrowsOverMap_id (σ τ : S ⟶ X.obj (op (zeroIndex (n + 1))))
    (hσ : σ ≫ (𝟙 X : X ⟶ X).app (op (zeroIndex (n + 1))) = 𝟙 S ≫ σ)
    (hτ : τ ≫ (𝟙 X : X ⟶ X).app (op (zeroIndex (n + 1))) = 𝟙 S ≫ τ) :
    arrowsOverMap (𝟙 X) (𝟙 S) hσ hτ = 𝟙 (arrowsOver σ τ) := by
  ext k : 2
  dsimp only [arrowsOverMap, hoPullbackFunctor.map]
  have h := hoPullback.map_id
    (f := (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k)
    (g := (lift (family σ) (family τ)).app k)
  refine Eq.trans ?_ h
  congr 1

/-- Compatible maps of families compose. -/
theorem arrowsOver_aux (f : X ⟶ Y) (g : Y ⟶ Z) (s : S ⟶ T) (t : T ⟶ U)
    {σ : S ⟶ X.obj (op (zeroIndex (n + 1)))} {σ' : T ⟶ Y.obj (op (zeroIndex (n + 1)))}
    {σ'' : U ⟶ Z.obj (op (zeroIndex (n + 1)))}
    (hσ : σ ≫ f.app (op (zeroIndex (n + 1))) = s ≫ σ')
    (hσ' : σ' ≫ g.app (op (zeroIndex (n + 1))) = t ≫ σ'') :
    σ ≫ (f ≫ g).app (op (zeroIndex (n + 1))) = (s ≫ t) ≫ σ'' := by
  rw [NatTrans.comp_app, ← Category.assoc, hσ, Category.assoc, hσ', Category.assoc]

/-- Composites induce composites. -/
theorem arrowsOverMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (s : S ⟶ T) (t : T ⟶ U)
    {σ τ : S ⟶ X.obj (op (zeroIndex (n + 1)))} {σ' τ' : T ⟶ Y.obj (op (zeroIndex (n + 1)))}
    {σ'' τ'' : U ⟶ Z.obj (op (zeroIndex (n + 1)))}
    (hσ : σ ≫ f.app (op (zeroIndex (n + 1))) = s ≫ σ')
    (hτ : τ ≫ f.app (op (zeroIndex (n + 1))) = s ≫ τ')
    (hσ' : σ' ≫ g.app (op (zeroIndex (n + 1))) = t ≫ σ'')
    (hτ' : τ' ≫ g.app (op (zeroIndex (n + 1))) = t ≫ τ'')
    (h : σ ≫ (f ≫ g).app (op (zeroIndex (n + 1))) = (s ≫ t) ≫ σ'')
    (h' : τ ≫ (f ≫ g).app (op (zeroIndex (n + 1))) = (s ≫ t) ≫ τ'') :
    arrowsOverMap (f ≫ g) (s ≫ t) h h' = arrowsOverMap f s hσ hτ ≫ arrowsOverMap g t hσ' hτ' := by
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  apply hoPullbackFunctor.map_congr
  · rw [curryMap_comp]; rfl
  · exact (Functor.const _).map_comp s t
  · rw [curryMap_comp]
    ext : 1 <;> simp

/-- The degenerate images of an object of a family are those of the family. -/
theorem objPoint_eq_const_comp_family (σ : S ⟶ X.obj (op (zeroIndex (n + 1)))) (s : S _⦋0⦌) :
    X.objPoint (σ.app (op ⦋0⦌) s) = (Functor.const _).map (SSet.const s) ≫ family σ := by
  ext k : 2
  exact (SSet.const_comp s ((family σ).app k)).symm

/-- The arrows from `x` to `y`, where `x` and `y` are the values of the families `σ` and `τ` at
one vertex `s`, as arrows from `σ` to `τ`. -/
noncomputable def fibreHom (σ τ : S ⟶ X.obj (op (zeroIndex (n + 1)))) (s : S _⦋0⦌) {x y : X.Obj}
    (hx : σ.app (op ⦋0⦌) s = x) (hy : τ.app (op ⦋0⦌) s = y) :
    X.homSpace x y ⟶ arrowsOver σ τ :=
  hoPullbackFunctor.map (𝟙 _) ((Functor.const _).map (SSet.const s)) (𝟙 _)
    ((Category.comp_id _).trans (Category.id_comp _).symm) (by
      subst hx hy
      rw [Category.comp_id, comp_lift, objPoint_eq_const_comp_family,
        objPoint_eq_const_comp_family])

/-- The inclusions of the arrows over a vertex are natural. -/
theorem homSpaceMapOfEq_comp_fibreHom (f : X ⟶ Y) (k : S ⟶ T)
    {σ τ : S ⟶ X.obj (op (zeroIndex (n + 1)))} {σ' τ' : T ⟶ Y.obj (op (zeroIndex (n + 1)))}
    (hσ : σ ≫ f.app (op (zeroIndex (n + 1))) = k ≫ σ')
    (hτ : τ ≫ f.app (op (zeroIndex (n + 1))) = k ≫ τ') (s : S _⦋0⦌) {t : T _⦋0⦌}
    (ht : k.app (op ⦋0⦌) s = t) {x y : X.Obj} {x' y' : Y.Obj}
    (hx : σ.app (op ⦋0⦌) s = x) (hy : τ.app (op ⦋0⦌) s = y) (hx' : σ'.app (op ⦋0⦌) t = x')
    (hy' : τ'.app (op ⦋0⦌) t = y') (hf : objMap f x = x') (hf' : objMap f y = y') :
    homSpaceMapOfEq f hf hf' ≫ fibreHom σ' τ' t hx' hy' =
      fibreHom σ τ s hx hy ≫ arrowsOverMap f k hσ hτ := by
  subst ht
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  apply hoPullbackFunctor.map_congr
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine (Category.id_comp _).trans ?_
    rw [← Functor.map_comp, SSet.const_comp]
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end Arrows

section Gamma

variable {n : ℕ}

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)} {Q : SegalGamma ⥤ SSet.{0}}

/-- The arrows from the family `σ` to the family `τ` of objects of the values of a functor out
of `Γ`, as a functor out of `Γ`. -/
noncomputable def arrowsGamma (σ τ : Q ⟶ coreGamma D) :
    SegalGamma ⥤ NUpleSimplicialSpace.{0} n where
  obj m := arrowsOver (X := D.obj m) (σ.app m) (τ.app m)
  map f := arrowsOverMap (D.map f) (Q.map f) (σ.naturality f).symm (τ.naturality f).symm
  map_id m := (arrowsOverMap_congr (D.map_id m) (Q.map_id m) _ _ rfl rfl).trans
    (arrowsOverMap_id _ _ _ _)
  map_comp f g := (arrowsOverMap_congr (D.map_comp f g) (Q.map_comp f g) _ _
    ((arrowsOver_aux _ _ _ _ (σ.naturality f).symm (σ.naturality g).symm))
    ((arrowsOver_aux _ _ _ _ (τ.naturality f).symm (τ.naturality g).symm))).trans
    (arrowsOverMap_comp _ _ _ _ _ _ _ _ _ _)

/-- The arrows between the objects `φ q` and `φ r`, for all `q` and `r`, as a functor out
of `Γ`. -/
noncomputable def relativeLoops (φ : Q ⟶ coreGamma D) : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  arrowsGamma (fst Q Q ≫ φ) (snd Q Q ≫ φ)

/-- The images of a vertex of `Q⟨0⟩` over `e` lie over the images of `e`. -/
theorem app_unitHom_eq {e : (D.obj (0 : ℕ)).Obj} (φ : Q ⟶ coreGamma D)
    {q : (Q.obj (0 : ℕ)) _⦋0⦌} (hq : (φ.app (0 : ℕ)).app (op ⦋0⦌) q = e) (m : SegalGamma) :
    (φ.app m).app (op ⦋0⦌) ((Q.map (SegalGamma.unitHom m)).app (op ⦋0⦌) q) = gammaBase D e m :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (φ.naturality (SegalGamma.unitHom m)) (op ⦋0⦌)) q).trans
      (congrArg (fun t => objMap (D.map (SegalGamma.unitHom m)) t) hq)

/-- The maps of `Q` carry the images of a vertex of `Q⟨0⟩` to each other. -/
theorem map_app_unitHom (q : (Q.obj (0 : ℕ)) _⦋0⦌) {m m' : SegalGamma} (f : m ⟶ m') :
    (Q.map f).app (op ⦋0⦌) ((Q.map (SegalGamma.unitHom m)).app (op ⦋0⦌) q) =
      (Q.map (SegalGamma.unitHom m')).app (op ⦋0⦌) q := by
  have h : Q.map (SegalGamma.unitHom m) ≫ Q.map f = Q.map (SegalGamma.unitHom m') := by
    rw [← Q.map_comp, SegalGamma.hom_zero_ext (SegalGamma.unitHom m ≫ f)]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) q

/-- The arrows from `φ q` to `φ r` for two vertices `q` and `r`. -/
noncomputable def pairHom (φ : Q ⟶ coreGamma D) (m : SegalGamma) (q r : (Q.obj m) _⦋0⦌)
    {x y : (D.obj m).Obj} (hx : (φ.app m).app (op ⦋0⦌) q = x) (hy : (φ.app m).app (op ⦋0⦌) r = y) :
    (D.obj m).homSpace x y ⟶ (relativeLoops φ).obj m :=
  fibreHom (X := D.obj m) ((fst Q Q ≫ φ).app m) ((snd Q Q ≫ φ).app m)
    ((q, r) : (Q.obj m ⊗ Q.obj m : SSet.{0}) _⦋0⦌) hx hy

/-- The loops at the unit are the arrows over the images of a vertex of `Q⟨0⟩`. -/
noncomputable def ofLoop {e : (D.obj (0 : ℕ)).Obj} (φ : Q ⟶ coreGamma D)
    {q : (Q.obj (0 : ℕ)) _⦋0⦌} (hq : (φ.app (0 : ℕ)).app (op ⦋0⦌) q = e) :
    loopGamma 1 D e ⟶ relativeLoops φ where
  app m := pairHom φ m ((Q.map (SegalGamma.unitHom m)).app (op ⦋0⦌) q)
    ((Q.map (SegalGamma.unitHom m)).app (op ⦋0⦌) q) (app_unitHom_eq φ hq m) (app_unitHom_eq φ hq m)
  naturality m m' f :=
    homSpaceMapOfEq_comp_fibreHom (X := D.obj m) (Y := D.obj m') (D.map f) ((Q ⊗ Q).map f)
      (σ := (fst Q Q ≫ φ).app m) (τ := (snd Q Q ≫ φ).app m) (σ' := (fst Q Q ≫ φ).app m')
      (τ' := (snd Q Q ≫ φ).app m') ((fst Q Q ≫ φ).naturality f).symm
      ((snd Q Q ≫ φ).naturality f).symm
      (((Q.map (SegalGamma.unitHom m)).app (op ⦋0⦌) q,
        (Q.map (SegalGamma.unitHom m)).app (op ⦋0⦌) q) : (Q.obj m ⊗ Q.obj m : SSet.{0}) _⦋0⦌)
      (congrArg₂ Prod.mk (map_app_unitHom q f) (map_app_unitHom q f)) (app_unitHom_eq φ hq m)
      (app_unitHom_eq φ hq m) (app_unitHom_eq φ hq m') (app_unitHom_eq φ hq m')
      (objMap_map_gammaBase D e f) (objMap_map_gammaBase D e f)

end Gamma

end FurtherProofs.RelativeLoops
