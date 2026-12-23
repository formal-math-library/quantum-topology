import Canon.InfinityCat.CommutativeModules
import Canon.Lemmas.InfinityCat.CommutativeModules.OverNerve
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Families of modules over one point

The semi-inert maps out of `⟨1⟩` are all the maps out of it: pointed sets with a marked point,
which may be the base point.  So a map to modules over commutative algebras that stays over
`⟨1⟩` is a family of maps on the nerve of the pointed sets with a marked point, given by the
algebras on those marked at the base point and inert-preserving at each vertex.

## Main definitions and results

* `InfinityCat.MarkedPointed`: pointed sets with a marked point, with `target` and `null`.
* `InfinityCat.MarkedPointed.IsInertPreserving`
* `InfinityCat.MarkedPointed.exists_ofFamily`, `InfinityCat.MarkedPointed.exists_toFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Pointed sets with a marked point: maps out of `⟨1⟩`. -/
abbrev MarkedPointed : Type u := Under (FinPtd.of.{u} 1)

namespace MarkedPointed

/-- A map out of `⟨1⟩` is semi-inert. -/
theorem isSemiInert_hom (x : MarkedPointed.{u}) : FinPtd.IsSemiInert x.hom :=
  fun i i' _ _ ↦ Subsingleton.elim (α := Fin 1) i i'

/-- Forgetting the marked point, on nerves. -/
def target : nerve MarkedPointed.{u} ⟶ NFin.{u} :=
  nerveMap (Under.forget _)

/-- The chains marked at the base point. -/
def null : (nerve MarkedPointed.{u}).Subcomplex where
  obj _ := {x | ∀ i, FinPtd.IsNull ((x : ComposableArrows MarkedPointed.{u} _).obj i).hom}
  map _ _ hx _ := hx _

/-- The chain of identities of `⟨1⟩` with the marked point. -/
def base : (nerve MarkedPointed.{u}) _⦋0⦌ :=
  nerveEquiv.symm (Under.mk (𝟙 (FinPtd.of.{u} 1)))

/-- The semi-inert maps out of `⟨1⟩`. -/
def toArrows : MarkedPointed.{u} ⥤ FinPtd.SemiInertArrow.{u} where
  obj x := ⟨Arrow.mk x.hom, isSemiInert_hom x⟩
  map g := ObjectProperty.homMk (Arrow.homMk (𝟙 _) g.right
    ((Category.id_comp _).trans (Under.w g).symm))
  map_id _ := ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ rfl rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ rfl rfl)

/-- A square between arrows out of the same object, as a triangle under it. -/
theorem eqToHom_triangle {c a a' b b' : FinPtd.{u}} (ea : c = a) (eb : c = a') (f : a ⟶ a')
    (hf : 𝟙 c = eqToHom ea ≫ f ≫ eqToHom eb.symm) (α : a ⟶ b) (α' : a' ⟶ b') (g : b ⟶ b')
    (hw : f ≫ α' = α ≫ g) : (eqToHom ea ≫ α) ≫ g = eqToHom eb ≫ α' := by
  subst ea eb
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf ⊢
  rw [← hw, ← hf, Category.id_comp]

/-- A null map stays null after renaming its source. -/
theorem isNull_eqToHom_comp {c a b : FinPtd.{u}} (e : c = a) {f : a ⟶ b} (hf : FinPtd.IsNull f) :
    FinPtd.IsNull (eqToHom e ≫ f) := by
  subst e
  rwa [eqToHom_refl, Category.id_comp]

/-- The semi-inert maps out of a chain that stays at `⟨1⟩`, with the position forgotten. -/
def ofMatched {n : SimplexCategory} :
    (matchedPairs (const (NFin.pt.{u} 1) : stdSimplex.{u}.obj n ⟶ NFin.{u})
      semiInertArrows.source : SSet.{u}) ⟶ nerve MarkedPointed.{u} where
  app d := ↾fun p ↦
    let s : ComposableArrows FinPtd.SemiInertArrow.{u} d.unop.len := p.1.2
    let h : (Functor.const _).obj (FinPtd.of.{u} 1) =
        s ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc := p.2
    let h₀ : ∀ k, FinPtd.of.{u} 1 = (s.obj k).obj.left := Functor.congr_obj h
    { obj := fun k ↦ Under.mk (eqToHom (h₀ k) ≫ (s.obj k).obj.hom)
      map := fun {k l} g ↦ Under.homMk (s.map g).hom.right
        (eqToHom_triangle (h₀ k) (h₀ l) (s.map g).hom.left (Functor.congr_hom h g) _ _ _
          (Arrow.w (s.map g).hom))
      map_id := fun k ↦ Under.UnderMorphism.ext (congrArg (fun g ↦ g.hom.right) (s.map_id k))
      map_comp := fun f g ↦
        Under.UnderMorphism.ext (congrArg (fun g ↦ g.hom.right) (s.map_comp f g)) }
  naturality _ _ _ := rfl

/-- The targets of the semi-inert maps. -/
theorem ofMatched_target {n : SimplexCategory} :
    ofMatched (n := n) ≫ target = (matchedPairs (const (NFin.pt.{u} 1) :
      stdSimplex.{u}.obj n ⟶ NFin.{u}) semiInertArrows.source).ι ≫ snd _ _ ≫
        semiInertArrows.target :=
  rfl

/-- The semi-inert maps marked at the base point are the null ones. -/
theorem ofMatched_mem_null {n : SimplexCategory} {d : SimplexCategoryᵒᵖ}
    (p : (matchedPairs (const (NFin.pt.{u} 1) : stdSimplex.{u}.obj n ⟶ NFin.{u})
      semiInertArrows.source : SSet.{u}).obj d) (hp : p.1.2 ∈ semiInertArrows.null.obj d) :
    ofMatched.app d p ∈ null.obj d :=
  fun k ↦ isNull_eqToHom_comp _ (hp k)

/-- Membership in the pairs over equal chains. -/
theorem mem_matchedPairs_congr {L X S : SSet.{u}} {f f' : L ⟶ S} {g : X ⟶ S} (h : f = f')
    {d : SimplexCategoryᵒᵖ} {p : (L ⊗ X).obj d} (hp : p ∈ (matchedPairs f g).obj d) :
    p ∈ (matchedPairs f' g).obj d :=
  h ▸ hp

/-- Chains of marked pointed sets lie over the constant chain at `⟨1⟩`. -/
theorem mem_matchedPairs_toArrows {n : SimplexCategory} {d : SimplexCategoryᵒᵖ}
    (θ : (stdSimplex.{u}.obj n).obj d) (y : (nerve MarkedPointed.{u}).obj d) :
    ((θ, (nerveMap toArrows).app d y) : (stdSimplex.{u}.obj n ⊗ semiInertArrows.{u}).obj d) ∈
      (matchedPairs (const (NFin.pt.{u} 1)) semiInertArrows.source).obj d :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl

variable {C : SSet.{u}} (q : C ⟶ NFin.{u})

/-- A map on the marked pointed sets carries inert arrows to coCartesian edges. -/
def IsInertPreserving (G : nerve MarkedPointed.{u} ⟶ C) : Prop :=
  ∀ e, NFin.IsInertEdge (target.app _ e) → IsCoCartesianEdge q (G.app (op ⦋1⦌) e)

variable {q} {K : SSet.{u}}

/-- The simplex of modules of a family over `⟨1⟩` at a simplex of the parameters. -/
noncomputable def familySimplex (a : K ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}))
    (H : nerve MarkedPointed.{u} ⊗ K ⟶ C) (hH : H ≫ q = fst _ _ ≫ target)
    (hnull : ∀ d x k, x ∈ null.obj d →
      H.app d (x, k) = (algebraEval q).app d (a.app d k, target.app d x))
    (hinert : ∀ t, IsInertPreserving q (lift (𝟙 _) (const t) ≫ H))
    {n : SimplexCategory} (k : stdSimplex.{u}.obj n ⟶ K) : CommutativeModuleSimplex q n where
  chain := const (NFin.pt 1)
  algebra := k ≫ a
  map := lift ofMatched ((matchedPairs _ semiInertArrows.source).ι ≫ fst _ _ ≫ k) ≫ H
  map_proj := by rw [Category.assoc, hH, lift_fst_assoc, ofMatched_target]
  map_null d p hp := hnull d _ _ (ofMatched_mem_null p hp)
  map_inert v p hv hp := by
    have h := hinert (k.app _ v) (ofMatched.app _ p) hp
    have e : (const (k.app _ v) : nerve MarkedPointed.{u} ⟶ K).app _ (ofMatched.app _ p) =
        k.app _ p.1.1 := by
      rw [hv]
      refine Eq.trans ?_ (NatTrans.naturality_apply k (SimplexCategory.σ 0).op v).symm
      exact congrArg (fun g ↦ K.map (Quiver.Hom.op g) (k.app _ v))
        (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
    exact Eq.mp (congrArg (fun z ↦ IsCoCartesianEdge q
      (H.app (op ⦋1⦌) (ofMatched.app _ p, z))) e) h

/-- `H` gives the values of the modules `φ` over `⟨1⟩`. -/
def IsFamilyOf (φ : K ⟶ commutativeModules q) (H : nerve MarkedPointed.{u} ⊗ K ⟶ C) : Prop :=
  ∀ d (k : K.obj d) Δ
    (p : (matchedPairs ((φ.app d k : CommutativeModuleSimplex q d.unop)).chain
      semiInertArrows.source : SSet.{u}).obj Δ)
    (p' : (matchedPairs (const (NFin.pt.{u} 1) : stdSimplex.{u}.obj d.unop ⟶ NFin.{u})
      semiInertArrows.source : SSet.{u}).obj Δ),
      p.1 = p'.1 → (φ.app d k : CommutativeModuleSimplex q d.unop).map.app Δ p =
        H.app Δ (ofMatched.app Δ p', (SSet.yonedaEquiv.symm k).app Δ p'.1.1)

/-- A simplex of modules over `⟨1⟩` has the constant chain. -/
theorem chain_eq {φ : K ⟶ commutativeModules q}
    (hφ : φ ≫ commutativeModules.toFinPointed q = const (NFin.pt 1)) (d : SimplexCategoryᵒᵖ)
    (k : K.obj d) :
    (φ.app d k : CommutativeModuleSimplex q d.unop).chain = const (NFin.pt 1) :=
  SSet.yonedaEquiv.injective ((congrArg (fun ψ ↦ ψ.app d k) hφ).trans
    (congrArg (fun g ↦ NFin.{u}.map (Quiver.Hom.op g) (NFin.pt 1))
      (Subsingleton.elim (α := d.unop ⟶ ⦋0⦌) _ _)))

/-- A family precomposed with a map of parameters. -/
theorem IsFamilyOf.comp {φ : K ⟶ commutativeModules q} {H : nerve MarkedPointed.{u} ⊗ K ⟶ C}
    (h : IsFamilyOf φ H) {K' : SSet.{u}} (g : K' ⟶ K) :
    IsFamilyOf (g ≫ φ) (nerve MarkedPointed.{u} ◁ g ≫ H) := fun d k Δ p p' e ↦
  (h d (g.app d k) Δ p p' e).trans (congrArg (fun z ↦ H.app Δ (ofMatched.app Δ p', z))
    (congrArg (fun ψ ↦ ψ.app Δ p'.1.1) (SSet.yonedaEquiv_symm_comp k g).symm))

/-- Maps to modules over `⟨1⟩` with the same algebras and values are equal. -/
theorem IsFamilyOf.unique {φ φ' : K ⟶ commutativeModules q}
    {H : nerve MarkedPointed.{u} ⊗ K ⟶ C} (h : IsFamilyOf φ H) (h' : IsFamilyOf φ' H)
    (hφ : φ ≫ commutativeModules.toFinPointed q = const (NFin.pt 1))
    (hφ' : φ' ≫ commutativeModules.toFinPointed q = const (NFin.pt 1))
    (ha : φ ≫ commutativeModules.toAlgebras q = φ' ≫ commutativeModules.toAlgebras q) :
    φ = φ' := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_
  refine CommutativeModuleSimplex.ext ((chain_eq hφ d k).trans (chain_eq hφ' d k).symm)
    (SSet.yonedaEquiv.injective (congrArg (fun ψ ↦ ψ.app d k) ha)) fun Δ p p' e ↦ ?_
  have hp : (p.1 : (stdSimplex.{u}.obj d.unop ⊗ semiInertArrows.{u}).obj Δ) ∈
      (matchedPairs (const (NFin.pt.{u} 1)) semiInertArrows.source).obj Δ :=
    mem_matchedPairs_congr (chain_eq hφ d k) p.2
  exact (h d k Δ p ⟨p.1, hp⟩ rfl).trans (h' d k Δ p' ⟨p.1, hp⟩ e.symm).symm

/-- The underlying objects of a family are its values at the identity of `⟨1⟩`. -/
theorem IsFamilyOf.forget {φ : K ⟶ commutativeModules q}
    {H : nerve MarkedPointed.{u} ⊗ K ⟶ C} (h : IsFamilyOf φ H)
    (hφ : φ ≫ commutativeModules.toFinPointed q = const (NFin.pt 1)) :
    φ ≫ commutativeModules.forget q = lift (const base) (𝟙 K) ≫ H := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_
  let x : CommutativeModuleSimplex q d.unop := φ.app d k
  have hp : (commutativeModules.diagonalPoint x).1 ∈
      (matchedPairs (const (NFin.pt.{u} 1)) semiInertArrows.source).obj d :=
    mem_matchedPairs_congr (chain_eq hφ d k) (commutativeModules.diagonalPoint x).2
  refine (h d k d _ ⟨_, hp⟩ rfl).trans (congrArg (H.app d) (Prod.ext ?_ ?_))
  · have e : SSet.yonedaEquiv x.chain = (const (NFin.pt.{u} 1) : K ⟶ NFin.{u}).app d k :=
      congrArg (fun ψ ↦ ψ.app d k) hφ
    have key : ∀ (c : NFin.{u}.obj d) (hc : ((stdSimplex.objEquiv.symm (𝟙 d.unop),
        semiInertArrows.diagonal.app d c) :
          (stdSimplex.{u}.obj d.unop ⊗ semiInertArrows.{u}).obj d) ∈
          (matchedPairs (const (NFin.pt.{u} 1)) semiInertArrows.source).obj d),
        c = (const (NFin.pt.{u} 1) : K ⟶ NFin.{u}).app d k →
          ofMatched.app d ⟨_, hc⟩ = (const base : K ⟶ nerve MarkedPointed.{u}).app d k := by
      rintro c hc rfl
      exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ rfl
    exact key _ hp e
  · exact Equiv.apply_symm_apply SSet.yonedaEquiv k

/-- **A family over `⟨1⟩` gives a map to modules.** -/
theorem exists_ofFamily (a : K ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}))
    (H : nerve MarkedPointed.{u} ⊗ K ⟶ C) (hH : H ≫ q = fst _ _ ≫ target)
    (hnull : ∀ d x k, x ∈ null.obj d →
      H.app d (x, k) = (algebraEval q).app d (a.app d k, target.app d x))
    (hinert : ∀ t, IsInertPreserving q (lift (𝟙 _) (const t) ≫ H)) :
    ∃ φ : K ⟶ commutativeModules q, φ ≫ commutativeModules.toAlgebras q = a ∧
      φ ≫ commutativeModules.toFinPointed q = const (NFin.pt 1) ∧ IsFamilyOf φ H := by
  let φ : K ⟶ commutativeModules q :=
    { app := fun d ↦ ↾fun k ↦
        familySimplex a H hH hnull hinert (SSet.yonedaEquiv.symm (k : K.obj (op d.unop)))
      naturality := fun d d' α ↦ by
        refine ConcreteCategory.hom_ext _ _ fun k ↦ ?_
        have e : (SSet.yonedaEquiv.symm (K.map α k) : stdSimplex.obj d'.unop ⟶ K) =
            stdSimplex.map α.unop ≫ SSet.yonedaEquiv.symm k := by
          apply SSet.yonedaEquiv.injective
          rw [← SSet.yonedaEquiv_naturality]
          simp
        refine CommutativeModuleSimplex.ext (comp_const _ _).symm ?_ fun Δ p p' h ↦ ?_
        · exact (congrArg (· ≫ a) e).trans (Category.assoc _ _ _)
        · refine congrArg (H.app Δ) (Prod.ext ?_ ?_)
          · exact congrArg (ofMatched.app Δ) (Subtype.ext h : p = p')
          · exact (congrArg (fun φ : stdSimplex.obj d'.unop ⟶ K ↦ φ.app Δ p.1.1) e).trans
              (congrArg (fun z ↦ (SSet.yonedaEquiv.symm k : stdSimplex.obj d.unop ⟶ K).app Δ
                ((stdSimplex.map α.unop).app Δ z.1)) h) }
  refine ⟨φ, ?_, ?_, fun d k Δ p p' h ↦ ?_⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun k ↦ ?_
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm k ≫ a) = a.app d k
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  · exact SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun k ↦ rfl
  · obtain rfl : p = p' := Subtype.ext h
    rfl

/-- The semi-inert maps of a chain of marked pointed sets. -/
theorem ofMatched_comp_toArrows {n : SimplexCategory} {d : SimplexCategoryᵒᵖ}
    (p : (matchedPairs (const (NFin.pt.{u} 1) : stdSimplex.{u}.obj n ⟶ NFin.{u})
      semiInertArrows.source : SSet.{u}).obj d) :
    (nerveMap toArrows).app d (ofMatched.app d p) = p.1.2 := by
  let s : ComposableArrows FinPtd.SemiInertArrow.{u} d.unop.len := p.1.2
  refine CategoryTheory.Functor.hext (fun k ↦ ObjectProperty.FullSubcategory.ext
    (SemiInertOver.mk_eqToHom_comp _ _)) fun k l g ↦ ?_
  have h : (Functor.const _).obj (FinPtd.of.{u} 1) =
      s ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc := p.2
  have key : ∀ {a b a' b' : FinPtd.SemiInertArrow.{u}} {f : a ⟶ b} {g : a' ⟶ b'}, a = a' →
      b = b' → HEq f.hom.left g.hom.left → HEq f.hom.right g.hom.right → HEq f g := by
    rintro a b _ _ f g rfl rfl hl hr
    exact heq_of_eq (ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ (eq_of_heq hl) (eq_of_heq hr)))
  refine key (ObjectProperty.FullSubcategory.ext (SemiInertOver.mk_eqToHom_comp _ _))
    (ObjectProperty.FullSubcategory.ext (SemiInertOver.mk_eqToHom_comp _ _)) ?_ HEq.rfl
  change HEq (((Functor.const (Fin (d.unop.len + 1))).obj (FinPtd.of.{u} 1)).map g)
    ((s ⋙ ObjectProperty.ι _ ⋙ Arrow.leftFunc).map g)
  rw [h]

/-- **A map to modules over `⟨1⟩` is given by a family.** -/
theorem exists_toFamily (φ : K ⟶ commutativeModules q)
    (hφ : φ ≫ commutativeModules.toFinPointed q = const (NFin.pt 1)) :
    ∃ H : nerve MarkedPointed.{u} ⊗ K ⟶ C, H ≫ q = fst _ _ ≫ target ∧
      (∀ d x k, x ∈ null.obj d → H.app d (x, k) = (algebraEval q).app d
        ((φ ≫ commutativeModules.toAlgebras q).app d k, target.app d x)) ∧
      (∀ t, IsInertPreserving q (lift (𝟙 _) (const t) ≫ H)) ∧ IsFamilyOf φ H := by
  let x : ∀ d (k : K.obj d), CommutativeModuleSimplex q d.unop := fun d k ↦ φ.app d k
  let pt : ∀ d (k : K.obj d) (y : (nerve MarkedPointed.{u}).obj d),
      (matchedPairs (x d k).chain semiInertArrows.source : SSet.{u}).obj d := fun d k y ↦
    ⟨(stdSimplex.objEquiv.symm (𝟙 d.unop), (nerveMap toArrows).app d y),
      mem_matchedPairs_congr (chain_eq hφ d k).symm (mem_matchedPairs_toArrows _ y)⟩
  have hmap : ∀ d (k : K.obj d) d' (α : d ⟶ d') (y : (nerve MarkedPointed.{u}).obj d')
      (hm : ((stdSimplex.objEquiv.symm α.unop, (nerveMap toArrows).app d' y) :
        (stdSimplex.{u}.obj d.unop ⊗ semiInertArrows.{u}).obj d') ∈
          (matchedPairs (x d k).chain semiInertArrows.source).obj d'),
      (x d' (K.map α k)).map.app d' (pt d' (K.map α k) y) = (x d k).map.app d' ⟨_, hm⟩ := by
    intro d k d' α y hm
    have e : x d' (K.map α k) = (x d k).restrict α.unop := NatTrans.naturality_apply φ α k
    have key : ∀ (z : CommutativeModuleSimplex q d'.unop)
        (hz : (stdSimplex.objEquiv.symm (𝟙 d'.unop), (nerveMap toArrows).app d' y) ∈
          (matchedPairs z.chain semiInertArrows.source).obj d'),
        z = (x d k).restrict α.unop → z.map.app d' ⟨_, hz⟩ = (x d k).map.app d' ⟨_, hm⟩ := by
      rintro z hz rfl
      refine congrArg ((x d k).map.app d') (Subtype.ext (Prod.ext ?_ rfl))
      change stdSimplex.objEquiv.symm (𝟙 d'.unop ≫ α.unop) = _
      rw [Category.id_comp]
    exact key _ _ e
  let H : nerve MarkedPointed.{u} ⊗ K ⟶ C :=
    { app := fun d ↦ ↾fun z ↦ (x d z.2).map.app d (pt d z.2 z.1)
      naturality := fun d d' α ↦ by
        refine ConcreteCategory.hom_ext _ _ fun ⟨y, k⟩ ↦ ?_
        change (x d' (K.map α k)).map.app d' (pt d' (K.map α k) ((nerve _).map α y)) =
          C.map α ((x d k).map.app d (pt d k y))
        let p := (matchedPairs (x d k).chain semiInertArrows.source : SSet.{u}).map α (pt d k y)
        have hm : ((stdSimplex.objEquiv.symm α.unop,
            (nerveMap toArrows).app d' ((nerve _).map α y)) :
            (stdSimplex.{u}.obj d.unop ⊗ semiInertArrows.{u}).obj d') = p.1 := by
          refine Prod.ext ?_ (NatTrans.naturality_apply (nerveMap toArrows) α y)
          change _ = stdSimplex.objEquiv.symm (α.unop ≫ 𝟙 _)
          rw [Category.comp_id]
        refine (hmap d k d' α _ (hm ▸ p.2)).trans ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply (x d k).map α (pt d k y))
        exact congrArg ((x d k).map.app d') (Subtype.ext hm) }
  refine ⟨H, ?_, fun d y k hy ↦ ?_, fun t e he ↦ ?_, fun d k Δ p p' e ↦ ?_⟩
  · refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun ⟨y, k⟩ ↦ ?_
    exact congrArg (fun ψ ↦ ψ.app d (pt d k y)) (x d k).map_proj
  · exact ((x d k).map_null d (pt d k y) hy).trans rfl
  · let α : op ⦋0⦌ ⟶ op ⦋1⦌ := (SimplexCategory.σ (n := 0) 0).op
    have hk : (const t : nerve MarkedPointed.{u} ⟶ K).app _ e = K.map α t :=
      congrArg (fun g ↦ K.map (Quiver.Hom.op g) t) (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
    have hm : ((stdSimplex.objEquiv.symm α.unop, (nerveMap toArrows).app (op ⦋1⦌) e) :
        (stdSimplex.{u}.obj ⦋0⦌ ⊗ semiInertArrows.{u}).obj (op ⦋1⦌)) ∈
          (matchedPairs (x (op ⦋0⦌) t).chain semiInertArrows.source).obj (op ⦋1⦌) :=
      mem_matchedPairs_congr (chain_eq hφ (op ⦋0⦌) t).symm (mem_matchedPairs_toArrows _ e)
    change IsCoCartesianEdge q (H.app _ (e, (const t : nerve MarkedPointed.{u} ⟶ K).app _ e))
    rw [hk]
    refine Eq.mp (congrArg (IsCoCartesianEdge q) (hmap _ t _ α e hm).symm) ?_
    refine (x (op ⦋0⦌) t).map_inert (stdSimplex.objEquiv.symm (𝟙 _)) ⟨_, hm⟩ ?_ he
    exact stdSimplex.objEquiv.injective (Subsingleton.elim (α := ⦋1⦌ ⟶ ⦋0⦌) _ _)
  · let α : d ⟶ Δ := (stdSimplex.objEquiv p'.1.1).op
    let y := ofMatched.app Δ p'
    have hp : p.1 = (stdSimplex.objEquiv.symm α.unop, (nerveMap toArrows).app Δ y) :=
      e.trans (Prod.ext (Equiv.symm_apply_apply _ _).symm (ofMatched_comp_toArrows p').symm)
    change _ = H.app Δ (y, K.map α k)
    exact ((congrArg ((x d k).map.app Δ) (Subtype.ext hp : p = ⟨_, hp ▸ p.2⟩)).trans
      (hmap d k Δ α y (hp ▸ p.2)).symm)

end MarkedPointed

end InfinityCat
