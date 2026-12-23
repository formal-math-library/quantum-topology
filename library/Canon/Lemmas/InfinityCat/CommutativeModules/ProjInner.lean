import Canon.Lemmas.ChainFactorization.JoinFamiliesMaps
import Canon.Lemmas.InfinityCat.CommutativeModules.OverNerve
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Modules over commutative algebras form an inner fibration

The modules over the simplices of an inner horn of pointed finite sets and algebras are given on
the semi-inert maps over the horn and, by the algebras, on the null maps.  These parts include
into all semi-inert maps over the simplex by an inner anodyne extension.

## Main results

* `InfinityCat.commutativeModules.innerFibration_proj`

See more: Lurie, *Higher algebra*, Theorem 3.3.3.9.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The evaluations of algebras lie over the pointed finite set at which they are taken. -/
theorem algebraEval_comp {C : SSet.{u}} (q : C ⟶ NFin.{u}) :
    algebraEval q ≫ q = snd _ _ := by
  have hK : (operadAlgebras (𝟙 NFin.{u}) q).ι ≫ (ihom NFin.{u}).map q =
      SSet.const (homVertexEquiv NFin.{u} NFin.{u} (𝟙 _)) := by
    refine (congrArg (Subcomplex.homOfLE (inf_le_left (a := fibre ((ihom NFin.{u}).map q)
      (homVertexEquiv NFin.{u} NFin.{u} (𝟙 _)))) ≫ ·) (fibre_ι_comp _ _)).trans ?_
    exact comp_const _ _
  rw [algebraEval, Category.assoc, ← ihom.ev_naturality, ← Category.assoc, lift_whiskerLeft,
    Category.assoc, hK, comp_const]
  have e : lift (snd (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) NFin.{u})
      (SSet.const (homVertexEquiv NFin.{u} NFin.{u} (𝟙 _))) =
        lift (snd _ _) (fst _ _) ≫
          NFin.{u} ◁ SSet.const (homVertexEquiv NFin.{u} NFin.{u} (𝟙 _)) := by
    rw [lift_whiskerLeft, comp_const]
  rw [e, Category.assoc, ← MonoidalClosed.uncurry_eq, ChainFactorization.JoinFam.uncurry_const,
    Category.comp_id, lift_fst]

namespace commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The value of a module simplex at a simplex of semi-inert maps out of its chain. -/
noncomputable def value {m : SimplexCategoryᵒᵖ} (x : (commutativeModules q).obj m)
    (s : semiInertArrows.{u}.obj m)
    (h : (toFinPointed q).app m x = semiInertArrows.source.app m s) : C.obj m :=
  CommutativeModuleSimplex.map x |>.app m ⟨(stdSimplex.objEquiv.symm (𝟙 m.unop), s), h⟩

theorem value_congr {m : SimplexCategoryᵒᵖ} {x x' : (commutativeModules q).obj m}
    {s s' : semiInertArrows.{u}.obj m} (hx : x = x') (hs : s = s')
    (h : (toFinPointed q).app m x = semiInertArrows.source.app m s) :
    value x s h = value x' s' (by rw [← hx, ← hs]; exact h) := by
  subst hx hs
  rfl

/-- Every value of a module simplex is the value of a face or degeneracy. -/
theorem map_app_eq_value {m k : SimplexCategoryᵒᵖ} (x : (commutativeModules q).obj m)
    (p : (matchedPairs (CommutativeModuleSimplex.chain x) semiInertArrows.source : SSet.{u}).obj k) :
    ∃ h, (CommutativeModuleSimplex.map x).app k p =
      value ((commutativeModules q).map (stdSimplex.objEquiv p.1.1).op x) p.1.2 h := by
  have e : (stdSimplex.map (stdSimplex.objEquiv p.1.1)).app k
      (stdSimplex.objEquiv.symm (𝟙 k.unop)) = p.1.1 :=
    stdSimplex.ext _ _ fun _ ↦ rfl
  refine ⟨Eq.trans (congrArg ((CommutativeModuleSimplex.chain x).app k) e) p.2,
    congrArg ((CommutativeModuleSimplex.map x).app k) (Subtype.ext (Prod.ext e.symm rfl))⟩

theorem value_map {m k : SimplexCategoryᵒᵖ} (α : m ⟶ k) (x : (commutativeModules q).obj m)
    (s : semiInertArrows.{u}.obj m)
    (h : (toFinPointed q).app m x = semiInertArrows.source.app m s) :
    C.map α (value x s h) = value ((commutativeModules q).map α x) (semiInertArrows.map α s)
      (by rw [NatTrans.naturality_apply, h, NatTrans.naturality_apply]) := by
  refine (NatTrans.naturality_apply (CommutativeModuleSimplex.map x) α _).symm.trans ?_
  refine congrArg ((CommutativeModuleSimplex.map x).app k) (Subtype.ext (Prod.ext ?_ rfl))
  exact stdSimplex.ext _ _ fun _ ↦ rfl

theorem app_value {m : SimplexCategoryᵒᵖ} (x : (commutativeModules q).obj m)
    (s : semiInertArrows.{u}.obj m)
    (h : (toFinPointed q).app m x = semiInertArrows.source.app m s) :
    q.app m (value x s h) = semiInertArrows.target.app m s :=
  congrArg (fun φ ↦ φ.app m ⟨(stdSimplex.objEquiv.symm (𝟙 m.unop), s), h⟩)
    (CommutativeModuleSimplex.map_proj x)

theorem value_of_mem_null {m : SimplexCategoryᵒᵖ} (x : (commutativeModules q).obj m)
    (s : semiInertArrows.{u}.obj m) (hs : s ∈ semiInertArrows.null.obj m)
    (h : (toFinPointed q).app m x = semiInertArrows.source.app m s) :
    value x s h = (algebraEval q).app m
      ((toAlgebras q).app m x, semiInertArrows.target.app m s) :=
  CommutativeModuleSimplex.map_null x m _ hs

theorem isCoCartesianEdge_value (x : (commutativeModules q) _⦋0⦌) (s : semiInertArrows.{u} _⦋1⦌)
    (hs : NFin.IsInertEdge (semiInertArrows.target.app _ s))
    (h : (toFinPointed q).app _ ((commutativeModules q).σ 0 x) =
      semiInertArrows.source.app _ s) :
    IsCoCartesianEdge q (value ((commutativeModules q).σ 0 x) s h) := by
  refine CommutativeModuleSimplex.map_inert x (stdSimplex.obj₀Equiv.symm 0) _ ?_ hs
  exact stdSimplex.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _

/-- The values of a face or degeneracy are values of the simplex. -/
theorem value_map_eq {m k : SimplexCategoryᵒᵖ} (Y : (commutativeModules q).obj m) (β : m ⟶ k)
    (s : semiInertArrows.{u}.obj k)
    (h : (toFinPointed q).app k ((commutativeModules q).map β Y) =
      semiInertArrows.source.app k s) :
    ∃ h', value ((commutativeModules q).map β Y) s h = (CommutativeModuleSimplex.map Y).app k
      ⟨((stdSimplex.map β.unop).app k (stdSimplex.objEquiv.symm (𝟙 k.unop)), s), h'⟩ :=
  ⟨_, rfl⟩

/-- Module simplices with the same chain, algebras and values are equal. -/
theorem eq_of_value_eq {m : SimplexCategoryᵒᵖ} {x y : (commutativeModules q).obj m}
    (h₁ : (toFinPointed q).app m x = (toFinPointed q).app m y)
    (h₂ : (toAlgebras q).app m x = (toAlgebras q).app m y)
    (h : ∀ k (α : m ⟶ k) s hx hy, value ((commutativeModules q).map α x) s hx =
      value (m := k) ((commutativeModules q).map α y) s hy) : x = y := by
  refine CommutativeModuleSimplex.ext (SSet.yonedaEquiv.injective h₁)
    (SSet.yonedaEquiv.injective h₂) fun k p p' hp ↦ ?_
  obtain ⟨a, ha⟩ := map_app_eq_value x p
  obtain ⟨b, hb⟩ := map_app_eq_value y p'
  have h₁ : (commutativeModules q).map (stdSimplex.objEquiv p'.1.1).op y =
      (commutativeModules q).map (stdSimplex.objEquiv p.1.1).op y := by
    rw [show p'.1.1 = p.1.1 from (congrArg Prod.fst hp).symm]
  rw [ha, hb, value_congr h₁ (congrArg Prod.snd hp).symm]
  exact h k _ _ _ _

variable (q) in
/-- The values of a family of module simplices at a family of semi-inert maps out of their
chains. -/
noncomputable def valueMap {K : SSet.{u}} (φ : K ⟶ commutativeModules q)
    (ψ : K ⟶ semiInertArrows.{u}) (h : φ ≫ toFinPointed q = ψ ≫ semiInertArrows.source) :
    K ⟶ C where
  app m := ↾fun z ↦ value (φ.app m z) (ψ.app m z)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h m) z)
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun z ↦
    (value_congr (NatTrans.naturality_apply φ α z) (NatTrans.naturality_apply ψ α z) _).trans
      (value_map α _ _ _).symm

/-- The values of module simplices lie over the targets of the semi-inert maps. -/
theorem valueMap_comp {K : SSet.{u}} (φ : K ⟶ commutativeModules q)
    (ψ : K ⟶ semiInertArrows.{u}) (h : φ ≫ toFinPointed q = ψ ≫ semiInertArrows.source) :
    valueMap q φ ψ h ≫ q = ψ ≫ semiInertArrows.target :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ app_value _ _ _

section Filling

variable {N : ℕ} {j : Fin (N + 1)} {σ : ComposableArrows FinPtd.{u} (N + 1)}
  {alg : (Δ[N + 1] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})}
  {f : (Λ[N + 1, j.succ] : SSet.{u}) ⟶ commutativeModules q}

variable (σ j) in
/-- The semi-inert maps over the horn. -/
abbrev overHorn : (nerve (SemiInertOver σ)).Subcomplex :=
  (Λ[N + 1, j.succ] : (Δ[N + 1] : SSet.{u}).Subcomplex).preimage (SemiInertOver.toSimplex σ)

variable (σ j) in
/-- The map to the horn. -/
def toHorn : (overHorn j σ : SSet.{u}) ⟶ (Λ[N + 1, j.succ] : SSet.{u}) :=
  Subcomplex.lift ((overHorn j σ).ι ≫ SemiInertOver.toSimplex σ) (by
    rintro m - ⟨z, rfl⟩
    exact z.2)

/-- The chains with a missing position, or of null maps, lie over the horn or consist of null
maps. -/
theorem given_le :
    LevelPush.given (SemiInertOver.lev (σ := σ)) j SemiInertOver.IsNull ≤
      overHorn j σ ⊔ semiInertArrows.null.preimage (nerveMap (SemiInertOver.toArrows σ)) := by
  rintro m z (⟨l, hl, h⟩ | h)
  · refine Or.inl ?_
    exact (Set.ne_univ_iff_exists_notMem _).2
      ⟨l, fun hh ↦ hh.elim (fun ⟨t, ht⟩ ↦ h t ht) hl⟩
  · exact Or.inr h

/-- A chain over the horn has a missing position. -/
theorem overHorn_le :
    overHorn j σ ≤ LevelPush.given (SemiInertOver.lev (σ := σ)) j SemiInertOver.IsNull := by
  intro m z hz
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 hz
  exact Or.inl ⟨l, fun e ↦ hl (Or.inr e), fun t e ↦ hl (Or.inl ⟨t, e⟩)⟩

variable (halg : f ≫ toAlgebras q = (Λ[N + 1, j.succ] : (Δ[N + 1] : SSet.{u}).Subcomplex).ι ≫ alg)
  (hchain : f ≫ toFinPointed q =
    (Λ[N + 1, j.succ] : (Δ[N + 1] : SSet.{u}).Subcomplex).ι ≫ SSet.yonedaEquiv.symm σ)

include halg hchain in
/-- A horn of modules over given algebras and pointed sets has a filler. -/
theorem exists_filler [InnerFibration q] (hj : j.succ ≠ Fin.last (N + 1)) :
    ∃ Y : CommutativeModuleSimplex q ⦋N + 1⦌, Y.chain = SSet.yonedaEquiv.symm σ ∧
      Y.algebra = alg ∧
      ∀ m (p : (matchedPairs Y.chain semiInertArrows.source : SSet.{u}).obj m)
        (h : p.1.1 ∈ (Λ[N + 1, j.succ] : (Δ[N + 1] : SSet.{u}).Subcomplex).obj m),
        ∃ h', Y.map.app m p = value (f.app m ⟨_, h⟩) p.1.2 h' := by
  obtain _ | N := N
  · exact absurd (Fin.ext (by have := j.isLt; simp only [Fin.val_succ, Fin.val_last]; omega)) hj
  let chain : (Δ[N + 2] : SSet.{u}) ⟶ NFin.{u} := SSet.yonedaEquiv.symm σ
  let arr : nerve (SemiInertOver σ) ⟶ semiInertArrows.{u} := nerveMap (SemiInertOver.toArrows σ)
  let S := LevelPush.given (SemiInertOver.lev (σ := σ)) j SemiInertOver.IsNull
  let Nl := semiInertArrows.null.preimage arr
  have harr : SemiInertOver.toSimplex σ ≫ chain = arr ≫ semiInertArrows.source :=
    by
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      exact ((SemiInertOver.toDomain σ).app m (z :)).2
  have hR : (toHorn j σ ≫ f) ≫ toFinPointed q =
      ((overHorn j σ).ι ≫ arr) ≫ semiInertArrows.source := by
    exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      (ConcreteCategory.congr_hom (NatTrans.congr_app hchain m) ((toHorn j σ).app m z) :).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app harr m) z.1 :)
  let uR := valueMap q (toHorn j σ ≫ f) ((overHorn j σ).ι ≫ arr) hR
  let uN : (Nl : SSet.{u}) ⟶ C :=
    lift (Nl.ι ≫ SemiInertOver.toSimplex σ ≫ alg) (Nl.ι ≫ arr ≫ semiInertArrows.target) ≫
      algebraEval q
  obtain ⟨u, huR, huN⟩ := exists_glue (overHorn j σ) Nl S given_le uR uN fun m z hA hB ↦
    (value_of_mem_null ((toHorn j σ ≫ f).app m ⟨z, hA⟩) (arr.app m z) hB _).trans
      (congrArg (fun a ↦ (algebraEval q).app m (a, semiInertArrows.target.app m (arr.app m z)))
        (ConcreteCategory.congr_hom (NatTrans.congr_app halg m) ((toHorn j σ).app m ⟨z, hA⟩)))
  have hu : u ≫ q = S.ι ≫ arr ≫ semiInertArrows.target := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ ↦ ?_
    rcases given_le m hz with hA | hB
    · refine (congrArg (q.app m) (huR m z hz hA)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (valueMap_comp _ _ hR) m) ⟨z, hA⟩
    · refine (congrArg (q.app m) (huN m z hz hB)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (algebraEval_comp q) m) _
  have hl : HasLiftingProperty S.ι q :=
    SemiInertOver.innerAnodyneExtensions_horn_union_null σ hj q (mem_innerFibrations q)
  have sq : CommSq u S.ι q (arr ≫ semiInertArrows.target) := ⟨hu⟩
  have hL : ∀ m z (hz : z ∈ S.obj m), sq.lift.app m z = u.app m ⟨z, hz⟩ := fun m z hz ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_left m) ⟨z, hz⟩
  let D := matchedPairs chain semiInertArrows.source
  let g : (D : SSet.{u}) ⟶ nerve (SemiInertOver σ) := SemiInertOver.ofDomain σ
  have e₁ : ∀ m (p : (D : SSet.{u}).obj m),
      (SemiInertOver.toSimplex σ).app m (g.app m p) = p.1.1 := fun m p ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (SemiInertOver.ofDomain_toSimplex σ) m) p
  have e₂ : ∀ m (p : (D : SSet.{u}).obj m), arr.app m (g.app m p) = p.1.2 := fun m p ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (SemiInertOver.ofDomain_toArrows σ) m) p
  have hhorn : ∀ m (p : (D : SSet.{u}).obj m)
      (h : p.1.1 ∈ (Λ[N + 1 + 1, j.succ] : (Δ[N + 1 + 1] : SSet.{u}).Subcomplex).obj m),
      ∃ h', (g ≫ sq.lift).app m p = value (f.app m ⟨_, h⟩) p.1.2 h' := by
    intro m p h
    have h₁ : g.app m p ∈ (overHorn j σ).obj m := (congrArg (· ∈ _) (e₁ m p)).mpr h
    exact ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app hchain m) ⟨_, h⟩ :).trans p.2,
      (hL m _ (overHorn_le m h₁)).trans ((huR m _ _ h₁).trans
      (value_congr (congrArg (f.app m) (Subtype.ext (e₁ m p))) (e₂ m p) _))⟩
  refine ⟨
    { chain := chain
      algebra := alg
      map := g ≫ sq.lift
      map_proj := ?_
      map_null := fun m p hp ↦ ?_
      map_inert := fun v p hv hp ↦ ?_ }, rfl, rfl, hhorn⟩
  · rw [Category.assoc, sq.fac_right]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ semiInertArrows.target) (SemiInertOver.ofDomain_toArrows σ)).trans
        (Category.assoc _ _ _))
  · have hN : g.app m p ∈ Nl.obj m := (congrArg (· ∈ semiInertArrows.null.obj m) (e₂ m p)).mpr hp
    refine (hL m _ (Or.inr hN)).trans ((huN m _ _ hN).trans ?_)
    exact congrArg ((algebraEval q).app m) (Prod.ext (congrArg (alg.app m) (e₁ m p))
      (congrArg (semiInertArrows.target.app m) (e₂ m p)))
  · let v' : (Λ[N + 1 + 1, j.succ] : SSet.{u}) _⦋0⦌ := ⟨v, by rw [horn_obj_zero]; trivial⟩
    have h : p.1.1 ∈ (Λ[N + 1 + 1, j.succ] : (Δ[N + 1 + 1] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) :=
      (congrArg (· ∈ _) hv).mpr ((Λ[N + 1 + 1, j.succ] : SSet.{u}).σ 0 v').2
    obtain ⟨h', e⟩ := hhorn _ p h
    have ef : f.app _ ⟨_, h⟩ = (commutativeModules q).σ 0 (f.app _ v') :=
      (congrArg (f.app _) (Subtype.ext hv)).trans (NatTrans.naturality_apply f _ v')
    rw [e, value_congr ef rfl]
    exact isCoCartesianEdge_value _ _ hp _

include halg hchain in
/-- A filler restricts to the horn. -/
theorem restrict_eq_of_filler {Y : (commutativeModules q).obj (op ⦋N + 1⦌)}
    (hY₂ : CommutativeModuleSimplex.chain Y = SSet.yonedaEquiv.symm σ)
    (hY₁ : CommutativeModuleSimplex.algebra Y = alg)
    (hY : ∀ m (p : (matchedPairs (CommutativeModuleSimplex.chain Y) semiInertArrows.source :
        SSet.{u}).obj m)
      (h : p.1.1 ∈ (Λ[N + 1, j.succ] : (Δ[N + 1] : SSet.{u}).Subcomplex).obj m),
      ∃ h', (CommutativeModuleSimplex.map Y).app m p = value (f.app m ⟨_, h⟩) p.1.2 h')
    {m : SimplexCategoryᵒᵖ} (t : (Λ[N + 1, j.succ] : SSet.{u}).obj m) :
    (commutativeModules q).map (stdSimplex.objEquiv t.1).op Y = f.app m t := by
  have e₁ : (stdSimplex.map (stdSimplex.objEquiv t.1)).app m
      (stdSimplex.objEquiv.symm (𝟙 m.unop)) = t.1 := stdSimplex.ext _ _ fun _ ↦ rfl
  refine eq_of_value_eq ?_ ?_ fun k α s hx hy ↦ ?_
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hchain m) t :).symm
    exact (congrArg (fun φ ↦ φ.app m ((stdSimplex.map (stdSimplex.objEquiv t.1)).app m
      (stdSimplex.objEquiv.symm (𝟙 m.unop)))) hY₂).trans
      (congrArg ((SSet.yonedaEquiv.symm σ : Δ[N + 1] ⟶ NFin.{u}).app m) e₁)
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app halg m) t :).symm
    exact (congrArg (fun φ ↦ φ.app m ((stdSimplex.map (stdSimplex.objEquiv t.1)).app m
      (stdSimplex.objEquiv.symm (𝟙 m.unop)))) hY₁).trans (congrArg (alg.app m) e₁)
  · let t' : (Λ[N + 1, j.succ] : SSet.{u}).obj k := (Λ[N + 1, j.succ] : SSet.{u}).map α t
    let β : op ⦋N + 1⦌ ⟶ k := (stdSimplex.objEquiv t.1).op ≫ α
    have eY : (commutativeModules q).map α
        ((commutativeModules q).map (stdSimplex.objEquiv t.1).op Y) =
          (commutativeModules q).map β Y := (Functor.map_comp_apply _ _ _ _).symm
    obtain ⟨h₁, e⟩ := value_map_eq Y β s (eY ▸ hx)
    have e₀ : (stdSimplex.map β.unop).app k (stdSimplex.objEquiv.symm (𝟙 k.unop)) = t'.1 :=
      stdSimplex.ext _ _ fun _ ↦ rfl
    obtain ⟨h', e'⟩ := hY k ⟨((stdSimplex.map β.unop).app k
        (stdSimplex.objEquiv.symm (𝟙 k.unop)), s), h₁⟩ ((congrArg (· ∈ _) e₀).mpr t'.2)
    rw [value_congr eY rfl hx, e, e', value_congr
      ((congrArg (f.app k) (Subtype.ext e₀)).trans (NatTrans.naturality_apply f α t)) rfl h']

end Filling

variable (q) in
/-- Over an inner fibration the projection of the modules to algebras and pointed finite sets is
an inner fibration. -/
theorem innerFibration_proj [InnerFibration q] : InnerFibration (proj q) := by
  rw [innerFibration_iff]
  rintro _ _ _ @⟨N, i, h0, hn⟩
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt h0)
  obtain ⟨σ, hσ⟩ : ∃ σ : ComposableArrows FinPtd.{u} (N + 2),
      SSet.yonedaEquiv.symm σ = g ≫ snd _ _ :=
    ⟨_, SSet.yonedaEquiv.symm_apply_apply _⟩
  have halg : f ≫ toAlgebras q = (Λ[N + 2, j.succ] : (Δ[N + 2] : SSet.{u}).Subcomplex).ι ≫
      g ≫ fst _ _ := by
    rw [← Category.assoc, ← sq.w, Category.assoc, proj, lift_fst]
  have hchain : f ≫ toFinPointed q = (Λ[N + 2, j.succ] : (Δ[N + 2] : SSet.{u}).Subcomplex).ι ≫
      SSet.yonedaEquiv.symm σ := by
    rw [hσ, ← Category.assoc, ← sq.w, Category.assoc, proj, lift_snd]
  obtain ⟨Y, hY₂, hY₁, hY⟩ := exists_filler halg hchain (Fin.ne_of_lt hn)
  refine ⟨⟨⟨SSet.yonedaEquiv.symm (Y : (commutativeModules q).obj (op ⦋N + 2⦌)), ?_, ?_⟩⟩⟩
  · exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun t ↦
      restrict_eq_of_filler halg hchain hY₂ hY₁ hY t
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg ((proj q).app _) (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_))
    refine Prod.ext ?_ ?_
    · exact (congrArg SSet.yonedaEquiv hY₁).trans rfl
    · exact (congrArg SSet.yonedaEquiv (hY₂.trans hσ)).trans rfl

end commutativeModules

end InfinityCat
