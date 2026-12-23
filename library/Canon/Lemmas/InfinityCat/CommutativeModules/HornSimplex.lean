import Canon.Lemmas.InfinityCat.CommutativeModules.NullReflection
import Canon.Lemmas.InfinityCat.CommutativeModules.ProjInner
import Canon.Lemmas.InfinityCat.LocallyCoCartesian

/-!
# Transport edges of modules fill horns over their image

An edge of modules over commutative algebras gives a family on the semi-inert maps over one step
of pointed finite sets.  If this family is a transport, the edge fills the horns over its image:
a horn gives values on the part of a horn of families, these extend to all semi-inert maps with
times, and the extension read along the simplex is a simplex of modules (Lurie, *Higher algebra*,
Theorem 3.4.4.3).

## Main definitions and results

* `InfinityCat.commutativeModules.edgeFamily`: the family of an edge.
* `InfinityCat.commutativeModules.fillsHornsOverEdge_of_isTransport`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- An initial edge is sent to itself by the collapse. -/
theorem collapseFirst_apply_zero (n : ℕ) (l : Fin (n + 3)) :
    (collapseFirst n).toOrderHom l = 0 ↔ l = 0 := by
  change (if l = 0 then (0 : Fin 2) else 1) = 0 ↔ l = 0
  split_ifs with h <;> simp [h]

namespace commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The semi-inert maps over the chain of a simplex match it. -/
theorem toSimplex_comp_yonedaEquiv_symm {n : ℕ} (σ : ComposableArrows FinPtd.{u} n) :
    SemiInertOver.toSimplex σ ≫ SSet.yonedaEquiv.symm σ =
      nerveMap (SemiInertOver.toArrows σ) ≫ semiInertArrows.source :=
  by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    exact ((SemiInertOver.toDomain σ).app m (z :)).2

/-- The map of pointed finite sets under an edge of modules, as a chain. -/
noncomputable abbrev edgeChain (e : (commutativeModules q) _⦋1⦌) : ComposableArrows FinPtd.{u} 1 :=
  (toFinPointed q).app _ e

variable (q) in
/-- The family on semi-inert maps of an edge of modules. -/
noncomputable def edgeFamily (e : (commutativeModules q) _⦋1⦌) :
    nerve (SemiInertOver (edgeChain e)) ⟶ C :=
  valueMap q (SemiInertOver.toSimplex _ ≫ SSet.yonedaEquiv.symm e)
    (nerveMap (SemiInertOver.toArrows _)) (by
      rw [Category.assoc, show SSet.yonedaEquiv.symm e ≫ toFinPointed q =
          SSet.yonedaEquiv.symm ((toFinPointed q).app _ e) from SSet.yonedaEquiv.injective
        ((SSet.yonedaEquiv_comp _ _).trans
          ((congrArg ((toFinPointed q).app _) (SSet.yonedaEquiv.apply_symm_apply e)).trans
            (SSet.yonedaEquiv.apply_symm_apply _).symm))]
      exact toSimplex_comp_yonedaEquiv_symm _)

section Horn

variable (σ : ComposableArrows FinPtd.{u} 1) (n : ℕ)

/-- The position in the simplex of a semi-inert map over the step with a time. -/
def position : SemiInertOver σ × Fin (n + 2) →
    Fin (n + 3) := fun a ↦ if SemiInertOver.lev a.1 = 0 then 0 else a.2.succ

/-- Arrows do not lower positions. -/
theorem position_mono {a b : SemiInertOver σ × Fin (n + 2)} (f : a ⟶ b) :
    position σ n a ≤ position σ n b := by
  unfold position
  split_ifs with ha hb hb
  · exact le_rfl
  · exact Fin.zero_le _
  · exact absurd (le_antisymm ((leOfHom f.1.hom.left).trans hb.le) (Fin.zero_le _)) ha
  · exact Fin.succ_le_succ_iff.2 (leOfHom f.2)

/-- The positions along a chain, as a simplex. -/
def positionMap : nerve (SemiInertOver σ × Fin (n + 2)) ⟶ Δ[n + 2] where
  app m := ↾fun x ↦ stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun k ↦ position σ n ((x : ComposableArrows (SemiInertOver σ × Fin (n + 2))
      m.unop.len).obj k), fun _ _ h ↦ position_mono σ n
        ((x : ComposableArrows (SemiInertOver σ × Fin (n + 2)) m.unop.len).map (homOfLE h))⟩)
  naturality _ _ _ := rfl

/-- Collapsing the position gives the position in the step. -/
theorem collapseFirst_position (a : SemiInertOver σ × Fin (n + 2)) :
    (collapseFirst n).toOrderHom (position σ n a) = SemiInertOver.lev a.1 := by
  unfold position
  split_ifs with ha
  · exact ((collapseFirst_apply_zero n 0).2 rfl).trans ha.symm
  · rw [Fin.eq_one_of_ne_zero _ ha]
    exact Fin.eq_one_of_ne_zero _ fun h ↦ Fin.succ_ne_zero _ ((collapseFirst_apply_zero n _).1 h)

/-- The chain of the collapsed simplex. -/
abbrev collapsedChain : ComposableArrows FinPtd.{u} (n + 2) :=
  (collapseFirst n).toOrderHom.monotone.functor ⋙ σ

/-- A semi-inert map over the collapsed chain as one over the step with a time. -/
def toTimes : SemiInertOver (collapsedChain σ n) ⥤ SemiInertOver σ × Fin (n + 2) :=
  Functor.prod'
    { obj := fun a ↦
        (⟨{ left := (collapseFirst n).toOrderHom a.obj.left
            right := a.obj.right
            hom := a.obj.hom }, a.property⟩ : SemiInertOver σ)
      map := fun g ↦ ObjectProperty.homMk
        { left := homOfLE ((collapseFirst n).toOrderHom.monotone (leOfHom g.hom.left))
          right := g.hom.right
          w := g.hom.w } }
    { obj := fun a ↦ (⟨(a.obj.left : ℕ) - 1, by have := a.obj.left.isLt; omega⟩ : Fin (n + 2))
      map := fun g ↦ homOfLE (Fin.le_def.2 (Nat.sub_le_sub_right (leOfHom g.hom.left) 1)) }

/-- The position of a semi-inert map over the collapsed chain is its own. -/
theorem position_toTimes (a : SemiInertOver (collapsedChain σ n)) :
    position σ n ((toTimes σ n).obj a) = SemiInertOver.lev a := by
  unfold position
  split_ifs with ha
  · exact ((collapseFirst_apply_zero n _).1 ha).symm
  · have : a.obj.left ≠ 0 := fun h ↦ ha ((collapseFirst_apply_zero n _).2 h)
    refine Fin.ext ?_
    change ((a.obj.left : ℕ) - 1) + 1 = (a.obj.left : ℕ)
    have : (a.obj.left : ℕ) ≠ 0 := fun h ↦ this (Fin.ext h)
    omega

/-- The semi-inert maps with times to the semi-inert maps. -/
abbrev timedArrows : nerve (SemiInertOver σ × Fin (n + 2)) ⟶ semiInertArrows.{u} :=
  nerveMap (CategoryTheory.Prod.fst _ _ ⋙ SemiInertOver.toArrows σ)

/-- Positions match the sources of the semi-inert maps. -/
theorem positionMap_comp :
    positionMap σ n ≫ stdSimplex.map (collapseFirst n) ≫ SSet.yonedaEquiv.symm σ =
      timedArrows σ n ≫ semiInertArrows.source := by
  refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  let c : ComposableArrows (SemiInertOver σ × Fin (n + 2)) m.unop.len := z
  refine CategoryTheory.Functor.hext (fun i ↦ congrArg σ.obj (collapseFirst_position σ n (c.obj i)))
    fun i j f ↦ ?_
  have key : ∀ {a b a' b' : Fin 2} (g : a ⟶ b) (g' : a' ⟶ b'), a = a' → b = b' →
      HEq (σ.map g) (σ.map g') := by
    intro a b a' b' g g' ha hb
    subst ha hb
    rw [Subsingleton.elim g g']
  exact key _ _ (collapseFirst_position σ n _) (collapseFirst_position σ n _)

end Horn

/-- Simplices of modules with given restriction to a simplicial subset of the simplex, read off
from their chain, algebras and values. -/
theorem map_eq_of_value_eq {N : ℕ} {A : (Δ[N] : SSet.{u}).Subcomplex}
    {σ : ComposableArrows FinPtd.{u} N}
    {alg : (Δ[N] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})}
    {f : (A : SSet.{u}) ⟶ commutativeModules q}
    (halg : f ≫ toAlgebras q = A.ι ≫ alg)
    (hchain : f ≫ toFinPointed q = A.ι ≫ SSet.yonedaEquiv.symm σ)
    {Y : (commutativeModules q).obj (op ⦋N⦌)}
    (hY₂ : CommutativeModuleSimplex.chain Y = SSet.yonedaEquiv.symm σ)
    (hY₁ : CommutativeModuleSimplex.algebra Y = alg)
    (hY : ∀ m (p : (matchedPairs (CommutativeModuleSimplex.chain Y) semiInertArrows.source :
        SSet.{u}).obj m) (h : p.1.1 ∈ A.obj m),
      ∃ h', (CommutativeModuleSimplex.map Y).app m p = value (f.app m ⟨_, h⟩) p.1.2 h')
    {m : SimplexCategoryᵒᵖ} (t : (A : SSet.{u}).obj m) :
    (commutativeModules q).map (stdSimplex.objEquiv t.1).op Y = f.app m t := by
  have e₁ : (stdSimplex.map (stdSimplex.objEquiv t.1)).app m
      (stdSimplex.objEquiv.symm (𝟙 m.unop)) = t.1 := stdSimplex.ext _ _ fun _ ↦ rfl
  refine eq_of_value_eq ?_ ?_ fun k α s hx hy ↦ ?_
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hchain m) t :).symm
    exact (congrArg (fun φ ↦ φ.app m ((stdSimplex.map (stdSimplex.objEquiv t.1)).app m
      (stdSimplex.objEquiv.symm (𝟙 m.unop)))) hY₂).trans
      (congrArg ((SSet.yonedaEquiv.symm σ : Δ[N] ⟶ NFin.{u}).app m) e₁)
  · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app halg m) t :).symm
    exact (congrArg (fun φ ↦ φ.app m ((stdSimplex.map (stdSimplex.objEquiv t.1)).app m
      (stdSimplex.objEquiv.symm (𝟙 m.unop)))) hY₁).trans (congrArg (alg.app m) e₁)
  · let t' : (A : SSet.{u}).obj k := (A : SSet.{u}).map α t
    let β : op ⦋N⦌ ⟶ k := (stdSimplex.objEquiv t.1).op ≫ α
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

open LabelledSemiInert in
/-- **Transport edges fill the horns over their image.** -/
theorem fillsHornsOverEdge_of_isTransport [InnerFibration q] (e : (commutativeModules q) _⦋1⦌)
    (hkan : ∀ F : nerve (LabelledSemiInert (edgeChain e)) ⟶ C,
      IsAdmissible q F →
        KanExtension.IsRightKanExtension q IsPure F ∧
          KanExtension.IsRightKanExtension q
            (fun a : ObjectProperty.FullSubcategory IsInitialPart ↦ IsPure a.obj)
            (nerveMap (ObjectProperty.ι _) ≫ F))
    (hext : ∀ G : nerve (SemiInertOver (edgeChain e)) ⟶ C,
      SemiInertOver.IsInertPreserving _ q G →
        ∃ F, IsAdmissible q F ∧ nerveMap (ofSemiInert _) ≫ F = G)
    (he : IsTransport q (edgeFamily q e)) :
    FillsHornsOverEdge (proj q) e := by
  intro n σ₀ hσ₀ hd
  let σ : ComposableArrows FinPtd.{u} 1 := edgeChain e
  let arr := timedArrows σ n
  let coll : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.map (collapseFirst n)
  let alg : (Δ[n + 2] : SSet.{u}) ⟶ (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) :=
    coll ≫ SSet.yonedaEquiv.symm ((toAlgebras q).app _ e)
  have hsymm : ∀ {W : SSet.{u}} (π : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u} ⟶ W),
      SSet.yonedaEquiv.symm ((proj q).app _ e) ≫ π =
        SSet.yonedaEquiv.symm (π.app _ ((proj q).app _ e)) := fun π ↦
    SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ((congrArg (π.app _)
      (SSet.yonedaEquiv.apply_symm_apply _)).trans (SSet.yonedaEquiv.apply_symm_apply _).symm))
  have hproj : ∀ {W : SSet.{u}} (π : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) ⊗ NFin.{u} ⟶ W),
      σ₀ ≫ proj q ≫ π = Λ[n + 2, 0].ι ≫ coll ≫
        SSet.yonedaEquiv.symm (π.app _ ((proj q).app _ e)) := fun π ↦ by
    rw [← Category.assoc, hσ₀, Category.assoc, Category.assoc]
    exact congrArg (fun φ ↦ Λ[n + 2, 0].ι ≫ coll ≫ φ) (hsymm π)
  have halg : σ₀ ≫ toAlgebras q = Λ[n + 2, 0].ι ≫ alg := by
    refine Eq.trans ?_ (hproj (fst _ _))
    rw [proj, lift_fst]
  have hchain : σ₀ ≫ toFinPointed q = Λ[n + 2, 0].ι ≫ coll ≫ SSet.yonedaEquiv.symm σ := by
    refine Eq.trans ?_ (hproj (snd _ _))
    rw [proj, lift_snd]
  -- the part of a horn
  let A : (nerve (SemiInertOver σ × Fin (n + 2))).Subcomplex :=
    (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).preimage (positionMap σ n)
  let toH : (A : SSet.{u}) ⟶ (Λ[n + 2, 0] : SSet.{u}) :=
    Subcomplex.lift (A.ι ≫ positionMap σ n) (by rintro m - ⟨z, rfl⟩; exact z.2)
  let Nl := semiInertArrows.null.preimage arr
  have hA : (toH ≫ σ₀) ≫ toFinPointed q = (A.ι ≫ arr) ≫ semiInertArrows.source := by
    rw [Category.assoc, hchain, Category.assoc, ← positionMap_comp]
    rfl
  have hle : SemiInertOver.hornPart σ (n + 1) ≤ A ⊔ Nl := by
    rintro m z (⟨t, ht⟩ | h)
    · refine Or.inl ((Set.ne_univ_iff_exists_notMem _).2 ⟨t.succ, fun hh ↦ hh.elim
        (fun ⟨i, hi⟩ ↦ ?_) (Fin.succ_ne_zero t)⟩)
      change position σ n ((z : ComposableArrows _ _).obj i) = t.succ at hi
      unfold position at hi
      split_ifs at hi with hl
      · exact Fin.succ_ne_zero t hi.symm
      · exact ht i (Fin.eq_one_of_ne_zero _ hl) (Fin.succ_injective _ hi)
    · exact Or.inr h
  have hge : A ≤ SemiInertOver.hornPart σ (n + 1) := by
    intro m z hz
    obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).1 hz
    obtain ⟨t, rfl⟩ := Fin.eq_succ_of_ne_zero (fun h : l = 0 ↦ hl (Or.inr h))
    refine Or.inl ⟨t, fun i hi e ↦ hl (Or.inl ⟨i, ?_⟩)⟩
    change position σ n ((z : ComposableArrows _ _).obj i) = t.succ
    rw [position, if_neg (by rw [hi]; exact one_ne_zero), e]
  let uN : (Nl : SSet.{u}) ⟶ C :=
    lift (Nl.ι ≫ positionMap σ n ≫ alg) (Nl.ι ≫ arr ≫ semiInertArrows.target) ≫ algebraEval q
  obtain ⟨h, hhA, hhN⟩ := exists_glue A Nl (SemiInertOver.hornPart σ (n + 1)) hle
    (valueMap q (toH ≫ σ₀) (A.ι ≫ arr) hA) uN fun m z hzA hzN ↦
      (value_of_mem_null ((toH ≫ σ₀).app m ⟨z, hzA⟩) (arr.app m z) hzN _).trans
        (congrArg (fun a ↦ (algebraEval q).app m (a, semiInertArrows.target.app m (arr.app m z)))
          (ConcreteCategory.congr_hom (NatTrans.congr_app halg m) (toH.app m ⟨z, hzA⟩)))
  have hhv : h ≫ q = (SemiInertOver.hornPart σ (n + 1)).ι ≫
      nerveMap (CategoryTheory.Prod.fst _ _) ≫ SemiInertOver.target σ := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, hz⟩ ↦ ?_
    rcases hle m hz with hzA | hzN
    · refine (congrArg (q.app m) (hhA m z hz hzA)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (valueMap_comp _ _ hA) m) ⟨z, hzA⟩
    · refine (congrArg (q.app m) (hhN m z hz hzN)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (algebraEval_comp q) m) _
  -- the slices
  have hsliceA : ∀ (t : Fin (n + 2)) m (z : (nerve (SemiInertOver σ)).obj m),
      (KanExtension.slice _ t).app m z ∈ A.obj m := fun t m z ↦ by
    obtain ⟨l, hl⟩ := exists_ne t
    refine (Set.ne_univ_iff_exists_notMem _).2 ⟨l.succ, fun hh ↦ hh.elim
      (fun ⟨i, hi⟩ ↦ ?_) (Fin.succ_ne_zero l)⟩
    change position σ n (((z : ComposableArrows (SemiInertOver σ) _)).obj i, t) = l.succ at hi
    unfold position at hi
    split_ifs at hi
    · exact Fin.succ_ne_zero l hi.symm
    · exact hl (Fin.succ_injective _ hi).symm
  have hinert : ∀ t, SemiInertOver.IsInertPreserving σ q
      (Subcomplex.lift (KanExtension.slice _ t) (by
        rintro m _ ⟨z, rfl⟩
        exact SemiInertOver.slice_mem_hornPart n.succ_pos t m z) ≫ h) := fun t ↦ by
    refine ⟨by rw [Category.assoc, hhv]; rfl, fun a b g hab hg ↦ ?_⟩
    let z : (nerve (SemiInertOver σ)) _⦋1⦌ := (nerve.edgeMk g).edge
    let v : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ :=
      ⟨stdSimplex.obj₀Equiv.symm (position σ n (a, t)), by rw [horn_obj_zero]; trivial⟩
    have ev : toH.app _ ⟨_, hsliceA t _ z⟩ = (Λ[n + 2, 0] : SSet.{u}).σ 0 v := by
      refine Subtype.ext (stdSimplex.ext _ _ fun i ↦ ?_)
      have : ∀ i, position σ n ((((KanExtension.slice _ t).app _ z :) :
          ComposableArrows (SemiInertOver σ × Fin (n + 2)) 1).obj i) = position σ n (a, t) := by
        intro i
        change position σ n (((ComposableArrows.mk₁ g).obj i), t) = position σ n (a, t)
        match i with
        | 0 => rfl
        | 1 =>
          change position σ n (b, t) = position σ n (a, t)
          simp only [position, hab]
      exact this i
    refine (congrArg (IsCoCartesianEdge q) (hhA _ _ _ (hsliceA t _ z))).mpr ?_
    let ψ := (toH ≫ σ₀).app _ ⟨_, hsliceA t _ z⟩
    have eψ : ψ = (commutativeModules q).σ 0 (σ₀.app _ v) :=
      (congrArg (σ₀.app _) ev).trans (NatTrans.naturality_apply σ₀ _ v)
    change IsCoCartesianEdge q (value ψ (arr.app _ ((KanExtension.slice _ t).app _ z)) _)
    refine (congrArg (IsCoCartesianEdge q) (value_congr eψ rfl _)).mpr ?_
    refine isCoCartesianEdge_value _ _ ?_ _
    exact hg
  have htr : Subcomplex.lift (KanExtension.slice _ 0) (by
      rintro m _ ⟨z, rfl⟩
      exact SemiInertOver.slice_mem_hornPart n.succ_pos 0 m z) ≫ h = edgeFamily q e := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine (hhA m _ _ (hsliceA 0 m z)).trans ?_
    change value ((toH ≫ σ₀).app m ⟨_, hsliceA 0 m z⟩)
      (arr.app m ((KanExtension.slice _ 0).app m z)) _ =
        value ((SemiInertOver.toSimplex _ ≫ SSet.yonedaEquiv.symm e).app m z)
          ((nerveMap (SemiInertOver.toArrows _)).app m z) _
    refine value_congr ?_ rfl _
    let t : (Δ[1] : SSet.{u}).obj m := (SemiInertOver.toSimplex σ).app m z
    have et : toH.app m ⟨_, hsliceA 0 m z⟩ =
        (Λ[n + 2, 0] : SSet.{u}).map (stdSimplex.objEquiv t).op (hornInitialEdge n) := by
      refine Subtype.ext (stdSimplex.ext _ _ fun i ↦ ?_)
      change position σ n (((z : ComposableArrows (SemiInertOver σ) _)).obj i, (0 : Fin (n + 2))) =
        ![(0 : Fin (n + 3)), 1] (SemiInertOver.lev ((z : ComposableArrows (SemiInertOver σ) _).obj i))
      generalize (z : ComposableArrows (SemiInertOver σ) _).obj i = a
      unfold position
      split_ifs with ha
      · rw [ha]; rfl
      · rw [Fin.eq_one_of_ne_zero _ ha]; rfl
    refine (congrArg (σ₀.app m) et).trans ((NatTrans.naturality_apply σ₀ _ _).trans ?_)
    exact congrArg ((commutativeModules q).map (stdSimplex.objEquiv t).op) hd
  obtain ⟨G, hG, hGv⟩ := SemiInertOver.exists_extension_hornPart (σ := σ) n.succ_pos hkan hext
    SemiInertOver.innerAnodyneExtensions_hornInitialPart h hhv hinert (by rw [htr]; exact he)
  -- the simplex
  let σ' := collapsedChain σ n
  have hσ' : (SSet.yonedaEquiv.symm σ' : Δ[n + 2] ⟶ NFin.{u}) =
      coll ≫ SSet.yonedaEquiv.symm σ :=
    SSet.yonedaEquiv.injective (by
      erw [Equiv.apply_symm_apply])
  let j : nerve (SemiInertOver σ') ⟶ nerve (SemiInertOver σ × Fin (n + 2)) :=
    nerveMap (toTimes σ n)
  let D := matchedPairs (SSet.yonedaEquiv.symm σ' : Δ[n + 2] ⟶ NFin.{u}) semiInertArrows.source
  let g : (D : SSet.{u}) ⟶ nerve (SemiInertOver σ × Fin (n + 2)) := SemiInertOver.ofDomain σ' ≫ j
  have e₁ : ∀ m (p : (D : SSet.{u}).obj m), (positionMap σ n).app m (g.app m p) = p.1.1 :=
    fun m p ↦ by
      refine Eq.trans ?_
        (ConcreteCategory.congr_hom (NatTrans.congr_app (SemiInertOver.ofDomain_toSimplex σ') m) p)
      exact stdSimplex.ext _ _ fun i ↦ position_toTimes σ n _
  have e₂ : ∀ m (p : (D : SSet.{u}).obj m), arr.app m (g.app m p) = p.1.2 := fun m p ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app (SemiInertOver.ofDomain_toArrows σ') m) p
  have hG' : ∀ m z (hz : z ∈ (SemiInertOver.hornPart σ (n + 1)).obj m),
      G.app m z = h.app m ⟨z, hz⟩ := fun m z hz ↦
    ConcreteCategory.congr_hom (NatTrans.congr_app hG m) ⟨z, hz⟩
  have hchain' : σ₀ ≫ toFinPointed q = Λ[n + 2, 0].ι ≫ SSet.yonedaEquiv.symm σ' := by
    rw [hσ', hchain]
  have hhorn : ∀ m (p : (D : SSet.{u}).obj m)
      (hp : p.1.1 ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj m),
      ∃ h', (g ≫ G).app m p = value (σ₀.app m ⟨_, hp⟩) p.1.2 h' := fun m p hp ↦ by
    have hgA : g.app m p ∈ A.obj m := (congrArg (· ∈ _) (e₁ m p)).mpr hp
    exact ⟨(ConcreteCategory.congr_hom (NatTrans.congr_app hchain' m) ⟨_, hp⟩ :).trans p.2,
      (hG' m _ (hge m hgA)).trans ((hhA m _ _ hgA).trans
        (value_congr (congrArg (σ₀.app m) (Subtype.ext (e₁ m p))) (e₂ m p) _))⟩
  let Y : CommutativeModuleSimplex q ⦋n + 2⦌ :=
    { chain := SSet.yonedaEquiv.symm σ'
      algebra := alg
      map := g ≫ G
      map_proj := by
        rw [Category.assoc, hGv]
        exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun p ↦
          congrArg (semiInertArrows.target.app m) (e₂ m p)
      map_null := fun m p hp ↦ by
        have hN : g.app m p ∈ Nl.obj m :=
          (congrArg (· ∈ semiInertArrows.null.obj m) (e₂ m p)).mpr hp
        refine (hG' m _ (Or.inr hN)).trans ((hhN m _ _ hN).trans ?_)
        exact congrArg ((algebraEval q).app m) (Prod.ext (congrArg (alg.app m) (e₁ m p))
          (congrArg (semiInertArrows.target.app m) (e₂ m p)))
      map_inert := fun v p hv hp ↦ by
        let v' : (Λ[n + 2, 0] : SSet.{u}) _⦋0⦌ := ⟨v, by rw [horn_obj_zero]; trivial⟩
        have hm : p.1.1 ∈ (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) :=
          (congrArg (· ∈ _) hv).mpr ((Λ[n + 2, 0] : SSet.{u}).σ 0 v').2
        obtain ⟨h', eh⟩ := hhorn _ p hm
        have ef : σ₀.app _ ⟨_, hm⟩ = (commutativeModules q).σ 0 (σ₀.app _ v') :=
          (congrArg (σ₀.app _) (Subtype.ext hv)).trans (NatTrans.naturality_apply σ₀ _ v')
        rw [eh, value_congr ef rfl]
        exact isCoCartesianEdge_value _ _ hp _ }
  refine ⟨SSet.yonedaEquiv.symm (Y : (commutativeModules q).obj (op ⦋n + 2⦌)), ?_, ?_⟩
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
    exact map_eq_of_value_eq (Y := (Y : (commutativeModules q).obj (op ⦋n + 2⦌))) halg hchain'
      rfl rfl hhorn t
  · refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
      ((congrArg ((proj q).app _) (SSet.yonedaEquiv.apply_symm_apply _)).trans ?_))
    refine Prod.ext ?_ ?_
    · exact (congrArg SSet.yonedaEquiv
        (congrArg (coll ≫ ·) (hsymm (fst _ _)).symm : alg = coll ≫ _ ≫ _)).trans
          (SSet.yonedaEquiv_comp _ _)
    · exact (congrArg SSet.yonedaEquiv
        (hσ'.trans (congrArg (coll ≫ ·) (hsymm (snd _ _)).symm))).trans (SSet.yonedaEquiv_comp _ _)

end commutativeModules

end InfinityCat
