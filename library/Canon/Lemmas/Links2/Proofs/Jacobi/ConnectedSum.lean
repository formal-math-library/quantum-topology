/-
Connected sums of Jacobi diagrams on a circle: the operations of the proofs and the official ones.
-/
import Canon.Jacobi.MixedConnSum
import Canon.Lemmas.Links2.Proofs.Jacobi.Mixed
import Canon.Lemmas.Links2.Proofs.Jacobi.Sites
import Canon.Lemmas.Links2.Proofs.Jacobi.Stack
import Canon.Other.Proofs.FiniteType.Jacobi.ConnectedSum

/-!
# Connected sums of Jacobi diagrams on a circle

Two Jacobi diagrams on a circle are cut open and joined to one diagram on a circle.  The proofs call
this operation `Canon.FiniteType.connectedSum` for closed diagrams, and
`Canon.FiniteType.connectedSumAction` if the second diagram has free legs too; the latter makes the
diagrams with free legs, modulo link relations, a module over the closed diagrams.  Both are cases
of the official connected sum `Jacobi.TangleSpace.connSum`, over every commutative ring in which `2`
is invertible.  The official module `Jacobi.MixedSpace.connSumModule` has the same action: its
scalars are the diagrams on an interval, which the proofs close to a circle.

## Main statements

* `Published2.Links.JacobiStack.closedSpaceEquiv_connectedSum`: closed diagrams.
* `Published2.Links.JacobiStack.mixedSpaceEquiv_connectedSumAction`: diagrams with free legs.
* `Published2.Links.JacobiStack.mixedSpaceEquiv_connectedSumAction_eq_smul`: the module.
-/

noncomputable section

open Jacobi Jacobi.TangleDiagram Canon.FiniteType Canon.FiniteType.JacobiDiagram
open Published2.Links.Jacobi

namespace Published2.Links.JacobiStack

section Skeleton

variable {X Y : Skeleton} {C : Type} {T : TangleDiagram (X.Component ⊕ C)} {D : JacobiDiagram X C}

/-- Replacing the components of the skeleton by others is renaming the sites. -/
theorem nonempty_matching_mapSkeleton (m : Matching T D) (e : X.Component ≃ Y.Component) :
    Nonempty (Matching (T.embedSites (isPartialInv_equiv (e.sumCongr (Equiv.refl C))))
      (D.mapSkeleton e)) := by
  let f : D.Ends → (D.mapSkeleton e).Ends := Sum.map id (mapSkeletonEnd D.numPoints e)
  have hf : Function.Bijective f :=
    Function.bijective_id.sumMap (mapSkeletonEnd_bijective D.numPoints e)
  refine Matching.nonempty_of_equiv (T := T.embedSites _) (D := D.mapSkeleton e)
    ((halfEdgeEquiv m.vertex m.leg).trans (Equiv.ofBijective f hf)) m.vertex
    (fun v i => rfl) (fun a => ?_) (fun y => ?_) fun c l hl => ?_
  · exact (mate_reboundary D D.colour (mapSkeletonEnd D.numPoints e) (mapSkeletonEnd_bijective _ _)
      (halfEdgeEquiv m.vertex m.leg a)).trans (congrArg f (m.mate_apply a))
  · refine List.ext_getElem ?_ fun i h h' => endVal_injective ?_
    · rw [List.length_map, List.length_ofFn]
      exact m.length_legs (e.symm y)
    · rw [List.getElem_map, List.getElem_ofFn]
      have key := m.leg_getElem (e.symm y) (i := i) (by rw [List.length_map] at h; exact h)
      exact (congrArg (fun a => endVal (f (.inr a))) key).trans
        (congrArg (fun z => Sum.inr (Sum.inl (z, i))) (e.apply_symm_apply y))
  · obtain ⟨j, hj, rfl⟩ := m.exists_leg_eq_inr hl
    exact ⟨j, congrArg (fun a => f (.inr a)) hj, rfl⟩

/-- The sites of the diagrams without legs are sites of the diagrams with coloured legs. -/
theorem isPartialInv_widen : Function.IsPartialInv
    (Sum.map id Empty.elim : X.Component ⊕ Empty → X.Component ⊕ C)
    (Sum.elim (fun x => some (.inl x)) fun _ => none) := by
  rintro (x | x) (y | y)
  exacts [by simp [eq_comm], by simp, x.elim, x.elim]

/-- A diagram without legs can be read as a diagram with coloured legs. -/
theorem nonempty_matching_widen {T : TangleDiagram (X.Component ⊕ Empty)}
    {D : JacobiDiagram X Empty} (m : Matching T D) :
    Nonempty (Matching (T.embedSites (isPartialInv_widen (C := C))) (D.widen C)) :=
  ⟨⟨m.vertex, m.leg, m.mate_apply, m.point, fun j => (D.colour j).elim⟩⟩

end Skeleton

section Site

variable {S : Type} [DecidableEq S] (s : S)

/-- The only site of a diagram as the site `s`. -/
theorem isPartialInv_site : Function.IsPartialInv (fun _ : Unit => s)
    fun t => if t = s then some () else none := fun _ t => by
  simp [eq_comm]

/-- The other sites have no legs. -/
theorem legs_embedSites_of_ne (D : TangleDiagram Unit) {t : S} (h : t ≠ s) :
    (D.embedSites (isPartialInv_site s)).legs t = [] :=
  congrArg (fun o : Option Unit => o.elim [] D.legs) (if_neg h)

/-- Where the legs have no order, or only a cyclic one, the diagram `D` may be joined to `E` before
or after the legs of `E`. -/
theorem iso_stack_unionAt {κ : S → SiteKind} (hs : κ s ≠ .interval) (D : TangleDiagram Unit)
    (E : TangleDiagram S) :
    Iso κ (E.stack (D.embedSites (isPartialInv_site s))) (unionAt s D E) := by
  refine ⟨Equiv.sumComm E.V D.V, Equiv.sumComm E.L D.L, Diagram.sum_comm E.graph D.graph,
    fun t => ?_⟩
  have e (l : List D.L) : ((E.legs t).map Sum.inl ++ l.map Sum.inr).map (Equiv.sumComm E.L D.L) =
      (E.legs t).map Sum.inr ++ l.map Sum.inl := legs_sumComm _ _
  by_cases h : t = s
  · subst h
    exact SameLegs.congr (congrArg (· ++ _) (if_pos rfl)) ((congrArg (fun o : Option Unit =>
      ((E.legs t).map Sum.inl ++ (o.elim [] D.legs).map Sum.inr).map (Equiv.sumComm E.L D.L))
        (if_pos rfl)).trans (e _)) (SameLegs.append_comm hs _ _)
  · exact SameLegs.congr (congrArg (· ++ _) (if_neg h)) ((congrArg (fun o : Option Unit =>
      ((E.legs t).map Sum.inl ++ (o.elim [] D.legs).map Sum.inr).map (Equiv.sumComm E.L D.L))
        (if_neg h)).trans (e _)) (SiteKind.SameLegs.of_eq _ (List.append_nil _).symm)

end Site

variable {C : Type}

/-- The only component of an interval as the only site of a diagram. -/
def intervalSite : Skeleton.interval.Component ⊕ Empty ≃ Unit where
  toFun _ := ()
  invFun _ := .inl (.inr 0)
  left_inv := by
    rintro ((x | x) | x)
    exacts [x.elim0, congrArg (Sum.inl ∘ Sum.inr) (Subsingleton.elim 0 x), x.elim]
  right_inv _ := rfl

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- A diagram on an interval, closed to a circle, is the official diagram with the same list of
legs. -/
theorem closedSpaceEquiv_closingEquiv {T : TangleDiagram (Skeleton.interval.Component ⊕ Empty)}
    {D : JacobiDiagram Skeleton.interval Empty} (m : Matching T D) :
    closedSpaceEquiv R (closingEquiv R (k := 0) (JacobiModule.mk D m.hasNoClosedComponent)) =
      TangleSpace.of R _ (T.embedSites (isPartialInv_equiv intervalSite)) := by
  obtain ⟨m'⟩ := nonempty_matching_mapSkeleton m intervalToCircle
  refine (congrArg _ ((closingEquiv_mk R D _).trans
    (JacobiSpace.cls_of m'.hasNoClosedComponent))).trans (closedSpaceEquiv_mk R ?_ _)
  have key : (T.embedSites (isPartialInv_equiv intervalSite)).embedSites
      (isPartialInv_equiv circleSites) = T.embedSites
        (isPartialInv_equiv (intervalToCircle.sumCongr (Equiv.refl Empty))) := by
    refine TangleDiagram.mk_legs_congr _ (funext fun s => ?_) ..
    rcases s with (x | x) | x
    · obtain rfl := Subsingleton.elim (α := Fin 1) 0 x
      rfl
    · exact x.elim0
    · exact x.elim
  rwa [key]

/-- **The connected sum of two closed diagrams on a circle is the official one.** -/
theorem closedSpaceEquiv_connectedSum (a b : ClosedJacobiSpace R Skeleton.circle) :
    closedSpaceEquiv R (connectedSum R a b) =
      TangleSpace.connSum R (fun _ : Unit => SiteKind.circle) () (.inr rfl)
        (closedSpaceEquiv R a) (closedSpaceEquiv R b) := by
  obtain ⟨a, rfl⟩ := (closingEquiv R (k := 0)).surjective a
  obtain ⟨b, rfl⟩ := (closingEquiv R (k := 0)).surjective b
  let p := (closedSpaceEquiv R).toLinearMap ∘ₗ (closingEquiv R (k := 0)).toLinearMap
  suffices h : JacobiSpace.stackProduct.compr₂ p =
      (TangleSpace.connSum R (fun _ : Unit => SiteKind.circle) () (.inr rfl)).compl₁₂ p p from
    (congrArg _ (connectedSum_closingEquiv R a b)).trans
      (LinearMap.congr_fun (LinearMap.congr_fun h a) b)
  refine JacobiModule.linearMap_ext fun D hD => JacobiModule.linearMap_ext fun E hE => ?_
  let T := toTangle D hD
  let T' := toTangle E hE
  let m : Matching T D := matchingToTangle D hD
  let m' : Matching T' E := matchingToTangle E hE
  obtain ⟨n⟩ := nonempty_matching_stack m m'
  refine (congrArg p (JacobiSpace.stackProduct_mk hD hE)).trans
    ((closedSpaceEquiv_closingEquiv R n).trans ?_)
  refine Eq.trans ?_ (congrArg₂ (fun a b => TangleSpace.connSum R (fun _ : Unit => SiteKind.circle)
    () (.inr rfl) a b) (closedSpaceEquiv_closingEquiv R m)
      (closedSpaceEquiv_closingEquiv R m')).symm
  refine Eq.trans ?_ (TangleSpace.connSum_of_of ..).symm
  refine Eq.trans ?_ (TangleSpace.of_iso (iso_stack_unionAt () (by simp) _ _)).symm
  refine congrArg _ (TangleDiagram.mk_legs_congr _ (funext fun t => ?_) ..)
  exact congrArg (fun l : List T.L => (T'.legs (.inl (.inr 0))).map Sum.inl ++ l.map Sum.inr)
    ((T.embedSites (isPartialInv_equiv intervalSite)).embedSites_legs_apply
      (isPartialInv_site ()) t).symm

variable [DecidableEq C]

/-- **The connected sum, along the circle, of a closed diagram and a diagram with free legs is the
official one**, for any colours of the legs. -/
theorem mixedSpaceEquiv_connectedSumAction (a : ClosedJacobiSpace R Skeleton.circle)
    (v : MixedJacobiSpace R Skeleton.circle C) :
    mixedSpaceEquiv R Skeleton.circle C (connectedSumAction R a v) =
      TangleSpace.connSum R (mixedKinds Sum.isLeft C) (.inl (.inl 0)) (.inr rfl)
        (closedSpaceEquiv R a) (mixedSpaceEquiv R Skeleton.circle C v) := by
  obtain ⟨a, rfl⟩ := (closingEquiv R (k := 0)).surjective a
  obtain ⟨v, rfl⟩ := (mixedClosingEquiv R (k := 0)).surjective v
  obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ v
  let t := (mixedSpaceEquiv R Skeleton.circle C).toLinearMap
  let q := (mixedClosingEquiv R (k := 0) (C := C)).toLinearMap ∘ₗ (linkRelations R).mkQ
  let p := (closingEquiv R (k := 0)).toLinearMap
  suffices h : ((connectedSumAction R).compl₁₂ p q).compr₂ t =
      (TangleSpace.connSum R (mixedKinds Sum.isLeft C) (.inl (.inl 0)) (.inr rfl)).compl₁₂
        ((closedSpaceEquiv R).toLinearMap ∘ₗ p) (t ∘ₗ q) from
    LinearMap.congr_fun (LinearMap.congr_fun h a) v
  refine JacobiModule.linearMap_ext fun D hD => JacobiModule.linearMap_ext fun E hE => ?_
  have hD' : (D.widen C).HasNoClosedComponent := hD
  let T := toTangle D hD
  let T' := toTangle E hE
  let m : Matching T D := matchingToTangle D hD
  let m' : Matching T' E := matchingToTangle E hE
  obtain ⟨m₁⟩ := nonempty_matching_widen (C := C) m
  obtain ⟨m₂⟩ := nonempty_matching_stack m₁ m'
  obtain ⟨m₃⟩ := nonempty_matching_mapSkeleton m₂ intervalToCircle
  obtain ⟨m₄⟩ := nonempty_matching_mapSkeleton m' intervalToCircle
  have e₁ : q (JacobiModule.mk E hE) =
      (linkRelations R).mkQ (JacobiModule.mk (E.mapSkeleton intervalToCircle)
        m₄.hasNoClosedComponent) :=
    congrArg (linkRelations R).mkQ
      ((JacobiSpace.closeStrand_mk R E hE).trans (JacobiSpace.cls_of _))
  have e₂ : connectedSumAction R (p (JacobiModule.mk D hD)) (q (JacobiModule.mk E hE)) =
      (linkRelations R).mkQ (JacobiModule.mk (((D.widen C).stack E).mapSkeleton intervalToCircle)
        m₃.hasNoClosedComponent) := by
    refine (connectedSumAction_mixedClosingEquiv R _ _).trans (congrArg (linkRelations R).mkQ ?_)
    rw [JacobiSpace.widen_mk, JacobiSpace.cls_of hD']
    exact (congrArg _ (JacobiSpace.stackProduct_mk hD' hE)).trans
      ((JacobiSpace.closeStrand_mk R _ _).trans (JacobiSpace.cls_of _))
  refine (congrArg t e₂).trans ((mixedSpaceEquiv_mk R m₃ _).trans ?_)
  refine Eq.trans ?_ (congrArg₂ (fun a v => TangleSpace.connSum R (mixedKinds Sum.isLeft C)
    (.inl (.inl 0)) (.inr rfl) a v) (closedSpaceEquiv_closingEquiv R m)
      ((congrArg t e₁).trans (mixedSpaceEquiv_mk R m₄ _))).symm
  refine Eq.trans ?_ (TangleSpace.connSum_of_of ..).symm
  refine Eq.trans ?_ (TangleSpace.of_iso (iso_stack_unionAt _
    (show SiteKind.circle ≠ SiteKind.interval by decide) _ _)).symm
  refine congrArg _ (TangleDiagram.mk_legs_congr _ (funext fun t => ?_) ..)
  let D₀ := T.embedSites (isPartialInv_equiv intervalSite)
  rcases t with (x | x) | c
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 x
    exact congrArg (fun l : List T.L => (T'.legs (.inl (.inr 0))).map (Sum.inl (β := T.L)) ++
      l.map Sum.inr) (D₀.embedSites_legs_apply (isPartialInv_site _) ()).symm
  · exact x.elim0
  · exact congrArg (fun l : List T.L => (T'.legs (.inr c)).map (Sum.inl (β := T.L)) ++
      l.map Sum.inr) (legs_embedSites_of_ne (S := Skeleton.circle.Component ⊕ C) (.inl (.inl 0)) D₀
        (t := .inr c) Sum.inr_ne_inl).symm

/-- The strand of a string link as the only component of an interval. -/
def strandSite : StringLinkStrand 1 ≃ Skeleton.interval.Component ⊕ Empty where
  toFun i := .inl (.inr i)
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv := by
    rintro ((x | x) | x)
    exacts [x.elim0, congrArg (Sum.inl ∘ Sum.inr) (Subsingleton.elim (α := Fin 1) _ _), x.elim]

/-- The space of closed diagrams on an interval, as the official algebra of diagrams on one
strand. -/
def intervalEquiv (R : Type*) [CommRing R] :
    ClosedJacobiSpace R Skeleton.interval ≃ₗ[R] stringLinkAlgebra R 1 :=
  spaceEquiv R strandSite fun _ => rfl

/-- **The diagrams with free legs are the official module over the diagrams on an interval**, when
the proofs close the scalars to a circle. -/
theorem mixedSpaceEquiv_connectedSumAction_eq_smul (a : ClosedJacobiSpace R Skeleton.interval)
    (v : MixedJacobiSpace R Skeleton.circle C) :
    letI := MixedSpace.connSumModule R Sum.isLeft C (.inl 0 : Skeleton.circle.Component)
    mixedSpaceEquiv R Skeleton.circle C (connectedSumAction R (closingEquiv R a) v) =
      intervalEquiv R a • mixedSpaceEquiv R Skeleton.circle C v := by
  refine (mixedSpaceEquiv_connectedSumAction R _ v).trans (LinearMap.congr_fun ?_ _)
  let κ : Skeleton.circle.Component ⊕ C → SiteKind := mixedKinds Sum.isLeft C
  suffices h : TangleSpace.connSum R κ (.inl (.inl 0)) (.inr rfl) ∘ₗ
      (closedSpaceEquiv R).toLinearMap ∘ₗ (closingEquiv R (k := 0)).toLinearMap =
        TangleSpace.strandSum R κ (.inl (.inl 0)) (.inr rfl) ∘ₗ (intervalEquiv R).toLinearMap from
    LinearMap.congr_fun h a
  refine JacobiModule.linearMap_ext fun D hD => TangleSpace.hom_ext fun E => ?_
  obtain ⟨T, ⟨m⟩⟩ := exists_matching_embedSites strandSite D hD
  have e₁ : intervalEquiv R (JacobiModule.mk D hD) = TangleSpace.of R _ T := spaceEquiv_mk R _ m hD
  refine (congrArg (fun a => TangleSpace.connSum R κ (.inl (.inl 0)) (.inr rfl) a _)
    (closedSpaceEquiv_closingEquiv R m)).trans ((TangleSpace.connSum_of_of ..).trans ?_)
  refine Eq.trans ?_ (congrArg (fun a => TangleSpace.strandSum R κ (.inl (.inl 0)) (.inr rfl) a
    (TangleSpace.of R κ E)) e₁).symm
  exact (TangleSpace.strandSum_of_of ..).symm

end Published2.Links.JacobiStack
