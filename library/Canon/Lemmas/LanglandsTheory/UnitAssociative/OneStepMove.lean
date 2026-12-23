import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.LanglandsTheory.Family.SectionPushes
import Canon.Lemmas.LanglandsTheory.UnitAssociative.PartValues
import Canon.Lemmas.LanglandsSpectral.HK.Family.SectionsOperators
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalValue

/-!
# Moves at outputs along which points correspond

If pullback along the transports to the end of an output is an equivalence, a universal value there
is a coCartesian arrow of sections, so a quasi-isomorphism at a single input at every point.  The
move of the level at a point followed by the edge to the end is that value, and the second edge
keeps the level, so the move is a quasi-isomorphism at a single input too.

## Main results

* `LanglandsTheory.isUniversalArrow_of_isUniversalOver`: universality along an equivalence;
* `LanglandsTheory.isCoCartesianEdge_valueEdge_of_isEquivalence`: values;
* `LanglandsTheory.isQuasiIsoAt_moveEdge_of_isUniversalValue`,
  `LanglandsTheory.isCoCartesianEdge_moveEdge_of_isUniversalValue`: the moves.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry DerivedGeometry.Koszul LanglandsSpectral

namespace LanglandsTheory

section Universal

/-- An isomorphism out of one point is an identity. -/
theorem exists_eqToHom_of_isIso_one {c : FinPtd.{u}} (e : FinPtd.of.{u} 1 ⟶ c) [IsIso e] :
    ∃ h, e = eqToHom h := by
  have h₁ := congrFun (IsIso.hom_inv_id e) (0 : Fin 1)
  change (e (0 : Fin 1)).bind (inv e) = some (0 : Fin 1) at h₁
  obtain ⟨j, hj, -⟩ := Option.bind_eq_some_iff.1 h₁
  have huniv : ∀ i : Fin c.card, i = j := fun i => by
    have h₂ := congrFun (IsIso.inv_hom_id e) i
    change (inv e i).bind e = some i at h₂
    obtain ⟨z, -, hz⟩ := Option.bind_eq_some_iff.1 h₂
    rw [show z = (0 : Fin 1) from Subsingleton.elim (α := Fin 1) _ _, hj] at hz
    exact (Option.some_injective _ hz).symm
  have hc : c.card = 1 := le_antisymm (Fintype.card_fin c.card ▸ Fintype.card_le_one_iff.2
    fun i i' => (huniv i).trans (huniv i').symm) (Fin.pos j)
  obtain ⟨c⟩ := c
  obtain rfl : c = 1 := hc
  refine ⟨rfl, funext fun i => ?_⟩
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact hj.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

variable {C C' : Type*} [Category C] [Category C'] {P : C ⥤ FinPtd.{u}} {Q : C' ⥤ FinPtd.{u}}
  {R : C' ⥤ C} {a : FinPtd.{u}} {φ : a ⟶ FinPtd.of 1} {x : C} {y : C'} {θ : x ⟶ R.obj y}

/-- **An arrow universal over the identity of one point along an equivalence is universal**, when
maps of pointed sets have universal lifts. -/
theorem isUniversalArrow_of_isUniversalOver [R.IsEquivalence] (hR : R ⋙ P = Q)
    (hP : IsOperatorCategory P) (hφ : P.IsHomLift φ θ)
    (h : IsUniversalOver P Q R φ (𝟙 _) θ) : IsUniversalArrow P θ := by
  subst hR
  obtain rfl : P.obj x = a := IsHomLift.domain_eq P φ θ
  obtain ⟨x', l, hl⟩ := hP.exists_lift x φ
  have hl' := isUniversalArrow_of_isStronglyCocartesian hl
  have hll := hl.toIsHomLift
  obtain ⟨t, ⟨ht, hlt⟩, -⟩ := Functor.IsStronglyCocartesian.universal_property P φ l (𝟙 _) φ
    (Category.comp_id φ).symm θ
  let i := (R.objObjPreimageIso x').symm
  obtain ⟨hi, hi'⟩ := exists_eqToHom_of_isIso_one
    (eqToHom (IsHomLift.codomain_eq P φ l).symm ≫ P.map i.hom)
  have : P.IsHomLift (𝟙 (FinPtd.of.{u} 1)) i.hom := IsHomLift.of_fac' P _ _
    (IsHomLift.codomain_eq P φ l) hi.symm (by
      rw [← cancel_epi (eqToHom (IsHomLift.codomain_eq P φ l).symm), hi']
      simp)
  obtain ⟨f, ⟨hf, e⟩, -⟩ := h (l ≫ i.hom)
    (inferInstance : P.IsHomLift (φ ≫ 𝟙 (FinPtd.of.{u} 1)) (l ≫ i.hom))
  have hf' : P.IsHomLift (𝟙 (FinPtd.of.{u} 1)) (R.map f) :=
    IsHomLift.of_fac' P _ _ (IsHomLift.domain_eq (R ⋙ P) (𝟙 (FinPtd.of.{u} 1)) f)
      (IsHomLift.codomain_eq (R ⋙ P) (𝟙 (FinPtd.of.{u} 1)) f)
      (IsHomLift.fac' (R ⋙ P) (𝟙 (FinPtd.of.{u} 1)) f)
  have hcomp : t ≫ R.map f = i.hom := by
    refine hl'.hom_ext ?_ (by rw [← Category.assoc, hlt, e])
    rw [P.map_comp, IsHomLift.fac' P (𝟙 (FinPtd.of.{u} 1)) t,
      IsHomLift.fac' P (𝟙 (FinPtd.of.{u} 1)) (R.map f),
      IsHomLift.fac' P (𝟙 (FinPtd.of.{u} 1)) i.hom]
    simp
  obtain ⟨q, hq⟩ := R.map_surjective (R.map f ≫ i.inv ≫ t)
  have hq' : (R ⋙ P).IsHomLift (𝟙 (FinPtd.of.{u} 1)) q := by
    refine IsHomLift.of_fac' (R ⋙ P) _ _ (IsHomLift.codomain_eq P (𝟙 (FinPtd.of.{u} 1)) t)
      (IsHomLift.codomain_eq P (𝟙 (FinPtd.of.{u} 1)) t) ?_
    rw [Functor.comp_map, hq, P.map_comp, P.map_comp,
      IsHomLift.fac' P (𝟙 (FinPtd.of.{u} 1)) (R.map f),
      IsHomLift.fac' P (𝟙 (FinPtd.of.{u} 1)) t,
      IsHomLift.fac' P (𝟙 (FinPtd.of.{u} 1)) i.inv]
    simp
  obtain ⟨_, -, huniq⟩ := h θ (by simpa using hφ)
  have hid : q = 𝟙 y := (huniq q ⟨hq', by
      rw [hq, ← Category.assoc θ, e, Category.assoc, Iso.hom_inv_id_assoc, hlt]⟩).trans
    (huniq _ ⟨IsHomLift.id (IsHomLift.codomain_eq P φ θ), by simp⟩).symm
  rw [hid, R.map_id] at hq
  have : IsIso t := ⟨R.map f ≫ i.inv,
    by rw [← Category.assoc, hcomp, Iso.hom_inv_id], by rw [Category.assoc]; exact hq.symm⟩
  exact hlt ▸ hl'.comp (isUniversalArrow_of_isIso t)

end Universal

section Values

variable {k : Type u} [CommRing k] [Algebra ℚ k] {a b c : (moduleFamily k) _⦋0⦌}
  {f : SSet.Edge a b} {g : SSet.Edge b c} {h : SSet.Edge a c}

/-- If a second edge and the composite are quasi-isomorphisms at single inputs, so is the first. -/
theorem isQuasiIsoAt_of_comp_right (T : SSet.Edge.CompStruct f g h)
    {i : Fin (vertexTuple a).index.card} {j : Fin (vertexTuple b).index.card}
    {l : Fin (vertexTuple c).index.card} (hf : fibre (levelEdgeMap f).indexHom j = {i})
    (hg : fibre (levelEdgeMap g).indexHom l = {j}) (hh : fibre (levelEdgeMap h).indexHom l = {i})
    (hgq : ((levelEdgeMap g).maps l).IsQuasiIsoAt j)
    (hhq : ((levelEdgeMap h).maps l).IsQuasiIsoAt i) :
    ((levelEdgeMap f).maps j).IsQuasiIsoAt i := by
  have single : ∀ {A B : ModuleTuple.{u} k} (G : A ⟶ B) {p : Fin A.index.card}
      {q : Fin B.index.card} (hG : fibre G.indexHom q = {p}) {n : ℤ} (z : (A.obj p).carrier)
      (hz : z ∈ (A.obj p).deg n), (G.maps q).single p n z hz = positionHom G hG z :=
    fun G _ _ hG _ z hz => (ModuleTuple.unaryPart_homog G rfl hG z hz).symm
  intro n
  refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain ⟨x, hx, hxy⟩ := (hhq n).1 _ (positionHom_mem_cycles (levelEdgeMap g) hg hy)
    rw [single _ hh] at hxy
    refine ⟨x, hx, ?_⟩
    rw [single _ hf]
    refine (hgq n).2 _ (sub_mem (positionHom_mem_cycles (levelEdgeMap f) hf hx) hy) ?_
    rw [single _ hg, map_sub]
    simpa using add_mem (unaryPart_sub_mem_boundaries T hf hg hh hx) hxy
  · rw [single _ hf] at hb
    refine (hhq n).2 x hx ?_
    rw [single _ hh]
    simpa using sub_mem (positionHom_mem_boundaries (levelEdgeMap g) hg hb)
      (unaryPart_sub_mem_boundaries T hf hg hh hx)

end Values

section Edges

/-- An arrow of single points defined at each point is a degenerate edge. -/
theorem mk₁_eq_σ₀ {A B : FinPtd.{u}} {f : A ⟶ B} (hA : A = FinPtd.of 1) (hB : B = FinPtd.of 1)
    (hf : ∀ c, ∃ d, f c = some d) :
    ComposableArrows.mk₁ f = InfinityCat.NFin.{u}.σ 0 (ComposableArrows.mk₀ (FinPtd.of 1)) := by
  subst hA hB
  obtain rfl : f = 𝟙 _ := funext fun c => (hf c).choose_spec.trans
    (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
  exact ComposableArrows.ext₁ rfl rfl (Category.id_comp _).symm

/-- A composite followed by an inverse of the second edge is the first edge. -/
theorem exists_compStruct_right {E : SSet.{u}} [Quasicategory E] {a b c : E _⦋0⦌}
    {f : SSet.Edge a b} {g : SSet.Edge b c} {h : SSet.Edge a c}
    (T : SSet.Edge.CompStruct f g h) (I : g.InvStruct) :
    Nonempty (SSet.Edge.CompStruct h I.inv f) := by
  have h₁ := (TwoCells.nonempty_compStruct_iff f g h).1 ⟨T⟩
  have h₂ := (TwoCells.nonempty_compStruct_iff g I.inv (SSet.Edge.id b)).1 ⟨I.homInvId⟩
  refine (TwoCells.nonempty_compStruct_iff h I.inv f).2 ?_
  rw [← h₁, Category.assoc, h₂]
  exact (congrArg (_ ≫ ·) (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.comp_id _)

end Edges

section Points

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n : ℕ}
  {σ : ComposableArrows O n} {W K C : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  (γ : C ⟶ nerve (SubOperation π σ)) (H : K ⊗ C ⟶ W)
  (hω : H ≫ ω = snd K C ≫ γ ≫ nerveMap (SubOperation.toOperation σ))

/-- The points over a family of parts with points over them, one simplex at a time. -/
theorem partsPoints_app {d : SimplexCategoryᵒᵖ} (z : (K ⊗ C : SSet.{u + 1}).obj d) :
    (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app d
          ((partsPoints γ H hω).app d z) = γ.app d z.2 ∧
      (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app d
          ((partsPoints γ H hω).app d z) = H.app d z :=
  ⟨ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_fst (snd K C ≫ γ) H ((Category.assoc _ _ _).trans hω.symm)) d) z,
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd (snd K C ≫ γ) H ((Category.assoc _ _ _).trans hω.symm)) d) z⟩

include hω in
/-- The operations of a family of parts with points over them. -/
theorem points_app_ω {d : SimplexCategoryᵒᵖ} (z : (K ⊗ C : SSet.{u + 1}).obj d) :
    ω.app d (H.app d z) =
      (nerveMap (SubOperation.toOperation σ)).app d (γ.app d z.2) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app hω d) z

/-- The path of a point in a family of paths starts at its start. -/
theorem δ₁_path {P : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W} {q : K ⟶ W} (h : ι₀ ≫ P = q)
    (v : K _⦋0⦌) :
    W.δ 1 (P.app _ ((K.σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])) : (K ⊗ Δ[1]) _⦋1⦌)) = q.app _ v := by
  refine (SSet.δ_naturality_apply P 1 _).symm.trans (Eq.trans (congrArg (P.app (op ⦋0⦌))
    (show _ = ι₀.app (op ⦋0⦌) v from ?_)) (ConcreteCategory.congr_hom (NatTrans.congr_app h _) v))
  refine Prod.ext (SSet.δ_comp_σ_succ_apply (S := K) (n := 0) 0 v)
    (SSet.stdSimplex.ext _ _ fun i => ?_)
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- A path constant in the base is degenerate there. -/
theorem path_app_base {B : SSet.{u + 1}} {β : W ⟶ B} {P : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ W}
    {b : K ⟶ B} (h : P ≫ β = fst _ _ ≫ b) (v : K _⦋0⦌) :
    β.app _ (P.app _ ((K.σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1])) : (K ⊗ Δ[1]) _⦋1⦌)) =
      B.σ 0 (b.app _ v) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app h _) _).trans (SSet.σ_naturality_apply b 0 v)

end Points

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ DGAlgebra k} {σ : ComposableArrows O 1} {s : partPoints ω σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s)
  {r : Fin (π.obj (σ.obj 1)).card}

/-- **A universal value along an equivalence is coCartesian.** -/
theorem isCoCartesianEdge_valueEdge_of_isEquivalence (T : PartTransport ω β (pushHom r))
    [(T.pullFunctor (moduleFamilyProj k)).IsEquivalence]
    (hu : IsUniversalOver (PartSections.index ω β (moduleFamilyProj k) (startPart r))
      (PartSections.index ω β (moduleFamilyProj k) (endPart r))
      (T.pullFunctor (moduleFamilyProj k)) ((SubOperation.toFinPtd σ).map (pushHom r)) (𝟙 _)
      (T.valueHom hs)) :
    IsCoCartesianEdge (coCartesianSectionsProj (moduleFamilyProj k)
      (partSpace.base ω β (startPart r) ▷ NFin.{u + 1})) (T.valueEdge hs).edge := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj (k := k)
  let C := sectionsCategory hfam (partSpace.base ω β (startPart r))
  refine isCoCartesianEdge_of_isUniversalArrow (C := C) (T.valueEdge hs) ?_
  have key : ∀ {m : FinPtd.{u + 1}} (_ : m = FinPtd.of 1)
      (φ : (SubOperation.toFinPtd σ).obj (startPart r) ⟶ m),
      (PartSections.index ω β (moduleFamilyProj k) (startPart r)).IsHomLift φ (T.valueHom hs) →
      IsUniversalOver (PartSections.index ω β (moduleFamilyProj k) (startPart r))
        (PartSections.index ω β (moduleFamilyProj k) (endPart r))
        (T.pullFunctor (moduleFamilyProj k)) φ (𝟙 _) (T.valueHom hs) →
      IsUniversalArrow (PartSections.index ω β (moduleFamilyProj k) (startPart r))
        (T.valueHom hs) := by
    rintro m rfl φ hφ h
    exact isUniversalArrow_of_isUniversalOver (sectionsFunctor_index _ _ _)
      (isOperatorCategory_homotopyIndex C) hφ h
  exact key (toFinPtd_endPart r) _ (T.isHomLift_valueHom hs) hu

include hs in
/-- A universal value along an equivalence gives from every point an edge over the parts, with
constant algebra, whose value is coCartesian. -/
theorem exists_edge_isCoCartesianEdge (T : PartTransport ω β (pushHom r))
    [(T.pullFunctor (moduleFamilyProj k)).IsEquivalence]
    (hu : IsUniversalOver (PartSections.index ω β (moduleFamilyProj k) (startPart r))
      (PartSections.index ω β (moduleFamilyProj k) (endPart r))
      (T.pullFunctor (moduleFamilyProj k)) ((SubOperation.toFinPtd σ).map (pushHom r)) (𝟙 _)
      (T.valueHom hs)) (P : PartPoint ω σ (startPart r)) :
    ∃ (Q : PartPoint ω σ (endPart r)) (e : SSet.Edge P.point Q.point),
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge =
          ComposableArrows.mk₁ (pushHom r) ∧
        β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge) =
          (DGAlgebra k).σ 0 (β.app _ P.val) ∧
        IsCoCartesianEdge (moduleFamilyProj k) (e.map s).edge := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  obtain ⟨v, -, hv₂⟩ := exists_app_of_isPullback
    (IsPullback.of_hasPullback (SSet.const (nerveEquiv.symm
      ((SubOperation.toOperation σ).obj (startPart r))) : (Δ[0] : SSet.{u + 1}) ⟶ _) ω)
    (Δ := op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) P.val P.ω_val.symm
  let z : (partSpace ω (startPart r) ⊗ (Δ[1] : SSet.{u + 1})) _⦋1⦌ :=
    ((partSpace ω (startPart r)).σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1]))
  let w := T.path.app _ z
  have hw := partsPoints_app (partEdge (pushHom r)) T.path T.path_toOperation z
  have hpush : (partEdge (pushHom r)).app _ z.2 = ComposableArrows.mk₁ (pushHom r) :=
    Equiv.apply_symm_apply SSet.yonedaEquiv (nerve.edgeMk (pushHom r)).edge
  have hwω : ω.app _ w =
      ComposableArrows.mk₁ ((SubOperation.toOperation σ).map (pushHom r)) := by
    refine (points_app_ω (partEdge (pushHom r)) T.path T.path_toOperation z).trans
      ((congrArg _ hpush).trans ?_)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hw₁ : W.δ 1 w = P.val := (δ₁_path T.ι₀_path v).trans hv₂
  obtain ⟨Q, hQ⟩ := exists_partPoint (endPart r) (W.δ 0 w)
    ((SSet.δ_naturality_apply ω 0 w).trans ((congrArg _ hwω).trans (ComposableArrows.ext₀ rfl)))
  obtain ⟨e, he, he'⟩ := exists_edge (pushHom r) w hwω P Q hw₁ hQ.symm
  refine ⟨Q, e, he, ?_, ?_⟩
  · refine (congrArg (β.app (op ⦋1⦌)) he').trans ((path_app_base T.path_base v).trans ?_)
    exact congrArg ((DGAlgebra k).σ 0) (congrArg (β.app (op ⦋0⦌)) hv₂)
  · have hee : e.edge = (partsPoints (partEdge (pushHom r)) T.path T.path_toOperation).app _ z :=
      app_ext_of_isPullback (IsPullback.of_hasPullback _ _) (he.trans (hw.1.trans hpush).symm)
        (he'.trans hw.2.symm)
    have h₁ := ((isCoCartesianFibration_moduleFamilyProj k).isCoCartesianEdge_familiesProj_iff
      _).1 (isCoCartesianEdge_valueEdge_of_isEquivalence hs T hu) v
    have h₂ := congrArg (fun q => q.app (op ⦋1⦌) z)
      (uncurry_partsValue (partEdge (pushHom r)) T.path T.path_toOperation _ T.path_base hs)
    rw [uncurry_eq_familiesMap] at h₂
    exact (congrArg (IsCoCartesianEdge (moduleFamilyProj k))
      (h₂.trans (congrArg (s.app (op ⦋1⦌)) hee.symm))).mp h₁

variable (a : W _⦋0⦌)
  (ha : ω.app _ a = ComposableArrows.mk₀
    ((SubOperation.toOperation σ).obj (partAtLevel π σ (le_refl 0) (Fin.zero_le 1) r)))

include hs in
/-- At a point, the move of a universal value along an equivalence followed by an edge to the end
that keeps the level and the algebra is a coCartesian edge with constant algebra. -/
theorem exists_moveTriangle (hu : IsUniversalValue hs (pushHom r) (𝟙 _))
    (hE : ∀ T : PartTransport ω β (pushHom r),
      (T.pullFunctor (moduleFamilyProj k)).IsEquivalence) :
    ∃ (g : partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r ⟶ endPart r)
      (Q : PartPoint ω σ (endPart r))
      (eg : SSet.Edge (pointOf (partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r) a ha).point Q.point)
      (eh : SSet.Edge (pointOf (startPart r) a ha).point Q.point),
      Nonempty (SSet.Edge.CompStruct (moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r a ha)
        eg eh) ∧
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ eg.edge =
        ComposableArrows.mk₁ g ∧
      β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ eg.edge) =
        (DGAlgebra k).σ 0 (β.app _
          (pointOf (partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r) a ha).val) ∧
      (moduleFamilyToAlgebra k).app _ (eh.map s).edge =
        (DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _
          (s.app _ (pointOf (startPart r) a ha).point)) ∧
      IsCoCartesianEdge (moduleFamilyProj k) (eh.map s).edge := by
  obtain ⟨T, hT⟩ := hu
  have := hE T
  obtain ⟨Q, eh, heh, hβh, hco⟩ :=
    exists_edge_isCoCartesianEdge hs T hT (pointOf (startPart r) a ha)
  rw [val_pointOf] at hβh
  let w := (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ eh.edge
  have hw₁ : W.δ 1 w = a := (SSet.δ_naturality_apply _ 1 eh.edge).symm.trans
    ((congrArg _ eh.src_eq).trans (val_pointOf _ a ha))
  have hw₀ : W.δ 0 w = Q.val :=
    (SSet.δ_naturality_apply _ 0 eh.edge).symm.trans (congrArg _ eh.tgt_eq)
  have hwω : ω.app _ w =
      ComposableArrows.mk₁ ((SubOperation.toOperation σ).map (pushHom r)) := by
    refine (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition
        (f := nerveMap (SubOperation.toOperation σ)) (g := ω)) (op ⦋1⦌)) eh.edge).symm.trans ?_
    refine (congrArg ((nerveMap (SubOperation.toOperation σ)).app (op ⦋1⦌)) heh).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let g : partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r ⟶ endPart r :=
    ⟨Fin.zero_le _, le_rfl, le_rfl, positionMap_map_self _ _⟩
  have hmg : moveHom σ (le_refl 0) (Fin.zero_le 1) (le_refl 1) r ≫ g = pushHom r :=
    Subsingleton.elim (α := SubOperation.Hom _ _) _ _
  have hgmap : (SubOperation.toOperation σ).map g =
      (SubOperation.toOperation σ).map (pushHom r) := by
    rw [← hmg, Functor.map_comp, toOperation_moveHom]
    exact (Category.id_comp _).symm
  obtain ⟨eg, heg, heg'⟩ := exists_edge g w (hwω.trans (congrArg ComposableArrows.mk₁ hgmap.symm))
    (pointOf _ a ha) Q
    (hw₁.trans (val_pointOf (partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r) a ha).symm) hw₀
  obtain ⟨t⟩ := nonempty_compStruct (moveHom σ (le_refl 0) (Fin.zero_le 1) (le_refl 1) r) g
    (W.σ 0 w) ((SSet.σ_naturality_apply ω (0 : Fin 2) w).trans ((congrArg _ hwω).trans
      ((σ₀_mk₁ rfl _).trans (congrArg₂ (fun u v => ComposableArrows.mk₂ u v)
        (toOperation_moveHom σ (le_refl 0) (Fin.zero_le 1) (le_refl 1) r).symm hgmap.symm))))
    (ef := moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r a ha) (eg := eg) (eh := eh)
    (fst_moveEdge ..) heg (heh.trans (congrArg ComposableArrows.mk₁ hmg.symm))
    (((SSet.δ_comp_σ_of_gt_apply (S := W) (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) w).trans
      (congrArg _ hw₁)).trans (snd_moveEdge ..).symm)
    ((SSet.δ_comp_σ_self_apply (S := W) (0 : Fin 2) w).trans heg'.symm)
    (SSet.δ_comp_σ_succ_apply (S := W) (0 : Fin 2) w)
  have hA : (moduleFamilyToAlgebra k).app _ (eh.map s).edge =
      (DGAlgebra k).σ 0 ((moduleFamilyToAlgebra k).app _
        (s.app _ (pointOf (startPart r) a ha).point)) := by
    have h₁ := congrArg Prod.fst
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋1⦌)) eh.edge)
    have h₀ := congrArg Prod.fst
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋0⦌))
        (pointOf (startPart r) a ha).point)
    exact h₁.trans (hβh.trans (congrArg ((DGAlgebra k).σ 0)
      ((congrArg (β.app (op ⦋0⦌)) (val_pointOf (startPart r) a ha).symm).trans h₀.symm)))
  exact ⟨g, Q, eg, eh, ⟨t⟩, heg, (congrArg (β.app (op ⦋1⦌)) heg').trans (hβh.trans
    (congrArg (fun q => (DGAlgebra k).σ 0 (β.app (op ⦋0⦌) q))
      (val_pointOf (partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r) a ha).symm)), hA, hco⟩

include hs in
/-- **The move of a universal value along an equivalence is a quasi-isomorphism at a single
input.** -/
theorem isQuasiIsoAt_moveEdge_of_isUniversalValue
    (hu : IsUniversalValue hs (pushHom r) (𝟙 _))
    (hE : ∀ T : PartTransport ω β (pushHom r), (T.pullFunctor (moduleFamilyProj k)).IsEquivalence)
    {p j} (hp : fibre (levelEdgeMap
      ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r a ha).map s)).indexHom j = {p}) :
    ((levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r a ha).map s)).maps
      j).IsQuasiIsoAt p := by
  obtain ⟨g, Q, eg, eh, ⟨t⟩, heg, hβg, hA, hco⟩ := exists_moveTriangle hs a ha hu hE
  obtain ⟨c, rfl⟩ :=
    (leafPosition hs (pointOf (partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r) a ha)).surjective j
  -- the leaf at the end
  have hm : (partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r).leaves.orderEmbOfFin rfl c ∈
      (endPart r).leaves := SubOperation.mem_leaves.2 (SubOperation.mem_leaves.1
        ((partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r).leaves.orderEmbOfFin_mem rfl c))
  let d := ((endPart r).leaves.orderIsoOfFin rfl).symm ⟨_, hm⟩
  have hcd : SubOperation.leavesMap g c = some d := (leavesMap_eq_some_iff g).2
    ((positionMap_levelEq g _).trans (congrArg some (congrArg Subtype.val
      (((endPart r).leaves.orderIsoOfFin rfl).apply_symm_apply ⟨_, hm⟩)).symm))
  have hd : fibre (levelEdgeMap (eg.map s)).indexHom (leafPosition hs Q d) =
      {leafPosition hs (pointOf (partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r) a ha) c} := by
    obtain ⟨c₀, hc₀⟩ := exists_leaves_single g d
    obtain rfl : c = c₀ := by
      simpa [hcd] using (Finset.ext_iff.1 hc₀ c)
    rw [fibre_eq_leaves hs heg d, hc₀, Finset.map_singleton]
    rfl
  have hh : fibre (levelEdgeMap (eh.map s)).indexHom (leafPosition hs Q d) = {p} := by
    rw [← levelEdgeMap_comp_indexHom (t.map s)]
    refine Finset.ext fun q => ⟨fun hq => ?_, fun hq => ?_⟩
    · obtain ⟨i', hi', hqi⟩ := (isPreimage_fibre _ _ _ q).1 hq
      obtain rfl := Finset.mem_singleton.1 (hd.subset hi')
      exact hp.subset (mem_fibre.2 hqi)
    · obtain rfl := Finset.mem_singleton.1 hq
      exact (isPreimage_fibre _ _ _ q).2 ⟨_, hd.symm.subset (Finset.mem_singleton_self _),
        mem_fibre.1 (hp.symm.subset (Finset.mem_singleton_self q))⟩
  exact isQuasiIsoAt_of_comp_right (t.map s) hp hd hh
    (isQuasiIsoAt_of_levelEdge hs heg rfl hβg hd)
    (isQuasiIsoAt_of_coCartesian (eh.map s) hco hA hh)

include hs in
/-- **The move of a universal value along an equivalence is coCartesian.** -/
theorem isCoCartesianEdge_moveEdge_of_isUniversalValue
    (hu : IsUniversalValue hs (pushHom r) (𝟙 _))
    (hE : ∀ T : PartTransport ω β (pushHom r),
      (T.pullFunctor (moduleFamilyProj k)).IsEquivalence) :
    IsCoCartesianEdge (moduleFamilyProj k)
      ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r a ha).map s).edge := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_moduleFamily (k := k)
  have hp := innerFibration_moduleFamilyProj k
  obtain ⟨g, Q, eg, eh, ⟨t⟩, heg, hβg, -, hco⟩ := exists_moveTriangle hs a ha hu hE
  have hgc : IsCoCartesianEdge (moduleFamilyProj k) (eg.map s).edge :=
    hs.2 _ ((congrArg SubOperation.IsLevelEdge heg).mpr rfl)
  have hdeg : (moduleFamilyProj k).app _ (eg.map s).edge =
      (DGAlgebra k ⊗ NFin.{u + 1}).σ 0 (β.app _
          (pointOf (partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r) a ha).val,
        ComposableArrows.mk₀ (FinPtd.of 1)) := by
    have h₁ := congrArg Prod.fst
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋1⦌)) eg.edge)
    have h₂ := congrArg Prod.snd
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋1⦌)) eg.edge)
    refine Prod.ext (h₁.trans hβg) (h₂.trans ?_)
    refine (congrArg ((nerveMap (SubOperation.toFinPtd σ)).app (op ⦋1⦌)) heg).trans
      ((show _ = ComposableArrows.mk₁ ((SubOperation.toFinPtd σ).map g) from ?_).trans
        (mk₁_eq_σ₀ ?_ (toFinPtd_endPart r) fun c => ?_))
    · exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    · exact toFinPtd_endPart r
    · have hm : (partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r).leaves.orderEmbOfFin rfl c ∈
          (endPart r).leaves := SubOperation.mem_leaves.2 (SubOperation.mem_leaves.1
            ((partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r).leaves.orderEmbOfFin_mem rfl c))
      exact ⟨((endPart r).leaves.orderIsoOfFin rfl).symm ⟨_, hm⟩, (leavesMap_eq_some_iff g).2
        ((positionMap_levelEq g _).trans (congrArg some (congrArg Subtype.val
          (((endPart r).leaves.orderIsoOfFin rfl).apply_symm_apply ⟨_, hm⟩)).symm))⟩
  obtain ⟨I'⟩ := hgc.invStruct_of_degenerate hdeg
  let I := I'.ofEq (hom' := eg.map s) rfl
  obtain ⟨T⟩ := exists_compStruct_right (t.map s) I
  have h := IsCoCartesianEdge.long_of_triangle hp T.simplex (T.d₂.symm ▸ hco) (T.d₀.symm ▸
    isCoCartesianEdge_of_isInvertibleEdge hp I.inv ⟨I.invStructInv.ofEq rfl⟩)
  rwa [T.d₁] at h

end LanglandsTheory

end
