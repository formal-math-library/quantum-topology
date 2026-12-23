import Canon.Lemmas.InfinityCat.CatElements.HornLifts
import Canon.Lemmas.InfinityCat.CatElements.StageCylinder
import Canon.Lemmas.InfinityCat.CatLimits.BoundaryLegs

/-!
# The values forced by a boundary of invertible cylinders

A boundary of invertible cylinders determines the homotopies at the chains of stages at the last
vertex that omit a vertex or pass through an earlier one, and it extends to the simplex as soon
as these homotopies extend.

## Main definitions and results

* `InfinityCat.CylinderBoundary.properHom`: the forced homotopies.
* `InfinityCat.CylinderBoundary.exists_extension`: the extension.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
  CoherentNerve

namespace InfinityCat

variable {X : SSet.{u}}

/-- A chain of stages of a simplex is small for the boundary when it omits a vertex. -/
def BoundarySmall {n : ℕ} {j : Idx.{u} (op ⦋n⦌)} {d : SimplexCategoryᵒᵖ}
    (v : (StageChains j).obj d) : Prop :=
  ∃ c : Idx.{u} (op ⦋n⦌), c ∉ StageChains.support v

section Small

variable {n : ℕ} {j : Idx.{u} (op ⦋n⦌)} {d d' : SimplexCategoryᵒᵖ} {v : (StageChains j).obj d}

theorem BoundarySmall.map (h : BoundarySmall v) (θ : d ⟶ d') :
    BoundarySmall ((StageChains j).map θ v) :=
  let ⟨c, hc⟩ := h
  ⟨c, fun hc' => hc (StageChains.support_map_subset θ v hc')⟩

theorem boundarySmall_of_ne_last (v : (StageChains j).obj d) (hj : j.down ≠ Fin.last n) :
    BoundarySmall v :=
  ⟨⟨Fin.last n⟩, fun h => hj (le_antisymm (Fin.le_last _)
    (ULift.up_le.1 (StageChains.le_of_mem_support h)))⟩

theorem not_surjective_retraction (h : BoundarySmall v) :
    ¬Function.Surjective (idxMap.{u} (retraction v)) := fun hs => by
  obtain ⟨c, hc⟩ := h
  obtain ⟨x, hx⟩ := hs c
  exact hc (hx ▸ retraction_mem v x)

theorem not_surjective_startOperator (h : BoundarySmall v) :
    ¬Function.Surjective (idxMap.{u} (startOperator v)) := fun hs => by
  obtain ⟨c, hc⟩ := h
  obtain ⟨l, hl⟩ := hs c
  exact hc ⟨l.down, hl ▸ (v.obj l.down).path.left⟩

theorem boundarySmall_push {m : SimplexCategoryᵒᵖ} {φ : op ⦋n⦌ ⟶ m}
    (h : ¬Function.Surjective (idxMap.{u} φ)) {i : Idx.{u} m} (v : (StageChains i).obj d) :
    BoundarySmall (StageChains.push (idxMap φ) v) := by
  rw [Function.Surjective, not_forall] at h
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun hmem => hc (let ⟨x, _, hx⟩ := StageChains.support_push_subset _ v hmem; ⟨x, hx⟩)⟩

theorem exists_bdSimplex {m : SimplexCategoryᵒᵖ} (s : (∂Δ[n] : SSet.{u}).obj m) :
    ∃ (φ : op ⦋n⦌ ⟶ m) (h : ¬Function.Surjective (idxMap.{u} φ)), bdSimplex φ h = s := by
  refine ⟨(SSet.stdSimplex.objEquiv s.1).op, fun hs => s.2 fun x => ?_, Subtype.ext ?_⟩
  · obtain ⟨a, ha⟩ := hs ⟨x⟩
    exact ⟨a.down, congrArg ULift.down ha⟩
  · exact SSet.stdSimplex.objEquiv.symm_apply_apply s.1

end Small

/-- A boundary of invertible cylinders. -/
abbrev CylinderBoundary (X : SSet.{u}) (n : ℕ) : Type u :=
  (∂Δ[n] : SSet.{u}) ⟶ stageCylinders X

namespace CylinderBoundary

variable {n : ℕ} (U : CylinderBoundary X n) {j : Idx.{u} (op ⦋n⦌)} {d d' : SimplexCategoryᵒᵖ}

/-- The cylinder of the boundary at an operator that omits a vertex. -/
noncomputable abbrev cylinder {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m)
    (h : ¬Function.Surjective (idxMap.{u} φ)) : StageCylinder X m :=
  U.app m (bdSimplex φ h)

theorem map_cylinder {m m' : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) (θ : m ⟶ m')
    (h : ¬Function.Surjective (idxMap.{u} φ)) (h' : ¬Function.Surjective (idxMap.{u} (φ ≫ θ))) :
    U.cylinder (φ ≫ θ) h' = (U.cylinder φ h).map θ :=
  (congrArg (U.app m') (show bdSimplex (φ ≫ θ) h' = (∂Δ[n] : SSet.{u}).map θ (bdSimplex φ h) from
    Subtype.ext rfl)).trans (NatTrans.naturality_apply U θ (bdSimplex φ h))

/-- The forced homotopy at a small chain of stages. -/
noncomputable def value (v : (StageChains j).obj d) (hv : BoundarySmall v)
    (t : (Δ[1] : SSet.{u}).obj d) : X.obj d :=
  ((U.cylinder (retraction v) (not_surjective_retraction hv)).hom j).app d (v, t)

theorem value_congr {v v' : (StageChains j).obj d} (h : v = v') (hv : BoundarySmall v)
    (hv' : BoundarySmall v') (t : (Δ[1] : SSet.{u}).obj d) :
    U.value v hv t = U.value v' hv' t := by
  subst h
  rfl

/-- The forced homotopy is the homotopy of every cylinder of the boundary over an operator that
fixes the support. -/
theorem cylinder_eq_value (v : (StageChains j).obj d) (hv : BoundarySmall v)
    (φ : op ⦋n⦌ ⟶ op ⦋n⦌) (h : ¬Function.Surjective (idxMap.{u} φ))
    (hφ : ∀ x ∈ StageChains.support v, idxMap φ x = x) (t : (Δ[1] : SSet.{u}).obj d) :
    ((U.cylinder φ h).hom j).app d (v, t) = U.value v hv t := by
  have hρ := not_surjective_retraction hv
  have key : ∀ C : StageCylinder X (op ⦋n⦌),
      ((C.map (retraction v)).hom j).app d (v, t) = (C.hom j).app d (v, t) := fun C =>
    C.congr (StageChains.sigma_push_eq (idxMap (retraction v)) v (retraction_fix v)) t
  refine ((key _).symm.trans ?_).trans (key _)
  refine congrArg (fun C : StageCylinder X (op ⦋n⦌) => (C.hom j).app d (v, t)) ?_
  refine ((NatTrans.naturality_apply U (retraction v) (bdSimplex φ h)).symm.trans ?_).trans
    (NatTrans.naturality_apply U (retraction v) (bdSimplex (retraction v) hρ))
  exact congrArg (U.app _) ((bdSimplex_fix h hρ fun x => hφ _ (retraction_mem v x)).trans
    (bdSimplex_fix hρ hρ fun x => retraction_fix v _ (retraction_mem v x)).symm)

/-- Every homotopy of the boundary is forced. -/
theorem cylinder_eq_value_push {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m)
    (h : ¬Function.Surjective (idxMap.{u} φ)) {i : Idx.{u} m} (v : (StageChains i).obj d)
    (t : (Δ[1] : SSet.{u}).obj d) :
    ((U.cylinder φ h).hom i).app d (v, t) =
      U.value (StageChains.push (idxMap φ) v) (boundarySmall_push h v) t := by
  let ρ := retraction (StageChains.push (idxMap φ) v)
  have hρ : ¬Function.Surjective (idxMap.{u} ρ) :=
    not_surjective_retraction (boundarySmall_push h v)
  have key : ∀ C : StageCylinder X m,
      ((C.map (retraction v)).hom i).app d (v, t) = (C.hom i).app d (v, t) := fun C =>
    C.congr (StageChains.sigma_push_eq (idxMap (retraction v)) v (retraction_fix v)) t
  have hθ : (U.cylinder φ h).map (retraction v) =
      ((U.cylinder ρ hρ).map φ).map (retraction v) := by
    refine ((NatTrans.naturality_apply U (retraction v) (bdSimplex φ h)).symm.trans ?_).trans
      ((NatTrans.naturality_apply U (retraction v) ((∂Δ[n] : SSet.{u}).map φ _)).trans
        (congrArg (StageCylinder.map (retraction v))
          (NatTrans.naturality_apply U φ (bdSimplex ρ hρ))))
    refine congrArg (U.app _) (Subtype.ext ?_)
    apply SSet.stdSimplex.objEquiv.injective
    ext a
    exact congrArg (fun z : Idx.{u} (op ⦋n⦌) => (z.down : ℕ))
      (retraction_fix (StageChains.push (idxMap φ) v) _
        (StageChains.image_support_subset (idxMap φ) v ⟨_, retraction_mem v ⟨a⟩, rfl⟩)).symm
  refine ((key _).symm.trans ?_).trans
    (U.cylinder_eq_value _ (boundarySmall_push h v) ρ hρ (retraction_fix _) t)
  exact (congrArg (fun C : StageCylinder X m => (C.hom i).app d (v, t)) hθ).trans
    (key ((U.cylinder ρ hρ).map φ))

theorem value_map (θ : d ⟶ d') (v : (StageChains j).obj d) (hv : BoundarySmall v)
    (t : (Δ[1] : SSet.{u}).obj d) :
    U.value ((StageChains j).map θ v) (hv.map θ) ((Δ[1] : SSet.{u}).map θ t) =
      X.map θ (U.value v hv t) := by
  refine (U.cylinder_eq_value _ (hv.map θ) (retraction v) (not_surjective_retraction hv)
    (fun x hx => retraction_fix v x (StageChains.support_map_subset θ v hx)) _).symm.trans ?_
  exact NatTrans.naturality_apply ((U.cylinder (retraction v) _).hom j) θ
    (show (StageChains j ⊗ (Δ[1] : SSet.{u}) : SSet.{u}).obj d from (v, t))

theorem value_comp {i : Idx.{u} (op ⦋n⦌)} (v : (StageChains i).obj d) (w : (Chains i j).obj d)
    (hv : BoundarySmall v) (hvw : BoundarySmall (StageChains.comp v w))
    (t : (Δ[1] : SSet.{u}).obj d) :
    U.value (StageChains.comp v w) hvw t = U.value v hv t :=
  ((U.cylinder (retraction (StageChains.comp v w)) _).hom_comp i j d v w t).trans
    (U.cylinder_eq_value v hv _ (not_surjective_retraction hvw) (fun x hx =>
      retraction_fix _ x (StageChains.support_subset_support_comp v w hx)) t)

theorem value_invertible (a : (StageChains j) _⦋0⦌) (ha : BoundarySmall a) :
    X.IsInvertibleEdge (U.value ((StageChains j).σ 0 a) (ha.map _)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) :=
  StageCylinder.hom_invertible _ j a

theorem cylinder_point {y : X.obj (op ⦋n⦌)}
    (hy : ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm y = U ≫ stageCylinders.finish X)
    {m : SimplexCategoryᵒᵖ} (φ : op ⦋n⦌ ⟶ m) (h : ¬Function.Surjective (idxMap.{u} φ)) :
    (U.cylinder φ h).point = X.map φ y :=
  (congrArg (fun ψ : (∂Δ[n] : SSet.{u}) ⟶ X => ψ.app m (bdSimplex φ h)) hy).symm

/-- The forced homotopies end at the family of the boundary of the ends. -/
theorem value_end (v : (StageChains j).obj d) (hv : BoundarySmall v)
    (hs : ¬Function.Surjective (idxMap.{u} (startOperator v))) :
    U.value v hv ((SSet.const (stdSimplex.obj₀Equiv.symm 1) : StageChains j ⟶ Δ[1]).app d v) =
      (U ≫ stageCylinders.finish X).app d (bdSimplex (startOperator v) hs) := by
  refine ((U.cylinder (retraction v) (not_surjective_retraction hv)).hom_end j d v).trans
    ((NatTrans.naturality_apply (U ≫ stageCylinders.finish X) (startOperator v)
      (bdSimplex (retraction v) (not_surjective_retraction hv))).symm.trans
      (congrArg ((U ≫ stageCylinders.finish X).app d) (Subtype.ext ?_)))
  apply SSet.stdSimplex.objEquiv.injective
  ext l
  exact congrArg (fun z : Idx.{u} (op ⦋n⦌) => (z.down : ℕ))
    (retraction_fix v _ ⟨l, (v.obj l).path.left⟩)

/-- The forced homotopies start at a family that extends the boundary of the starts. -/
theorem value_start {D : StageDiagram X (op ⦋n⦌)}
    (hD : ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm (show (stageDiagrams X).obj _ from D) =
      U ≫ stageCylinders.start X)
    (v : (StageChains j).obj d) (hv : BoundarySmall v) :
    U.value v hv ((SSet.const (stdSimplex.obj₀Equiv.symm 0) : StageChains j ⟶ Δ[1]).app d v) =
      (D.1 j).app d v :=
  (congrArg (fun ψ : (∂Δ[n] : SSet.{u}) ⟶ stageDiagrams X =>
      ((ψ.app _ (bdSimplex (retraction v) (not_surjective_retraction hv)) : StageDiagram X _).1
        j).app d v) hD).symm.trans
    (D.congr (StageChains.sigma_push_eq (idxMap (retraction v)) v (retraction_fix v)))

/-! ### The proper chains at the last vertex -/

open StageChains

variable {v : (StageChains (lastVertex.{u} n).as).obj d} {c c' : Idx.{u} (op ⦋n⦌)}

theorem boundarySmall_of_omit
    (h : ∃ c ∈ omittable.{u} (Fin.last n), ∀ a ∈ Set.range v.obj, c ∉ a.path.I) :
    BoundarySmall v :=
  let ⟨c, _, hc'⟩ := h
  ⟨c, fun ⟨l, hl⟩ => hc' _ ⟨l, rfl⟩ hl⟩

theorem mem_properChains_of_boundarySmall (h : BoundarySmall v) :
    v ∈ (properChains.{u} (Fin.last n)).obj d := by
  obtain ⟨c, hcv⟩ := h
  have hc : c.down ≠ Fin.last n := fun e => hcv
    ((ULift.ext _ _ e : c = (lastVertex.{u} n).as) ▸ mem_support_self v)
  refine Or.inl ⟨c, ⟨hc, hc⟩, ?_⟩
  rintro _ ⟨l, rfl⟩ hl
  exact hcv ⟨l, hl⟩

theorem exists_through (hv : v ∈ (properChains.{u} (Fin.last n)).obj d) (h : ¬BoundarySmall v) :
    ∃ c : Idx.{u} (op ⦋n⦌), c.down ≠ Fin.last n ∧ Through c v := by
  rcases hv with hv | ⟨c, hc⟩
  · exact absurd (boundarySmall_of_omit hv) h
  · exact ⟨c, fun e => (hc _ ⟨0, rfl⟩).1.ne (ULift.ext _ _ e), fun l => (hc _ ⟨l, rfl⟩).2⟩

theorem throughValue_congr_of_le (hc : c.down ≠ Fin.last n) (hc' : c'.down ≠ Fin.last n)
    (h : Through c v) (h' : Through c' v) (hcc : c ≤ c') (t : (Δ[1] : SSet.{u}).obj d) :
    U.value (cutLeft h) (boundarySmall_of_ne_last _ hc) t =
      U.value (cutLeft h') (boundarySmall_of_ne_last _ hc') t := by
  have h₁ := U.value_comp (cutLeft (through_cutLeft h h' hcc))
    (cutRight (through_cutLeft h h' hcc)) (boundarySmall_of_ne_last _ hc)
    (boundarySmall_of_ne_last _ hc') t
  rw [U.value_congr (comp_cutLeft_cutRight (through_cutLeft h h' hcc)) _
      (boundarySmall_of_ne_last _ hc') t,
    U.value_congr (cutLeft_cutLeft h h' hcc) _ (boundarySmall_of_ne_last _ hc) t] at h₁
  exact h₁.symm

open scoped Classical in
/-- The forced homotopy at a proper chain of stages. -/
noncomputable def properValue (hv : v ∈ (properChains.{u} (Fin.last n)).obj d)
    (t : (Δ[1] : SSet.{u}).obj d) : X.obj d :=
  if h : BoundarySmall v then U.value v h t
  else U.value (cutLeft (exists_through hv h).choose_spec.2)
    (boundarySmall_of_ne_last _ (exists_through hv h).choose_spec.1) t

theorem properValue_small (hv : v ∈ (properChains.{u} (Fin.last n)).obj d) (h : BoundarySmall v)
    (t : (Δ[1] : SSet.{u}).obj d) : U.properValue hv t = U.value v h t :=
  dif_pos h

theorem properValue_through (hv : v ∈ (properChains.{u} (Fin.last n)).obj d)
    (hc : c.down ≠ Fin.last n) (h : Through c v) (t : (Δ[1] : SSet.{u}).obj d) :
    U.properValue hv t = U.value (cutLeft h) (boundarySmall_of_ne_last _ hc) t := by
  by_cases hs : BoundarySmall v
  · rw [U.properValue_small hv hs t]
    exact (U.value_congr (comp_cutLeft_cutRight h).symm hs
      ((comp_cutLeft_cutRight h).symm ▸ hs) t).trans (U.value_comp _ _ _ _ t)
  · rw [properValue, dif_neg hs]
    have h₁ := (exists_through hv hs).choose_spec.1
    exact (le_total _ _).elim (fun h' => U.throughValue_congr_of_le h₁ hc _ h h' t)
      fun h' => (U.throughValue_congr_of_le hc h₁ h _ h' t).symm

/-- The forced homotopies as a map. -/
noncomputable def properHom :
    (properChains.{u} (Fin.last n) : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X where
  app d := ↾fun x => U.properValue x.1.2 x.2
  naturality d d' θ := by
    ext ⟨⟨v, hv⟩, t⟩
    change U.properValue ((properChains.{u} (Fin.last n)).map θ hv)
      ((Δ[1] : SSet.{u}).map θ t) = _
    by_cases hs : BoundarySmall v
    · exact (U.properValue_small _ (hs.map θ) _).trans ((U.value_map θ v hs t).trans
        (congrArg _ (U.properValue_small hv hs t).symm))
    · obtain ⟨c, hc, h⟩ := exists_through hv hs
      refine (U.properValue_through _ hc (h.map θ) _).trans ?_
      rw [U.value_congr (cutLeft_map h θ) _ ((boundarySmall_of_ne_last _ hc).map θ),
        U.value_map θ _ (boundarySmall_of_ne_last _ hc)]
      exact congrArg _ (U.properValue_through hv hc h t).symm

theorem properHom_end (x : (properChains.{u} (Fin.last n) : SSet.{u}).obj d)
    (h : ¬Function.Surjective (idxMap.{u} (startOperator x.1))) :
    (ι₁ ≫ U.properHom).app d x =
      (U ≫ stageCylinders.finish X).app d (bdSimplex (startOperator x.1) h) := by
  obtain ⟨v, hv⟩ := x
  change U.properValue hv _ = _
  by_cases hs : BoundarySmall v
  · exact (U.properValue_small hv hs _).trans (U.value_end v hs h)
  · obtain ⟨c, hc, hc'⟩ := exists_through hv hs
    exact (U.properValue_through hv hc hc' _).trans
      (U.value_end (cutLeft hc') (boundarySmall_of_ne_last _ hc) h)

theorem properHom_start {D : StageDiagram X (op ⦋n⦌)}
    (hD : ∂Δ[n].ι ≫ SSet.yonedaEquiv.symm (show (stageDiagrams X).obj _ from D) =
      U ≫ stageCylinders.start X)
    (x : (properChains.{u} (Fin.last n) : SSet.{u}).obj d) :
    (ι₀ ≫ U.properHom).app d x = (D.1 (lastVertex.{u} n).as).app d x.1 := by
  obtain ⟨v, hv⟩ := x
  change U.properValue hv _ = _
  by_cases hs : BoundarySmall v
  · exact (U.properValue_small hv hs _).trans (U.value_start hD v hs)
  · obtain ⟨c, hc, h⟩ := exists_through hv hs
    refine (U.properValue_through hv hc h _).trans
      ((U.value_start hD _ (boundarySmall_of_ne_last _ hc)).trans ?_)
    exact (D.2 _ _ d (cutLeft h) (cutRight h)).symm.trans
      (congrArg ((D.1 _).app d) (comp_cutLeft_cutRight h))

variable {m : ℕ} (W : CylinderBoundary X (m + 1))

theorem mem_properChains_vertex (a : (StageChains (lastVertex.{u} (m + 1)).as) _⦋0⦌) :
    a ∈ (properChains.{u} (Fin.last (m + 1))).obj (op ⦋0⦌) := by
  by_cases h : ∃ c ∈ (a.obj 0).path.I, c < (lastVertex.{u} (m + 1)).as
  · obtain ⟨c, hc, hlt⟩ := h
    refine Or.inr ⟨c, ?_⟩
    rintro _ ⟨l, rfl⟩
    obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨hlt, hc⟩
  · refine mem_properChains_of_boundarySmall ⟨⟨0⟩, fun ⟨l, hl⟩ => h ⟨⟨0⟩, ?_, ?_⟩⟩
    · obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact hl
    · exact show (0 : Fin (m + 2)) < Fin.last (m + 1) from Fin.last_pos'

theorem properHom_invertible (a : (properChains.{u} (Fin.last n) : SSet.{u}) _⦋0⦌) :
    X.IsInvertibleEdge (U.properHom.app _ ((properChains.{u} (Fin.last n) : SSet.{u}).σ 0 a,
      SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) := by
  obtain ⟨a, ha⟩ := a
  change X.IsInvertibleEdge (U.properValue ((properChains.{u} (Fin.last n)).map _ ha) _)
  by_cases hs : BoundarySmall a
  · rw [U.properValue_small _ (hs.map _)]
    exact U.value_invertible a hs
  · obtain ⟨c, hc, h⟩ := exists_through ha hs
    rw [U.properValue_through _ hc (h.map _),
      U.value_congr (cutLeft_map h _) _ ((boundarySmall_of_ne_last _ hc).map _)]
    exact U.value_invertible _ (boundarySmall_of_ne_last _ hc)

/-- A boundary of cylinders extends when the forced homotopies at the last vertex extend, with
ends at the family of a simplex that extends the boundary of the ends. -/
theorem exists_extension (y : X.obj (op ⦋m + 1⦌))
    (hy : ∂Δ[m + 1].ι ≫ SSet.yonedaEquiv.symm y = W ≫ stageCylinders.finish X)
    (G : StageChains (lastVertex.{u} (m + 1)).as ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (hG : ((properChains (Fin.last (m + 1))).ι ▷ Δ[1]) ≫ G = W.properHom)
    (hG₁ : ∀ (d : SimplexCategoryᵒᵖ) (v : (StageChains (lastVertex.{u} (m + 1)).as).obj d),
      (ι₁ ≫ G).app d v = X.map (startOperator v) y) :
    ∃ z : StageCylinder X (op ⦋m + 1⦌),
      ∂Δ[m + 1].ι ≫ SSet.yonedaEquiv.symm (show (stageCylinders X).obj _ from z) = W ∧
        z.point = y ∧
        ∀ (d : SimplexCategoryᵒᵖ) (v : (StageChains (lastVertex.{u} (m + 1)).as).obj d)
          (t : (Δ[1] : SSet.{u}).obj d),
          (z.hom (lastVertex.{u} (m + 1)).as).app d (v, t) = G.app d (v, t) := by
  classical
  let L := (lastVertex.{u} (m + 1)).as
  have hGp : ∀ (d : SimplexCategoryᵒᵖ) (v : (StageChains L).obj d) (hv) (t),
      G.app d (v, t) = W.properValue (v := v) hv t := fun d v hv t =>
    congrArg (fun φ : (properChains (Fin.last (m + 1)) : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ X =>
      φ.app d (⟨v, hv⟩, t)) hG
  let val (j : Idx.{u} (op ⦋m + 1⦌)) (d : SimplexCategoryᵒᵖ) (v : (StageChains j).obj d)
      (t : (Δ[1] : SSet.{u}).obj d) : X.obj d :=
    if hj : j = L then G.app d ((hj ▸ v : (StageChains L).obj d), t)
    else W.value v (boundarySmall_of_ne_last v fun e => hj (ULift.ext _ _ e)) t
  have hlast : ∀ (d : SimplexCategoryᵒᵖ) (v : (StageChains L).obj d) t,
      val L d v t = G.app d (v, t) := fun d v t => dif_pos rfl
  have hne : ∀ {j : Idx.{u} (op ⦋m + 1⦌)} (d : SimplexCategoryᵒᵖ) (v : (StageChains j).obj d)
      (hj : j.down ≠ Fin.last (m + 1)) t,
      val j d v t = W.value v (boundarySmall_of_ne_last v hj) t := fun d v hj t =>
    dif_neg fun e => hj (congrArg ULift.down e)
  have hsmall : ∀ {j : Idx.{u} (op ⦋m + 1⦌)} (d : SimplexCategoryᵒᵖ)
      (v : (StageChains j).obj d) (hv : BoundarySmall v) t, val j d v t = W.value v hv t :=
    fun {j} d v hv t => by
      by_cases hj : j = L
      · subst hj
        rw [hlast, hGp d v (mem_properChains_of_boundarySmall hv), W.properValue_small _ hv]
      · exact hne d v (fun e => hj (ULift.ext _ _ e)) t
  let z : StageCylinder X (op ⦋m + 1⦌) :=
    { point := y
      hom := fun j =>
        { app := fun d => ↾fun x => val j d x.1 x.2
          naturality := fun d d' θ => by
            ext ⟨v, t⟩
            change val j d' ((StageChains j).map θ v) ((Δ[1] : SSet.{u}).map θ t) = _
            by_cases hj : j = L
            · subst hj
              rw [hlast]
              exact (NatTrans.naturality_apply G θ
                (show (StageChains L ⊗ (Δ[1] : SSet.{u}) : SSet.{u}).obj d from (v, t))).trans
                (congrArg (X.map θ) (hlast d v t).symm)
            · have hj' : j.down ≠ Fin.last (m + 1) := fun e => hj (ULift.ext _ _ e)
              rw [hne _ _ hj']
              exact (W.value_map θ v (boundarySmall_of_ne_last v hj') t).trans
                (congrArg (X.map θ) (hne d v hj' t).symm) }
      hom_comp := fun i j d v w t => by
        change val j d (StageChains.comp v w) t = val i d v t
        by_cases hj : j = L
        · subst hj
          by_cases hi : i = L
          · subst hi
            rw [StageChains.comp_id]
          · have hi' : i.down ≠ Fin.last (m + 1) := fun e => hi (ULift.ext _ _ e)
            have hmem : StageChains.comp v w ∈ (properChains (Fin.last (m + 1))).obj d := by
              refine Or.inr ⟨i, ?_⟩
              rintro _ ⟨l, rfl⟩
              exact ⟨lt_of_le_of_ne (ULift.up_le.2 (Fin.le_last _)) hi, through_comp v w l⟩
            rw [hlast, hne d v hi', hGp d _ hmem, W.properValue_through hmem hi' (through_comp v w)]
            exact W.value_congr (cutLeft_comp v w) _ _ t
        · have hj' : j.down ≠ Fin.last (m + 1) := fun e => hj (ULift.ext _ _ e)
          have hi' : i.down ≠ Fin.last (m + 1) := fun e => hj' (le_antisymm (Fin.le_last _)
            (e ▸ (Chains.le_of_chain w : i ≤ j)))
          rw [hne d _ hj', hne d v hi']
          exact W.value_comp v w _ _ t
      hom_end := fun j d v => by
        change val j d v _ = _
        by_cases hj : j = L
        · subst hj
          exact (hlast d v _).trans (hG₁ d v)
        · have hv := boundarySmall_of_ne_last v fun e => hj (ULift.ext _ _ e)
          exact (hne d v (fun e => hj (ULift.ext _ _ e)) _).trans ((W.value_end v hv
            (not_surjective_startOperator hv)).trans (congrArg
              (fun ψ : (∂Δ[m + 1] : SSet.{u}) ⟶ X => ψ.app d (bdSimplex (startOperator v)
                (not_surjective_startOperator hv))) hy).symm)
      hom_invertible := fun j a => by
        change X.IsInvertibleEdge (val j _ ((StageChains j).σ 0 a) _)
        by_cases hj : j = L
        · subst hj
          refine (congrArg X.IsInvertibleEdge ((hlast _ _ _).trans (hGp _ _
            ((properChains (Fin.last (m + 1))).map _ (mem_properChains_vertex a)) _))).mpr ?_
          exact W.properHom_invertible ⟨a, mem_properChains_vertex a⟩
        · have hj' : j.down ≠ Fin.last (m + 1) := fun e => hj (ULift.ext _ _ e)
          rw [hne _ _ hj']
          exact W.value_invertible a (boundarySmall_of_ne_last a hj') }
  refine ⟨z, ?_, rfl, fun d v t => hlast d v t⟩
  ext e s
  obtain ⟨φ, hφ, rfl⟩ := exists_bdSimplex s
  change z.map φ = W.cylinder φ hφ
  refine StageCylinder.ext' (W.cylinder_point hy φ hφ).symm fun d i v t => ?_
  exact (hsmall d _ (boundarySmall_push hφ v) t).trans
    (W.cylinder_eq_value_push φ hφ v t).symm

end CylinderBoundary

end InfinityCat
