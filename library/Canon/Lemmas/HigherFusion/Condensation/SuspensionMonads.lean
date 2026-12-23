import Canon.HigherFusion.Condensation.Free
import Canon.Lemmas.HigherCat.CoherentNat
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.HigherFusion.Condensation.DiscreteTargets
import Canon.Lemmas.HigherFusion.Condensation.ShapeNerve

/-!
# Functors into suspensions from a full subcategory on one object

In the suspension of a higher category with discrete levels the only arrows from an object to
itself are identities. So a functor into it out of the full subobject on one component of objects
is constant, and it extends to the ambient higher category.

## Main results

* `HigherFusion.Condensation.app_obj_eq_of_fullSub_singleton`
* `HigherFusion.Condensation.exists_restriction_eq_suspension`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- An object in the component of `x₀` is an object of the full subobject on that component. -/
def componentObj {R : NUpleSimplicialSpace.{u} n} (x₀ x : R.Obj)
    (hx : SSet.π₀.mk x = SSet.π₀.mk x₀) : (fullSub R {SSet.π₀.mk x₀}).Obj :=
  ⟨x, fun v => mem_componentsSubcomplex_zero.2 (by
    rw [hom_zeroIndex_ext v (𝟙 _), op_id, R.map_id]
    exact hx)⟩

/-- A map to a set takes one value on all objects of the full subobject on one component. -/
theorem app_obj_eq_of_fullSub_singleton {R : NUpleSimplicialSpace.{u} n}
    [SSet.KanComplex (R.obj (op (zeroIndex n)))] {x₀ : R.Obj} {S : Type u}
    (f : (fullSub R {SSet.π₀.mk x₀}).obj (op (zeroIndex n)) ⟶ discrete.obj S)
    (x y : (fullSub R {SSet.π₀.mk x₀}).Obj) : f.app (op ⦋0⦌) x = f.app (op ⦋0⦌) y := by
  have mem : ∀ z : (fullSub R {SSet.π₀.mk x₀}).Obj, SSet.π₀.mk z.1 = SSet.π₀.mk x₀ := fun z => by
    have h := Set.mem_singleton_iff.1 (mem_componentsSubcomplex_zero.1 (z.2 (𝟙 _)))
    rw [op_id, R.map_id] at h
    exact h
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq _ ((mem x).trans (mem y).symm)
  let d : SSet.Edge (X := (fullSub R {SSet.π₀.mk x₀}).obj (op (zeroIndex n))) x y :=
    SSet.Edge.mk ⟨e.edge, fun v => mem_componentsSubcomplex_of_vertex 0 (by
      have h := Set.mem_singleton_iff.1 (mem_componentsSubcomplex_zero.1 (x.2 v))
      rw [vertex, ← NatTrans.naturality_apply, ← SimplexCategory.δ_one_eq_const]
      exact (congrArg (fun z => SSet.π₀.mk ((R.map v.op).app (op ⦋0⦌) z)) e.src_eq).trans h)⟩
      (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  exact discrete_app_edge f d

/-- A simplex of a level of a suspension all of whose vertices are the object `x` is the identity
of `x`. -/
theorem eq_degenerate_of_forall_vertex (Z : NUpleSimplicialSpace.{u} n)
    {K : Fin (n + 1) → SimplexCategory} (s : ((suspension.obj Z).obj (op K)) _⦋0⦌)
    (x : (suspension.obj Z).Obj)
    (h : ∀ v : zeroIndex (n + 1) ⟶ K, ((suspension.obj Z).map v.op).app (op ⦋0⦌) s = x) :
    s = ((suspension.obj Z).map (toZero K).op).app (op ⦋0⦌) x := by
  let p : SuspensionSimplex Z K (op ⦋0⦌) := s
  let q : SuspensionSimplex Z (zeroIndex (n + 1)) (op ⦋0⦌) := x
  have hc : ∀ l, p.1.1.down.toOrderHom l = q.1.1.down.toOrderHom 0 := fun l =>
    congrArg (fun r : SuspensionSimplex Z (zeroIndex (n + 1)) (op ⦋0⦌) =>
      r.1.1.down.toOrderHom 0)
      (h fun j => SimplexCategory.const ⦋0⦌ (K j)
        (Fin.cases (motive := fun j => Fin ((K j).len + 1)) l (fun _ => 0) j))
  refine SuspensionSimplex.ext_of_isConstantMap (Z := Z) ?_ ((hc 0).trans (hc _).symm)
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
  exact (hc l).trans (congrArg q.1.1.down.toOrderHom (Subsingleton.elim (α := Fin 1) _ _))

/-- **Functors on one object into a suspension extend.** If the levels of `Z` are discrete, a
functor into its suspension out of the full subobject on the component of an object `x₀` is, up
to equivalence, the restriction of a constant functor out of the ambient space. -/
theorem exists_restriction_eq_suspension {Z : NUpleSimplicialSpace.{u} n}
    (hZ : ∀ (k : (Fin n → SimplexCategory)ᵒᵖ) {j j' : SimplexCategoryᵒᵖ} (θ : j ⟶ j'),
      Function.Bijective ((Z.obj k).map θ))
    {R : NUpleSimplicialSpace.{u} (n + 1)} [SSet.KanComplex (R.obj (op (zeroIndex (n + 1))))]
    (x₀ : R.Obj)
    (φ : (coherentNat (fullSub R {SSet.π₀.mk x₀}) (suspension.obj Z)) _⦋0⦌) :
    ∃ ψ : (coherentNat R (suspension.obj Z)) _⦋0⦌,
      SSet.π₀.mk ((coherentNat.precomp (fullSubι R {SSet.π₀.mk x₀}) _).app (op ⦋0⦌) ψ) =
        SSet.π₀.mk φ := by
  let U := suspension.obj Z
  let V : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u := U ⋙ (evaluation _ _).obj (op ⦋0⦌)
  let e : V ⋙ discrete ⟶ U :=
    { app := fun K =>
        { app := fun L => (U.obj K).map (SimplexCategory.const L.unop ⦋0⦌ 0).op
          naturality := fun L L' θ => by
            refine ConcreteCategory.hom_ext _ _ fun s => ?_
            change (U.obj K).map (SimplexCategory.const L'.unop ⦋0⦌ 0).op s =
              (U.obj K).map θ ((U.obj K).map (SimplexCategory.const L.unop ⦋0⦌ 0).op s)
            rw [← Functor.map_comp_apply]
            exact congrArg (fun m => (U.obj K).map (Quiver.Hom.op m) s)
              (Subsingleton.elim (α := L'.unop ⟶ ⦋0⦌) _ _) }
      naturality := fun K K' f => by
        ext L s
        exact (NatTrans.naturality_apply (U.map f) (SimplexCategory.const L.unop ⦋0⦌ 0).op s).symm }
  have : IsIso e := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun K => (NatTrans.isIso_iff_isIso_app _).2
      fun L => (isIso_iff_bijective _).2 ⟨fun p q h => ?_, fun p => ?_⟩
    · have h' := congrArg (fun r => (U.obj K).map (SimplexCategory.const ⦋0⦌ L.unop 0).op r) h
      simp only [e] at h'
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
        show SimplexCategory.const ⦋0⦌ L.unop 0 ≫ SimplexCategory.const L.unop ⦋0⦌ 0 = 𝟙 _ from
          Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _, op_id, Functor.map_id_apply,
        Functor.map_id_apply] at h'
      exact h'
    · obtain ⟨⟨c, z⟩, hp⟩ := (p : SuspensionSimplex Z K.unop L)
      rcases z with _ | a
      · exact ⟨⟨(c, none), iff_of_true rfl (hp.1 rfl)⟩, SuspensionSimplex.ext rfl rfl⟩
      · obtain ⟨b, hb⟩ := (hZ (op (restIndex K.unop))
          (SimplexCategory.const L.unop ⦋0⦌ 0).op).2 a
        refine ⟨⟨(c, some b), iff_of_false (Option.some_ne_none b) fun h => by simpa using hp.2 h⟩,
          SuspensionSimplex.ext rfl ?_⟩
        exact congrArg some hb
  obtain ⟨α, hα⟩ := exists_natTrans_eq_of_discrete (V := V)
    ((coherentNat.postcomp _ (inv e)).app (op ⦋0⦌) φ)
  have hφ : φ = coherentNat.ofNatTrans (α ≫ e) := by
    rw [← coherentNat.postcomp_ofNatTrans, hα, ← NatTrans.comp_app_apply,
      ← coherentNat.postcomp_comp, IsIso.inv_hom_id, coherentNat.postcomp_id]
    rfl
  let c : U.Obj := ((α ≫ e).app _).app (op ⦋0⦌) (componentObj x₀ x₀ rfl)
  refine ⟨coherentNat.ofNatTrans (constMap c R), congrArg SSet.π₀.mk
    ((coherentNat.precomp_ofNatTrans _ _).trans
      ((congrArg coherentNat.ofNatTrans ?_).trans hφ.symm))⟩
  rw [← cancel_mono (inv e), Category.assoc α, IsIso.hom_inv_id, Category.comp_id]
  ext1
  funext K
  refine discrete_hom_ext fun s => ?_
  have id₀ : ∀ (L : (Fin (n + 1) → SimplexCategory)ᵒᵖ) (t : (U.obj L) _⦋0⦌),
      ((inv e).app L).app (op ⦋0⦌) t = t := fun L t => by
    have h := congrArg (fun m : U ⟶ U => (m.app L).app (op ⦋0⦌) t) (IsIso.inv_hom_id e)
    refine Eq.trans ?_ h
    exact (Functor.map_id_apply (U.obj L) (X := op ⦋0⦌) _).symm.trans
      (congrArg (fun m => (U.obj L).map (Quiver.Hom.op m) _)
        (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))
  refine (id₀ K _).trans (Eq.trans ?_ (Eq.symm
    (eq_degenerate_of_forall_vertex Z ((α.app K).app (op ⦋0⦌) s) c fun v => ?_)))
  · change (U.obj K).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op _ = _
    rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
  have hv : V.map v.op ((α.app K).app (op ⦋0⦌) s) =
      (α.app _).app (op ⦋0⦌) (componentObj x₀ x₀ rfl) :=
    (congrArg (fun f => f.app (op ⦋0⦌) s) (α.naturality v.op)).symm.trans
      (app_obj_eq_of_fullSub_singleton (α.app (op (zeroIndex (n + 1)))) _ _)
  refine hv.trans ?_
  have h₀ := congrArg (fun m : fullSub R {SSet.π₀.mk x₀} ⟶ V ⋙ discrete =>
    (m.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) (componentObj x₀ x₀ rfl))
    (Category.assoc α e (inv e) ▸ (by simp : α = α ≫ e ≫ inv e))
  exact h₀.trans (id₀ _ _)

end HigherFusion.Condensation
