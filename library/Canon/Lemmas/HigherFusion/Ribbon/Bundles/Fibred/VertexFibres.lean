import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Fibred.Rigid
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.VertexRestrictions

/-!
# The restrictions of constructible bundles with given fibres to the vertices

The restriction of a constructible bundle with given fibres to a vertex of the simplex is the fibre
there, and rigid isomorphisms are those whose restrictions to the vertices are identities.

## Main definitions

* `HigherFusion.FibredBundle.pointBundle V L`: a framed manifold with walls as a constant family of
  bundles over the point.
* `HigherFusion.FibredBundle.vertexFibres D`: several of them.

## Main results

* `HigherFusion.FibredBundle.toBundles_comp_vertexFunctor`
* `HigherFusion.FibredBundle.vertexFunctor_map_eq_iff`
-/

open CategoryTheory Opposite Set

noncomputable section

namespace HigherFusion.FibredBundle

open ConstructibleBundle
open HigherCat (constObj simplicialPower)
open ParameterSpace (simplex)
open Region (toVertexHom)

variable {P : ParameterSpace} {n : ℕ}

/-- The fibres of a bundle with given fibres. -/
theorem fibre_toConstructible {D : Fin (n + 1) → FramedFamily P} (b : FibredBundle D)
    (hD : ∀ j, (D j).IsManifold univ) (hD' : ∀ j, (D j).IsFibreBundle univ) (j : Fin (n + 1)) :
    (b.toConstructible hD hD').fibre j = D j := by
  have h (x : P.Points (D j).dim) : x ∈ (D j).space ↔ (x.1, x.2, 1) ∈ b.U j :=
    ⟨fun hx => b.generic j (x.1, x.2, 1) hx fun _ => ⟨one_pos, le_rfl⟩,
      fun hx => (b.mem_cubeSpace hx).1⟩
  refine FramedFamily.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq (funext fun x => ?_))
  · exact Set.ext fun x => and_iff_left_of_imp (h x).1
  · exact Set.ext fun x => and_iff_left_of_imp fun hx => (h x).1 ((hD j).subset hx)
  · by_cases hx : x ∈ (D j).space
    · exact indicator_of_mem ((h x).1 hx) _
    · exact (indicator_of_notMem (fun hx' => hx ((h x).2 hx')) _).trans ((hD j).eq_zero x hx).symm

variable {D : Fin (n + 1) → WalledFibre} {b b' : Family D P}

/-- The restrictions of two bundles with the same fibres to a vertex are equal. -/
theorem reindex_toVertexHom (b b' : Family D P) (v : Fin (n + 1)) :
    b.toConstructible.reindex (toVertexHom v) = b'.toConstructible.reindex (toVertexHom v) := by
  have h : ∀ b : Family D P, b.toConstructible.reindex (toVertexHom v) =
      Family.toConstructible (D := D ∘ toVertexHom v) (b.reindex (toVertexHom v)) :=
    fun b => (FibredBundle.toConstructible_reindex b _ _ _).symm
  exact (h b).trans ((congrArg Family.toConstructible (eq_of_point _ _)).trans (h b').symm)

/-- Morphisms are rigid if their restrictions to the vertices are identities. -/
theorem isRigid_iff (f : b.toConstructible ⟶ b'.toConstructible) : IsRigid f ↔
    ∀ v, (reindexFunctor P (toVertexHom v)).map f = eqToHom (reindex_toVertexHom b b' v) := by
  refine forall_congr' fun v => ?_
  rw [reindexFunctor_map_eq_iff]
  have h (x) (hx : x ∈ (b.toConstructible.unzip v).space) (hx' : x.2.2 = 1) :=
    map_eqToHom (reindex_toVertexHom b b' v) 0 (mem_reindex_toVertexHom hx hx')
  refine ⟨fun H x hx hx' => ?_, fun H x hx hx' => ?_⟩
  · have h := h x hx hx'
    have H := H x hx.2 hx'
    exact ⟨H.1.trans (eq_of_heq h.1).symm, funext fun t => (H.2 t).trans (h.2 t).symm⟩
  · have hx : x ∈ (b.toConstructible.unzip v).space := ⟨(b.mem_cubeSpace hx).1, hx⟩
    have h := h x hx hx'
    have H := H x hx hx'
    exact ⟨H.1.trans (eq_of_heq h.1), fun t => (congrFun H.2 t).trans (h.2 t)⟩

/-- A framed manifold with walls, as a constant family of bundles over the point. -/
def pointBundle (V : WalledFibre) (L : SimplexCategoryᵒᵖ) :
    (bundleGroupoid linkedBundles 0).obj L :=
  (Rigid.toBundles (fun _ => V) L).obj (nonempty_unique_space (fun _ => V) L).some.default

/-- Every bundle over the point with the fibre `V` is this family. -/
theorem toBundles_obj_point {D : Fin (0 + 1) → WalledFibre} {L : SimplexCategoryᵒᵖ}
    (b : Rigid D (simplex L.unop.len)) :
    (Rigid.toBundles D L).obj b = pointBundle (D 0) L := by
  obtain ⟨V, rfl⟩ : ∃ V, D = fun _ => V := ⟨D 0, funext fun i => congrArg D (Fin.ext (by omega))⟩
  exact congrArg _ ((nonempty_unique_space (fun _ => V) L).some.uniq b)

/-- These families are constant. -/
theorem constObj_pointBundle (V : WalledFibre) (L : SimplexCategoryᵒᵖ) :
    constObj (pointBundle V (op (.mk 0))) L = pointBundle V L :=
  toBundles_obj_point ((space fun _ : Fin (0 + 1) => V).map _
    (nonempty_unique_space (fun _ => V) (op (.mk 0))).some.default)

/-- The restriction to a vertex is the fibre there. -/
theorem groupoidReindex_obj {L : SimplexCategoryᵒᵖ} (b : Rigid D (simplex L.unop.len))
    (v : Fin (n + 1)) : ((groupoidReindex linkedBundles (toVertexHom v)).app L).toFunctor.obj
      ((Rigid.toBundles D L).obj b) = pointBundle (D v) L := by
  refine Eq.trans ?_ (toBundles_obj_point (D := D ∘ toVertexHom v)
    ((spaces.map (toVertexHom v) D).app L b))
  let mk (X : {X : ConstructibleBundle (simplex L.unop.len) 0 // linkedBundles.holds X}) :
      (bundleGroupoid linkedBundles 0).obj L :=
    (⟨⟨X.1, X.2⟩⟩ : Core (ObjectProperty.FullSubcategory _))
  have h : (⟨b.1.toConstructible.reindex (toVertexHom v), linkedBundles.reindex _ b.2⟩ :
      {X : ConstructibleBundle (simplex L.unop.len) 0 // linkedBundles.holds X}) =
    ⟨Family.toConstructible (D := D ∘ toVertexHom v) (b.1.reindex (toVertexHom v)),
      ((spaces.map (toVertexHom v) D).app L b).2⟩ :=
    Subtype.ext (FibredBundle.toConstructible_reindex b.1 _ _ _).symm
  exact congrArg mk h

variable {N L : SimplexCategoryᵒᵖ} {D : Fin (N.unop.len + 1) → WalledFibre}

variable (D) in
/-- Several framed manifolds with walls, as bundles over the point. -/
def vertexFibres : (simplicialPower (bundleGroupoid linkedBundles 0) N).obj (op (.mk 0)) :=
  fun v => pointBundle (D v) (op (.mk 0))

/-- The restrictions to the vertices are the fibres. -/
theorem vertexFunctor_obj (b : Rigid D (simplex L.unop.len)) :
    ((vertexFunctor linkedBundles N).app L).toFunctor.obj ((Rigid.toBundles D L).obj b) =
      constObj (vertexFibres D) L :=
  funext fun v => (groupoidReindex_obj b v).trans (constObj_pointBundle (D v) L).symm

/-- Isomorphisms are rigid if their restrictions to the vertices are identities. -/
theorem vertexFunctor_map_eq_iff {b b' : Rigid D (simplex L.unop.len)}
    (f : (Rigid.toBundles D L).obj b ⟶ (Rigid.toBundles D L).obj b')
    (h : ((vertexFunctor linkedBundles N).app L).toFunctor.obj ((Rigid.toBundles D L).obj b) =
      ((vertexFunctor linkedBundles N).app L).toFunctor.obj ((Rigid.toBundles D L).obj b')) :
    ((vertexFunctor linkedBundles N).app L).toFunctor.map f = eqToHom h ↔
      IsRigid ((groupoidForget linkedBundles N.unop.len L).map f) := by
  refine funext_iff.trans (Iff.trans (forall_congr' fun v => ?_) (isRigid_iff _).symm)
  rw [show eqToHom h v = eqToHom (congrFun h v) from Functor.eqToHom_proj h v]
  refine ⟨fun e => ?_, fun e => groupoidForget_map_injective ?_⟩
  · exact (congrArg (groupoidForget linkedBundles 0 L).map e).trans (eqToHom_map _ _)
  · exact e.trans (eqToHom_map (groupoidForget linkedBundles 0 L) (congrFun h v)).symm

/-- The restrictions of rigid isomorphisms to the vertices are identities. -/
theorem toBundles_comp_vertexFunctor (D : Fin (N.unop.len + 1) → WalledFibre)
    (L : SimplexCategoryᵒᵖ) :
    Rigid.toBundles D L ⋙ ((vertexFunctor linkedBundles N).app L).toFunctor =
      (Functor.const _).obj (constObj (vertexFibres D) L) := by
  refine CategoryTheory.Functor.ext vertexFunctor_obj fun b b' e => ?_
  have h := (vertexFunctor_map_eq_iff ((Rigid.toBundles D L).map e)
    ((vertexFunctor_obj b).trans (vertexFunctor_obj b').symm)).2 e.2
  refine h.trans ?_
  simp

/-- Isomorphisms whose restrictions to the vertices are identities come from one rigid
isomorphism. -/
theorem existsUnique_rigid {b b' : Rigid D (simplex L.unop.len)}
    {f : (Rigid.toBundles D L).obj b ⟶ (Rigid.toBundles D L).obj b'}
    (hf : IsRigid ((groupoidForget linkedBundles N.unop.len L).map f)) :
    ∃! g : b ⟶ b', (Rigid.toBundles D L).map g = f := by
  refine ⟨⟨(ObjectProperty.ι _).mapIso f.iso, hf⟩, rfl, fun g hg => ?_⟩
  subst hg
  rfl

end HigherFusion.FibredBundle

end
