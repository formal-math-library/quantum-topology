import Canon.Lemmas.CobordismProgram.Bisimplicial.DiagonalMono
import Canon.Lemmas.HigherCat.ObjectSquares
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Identities
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Nerve

/-!
# Rigid isomorphisms of bundles among all isomorphisms

An isomorphism of bundles over the simplex is the identity over the vertices if and only if its
restriction to every vertex is the identity.

## Main results

* `HigherFusion.Region.isPullback_rigidBundlesι`
* `HigherFusion.Region.surjective_rigidBundlesι`
-/

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram.Bisimplicial

noncomputable section

namespace HigherFusion.Region

variable {P : ParameterSpace} {O : SSet.{0}} {V : O ⟶ regions} {a n : ℕ} {L : SimplexCategoryᵒᵖ}

/-- The vertices of the simplex. -/
abbrev toVertexHom (v : Fin (n + 1)) : Fin (0 + 1) →o Fin (n + 1) :=
  (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).toOrderHom

/-- Isomorphisms that are the identity over every vertex are rigid. -/
theorem BundleChain.isRigid_of_vertices (c : BundleChain P a n)
    (h : ∀ v : Fin (n + 1), (c.reindex (toVertexHom v)).IsRigid) : c.IsRigid where
  fibre d e := funext fun v => congrFun ((h v).fibre d e) 0
  iso d e v x hx := by
    have h₁ := c.reindexIso_of_mem (toVertexHom v) d e (j := 0) (x := (x.1, x.2, 1))
      (((c.bundle d).reindex _).generic 0 (x.1, x.2, 1) hx fun _ => ⟨one_pos, le_rfl⟩)
    have e' : SimplexBundle.unzipPoint (toVertexHom v) 0 (x.1, x.2, 1) = (x.1, x.2, 1) :=
      Prod.ext rfl (Prod.ext rfl (unzipMap_one _ 0))
    rw [e'] at h₁
    have h₂ := (h v).iso d e 0 x hx
    exact ⟨h₁.1.symm.trans h₂.1, fun t => (congrFun h₁.2 t).symm.trans (h₂.2 t)⟩

/-- Chains with labels that are rigid over every vertex are rigid. -/
theorem LabelledChain.isRigid_of_vertices (c : LabelledChain V a n L)
    (h : ∀ v : Fin (n + 1), (c.reindex (toVertexHom v)).IsRigid) : c.IsRigid :=
  ⟨fun d e => funext fun v => congrFun ((h v).1 d e) 0,
    c.chain.isRigid_of_vertices fun v => (h v).2⟩

variable (V)

/-- The rigid chains of isomorphisms are all the chains that are rigid over the vertices. -/
theorem isPullback_rigidBundlesι (N : SimplexCategoryᵒᵖ) :
    IsPullback ((Functor.whiskerRight (rigidBundlesι V) diag).app N)
      ((toVertexObjects (rigidBundles V ⋙ diag)).app N) ((toVertexObjects (bundles V ⋙ diag)).app N)
      ((vertexPower.obj N).map ((Functor.whiskerRight (rigidBundlesι V) diag).app (op ⦋0⦌))) := by
  refine .of_forall_isPullback_app fun L => (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact NatTrans.congr_app (toVertexObjects_naturality _ N) L
  · exact fun x y h => Subtype.ext h.1
  · intro c r h
    have hv : ∀ v, LabelledChain.reindex (toVertexHom v) c = (r v).1 := fun v => congrFun h v
    exact ⟨⟨c, LabelledChain.isRigid_of_vertices c fun v => (hv v).symm ▸ (r v).2⟩, rfl,
      funext fun v => Subtype.ext (hv v)⟩

/-- Every path component of bundles over the point contains a rigid chain. -/
theorem surjective_rigidBundlesι : Function.Surjective
    (SSet.mapπ₀ ((Functor.whiskerRight (rigidBundlesι V) diag).app (op ⦋0⦌))) := fun y => by
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective y
  let c' : LabelledChain V 0 0 (op ⦋0⦌) := c
  have hc : c'.IsRigid := ⟨fun _ _ => congrArg c'.label (Subsingleton.elim (α := Fin 1) _ _),
    c'.chain.eq_idChain ▸ (c'.chain.bundle 0).isRigid_idChain 0⟩
  exact ⟨SSet.π₀.mk ⟨c', hc⟩, SSet.mapπ₀_mk _ _⟩

end HigherFusion.Region

end
