/-
The sewing tensors read at the two branches, and the independence of their leading terms.
-/
import Canon.Lemmas.ConformalBlock.Propagation.Reindex
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.SewingTensors
import Canon.Lemmas.FurtherProofs.LevelVacua.Factorisation.Compatible
import Canon.Lemmas.FurtherProofs.LevelVacua.Glueing.Branches
import Canon.Lemmas.FurtherProofs.LevelVacua.Sewing

/-!
# The leading terms of the sewn series

The points of a curve on the surface which is glued are the two branches and the points of the
glued surface.  Read so, the value of a vacuum at a sewing tensor is its pairing at the branches
with values in forms of the glued surface.  When each component has a further point, the values at
the sewing tensors of degree zero of vacua for different labels are independent.

## Main results

* `LevelVacua.branchForm_branchValue`.
* `LevelVacua.eq_zero_of_sum_sewingTensor_zero`.
-/

noncomputable section

open scoped TensorProduct Manifold
open BordismB CFT CFT.Propagation LieAlgebra ModularFunctor FarTopology.ConformalBlocks

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {D : LevelData} {S S' : MarkedSurface} {p q : S.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {m : ℕ}

/-- The weight at a branch or at another point, for the label `μ` at the node. -/
def branchWeight (G : S.Glueing p q g S') (l : S'.points → D.Label) (μ : D.Label)
    (j : Option (Option (PointIndex S' m))) : D.Label :=
  pointWeight D (G.label l μ) (branchPointEquiv G j)

/-- The weights away from the branches are those of the glued surface. -/
theorem branchWeight_some_some (G : S.Glueing p q g S') (l : S'.points → D.Label) (μ : D.Label)
    (i : PointIndex S' m) : branchWeight G l μ (some (some i)) = pointWeight D l i := by
  cases i with
  | inl y => exact G.label_collapse l μ y _ rfl
  | inr k => rfl

/-- The weight at the first branch. -/
theorem branchWeight_some_none (G : S.Glueing p q g S') (l : S'.points → D.Label) (μ : D.Label) :
    branchWeight (m := m) G l μ (some none) = μ :=
  G.label_left l μ

/-- The weight at the second branch. -/
theorem branchWeight_none (G : S.Glueing p q g S') (l : S'.points → D.Label) (μ : D.Label) :
    branchWeight (m := m) G l μ none = LabelSet.dual μ :=
  G.label_right l μ

/-- A change between modules of equal weights is an intertwiner. -/
theorem moduleCast_apply_rep {w w' : D.Label} (h : w = w') (u : D.datum.Affine) (x : D.module w) :
    moduleCast D h ((D.rep w).toLieHom u x) = (D.rep w').toLieHom u (moduleCast D h x) := by
  subst h
  rfl

/-- A form on the tensors at all points, read at the branches and the other points. -/
def branchValue (G : S.Glueing p q g S') (l : S'.points → D.Label) (μ : D.Label)
    (Ψ : Module.Dual ℂ (StateSpace D (G.label l μ) m)) :
    Module.Dual ℂ (⨂[ℂ] j, D.module (branchWeight (m := m) G l μ j)) :=
  Ψ ∘ₗ (PiTensorProduct.reindex ℂ (fun i => D.module (pointWeight D (G.label l μ) i))
    (branchPointEquiv G).symm).symm.toLinearMap

open scoped Classical in
/-- A vacuum read at the branches is killed by the relations of the relabelled points. -/
theorem branchValue_mem (G : S.Glueing p q g S') (c : PointedCurve S m) (l : S'.points → D.Label)
    (μ : D.Label) {Ψ : Module.Dual ℂ (StateSpace D (G.label l μ) m)}
    (hΨ : Ψ ∈ vacua D c (G.label l μ)) :
    branchValue G l μ Ψ ∈ (conformalRelations (c.insertion.reindex (branchPointEquiv G))
      fun j => D.rep (branchWeight G l μ j)).dualAnnihilator := by
  unfold vacua at hΨ
  have hΨ' : Ψ ∈ (conformalRelations c.insertion fun i => D.rep (pointWeight D
      (G.label l μ) i)).dualAnnihilator := by
    exact mem_dualAnnihilator_conformalRelations_congr (H := fun i => D.module
      (pointWeight D (G.label l μ) i)) _ _ _ _ hΨ
  exact comp_reindex_symm_mem_dualAnnihilator (H := fun i => D.module
    (pointWeight D (G.label l μ) i)) c.insertion
    (fun i => D.rep (pointWeight D (G.label l μ) i)) (branchPointEquiv G) hΨ'

open scoped Classical in
/-- **Values at the sewing tensors.**  On compatible tensors the value of a form at a sewing
tensor is its pairing at the branches with the sewing element, read on the glued surface. -/
theorem branchForm_branchValue (G : S.Glueing p q g S') (γ : SewingFamily D)
    (l : S'.points → D.Label) (μ : D.Label) (d : ℤ)
    (Ψ : Module.Dual ℂ (StateSpace D (G.label l μ) m))
    (u' : ∀ i, D.module (pointWeight (m := m) D l i))
    (u : ∀ i, D.module (pointWeight (m := m) D (G.label l μ) i))
    (hu : ∀ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
      moduleCast D (w' := pointWeight (m := m) D l (Sum.inl y)) (G.label_collapse l μ y x hx)
        (u (Sum.inl x)) = u' (Sum.inl y)) (hk : ∀ k, u (Sum.inr k) = u' (Sum.inr k)) :
    branchForm (branchValue G l μ Ψ) (fun i => moduleCast D (branchWeight_some_some G l μ i))
      (TensorProduct.map (moduleCast D (branchWeight_some_none G l μ).symm).toLinearMap
        (moduleCast D (branchWeight_none G l μ).symm).toLinearMap (γ μ d))
      (PiTensorProduct.tprod ℂ u') = Ψ (sewingTensor G γ l μ d u) := by
  have hu' : (PiTensorProduct.congr fun i => moduleCast D
      (branchWeight_some_some (m := m) G l μ i)).symm (PiTensorProduct.tprod ℂ u') =
        PiTensorProduct.tprod ℂ fun i => u (branchPointEquiv G (some (some i))) := by
    refine (LinearEquiv.symm_apply_eq _).2 (Eq.trans ?_ (PiTensorProduct.congr_tprod _ _).symm)
    refine congrArg _ (funext fun i => ?_)
    cases i with
    | inl y => exact (hu y _ rfl).symm
    | inr k => exact (hk k).symm
  rw [branchForm_apply, hu']
  unfold sewingTensor
  exact congrArg Ψ ((reindex_symm_branchInsert
    (H := fun i => D.module (pointWeight D (G.label l μ) i)) (branchPointEquiv G) u _).trans
      (insertPair_congr_decEq _ _ _ _ _))

open scoped Classical in
/-- **Independence of the leading terms.**  Let each component have a further point.  When the
values of vacua at the sewing tensors of degree zero sum to zero on all compatible tensors, the
vacua vanish. -/
theorem eq_zero_of_sum_sewingTensor_zero (G : S.Glueing p q g S') (γ : SewingFamily D)
    (hγ : ∀ a, IsSewingElements D a (LabelSet.dual a) (γ a)) (c : PointedCurve S m)
    (hp : ∀ x, ∃ k, c.point (Sum.inr k) ∈ connectedComponent (α := S.surface.carrier) x)
    (l : S'.points → D.Label) (Ψ : ∀ μ, Module.Dual ℂ (StateSpace D (G.label l μ) m))
    (hΨ : ∀ μ, Ψ μ ∈ vacua D c (G.label l μ)) (s : Finset D.Label)
    (h : ∀ (u' : ∀ i, D.module (pointWeight (m := m) D l i))
      (u : ∀ μ i, D.module (pointWeight D (G.label l μ) i)),
      (∀ μ (y : S'.points) (x : S.points) (hx : G.collapse y = x),
        moduleCast D (w' := pointWeight (m := m) D l (Sum.inl y)) (G.label_collapse l μ y x hx)
          (u μ (Sum.inl x)) = u' (Sum.inl y)) →
      (∀ μ k, u μ (Sum.inr k) = u' (Sum.inr k)) →
        ∑ μ ∈ s, Ψ μ (sewingTensor G γ l μ 0 (u μ)) = 0) : ∀ μ ∈ s, Ψ μ = 0 := by
  obtain ⟨k, hk⟩ := hp p.1
  obtain ⟨k', hk'⟩ := hp q.1
  have hzero := eq_zero_of_sum_branchForm (τ := fun i => D.rep (pointWeight D l i))
    (lab := fun μ => branchWeight G l μ) (c.insertion.reindex (branchPointEquiv G))
    ⟨Sum.inr k, ?_⟩ ⟨Sum.inr k', ?_⟩ (fun μ i => moduleCast D (branchWeight_some_some G l μ i))
    (fun μ i => moduleCast_apply_rep _)
    (fun μ => branchValue G l μ (Ψ μ)) (fun μ => branchValue_mem G c l μ (hΨ μ))
    (fun μ μ' e => by simpa only [branchWeight_some_none] using e) s
    (fun μ => TensorProduct.map (moduleCast D (branchWeight_some_none G l μ).symm).toLinearMap
        (moduleCast D (branchWeight_none G l μ).symm).toLinearMap (γ μ 0))
    (fun μ _ => ?_) ?_
  · intro μ hμ
    exact LinearMap.ext fun t => by
      have := LinearMap.congr_fun (hzero μ hμ)
        (PiTensorProduct.reindex ℂ _ (branchPointEquiv G).symm t)
      exact ((congrArg (Ψ μ) (LinearEquiv.symm_apply_apply _ t)).symm.trans this).trans
        (LinearMap.zero_apply _)
  · show c.point (Sum.inr k) ∈ connectedComponent (c.point (Sum.inl p))
    exact (congrArg (fun y => c.point (Sum.inr k) ∈ connectedComponent y) (c.point_inl p)).mpr hk
  · show c.point (Sum.inr k') ∈ connectedComponent (c.point (Sum.inl q))
    exact (congrArg (fun y => c.point (Sum.inr k') ∈ connectedComponent y) (c.point_inl q)).mpr hk'
  · exact ((TensorProduct.congr (moduleCast D (branchWeight_some_none G l μ).symm)
      (moduleCast D (branchWeight_none G l μ).symm)).map_ne_zero_iff).2 (hγ μ).2.1
  refine PiTensorProduct.ext (MultilinearMap.ext fun u' => ?_)
  obtain ⟨u, hu, hku⟩ := exists_compatible_tensor G l u'
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.sum_apply, LinearMap.zero_apply]
  exact (Finset.sum_congr rfl fun μ _ =>
    branchForm_branchValue G γ l μ 0 (Ψ μ) u' (u μ) (hu μ) (hku μ)).trans (h u' u hu hku)

end LevelVacua

end
