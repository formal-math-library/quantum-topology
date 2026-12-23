/-
Push-forward of forms on the states at the points of curves under diffeomorphisms.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Image
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Pushforward
import Canon.Lemmas.FurtherProofs.LevelVacua.FlatSections

/-!
# Push-forward of forms

A diffeomorphism of marked surfaces which carries the weights renumbers the factors of the state
spaces.  The push-forward of a form is its composite with this renumbering: it carries vacua of a
curve to vacua of an image and intertwines the operators of motions.

## Main definitions and results

* `LevelVacua.pullTensor`, `LevelVacua.pushForm`.
* `LevelVacua.isPushforward_iff`: the push-forward is `pushForm`.
* `LevelVacua.pushForm_mem_vacua`: vacua go to vacua.
* `LevelVacua.pullTensor_connectionOperator`: the operators correspond.
* `LevelVacua.IsPropagation.pushForm`: propagation is respected.
-/

open Filter Topology BordismB BordismB.MarkedSurface CFT LieAlgebra FarTopology.ConformalBlocks
open scoped TensorProduct Manifold ContDiff

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LevelVacua

variable {D : LevelData} {S T U : MarkedSurface} {m m' : ℕ}
  {φ : Morphism.MarkedDiffeo S T} {l : S.points → D.Label} {l' : T.points → D.Label}

/-- A map natural in the weight commutes with the identification of modules of equal weights. -/
theorem moduleCast_natural (F : ∀ w : D.Label, Module.End ℂ (D.module w)) {w w' : D.Label}
    (h : w = w') (x : D.module w) : moduleCast D h (F w x) = F w' (moduleCast D h x) := by
  subst h
  rfl

/-- Identifications of modules of equal weights compose. -/
theorem moduleCast_trans {w w' w'' : D.Label} (h : w = w') (h' : w' = w'') (x : D.module w) :
    moduleCast D h' (moduleCast D h x) = moduleCast D (h.trans h') x := by
  subst h h'
  rfl

/-- Casts of pairs compose. -/
theorem map_moduleCast_trans {w w' w'' v v' v'' : D.Label} (h : w = w') (h' : w' = w'') (g : v = v')
    (g' : v' = v'') (z : D.module w ⊗[ℂ] D.module v) :
    TensorProduct.map (moduleCast D h').toLinearMap (moduleCast D g').toLinearMap
        (TensorProduct.map (moduleCast D h).toLinearMap (moduleCast D g).toLinearMap z) =
      TensorProduct.map (moduleCast D (h.trans h')).toLinearMap
        (moduleCast D (g.trans g')).toLinearMap z := by
  subst h h' g g'
  simp [moduleCast]

/-- The weights at corresponding indices agree. -/
theorem pointWeight_indexEquiv
    (hl : ∀ p : S.points, l' ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p)
    (i : PointIndex S m) : pointWeight D l' (indexEquiv φ m i) = pointWeight D l i := by
  rcases i with p | k
  · exact hl p
  · rfl

variable (D φ l l')
  (hl : ∀ p : S.points, l' ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = l p)

/-- The renumbering of the factors of the state space along a diffeomorphism. -/
def pullTensor : StateSpace D l' m ≃ₗ[ℂ] StateSpace D l m :=
  (PiTensorProduct.reindex ℂ (fun i => D.module (pointWeight D l' i))
      (indexEquiv φ m).symm).trans
    (PiTensorProduct.congr fun i => moduleCast D (pointWeight_indexEquiv hl i))

/-- The push-forward of forms along a diffeomorphism. -/
def pushForm : Module.Dual ℂ (StateSpace D l m) ≃ₗ[ℂ] Module.Dual ℂ (StateSpace D l' m) :=
  (pullTensor D φ l l' hl).dualMap

variable {D φ l l'}

/-- The renumbering of a pure tensor. -/
theorem pullTensor_tprod (u : ∀ i, D.module (pointWeight D l' i)) :
    pullTensor D φ l l' hl (PiTensorProduct.tprod ℂ u) = PiTensorProduct.tprod ℂ
      fun i => moduleCast D (pointWeight_indexEquiv hl i) (u (indexEquiv φ m i)) := by
  rw [pullTensor, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod]
  exact PiTensorProduct.congr_tprod _ _

/-- **The push-forward relation** is the map `pushForm`. -/
theorem isPushforward_iff {Φ : Module.Dual ℂ (StateSpace D l m)}
    {Φ' : Module.Dual ℂ (StateSpace D l' m)} :
    IsPushforward D φ l l' hl Φ Φ' ↔ Φ' = pushForm D φ l l' hl Φ := by
  refine ⟨fun h => PiTensorProduct.ext (MultilinearMap.ext fun u => ?_), ?_⟩
  · exact (h (fun i => moduleCast D (pointWeight_indexEquiv hl i) (u (indexEquiv φ m i))) u
      (fun _ => rfl) fun _ => rfl).trans (congrArg Φ (pullTensor_tprod hl u)).symm
  · rintro rfl u u' h₁ h₂
    refine congrArg Φ ((pullTensor_tprod hl u').trans
      (congrArg _ (funext fun i => ?_)))
    rcases i with p | k
    · exact h₁ p
    · exact h₂ k

/-- The renumbering commutes with maps of the factors which correspond. -/
theorem pullTensor_map {f : ∀ i, Module.End ℂ (D.module (pointWeight (m := m) D l i))}
    {f' : ∀ i, Module.End ℂ (D.module (pointWeight (m := m) D l' i))}
    (hf : ∀ i x, moduleCast D (pointWeight_indexEquiv hl i) (f' (indexEquiv φ m i) x) =
      f i (moduleCast D (pointWeight_indexEquiv hl i) x)) (v : StateSpace D l' m) :
    pullTensor D φ l l' hl (PiTensorProduct.map f' v) =
      PiTensorProduct.map f (pullTensor D φ l l' hl v) := by
  suffices h : (pullTensor D φ l l' hl).toLinearMap ∘ₗ PiTensorProduct.map f' =
      PiTensorProduct.map f ∘ₗ (pullTensor D φ l l' hl).toLinearMap from LinearMap.congr_fun h v
  refine PiTensorProduct.ext (MultilinearMap.ext fun u => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, pullTensor_tprod]
  exact congrArg _ (funext fun i => hf i _)

/-- The renumbering commutes with one operator natural in the weight, at corresponding
indices. -/
theorem pullTensor_map_update [DecidableEq (PointIndex S m)] [DecidableEq (PointIndex T m)]
    (F : ∀ w : D.Label, Module.End ℂ (D.module w)) (i : PointIndex S m) (v : StateSpace D l' m) :
    pullTensor D φ l l' hl (PiTensorProduct.map (Function.update (fun _ => LinearMap.id)
        (indexEquiv φ m i) (F _)) v) =
      PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i (F _))
        (pullTensor D φ l l' hl v) := by
  refine pullTensor_map hl (fun k x => ?_) v
  rcases eq_or_ne k i with rfl | hk
  · simp only [Function.update_self]
    exact moduleCast_natural F _ x
  · simp [hk]

/-- The renumbering carries the operator of a motion to that of the renumbered series. -/
theorem pullTensor_motionOperator (ℓ : PointIndex T m → LaurentSeries ℂ) (v : StateSpace D l' m) :
    pullTensor D φ l l' hl (motionOperator D l' ℓ v) =
      motionOperator D l (fun i => ℓ (indexEquiv φ m i)) (pullTensor D φ l l' hl v) := by
  simp only [motionOperator, LinearMap.sum_apply, map_sum]
  rw [← (indexEquiv φ m).sum_comp]
  exact Finset.sum_congr rfl fun i _ => @pullTensor_map_update _ _ _ _ _ _ _ hl
    (Classical.decEq _) (Classical.decEq _) (fun w => fieldOperator D w (ℓ (indexEquiv φ m i))) i v

/-- **The renumbering carries the operators of the connection to one another.** -/
theorem pullTensor_connectionOperator (ℓ σ : PointIndex T m → LaurentSeries ℂ)
    (v : StateSpace D l' m) :
    pullTensor D φ l l' hl (connectionOperator D l' ℓ σ v) =
      connectionOperator D l (fun i => ℓ (indexEquiv φ m i)) (fun i => σ (indexEquiv φ m i))
        (pullTensor D φ l l' hl v) := by
  simp only [connectionOperator, LinearMap.add_apply, map_add, LinearMap.smul_apply, map_smul,
    LinearMap.id_apply, pullTensor_motionOperator hl ℓ]
  rw [(indexEquiv φ m).sum_comp fun j => (σ j * ℓ j).coeff (-1)]

/-- **The push-forward of a vacuum of a curve is a vacuum of an image.** -/
theorem pushForm_mem_vacua {c : PointedCurve S m} {c' : PointedCurve T m}
    (h : PointedCurve.IsImage φ c c') {Φ : Module.Dual ℂ (StateSpace D l m)}
    (hΦ : Φ ∈ vacua D c l) : pushForm D φ l l' hl Φ ∈ vacua D c' l' := by
  let := Classical.decEq (PointIndex S m)
  let := Classical.decEq (PointIndex T m)
  rw [vacua, Submodule.mem_dualAnnihilator] at hΦ ⊢
  intro w hw
  refine hΦ _ ?_
  show (pullTensor D φ l l' hl).toLinearMap w ∈ _
  induction hw using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb => rw [map_smul]; exact Submodule.smul_mem _ a hb
  | mem w hw =>
    obtain ⟨x, f, e, v, hf, he, rfl⟩ := hw
    refine Submodule.subset_span ⟨x, f ∘ φ.1, fun i => e (indexEquiv φ m i),
      pullTensor D φ l l' hl v, fun p hp => ?_, fun i => ?_, ?_⟩
    · refine (hf (φ.1 p) fun ⟨j, hj⟩ => ?_).comp p (h.1 p)
      obtain ⟨i, rfl⟩ := (indexEquiv φ m).surjective j
      exact hp ⟨i, φ.1.injective ((h.point_eq i).symm.trans hj)⟩
    · filter_upwards [he (indexEquiv φ m i),
        mem_nhdsWithin_of_mem_nhds (h.coordInv_eventuallyEq i)] with s hs hs'
      exact Eq.mp (congrArg (fun z => HasSum _ z) (congrArg f hs')) hs
    · rw [map_sum, ← (indexEquiv φ m).sum_comp]
      exact Finset.sum_congr rfl fun i _ => pullTensor_map_update hl
        (fun w => (D.rep w).toLieHom
          (AffineLaurent.loop _ _ (e (indexEquiv φ m i) ⊗ₜ x))) i v

/-- **Push-forwards respect propagation of vacua.** -/
theorem IsPropagation.pushForm {j : Fin m ↪ Fin m'} {Φ : Module.Dual ℂ (StateSpace D l m)}
    {Φ' : Module.Dual ℂ (StateSpace D l m')} (h : IsPropagation D j l Φ Φ') :
    IsPropagation D j l' (LevelVacua.pushForm D φ l l' hl Φ)
      (LevelVacua.pushForm D φ l l' hl Φ') := by
  intro u u' h₁ h₂ h₃
  refine (congrArg Φ' (pullTensor_tprod hl u')).trans (Eq.trans ?_
    (congrArg Φ (pullTensor_tprod hl u)).symm)
  exact h _ _ (fun p => congrArg (moduleCast D (hl p)) (h₁ (markedEquiv φ p))) h₂ h₃

/-- **Push-forwards compose.** -/
theorem IsPushforward.trans {ψ : Morphism.MarkedDiffeo T U} {l'' : U.points → D.Label}
    (hl' : ∀ p : T.points, l'' ⟨ψ.1 p, (ψ.2.apply_mem_points_iff p).2 p.2⟩ = l' p)
    {Φ : Module.Dual ℂ (StateSpace D l m)} {Φ' : Module.Dual ℂ (StateSpace D l' m)}
    {Φ'' : Module.Dual ℂ (StateSpace D l'' m)} (h : IsPushforward D φ l l' hl Φ Φ')
    (h' : IsPushforward D ψ l' l'' hl' Φ' Φ'') :
    IsPushforward D (φ.trans ψ) l l'' (fun p => (hl' (markedEquiv φ p)).trans (hl p)) Φ Φ'' := by
  intro u u'' h₁ h₂
  refine (h' (fun i => moduleCast D (pointWeight_indexEquiv hl' i) (u'' (indexEquiv ψ m i))) u''
    (fun _ => rfl) fun _ => rfl).trans (h u _ (fun p => ?_) h₂)
  refine Eq.trans ?_ (h₁ p)
  exact moduleCast_trans _ _ _

end LevelVacua

end
