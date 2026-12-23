/-
The axioms of a topological Hopf algebra in coordinates.
-/
import Canon.Hadic.Antipode
import Canon.Lemmas.Hadic.Coordinates

/-!
# The axioms of a topological Hopf algebra in coordinates

Let `A` be an algebra over `k⟦X⟧`, `h = X`, that is as a module the formal series `V⟦h⟧` of vectors.
The axioms for a coproduct, a counit and an antipode of `A` are equations between series of linear
maps.

* `Hadic.isCoassociative_iff`, `Hadic.counit_comul_iff`, `Hadic.comul_counit_iff`: the axioms of a
  bialgebra.
* `Hadic.mul_comul_iff`: the axioms of the antipode.
-/

open PowerSeries FormalHom FormalHom.Series
open scoped TensorProduct
open FormalLinearMap (seriesComp seriesTensor seriesConst)

namespace Hadic

variable {k : Type*} [CommRing k] {V : Type*} [AddCommGroup V] [Module k V]
  {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {e : Coordinates k V A}
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {m : ℕ → V ⊗[k] V →ₗ[k] V}
  {u : ℕ → k →ₗ[k] V} {d : ℕ → V →ₗ[k] V ⊗[k] V} {c : ℕ → V →ₗ[k] k}

/-- The map `(Δ ⊗̂ id) ∘ Δ`, in coordinates. -/
theorem comul_fst_apply (hΔ : ∀ x, Δ (e x) = tensorEquiv e e (ofHom d x)) (x : Series V) :
    completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (Δ (e x)) = tensorEquiv (tensorEquiv e e) e
      (ofHom (seriesComp (seriesTensor d (seriesConst LinearMap.id)) d) x) :=
  (congrArg (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)) (hΔ x)).trans
    ((completedTensorMap_tensorEquiv e e (tensorEquiv e e) e hΔ (id_apply_coordinates e) _).trans
      (congrArg (tensorEquiv (tensorEquiv e e) e) (ofHom_seriesComp _ _ _).symm))

/-- The map `(id ⊗̂ Δ) ∘ Δ`, in coordinates. -/
theorem comul_snd_apply (hΔ : ∀ x, Δ (e x) = tensorEquiv e e (ofHom d x)) (x : Series V) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (Δ (e x)) = tensorEquiv e (tensorEquiv e e)
      (ofHom (seriesComp (seriesTensor (seriesConst LinearMap.id) d) d) x) :=
  (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ) (hΔ x)).trans
    ((completedTensorMap_tensorEquiv e e e (tensorEquiv e e) (id_apply_coordinates e) hΔ _).trans
      (congrArg (tensorEquiv e (tensorEquiv e e)) (ofHom_seriesComp _ _ _).symm))

/-- The map `(Δ ⊗̂ id) ∘ Δ` with the brackets moved, in coordinates. -/
theorem assoc_comul_fst_apply (hΔ : ∀ x, Δ (e x) = tensorEquiv e e (ofHom d x)) (x : Series V) :
    completedTensorAssoc k A (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (Δ (e x))) =
      tensorEquiv e (tensorEquiv e e) (ofHom (seriesComp
        (seriesConst (TensorProduct.assoc k V V V).toLinearMap)
          (seriesComp (seriesTensor d (seriesConst LinearMap.id)) d)) x) :=
  (congrArg (completedTensorAssoc k A) (comul_fst_apply hΔ x)).trans
    ((completedTensorAssoc_tensorEquiv e _).trans
      (congrArg (tensorEquiv e (tensorEquiv e e)) (ofHom_seriesComp _ _ _).symm))

/-- Coassociativity, in coordinates. -/
theorem isCoassociative_iff (hΔ : ∀ x, Δ (e x) = tensorEquiv e e (ofHom d x)) :
    IsCoassociative k A Δ ↔ seriesComp (seriesConst (TensorProduct.assoc k V V V).toLinearMap)
      (seriesComp (seriesTensor d (seriesConst LinearMap.id)) d) =
        seriesComp (seriesTensor (seriesConst LinearMap.id) d) d := by
  have h₁ (H : ∀ x, completedTensorAssoc k A (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (Δ (e x))) =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (Δ (e x))) : IsCoassociative k A Δ :=
    AlgHom.ext (e.surjective.forall.2 H)
  exact ⟨fun h => eq_of_forall_ofHom fun x => (tensorEquiv e (tensorEquiv e e)).injective
    ((assoc_comul_fst_apply hΔ x).symm.trans ((IsCoassociative.apply k h (e x)).trans
      (comul_snd_apply hΔ x))),
    fun h => h₁ fun x => (assoc_comul_fst_apply hΔ x).trans
      ((congrArg (fun s => tensorEquiv e (tensorEquiv e e) (ofHom s x)) h).trans
        (comul_snd_apply hΔ x).symm)⟩

/-- The left counit law, in coordinates. -/
theorem counit_comul_iff (hΔ : ∀ x, Δ (e x) = tensorEquiv e e (ofHom d x))
    (hε : ∀ x, ε (e x) = scalarCoordinates k (ofHom c x)) :
    (∀ a : A, completedTensorMap k ε (AlgHom.id k⟦X⟧ A) (Δ a) = Hadic.tmul k 1 a) ↔
      seriesComp (seriesTensor c (seriesConst LinearMap.id)) d =
        seriesConst (TensorProduct.lid k V).symm.toLinearMap := by
  have h₁ (x : Series V) : completedTensorMap k ε (AlgHom.id k⟦X⟧ A) (Δ (e x)) =
      tensorEquiv (scalarCoordinates k) e
        (ofHom (seriesComp (seriesTensor c (seriesConst LinearMap.id)) d) x) := by
    rw [hΔ, completedTensorMap_tensorEquiv e e (scalarCoordinates k) e hε (id_apply_coordinates e),
      ofHom_seriesComp]
  have h₂ (x : Series V) : Hadic.tmul k (1 : k⟦X⟧) (e x) = tensorEquiv (scalarCoordinates k) e
      (ofHom (seriesConst (TensorProduct.lid k V).symm.toLinearMap) x) := by
    rw [ofHom_lid_symm, tensorEquiv_tmul, scalarCoordinates_oneSeries]
  rw [e.surjective.forall]
  simp only [h₁, h₂, (tensorEquiv (scalarCoordinates k) e).injective.eq_iff]
  exact ⟨eq_of_forall_ofHom, fun h x => congrArg (ofHom · x) h⟩

/-- The right counit law, in coordinates. -/
theorem comul_counit_iff (hΔ : ∀ x, Δ (e x) = tensorEquiv e e (ofHom d x))
    (hε : ∀ x, ε (e x) = scalarCoordinates k (ofHom c x)) :
    (∀ a : A, completedTensorMap k (AlgHom.id k⟦X⟧ A) ε (Δ a) = Hadic.tmul k a 1) ↔
      seriesComp (seriesTensor (seriesConst LinearMap.id) c) d =
        seriesConst (TensorProduct.rid k V).symm.toLinearMap := by
  have h₁ (x : Series V) : completedTensorMap k (AlgHom.id k⟦X⟧ A) ε (Δ (e x)) =
      tensorEquiv e (scalarCoordinates k)
        (ofHom (seriesComp (seriesTensor (seriesConst LinearMap.id) c) d) x) := by
    rw [hΔ, completedTensorMap_tensorEquiv e e e (scalarCoordinates k) (id_apply_coordinates e) hε,
      ofHom_seriesComp]
  have h₂ (x : Series V) : Hadic.tmul k (e x) (1 : k⟦X⟧) = tensorEquiv e (scalarCoordinates k)
      (ofHom (seriesConst (TensorProduct.rid k V).symm.toLinearMap) x) := by
    rw [ofHom_rid_symm, tensorEquiv_tmul, scalarCoordinates_oneSeries]
  rw [e.surjective.forall]
  simp only [h₁, h₂, (tensorEquiv e (scalarCoordinates k)).injective.eq_iff]
  exact ⟨eq_of_forall_ofHom, fun h x => congrArg (ofHom · x) h⟩

/-- The map `a ⊗̂ b ↦ f(a) g(b)`, in coordinates. -/
theorem mulMap_tensorEquiv [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (hm : ∀ x y, e x * e y = e (ofHom m (FormalHom.Series.tmul k x y))) {f g : A →ₗ[k⟦X⟧] A}
    {a b : ℕ → V →ₗ[k] V} (hf : ∀ x, f (e x) = e (ofHom a x)) (hg : ∀ x, g (e x) = e (ofHom b x))
    (t : Series (V ⊗[k] V)) :
    mulMap k f g (tensorEquiv e e t) = e (ofHom (seriesComp m (seriesTensor a b)) t) := by
  have h : mulMap k f g ∘ₗ (tensorEquiv e e).toLinearMap =
      e.toLinearMap ∘ₗ ofHom (seriesComp m (seriesTensor a b)) :=
    linearMap_ext_tensor fun v w => by
      change mulMap k f g (tensorEquiv e e (FormalHom.Series.tmul k v w)) =
        e (ofHom (seriesComp m (seriesTensor a b)) (FormalHom.Series.tmul k v w))
      rw [tensorEquiv_tmul, mulMap, ofHom_seriesComp, ofHom_seriesTensor_tmul, ← hm, ← hf, ← hg]
      exact completionLinearLift_toCompletion k _ _
  exact LinearMap.congr_fun h t

/-- A scalar multiple of the unit, in coordinates. -/
theorem algebraMap_scalarCoordinates (hu : 1 = e (ofHom u (oneSeries k))) (x : Series k) :
    algebraMap k⟦X⟧ A (scalarCoordinates k x) = e (ofHom u x) := by
  conv_rhs => rw [eq_smul_oneSeries x, map_smul, map_smul, ← hu]
  exact Algebra.algebraMap_eq_smul_one _

/-- The antipode law, in coordinates. -/
theorem mul_comul_iff [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    (hm : ∀ x y, e x * e y = e (ofHom m (FormalHom.Series.tmul k x y)))
    (hu : 1 = e (ofHom u (oneSeries k))) (hΔ : ∀ x, Δ (e x) = tensorEquiv e e (ofHom d x))
    (hε : ∀ x, ε (e x) = scalarCoordinates k (ofHom c x)) {f g : A →ₗ[k⟦X⟧] A}
    {a b : ℕ → V →ₗ[k] V} (hf : ∀ x, f (e x) = e (ofHom a x)) (hg : ∀ x, g (e x) = e (ofHom b x)) :
    (∀ x : A, mulMap k f g (Δ x) = algebraMap k⟦X⟧ A (ε x)) ↔
      seriesComp m (seriesComp (seriesTensor a b) d) = seriesComp u c := by
  have h₁ (x : Series V) : mulMap k f g (Δ (e x)) =
      e (ofHom (seriesComp m (seriesComp (seriesTensor a b) d)) x) := by
    rw [hΔ, mulMap_tensorEquiv hm hf hg, ofHom_seriesComp, ofHom_seriesComp, ofHom_seriesComp]
  have h₂ (x : Series V) : algebraMap k⟦X⟧ A (ε (e x)) = e (ofHom (seriesComp u c) x) := by
    rw [hε, algebraMap_scalarCoordinates hu, ofHom_seriesComp]
  rw [e.surjective.forall]
  simp only [h₁, h₂, e.injective.eq_iff]
  exact ⟨eq_of_forall_ofHom, fun h x => congrArg (ofHom · x) h⟩

end Hadic
