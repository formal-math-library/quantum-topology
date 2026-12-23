import Canon.Lemmas.KTheory.AlgebraBundleTotal
import Canon.Lemmas.KTheory.AlgebraTwist
import Canon.Lemmas.KTheory.BundleTensor
import Canon.Lemmas.KTheory.EquivariantMaps

/-!
# Continuity of the action of a bundle of algebras

Elements of a bundle of algebras whose coordinates are continuous act continuously on every module
over it.
-/

noncomputable section

open Bundle Topology TensorProduct KTheory

namespace Supplements.AlgebraClasses

variable {τ : EquivariantTwist} {A : AlgebraTwist τ}

section Smul

open Classical in
/-- The element of an algebra with given coordinates. -/
def algebraVec (k : A.Chart) (x : τ.space) :
    (Fin (Module.finrank ℂ (A.model k).carrier) → ℂ) →ₗ[ℂ] (A.fiber x).carrier :=
  if h : x ∈ A.dom k then (A.coords k x h).symm.toLinearMap else 0

open Classical in
/-- The coordinates of an element of an algebra. -/
def algebraCoord (k : A.Chart) (x : τ.space) :
    (A.fiber x).carrier →ₗ[ℂ] (Fin (Module.finrank ℂ (A.model k).carrier) → ℂ) :=
  if h : x ∈ A.dom k then (A.coords k x h).toLinearMap else 0

/-- An element over the domain of a chart is determined by its coordinates. -/
theorem algebraVec_algebraCoord {k : A.Chart} {x : τ.space} (hx : x ∈ A.dom k)
    (a : (A.fiber x).carrier) : algebraVec k x (algebraCoord k x a) = a := by
  simp [algebraVec, algebraCoord, hx]

/-- Elements over the domain of a chart determine their coordinates. -/
theorem algebraVec_injective {k : A.Chart} {x : τ.space} (hx : x ∈ A.dom k) :
    Function.Injective (algebraVec k x) := by
  simpa [algebraVec, hx] using (A.coords k x hx).symm.injective

variable {Z : Type*} [TopologicalSpace Z] {b : Z → τ.space} {z₀ : Z} {E : TwistedBundle τ}
  {γ : E.Gradation} (M : A.ModuleStructure γ)

/-- Elements with constant coordinates act continuously. -/
theorem continuousAt_algebraVec {k : A.Chart} (h : b z₀ ∈ A.dom k) {p : ∀ z, E.bundle.E (b z)}
    (hp : ContinuousAt (fun z => (⟨b z, p z⟩ : TotalSpace ℂ E.bundle.E)) z₀) (v) :
    ContinuousAt (fun z => (⟨b z, M.smul (b z) (algebraVec k (b z) v) (p z)⟩ :
      TotalSpace ℂ E.bundle.E)) z₀ := by
  have := A.finite_model k
  refine ContinuousAt.comp (f := fun z => (⟨b z, p z⟩ : TotalSpace ℂ E.bundle.E))
    (g := fun p : TotalSpace ℂ E.bundle.E =>
      (⟨p.proj, M.smul p.proj (algebraVec k p.proj v) p.snd⟩ : TotalSpace ℂ E.bundle.E)) ?_ hp
  refine ContinuousOn.continuousAt (s := TotalSpace.proj ⁻¹' A.dom k) ?_
    (((A.isOpen_dom k).preimage E.bundle.continuous_proj).mem_nhds h)
  refine continuousOn_iff_continuous_domRestrict.2 ((M.continuous_smul k
    ((Module.finBasis ℂ (A.model k).carrier).equivFun.symm v)).congr fun q => ?_)
  have hq : q.1.proj ∈ A.dom k := q.2
  simp only [Set.domRestrict_apply, algebraVec, hq, dite_true]
  rfl

/-- Elements with continuous coordinates act continuously. -/
theorem continuousAt_smul {k : A.Chart} (h : b z₀ ∈ A.dom k) {a : ∀ z, (A.fiber (b z)).carrier}
    (ha : ContinuousAt (fun z => algebraCoord k (b z) (a z)) z₀) {p : ∀ z, E.bundle.E (b z)}
    (hp : ContinuousAt (fun z => (⟨b z, p z⟩ : TotalSpace ℂ E.bundle.E)) z₀) :
    ContinuousAt (fun z => (⟨b z, M.smul (b z) (a z) (p z)⟩ : TotalSpace ℂ E.bundle.E)) z₀ := by
  obtain ⟨c, hc⟩ := exists_localChart E.bundle (b z₀)
  have hb := ((c.continuousAt_iff hc).1 hp).1
  refine (c.continuousAt_iff hc).2 ⟨hb, ?_⟩
  refine (continuousAt_family_apply (T := fun z => c.coord (b z) ∘ₗ
    (M.smul (b z)).toLinearMap.flip (p z) ∘ₗ algebraVec k (b z)) (fun v =>
      ((c.continuousAt_iff hc).1 (continuousAt_algebraVec M h hp v)).2) ha).congr ?_
  filter_upwards [hb ((A.isOpen_dom k).mem_nhds h)] with z hz
  show c.coord (b z) (M.smul (b z) (algebraVec k (b z) (algebraCoord k (b z) (a z))) (p z)) = _
  rw [algebraVec_algebraCoord hz]

/-- Elements of the algebras that act continuously on a faithful module act continuously on every
module. -/
theorem continuousAt_smul_of_faithful {W : TwistedBundle τ} {γ' : W.Gradation}
    {N : A.ModuleStructure γ'} (hN : ∀ x, Function.Injective (N.smul x)) (hb : ContinuousAt b z₀)
    {a : ∀ z, (A.fiber (b z)).carrier}
    (ha : ∀ w : ∀ z, W.bundle.E (b z),
      ContinuousAt (fun z => (⟨b z, w z⟩ : TotalSpace ℂ W.bundle.E)) z₀ →
        ContinuousAt (fun z => (⟨b z, N.smul (b z) (a z) (w z)⟩ : TotalSpace ℂ W.bundle.E)) z₀)
    {p : ∀ z, E.bundle.E (b z)}
    (hp : ContinuousAt (fun z => (⟨b z, p z⟩ : TotalSpace ℂ E.bundle.E)) z₀) :
    ContinuousAt (fun z => (⟨b z, M.smul (b z) (a z) (p z)⟩ : TotalSpace ℂ E.bundle.E)) z₀ := by
  obtain ⟨k, hk⟩ := A.exists_mem_dom (b z₀)
  obtain ⟨c, hc⟩ := exists_localChart W.bundle (b z₀)
  refine continuousAt_smul M hk ?_ hp
  let T : ∀ z, _ →ₗ[ℂ] (Fin c.rank → Fin c.rank → ℂ) := fun z => LinearMap.pi fun i =>
    c.coord (b z) ∘ₗ (N.smul (b z)).toLinearMap.flip (c.vec (b z) (Pi.single i 1)) ∘ₗ
      algebraVec k (b z)
  have hv : ∀ i, ContinuousAt (fun z => (⟨b z, c.vec (b z) (Pi.single i 1)⟩ :
      TotalSpace ℂ W.bundle.E)) z₀ := fun i => c.continuousAt_vec hc hb continuousAt_const
  refine continuousAt_of_family_apply (T := T) (fun v => continuousAt_pi.2 fun i =>
    ((c.continuousAt_iff hc).1 (continuousAt_algebraVec N hk (hv i) v)).2) ?_ ?_
  · intro u v huv
    refine algebraVec_injective hk (hN _ (LinearMap.ext fun w => ?_))
    rw [← c.vec_coord _ hc w, ← (Pi.basisFun ℂ (Fin c.rank)).sum_repr (c.coord _ w)]
    simp only [map_sum, map_smul, Pi.basisFun_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (c.coord_injective hc (congrFun huv i))
  · refine (continuousAt_pi.2 fun i => ((c.continuousAt_iff hc).1 (ha _ (hv i))).2).congr ?_
    filter_upwards [hb ((A.isOpen_dom k).mem_nhds hk)] with z hz
    funext i
    show _ = c.coord (b z) (N.smul (b z) (algebraVec k (b z) (algebraCoord k (b z) (a z))) _)
    rw [algebraVec_algebraCoord hz]

end Smul

end Supplements.AlgebraClasses
