/-
Renumbering the balls of a labelled filling.
-/
import Canon.Lasagna.SkeinModule
import Canon.Lemmas.Lasagna.Transport.SkeinModule

/-!
# Renumbering the balls of a labelled filling

Renumbering the balls of a labelled filling in the same order keeps its class.

## Main results

* `Lasagna.SkeinModule.mk_eq_mk_ofFilling`, `Lasagna.SkeinModule.mk_ofFilling`: renumbering.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Metric Function Bundle

noncomputable section

namespace Lasagna

universe u

section renumber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W} {bd : OrientedFramedLink I W}
  {R : Type} [CommRing R] {N : ℕ} {A : Theory.{0} R N}

/-- A filling with its balls indexed by another type, the links given up to equality. -/
theorem Filling.exists_reindex {ι ι' : Type} [Finite ι] [Finite ι'] {L : ι → SphereLink}
    {L' : ι' → SphereLink} (F : Filling o bd L) (e : ι' ≃ ι) (h : ∀ i, L' i = L (e i)) :
    ∃ F' : Filling o bd L', (∀ i, F'.ball i = F.ball (e i)) ∧ F'.surface = F.surface := by
  obtain rfl : L' = fun i => L (e i) := funext h
  exact ⟨F.reindex e, fun _ => rfl, rfl⟩

/-- The identity of the sphere transports a label to itself. -/
theorem Theory.of_eq_of_transport_refl {k k' : SphereLink} (hk : k' = k) {p p' : ℤ × ℤ}
    (hp : p' = p) {x : A.space k p} {x' : A.space k' p'} (hx : HEq x' x)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3)
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞))
    (hm : k.IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) k') :
    DirectSum.of (fun q => A.space k' q) p' x' =
      DirectSum.of (fun q => A.space k' q) p
        (A.transport (Diffeomorph.refl (𝓡 3) _ ∞) hg k k' hm p x) := by
  subst hk
  subst hp
  rw [A.transport_refl', eq_of_heq hx]

namespace SkeinModule

/-- Renumbering the balls of a labelled filling in the same order keeps its class. -/
theorem mk_eq_mk_ofFilling {ι : Type} [Fintype ι] [LinearOrder ι] {L : ι → SphereLink}
    (F : LabelledFilling A o bd) (G : Filling o bd L) (e : Fin F.numBalls ≃ ι) (he : StrictMono e)
    (hL : ∀ i, L (e i) = F.link i)
    (hball : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (G.ball (e i)).toFun p = (F.filling.ball i).toFun p)
    (hS : G.surface = F.filling.surface) (d : ι → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i))
    (hd : ∀ i, d (e i) = F.labelDegree i) (hv : ∀ i, HEq (v (e i)) (F.label i)) :
    mk F = mk (LabelledFilling.ofFilling G d v) := by
  refine (Submodule.Quotient.eq _).2 (Submodule.subset_span (Or.inl (Or.inr ?_)))
  let q : ι ≃ Fin (Fintype.card ι) := (monoEquivOfFin ι rfl).toEquiv.symm
  have key : ∀ (x : ι), q.symm (q x) = x := q.symm_apply_apply
  refine ⟨F, LabelledFilling.ofFilling G d v, fun _ => Diffeomorph.refl I W ∞, e.trans q,
    fun _ => Diffeomorph.refl _ _ ∞, contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    ⟨?_, ?_, ?_, fun i => ?_, fun i p => ?_,
      fun _ => Manifold.Orientation.preserves_diffeomorph_refl _, fun i => ?_⟩, fun i => ?_,
    by rw [koszulSign_of_strictMono ((monoEquivOfFin ι rfl).symm.strictMono.comp he),
      Units.val_one, one_smul]⟩
  · simpa [LabelledFilling.ofFilling, Filling.reindex] using (congrArg Surface.carrier hS).symm
  · simpa [LabelledFilling.ofFilling, Filling.reindex, tangentMap_id, Prod.map,
      Diffeomorph.coe_refl] using (congrArg Surface.frames hS).symm
  · simpa [LabelledFilling.ofFilling, Filling.reindex, tangentMap_id, Diffeomorph.coe_refl] using
      (congrArg Surface.normal hS).symm
  · simp only [Diffeomorph.coe_refl, image_id]
    change _ = (G.ball (q.symm (q (e i)))).image
    rw [key]
    exact image_congr fun p hp => (hball i p hp).symm
  · change (F.filling.ball i).toFun p = (G.ball (q.symm (q (e i)))).toFun p
    rw [key]
    exact (hball i p (sphere_subset_closedBall p.2)).symm
  · change (F.link i).IsMappedTo _ (L (q.symm (q (e i))))
    rw [key, hL]
    simp [OrientedFramedLink.IsMappedTo, Diffeomorph.coe_refl, tangentMap_id]
  · refine Theory.of_eq_of_transport_refl ?_ ?_ ?_ _ _
    · change L (q.symm (q (e i))) = _
      rw [key, hL]
    · change d (q.symm (q (e i))) = _
      rw [key, hd]
    · change HEq (v (q.symm (q (e i)))) _
      rw [key]
      exact hv i

/-- A filling with numbered balls is its own labelled filling. -/
theorem mk_ofFilling {n : ℕ} {L : Fin n → SphereLink} (F : Filling o bd L) (d : Fin n → ℤ × ℤ)
    (v : ∀ i, A.space (L i) (d i)) :
    (mk (LabelledFilling.ofFilling F d v) : SkeinModule A o bd) = mk ⟨n, L, F, d, v⟩ :=
  (mk_eq_mk_ofFilling ⟨n, L, F, d, v⟩ F (Equiv.refl _) strictMono_id (fun _ => rfl) (fun _ _ _ => rfl) rfl d v
    (fun _ => rfl) fun _ => HEq.rfl).symm

end SkeinModule

end renumber

end Lasagna

end
