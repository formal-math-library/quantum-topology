import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.ExchangeValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.OnceSwap
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Sphere

/-!
# One generator in genus one

With one basepoint, one circle of each kind and one generator, the circles cross once, so a
diffeomorphism exchanges them and fixes the basepoint.  A degree that the moves keep is carried by
it and changes its sign with the systems, so it vanishes at the generator.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_diagramExchange`: the exchange.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.hasSingleGeneratorValue`: the value.
-/

open scoped Manifold ContDiff

open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

/-- **The exchange** of the two circles of a diagram of genus one with one generator. -/
theorem exists_diagramExchange (E : PointedDiagram) (hk : E.k = 1) (hd : E.d = 1)
    [Subsingleton E.Generator] (x : E.Generator) :
    ∃ e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface,
      E.IsPointedDiffeomorphism (Duality.dual E) e := by
  have : Subsingleton (Fin E.d) := by rw [hd]; infer_instance
  set i : Fin E.d := ⟨0, E.d_pos⟩ with hi
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  have hpq : p i = q i := by
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpx.trans hqx.symm)
    have := congrFun hσ i
    simp only [comp_apply, Subsingleton.elim (σ i) i] at this
    exact this.symm
  have hcross : range (E.lower i) ∩ range (E.upper i) = {p i} := by
    refine Subset.antisymm (fun r hr => ?_) (singleton_subset_iff.2 ⟨hp i, hpq ▸ hq i⟩)
    let y : E.Generator := ⟨SymmetricProductSpace.mk fun _ => r,
      ⟨_, fun k => by rw [Subsingleton.elim k i]; exact hr.1, rfl⟩,
      ⟨_, fun k => by rw [Subsingleton.elim k i]; exact hr.2, rfl⟩⟩
    obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff p fun _ => r).1
      (hpx.trans (congrArg Subtype.val (Subsingleton.elim x y)))
    have := congrFun hσ i
    simp only [comp_apply, Subsingleton.elim (σ i) i] at this
    exact mem_singleton_iff.2 this
  have : CompactSpace E.Surface := E.isOfType.compactSpace
  have : ConnectedSpace E.Surface := E.isOfType.connectedSpace
  have hlw : Disjoint (range (E.lower i)) (range E.w) := disjoint_right.2 fun _ ⟨m, hm⟩ h =>
    E.w_notMem m (Or.inl (mem_iUnion.2 ⟨i, hm ▸ h⟩))
  have huw : Disjoint (range (E.upper i)) (range E.w) := disjoint_right.2 fun _ ⟨m, hm⟩ h =>
    E.w_notMem m (Or.inr (mem_iUnion.2 ⟨i, hm ▸ h⟩))
  obtain ⟨e, hdet, hW, -, hbc, hcb⟩ := exists_onceSwap (E.lower_isSmoothEmbedding i)
    (E.upper_isSmoothEmbedding i) hcross (fun u v h => E.transverse i i u v h)
    (finite_range E.w).isClosed ⟨_, mem_range_self ⟨0, by omega⟩⟩ hlw huw
  refine ⟨e, fun y _ => hdet y, ?_, ?_, (image_congr fun y hy => hW y hy).trans (image_id' _)⟩
  · refine congrArg range (funext fun k => ?_)
    show range (⇑e ∘ E.lower k) = range (E.upper k)
    rw [Subsingleton.elim k i, range_comp, hbc]
  · refine congrArg range (funext fun k => ?_)
    show range (⇑e ∘ E.upper k) = range (E.lower k)
    rw [Subsingleton.elim k i, range_comp, hcb]

/-- **The value at one generator in genus one.** -/
theorem hasSingleGeneratorValue {δ : PointedDegree} (hδ : IsMoveDegree δ) :
    HasSingleGeneratorValue δ := by
  intro E hk hd hsub x ht
  obtain ⟨e, he⟩ := exists_diagramExchange E hk hd x
  obtain ⟨g, hg⟩ := exists_equiv_of_isImageSet (S := univ) (S' := univ) he
    fun _ _ _ _ _ _ => iff_of_true trivial trivial
  obtain ⟨h, q, hq, hgq⟩ := hg ⟨x, trivial⟩
  have hx : Duality.dualGenerator E (g ⟨x, trivial⟩).1 = x := Subsingleton.elim _ _
  have hq' : x.1 = SymmetricProductSpace.mk fun i => e (q i) :=
    (congrArg Subtype.val hx).symm.trans hgq
  have := two_mul_eq_of_exchange (δ := δ) (fun a b m => hδ.classes E hk a b m)
    (fun f hf a b r => hδ.diffeomorphism E (Duality.dual E) f hk hf rfl a b r)
    (fun a => hδ.dual E hk a) he hq hq' ht (E.hasDegreeDifference_self x)
  push_cast at this
  linarith

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
