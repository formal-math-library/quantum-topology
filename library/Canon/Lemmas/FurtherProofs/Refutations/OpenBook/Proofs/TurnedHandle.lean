/-
The triple of a turned two-handle from a homology sphere is a handle triple.
-/
import Canon.FloerAnalysis.TurnedTwoHandle
import Canon.Lemmas.Manifold3.HandleslideDegree
import Canon.Lemmas.FurtherProofs.GraphManifold.LSpaceInvariance
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TripleRelations

/-!
# The triple of a turned two-handle

In a triple of surgery on one component the circles that are small translates of their partners are
homologous to them up to sign, and the first family makes with the meridians a diagram of the
manifold of the knot.  If this is an integral homology sphere, the triple is a handle triple.

## Main results

* `FurtherProofs.OpenBook.areParallelExcept_of_hasSubordinatePosition`: parallel circles.
* `FurtherProofs.OpenBook.isUnit_det_of_isHeegaardDiagram`: the intersection matrix.
* `FurtherProofs.OpenBook.isHandleTriple_turned`: the handle triple.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Bruschlinsky HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis

noncomputable section

namespace FurtherProofs.OpenBook

section Parallel

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {d : ℕ} {b c : Fin d → Circle → S} {z : S}

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Two embedded circles with one image have the same functional up to sign. -/
theorem degree_eq_or_eq_neg {γ γ' : C(Circle, S)} (h : Topology.IsEmbedding γ)
    (h' : Topology.IsEmbedding γ') (hr : range γ = range γ') :
    degree γ = degree γ' ∨ degree γ = -degree γ' := by
  obtain ⟨ρ, hρ⟩ := exists_circle_reparametrisation h h' hr
  have hu (u : C(S, Circle)) : Circle.degree (u.comp γ) =
      Circle.degree (u.comp γ') * Circle.degree (ρ : C(Circle, Circle)) := by
    rw [← Circle.degree_comp]
    exact congrArg _ (ContinuousMap.ext fun z => congrArg u (hρ z).symm)
  rcases Circle.degree_homeomorph ρ with h1 | h1
  · refine Or.inl (LinearMap.ext fun a => ?_)
    obtain ⟨u, rfl⟩ := cls_surjective a
    rw [degree_cls, degree_cls, hu, h1, mul_one]
  · refine Or.inr (LinearMap.ext fun a => ?_)
    obtain ⟨u, rfl⟩ := cls_surjective a
    rw [LinearMap.neg_apply, degree_cls, degree_cls, hu, h1, mul_neg_one]

/-- **Circles in subordinate position are parallel** except for the pair that meets once. -/
theorem areParallelExcept_of_hasSubordinatePosition (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (h : HasSubordinatePosition c b z 1) {k₀ i₀ : Fin d}
    (h1 : (range (c k₀) ∩ range (b i₀)).ncard = 1) :
    AreParallelExcept (windings b hb.continuous) (windings c hc.continuous) i₀ := by
  obtain ⟨σ, L, hL, hdis, -, htwo⟩ := h
  have hi₀ : i₀ = σ k₀ := by
    by_contra hne
    rw [(hdis k₀ i₀ hne).inter_eq, ncard_empty] at h1
    exact zero_ne_one h1
  have hk₀ : k₀ ∈ L := by
    by_contra hk
    rw [hi₀, (htwo k₀ hk).1] at h1
    omega
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hL
  obtain rfl := Finset.mem_singleton.1 hk₀
  refine ⟨σ.symm, fun i hi => ?_⟩
  have hne : σ.symm i ∉ ({k₀} : Finset (Fin d)) := fun h => hi (by
    rw [hi₀, ← Finset.mem_singleton.1 h, σ.apply_symm_apply])
  obtain ⟨-, F, hF, h0, hinj, hr, -⟩ := htwo _ hne
  rw [σ.apply_symm_apply] at hr
  let γ : C(Circle, S) := ⟨fun u => F (1, u), by fun_prop⟩
  have hγ : windings c hc.continuous (σ.symm i) = degree γ := by
    refine LinearMap.ext fun a => ?_
    obtain ⟨u, rfl⟩ := cls_surjective a
    rw [windings, degree_cls, degree_cls]
    exact Circle.degree_eq_of_homotopic ⟨{
      toFun := fun p => u (F p)
      map_zero_left := fun v => congrArg u (h0 v)
      map_one_left := fun v => rfl }⟩
  rw [hγ]
  exact degree_eq_or_eq_neg ((hb.continuous i).isClosedEmbedding (hb.injective i)).isEmbedding
    (γ.continuous.isClosedEmbedding hinj).isEmbedding hr.symm

end Parallel

section Matrix

/-- Families of disjoint sets, none of them empty, with the same members agree after a
renumbering. -/
theorem exists_equiv_of_range_eq {T : Type*} {n m : ℕ} {f : Fin n → Set T} {g : Fin m → Set T}
    (hf : Pairwise (Function.onFun Disjoint f)) (hg : Pairwise (Function.onFun Disjoint g))
    (hf0 : ∀ i, (f i).Nonempty) (hg0 : ∀ i, (g i).Nonempty) (h : range f = range g) :
    ∃ σ : Fin m ≃ Fin n, ∀ i, f (σ i) = g i := by
  have hinj {k : ℕ} {e : Fin k → Set T} (he : Pairwise (Function.onFun Disjoint e))
      (he0 : ∀ i, (e i).Nonempty) : Injective e := fun i j hij => by
    by_contra hne
    obtain ⟨x, hx⟩ := he0 i
    exact disjoint_left.1 (he hne) hx (hij ▸ hx)
  refine ⟨(Equiv.ofInjective g (hinj hg hg0)).trans ((Equiv.setCongr h.symm).trans
    (Equiv.ofInjective f (hinj hf hf0)).symm), fun i => ?_⟩
  exact Equiv.apply_ofInjective_symm (hinj hf hf0) _

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {n m : ℕ} {a c : Fin n → Circle → S} {z : S}

/-- A renumbered attaching system is one. -/
theorem isAttachingFamily_comp_equiv (ha : IsAttachingFamily a z) (σ : Fin m ≃ Fin n) :
    IsAttachingFamily (fun i => a (σ i)) z := by
  have h : circleSet (fun i => a (σ i)) = circleSet a := σ.iSup_comp (g := fun i => range (a i))
  exact ⟨fun i => ha.1 _, fun i j hij => ha.2.1 (σ.injective.ne hij), h ▸ ha.2.2.1, h ▸ ha.2.2.2⟩

/-- **The intersection matrix of a diagram of a homology sphere is unimodular**, when the circles of
the diagram are the images of those of two systems in any order. -/
theorem isUnit_det_of_isHeegaardDiagram (ha : IsAttachingFamily a z) (hc : IsAttachingFamily c z)
    (hac : IsTransversePair a c) {M : Type*} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
    {H₁ H₂ : Set M} {α β : Fin m → Circle → M} (h : IsHeegaardDiagram m H₁ H₂ α β) {ι : S → M}
    (hι : Topology.IsEmbedding ι) (hr : range ι = H₁ ∩ H₂)
    (hα : (range fun i => range (ι ∘ a i)) = range (range ∘ α))
    (hβ : (range fun i => range (ι ∘ c i)) = range (range ∘ β))
    (hM : firstHomologyOrder M = 1) :
    IsUnit (Matrix.of fun i j => algebraicIntersection (a i) (c j)).det := by
  have hdis {e : Fin n → Circle → S} (he : IsAttachingFamily e z) :
      Pairwise (Function.onFun Disjoint fun i => range (ι ∘ e i)) := fun i j hij => by
    simp only [Function.onFun, range_comp]
    exact (he.2.1 hij).image (injOn_of_injective hι.injective) (subset_univ _) (subset_univ _)
  obtain ⟨σ, hσ⟩ := exists_equiv_of_range_eq (hdis ha) h.lower_disjoint
    (fun i => range_nonempty _) (fun i => range_nonempty _) hα
  obtain ⟨τ, hτ⟩ := exists_equiv_of_range_eq (hdis hc) h.upper_disjoint
    (fun i => range_nonempty _) (fun i => range_nonempty _) hβ
  obtain ⟨x⟩ : Nonempty M := inferInstance
  have key := FloerTheory.GradingAgreement.natCard_abelianization_eq_natAbs_det h hι hr
    (isAttachingFamily_comp_equiv ha σ) (isAttachingFamily_comp_equiv hc τ)
    (fun i j s t h => hac _ _ s t h) hσ hτ x
  rw [← GraphManifold.firstHomologyOrder_eq_card, hM] at key
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_submatrix_equiv σ τ,
    Matrix.isUnit_iff_isUnit_det, Int.isUnit_iff_natAbs_eq]
  exact key.symm

end Matrix

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {W : BasedCobordism X X₀}
  {T : Knot.Tube K} {c : X.carrier × unitInterval → W.bordism.carrier} {h : W.IsTwoHandle T c}
  {D₀ : AnalyticDiagram (-X₀.orientation)} {J₀ : D₀.StructurePath}
  {D : AnalyticDiagram (-X.orientation)} {J : D.StructurePath}

/-- In the triple of a turned two-handle one meridian meets its framing once. -/
theorem exists_ncard_eq_one (σ : TurnedTwoHandleTriple h D₀ J₀ D J) :
    ∃ k₀ i₀, (range (σ.third k₀) ∩ range (D₀.upper i₀)).ncard = 1 := by
  obtain ⟨-, -, -, ⟨-, τ, L, hL, -, hone, -⟩, -⟩ := σ.surfaceEquiv.2
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.1 hL
  exact ⟨k, τ k, hone k (Finset.mem_singleton_self k)⟩

/-- **The triple of a turned two-handle on a homology sphere** is a handle triple. -/
theorem isHandleTriple_turned (σ : TurnedTwoHandleTriple h D₀ J₀ D J)
    (hX : firstHomologyOrder X.carrier = 1) {k₀ i₀ : Fin (D₀.genus + 1 - 1)}
    (h1 : (range (σ.third k₀) ∩ range (D₀.upper i₀)).ncard = 1) :
    IsHandleTriple D₀.lower D₀.upper σ.third D₀.basepoint i₀ := by
  obtain ⟨⟨hl, hu, -⟩, -, -, ⟨⟨hS, ha, hc, hb, hac, hab, hcb, h0⟩, hpos⟩, -⟩ := σ.surfaceEquiv.2
  have hD := D.isDiagram.isPointed
  have hC := D.isDiagram.complexStructure
  have : ConnectedSpace X.carrier := hD.isHeegaardSplitting.connectedSpace
  have : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) X.carrier
  have : PathConnectedSpace X.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have himage {n m : ℕ} {f : Fin n → Circle → D₀.Surface} {g : Fin m → Circle → D.Surface}
      (h : (range fun i => range (σ.surfaceEquiv.1 ∘ f i)) = range (range ∘ g)) :
      (range fun i => range ((D.inclusion ∘ σ.surfaceEquiv.1) ∘ f i)) =
        range (range ∘ fun i => D.inclusion ∘ g i) := by
    have e₁ : (fun i => range ((D.inclusion ∘ σ.surfaceEquiv.1) ∘ f i)) =
        image D.inclusion ∘ fun i => range (σ.surfaceEquiv.1 ∘ f i) :=
      funext fun i => range_comp D.inclusion (σ.surfaceEquiv.1 ∘ f i)
    have e₂ : (range ∘ fun i => D.inclusion ∘ g i) = image D.inclusion ∘ range ∘ g :=
      funext fun i => range_comp D.inclusion (g i)
    rw [e₁, e₂, range_comp (image _), range_comp (image _), h]
  refine isHandleTriple_of_isUnit_det ⟨hS, ha, hb, hc, hab, hac,
    FloerTheory.GradingAgreement.isTransversePair_comm hcb, by rw [← h0, inter_right_comm]⟩ ?_
    (areParallelExcept_of_hasSubordinatePosition hb.isCurveFamily hc.isCurveFamily hpos h1)
  exact isUnit_det_of_isHeegaardDiagram ha hc hac hD.isHeegaardDiagram
    (hC.isEmbedding.comp σ.surfaceEquiv.1.isEmbedding)
    (by rw [range_comp, σ.surfaceEquiv.1.surjective.range_eq, image_univ, hC.range_eq]) (himage hl)
    (himage hu) hX

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
