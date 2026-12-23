/-
Windings of a Heegaard surface modulo two.
-/
import Canon.Lemmas.EulerStructure.DifferenceClass.SurfaceClass
import Canon.Lemmas.FloerAnalysis.BDC.SplittingHomology
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.TorsionSurgeries
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Proofs.SurgeryChain

/-!
# Windings modulo two

Let a manifold have no first cohomology modulo two.  Then every winding of a Heegaard surface is,
up to twice a winding, a sum of windings that die in the two handlebodies: a homomorphism to
`ZMod 2` that kills both kinds comes from the fundamental group of the manifold.

## Main results

* `FurtherProofs.FloerNaturality.exists_flip_loopPairing_eq`: functionals on the classes of maps
  to the circle are windings.
* `FurtherProofs.FloerNaturality.exists_span_add_add_eq`: windings on a Heegaard surface.
* `FurtherProofs.FloerNaturality.exists_add_add_eq`: sums of windings that die on one side.
-/

open Set Function Bruschlinsky FloerAnalysis FloerAnalysis.BDC FurtherProofs.RibbonDiagrams
open AlgebraicTopology FloerTheory.AbsoluteGrading FurtherProofs.GradingAgreement
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Let two homomorphisms from `A` onto other groups have no common non-trivial composite to
`ZMod 2`.  Then every element is a sum of elements of the two kernels and of twice an element. -/
private theorem exists_add_add_eq_of_ker {A A₁ A₂ : Type*} [AddCommGroup A] [AddCommGroup A₁]
    [AddCommGroup A₂] {f₁ : A →+ A₁} {f₂ : A →+ A₂} (h₁ : Surjective f₁) (h₂ : Surjective f₂)
    (h : ∀ (ψ₁ : A₁ →+ ZMod 2) (ψ₂ : A₂ →+ ZMod 2), ψ₁.comp f₁ = ψ₂.comp f₂ → ψ₁ = 0) (z : A) :
    ∃ p ∈ f₁.ker, ∃ q ∈ f₂.ker, ∃ r, p + q + (r + r) = z := by
  let K : AddSubgroup A := f₁.ker ⊔ f₂.ker ⊔ (AddMonoidHom.id A + AddMonoidHom.id A).range
  suffices hz : z ∈ K by
    obtain ⟨_, hs, _, ⟨r, rfl⟩, e⟩ := AddSubgroup.mem_sup.1 hz
    obtain ⟨p, hp, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 hs
    exact ⟨p, hp, q, hq, r, e⟩
  let _ : Module (ZMod 2) (A ⧸ K) := AddCommGroup.zmodModule fun x => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective K x
    rw [← map_nsmul, two_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_sup_right ⟨a, rfl⟩)
  rw [← QuotientAddGroup.eq_zero_iff, ← Module.forall_dual_apply_eq_zero_iff (ZMod 2)]
  intro φ
  let ψ : A →+ ZMod 2 := φ.toAddMonoidHom.comp (QuotientAddGroup.mk' K)
  have hψ : ∀ a ∈ K, ψ a = 0 := fun a ha => by
    show φ (QuotientAddGroup.mk' K a) = 0
    rw [QuotientAddGroup.mk'_apply, (QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  let ψ₁ := f₁.liftOfSurjective h₁ ⟨ψ, fun a ha =>
    hψ a (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_left ha))⟩
  let ψ₂ := f₂.liftOfSurjective h₂ ⟨ψ, fun a ha =>
    hψ a (AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right ha))⟩
  have e₁ : ψ₁.comp f₁ = ψ := AddMonoidHom.liftOfRightInverse_comp _ _ _ _
  have e₂ : ψ₂.comp f₂ = ψ := AddMonoidHom.liftOfRightInverse_comp _ _ _ _
  show ψ z = 0
  rw [← e₁, h ψ₁ ψ₂ (e₁.trans e₂.symm)]
  rfl

/-- On a closed surface every functional on the classes of maps to the circle is the winding along
a class of loops. -/
theorem exists_flip_loopPairing_eq {X : Type*} [TopologicalSpace X] {g : ℕ}
    (hX : _root_.Surface.IsOfType X g 0 0) (x : X) (L : H1 X →ₗ[ℤ] ℤ) :
    ∃ z, ((loopPairing x).flip z).toIntLinearMap = L := by
  have := hX.pathConnectedSpace
  have := hX.locallyPathConnectedSpace
  obtain ⟨hfin, -, hrk⟩ := hX.finrank_H1
  obtain ⟨e⟩ := hX.nonempty_addEquiv_abelianization_of_closed x
  choose b hb using fun j => exists_loopPairing_eq_of_rank x e (hrk rfl).ge
    ((Pi.evalAddMonoidHom _ j).comp e.toAddMonoidHom)
  have hz : ∀ (κ : H1 X) (y : Fin (2 * g) → ℤ), loopPairing x κ (e.symm y) =
      ∑ j, y j * loopPairing x κ (e.symm (Pi.single j 1)) := fun κ y => by
    conv_lhs => rw [pi_eq_sum_univ' y]
    simp only [map_sum, map_zsmul, smul_eq_mul]
  refine ⟨e.symm fun j => L (b j), LinearMap.ext fun κ => ?_⟩
  have hκ : ∑ j, loopPairing x κ (e.symm (Pi.single j 1)) • b j = κ := by
    refine sub_eq_zero.1 (eq_zero_of_loopPairing_eq_zero x _ fun z => ?_)
    obtain ⟨y, rfl⟩ := e.symm.surjective z
    rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero, hz κ y]
    simp [map_sum, hb, AddMonoidHom.finsetSum_apply, mul_comm]
  conv_rhs => rw [← hκ]
  refine (hz κ _).trans ?_
  simp [map_sum, mul_comm]

/-- A path-connected space without first cohomology modulo two has no homomorphism from its
fundamental group onto `ZMod 2`. -/
private theorem eq_one_of_subsingleton {M : Type} [TopologicalSpace M] [PathConnectedSpace M]
    (hM : Subsingleton (singularCohomologyB (ZMod 2) M (ZMod 2) 1)) {x : M}
    (f : FundamentalGroup M x →* Multiplicative (ZMod 2)) : f = 1 := by
  have : Subsingleton (Additive (FundamentalGroup M x) →+ ZMod 2) :=
    (singularCohomologyOneEquivHom (ZMod 2) M (ZMod 2) x).symm.toEquiv.subsingleton
  exact MonoidHom.toAdditiveLeft.injective (Subsingleton.elim _ _)

/-- **Windings of a Heegaard surface modulo two.**  If the space has no first cohomology modulo two,
then every functional on the classes of maps from the surface to the circle is, up to twice a
functional, a sum of windings along circles that bound discs on one of the two sides. -/
theorem exists_span_add_add_eq {M : Type} [TopologicalSpace M] [T2Space M] [PathConnectedSpace M]
    (hM : Subsingleton (singularCohomologyB (ZMod 2) M (ZMod 2) 1)) {g : ℕ} {H₁ H₂ : Set M}
    (h : Manifold3.IsHeegaardSplitting g H₁ H₂) {a b : Fin g → C(Circle, ↥(H₁ ∩ H₂))}
    (ha : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H₁ ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = a i u)
    (hb : ∀ i, ∃ F : Metric.closedBall (0 : ℂ) 1 → M, Continuous F ∧ range F ⊆ H₂ ∧
      ∀ (z : Metric.closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u → F z = b i u)
    {v w : Fin g → C(↥(H₁ ∩ H₂), Circle)}
    (hv : ∀ i k, Circle.degree ((v i).comp (a k)) = if i = k then 1 else 0)
    (hw : ∀ i k, Circle.degree ((w i).comp (b k)) = if i = k then 1 else 0)
    (L : H1 ↥(H₁ ∩ H₂) →ₗ[ℤ] ℤ) :
    ∃ L₁ ∈ Submodule.span ℤ (range fun i => degree (a i)),
      ∃ L₂ ∈ Submodule.span ℤ (range fun i => degree (b i)), ∃ N, L₁ + L₂ + (N + N) = L := by
  have hS := h.isOfType_inter
  have := hS.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty ↥(H₁ ∩ H₂) := inferInstance
  obtain ⟨e₁, he₁⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, he₂⟩ := h.exists_homeomorph_snd
  have : PathConnectedSpace ↥(Manifold3.handlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_handlebody g)
  have : PathConnectedSpace ↥H₁ := e₁.symm.surjective.pathConnectedSpace e₁.symm.continuous
  have : PathConnectedSpace ↥H₂ := e₂.symm.surjective.pathConnectedSpace e₂.symm.continuous
  obtain ⟨hf₁, hk₁⟩ := exists_ker_abMap_eq_closure inter_subset_left e₁
    (fun x => (and_iff_right x.2).trans (he₁ x)) hS x a ha v hv
  obtain ⟨hf₂, hk₂⟩ := exists_ker_abMap_eq_closure inter_subset_right e₂
    (fun x => (and_iff_left x.2).trans (he₂ x)) hS x b hb w hw
  obtain ⟨z, rfl⟩ := exists_flip_loopPairing_eq hS x L
  obtain ⟨p, hp, q, hq, r, rfl⟩ := exists_add_add_eq_of_ker hf₁ hf₂ (fun ψ₁ ψ₂ hψ => by
    obtain ⟨F, hF, -⟩ := exists_monoidHom_of_agree h x.2
      ((AddMonoidHom.toMultiplicativeRight ψ₁).comp Abelianization.of)
      ((AddMonoidHom.toMultiplicativeRight ψ₂).comp Abelianization.of) <|
      MonoidHom.ext fun p => by
        have e := DFunLike.congr_fun hψ (Additive.ofMul (Abelianization.of p))
        refine congrArg Multiplicative.ofAdd
          (?_ : ψ₁ (Additive.ofMul (Abelianization.of (FundamentalGroup.map _ _ p))) =
            ψ₂ (Additive.ofMul (Abelianization.of (FundamentalGroup.map _ _ p))))
        rw [← FundamentalGroup.mapOfEq_rfl_apply, ← FundamentalGroup.mapOfEq_rfl_apply]
        exact e
    rw [eq_one_of_subsingleton hM F, MonoidHom.one_comp] at hF
    refine AddMonoidHom.ext fun y => ?_
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
    obtain rfl : y = Additive.ofMul (Abelianization.of p) := congrArg Additive.ofMul hp.symm
    exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hF p).symm) z
  -- the windings along the classes of loops
  let T : Additive (Abelianization (FundamentalGroup ↥(H₁ ∩ H₂) x)) →+ (H1 ↥(H₁ ∩ H₂) →ₗ[ℤ] ℤ) :=
    AddMonoidHom.mk' (fun z => ((loopPairing x).flip z).toIntLinearMap) fun z z' => by
      rw [map_add]
      rfl
  have hT : ∀ c : C(Circle, ↥(H₁ ∩ H₂)), T (loopCls x c) = degree c := fun c =>
    LinearMap.ext fun κ => by
      obtain ⟨u, rfl⟩ := cls_surjective κ
      exact (congrFun (degreeHom_loopCls x (fun _ : Unit => u) c) ()).trans (degree_cls c u).symm
  have hmem : ∀ {c : Fin g → C(Circle, ↥(H₁ ∩ H₂))} {p},
      p ∈ AddSubgroup.closure (range fun i => loopCls x (c i)) →
      T p ∈ Submodule.span ℤ (range fun i => degree (c i)) := fun {c p} hp => by
    refine (AddSubgroup.closure_le
      ((Submodule.span ℤ (range fun i => degree (c i))).toAddSubgroup.comap T)).2 ?_ hp
    rintro _ ⟨i, rfl⟩
    show T (loopCls x (c i)) ∈ Submodule.span ℤ _
    rw [hT]
    exact Submodule.subset_span ⟨i, rfl⟩
  rw [hk₁] at hp
  rw [hk₂] at hq
  exact ⟨T p, hmem hp, T q, hmem hq, T r, by rw [← map_add, ← map_add, ← map_add]; rfl⟩

/-- Circles of a complete system, carried by a homeomorphism, have dual maps to the circle. -/
private theorem exists_dual_circleMaps_comp {S Y : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [TopologicalSpace Y] {g : ℕ} {c : Fin g → Circle → S}
    {z : S} (hc : IsAttachingFamily c z) (hS : _root_.Surface.IsOfType S g 0 0) (j : S ≃ₜ Y) :
    ∃ v : Fin g → C(Y, Circle), ∀ i k, Circle.degree
      ((v i).comp ((j : C(S, Y)).comp (circleMap (hc.1 k)))) = if i = k then 1 else 0 := by
  obtain ⟨δ, hδ, hd⟩ := exists_dual_system hS hc
  obtain ⟨v, hv, -⟩ := hd.exists_dual_classes hc hδ
  choose u hu using fun i => cls_surjective (v i)
  refine ⟨fun i => (u i).comp (j.symm : C(Y, S)), fun i k => ?_⟩
  have e := hv k i
  rw [← hu, degree_cls] at e
  refine (congrArg Circle.degree (ContinuousMap.ext fun t => ?_)).trans
    (e.trans (by simp only [eq_comm]))
  exact congrArg (u i) (j.symm_apply_apply _)

variable {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier]
  (hM : Subsingleton (singularCohomologyB (ZMod 2) M.carrier (ZMod 2) 1)) {D : PointedDiagram}
  (hD : IsBasedDiagramOf M D)
include hM hD

/-- Every winding of the surface of a diagram is, up to twice a winding, a sum of windings along the
circles of the two systems. -/
theorem exists_windingSpan_add_add_eq (L : H1 D.Surface →ₗ[ℤ] ℤ) :
    ∃ L₁ ∈ windingSpan (range (range ∘ D.lower)), ∃ L₂ ∈ windingSpan (range (range ∘ D.upper)),
      ∃ N, L₁ + L₂ + (N + N) = L := by
  obtain ⟨-, hk, H₁, H₂, ι, hC⟩ := hD
  have hg : D.genus = D.d := by have := D.d_add_one; omega
  have hsp : Manifold3.IsHeegaardSplitting D.d H₁ H₂ := hg ▸ hC.isPointed.isHeegaardSplitting
  let j : D.Surface ≃ₜ ↥(H₁ ∩ H₂) := hC.complexStructure.isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hC.complexStructure.range_eq)
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : PathConnectedSpace M.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hS : _root_.Surface.IsOfType D.Surface D.d 0 0 := hsp.isOfType_inter.of_homeomorph j.symm
  let m : Fin D.k := ⟨0, by omega⟩
  have hl := isAttachingFamily_of_isDiagramFamily hk (Isotopy.isDiagramFamily_lower D) m
  have hu := isAttachingFamily_of_isDiagramFamily hk (Isotopy.isDiagramFamily_upper D) m
  obtain ⟨v, hv⟩ := exists_dual_circleMaps_comp hl hS j
  obtain ⟨w, hw⟩ := exists_dual_circleMaps_comp hu hS j
  obtain ⟨L₁, h₁, L₂, h₂, N, hN⟩ := exists_span_add_add_eq hM hsp
    (fun i => (hC.isPointed.lower_bounds (Fin.cast D.genus_add_k_sub_one.symm i)).imp
      fun _ hd => ⟨hd.1.continuous, hd.2.1, hd.2.2.2⟩)
    (fun i => (hC.isPointed.upper_bounds (Fin.cast D.genus_add_k_sub_one.symm i)).imp
      fun _ hd => ⟨hd.1.continuous, hd.2.1, hd.2.2.2⟩) hv hw
    (L.comp (pullback (j : C(D.Surface, ↥(H₁ ∩ H₂)))))
  have hmem : ∀ {c : Fin D.d → Circle → D.Surface} (hc : IsAttachingFamily c (D.w m)) {L'},
      L' ∈ Submodule.span ℤ (range fun i =>
        degree ((j : C(D.Surface, ↥(H₁ ∩ H₂))).comp (circleMap (hc.1 i)))) →
      L'.comp (pullback (j.symm : C(↥(H₁ ∩ H₂), D.Surface))) ∈ windingSpan (range (range ∘ c)) :=
    fun {c} hc {L'} h => by
      refine Submodule.span_le (p := (windingSpan (range (range ∘ c))).comap
        (LinearMap.lcomp ℤ ℤ (pullback (j.symm : C(↥(H₁ ∩ H₂), D.Surface))))).2 ?_ h
      rintro _ ⟨i, rfl⟩
      have e : (degree ((j : C(D.Surface, ↥(H₁ ∩ H₂))).comp (circleMap (hc.1 i)))).comp
          (pullback (j.symm : C(↥(H₁ ∩ H₂), D.Surface))) = degree (circleMap (hc.1 i)) :=
        LinearMap.ext fun κ => (degree_pullback _ _ κ).trans <| congrArg (fun γ => degree γ κ) <|
          ContinuousMap.ext fun t => j.symm_apply_apply _
      show (degree _).comp _ ∈ windingSpan _
      rw [e]
      exact degree_mem_windingSpan (hc.1 i).isEmbedding ⟨i, rfl⟩
  refine ⟨_, hmem hl h₁, _, hmem hu h₂, N.comp (pullback (j.symm : C(_, D.Surface))), ?_⟩
  rw [← LinearMap.add_comp, ← LinearMap.add_comp, ← LinearMap.add_comp, hN]
  exact LinearMap.ext fun κ => congrArg L ((pullbackEquiv j).apply_symm_apply κ)

/-- **Every winding is a sum of windings that die on one side**, up to twice a winding, when the
manifold has no first cohomology modulo two. -/
theorem exists_add_add_eq {F : BasedSurface} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {V X : Body F}
    (hV : V.IsReadBy d D.lower) (hX : X.IsReadBy d D.upper) (L : H1 F →ₗ[ℤ] ℤ) :
    ∃ L₁ ∈ V.windings, ∃ L₂ ∈ X.windings, ∃ N, L₁ + L₂ + (N + N) = L := by
  obtain ⟨L₁, h₁, L₂, h₂, N, hN⟩ := exists_windingSpan_add_add_eq hM hD
    (L.comp (pullback (d.symm.toHomeomorph : C(F, D.Surface))))
  refine ⟨_, hV.mem_windingSpan_iff.1 h₁, _, hX.mem_windingSpan_iff.1 h₂,
    N.comp (pullback (d.toHomeomorph : C(D.Surface, F))), ?_⟩
  rw [← LinearMap.add_comp, ← LinearMap.add_comp, ← LinearMap.add_comp, hN]
  exact LinearMap.ext fun κ => congrArg L ((pullbackEquiv d.toHomeomorph).symm_apply_apply κ)

end FurtherProofs.FloerNaturality

end
