/-
The root monodromy of two classes of fields without zeros.
-/
import Canon.HeegaardFloer.TorsionStructure
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.FurtherProofs.RationalSurgery.Casson.WalkerData
import Canon.Lemmas.FurtherProofs.RationalSurgery.EulerStructure.DifferenceClass.ArcChain
import Canon.Lemmas.FurtherProofs.RationalSurgery.EulerStructure.DifferenceClass.Proofs.Classification
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.FieldRoots
import Canon.Lemmas.Torsion.Bridge

/-!
# The root monodromy of two classes of fields

On a closed three-manifold with a frame two classes of fields without zeros have a monodromy
along each loop, an integer modulo `p`: that of the roots of the difference of the coordinates of
representing fields.  On a rational homology sphere it does not depend on the representatives
and, if first homology has `p` elements, it exists.  It is carried along by diffeomorphisms, with
the frame.

Turaev, *Torsion invariants of Spin^c-structures on 3-manifolds*, section 1.1.

## Main definitions

* `FarFloer.Cosmetic.HasRootMonodromy`: the monodromy of two classes.

## Main results

* `FarFloer.Cosmetic.HasRootMonodromy.eq`, `FarFloer.Cosmetic.exists_hasRootMonodromy`: existence
  and uniqueness.
* `FarFloer.Cosmetic.HasRootMonodromy.of_isCarriedBy`: naturality.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold AlgebraicTopology FurtherProofs.RationalSurgery.AlgebraicTopology
  SingularSimplex FurtherProofs.RationalSurgery.SpinorCocycle FloerAnalysis
  FloerAnalysis.SpinClass

noncomputable section

namespace FurtherProofs.RationalSurgery.FarFloer.Cosmetic

open FurtherProofs.RationalSurgery

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- Going once round the loop multiplies the `p`-th roots of the difference of fields of the two
classes, read in the frame, by `exp (2 π i k / p)`. -/
def HasRootMonodromy (p : ℕ) (s t : Manifold.VectorFieldClass (𝓡 3) Y) {x : Y} (γ : Path x x)
    (k : ZMod p) : Prop :=
  ∃ (u : ∀ q : Y, TangentSpace (𝓡 3) q)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (v : ∀ q : Y, TangentSpace (𝓡 3) q)
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
    Manifold.VectorFieldClass.mk u hu = s ∧ Manifold.VectorFieldClass.mk v hv = t ∧
      IsRootMonodromy p (fieldMap he u hu) (fieldMap he v hv) γ k

/-- Homologous fields have cohomologous cocycles. -/
theorem cochain_fieldMap_sub_mem [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    {u u' : ∀ q : Y, TangentSpace (𝓡 3) q}
    {hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u}
    {hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'}
    (h : Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk u' hu') :
    cochain (fieldMap he u hu) - cochain (fieldMap he u' hu') ∈
      singularCoboundariesB ℤ Y ℤ 2 := by
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o
    (finrank_euclideanSpace_fin (n := 3))
  have hom : SmoothEulerStructure.Homologous (𝓡 3) u u' := Quotient.exact h
  obtain ⟨a, ha⟩ := capChain_sub_mem_of_homologous he hu hu' hom hμ.boundary_eq_zero
  refine hμ.mem_singularCoboundaries_of_capChain_eq_boundary (p := 1) (q := 0) rfl
    (mem_singularCocycles_iff.2 ?_) ⟨a, ?_⟩
  · rw [map_sub, singularCoboundary_cochain_fieldMap, singularCoboundary_cochain_fieldMap,
      sub_self]
  · rw [ha, capChain_sub_left]

variable {he} {p : ℕ} {s t r : Manifold.VectorFieldClass (𝓡 3) Y} {x : Y} {γ : Path x x}
  {k k' : ZMod p}

/-- On a rational homology sphere the integral cocycles vanish on loops. -/
theorem ofPath_eq_zero_of_isRationalHomologySphere {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) {c : singularCochain M ℤ 1}
    (hc : singularCoboundary ℤ M ℤ 1 c = 0) {x : M} (γ : Path x x) : c (ofPath γ) = 0 := by
  let φ : SingularCochain.oneCocycles M ℤ :=
    ⟨c, (singularCocycles_one_eq ℤ M ℤ).le (mem_singularCocycles_iff.2 hc)⟩
  have := hM.finite_abelianization x
  set g := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
  let θ : Additive (Abelianization (FundamentalGroup M x)) →+ ℤ :=
    MonoidHom.toAdditiveLeft (Abelianization.lift
      (AddMonoidHom.toMultiplicativeRight (SingularCochain.loopHom x φ)))
  have h : θ (Additive.ofMul (Abelianization.of g)) = c (ofPath γ) := rfl
  have hfin : addOrderOf (Additive.ofMul (Abelianization.of g)) ≠ 0 :=
    (isOfFinAddOrder_of_finite _).addOrderOf_pos.ne'
  have h0 := congrArg θ (addOrderOf_nsmul_eq_zero (Additive.ofMul (Abelianization.of g)))
  rw [map_nsmul, map_zero, h] at h0
  exact (smul_eq_zero.1 h0).resolve_left hfin

omit [T2Space Y] [CompactSpace Y] in
/-- A class against itself. -/
theorem hasRootMonodromy_self (p : ℕ) (s : Manifold.VectorFieldClass (𝓡 3) Y) (γ : Path x x) :
    HasRootMonodromy he p s s γ 0 :=
  Quotient.inductionOn s fun u => ⟨u.1, u.2, u.1, u.2, rfl, rfl, IsRootMonodromy.self p _ γ⟩

omit [T2Space Y] [CompactSpace Y] in
/-- The pair taken the other way. -/
theorem HasRootMonodromy.symm (h : HasRootMonodromy he p s t γ k) :
    HasRootMonodromy he p t s γ (-k) := by
  obtain ⟨u, hu, v, hv, hs, ht, hk⟩ := h
  exact ⟨v, hv, u, hu, ht, hs, hk.symm⟩

/-- The monodromy may be read on any representatives. -/
theorem HasRootMonodromy.isRootMonodromy [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    (h : HasRootMonodromy he p s t γ k) {u v : ∀ q : Y, TangentSpace (𝓡 3) q}
    {hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u}
    {hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v}
    (hs : Manifold.VectorFieldClass.mk u hu = s) (ht : Manifold.VectorFieldClass.mk v hv = t) :
    IsRootMonodromy p (fieldMap he u hu) (fieldMap he v hv) γ k := by
  obtain ⟨u', hu', v', hv', hs', ht', hk⟩ := h
  exact (hk.congr_left (cochain_fieldMap_sub_mem he o (hs.trans hs'.symm))).congr_right
    (cochain_fieldMap_sub_mem he o (ht.trans ht'.symm))

/-- The monodromy is additive. -/
theorem HasRootMonodromy.add [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    (h : HasRootMonodromy he p s t γ k) (h' : HasRootMonodromy he p t r γ k') :
    HasRootMonodromy he p s r γ (k + k') := by
  obtain ⟨u, hu, v, hv, hs, ht, hk⟩ := h
  obtain ⟨w, hw, hr⟩ : ∃ (w : ∀ q : Y, TangentSpace (𝓡 3) q)
      (hw : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) w),
      Manifold.VectorFieldClass.mk w hw = r := Quotient.inductionOn r fun w => ⟨w.1, w.2, rfl⟩
  exact ⟨u, hu, w, hw, hs, hr, hk.add (h'.isRootMonodromy o ht hr)⟩

/-- **Uniqueness.** -/
theorem HasRootMonodromy.eq (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (o : Manifold.Orientation (𝓡 3) Y) (h : HasRootMonodromy he p s t γ k)
    (h' : HasRootMonodromy he p s t γ k') : k = k' := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  obtain ⟨u, hu, v, hv, hs, ht, hk⟩ := h
  exact hk.eq (fun c hc => ofPath_eq_zero_of_isRationalHomologySphere hY hc γ)
    (h'.isRootMonodromy o hs ht)

/-- **Existence**: if first homology has `p` elements there is one primitive for every loop, and
the monodromies along the loops at a point form a homomorphism. -/
theorem exists_hasRootMonodromy [ConnectedSpace Y] (o : Manifold.Orientation (𝓡 3) Y)
    (hp : p ≠ 0) (hcard : Manifold3.firstHomologyOrder Y = p)
    (s t : Manifold.VectorFieldClass (𝓡 3) Y) (x : Y) :
    ∃ θ : Additive (FundamentalGroup Y x) →+ ZMod p, ∀ γ : Path x x,
      HasRootMonodromy he p s t γ
        (θ (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))) := by
  obtain ⟨u, hu, hs⟩ : ∃ (u : ∀ q : Y, TangentSpace (𝓡 3) q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      Manifold.VectorFieldClass.mk u hu = s := Quotient.inductionOn s fun w => ⟨w.1, w.2, rfl⟩
  obtain ⟨v, hv, ht⟩ : ∃ (v : ∀ q : Y, TangentSpace (𝓡 3) q)
      (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
      Manifold.VectorFieldClass.mk v hv = t := Quotient.inductionOn t fun w => ⟨w.1, w.2, rfl⟩
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o
    (finrank_euclideanSpace_fin (n := 3))
  set G := fieldMap he u hu
  set G' := fieldMap he v hv
  have hα : (p : ℤ) • (cochain G - cochain G') ∈ singularCocyclesB ℤ Y ℤ 2 := by
    refine Submodule.smul_mem _ _ (mem_singularCocycles_iff.2 ?_)
    rw [map_sub, singularCoboundary_cochain_fieldMap, singularCoboundary_cochain_fieldMap,
      sub_self]
  set D := capChain 1 2 3 (cochain G - cochain G') μ
  have hD : singularChainBoundary Y 1 D = 0 :=
    singularChainBoundary_capChain_eq_zero 1 2 3 rfl _ (by
      rw [map_sub, singularCoboundary_cochain_fieldMap, singularCoboundary_cochain_fieldMap,
        sub_self]) μ hμ.boundary_eq_zero
  -- the class of the cap product is killed by the order
  obtain ⟨y, hy⟩ := Torsion.exists_cycle_of_d_eq_zero (singularChainComplexB ℤ Y) 0
    (singularChainTransfer (Homeomorph.refl Y) 1 D) (by
      rw [d_singularChainTransfer, hD, map_zero])
  have hfin : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)) :=
    Nat.finite_of_card_ne_zero (by rw [← Manifold3.firstHomologyOrder, hcard]; exact hp)
  have hy0 : ((singularChainComplexB ℤ Y).homologyπ 1).hom (p • y) = 0 := by
    rw [map_nsmul, ← hcard]
    exact card_nsmul_eq_zero'
  obtain ⟨a, ha⟩ := (Torsion.homologyπ_eq_zero_iff _ 1 _).1 hy0
  have hbd : ∃ b, singularChainBoundary Y 2 b =
      capChain 1 2 3 ((p : ℤ) • (cochain G - cochain G')) μ := by
    refine (singularChainTransfer_mem_range_iff (Homeomorph.refl Y) 1 _).1 ⟨a, ?_⟩
    rw [ha, map_nsmul, hy, capChain_zsmul_left, map_zsmul, natCast_zsmul]
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1
    (hμ.mem_singularCoboundaries_of_capChain_eq_boundary (p := 1) (q := 0) rfl hα hbd)
  obtain ⟨θ, hθ⟩ := exists_addMonoidHom_of_coboundary hη x
  exact ⟨θ, fun γ => ⟨u, hu, v, hv, hs, ht, η, hη, (hθ γ).symm⟩⟩

variable {Y' : Type} [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']

omit [T2Space Y] [CompactSpace Y] [T2Space Y'] [CompactSpace Y'] in
/-- The coordinates of a carried vector in the carried frame. -/
theorem frameCoord_pushFrame (Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y') (q : Y) (u : TangentSpace (𝓡 3) q) :
    frameCoord (isLocalFrameOn_pushFrame Φ he) (Φ q) (mfderiv (𝓡 3) (𝓡 3) Φ q u) =
      frameCoord he q u := by
  conv_lhs => rw [← frameVector_frameCoord he q u]
  have h : mfderiv (𝓡 3) (𝓡 3) Φ q (frameVector e q (frameCoord he q u)) =
      frameVector (pushFrame Φ e) (Φ q) (frameCoord he q u) := by
    simp only [frameVector, map_sum, map_smul, pushFrame_apply]
  rw [h, frameCoord_frameVector]

omit [T2Space Y] [CompactSpace Y] in
/-- **Naturality**: a diffeomorphism carries the monodromy along with the classes, the frame and
the loop. -/
theorem HasRootMonodromy.of_isCarriedBy [ConnectedSpace Y']
    (o : Manifold.Orientation (𝓡 3) Y') (Φ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y')
    {s' t' : Manifold.VectorFieldClass (𝓡 3) Y'} (hs : IsCarriedBy Φ s s')
    (ht : IsCarriedBy Φ t t') {γ : Path x x}
    (h : HasRootMonodromy (isLocalFrameOn_pushFrame Φ he) p s' t'
      (γ.map Φ.continuous) k) : HasRootMonodromy he p s t γ k := by
  obtain ⟨u, hu, u', hu', hsu, hsu', huu'⟩ := hs
  obtain ⟨v, hv, v', hv', htv, htv', hvv'⟩ := ht
  refine ⟨u, hu, v, hv, hsu, htv, ?_⟩
  have hk := IsRootMonodromy.pullback ⟨Φ, Φ.continuous⟩ (γ := γ)
    (h.isRootMonodromy o hsu' htv')
  have hcomp : ∀ {w : ∀ q : Y, TangentSpace (𝓡 3) q}
      {hw : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) w}
      {w' : ∀ q : Y', TangentSpace (𝓡 3) q}
      {hw' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) w'},
      (∀ q, w' (Φ q) = mfderiv (𝓡 3) (𝓡 3) Φ q (w q)) →
      (fieldMap (isLocalFrameOn_pushFrame Φ he) w' hw').comp ⟨Φ, Φ.continuous⟩ =
        fieldMap he w hw := fun hww => ContinuousMap.ext fun q => by
    refine Eq.trans ?_ (frameCoord_pushFrame (he := he) Φ q _)
    exact congrArg (frameCoord (isLocalFrameOn_pushFrame Φ he) (Φ q)) (hww q)
  rwa [hcomp huu', hcomp hvv'] at hk

end FurtherProofs.RationalSurgery.FarFloer.Cosmetic

end
