import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LowerCircles
import Canon.Lemmas.LinearAlgebra.MatrixRowQuotient
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.GradingAgreement.Proofs.Intersection
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BDC.Proofs.DiagramHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.BDC.SplittingHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.GradingAgreement.Proofs.SystemChain
import Canon.Manifold3.RationalHomologySphere

/-!
# The determinant of two systems of circles

Two systems of circles on a surface, embedded as the Heegaard surface of a diagram with the same
circles, present the abelianised fundamental group of the manifold by the matrix of their
intersection numbers, up to the signs of rows and columns.  So the manifold is a rational homology
sphere exactly when the determinant of this matrix is not zero.  Neither the embedding nor the
parametrisations need keep an orientation.

See more: Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 2.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.natCard_abelianization_eq_natAbs_det`: the
  order of the group.
* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.finite_abelianization_iff_det_ne_zero`:
  when it is finite.
* `FurtherProofs.DInvariant.FloerTheory.GradingAgreement.isRationalHomologySphere_iff_det_ne_zero`:
  for analytic diagrams. -/

open Set Function Topology Manifold3 HeegaardFloer FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {a b : Fin g → Circle → S} {z : S}

/-- **The matrix of intersection numbers decides the order.**  If the circles of a Heegaard
diagram are the images of two transverse attaching systems of a surface embedded as the Heegaard
surface, the order of the abelianised fundamental group, zero when it is infinite, is the absolute
value of the determinant of the intersection numbers of the two systems. -/
theorem natCard_abelianization_eq_natAbs_det {M : Type*} [TopologicalSpace M] [T2Space M]
    [PathConnectedSpace M] {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    (h : IsHeegaardDiagram g H₁ H₂ α β) {ι : S → M} (hι : IsEmbedding ι)
    (hr : range ι = H₁ ∩ H₂) (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    (hab : IsTransversePair a b) (haα : ∀ i, range (ι ∘ a i) = range (α i))
    (hbβ : ∀ i, range (ι ∘ b i) = range (β i)) (x : M) :
    Nat.card (Abelianization (FundamentalGroup M x)) =
      (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det.natAbs := by
  classical
  let j : S ≃ₜ ↥(H₁ ∩ H₂) := hι.toHomeomorph.trans (Homeomorph.setCongr hr)
  have hj : ∀ y, (j y : M) = ι y := fun _ => rfl
  have hjs : ∀ y, ι (j.symm y) = (y : M) := fun y => by rw [← hj, j.apply_symm_apply]
  have hS : Surface.IsOfType S g 0 0 :=
    h.isHeegaardSplitting.isOfType_inter.of_homeomorph j.symm
  have := hS.compactSpace
  have := hS.t2Space
  obtain ⟨T, d, -, -⟩ := MOV.exists_closedSurface_diffeomorph S hS
  have hdi : Injective (d : S → T.carrier) := d.injective
  let dC : C(S, T.carrier) := ⟨d, d.continuous⟩
  -- the two systems on the model surface
  let fa : Fin g → Circle → T.carrier := fun i => d ∘ a i
  let fb : Fin g → Circle → T.carrier := fun i => d ∘ b i
  have hdis : ∀ {c : Fin g → Circle → S}, IsAttachingFamily c z →
      Pairwise fun i k => Disjoint (range (d ∘ c i)) (range (d ∘ c k)) := fun hc i k hik => by
    simp only [range_comp]
    exact (disjoint_image_iff hdi).2 (hc.2.1 hik)
  have hconn : ∀ {c : Fin g → Circle → S}, IsAttachingFamily c z →
      IsPreconnected (⋃ i, range (d ∘ c i))ᶜ := fun {c} hc => by
    have : (⋃ i, range (d ∘ c i))ᶜ = d '' (circleSet c)ᶜ := by
      rw [image_compl_eq (show Bijective d from d.bijective), circleSet, image_iUnion]
      simp only [range_comp]
    rw [this]
    exact hc.2.2.1.image _ d.continuous.continuousOn
  have hfa : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (fa i) := fun i =>
    Surgery.isSmoothEmbedding_symm_comp d (ha.1 i)
  have hfb : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (fb i) := fun i =>
    Surgery.isSmoothEmbedding_symm_comp d (hb.1 i)
  -- the circles of the diagram on the surface
  let α' : Fin g → C(Circle, ↥(H₁ ∩ H₂)) := fun i =>
    ⟨fun t => ⟨α i t, h.lower_subset i (mem_range_self t)⟩,
      (h.lower_isEmbedding i).continuous.subtype_mk _⟩
  let β' : Fin g → C(Circle, ↥(H₁ ∩ H₂)) := fun i =>
    ⟨fun t => ⟨β i t, h.upper_subset i (mem_range_self t)⟩,
      (h.upper_isEmbedding i).continuous.subtype_mk _⟩
  let jC : C(↥(H₁ ∩ H₂), S) := j.symm
  have hemb : ∀ {γ : C(Circle, ↥(H₁ ∩ H₂))}, IsEmbedding (fun t => (γ t : M)) →
      IsEmbedding (jC.comp γ) := fun {γ} hγ =>
    j.symm.isEmbedding.comp (IsEmbedding.of_comp γ.continuous continuous_subtype_val hγ)
  have hrange : ∀ (γ : C(Circle, ↥(H₁ ∩ H₂))) (c : Circle → S),
      range (ι ∘ c) = range (fun t => (γ t : M)) → range (jC.comp γ) = range c := fun γ c he => by
    refine hι.injective.image_injective ?_
    rw [← range_comp, ← range_comp, he]
    exact congrArg range (funext fun t => hjs (γ t))
  have hra : ∀ i, range (jC.comp (α' i)) = range (a i) := fun i => hrange _ _ (haα i)
  have hrb : ∀ i, range (jC.comp (β' i)) = range (b i) := fun i => hrange _ _ (hbβ i)
  have heb : ∀ i, IsEmbedding (jC.comp (β' i)) := fun i => hemb (h.upper_isEmbedding i)
  have hea : ∀ i, IsEmbedding (jC.comp (α' i)) := fun i => hemb (h.lower_isEmbedding i)
  -- dual maps, a dual system and maps of degree one
  choose u hu using fun i => GenusDetection.exists_isDualMap (ha.1 i)
  obtain ⟨δ, hδ, hdual⟩ := GradingAgreement.exists_dual_system hS ha
  let s : Fin g → ℤ := fun k => algebraicIntersection (a k) (δ k)
  have hs : ∀ k, s k * s k = 1 := fun k => hdual.algebraicIntersection_mul_self
    (fun i => (ha.1 i).isEmbedding.injective) (fun i => (hδ.1 i).isEmbedding.injective) k
  let γ : Fin g → C(Circle, S) := fun k =>
    (⟨δ k, (hδ.1 k).isEmbedding.continuous⟩ : C(Circle, S)).comp
      ⟨fun z => z ^ s k, continuous_zpow _⟩
  have hγ : ∀ i k, Circle.degree ((u i).comp (γ k)) = if i = k then 1 else 0 := fun i k => by
    rw [show (u i).comp (γ k) = ((u i).comp ⟨δ k, (hδ.1 k).isEmbedding.continuous⟩).comp
        ⟨fun z => z ^ s k, continuous_zpow _⟩ from rfl, Circle.degree_comp, Circle.degree_zpow,
      degree_eq_algebraicIntersection (ha.1 i) (hδ.1 k) (hdual.transverse i k) (hu i)]
    split_ifs with hik
    · rw [hik]
      exact hs k
    · rw [algebraicIntersection_of_disjoint (hdual.disjoint i k hik), zero_mul]
  obtain ⟨v, hv⟩ := BDC.exists_dual_circleMaps T.orientation hfa (hdis ha) (hconn ha)
    (fun i => dC.comp (jC.comp (α' i))) (fun i => d.toHomeomorph.isEmbedding.comp (hea i))
    fun i => (range_comp d _).trans ((congrArg (d '' ·) (hra i)).trans (range_comp d (a i)).symm)
  obtain ⟨v', hv'⟩ := BDC.exists_dual_circleMaps T.orientation hfb (hdis hb) (hconn hb)
    (fun i => dC.comp (jC.comp (β' i))) (fun i => d.toHomeomorph.isEmbedding.comp (heb i))
    fun i => (range_comp d _).trans ((congrArg (d '' ·) (hrb i)).trans (range_comp d (b i)).symm)
  choose ε hε using fun l => BDC.exists_units_degree_comp (jC.comp (β' l))
    ⟨b l, (hb.1 l).isEmbedding.continuous⟩ (heb l) (hb.1 l).isEmbedding (hrb l)
  -- the presentation
  let u' : Fin g → C(↥(H₁ ∩ H₂), Circle) := fun i => (u i).comp jC
  have hQ : ∀ i l, Circle.degree ((u' i).comp (β' l)) =
      algebraicIntersection (a i) (b l) * (ε l : ℤ) := fun i l => by
    rw [← degree_eq_algebraicIntersection (ha.1 i) (hb.1 l) (hab i l) (hu i), mul_comm]
    exact hε l (u i)
  obtain ⟨x₀⟩ : Nonempty ↥(H₁ ∩ H₂) := h.isHeegaardSplitting.inter_nonempty.to_subtype
  obtain ⟨E⟩ := BDC.nonempty_abelianization_equiv_quotient h x₀ α' β' (fun _ _ => rfl)
    (fun _ _ => rfl) u' (fun i => ((v i).comp dC).comp jC) (fun i => ((v' i).comp dC).comp jC)
    (fun l => (j : C(S, ↥(H₁ ∩ H₂))).comp (γ l))
    (fun i l => by
      obtain ⟨η, hη⟩ := BDC.exists_units_degree_comp (jC.comp (α' l))
        ⟨a l, (ha.1 l).isEmbedding.continuous⟩ (hea l) (ha.1 l).isEmbedding (hra l)
      exact (hη (u i)).trans
        (mul_eq_zero_of_right _ (degree_eq_zero_of_isAttachingFamily ha (hu i) l)))
    (fun i l => by
      rw [← hγ i l]
      exact congrArg _ (ContinuousMap.ext fun t => congrArg (u i) (j.symm_apply_apply _)))
    hv hv'
  set Q : Matrix (Fin g) (Fin g) ℤ := Matrix.of fun l i => Circle.degree ((u' i).comp (β' l))
  have hdet : Q.det = (∏ l, (ε l : ℤ)) *
      (Matrix.of fun i l => algebraicIntersection (a i) (b l)).det := by
    have : Q = Matrix.diagonal (fun l => (ε l : ℤ)) *
        (Matrix.of fun i l => algebraicIntersection (a i) (b l)).transpose := by
      ext l i
      simp only [Q, Matrix.of_apply, Matrix.diagonal_mul,
        Matrix.transpose_apply, hQ]
      ring
    rw [this, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_transpose]
  let F := (MulEquiv.toAdditive
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (x₀ : M)).abelianizationCongr)
    |>.trans (E.trans (QuotientAddGroup.quotientAddEquivOfEq
      (show _ = (Submodule.span ℤ (range Q)).toAddSubgroup from
        (Submodule.span_int_eq_addSubgroupClosure _).symm)))
  rw [Nat.card_congr (Additive.ofMul.trans F.toEquiv)]
  refine (Matrix.natCard_quotient_span_range Q).trans ?_
  have hunit : (∏ l, (ε l : ℤ)).natAbs = 1 := by
    rw [← Units.coe_prod]
    exact Int.units_natAbs _
  rw [hdet, Int.natAbs_mul, hunit, one_mul]

/-- **The matrix of intersection numbers decides finiteness.**  In the same situation the
abelianised fundamental group is finite exactly when the determinant is not zero. -/
theorem finite_abelianization_iff_det_ne_zero {M : Type*} [TopologicalSpace M] [T2Space M]
    [PathConnectedSpace M] {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    (h : IsHeegaardDiagram g H₁ H₂ α β) {ι : S → M} (hι : IsEmbedding ι)
    (hr : range ι = H₁ ∩ H₂) (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    (hab : IsTransversePair a b) (haα : ∀ i, range (ι ∘ a i) = range (α i))
    (hbβ : ∀ i, range (ι ∘ b i) = range (β i)) (x : M) :
    Finite (Abelianization (FundamentalGroup M x)) ↔
      (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det ≠ 0 := by
  rw [← Int.natAbs_ne_zero, ← natCard_abelianization_eq_natAbs_det h hι hr ha hb hab haα hbβ x,
    Nat.card_ne_zero, and_iff_right (show Nonempty (Abelianization (FundamentalGroup M x)) from ⟨1⟩)]

/-- **Rational homology spheres by the determinant.**  An analytic diagram whose surface is
homeomorphic to a Riemann surface so that two transverse attaching systems go to its circles is a
diagram of a rational homology sphere exactly when the determinant of their intersection numbers
is not zero. -/
theorem isRationalHomologySphere_iff_det_ne_zero {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (hg : g = D.genus + 1 - 1)
    (e : S ≃ₜ D.Surface) (ha : IsAttachingFamily a z) (hb : IsAttachingFamily b z)
    (hab : IsTransversePair a b)
    (hea : ∀ i, range (e ∘ a i) = range (D.lower (Fin.cast hg i)))
    (heb : ∀ i, range (e ∘ b i) = range (D.upper (Fin.cast hg i))) :
    Manifold3.IsRationalHomologySphere (𝓡 3) Y ↔
      (Matrix.of fun i j => algebraicIntersection (a i) (b j)).det ≠ 0 := by
  subst hg
  have h : IsHeegaardDiagram (D.genus + 1 - 1) D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i) :=
    D.isDiagram.isPointed.isHeegaardDiagram
  have : ConnectedSpace Y := h.isHeegaardSplitting.connectedSpace
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨y⟩ : Nonempty Y := ConnectedSpace.toNonempty
  have hi : range (D.inclusion ∘ e) = D.lowerBody ∩ D.upperBody :=
    (e.surjective.range_comp D.inclusion).trans D.isDiagram.complexStructure.range_eq
  have hra : ∀ (c : Fin (D.genus + 1 - 1) → Circle → D.Surface)
      (c' : Fin (D.genus + 1 - 1) → Circle → S), (∀ i, range (e ∘ c' i) = range (c i)) →
      ∀ i, range ((D.inclusion ∘ e) ∘ c' i) = range (D.inclusion ∘ c i) := fun c c' hc i => by
    rw [Function.comp_assoc, range_comp, hc, ← range_comp]
  rw [← finite_abelianization_iff_det_ne_zero h
    (D.isDiagram.complexStructure.isEmbedding.comp e.isEmbedding) hi ha hb hab
    (hra _ _ fun i => hea i) (hra _ _ fun i => heb i) y]
  let H := Hurewicz.hurewiczAddEquiv (B₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv y
  exact ⟨fun hY => haveI := hY.2.2.2.2.2
      Finite.of_equiv _ (H.symm.toEquiv.trans Additive.toMul),
    fun hfin => ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      Finite.of_equiv _ (Additive.ofMul.trans H.toEquiv)⟩⟩

end FurtherProofs.DInvariant.FloerTheory.GradingAgreement

end
