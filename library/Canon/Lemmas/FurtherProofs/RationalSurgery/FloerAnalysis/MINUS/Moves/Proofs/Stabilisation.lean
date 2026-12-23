/-
Stabilised doubly pointed diagrams have equivalent minus complexes, given one model.
-/
import Canon.Lemmas.FloerAnalysis.Stab.MovePoint
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.ModelPointed
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Valid
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.Crossing
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Stab.Proofs.RegionInduction

/-!
# Stabilisation and the minus complex

Let one model at some point in the region of the basepoint of each valid diagram have an
equivalent minus complex.  Stabilisations at two points of one region are diffeomorphic, and the
point of the connected sum crosses an upper circle by two handleslides through a valid diagram.
So every stabilisation of a valid diagram has an equivalent minus complex.

## Main definitions

* `FloerAnalysis.MinusMoves.HasMinusModelInvariance`: what is used about the models.
* `FloerAnalysis.MinusMoves.IsMinusInvariantAt`: invariance under stabilisations at a point.

## Main results

* `FloerAnalysis.MinusMoves.areEquivalentForGoodPaths_of_isStabilisation`: the invariance.
-/

open Set Filter Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery
open PointedDiagram Stab

variable (Good : ∀ P : DoublyPointed, AnalyticData P.D → P.Path → Prop)

/-- Every valid diagram has a model at some point in the region of its basepoint, away from both
marked points, with an equivalent minus complex for good paths. -/
def HasMinusModelInvariance : Prop :=
  ∀ P : DoublyPointed, P.IsValid →
    ∃ (c : BoundaryCoordinates P.D.Surface 1) (hc : (c.coord 0).target = Metric.ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w)),
      P.z ∉ (c.coord 0).source ∧
      c.point 0 ∈
        connectedComponentIn (⋃ j, range (P.D.lower j) ∪ range (P.D.upper j))ᶜ (P.D.w P.m) ∧
      P.AreEquivalentForGoodPaths Good (modelPointed P c hc hdis)

/-- Every stabilisation of `P` at `p` has a minus complex equivalent to that of `P` for good
paths. -/
def IsMinusInvariantAt (P : DoublyPointed) (p : P.D.Surface) : Prop :=
  ∀ Q : DoublyPointed, IsStabilisationAt P.D {P.z} Q.D {Q.z} p →
    P.AreEquivalentForGoodPaths Good Q

variable {Good}

/-- The diagram that a move from a valid doubly pointed diagram leads to is a valid doubly pointed
one. -/
theorem exists_valid_of_isMove {P : DoublyPointed} (hP : P.IsValid) {E : PointedDiagram}
    {s : Set E.Surface} (h : PointedDiagram.IsMove P.D {P.z} E s) :
    ∃ (m : Fin E.k) (hk : E.k = 1) (q : E.Surface),
      s = {q} ∧ DoublyPointed.IsValid ⟨E, m, hk, q⟩ := by
  obtain ⟨⟨E', m, hk, q⟩, hQ⟩ := P.exists_of_isMove h
  obtain ⟨rfl, hs⟩ := Sigma.mk.inj_iff.1 hQ
  obtain rfl := eq_of_heq hs
  exact ⟨m, hk, q, rfl, hP.of_isMove h⟩

/-- A stabilisation at a point of a valid diagram is valid. -/
theorem isValid_of_isStabilisationAt {P Q : DoublyPointed} (hP : P.IsValid) {p : P.D.Surface}
    (h : IsStabilisationAt P.D {P.z} Q.D {Q.z} p) : Q.IsValid :=
  hP.of_isMove (Or.inr (Or.inr (Or.inr (Or.inl ((isStabilisation_iff _ _ _ _).2 ⟨p, h⟩)))))

section Regions

variable
  (hgen : ∀ P : DoublyPointed, P.IsValid → ∀ A : AnalyticData P.D,
    A.HoldsForGenericPath (Good P A))
  (hgr : ∀ P : DoublyPointed, P.IsValid → ∃ M L, P.IsRelativeGrading M L)
  (hdiffeo : ∀ P Q : DoublyPointed, P.IsValid → Q.IsValid →
    P.D.AreDiffeomorphic {P.z} Q.D {Q.z} → P.AreEquivalentForGoodPaths Good Q)

include hgen hgr

/-- Equivalences compose through a valid diagram. -/
theorem trans_of_isValid {P Q R : DoublyPointed} (hQ : Q.IsValid)
    (h : P.AreEquivalentForGoodPaths Good Q) (h' : Q.AreEquivalentForGoodPaths Good R) :
    P.AreEquivalentForGoodPaths Good R := by
  obtain ⟨B⟩ := Diag.nonempty_analyticData Q.D
  obtain ⟨J, hJ, -⟩ := B.toNearlySymmetricData.exists_of_holdsForGenericPath
    (hgen Q hQ B) (hgen Q hQ B)
  exact h.trans h' ⟨B, J, hJ⟩ (hgr Q hQ)

include hdiffeo

/-- **One stabilisation settles a region.** -/
theorem isMinusInvariantAt_of_stabilisation {P Q : DoublyPointed} (hP : P.IsValid)
    {p q : P.D.Surface} (hQ : IsStabilisationAt P.D {P.z} Q.D {Q.z} p)
    (he : P.AreEquivalentForGoodPaths Good Q)
    (hq : q ∈ connectedComponentIn (avoided P.D {P.z})ᶜ p) : IsMinusInvariantAt Good P q := by
  intro R hR
  simp only [avoided, Finset.coe_singleton] at hq
  have hvQ := isValid_of_isStabilisationAt hP hQ
  exact trans_of_isValid hgen hgr hvQ he (hdiffeo Q R hvQ (isValid_of_isStabilisationAt hP hR)
    (hQ.areDiffeomorphic_of_mem isClosed_singleton hR hq))

/-- Invariance is the same at all points of a region. -/
theorem isMinusInvariantAt_of_mem {P : DoublyPointed} (hP : P.IsValid) {p q : P.D.Surface}
    (hp : IsMinusInvariantAt Good P p)
    (hq : q ∈ connectedComponentIn (avoided P.D {P.z})ᶜ p) : IsMinusInvariantAt Good P q := by
  have hpa : p ∈ (avoided P.D {P.z})ᶜ := connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩
  obtain ⟨c, hcp, hc, hcO⟩ := exists_coordinates isClosed_avoided.isOpen_compl hpa
  have hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w) :=
    Set.disjoint_left.2 fun x hx h => hcO hx (Or.inl h)
  have h₁ := isStabilisationAt_modelPointed P hc hdis fun h =>
    hcO h (Or.inr (Finset.mem_singleton_self _))
  rw [hcp] at h₁
  exact isMinusInvariantAt_of_stabilisation hgen hgr hdiffeo hP h₁ (hp _ h₁) hq

/-- Invariance in the region of the basepoint, from the model. -/
theorem isMinusInvariantAt_of_model (hmodel : HasMinusModelInvariance Good) {P : DoublyPointed}
    (hP : P.IsValid) {q : P.D.Surface} (hqa : q ∉ avoided P.D {P.z})
    (hq : q ∈ connectedComponentIn (⋃ j, range (P.D.lower j) ∪ range (P.D.upper j))ᶜ
      (P.D.w P.m)) : IsMinusInvariantAt Good P q := by
  have := SmoothEmbedding.isManifold_real P.D.Surface
  have : LocallyConnectedSpace P.D.Surface := ChartedSpace.locallyConnectedSpace ℂ P.D.Surface
  obtain ⟨c, hc, hdis, hzc, hpC, he⟩ := hmodel P hP
  refine isMinusInvariantAt_of_stabilisation hgen hgr hdiffeo hP
    (isStabilisationAt_modelPointed P hc hdis hzc) he ?_
  have hopen : IsOpen (⋃ j, range (P.D.lower j) ∪ range (P.D.upper j))ᶜ :=
    (isClosed_iUnion_of_finite fun j =>
      (P.D.isClosed_circles j).1.union (P.D.isClosed_circles j).2).isOpen_compl
  have hconn := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hopen.connectedComponentIn
    (isPreconnected_connectedComponentIn (x := P.D.w P.m))
    (fun _ _ => BoundarylessManifold.isInteriorPoint)
    ((finite_range P.D.w).union (finite_singleton P.z))
  refine hconn.subset_connectedComponentIn ⟨hpC, ?_⟩ ?_ ⟨hq, ?_⟩
  · rintro (h | h)
    exacts [Set.disjoint_left.1 hdis (c.point_mem 0) (Or.inr h),
      hzc (h ▸ c.point_mem 0)]
  · rintro x ⟨hxC, hx⟩ (((h | h) | h) | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact connectedComponentIn_subset _ _ hxC (mem_iUnion.2 ⟨i, Or.inl hi⟩)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact connectedComponentIn_subset _ _ hxC (mem_iUnion.2 ⟨i, Or.inr hi⟩)
    · exact hx (Or.inl h)
    · exact hx (Or.inr (by simpa using h))
  · rintro (h | h)
    exacts [hqa (Or.inl (Or.inr h)), hqa (Or.inr (by simpa using h))]

/-- Invariance passes across an upper circle by two handleslides. -/
theorem exists_nhds_isMinusInvariantAt
    (hslide : ∀ P Q : DoublyPointed, P.IsValid → Q.IsValid →
      P.D.IsHandleslide {P.z} Q.D {Q.z} → P.AreEquivalentForGoodPaths Good Q)
    {P : DoublyPointed} (hP : P.IsValid) {j : Fin P.D.d} {x : P.D.Surface}
    (hx : x ∈ range (P.D.upper j)) (hxl : x ∉ ⋃ i, range (P.D.lower i)) :
    ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, a ∉ avoided P.D {P.z} → b ∉ avoided P.D {P.z} →
      IsMinusInvariantAt Good P a → IsMinusInvariantAt Good P b := by
  have hz : ∀ y ∈ ({P.z} : Finset P.D.Surface), ∀ i,
      y ∉ range (P.D.lower i) ∪ range (P.D.upper i) := fun y hy i => by
    obtain rfl := Finset.mem_singleton.1 hy
    rintro (h | h)
    exacts [hP.mem_offCurves (Or.inl (mem_iUnion.2 ⟨i, h⟩)),
      hP.mem_offCurves (Or.inr (mem_iUnion.2 ⟨i, h⟩))]
  obtain ⟨p, p', D₀, D₁, D₂, z₀, z₁, z₂, h₀, h₂, -, -, -, h₀₁, h₁₂, hnear⟩ :=
    exists_movePoint P.D {P.z} hz hP.isAdmissible (mem_iUnion.2 ⟨j, hx⟩) hxl
  rw [Finset.coe_singleton] at h₀ h₂
  obtain ⟨m₀, hk₀, q₀, e₀, hv₀⟩ := exists_valid_of_isMove hP
    (Or.inr (Or.inr (Or.inr (Or.inl ((isStabilisation_iff _ _ _ _).2 ⟨p, h₀⟩)))))
  obtain ⟨m₂, hk₂, q₂, e₂, hv₂⟩ := exists_valid_of_isMove hP
    (Or.inr (Or.inr (Or.inr (Or.inl ((isStabilisation_iff _ _ _ _).2 ⟨p', h₂⟩)))))
  rw [e₀] at h₀ h₀₁
  rw [e₂] at h₂ h₁₂
  obtain ⟨m₁, hk₁, q₁, e₁, hv₁⟩ := exists_valid_of_isMove (P := ⟨D₀, m₀, hk₀, q₀⟩) hv₀
    (Or.inr (Or.inr (Or.inl h₀₁)))
  rw [e₁] at h₀₁ h₁₂
  have h₀₂ : DoublyPointed.AreEquivalentForGoodPaths Good ⟨D₀, m₀, hk₀, q₀⟩ ⟨D₂, m₂, hk₂, q₂⟩ :=
    trans_of_isValid hgen hgr hv₁
      (hslide ⟨D₀, m₀, hk₀, q₀⟩ ⟨D₁, m₁, hk₁, q₁⟩ hv₀ hv₁ h₀₁)
      (hslide ⟨D₁, m₁, hk₁, q₁⟩ ⟨D₂, m₂, hk₂, q₂⟩ hv₁ hv₂ h₁₂)
  have hmem : ∀ {r : P.D.Surface} {E : PointedDiagram} {s : Set E.Surface},
      IsStabilisationAt P.D {P.z} E s r → r ∈ connectedComponentIn (avoided P.D {P.z})ᶜ r :=
    fun h => mem_connectedComponentIn (by
      obtain ⟨_, _, _, _, hr, -⟩ := h
      simpa [avoided] using hr)
  exact exists_nhds_of_regions
    (fun a b ha hb => isMinusInvariantAt_of_mem hgen hgr hdiffeo hP ha hb)
    (fun h => isMinusInvariantAt_of_stabilisation hgen hgr hdiffeo hP
      (Q := ⟨D₂, m₂, hk₂, q₂⟩) h₂ (trans_of_isValid hgen hgr hv₀ (h _ h₀) h₀₂) (hmem h₂))
    (fun h => isMinusInvariantAt_of_stabilisation hgen hgr hdiffeo hP
      (Q := ⟨D₀, m₀, hk₀, q₀⟩) h₀ (trans_of_isValid hgen hgr hv₂ (h _ h₂) h₀₂.symm) (hmem h₀))
    hnear

end Regions

/-- **Stabilisation keeps the minus complex** of valid diagrams for good paths, given one model in
the region of each basepoint and invariance under diffeomorphisms and handleslides. -/
theorem areEquivalentForGoodPaths_of_isStabilisation
    (hgen : ∀ P : DoublyPointed, P.IsValid → ∀ A : AnalyticData P.D,
      A.HoldsForGenericPath (Good P A))
    (hgr : ∀ P : DoublyPointed, P.IsValid → ∃ M L, P.IsRelativeGrading M L)
    (hdiffeo : ∀ P Q : DoublyPointed, P.IsValid → Q.IsValid →
      P.D.AreDiffeomorphic {P.z} Q.D {Q.z} → P.AreEquivalentForGoodPaths Good Q)
    (hslide : ∀ P Q : DoublyPointed, P.IsValid → Q.IsValid →
      P.D.IsHandleslide {P.z} Q.D {Q.z} → P.AreEquivalentForGoodPaths Good Q)
    (hmodel : HasMinusModelInvariance Good) (P Q : DoublyPointed) (hP : P.IsValid)
    (h : P.D.IsStabilisation {P.z} Q.D {Q.z}) : P.AreEquivalentForGoodPaths Good Q := by
  obtain ⟨p, hp⟩ := (isStabilisation_iff _ _ _ _).1 h
  have hpa : p ∉ avoided P.D {P.z} := by
    obtain ⟨_, _, _, _, hp', -⟩ := hp
    simpa [avoided] using hp'
  refine forall_of_crossing (I := IsMinusInvariantAt Good P)
    (fun a b ha hb => isMinusInvariantAt_of_mem hgen hgr hdiffeo hP ha hb)
    (fun m a haA ha => isMinusInvariantAt_of_model hgen hgr hdiffeo hmodel hP haA ?_)
    (fun j x hx hxl => exists_nhds_isMinusInvariantAt hgen hgr hdiffeo hslide hP hx hxl)
    hpa Q hp
  have : m = P.m := Fin.ext (by have := m.isLt; have := P.m.isLt; have := P.k_eq_one; omega)
  rwa [← this]

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

end
