/-
The top lines of products are odd.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Proofs.TopLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ActionLaw
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# The top lines of products are odd

The tube about a surface is a class of the product of the surface and the circle, which acts as the
identity on the homology of each manifold that contains the surface.  This class is odd for the
canonical grading, so the top line of the product is odd.

## Main results

* `InstantonKnot.jointEigenspace_inf_ne_bot`: a subspace with a unit has all common eigenvalues.
* `InstantonKnot.ValueLaws.topEigenspace_le_parityPart`: the top lines of products with a twisted
  bundle.
-/

open scoped Manifold ContDiff
open Module InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] Marked.finiteDimensional_homology

/-- **Units have all common eigenvalues.**  If a vector of an invariant subspace acts as the
identity, then the subspace contains common eigenvectors for all common eigenvalues of the space on
which it acts. -/
theorem jointEigenspace_inf_ne_bot {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ W] {R P : End ℂ W} (h : Commute R P) {R' P' : End ℂ V}
    (h' : Commute R' P') {m : W →ₗ[ℂ] V →ₗ[ℂ] V} (hR : ∀ y x, m (R y) x = m y (R' x))
    (hP : ∀ y x, m (P y) x = m y (P' x)) {S : Submodule ℂ W} (hS : ∀ y ∈ S, R y ∈ S)
    (hS' : ∀ y ∈ S, P y ∈ S) {y₀ : W} (hy₀ : y₀ ∈ S) (h1 : ∀ x, m y₀ x = x) {z p : ℂ}
    (h0 : jointEigenspace R' P' z p ≠ ⊥) : jointEigenspace R P z p ⊓ S ≠ ⊥ := by
  obtain ⟨x, hx, hxR, hxP⟩ := exists_eigenvector h' h0
  have h2 : Commute (R.restrict hS) (P.restrict hS') :=
    LinearMap.ext fun y => Subtype.ext (LinearMap.congr_fun h.eq y)
  obtain ⟨y, hy, hyR, hyP⟩ := exists_eigenvector h2 <|
    jointEigenspace_ne_bot (z := z) (p := p) h2 (φ := m.flip x ∘ₗ S.subtype)
      (fun h3 => hx ((h1 x).symm.trans (LinearMap.congr_fun h3 ⟨y₀, hy₀⟩)))
      (fun y => (hR y x).trans (by rw [hxR, map_smul]; rfl))
      fun y => (hP y x).trans (by rw [hxP, map_smul]; rfl)
  have hyR' : R y = z • (y : W) := congrArg Subtype.val hyR
  have hyP' : P y = p • (y : W) := congrArg Subtype.val hyP
  exact (Submodule.ne_bot_iff _).2 ⟨y,
    ⟨⟨(End.genEigenspace R z).monotone le_top (End.mem_eigenspace_iff.2 hyR'),
      (End.genEigenspace P p).monotone le_top (End.mem_eigenspace_iff.2 hyP')⟩, y.2⟩,
    fun h3 => hy (Subtype.ext h3)⟩

/-- **The top line of a twisted product is odd** for the canonical grading. -/
theorem ValueLaws.topEigenspace_le_parityPart (L : ValueLaws) (V : Values) (G : GradingLaws)
    {A : Marked} {g : ℕ} (hg : 0 < g) (hA : A.IsTwistedProduct g)
    {a : FloerData A.orientation A.curve} (d : OrientationData a) {ε : a.CriticalClass → ZMod 2}
    (hc : GaugeAnalysis.IsCanonicalParity d ε) :
    topEigenspace (d.muOfMap A.surface) d.muPoint g ≤ d.degreePart ε 1 := by
  have B := L.toOperatorLaws
  obtain ⟨K, S, _, _, _, _, _, o, u, hu, e, W, hε, hK, hus, hd, he, hc', hmul, hW⟩ :=
    exists_tubeNeck (N := .ofData d (G.isParity d hc) (SurgeryFrame.nonempty_orientedFrame _))
      (p := fun K => GaugeAnalysis.IsCanonicalParity K.orientation K.parity) (fun A _ => by
        obtain ⟨b, ⟨d⟩⟩ := B.exists_data A
        obtain ⟨ε, hε⟩ := G.exists_isCanonicalParity d
        exact ⟨.ofData d (G.isParity d hε) (SurgeryFrame.nonempty_orientedFrame _), rfl, hε⟩) hA.1
  obtain ⟨m, y₀, h1, h2, h3, hy⟩ := V.exists_action_of_tubeNeck hu (B.isAdditive_mu _)
    (B.isAdditive_mu _) o hus hd he hc' hmul hW
  refine L.topEigenspace_le G hg hK K.orientation hε ?_ hA d hc
  have hK' := K.marked.isCircleMap_surface
  have h4 := jointEigenspace_inf_ne_bot (B.commute_muPoint K.orientation hK')
    (B.commute_muPoint d A.isCircleMap_surface) h2 h3 (z := 2 * g - 2) (p := 2)
    (B.mu_mem_parityPart K.orientation K.isParity hK' 1)
    (B.muPoint_mem_parityPart K.orientation K.isParity 1) (hy hε) h1 (fun h4 => by
      have h5 := (L.hasValues_of_isTwistedProduct hg hA d).2
      rw [topEigenspace_natCast, h4, finrank_bot] at h5
      exact zero_ne_one h5)
  rw [← topEigenspace_natCast] at h4
  refine inf_eq_left.1 (Submodule.eq_of_le_of_finrank_le inf_le_left ?_)
  rw [L.finrank_topEigenspace_of_isProductOf hg hK]
  exact Submodule.one_le_finrank_iff.2 h4

end FurtherProofs.InstantonKnot
