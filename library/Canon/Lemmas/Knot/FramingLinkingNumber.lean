/-
The framing of a component of a link in an oriented integral homology 3-sphere is its linking number
with its parallel.
-/
import Canon.Knot.IntFramed
import Canon.Knot.UnitFramed
import Canon.Lemmas.Knot.LinkFilling.Basic
import Canon.Lemmas.Knot.OrientedLongitude
import Canon.Lemmas.FurtherTheorems.TorresFormula.LinkingNumber

/-!
# Framings and linking numbers

Let a component of a link in an oriented integral homology 3-sphere have a parallel on the boundary
of a tube.  The parallel is homologous to `k` times the meridian, in the complement of the
component, exactly when `k` is the linking number of the component and its parallel.

## Main results

* `FurtherTheorems.TorresFormula.IsLinkingNumber.neg`: reversing the orientation of the manifold
  changes the sign of linking numbers.
* `Knot.Tube.hasFraming_iff_isLinkingNumber`: the framing is a linking number.
* `Knot.Tube.hasUnitFraming_iff_isLinkingNumber`: unit-framed links by linking numbers.
-/

open scoped Manifold ContDiff
open Set FundamentalGroup FurtherTheorems.TorresFormula

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {o : Manifold.Orientation (𝓡 3) M}

/-- If the orientation of the manifold is reversed, then linking numbers change their signs. -/
theorem FurtherTheorems.TorresFormula.IsLinkingNumber.neg {i j : Fin n} {l : ℤ}
    (h : IsLinkingNumber o L i j l) : IsLinkingNumber (-o) L i j (-l) := by
  obtain ⟨hM, hij, T, γ, hT, hl⟩ := h
  have := hM.2.1
  have := hM.2.2.2.2.1
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : PathConnectedSpace ↥(range (L i))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range i)
  let ε : Path (T.framingBase i) (T.conj.framingBase i) := PathConnectedSpace.somePath _ _
  refine ⟨hM, hij, T.conj, γ.trans ε, fun k => T.preserves_comp_discConj k ?_, ?_⟩
  · rw [Manifold.Orientation.neg_neg]
    exact hT k
  · rw [abelianizationCongr_mulEquivOfPath_trans, hl, map_zpow,
      abelianizationCongr_meridianHomology_conj, inv_zpow']

namespace Knot.Tube

/-- The framing of a component can be read from the curves of any set that has the points of the
component, and from the meridian of any tube round it that preserves orientation. -/
private theorem hasFraming_iff_of_eq [T2Space M] [ConnectedSpace M] (T : Tube L)
    (hT : T.PreservesOrientation o) (i : Fin n) (U : Tube (L.component i))
    (hU : U.PreservesOrientation o) {S : Set M} (hS : S = range (L i)) {x y : ↥Sᶜ} (γ : Path x y)
    (p : Path x x) (m : Path y y) (hp : ∀ s, (p s : M) = T i (2 * Real.pi * s, 1))
    (hm : ∀ s, (m s : M) = U 0 (0, Complex.exp (2 * Real.pi * s * Complex.I))) (k : ℤ) :
    (fundamentalGroupMulEquivOfPath γ).abelianizationCongr
        (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p))) =
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk m)) ^ k ↔ T.HasFraming i k := by
  subst hS
  have hT₁ : (T.componentTube i).PreservesOrientation o := fun _ => hT i
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : PathConnectedSpace ↥(range (L i))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range i)
  let u : ↥(range (L i))ᶜ := U.framingBase 0
  let ε : Path y u := PathConnectedSpace.somePath _ _
  let δ : Path u (T.framingBase i) := PathConnectedSpace.somePath _ _
  have h1 : (fundamentalGroupMulEquivOfPath (ε.trans δ)).abelianizationCongr
      ((fundamentalGroupMulEquivOfPath γ).abelianizationCongr
        (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk p)))) = T.parallelHomology i :=
    (abelianizationCongr_mulEquivOfPath_trans γ (ε.trans δ) _).symm.trans
      (abelianizationCongr_eq p (T.parallelLoop i) (fun s => Subtype.ext (hp s)) _)
  have h2 : (fundamentalGroupMulEquivOfPath (ε.trans δ)).abelianizationCongr
      (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk m))) = T.meridianHomology i :=
    (abelianizationCongr_mulEquivOfPath_trans ε δ _).trans
      ((congrArg _ (abelianizationCongr_eq m (U.meridianLoop 0)
        (fun s => Subtype.ext (hm s)) ε)).trans
          (abelianizationCongr_meridianHomology_eq hT₁ hU 0 δ))
  rw [HasFraming, ← h1, ← h2,
    ← map_zpow (fundamentalGroupMulEquivOfPath (ε.trans δ)).abelianizationCongr]
  exact (MulEquiv.injective _).eq_iff.symm

/-- **The framing of a component is its linking number with its parallel.**  Let `T` be a tube that
preserves orientation, round a link in an oriented integral homology 3-sphere.  The parallel of the
component `i` is homologous to `k` times its meridian in the complement of this component if and
only if `k` is the linking number of the component and its parallel. -/
theorem hasFraming_iff_isLinkingNumber (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (T : Tube L) (hT : T.PreservesOrientation o) (i : Fin n) (k : ℤ) :
    T.HasFraming i k ↔ IsLinkingNumber o (T.corePair i) 0 1 k := by
  have := hM.2.1
  have := hM.2.2.1
  have := hM.2.2.2.2.1
  obtain ⟨T', hT'⟩ := exists_tube_preservesOrientation (T.corePair i) o
  have : PathConnectedSpace M := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : PathConnectedSpace ↥(range (T.corePair i 0))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.1 (T'.isPathConnected_compl_range 0)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hcore (t : ℝ) : T.corePair i 0 t = L i t :=
    (congrArg (fun w : ℂ => T i (t, w)) Nat.cast_zero).trans (T.core i t)
  let U : Tube (L.component i) :=
    { toFun := fun _ => T' 0
      contMDiff' := fun _ => T'.contMDiff 0
      periodic' := fun _ => T'.periodic 0
      mfderiv_injective' := fun _ => T'.mfderiv_injective 0
      injective' := fun _ _ _ _ _ _ h => ⟨Subsingleton.elim _ _, (T'.injective h).2⟩
      core' := fun _ t => (T'.core 0 t).trans (hcore t) }
  let γ : Path (Manifold3.linkingBase (T.corePair i) h01) (T'.framingBase 0) :=
    PathConnectedSpace.somePath _ _
  have key := T.hasFraming_iff_of_eq hT i U (fun _ => hT' 0) (congrArg range (funext hcore)) γ
    (Manifold3.componentLoop (T.corePair i) h01) (T'.meridianLoop 0)
    (fun s => congrArg (fun w : ℂ => T i (2 * Real.pi * s, w)) Nat.cast_one) (fun _ => rfl) k
  exact ⟨fun h => ⟨hM, h01, T', γ, hT', key.2 h⟩,
    fun h => key.1 (h.abelianizationCongr_linkingHomology h01 hT' γ)⟩

/-- **Unit-framed links by linking numbers.**  A framed link in an oriented integral homology
3-sphere is unit-framed if and only if every component has linking number `1` or `-1` with its
parallel. -/
theorem hasUnitFraming_iff_isLinkingNumber (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (o : Manifold.Orientation (𝓡 3) M) (T : Tube L) :
    T.HasUnitFraming ↔ ∀ i, ∃ ε : ℤˣ, IsLinkingNumber o (T.corePair i) 0 1 ε := by
  refine (Classical.skolem (p := fun i (ε : ℤˣ) => T.HasFraming i ε)).symm.trans
    (forall_congr' fun i => ?_)
  rcases T.preserves_or_preserves_neg i o Manifold3.stdOrientationRealComplex with h | h
  · exact exists_congr fun ε =>
      (T.componentTube i).hasFraming_iff_isLinkingNumber hM (fun _ => h) 0 ε
  · have key (ε : ℤˣ) : T.HasFraming i ε ↔ IsLinkingNumber (-o) (T.corePair i) 0 1 ε :=
      (T.componentTube i).hasFraming_iff_isLinkingNumber hM (fun _ => h) 0 ε
    refine ⟨fun ⟨ε, hε⟩ => ⟨-ε, ?_⟩, fun ⟨ε, hε⟩ => ⟨-ε, (key _).2 ?_⟩⟩
    · have := ((key ε).1 hε).neg
      rwa [Manifold.Orientation.neg_neg] at this
    · exact hε.neg

end Knot.Tube
