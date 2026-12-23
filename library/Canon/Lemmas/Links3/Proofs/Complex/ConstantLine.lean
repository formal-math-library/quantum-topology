import Canon.Lemmas.Links3.Complex.HermitianLineBundle
import Canon.Lemmas.Links3.Proofs.Complex.LineFields
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.NodeRelationsExact

/-!
# Constant line fields

In the proof of the Hodge-Riemann relations a constant line field is given by the same vector in
every chart.  Its Hermitian line bundle is the trivial one, with the squared length of this vector
as metric.

## Main result

* `Published3.Links.LineFields.isIsometric_const`: the two bundles are isometric.
-/

open HodgeRiemann Set

namespace Published3.Links.LineFields

/-- **A constant line field.**  For every vector `v ≠ 0` the Hermitian line bundle of the constant
line field `v` is isometric to the trivial bundle whose frame `1` has the length of `v`. -/
theorem isIsometric_const {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d) {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (v : F) (hv : v ≠ 0) :
    (bundle (.const X v hv)).IsIsometric
      (.trivial (fun _ => ‖v‖ ^ 2) (fun _ => pow_pos (norm_pos_iff.2 hv) 2) contMDiff_const) :=
  isIsometric_bundle (fun _ => ()) (fun _ => subset_univ _)
    (fun _ _ x _ => ((congrArg (· • v) (HermitianLineBundle.transition_trivial _ _ () () x)).trans
      (one_smul ℂ v)).symm)
    fun _ _ _ => rfl

end Published3.Links.LineFields
