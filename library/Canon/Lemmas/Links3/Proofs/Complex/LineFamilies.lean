import Canon.Lemmas.Links3.Complex.HermitianLineBundle
import Canon.Lemmas.Links3.Proofs.Complex.LineFields
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Tensor

/-!
# Tensor products of powers of families of lines

The proof of the Hodge-Riemann relations also uses families of lines in a space `ℂ^m`, given by a
holomorphic vector in every chart.  A family of lines is a line field, and so it gives a Hermitian
line bundle on the manifold glued from the charts.  The bundle of the tensor product of powers of
families of lines is the official tensor product of the bundles, each repeated as often as its
exponent says.

## Main definitions and results

* `Published3.Links.LineFamilies.lineField`: the line field of a family of lines.
* `Published3.Links.LineFamilies.isIsometric_tensor`: the comparison of the tensor products.
-/

open HodgeRiemann HodgeRiemann.ChartAtlas Set
open scoped ContDiff

noncomputable section

namespace Published3.Links.LineFamilies

open GluedAtlas LineFields

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d}

/-- A family of lines in `ℂ^m` as a line field: its vectors are read in the Euclidean space. -/
def lineField {m : Type} [Fintype m] (L : X.LineFamily m) : X.LineField (EuclideanSpace ℂ m) where
  vec σ z := WithLp.toLp 2 (L.vec σ z)
  contDiff_vec σ := ((EuclideanSpace.equiv m ℂ).symm.contDiff.restrict_scalars ℝ).comp
    ((L.contDiff_vec σ).restrict_scalars ℝ)
  ne_zero σ z h := L.ne_zero σ z (congrArg WithLp.ofLp h)
  exists_factor σ τ z hz := by
    obtain ⟨g, hg, -, h⟩ := L.exists_factor hz
    exact ⟨g, hg, h.mono fun y hy => congrArg (WithLp.toLp 2) hy⟩

theorem norm_sq_lineField {m : Type} [Fintype m] (L : X.LineFamily m) (σ : ι) (x : Space X) :
    ‖frame (lineField L) σ x‖ ^ 2 = sumNormSq (L.vec σ (chart X σ x)) := by
  simp [frame, lineField, EuclideanSpace.norm_sq_eq, sumNormSq, Complex.normSq_eq_norm_sq]

/-- **Tensor products of powers of lines.**  The Hermitian line bundle of the tensor product of the
powers `L g ^ n g` is isometric to the official tensor product that has `n g` factors `L g` for
every `g`. -/
theorem isIsometric_tensor {G : Type} [Fintype G] [DecidableEq G] {m : G → Type}
    [∀ g, Fintype (m g)] (L : ∀ g, X.LineFamily (m g)) (n : G → ℕ) :
    (bundle (lineField (LineFamily.tensor L n))).IsIsometric
      (.tensor fun k : Σ g, Fin (n g) => bundle (lineField (L k.1))) := by
  refine isIsometric_bundle (fun σ _ => σ) (fun σ x hx => mem_iInter.2 fun _ => hx)
    (fun σ τ x hx => ?_) fun σ x _ => ?_
  · refine Eq.trans (PiLp.ext fun f => ?_)
      (congrArg (· • frame (lineField (LineFamily.tensor L n)) τ x)
        ((HermitianLineBundle.transition_tensor _ _ _ _).trans
          ((Finset.prod_congr rfl fun k _ => mul_one (ratio (lineField (L k.1)) σ τ x)).trans
            (Fintype.prod_sigma _))).symm)
    change ∏ g, ∏ l, (frame (lineField (L g)) σ x) (f g l) =
      _ * ∏ g, ∏ l, (frame (lineField (L g)) τ x) (f g l)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g _ => ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun l _ =>
      congrArg (fun v => v.ofLp (f g l)) (frame_eq (lineField (L g)) hx)
  · refine (norm_sq_lineField _ σ x).trans ((sumNormSq_segre n _).trans (Eq.symm ?_))
    refine (Fintype.prod_sigma _).trans (Finset.prod_congr rfl fun g _ => ?_)
    refine (Finset.prod_congr rfl fun l _ => norm_sq_lineField (L g) σ x).trans ?_
    simp

end Published3.Links.LineFamilies
