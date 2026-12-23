import Canon.Lemmas.ClassicalLanglands.BunG.Universal.FrameLocus
import Canon.Lemmas.FurtherProofs.BundleQuotient.Setting

/-!
# Frames with an invertible determinant under changes of parameters

Maps of families carry frames of sections in blocks with an invertible determinant to such frames.

## Main results

* `BundleQuotient.Setting.theta_map`: the determinants commute with changes of parameters.
* `BundleQuotient.Setting.IsThetaFrame.map`: so do frames with an invertible determinant.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] {C : TwoChartCurve k} [CommRing H] [HopfAlgebra k H]
  (D : Setting C H) {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

/-- Values at the marked points commute with changes of parameters. -/
theorem eval_map (f : R →ₐ[k] R') (i : Fin (D.r * D.e)) (z : R ⊗[k] C.A₀) :
    D.eval i (Algebra.TensorProduct.map f (AlgHom.id k C.A₀) z) = f (D.eval i z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r a => simp [eval, Algebra.ofId_apply]

/-- The determinants commute with changes of parameters. -/
theorem theta_map (f : R →ₐ[k] R') (l l' : Fin (D.r * D.e) → Fin D.r → k)
    (G : Matrix (Fin D.a) (Fin D.a) (R ⊗[k] C.A₀)) :
    D.theta l l' (G.map (Algebra.TensorProduct.map f (AlgHom.id k C.A₀))) =
      f (D.theta l l' G) := by
  rw [theta, theta, AlgHom.map_det]
  congr 1
  ext p p'
  simp [eval_map]

variable {D} {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'}

/-- **Maps of families carry frames with an invertible determinant to such frames.** -/
theorem IsThetaFrame.map {f : R →ₐ[k] R'} (h : TwoChartTorsor.Hom f T T')
    {l : Fin (D.r * D.e) → Fin D.r → k} {v : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
    (hv : D.IsThetaFrame l T v) : D.IsThetaFrame l T' (h.mapPair ∘ v) where
  surjective_cech := h.surjective_cech D.isComatrix hv.surjective_cech
  isFrame := h.isFrame D.isComatrix
    (TwoChartTorsor.surjective_cech_mono hv.surjective_cech (sub_le_self _ zero_le_one)) hv.isFrame
  fst_eq_zero j i hij := (congrArg h.map₀ (hv.fst_eq_zero j i hij)).trans (map_zero _)
  snd_eq_zero j i hij := (congrArg h.map₁ (hv.snd_eq_zero j i hij)).trans (map_zero _)
  isUnit_theta G₀' G₁' hG' := by
    obtain ⟨G₀, G₁, hG⟩ := T.exists_isGram D.isSelfPairing v
    rw [(hG'.unique (hG.map h)).1, theta_map]
    exact (hv.isUnit_theta G₀ G₁ hG).map f

end BundleQuotient.Setting
