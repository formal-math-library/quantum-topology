import Canon.Lemmas.Bordism.GluingPlanar
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.FlatTorus

/-!
# Sums and multiples in the flat torus are smooth

* `Gauge.HalfTwistTorus.contMDiff_add_torus`: the addition of the flat torus is smooth.
* `Gauge.HalfTwistTorus.zsmul_proj`: the multiples of the image of a point.
* `Gauge.HalfTwistTorus.contMDiff_zsmul_torus`: the multiples in the flat torus are smooth.
* `Gauge.HalfTwistTorus.contMDiff_neg_torus`: the negation of the flat torus is smooth.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.HalfTwistTorus

open Manifold (FlatTorus)

/-- The addition of the flat torus is smooth. -/
theorem contMDiff_add_torus (d : ℕ) :
    ContMDiff ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞ (fun q : FlatTorus d × FlatTorus d => q.1 + q.2) := by
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective a
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective b
  have hj : IsLocalDiffeomorphAt ((𝓡 d).prod (𝓡 d)) ((𝓡 d).prod (𝓡 d)) ∞
      (Prod.map (FlatTorus.proj (d := d)) (FlatTorus.proj (d := d))) (x, y) :=
    IsLocalDiffeomorphAt.prodMap (FlatTorus.isLocalDiffeomorph_proj ∞ x)
      (FlatTorus.isLocalDiffeomorph_proj ∞ y)
  refine Manifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
    (j := Prod.map (FlatTorus.proj (d := d)) (FlatTorus.proj (d := d))) (w := (x, y)) hj ?_
  rw [show (fun q : FlatTorus d × FlatTorus d => q.1 + q.2) ∘
      Prod.map (FlatTorus.proj (d := d)) (FlatTorus.proj (d := d)) =
        FlatTorus.proj ∘ fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          p.1 + p.2 from funext fun p => (FlatTorus.proj_add _ _).symm]
  exact (FlatTorus.contMDiff_proj ∞).contMDiffAt.comp _
    (contMDiff_fst.add contMDiff_snd).contMDiffAt

theorem zsmul_proj {d : ℕ} (n : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    n • FlatTorus.proj x = FlatTorus.proj ((n : ℝ) • x) := by
  refine (funext fun i => ?_ : n • FlatTorus.proj x = FlatTorus.proj ((n : ℝ) • x))
  show n • (x i : AddCircle (1 : ℝ)) = _
  rw [← AddCircle.coe_zsmul]
  exact congrArg _ (by simp)

/-- The multiples in the flat torus are smooth. -/
theorem contMDiff_zsmul_torus (d : ℕ) (n : ℤ) :
    ContMDiff (𝓡 d) (𝓡 d) ∞ (fun q : FlatTorus d => n • q) := by
  intro q
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  refine Manifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (j := FlatTorus.proj (d := d)) (w := x)
    (FlatTorus.isLocalDiffeomorph_proj ∞ x) ?_
  rw [show (fun q : FlatTorus d => n • q) ∘ FlatTorus.proj (d := d) =
    FlatTorus.proj ∘ fun y => (n : ℝ) • y from funext (zsmul_proj n)]
  exact (FlatTorus.contMDiff_proj ∞).contMDiffAt.comp _
    (contDiff_id.const_smul (n : ℝ)).contMDiff.contMDiffAt

/-- The negation of the flat torus is smooth. -/
theorem contMDiff_neg_torus (d : ℕ) :
    ContMDiff (𝓡 d) (𝓡 d) ∞ (fun q : FlatTorus d => -q) :=
  (contMDiff_zsmul_torus d (-1)).congr fun q => (neg_one_zsmul q).symm

end Gauge.HalfTwistTorus

end
