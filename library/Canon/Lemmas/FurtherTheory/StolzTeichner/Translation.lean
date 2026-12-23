import Canon.Lemmas.FurtherTheory.StolzTeichner.PlaneDomain

/-!
# Translations of the super Euclidean plane

Charts of an open piece of the plane over a superdomain are isometric when their functions differ by
a function of the parameters.

## Main definitions

* `FurtherTheory.PlanePoint.translation`: the translation by a point of the plane.

## Main results

* `FurtherTheory.CSManifold.isometricAt_planeChart`: the criterion.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FurtherTheory

open CSManifold Supermanifold

theorem CSManifold.hasValue_algebraMap (M : CSManifold.{u}) {U : Opens M.space} {x : M.space}
    (hx : x ∈ U) (c : ℂ) : M.HasValue (algebraMap ℂ (M.functions U) c) x c := by
  obtain ⟨t, ht⟩ := M.locallyTrivial x
  rw [hasValue_iff t ht hx, AlgHom.commutes, AlgHom.commutes]
  rfl

/-- The translation by a point of the plane. -/
def PlanePoint.translation {S : CSManifold.{u}} {V : Opens S.space} (a : PlanePoint S V) :
    PlaneIsometry S V where
  shift := a
  spin := 1
  parity_spin := map_one _
  norm_spin x hx := ⟨1, norm_one, by
    rw [Units.val_one, ← map_one (algebraMap ℂ (S.functions V))]
    exact S.hasValue_algebraMap hx 1⟩

theorem PlanePoint.sends_translation {M S : CSManifold.{u}} (p : CSManifold.Hom M S)
    {V : Opens S.space} (a : PlanePoint S V) {W : Opens M.space}
    (hW : W ≤ Opens.comap p.toContinuousMap V) {m m' : PlanePoint M W}
    (hz : m'.z = M.restrict hW (p.pullback V a.z) + m.z)
    (hzbar : m'.zbar = M.restrict hW (p.pullback V a.zbar) + m.zbar +
      M.restrict hW (p.pullback V a.θ) * m.θ)
    (hθ : m'.θ = M.restrict hW (p.pullback V a.θ) + m.θ) : a.translation.Sends p hW m m' := by
  have h : M.restrict hW (p.pullback V 1) = 1 := by rw [map_one, map_one]
  refine PlanePoint.ext ?_ ?_ ?_
  · change m'.z = _ + M.restrict hW (p.pullback V 1) ^ 2 * m.z
    rw [h, one_pow, one_mul, hz]
    rfl
  · change m'.zbar = _ + M.restrict hW (p.pullback V 1) ^ 2 * m.zbar +
      _ * (M.restrict hW (p.pullback V 1) * m.θ)
    rw [h, one_pow, one_mul, one_mul, hzbar]
    rfl
  · change m'.θ = _ + M.restrict hW (p.pullback V 1) * m.θ
    rw [h, one_mul, hθ]
    rfl

namespace CSManifold

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
  {D : Opens (EuclideanSpace ℝ (Fin p) × ℂ)}

/-- The point of the plane given by a smooth complex function on a superdomain. -/
def smoothPoint (q : ℕ) {τ : EuclideanSpace ℝ (Fin p) → ℂ} (hτ : ContDiffOn ℝ ∞ τ V) :
    PlanePoint (superDomain p q V) ⊤ :=
  have h : ∀ {σ : EuclideanSpace ℝ (Fin p) → ℂ}, ContDiffOn ℝ ∞ σ V →
      (fun s : openImage (⊤ : Opens V) => σ s) ∈ smoothFunctions (openImage (⊤ : Opens V)) :=
    fun hσ => mem_smoothFunctions fun _ hs => hσ.contDiffAt (V.2.mem_nhds (mem_openImage ⟨_, hs⟩).1)
  have hc : ContDiffOn ℝ ∞ (fun s => starRingEnd ℂ (τ s)) V :=
    Complex.conjCLE.contDiff.comp_contDiffOn hτ
  { z := ofSmooth q ⟨_, h hτ⟩
    zbar := ofSmooth q ⟨_, h hc⟩
    θ := 0
    parity_z := Subtype.ext (funext fun _ => AlgHom.commutes CliffordAlgebra.involute _)
    parity_zbar := Subtype.ext (funext fun _ => AlgHom.commutes CliffordAlgebra.involute _)
    parity_θ := by rw [map_zero, neg_zero]
    conj := fun s hs => ⟨_, hasValue_ofSmooth ⟨_, h hτ⟩ s hs, hasValue_ofSmooth ⟨_, h hc⟩ s hs⟩ }

/-- A chart that differs from the chart of a smooth function `F` by a translation which depends on
the parameters is isometric to it. -/
theorem isometricAt_planeChart (hD : ∀ x ∈ D, x.1 ∈ V) {U W : Opens (EuclideanSpace ℝ (Fin p) × ℂ)}
    {F : EuclideanSpace ℝ (Fin p) × ℂ → ℂ} (hF : ContDiffOn ℝ ∞ F U) (hW : W ≤ U)
    {τ : EuclideanSpace ℝ (Fin p) → ℂ} (hτ : ContDiffOn ℝ ∞ τ V) (c : PlaneChart (planeDomain q D))
    (hc : pairOpens q D W ≤ c.domain)
    (hz : ∀ x, ((planeDomain q D).restrict hc c.coords.z).1 x =
      algebraMap ℂ _ (τ (splitPlane p x.1).1 + F (splitPlane p x.1)))
    (hzbar : ∀ x, ((planeDomain q D).restrict hc c.coords.zbar).1 x =
      algebraMap ℂ _ (starRingEnd ℂ (τ (splitPlane p x.1).1 + F (splitPlane p x.1))))
    (hθ : ∀ x, ((planeDomain q D).restrict hc c.coords.θ).1 x =
      ExteriorAlgebra.ι ℂ (Pi.single (Fin.last q) 1)) {y : joinOpens D}
    (hy : splitPlane p y.1 ∈ W) :
    PlaneChart.IsometricAt (planeProj q hD) (planeChart q D hF) c y := by
  have hp : pairOpens q D W ≤ Opens.comap (planeProj q hD).toContinuousMap ⊤ := fun _ _ => trivial
  have h0 : (planeDomain q D).restrict hp ((planeProj q hD).pullback ⊤ (smoothPoint q hτ).θ) = 0 :=
    (congrArg _ (map_zero ((planeProj q hD).pullback ⊤).toAlgHom)).trans (map_zero _)
  refine ⟨⊤, (smoothPoint q hτ).translation, pairOpens q D W, fun x hx => hW hx, hc, hp, hy,
    PlanePoint.sends_translation _ _ _ ?_ ?_ ?_⟩
  · refine Subtype.ext (funext fun x => (hz x).trans ((map_add _ _ _).trans
      (congrArg (· + _) (AlgHom.commutes (ExteriorAlgebra.map _) _).symm)))
  · rw [h0, zero_mul, add_zero]
    refine Subtype.ext (funext fun x => (hzbar x).trans ((congrArg _ (map_add _ _ _)).trans
      ((map_add _ _ _).trans (congrArg (· + _) (AlgHom.commutes (ExteriorAlgebra.map _) _).symm))))
  · rw [h0, zero_add]
    exact Subtype.ext (funext hθ)

end CSManifold

end FurtherTheory

end
