import Canon.Lemmas.FurtherTheory.StolzTeichner.CircleCoefficients
import Canon.Lemmas.FurtherTheory.StolzTeichner.SmoothSeries

/-!
# The Fourier series of a spinor on the circle

## Main results

* `FurtherTheory.SuperCylinder.exists_tendsto_sum_mode`: every spinor on the circle of length one is
  the sum of a series of the spinors `exp (2πikx) θ`.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherTheory

open CSManifold
open Supermanifold (openImage)

/-- Pullback of the functions on a superdomain is continuous. -/
theorem CSManifold.tendsto_onGlobal {T : CSManifold.{0}} {p q : ℕ}
    {W : Opens (EuclideanSpace ℝ (Fin p))} (f : Hom T (superDomain p q W)) {X : Type*}
    {l : Filter X} {F : X → grassmannFunctions p q (openImage (⊤ : Opens W))}
    {a : grassmannFunctions p q (openImage (⊤ : Opens W))} (hF : TendstoGrassmann F l a) :
    Tendsto (fun x => f.onGlobal (F x)) l (@nhds _ (T.functionsTopology ⊤) (f.onGlobal a)) :=
  tendsto_restrict (tendsto_pullback_of_le f (domainTrivialization p q W) (U := ⊤) le_rfl
    (F := F) (a := a) hF) _

namespace SuperCylinder

/-- A smooth periodic function is the sum of a Fourier series with rapidly decreasing
coefficients. -/
theorem exists_fourier {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) :
    ∃ c : ℤ → ℂ, (∀ m : ℕ, ∃ C : ℝ, ∀ k : ℤ, (1 + |(k : ℝ)|) ^ m * ‖c k‖ ≤ C) ∧
      ∀ t : ℝ, HasSum (fun k => c k * wind t ^ k) (f t) := by
  have h : FarFloer.Taubes.IsPeriodicField fun _ => f := ⟨hf.comp contDiff_snd, fun _ => hp⟩
  refine ⟨fun k => FarFloer.Taubes.mode (fun _ => f) k 0, fun m =>
    (FarFloer.Taubes.exists_mode_le h m 0).imp fun C h k => h k 0 (by simp), fun t => ?_⟩
  convert FarFloer.Taubes.hasSum_series_mode h 0 t using 3 with k
  rw [wind, ← Complex.exp_int_mul, FarFloer.Taubes.character]
  congr 1
  push_cast
  ring

/-- The cylinder over the point, as an open subset of the plane. -/
def punctured : Opens (EuclideanSpace ℝ (Fin (0 + 2))) :=
  openImage (⊤ : Opens (joinOpens (cylinderOpens (p := 0) ⊤)))

/-- The points of the circle in it. -/
def puncturedPoint (t : ℝ) : punctured := ⟨(circlePoint t).1.1, (circlePoint t).1, trivial, rfl⟩

/-- The function `exp (2πi Re z)` on the cylinder. -/
theorem exists_phase : ∃ u : (smoothFunctions punctured)ˣ, (∀ y, ‖u.val.1 y‖ = 1) ∧
    ∀ t, u.val.1 (puncturedPoint t) = wind t := by
  have h0 : ∀ x : punctured, (splitPlane 0 x.1).2 ≠ 0 := fun x => (mem_openImage x).1.2
  have h1 : ∀ x : punctured,
      ContDiffAt ℝ ∞ (fun x => ‖(splitPlane 0 x).2‖⁻¹ • (splitPlane 0 x).2) x.1 := fun x =>
    have h : ContDiffAt ℝ ∞ (fun x => (splitPlane 0 x).2) x.1 :=
      (splitPlane 0).contDiff.snd.contDiffAt
    ((h.norm ℝ (h0 x)).inv (norm_ne_zero_iff.2 (h0 x))).smul h
  have h2 : ∀ x : punctured, ‖‖(splitPlane 0 x.1).2‖⁻¹ • (splitPlane 0 x.1).2‖ = 1 := fun x => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 x))]
  let f : smoothFunctions punctured := ⟨_, mem_smoothFunctions fun x hx => h1 ⟨x, hx⟩⟩
  let g : smoothFunctions punctured :=
    ⟨_, mem_smoothFunctions fun x hx => Complex.conjCLE.contDiff.contDiffAt.comp x (h1 ⟨x, hx⟩)⟩
  have e : f * g = 1 := Subtype.ext (funext fun x => by
    refine (Complex.mul_conj _).trans ?_
    rw [Complex.normSq_eq_norm_sq, h2]
    simp)
  refine ⟨⟨f, g, e, (mul_comm _ _).trans e⟩, h2, fun t => ?_⟩
  change ‖(splitPlane 0 (cover (V := ⊤) (⟨0, trivial⟩, (t : ℂ))).1).2‖⁻¹ •
    (splitPlane 0 (cover (V := ⊤) (⟨0, trivial⟩, (t : ℂ))).1).2 = _
  rw [splitPlane_cover, norm_wind, Complex.ofReal_im, mul_zero, neg_zero, Real.exp_zero, inv_one,
    one_smul]

/-- A smooth periodic function is the restriction to the circle of the sum of a series of powers
that converges with all derivatives. -/
theorem exists_series {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) :
    ∃ (c : ℤ → ℂ) (u : (smoothFunctions punctured)ˣ) (g : smoothFunctions punctured),
      TendstoSmooth (fun s : Finset ℤ => ∑ k ∈ s, c k • (u ^ k).val) atTop g ∧
        (∀ t, u.val.1 (puncturedPoint t) = wind t) ∧ ∀ t, g.1 (puncturedPoint t) = f t := by
  obtain ⟨c, hc, hc'⟩ := exists_fourier hf hp
  obtain ⟨u, hu, hu'⟩ := exists_phase
  obtain ⟨g, hg, hg'⟩ := exists_tendstoSmooth_sum_zpow hc hu
  refine ⟨c, u, g, hg, hu', fun t => (hg' _).unique ?_⟩
  simpa only [hu'] using hc' t

/-- Functions on the circle with the same coefficients are equal. -/
theorem ext_hasCoefficient
    {a b : (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.functions ⊤}
    (h : ∀ t, ∃ f, HasCoefficient a circleTheta (circlePoint t) f ∧
      HasCoefficient b circleTheta (circlePoint t) f) : a = b :=
  ext_eval _ fun t x hx hxU => by
    obtain ⟨s, -, rfl⟩ := bijOn_circlePoint.2.2 (mem_univ x)
    obtain ⟨f, ha, hb⟩ := h s
    rw [ha.eval_eq t rfl parity_circleTheta hx hxU trivial,
      hb.eval_eq t rfl parity_circleTheta hx hxU trivial]

theorem hasCoefficient_circle_unique
    {a : (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.functions ⊤} {t : ℝ} {f g : ℂ}
    (hf : HasCoefficient a circleTheta (circlePoint t) f)
    (hg : HasCoefficient a circleTheta (circlePoint t) g) : f = g := by
  obtain ⟨c, hc, hx⟩ := (circle ⊤ 0).exists_chart ((circle ⊤ 0).incl (circlePoint t))
  obtain ⟨v, -, -, h⟩ := exists_circlePoint hc hx
  exact Collar.hasCoefficient_unique isPoint_superDomain hc hx (h a f hf) (h a g hg)

/-- The restriction of the spinor `h θ` on the cylinder to the circle. -/
def circleSpinor : smoothFunctions punctured →ₗ[ℂ]
    (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.functions ⊤ :=
  (circle ⊤ 0).incl.onGlobal.toAlgHom.toLinearMap ∘ₗ
    LinearMap.mulRight ℂ (A := (planeDomain 0 (cylinderOpens (p := 0) ⊤)).functions ⊤)
      (oddCoord (Fin.last 0)) ∘ₗ (ofSmooth (0 + 1)).toLinearMap

theorem hasCoefficient_circleSpinor (h : smoothFunctions punctured) (t : ℝ) :
    HasCoefficient (circleSpinor h) circleTheta (circlePoint t) (h.1 (puncturedPoint t)) := by
  have h1 := (hasValue_onGlobal_iff (circle ⊤ 0).incl (x := circlePoint t)).2
    (hasValue_ofSmooth (U := ⊤) (r := 0 + 1) h (circlePoint t).1 trivial)
  refine ⟨⊤, le_rfl, le_rfl, _, trivial, h1, ?_⟩
  rw [restrict_refl, restrict_refl]
  exact map_mul (circle ⊤ 0).incl.onGlobal.toAlgHom _ _

theorem tendsto_circleSpinor {X : Type*} {l : Filter X} {F : X → smoothFunctions punctured}
    {f : smoothFunctions punctured} (hF : TendstoSmooth F l f) :
    Tendsto (fun x => circleSpinor (F x)) l (@nhds _
      ((circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.functionsTopology ⊤)
        (circleSpinor f)) :=
  tendsto_onGlobal _ ((TendstoGrassmann.ofSmooth hF).mul .const)

theorem circleSpinor_zpow {u : (smoothFunctions punctured)ˣ}
    (hu : ∀ t, u.val.1 (puncturedPoint t) = wind t) (k : ℤ) :
    circleSpinor (u ^ k).val = (mode ⊤ 0 k).1 := ext_hasCoefficient fun t => by
  refine ⟨_, hasCoefficient_circleSpinor _ t, ?_⟩
  have e : (u ^ k).val.1 (puncturedPoint t) = wind (k * t) := by
    rw [zpow_apply, hu, wind, wind, ← Complex.exp_int_mul, mul_left_comm]
  exact e ▸ hasCoefficient_mode k t

/-- Every spinor on the circle of length one is the sum of a Fourier series. -/
theorem exists_tendsto_sum_mode
    (a : (circle (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0).core.oddFunctions ⊤) : ∃ c : ℤ → ℂ,
    Tendsto (fun s : Finset ℤ => ∑ k ∈ s, c k • (mode (⊤ : Opens (EuclideanSpace ℝ (Fin 0))) 0 k).1)
      atTop (@nhds _ ((circle ⊤ 0).core.functionsTopology ⊤) a.1) := by
  have h : ∃ f : ℝ → ℂ, ContDiff ℝ ∞ f ∧ Function.Periodic f 1 ∧
      ∀ t, HasCoefficient a.1 circleTheta (circlePoint t) (f t) := by
    obtain ⟨C, -, hC, hC'⟩ := exists_coefficients
    exact ⟨C a.1, hC a.1, fun t => hasCoefficient_circle_unique
      (periodic_circlePoint t ▸ hC' a (t + 1)) (hC' a t), hC' a⟩
  refine h.elim fun f h => (exists_series h.1 h.2.1).imp fun c h' => h'.elim fun u h' =>
    h'.elim fun g h' => ?_
  have e : circleSpinor g = a.1 := ext_hasCoefficient fun t =>
    ⟨f t, h'.2.2 t ▸ hasCoefficient_circleSpinor g t, h.2.2 t⟩
  refine e ▸ (tendsto_circleSpinor h'.1).congr fun s => ?_
  simp only [map_sum, map_smul, circleSpinor_zpow h'.2.1]

end SuperCylinder

end FurtherTheory

end
