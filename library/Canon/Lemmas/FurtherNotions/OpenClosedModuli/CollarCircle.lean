/-
The first cohomology of the collar of a closed boundary.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.OpenClosed.Annulus
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Fibre
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Singular
import Canon.Lemmas.RelativeCohomology.Forget
import Canon.Lemmas.RelativeCohomology.Homotopy
import Canon.FurtherNotions.OpenClosedModuli.OutgoingLine

/-!
# The cohomology of closed collars

The collar of a closed boundary is an annulus.  A class of degree one of a family of such collars is
determined by its value on a circle, which can be any integer.

## Main results

* `FurtherNotions.OpenClosedModuli.bijective_evalLoop_circlePath`
-/

open AlgebraicTopology ChainFactorization Function Set StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L : Type u} {β : OpenClosedBoundary L} {n : ℕ} (k : Fin β.numClosed)

/-- The circle of radius `4` in a closed collar. -/
def circleInCollar : C(Circle, collar (.inl k : Fin β.numClosed ⊕ Fin β.numOpen)) :=
  ⟨fun w => (collarAnnulus k).symm ⟨4 * w, by
    show 1 < ‖_‖ ∧ ‖_‖ < 8
    rw [norm_mul, Circle.norm_coe]
    norm_num⟩, (collarAnnulus k).symm.continuous.comp (by fun_prop)⟩

/-- The directions of the points of a closed collar, seen from its centre. -/
def collarToCircle : C(collar (.inl k : Fin β.numClosed ⊕ Fin β.numOpen), Circle) where
  toFun z := ⟨(collarAnnulus k z).1 / ‖(collarAnnulus k z).1‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm,
      div_self (one_pos.trans (collarAnnulus k z).2.1).ne'])⟩
  continuous_toFun := by
    have h : Continuous fun z => (collarAnnulus (o := β.numOpen) k z).1 :=
      continuous_subtype_val.comp (collarAnnulus k).continuous
    refine (h.div (Complex.continuous_ofReal.comp h.norm) fun z => ?_).subtype_mk _
    exact Complex.ofReal_ne_zero.2 (one_pos.trans (collarAnnulus k z).2.1).ne'

theorem collarToCircle_comp : (collarToCircle k).comp (circleInCollar k) = .id Circle := by
  ext w
  have h : collarAnnulus (o := β.numOpen) k (circleInCollar k w) = ⟨4 * w, _⟩ :=
    (collarAnnulus k).apply_symm_apply _
  show (collarAnnulus k (circleInCollar k w)).1 / ‖(collarAnnulus k (circleInCollar k w)).1‖ = _
  rw [h]
  show (4 * w : ℂ) / ‖(4 * w : ℂ)‖ = w
  rw [norm_mul, Circle.norm_coe]
  norm_num

/-- A closed collar shrinks to its circle. -/
theorem exists_shrink : ∃ H : C(unitInterval × collar (.inl k : Fin β.numClosed ⊕ Fin β.numOpen),
    collar (.inl k : Fin β.numClosed ⊕ Fin β.numOpen)), (∀ z, H (0, z) = z) ∧
      ∀ z, H (1, z) = circleInCollar k (collarToCircle k z) := by
  have hr : ∀ z : annulus, 0 < ‖z.1‖ := fun z => one_pos.trans z.2.1
  have hn : ∀ (t : unitInterval) (z : annulus),
      ‖(((1 - t) + t * (4 / ‖z.1‖) : ℝ) : ℂ) * z.1‖ = (1 - t) * ‖z.1‖ + t * 4 := fun t z => by
    have h0 : 0 ≤ (1 - t : ℝ) := sub_nonneg.2 t.2.2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (add_nonneg h0 (mul_nonneg t.2.1 (div_pos four_pos (hr z)).le)), add_mul, mul_assoc,
      div_mul_cancel₀ _ (hr z).ne']
  let G : unitInterval × annulus → annulus := fun p =>
    ⟨(((1 - p.1) + p.1 * (4 / ‖p.2.1‖) : ℝ) : ℂ) * p.2.1, by
      show 1 < ‖_‖ ∧ ‖_‖ < 8
      rw [hn]
      have h1 := p.2.2.1
      have h2 := p.2.2.2
      have h3 := p.1.2.1
      have h4 := p.1.2.2
      constructor <;> nlinarith⟩
  have hG : Continuous G := by
    refine Continuous.subtype_mk ?_ _
    refine (Complex.continuous_ofReal.comp ?_).mul (by fun_prop)
    exact (by fun_prop : Continuous fun p : unitInterval × annulus => (1 - p.1 : ℝ)).add
      ((by fun_prop : Continuous fun p : unitInterval × annulus => (p.1 : ℝ)).mul
        (continuous_const.div (by fun_prop) fun p => (hr p.2).ne'))
  refine ⟨⟨fun p => (collarAnnulus k).symm (G (p.1, collarAnnulus k p.2)),
    (collarAnnulus k).symm.continuous.comp (hG.comp (continuous_fst.prodMk
      ((collarAnnulus k).continuous.comp continuous_snd)))⟩, fun z => ?_, fun z => ?_⟩
  · refine ((collarAnnulus k).symm_apply_eq).2 (Subtype.ext ?_)
    simp [G]
  · refine congrArg (collarAnnulus k).symm (Subtype.ext ?_)
    show (((1 - 1) + 1 * (4 / _) : ℝ) : ℂ) * _ = 4 * (_ / _)
    push_cast
    ring

/-- The classes of a closed collar are those of its circle. -/
theorem bijective_map_circleInCollar (i : ℕ) : Bijective (relativeCohomology.map ℤ ℤ i
    (circleInCollar k)
    (mapsTo_empty _ (∅ : Set (collar (.inl k : Fin β.numClosed ⊕ Fin β.numOpen))))) := by
  obtain ⟨H, h0, h1⟩ := exists_shrink k
  refine bijective_iff_has_inverse.2 ⟨relativeCohomology.map ℤ ℤ i (collarToCircle k)
    (mapsTo_empty _ _), fun x => ?_, fun x => ?_⟩
  · rw [relativeCohomology.map_map ℤ ℤ i _ _ _ _ x (mapsTo_empty _ _)]
    refine (LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy ℤ ℤ i (f := .id _)
      (g := (circleInCollar k).comp (collarToCircle k)) (mapsTo_empty _ _) (mapsTo_empty _ _)
      H h0 h1 fun _ _ h => h.elim) x).symm.trans ?_
    exact LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ ∅ i _) x
  · rw [relativeCohomology.map_map ℤ ℤ i _ _ _ _ x (mapsTo_empty _ _)]
    refine (LinearMap.congr_fun (relativeCohomology.map_congr ℤ ℤ i _ (mapsTo_empty _ _)
      (collarToCircle_comp k)) x).trans ?_
    exact LinearMap.congr_fun (relativeCohomology.map_id ℤ ℤ ∅ i _) x

/-- The value of a class on a loop depends only on the points of the loop. -/
theorem evalLoop_congr {X : Type*} [TopologicalSpace X] {S : Set X} {x y : X} {γ : Path x x}
    {γ' : Path y y} (h : ∀ t, γ t = γ' t) :
    relativeCohomology.evalLoop ℤ ℤ S γ = relativeCohomology.evalLoop ℤ ℤ S γ' := by
  obtain rfl : x = y := γ.source.symm.trans ((h 0).trans γ'.source)
  rw [show γ = γ' from Path.ext (funext h)]

theorem bijective_evalLoop_circle :
    Bijective (relativeCohomology.evalLoop ℤ ℤ (∅ : Set Circle) (Circle.loop 0 1)) := by
  have h : ∀ x, relativeCohomology.evalLoop ℤ ℤ (∅ : Set Circle) (Circle.loop 0 1) x =
      singularCohomologyOneCircle ℤ ℤ (relativeCohomology.forget ℤ Circle ℤ ∅ 1 x) := fun x => by
    rw [← singularCohomologyB.evalLoop_forget]
    obtain ⟨φ, hφ⟩ := singularCohomologyB.exists_mk_eq (relativeCohomology.forget ℤ Circle ℤ ∅ 1 x)
    rw [← hφ, singularCohomologyOneCircle_mk, singularCohomologyB.evalLoop_mk]
  rw [show ⇑(relativeCohomology.evalLoop ℤ ℤ (∅ : Set Circle) (Circle.loop 0 1)) = _ from funext h]
  exact (singularCohomologyOneCircle ℤ ℤ).bijective.comp
    (relativeCohomology.forget_empty_bijective ℤ ℤ rfl 1)

/-- The classes of a family of closed collars are those of its members. -/
theorem bijective_map_fibreMap {B S : Type} [TopologicalSpace B] [TopologicalSpace S]
    [SimplyConnectedSpace B] (b : B) : ∀ i < 2, Bijective (relativeCohomology.map ℤ ℤ i
      (fibreMap (S := S) b) (mapsTo_empty _ (∅ : Set (B × S)))) :=
  bijective_map_of_isQuis (isQuis_relRestrict_fibre (K := Empty) (H := Unit) (a := fun k => k.elim)
    (fun k => k.elim) (fun k => k.elim) (fun k => k.elim) b (fun _ => by simp) (fun _ => by simp) _)

/-- The value of a class on a circle is that of its restriction. -/
theorem evalLoop_circlePath (b : ExtendedSimplex n)
    (x : relativeCohomology ℤ (ClosedCollar β n k) ℤ ∅ 1) :
    relativeCohomology.evalLoop ℤ ℤ ∅ (circlePath k b) x =
      relativeCohomology.evalLoop ℤ ℤ ∅ (Circle.loop 0 1) (relativeCohomology.map ℤ ℤ 1
        (circleInCollar k) (mapsTo_empty _ ∅) (relativeCohomology.map ℤ ℤ 1 (fibreMap b)
          (mapsTo_empty _ ∅) x)) := by
  rw [relativeCohomology.evalLoop_map, relativeCohomology.evalLoop_map]
  refine LinearMap.congr_fun (evalLoop_congr (γ := circlePath k b) (γ' := ((Circle.loop 0
    1).map (circleInCollar k).continuous).map (fibreMap b).continuous) fun t => Prod.ext rfl
      (Subtype.ext (Subtype.ext ?_))) x
  have h : ((Circle.loop 0 1 t : Circle) : ℂ) =
      Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
    show ((Circle.exp (0 + (1 : ℤ) * t * (2 * Real.pi)) : Circle) : ℂ) = _
    rw [Circle.coe_exp]
    congr 2
    push_cast
    ring
  show !₂[9 + 4 * Real.sin (2 * Real.pi * t), 4 * Real.cos (2 * Real.pi * t)] =
    !₂[(4 * (Circle.loop 0 1 t : ℂ)).im + 9, (4 * (Circle.loop 0 1 t : ℂ)).re]
  rw [h]
  ext i
  fin_cases i <;> simp [Complex.exp_im, Complex.exp_re, add_comm]

/-- A class of degree one of a family of closed collars is determined by its value on a circle,
which can be any integer. -/
theorem bijective_evalLoop_circlePath (b : ExtendedSimplex n) : Bijective
    (relativeCohomology.evalLoop ℤ ℤ (∅ : Set (ExtendedSimplex n × collar _))
      (circlePath k b)) := by
  rw [show ⇑(relativeCohomology.evalLoop ℤ ℤ ∅ (circlePath k b)) = _ from
    funext (evalLoop_circlePath k b)]
  exact bijective_evalLoop_circle.comp ((bijective_map_circleInCollar k 1).comp
    (bijective_map_fibreMap b 1 one_lt_two))

/-- The value of a class on the circle does not depend on the member of the family. -/
theorem evalLoop_circlePath_eq (b b' : ExtendedSimplex n) :
    relativeCohomology.evalLoop ℤ ℤ ∅ (circlePath k b) =
      relativeCohomology.evalLoop ℤ ℤ ∅ (circlePath k b') := by
  refine LinearMap.ext fun x => ?_
  rw [evalLoop_circlePath, evalLoop_circlePath]
  let p := PathConnectedSpace.somePath b b'
  exact congrArg _ (congrArg _ (LinearMap.congr_fun (relativeCohomology.map_eq_of_homotopy ℤ ℤ 1
    (f := fibreMap b) (g := fibreMap b') (mapsTo_empty _ _) (mapsTo_empty _ _)
      ⟨fun q => (p q.1, q.2), by fun_prop⟩ (fun z => Prod.ext p.source rfl)
        (fun z => Prod.ext p.target rfl) fun _ _ h => h.elim) x))

/-- A class of degree zero of a family of closed collars is a multiple of the unit. -/
theorem existsUnique_smul_unitClass
    (x : relativeCohomology ℤ (ClosedCollar β n k) ℤ ∅ 0) :
    ∃! r : ℤ, x = r • relativeCohomology.unitClass ℤ rfl := by
  have h := (bijective_map_circleInCollar k 0).comp
    (bijective_map_fibreMap (Classical.arbitrary (ExtendedSimplex n)) 0 two_pos)
  obtain ⟨r, hr, hu⟩ := relativeCohomology.existsUnique_eq_smul_unitClass ℤ (X := Circle) rfl
    (relativeCohomology.map ℤ ℤ 0 (circleInCollar k) (mapsTo_empty _ _)
      (relativeCohomology.map ℤ ℤ 0 (fibreMap _) (mapsTo_empty _ _) x))
  refine ⟨r, h.1 (hr.trans ?_), fun s hs => hu s ?_⟩
  · simp only [comp_apply, map_smul]
    rfl
  · rw [hs, map_smul, map_smul]
    rfl

/-- The multiplier of the unit class as an isomorphism. -/
theorem exists_collarValue : ∃ f : relativeCohomology ℤ (ClosedCollar β n k) ℤ ∅ 0 ≃ₗ[ℤ] ℤ,
    ∀ x r, x = r • relativeCohomology.unitClass ℤ rfl ↔ f x = r := by
  let f : ℤ ≃ₗ[ℤ] relativeCohomology ℤ (ClosedCollar β n k) ℤ ∅ 0 :=
    .ofBijective (LinearMap.toSpanSingleton ℤ _ (relativeCohomology.unitClass ℤ rfl))
      ⟨fun r s h => (existsUnique_smul_unitClass k _).unique rfl h, fun x =>
        (existsUnique_smul_unitClass k x).exists.imp fun _ h => h.symm⟩
  exact ⟨f.symm, fun x r => f.symm_apply_eq.symm⟩

end FurtherNotions.OpenClosedModuli
