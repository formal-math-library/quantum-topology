/-
The double of a compact Lie group reduced along one factor.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.DoublePair
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.HolonomyVelocity
import Canon.Lemmas.FurtherNotions.ReducedAtlas

/-!
# Conjugacy classes as reductions of the double

The double `G × G` has the moment map `(a b, a⁻¹ b⁻¹)` of `G × G`. Reduced at `f` along the second
factor it is the conjugacy class of `f⁻¹`, embedded by the first component, and the two-form induced
from that of the double is the two-form of the class, which may be degenerate.

## Main results

* `FurtherNotions.ReducedAtlas.exists_homeomorph_reducedSpace_double`: the reduced space.
* `FurtherNotions.ReducedAtlas.isConjugacyClassForm_pullback_doubleForm`: the two-form.
* `FurtherNotions.ReducedAtlas.exists_isReducedAtlas_double`: an atlas with the induced form.
-/

open Set Function
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace FurtherNotions.ReducedAtlas

open LieGroup

section Topological

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G]

/-- **The double reduced along its second factor.** For the action `g • (a, b) = (a g⁻¹, g b)` with
moment map `a⁻¹ b⁻¹`, the reduced space at `f` is the conjugacy class of `f⁻¹`, by the moment map
`a b` of the first factor. -/
theorem exists_homeomorph_reducedSpace_double [act : MulAction G (G × G)]
    (hsmul : ∀ (g : G) (p : G × G), act.toSMul.smul g p = (p.1 * g⁻¹, g * p.2)) (f : G) :
    ∃ e : reducedSpace (fun p : G × G => p.1⁻¹ * p.2⁻¹) f ≃ₜ MulAction.orbit (ConjAct G) f⁻¹,
      ∀ p, (e (Quotient.mk _ p) : G) = p.1.1 * p.1.2 := by
  have hlevel : ∀ p : {p : G × G // p.1⁻¹ * p.2⁻¹ = f}, p.1.2 = f⁻¹ * p.1.1⁻¹ := fun p =>
    eq_inv_mul_of_mul_eq ((congrArg (· * p.1.2) p.2.symm).trans (inv_mul_cancel_right _ _))
  have hmem : ∀ p : {p : G × G // p.1⁻¹ * p.2⁻¹ = f},
      p.1.1 * p.1.2 ∈ MulAction.orbit (ConjAct G) f⁻¹ := fun p =>
    ⟨ConjAct.toConjAct p.1.1, by rw [hlevel]; simp [ConjAct.smul_def, mul_assoc]⟩
  let F : reducedSpace (fun p : G × G => p.1⁻¹ * p.2⁻¹) f → MulAction.orbit (ConjAct G) f⁻¹ :=
    Quotient.lift (fun p => ⟨p.1.1 * p.1.2, hmem p⟩) fun p q h => Subtype.ext (by
      obtain ⟨⟨g, hgf⟩, hg⟩ := h
      have hg' : act.toSMul.smul g q.1 = p.1 := hg
      show p.1.1 * p.1.2 = q.1.1 * q.1.2
      rw [← hg', hsmul]
      group)
  have hF : Continuous F := continuous_quot_lift _ (Continuous.subtype_mk (by fun_prop) _)
  have hbij : Function.Bijective F := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · induction x using Quotient.ind with | _ p => ?_
      induction y using Quotient.ind with | _ q => ?_
      have h' : p.1.1 * p.1.2 = q.1.1 * q.1.2 := congrArg Subtype.val h
      refine Quotient.sound ⟨⟨p.1.1⁻¹ * q.1.1, Subgroup.mem_centralizer_singleton_iff.2 ?_⟩, ?_⟩
      · calc p.1.1⁻¹ * q.1.1 * f = p.1.1⁻¹ * q.1.1 * (q.1.1⁻¹ * q.1.2⁻¹) :=
              congrArg (p.1.1⁻¹ * q.1.1 * ·) q.2.symm
          _ = p.1.1⁻¹ * (q.1.1 * q.1.2)⁻¹ * q.1.1 := by group
          _ = p.1.1⁻¹ * p.1.2⁻¹ * (p.1.1⁻¹ * q.1.1) := by rw [← h']; group
          _ = f * (p.1.1⁻¹ * q.1.1) := congrArg (· * (p.1.1⁻¹ * q.1.1)) p.2
      · show act.toSMul.smul (p.1.1⁻¹ * q.1.1) q.1 = p.1
        rw [hsmul]
        exact Prod.ext (by simp) (by rw [mul_assoc, ← h', inv_mul_cancel_left])
    · obtain ⟨k, hk⟩ := y.2
      refine ⟨Quotient.mk _ ⟨(ConjAct.ofConjAct k, f⁻¹ * (ConjAct.ofConjAct k)⁻¹), by simp⟩,
        Subtype.ext ?_⟩
      rw [← hk]
      simp [F, ConjAct.smul_def, mul_assoc]
  have : CompactSpace {p : G × G // p.1⁻¹ * p.2⁻¹ = f} :=
    isCompact_iff_compactSpace.1 (isClosed_eq (continuous_fst.inv.mul continuous_snd.inv)
      continuous_const).isCompact
  have : CompactSpace (reducedSpace (fun p : G × G => p.1⁻¹ * p.2⁻¹) f) := Quotient.compactSpace
  exact ⟨hF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hbij), fun _ => rfl⟩

end Topological

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G] (m : OrthogonalStructure I G)
  {F K : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {L : ModelWithCorners ℝ F K} {W : Type v} [TopologicalSpace W] [ChartedSpace K W]

omit [FiniteDimensional ℝ E] in
/-- The adjoint actions of `a` and `b` when `a⁻¹ b⁻¹ = f`. -/
theorem adjointEquiv_adjointEquiv_of_level {a b f : G} (hf : a⁻¹ * b⁻¹ = f) (z : E) :
    adjointEquiv I b (adjointEquiv I a z) = (adjointEquiv I f).symm z :=
  (adjointRep_mul b a z).symm.trans
    (congrArg (fun g : G => adjointRep I g z) (by rw [← hf, mul_inv_rev, inv_inv, inv_inv]))

omit [FiniteDimensional ℝ E] in
/-- On a level set of `a⁻¹ b⁻¹` the velocity of `a` determines that of `b`. -/
theorem momentDeriv_snd_of_level {f : G} {h : W → G × G} (hh : MDifferentiable L (I.prod I) h)
    (hf : ∀ w, (h w).1⁻¹ * (h w).2⁻¹ = f) (w : W) (t : TangentSpace L w) :
    momentDeriv I L (fun w => (h w).2) w t =
      -adjointEquiv I (h w).1 (momentDeriv I L (fun w => (h w).1) w t) := by
  have h₁ : MDifferentiableAt L I (fun w => (h w).1) w :=
    (mdifferentiableAt_fst (I := I) (I' := I)).comp w (hh w)
  have h₂ : MDifferentiableAt L I (fun w => (h w).2) w :=
    (mdifferentiableAt_snd (I := I) (I' := I)).comp w (hh w)
  have hi : ∀ {k : W → G}, MDifferentiableAt L I k w →
      MDifferentiableAt L I (fun w => (k w)⁻¹) w := fun hk =>
    ((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)).comp w hk
  let A : E ≃ₗ[ℝ] E := adjointEquiv I (h w).1
  let B : E ≃ₗ[ℝ] E := adjointEquiv I (h w).2
  let α : E := momentDeriv I L (fun w => (h w).1) w t
  let β : E := momentDeriv I L (fun w => (h w).2) w t
  have h0 := momentDeriv_mul (hi h₁) (hi h₂) t
  rw [show (fun y => (h y).1⁻¹ * (h y).2⁻¹) = fun _ => f from funext hf, momentDeriv_const,
    momentDeriv_inv h₁, momentDeriv_inv h₂] at h0
  have h1 : (adjointEquiv I (h w).2⁻¹).symm (-A α) = B (-A α) :=
    congrArg (fun g : G => adjointRep I g (-A α)) (inv_inv _)
  have h2 : B (-A α - β) = 0 := by
    rw [map_sub, sub_eq_add_neg, ← h1]
    exact h0.symm
  exact (sub_eq_zero.1 (B.map_eq_zero_iff.1 h2)).symm

/-- The form of the double on a level set of `a⁻¹ b⁻¹`, by the velocities of `a`. -/
theorem pullback_doubleForm_of_level {f : G} {h : W → G × G}
    (hh : MDifferentiable L (I.prod I) h) (hf : ∀ w, (h w).1⁻¹ * (h w).2⁻¹ = f) (w : W)
    (u v : TangentSpace L w) :
    Manifold.pullback L (I.prod I) h m.doubleForm w ![u, v] =
      2⁻¹ * (m.bilin (momentDeriv I L (fun w => (h w).1) w v)
          ((adjointEquiv I f).symm (momentDeriv I L (fun w => (h w).1) w u)) -
        m.bilin (momentDeriv I L (fun w => (h w).1) w u)
          ((adjointEquiv I f).symm (momentDeriv I L (fun w => (h w).1) w v))) := by
  let A : E ≃ₗ[ℝ] E := adjointEquiv I (h w).1
  let B : E ≃ₗ[ℝ] E := adjointEquiv I (h w).2
  let α (t : TangentSpace L w) : E := momentDeriv I L (fun w => (h w).1) w t
  have hα : ∀ t, momentDeriv I (I.prod I) Prod.fst (h w) (mfderiv L (I.prod I) h w t) = α t :=
    fun t => (momentDeriv_comp mdifferentiableAt_fst (hh w) t).symm
  have hβ : ∀ t, momentDeriv I (I.prod I) Prod.snd (h w) (mfderiv L (I.prod I) h w t) =
      -A (α t) := fun t =>
    (momentDeriv_comp mdifferentiableAt_snd (hh w) t).symm.trans
      (momentDeriv_snd_of_level hh hf w t)
  have hBA : ∀ z : E, B (A z) = (adjointEquiv I f).symm z :=
    adjointEquiv_adjointEquiv_of_level (hf w)
  have hform : Manifold.pullback L (I.prod I) h m.doubleForm w ![u, v] =
      (m.doubleForm (h w)).toBilin (mfderiv L (I.prod I) h w u) (mfderiv L (I.prod I) h w v) := by
    rw [Manifold.pullback_apply]
    exact congrArg (m.doubleForm (h w)) (funext fun i => by fin_cases i <;> rfl)
  rw [hform, doubleForm_toBilin, hα, hα, hβ, hβ]
  show 2⁻¹ * (m.bilin (α u) (B (-A (α v))) - m.bilin (α v) (B (-A (α u))) +
    (m.bilin (A (α u)) (-A (α v)) - m.bilin (A (α v)) (-A (α u)))) =
      2⁻¹ * (m.bilin (α v) ((adjointEquiv I f).symm (α u)) -
        m.bilin (α u) ((adjointEquiv I f).symm (α v)))
  simp only [map_neg, hBA, m.bilin_comm (A (α v)) (A (α u))]
  ring

/-- On a level set of the moment map `a⁻¹ b⁻¹` the form of the double is the form of a conjugacy
class, by the moment map `a b` of the other factor. -/
theorem isConjugacyClassForm_pullback_doubleForm {f : G} {h : W → G × G}
    (hh : MDifferentiable L (I.prod I) h) (hf : ∀ w, (h w).1⁻¹ * (h w).2⁻¹ = f) :
    m.IsConjugacyClassForm L (fun w => (h w).1 * (h w).2)
      (Manifold.pullback L (I.prod I) h m.doubleForm) := by
  intro w u v ξ η hξ hη
  have h₁ : MDifferentiableAt L I (fun w => (h w).1) w :=
    (mdifferentiableAt_fst (I := I) (I' := I)).comp w (hh w)
  have h₂ : MDifferentiableAt L I (fun w => (h w).2) w :=
    (mdifferentiableAt_snd (I := I) (I' := I)).comp w (hh w)
  let A : E ≃ₗ[ℝ] E := adjointEquiv I (h w).1
  let B : E ≃ₗ[ℝ] E := adjointEquiv I (h w).2
  let C : E ≃ₗ[ℝ] E := adjointEquiv I ((h w).1 * (h w).2)
  have hC : ∀ z, C z = A (B z) := fun z => adjointRep_mul _ _ z
  let α := momentDeriv I L (fun w => (h w).1) w
  have hfix : ∀ (t : TangentSpace L w) (ζ : E),
      (mfderiv L I (fun w => (h w).1 * (h w).2) w t : E) =
        mfderiv I I (fun g : G => g * ((h w).1 * (h w).2) * g⁻¹) 1 ζ →
      C (ζ - A (α t)) = ζ - A (α t) := fun t ζ hζ => by
    have h0 := (rightMomentDeriv_comp (Φ := id) (f := fun w => (h w).1 * (h w).2)
      mdifferentiableAt_id (((contMDiff_mul I ∞).mdifferentiableAt (by simp)).comp w
        (h₁.prodMk h₂)) t).trans ((congrArg (rightMomentDeriv I I (id : G → G) _) hζ).trans
          (rightMomentDeriv_conj _ ζ))
    have h1 : A (α t) + A (B (momentDeriv I L (fun w => (h w).2) w t)) = ζ - C ζ :=
      (rightMomentDeriv_mul h₁ h₂ t).symm.trans h0
    rw [momentDeriv_snd_of_level hh hf, map_neg, map_neg, ← hC, ← sub_eq_add_neg] at h1
    rw [map_sub, sub_eq_sub_iff_add_eq_add, add_comm (C ζ), ← sub_eq_sub_iff_add_eq_add]
    exact h1
  have key : ∀ x y x' y' : E, C (x - x') = x - x' → C (y - y') = y - y' →
      m.bilin (C x) y - m.bilin (C y) x = m.bilin (C x') y' - m.bilin (C y') x' := by
    have h0 : ∀ z y : E, C z = z → m.bilin (C z) y - m.bilin (C y) z = 0 := fun z y hz =>
      QuasiHamiltonian.skew_eq_zero m.bilin_comm (m.bilin_adjointEquiv _)
        (sub_eq_zero.2 (C.symm_apply_eq.2 hz.symm)) y
    intro x y x' y' hx hy
    have h1 := h0 _ y hx
    have h2 := h0 _ x' hy
    simp only [map_sub, LinearMap.sub_apply] at h1 h2
    linarith
  have h3 := key ξ η (A (α u)) (A (α v)) (hfix u ξ hξ) (hfix v η hη)
  have h4 : ∀ x y : E, m.bilin (C (A x)) (A y) = m.bilin y ((adjointEquiv I f).symm x) :=
    fun x y => by
      rw [hC, m.bilin_adjointEquiv, m.bilin_comm]
      exact congrArg (m.bilin y) (adjointEquiv_adjointEquiv_of_level (hf w) x)
  rw [h4, h4] at h3
  rw [pullback_doubleForm_of_level m hh hf, one_div]
  exact congrArg (2⁻¹ * ·) h3.symm

/-- If `f²` is central the form vanishes on the level set. -/
theorem pullback_doubleForm_eq_zero {f : G} (hf2 : ∀ g, f * f * g = g * (f * f)) {h : W → G × G}
    (hh : MDifferentiable L (I.prod I) h) (hf : ∀ w, (h w).1⁻¹ * (h w).2⁻¹ = f) :
    Manifold.pullback L (I.prod I) h m.doubleForm = 0 := by
  have hinv : ∀ z : E, (adjointEquiv I f).symm z = adjointEquiv I f z := fun z => by
    have h1 : adjointRep I (f * f) z = z := by
      unfold adjointRep
      rw [show (fun A : G => f * f * A * (f * f)⁻¹) = id from
        funext fun A => by rw [hf2, mul_inv_cancel_right, id_eq], mfderiv_id]
      rfl
    rw [LinearEquiv.symm_apply_eq]
    exact h1.symm.trans (adjointRep_mul f f z)
  have hsymm : ∀ x y : E, m.bilin x ((adjointEquiv I f).symm y) =
      m.bilin y ((adjointEquiv I f).symm x) := fun x y => by
    rw [← m.bilin_adjointEquiv f, LinearEquiv.apply_symm_apply, ← hinv, m.bilin_comm]
  funext w
  ext v
  rw [show v = ![v 0, v 1] from funext fun i => by fin_cases i <;> rfl,
    pullback_doubleForm_of_level m hh hf, hsymm, sub_self, mul_zero]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Tangent vectors of `G × G` with the same Maurer–Cartan coordinates are equal. -/
theorem eq_of_momentDeriv_eq {x : G × G} {u v : TangentSpace (I.prod I) x}
    (h₁ : momentDeriv I (I.prod I) Prod.fst x u = momentDeriv I (I.prod I) Prod.fst x v)
    (h₂ : momentDeriv I (I.prod I) Prod.snd x u = momentDeriv I (I.prod I) Prod.snd x v) :
    u = v := by
  have h₁' := (bijective_mfderiv_inv_mul x.1).1 h₁
  have h₂' := (bijective_mfderiv_inv_mul x.2).1 h₂
  rw [mfderiv_fst] at h₁'
  rw [mfderiv_snd] at h₂'
  exact Prod.ext h₁' h₂'

omit [FiniteDimensional ℝ E] in
/-- The velocity of `g ↦ g b` at the identity. -/
theorem momentDeriv_mul_const (b : G) (ξ : E) :
    momentDeriv I I (fun g : G => g * b) 1 ξ = (adjointEquiv I b).symm ξ := by
  have hid : momentDeriv I I (id : G → G) 1 ξ = ξ :=
    (momentDeriv_eq_mfderiv mdifferentiableAt_id _).trans (by
      rw [show (fun y : G => (id 1)⁻¹ * id y) = id from funext fun y => by simp, mfderiv_id]
      rfl)
  have h := momentDeriv_mul (I := I) (J := I) (Φ := id) (Ψ := fun _ : G => b) (x := 1)
    mdifferentiableAt_id mdifferentiableAt_const ξ
  exact h.trans ((congrArg₂ (fun y z : E => (adjointEquiv I b).symm y + z) hid
    (momentDeriv_const b 1 ξ)).trans (add_zero _))

omit [FiniteDimensional ℝ E] in
/-- The velocity of `g ↦ a g⁻¹` at the identity. -/
theorem momentDeriv_const_mul_inv (a : G) (ξ : E) :
    momentDeriv I I (fun g : G => a * g⁻¹) 1 ξ = -ξ := by
  have h := momentDeriv_inv (I := I) (J := I) (Φ := fun g : G => g * a⁻¹) (x := 1)
    (((contMDiff_id (n := ∞)).mul contMDiff_const).mdifferentiableAt (by simp)) ξ
  rw [show (fun g : G => (g * a⁻¹)⁻¹) = fun g => a * g⁻¹ from funext fun g => by simp] at h
  refine h.trans (congrArg Neg.neg ?_)
  refine (congrArg (adjointEquiv I (1 * a⁻¹)) (momentDeriv_mul_const a⁻¹ ξ)).trans ?_
  rw [one_mul]
  exact (adjointEquiv I a⁻¹).apply_symm_apply ξ

omit [FiniteDimensional ℝ E] in
/-- A map to a level set of `a⁻¹ b⁻¹` whose velocity is killed by `a b` moves along an orbit of the
centraliser. -/
theorem exists_generatingVectorField_eq [act : MulAction G (G × G)]
    (hsmul : ∀ (g : G) (p : G × G), act.toSMul.smul g p = (p.1 * g⁻¹, g * p.2)) {f : G}
    {h : W → G × G} (hh : MDifferentiable L (I.prod I) h) (hf : ∀ w, (h w).1⁻¹ * (h w).2⁻¹ = f)
    {w : W} {t : TangentSpace L w}
    (ht : mfderiv L I (fun w => (h w).1 * (h w).2) w t = 0) :
    ∃ ξ : E, adjointRep I f ξ = ξ ∧
      mfderiv L (I.prod I) h w t = generatingVectorField I (I.prod I) (G := G) ξ (h w) := by
  have h₁ : MDifferentiableAt L I (fun w => (h w).1) w :=
    (mdifferentiableAt_fst (I := I) (I' := I)).comp w (hh w)
  have h₂ : MDifferentiableAt L I (fun w => (h w).2) w :=
    (mdifferentiableAt_snd (I := I) (I' := I)).comp w (hh w)
  let A : E ≃ₗ[ℝ] E := adjointEquiv I (h w).1
  let B : E ≃ₗ[ℝ] E := adjointEquiv I (h w).2
  let α : E := momentDeriv I L (fun w => (h w).1) w t
  let β : E := momentDeriv I L (fun w => (h w).2) w t
  have hβ : β = -A α := momentDeriv_snd_of_level hh hf w t
  have hα : A α = B.symm α := by
    have h0 : momentDeriv I L (fun w => (h w).1 * (h w).2) w t = 0 :=
      (congrArg (mfderiv I I (fun k : G => ((h w).1 * (h w).2)⁻¹ * k) ((h w).1 * (h w).2)) ht).trans
        (map_zero _)
    have h1 : B.symm α + β = 0 := (momentDeriv_mul h₁ h₂ t).symm.trans h0
    rw [hβ, ← sub_eq_add_neg] at h1
    exact (sub_eq_zero.1 h1).symm
  have hact : ∀ ξ : E, (generatingVectorField I (I.prod I) (G := G) ξ (h w) : E × E) =
      mfderiv I (I.prod I) (fun g : G => ((h w).1 * g⁻¹, g * (h w).2)) 1 ξ := fun ξ =>
    congrArg (fun φ : G → G × G => (mfderiv I (I.prod I) φ 1 ξ : E × E))
      (funext fun g => hsmul g (h w))
  have hd : MDifferentiableAt I (I.prod I) (fun g : G => ((h w).1 * g⁻¹, g * (h w).2)) 1 :=
    ((contMDiff_const.mul (contMDiff_id (n := ∞)).inv).prodMk
      (contMDiff_id.mul contMDiff_const)).mdifferentiableAt (by simp)
  have hcomp : ∀ (π : G × G → G) (x : G × G) (ξ : E), MDifferentiableAt (I.prod I) I π x →
      ((h w).1 * (1 : G)⁻¹, 1 * (h w).2) = x → momentDeriv I (I.prod I) π x
        (mfderiv I (I.prod I) (fun g : G => ((h w).1 * g⁻¹, g * (h w).2)) 1 ξ : E × E) =
      momentDeriv I I (fun g : G => π ((h w).1 * g⁻¹, g * (h w).2)) 1 ξ := by
    rintro π _ ξ hπ rfl
    exact (momentDeriv_comp (f := fun g : G => ((h w).1 * g⁻¹, g * (h w).2)) hπ hd ξ).symm
  have hx : ((h w).1 * (1 : G)⁻¹, 1 * (h w).2) = h w := by simp
  refine ⟨-α, ?_, eq_of_momentDeriv_eq ?_ ?_⟩
  · show adjointEquiv I f (-α) = -α
    have h0 : adjointEquiv I f α = A.symm (B.symm α) := by
      rw [← hf w]
      exact adjointRep_mul _ _ _
    rw [map_neg, h0, ← hα, A.symm_apply_apply]
  · exact (momentDeriv_comp mdifferentiableAt_fst (hh w) t).symm.trans
      ((neg_neg α).symm.trans (((congrArg (momentDeriv I (I.prod I) Prod.fst (h w)) (hact _)).trans
        ((hcomp _ _ _ mdifferentiableAt_fst hx).trans (momentDeriv_const_mul_inv _ _))).symm))
  · refine (momentDeriv_comp mdifferentiableAt_snd (hh w) t).symm.trans
      (Eq.trans ?_ ((congrArg (momentDeriv I (I.prod I) Prod.snd (h w)) (hact _)).trans
        ((hcomp _ _ _ mdifferentiableAt_snd hx).trans (momentDeriv_mul_const _ _))).symm)
    exact hβ.trans ((congrArg Neg.neg hα).trans (map_neg B.symm α).symm)

/-- **A conjugacy class by reduction.** The double reduced at `f` along its second factor is the
class of `f⁻¹`: it has an atlas with the induced form whose charts are immersed in `G` and carry the
two-form of the class, which vanishes if `f²` is central. -/
theorem exists_isReducedAtlas_double [I.Boundaryless] [T2Space G] [CompactSpace G]
    (hm : ∀ X, X ≠ 0 → 0 < m.form X X) [act : MulAction G (G × G)]
    (hsmul : ∀ (g : G) (p : G × G), act.toSMul.smul g p = (p.1 * g⁻¹, g * p.2)) (f : G) :
    ∃ (n : ℕ)
      (𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace (fun p : G × G => p.1⁻¹ * p.2⁻¹) f)))
      (τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ)
      (e : reducedSpace (fun p : G × G => p.1⁻¹ * p.2⁻¹) f ≃ₜ MulAction.orbit (ConjAct G) f⁻¹),
      IsReducedAtlas (I.prod I) (fun p : G × G => p.1⁻¹ * p.2⁻¹) f m.doubleForm τ ∧
      (∀ p, (e (Quotient.mk _ p) : G) = p.1.1 * p.1.2) ∧
      ∀ c : 𝒜, ContMDiff (𝓡 n) I ∞ (fun w => (e (c.1.proj w) : G)) ∧
        (∀ w v, mfderiv (𝓡 n) I (fun w => (e (c.1.proj w) : G)) w v = 0 → v = 0) ∧
        m.IsConjugacyClassForm (𝓡 n) (fun w => (e (c.1.proj w) : G)) (τ c) ∧
        ((∀ g, f * f * g = g * (f * f)) → τ c = 0) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨e, he⟩ := exists_homeomorph_reducedSpace_double hsmul f
  have hact : ∀ (g : G) (p : G × G),
      act.toSMul.smul g p = (doublePairAction G).toSMul.smul (1, g) p := fun g p =>
    (hsmul g p).trans (Prod.ext (congrArg (· * g⁻¹) (one_mul p.1).symm)
      ((mul_one (g * p.2)).symm.trans (congrArg (g * p.2 * ·) inv_one.symm)))
  have hinr : ContMDiff I (I.prod I) ∞ (MonoidHom.inr G G) :=
    contMDiff_const.prodMk contMDiff_id
  let _ : SMul G (G × G) := act.toSMul
  have hs : ContMDiffSMul I (I.prod I) ∞ G (G × G) := by
    let act₂ : MulAction (G × G) (G × G) := doublePairAction G
    let _ : SMul (G × G) (G × G) := act₂.toSMul
    exact ⟨((isQuasiHamiltonian_doubleForm m hm).contMDiffSMul.contMDiff_smul.comp
      ((hinr.comp contMDiff_fst).prodMk contMDiff_snd)).congr fun p => hact p.1 p.2⟩
  have hΦs : ∀ (g : G) (x : G × G), (g • x).1⁻¹ * (g • x).2⁻¹ = g * (x.1⁻¹ * x.2⁻¹) * g⁻¹ :=
    fun g x => by
      rw [show g • x = (x.1 * g⁻¹, g * x.2) from hsmul g x]
      group
  obtain ⟨n, 𝒜, τ, hA⟩ : ∃ (n : ℕ)
      (𝒜 : Set (TopologicalOrbifold.Chart n (reducedSpace (fun p : G × G => p.1⁻¹ * p.2⁻¹) f)))
      (τ : (c : 𝒜) → (w : c.1.cover) → TangentSpace (𝓡 n) w [⋀^Fin 2]→L[ℝ] ℝ),
      IsReducedAtlas (I.prod I) (fun p : G × G => p.1⁻¹ * p.2⁻¹) f m.doubleForm τ := by
    let act₂ : MulAction (G × G) (G × G) := doublePairAction G
    let _ : SMul (G × G) (G × G) := act₂.toSMul
    have h := isQuasiHamiltonian_doubleForm m hm
    have hcs := h.contMDiffSMul
    have hv : ∀ (x : G × G) (ξ : E), infinitesimalAt (G := G) I (I.prod I) x ξ =
        infinitesimalAt (G := G × G) (I.prod I) (I.prod I) x ((0, ξ) : E × E) := fun x ξ => by
      refine (congrArg (fun φ : G → G × G => mfderiv I (I.prod I) φ 1 ξ)
        (funext fun g => hact g x)).trans ?_
      refine (generatingVectorField_compHom (I' := I.prod I) (MonoidHom.inr G G)
        (hinr.mdifferentiableAt (by simp)) ξ x).trans
          (congrArg (infinitesimalAt (G := G × G) (I.prod I) (I.prod I) x) ?_)
      exact DFunLike.congr_fun
        ((hasMFDerivAt_const (1 : G) 1).prodMk (hasMFDerivAt_id (1 : G))).mfderiv ξ
    refine (exists_isReducedAtlas_of_moment (Φ := fun p : G × G => p.1⁻¹ * p.2⁻¹) m hm
      h.isSmoothForm (fun g => ?_) (contMDiff_fst.inv.mul contMDiff_snd.inv) hΦs
      (fun x ξ v => ?_) fun x _ _ => ?_).imp
        fun _ => Exists.imp fun _ => Exists.imp fun _ => And.left
    · rw [show (fun p : G × G => g • p) = fun p => ((1, g) : G × G) • p from funext (hact g)]
      exact h.pullback_smul (1, g)
    · have hd₁ : MDifferentiableAt (I.prod I) I (fun p : G × G => p.1 * p.2) x :=
        ((contMDiff_fst (n := ∞)).mul contMDiff_snd).mdifferentiableAt (by simp)
      have hd₂ : MDifferentiableAt (I.prod I) I (fun p : G × G => p.1⁻¹ * p.2⁻¹) x :=
        ((contMDiff_fst (n := ∞)).inv.mul contMDiff_snd.inv).mdifferentiableAt (by simp)
      rw [hv, h.moment, momentDeriv_prodMk hd₁ hd₂, adjointEquiv_prod,
        OrthogonalStructure.bilin_prod]
      simp
    · let φ : G × G → G := fun p => p.1⁻¹ * p.2⁻¹
      let σ : G → G × G := fun y => (x.1, y⁻¹ * x.1⁻¹)
      have hφ : MDifferentiableAt (I.prod I) I φ x :=
        ((contMDiff_fst (n := ∞)).inv.mul contMDiff_snd.inv).mdifferentiableAt (by simp)
      have hσ : MDifferentiableAt I (I.prod I) σ (φ x) :=
        (contMDiff_const.prodMk ((contMDiff_id (n := ∞)).inv.mul contMDiff_const)).mdifferentiableAt
          (by simp)
      refine ⟨hφ, fun u => ⟨mfderiv I (I.prod I) σ (φ x) u, ?_⟩⟩
      have h1 := mfderiv_comp_apply_of_eq (g := φ) (f := σ) (φ x) hφ hσ
        (Prod.ext rfl (by simp [σ, φ])) u
      rw [show φ ∘ σ = id from funext fun y => by simp [σ, φ], mfderiv_id] at h1
      exact h1.symm
  refine ⟨n, 𝒜, τ, e, hA, he, fun c => ?_⟩
  obtain ⟨h, hh, hπ, -⟩ := hA.exists_lift c c.2
  have hψ : (fun w => (e (c.1.proj w) : G)) = fun w => (h w).1.1 * (h w).1.2 := funext fun w => by
    rw [← hπ w, he]
  rw [hψ, hA.eq_pullback c h hh hπ]
  have hd : MDifferentiable (𝓡 n) (I.prod I) fun w => (h w).1 := hh.mdifferentiable (by simp)
  refine ⟨(contMDiff_fst.comp hh).mul (contMDiff_snd.comp hh), fun w v hv => ?_,
    isConjugacyClassForm_pullback_doubleForm m hd fun w => (h w).2,
    fun hf2 => pullback_doubleForm_eq_zero m hf2 hd fun w => (h w).2⟩
  obtain ⟨ξ, hξ, hvξ⟩ := exists_generatingVectorField_eq hsmul hd (fun w => (h w).2) hv
  exact eq_zero_of_mfderiv_eq_generatingVectorField hΦs hA c.2 hh hπ hξ hvξ

end FurtherNotions.ReducedAtlas

end
