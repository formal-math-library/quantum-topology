/-
The algebra maps from the regular functions on a part of a nodal Riemann surface.
-/
import Canon.Lemmas.GromovWitten.PointSurface.FiniteGluing

/-!
# Points of the curve of a nodal Riemann surface

The curve of a nodal Riemann surface is glued from the regular functions on two parts of it.  The
maps from these algebras to the complex numbers are the values at the points of the part.

## Main results

* `GromovWitten.LineCoordinate.exists_eq_evalRegular`: the algebra maps are the values.
-/

open Set StableMappingClass.Moduli
open scoped Manifold

namespace GromovWitten.LineCoordinate

variable {n : ℕ} {N : NodalCurve n} (c : LineCoordinate N) {i : Fin 2}

/-- **The algebra maps from the regular functions on a part** are the values at its points. -/
theorem exists_eq_evalRegular (φ : regularFunctions N (c.part i) →ₐ[ℂ] ℂ) :
    ∃ x, φ = evalRegular x := by
  classical
  by_contra! hφ
  let h : regularFunctions N (c.part i) := ⟨fun x => c.coord i x, c.coord_mem i⟩
  let u := h - algebraMap ℂ _ (φ h)
  have hV : RiemannSurface.MeromorphicOn (fun x => c.coord i x - φ h) univ := fun x hx =>
    (c.meromorphicOn i x hx).sub (MeromorphicAt.const _ _)
  have hu (x : c.part i) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x => c.coord i x - φ h) x.1 ∧
      c.coord i x - φ h = u.1 x := ⟨(c.mdifferentiableAt x.2).sub mdifferentiableAt_const, rfl⟩
  have hne (x) : RiemannSurface.order (fun x => c.coord i x - φ h) x ≠ ⊤ := fun hx => by
    obtain ⟨y, hy, hy'⟩ := c.exists_order_neg i x
    have h1 := meromorphicOrderAt_add (hV y trivial) (MeromorphicAt.const (φ h) _)
    rw [show meromorphicOrderAt _ _ = ⊤ from order_eq_top_of_mem_connectedComponent hV hx hy,
      min_eq_right le_top] at h1
    refine hy'.not_ge ((analyticAt_const.meromorphicOrderAt_nonneg.trans h1).trans_eq ?_)
    exact congrArg (meromorphicOrderAt · _) (funext fun z => sub_add_cancel _ _)
  have hZ : {x | u.1 x = 0}.Finite := by
    refine .of_finite_image (f := Subtype.val) ((finite_setOf_order_ne_zero hV hne).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨x, hx, rfl⟩
    exact ((hV.order_pos_iff (hu x).1).2 ((hu x).2.trans hx)).ne'
  have hW (x : c.part i) : ∃ w : regularFunctions N (c.part i), w.1 x = 0 ∧ φ w ≠ 0 := by
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (hφ x)
    refine ⟨v - algebraMap ℂ _ (v.1 x), sub_self _, ?_⟩
    rw [map_sub, AlgHom.commutes]
    exact sub_ne_zero.2 hv
  choose W hW hW' using hW
  let w := ∏ x ∈ hZ.toFinset, W x
  have hw (x) (hx : u.1 x = 0) : w.1 x = 0 := by
    refine (map_prod (evalRegular x) W hZ.toFinset).trans ?_
    exact Finset.prod_eq_zero (hZ.mem_toFinset.2 hx) (hW x)
  obtain ⟨F, hF, hFw⟩ := w.2.1
  have hV' : RiemannSurface.MeromorphicOn (fun x => c.coord i x - φ h)⁻¹ univ :=
    fun x hx => (hV x hx).inv
  obtain ⟨k, hk⟩ := hF.exists_order_pow_mul_pos hV'
  obtain ⟨g, hg⟩ := exists_eq_mul_of_order_pos (f := w ^ (k + 1)) (F := F ^ (k + 1))
    (fun x hx => (hF x hx).pow _) (fun x => ⟨(hFw x).1.pow _, congrArg (· ^ (k + 1)) (hFw x).2⟩)
      hV hu fun x hx => by
    refine ⟨(congrArg (· ^ (k + 1)) (hw x hx)).trans (zero_pow k.succ_ne_zero), ?_⟩
    have h1 := (hF.order_pos_iff (hFw x).1).2 ((hFw x).2.trans (hw x hx))
    rw [pow_succ', mul_assoc]
    exact ((hk x h1).trans_le (le_add_of_nonneg_left h1.le)).trans_eq (meromorphicOrderAt_mul
      (hF x trivial) (((hF x trivial).pow k).mul (hV' x trivial))).symm
  refine pow_ne_zero (k + 1) (Finset.prod_ne_zero_iff.2 fun x (_ : x ∈ hZ.toFinset) => hW' x) ?_
  rw [← map_prod, ← map_pow, hg, map_mul, map_sub, AlgHom.commutes]
  exact mul_eq_zero_of_left (sub_self _) _

end GromovWitten.LineCoordinate
