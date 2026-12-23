import Canon.DerivedGeometry.DG.Perfect
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy

/-!
# The supertrace of a finite semifree module

Over an algebra in degree zero an endomorphism of a finite semifree module has a supertrace.  It
vanishes on maps that are homotopic to zero and does not depend on the order of a composite.  So
if a module with a finite resolution is a retract of a finite module up to homotopy, the supertrace
of the retraction is the Euler characteristic of the resolution.

## Main results

* `FurtherNotions.Supertrace.supertrace_comp`: composites.
* `FurtherNotions.Supertrace.supertrace_eq_zero`: maps homotopic to zero.
* `FurtherNotions.Supertrace.supertrace_eq_of_isSemifreeResolution`: retracts with finite resolution.
-/

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.DGModule

namespace FurtherNotions.Supertrace

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k}

/-- An algebra in degree zero has no other elements. -/
theorem eq_zero_of_mem_deg (hA : ∀ a, a ∈ A.deg 0) {n : ℤ} (hn : n ≠ 0) {a : A.carrier}
    (ha : a ∈ A.deg n) : a = 0 := by
  rw [← DirectSum.decompose_of_mem_same A.deg (hA a)]
  exact DirectSum.decompose_of_mem_ne A.deg ha hn

/-- Maps of any degree are linear over an algebra in degree zero. -/
theorem map_smul_of_forall_mem (hA : ∀ a, a ∈ A.deg 0) {M N : DGModule A} {n : ℤ}
    {f : M.carrier →+ N.carrier} (hf : f ∈ gradedHom M N n) (a : A.carrier) (x : M.carrier) :
    f (a • x) = a • f x := by
  refine (hf.2 (hA a) x).trans ?_
  rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_smul]

/-- Over an algebra in degree zero the differential is a map of degree `-1`. -/
theorem d_mem_gradedHom (hA : ∀ a, a ∈ A.deg 0) (M : DGModule A) :
    M.d ∈ gradedHom M M (-1) := by
  refine ⟨fun hx => M.d_mem hx, fun {e a} ha x => ?_⟩
  rw [M.d_smul x ha, eq_zero_of_mem_deg hA (by decide) (A.d_mem (hA a)), zero_smul, zero_add,
    neg_one_mul, Int.negOnePow_neg]

/-- The coefficient of a generator. -/
noncomputable def coeff {F : SemifreeModule A} (b : F.basis) : F.toDGModule.carrier →+ A.carrier :=
  Finsupp.applyAddHom b

theorem coeff_smul {F : SemifreeModule A} (b : F.basis) (a : A.carrier) (x : F.toDGModule.carrier) :
    coeff b (a • x) = a * coeff b x := rfl

variable {F G : SemifreeModule A} [Fintype F.basis] [Fintype G.basis]

/-- The value of a map at an element of a finite module. -/
theorem apply_eq_sum (hA : ∀ a, a ∈ A.deg 0) {N : DGModule A} {n : ℤ}
    {f : F.toDGModule.carrier →+ N.carrier}
    (hf : f ∈ gradedHom F.toDGModule N n) (x : F.toDGModule.carrier) :
    f x = ∑ b, coeff b x • f (F.gen b).val := by
  classical
  have h : ∑ b, coeff b x • (F.gen b).val = x := by
    refine Eq.trans ?_ (Finsupp.univ_sum_single (show F.basis →₀ A.carrier from x))
    exact Finset.sum_congr rfl fun b _ => (Finsupp.smul_single (coeff b x) b 1).trans
      (congrArg _ (mul_one _))
  conv_lhs => rw [← h, map_sum]
  exact Finset.sum_congr rfl fun b _ => map_smul_of_forall_mem hA hf _ _

/-- The supertrace of an endomorphism of a finite semifree module. -/
noncomputable def supertrace : (F.toDGModule.carrier →+ F.toDGModule.carrier) →+ A.carrier :=
  ∑ b, ((F.degree b).negOnePow : ℤ) • (coeff b).comp (AddMonoidHom.eval (F.gen b).val)

theorem supertrace_apply (f : F.toDGModule.carrier →+ F.toDGModule.carrier) :
    supertrace f = ∑ b, ((F.degree b).negOnePow : ℤ) • coeff b (f (F.gen b).val) := by
  simp [supertrace, AddMonoidHom.finsetSum_apply]

/-- **The supertrace does not depend on the order of a composite, up to the sign.** -/
theorem supertrace_comp (hA : ∀ a, a ∈ A.deg 0) (hc : ∀ a b : A.carrier, a * b = b * a)
    {n m : ℤ} {f : F.toDGModule.carrier →+ G.toDGModule.carrier}
    (hf : f ∈ gradedHom F.toDGModule G.toDGModule n)
    {g : G.toDGModule.carrier →+ F.toDGModule.carrier}
    (hg : g ∈ gradedHom G.toDGModule F.toDGModule m) :
    supertrace (g.comp f) = (n.negOnePow : ℤ) • supertrace (f.comp g) := by
  simp only [supertrace_apply, AddMonoidHom.comp_apply]
  simp only [apply_eq_sum hA hf (g _), apply_eq_sum hA hg (f _), map_sum, coeff_smul,
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hc (coeff b _)]
  by_cases hbc : F.degree b + n - G.degree c = 0
  · rw [← sub_eq_zero.1 hbc, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      add_left_comm, Int.negOnePow_add, Int.negOnePow_add n, Int.units_mul_self, mul_one]
  · rw [show coeff c (f (F.gen b).val) = 0 from
      eq_zero_of_mem_deg hA hbc (hf.1 (F.gen b).mem c), zero_mul, smul_zero, smul_zero, smul_zero]

/-- The supertrace of the identity is the Euler characteristic. -/
theorem supertrace_id : supertrace (AddMonoidHom.id F.toDGModule.carrier) =
    ∑ b, (((F.degree b).negOnePow : ℤ) : A.carrier) := by
  refine (supertrace_apply _).trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [AddMonoidHom.id_apply, show coeff b (F.gen b).val = 1 from Finsupp.single_eq_same,
    zsmul_one]

/-- The supertrace of a map that is homotopic to zero vanishes. -/
theorem supertrace_eq_zero (hA : ∀ a, a ∈ A.deg 0) (hc : ∀ a b : A.carrier, a * b = b * a)
    {f : F.toDGModule.carrier →+ F.toDGModule.carrier}
    (hf : f ∈ homBoundaries F.toDGModule F.toDGModule 0) : supertrace f = 0 := by
  obtain ⟨h, hh, rfl⟩ := hf
  show supertrace (F.toDGModule.d.comp h - _) = 0
  rw [map_sub, supertrace_comp hA hc hh (d_mem_gradedHom hA _), map_zsmul]
  exact sub_self _

omit [Fintype F.basis] [Fintype G.basis] in
/-- A finite resolution of a semifree module has an inverse up to homotopy. -/
theorem exists_inverse_of_isSemifreeResolution (hF : IsSemifreeResolution F G.toDGModule) :
    ∃ f ∈ homCycles F.toDGModule G.toDGModule 0, ∃ g ∈ homCycles G.toDGModule F.toDGModule 0,
      g.comp f - AddMonoidHom.id _ ∈ homBoundaries F.toDGModule F.toDGModule 0 ∧
      f.comp g - AddMonoidHom.id _ ∈ homBoundaries G.toDGModule G.toDGModule 0 := by
  obtain ⟨f₀, hf₀, hfi⟩ := hF
  obtain ⟨f, hf⟩ := exists_toHomCycle hf₀.1 hf₀.2
  obtain ⟨g, ⟨h, hh, H⟩, h', hh', H'⟩ := exists_homotopy_inverse (f := f) fun n =>
    ⟨fun y hy => by
      obtain ⟨x, hx, hxy⟩ := (hfi n).1 y hy
      exact ⟨x, hx, hf x ▸ QuotientAddGroup.eq_iff_sub_mem.1 hxy⟩,
    fun x hx hfx => (hfi n).2 x hx (hf x ▸ hfx)⟩
  refine ⟨_, (toHomCycle f).2, _, (toHomCycle g).2, ⟨h, hh, ?_⟩, h', hh', ?_⟩
  · refine AddMonoidHom.ext fun x => ?_
    rw [homD_apply, zero_add, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul,
      sub_neg_eq_add, ← H]
    rfl
  · refine AddMonoidHom.ext fun x => ?_
    rw [homD_apply, zero_add, Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_smul,
      sub_neg_eq_add, ← H']
    rfl

/-- **The rank of a finite resolution.** If a module with a finite resolution `F` is a retract up
to homotopy of a finite semifree module, the supertrace of the retraction is the Euler
characteristic of `F`. -/
theorem supertrace_eq_of_isSemifreeResolution (hA : ∀ a, a ∈ A.deg 0)
    (hc : ∀ a b : A.carrier, a * b = b * a) {M : SemifreeModule A}
    (hF : IsSemifreeResolution F M.toDGModule) {i : M.toDGModule.carrier →+ G.toDGModule.carrier}
    (hi : i ∈ homCycles M.toDGModule G.toDGModule 0)
    {r : G.toDGModule.carrier →+ M.toDGModule.carrier}
    (hr : r ∈ homCycles G.toDGModule M.toDGModule 0)
    (hir : AddMonoidHom.id _ - r.comp i ∈ homBoundaries M.toDGModule M.toDGModule 0) :
    supertrace (i.comp r) = ∑ b, (((F.degree b).negOnePow : ℤ) : A.carrier) := by
  obtain ⟨f, hf, g, hg, hgf, hfg⟩ := exists_inverse_of_isSemifreeResolution hF
  have h₁ : supertrace ((g.comp r).comp (i.comp f)) =
      ∑ b, (((F.degree b).negOnePow : ℤ) : A.carrier) := by
    rw [← supertrace_id, ← sub_eq_zero, ← map_sub]
    refine supertrace_eq_zero hA hc ?_
    have h := sub_mem hgf (comp_boundary_right (add_zero 0) hg
      (comp_boundary_left (add_zero 0) hir hf))
    convert h using 1
    ext x
    simp
  have h₂ : supertrace ((i.comp f).comp (g.comp r)) = supertrace (i.comp r) := by
    rw [← sub_eq_zero, ← map_sub]
    refine supertrace_eq_zero hA hc ?_
    have h := comp_boundary_right (add_zero 0) hi (comp_boundary_left (add_zero 0) hfg hr)
    convert h using 1
    ext x
    simp
  rw [← h₂, ← h₁, supertrace_comp hA hc (comp_mem_gradedHom hi.1 hf.1)
    (comp_mem_gradedHom hg.1 hr.1)]
  simp

end FurtherNotions.Supertrace
