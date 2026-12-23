/-
The values of holomorphic discs with one pole.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CoverEmbedding
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleEstimates
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues

/-!
# The values of discs with one pole

Let a manifold be covered by two open parts which are closed complex submanifolds of vector spaces,
and let the coordinates of the first part have simple poles along its complement.  Discs that are
holomorphic for the complex structure near their pole and where the coordinates are large stay in a
compact set, if their residues are not small.

## Main definitions

* `SymplecticKhovanov.HasPoleCoordinates Φ ℓ U f Ψ`: the coordinates of the two parts.
* `SymplecticKhovanov.IsComplexAt v z`: strips that are holomorphic at a point.
* `SymplecticKhovanov.IsPoleDisc J Φ U f R ρ a r u`: the discs.

## Main results

* `SymplecticKhovanov.HasPoleCoordinates.exists_mul_norm_outer_le`: the values off the pole.
* `SymplecticKhovanov.HasPoleCoordinates.exists_norm_inner_le`: the values near the pole.
-/

open Set Metric Filter HeegaardFloer FloerAnalysis SeidelSmith
open scoped Manifold ContDiff Topology

noncomputable section

namespace SymplecticKhovanov

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] {F F' : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']

/-- The manifold is covered by two open parts with complex coordinates: the part `U` with `Ψ`, and
the complement of the zeros of the function `f` on `U` with `Φ`.  There `Φ` has simple poles, and a
linear function of `Φ` is the inverse of `f` on `U` and zero elsewhere. -/
structure HasPoleCoordinates (Φ : X → F) (ℓ : F →L[ℂ] ℂ) (U : Set X) (f : X → ℂ) (Ψ : X → F') :
    Prop where
  outer : IsProperPart (E := Fin d → ℂ) {x | x ∈ U → f x ≠ 0} Φ
  inner : IsProperPart (E := Fin d → ℂ) U Ψ
  outer_smul : ∀ x, (x ∈ U → f x ≠ 0) → ∀ v : Fin d → ℂ,
    derivAt Φ x (Complex.I • v) = Complex.I • derivAt Φ x v
  inner_smul : ∀ x ∈ U, ∀ v : Fin d → ℂ, derivAt Ψ x (Complex.I • v) = Complex.I • derivAt Ψ x v
  apply_eq_inv : ∀ x ∈ U, f x ≠ 0 → ℓ (Φ x) = (f x)⁻¹
  apply_eq_zero : ∀ x ∉ U, ℓ (Φ x) = 0
  exists_norm_mul_le : ∀ x ∈ U, f x = 0 → ∃ C, ∀ᶠ y in 𝓝 x, f y ≠ 0 → ‖f y‖ * ‖Φ y‖ ≤ C

/-- The map `v` of the strip is holomorphic at the point `z` for multiplication by `i`. -/
def IsComplexAt (v : ℝ × ℝ → X) (z : ℝ × ℝ) : Prop :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v z (1, 0) +
    complexStructurePath X z.1 (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v z (0, 1)) = 0

/-- The disc `u` is holomorphic for the structures `J` and has one pole, at `a`, with the residue
`r`.  On the boundary the coordinates `Φ` are at most `R`, and where they are larger, or nearer to
the pole than `ρ`, the disc is holomorphic for multiplication by `i`. -/
structure IsPoleDisc (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (Φ : X → F) (U : Set X) (f : X → ℂ)
    (R ρ : ℝ) (a r : ℂ) (u : C(closedBall (0 : ℂ) 1, X)) : Prop where
  isHolomorphicDisk : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u
  hasResidue : HasResidue U f (stripForm u) a r
  norm_le : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
    (u z ∈ U → f (u z) ≠ 0) ∧ ‖Φ (u z)‖ ≤ R
  isComplexAt : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 →
    R < ‖planeForm Φ (stripForm u) z‖ ∨ dist z a < ρ →
      IsComplexAt (d := d) (stripForm u) (Complex.equivRealProdCLM z)

/-- In the coordinates of the disc a function of the strip is the function of the disc. -/
theorem planeForm_stripForm {X F : Type*} [TopologicalSpace X] (Φ : X → F)
    (u : C(closedBall (0 : ℂ) 1, X)) (z : ℂ) :
    planeForm Φ (stripForm u) z = Φ (diskExtension u (stripMap z)) := by
  rw [planeForm, Function.comp_apply, Function.comp_apply, StripDisc.stripForm_eq,
    ContinuousLinearEquiv.symm_apply_apply]

/-- A function is holomorphic along a strip where its derivative is complex linear for the
structure. -/
theorem differentiableAt_planeForm_of_derivAt {v : ℝ × ℝ → X} {Φ : X → F} {z : ℂ}
    (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (Complex.equivRealProdCLM z))
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) Φ (v (Complex.equivRealProdCLM z)))
    {T : TangentSpace 𝓘(ℝ, Fin d → ℂ) (v (Complex.equivRealProdCLM z)) →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin d → ℂ) (v (Complex.equivRealProdCLM z))}
    (h : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (Complex.equivRealProdCLM z) (1, 0) +
      T (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (Complex.equivRealProdCLM z) (0, 1)) = 0)
    (hT : ∀ w : Fin d → ℂ, derivAt Φ (v (Complex.equivRealProdCLM z)) (T w) =
      Complex.I • derivAt Φ (v (Complex.equivRealProdCLM z)) w) :
    DifferentiableAt ℂ (planeForm Φ v) z := by
  have h1 := ((hΦ.hasMFDerivAt.comp _ hv.hasMFDerivAt).hasFDerivAt.comp z
    Complex.equivRealProdCLM.hasFDerivAt)
  refine (h1.complexOfReal_hasFDerivAt ?_).differentiableAt
  let D : ℝ × ℝ →L[ℝ] Fin d → ℂ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (Complex.equivRealProdCLM z)
  let L : (Fin d → ℂ) →L[ℝ] F := derivAt Φ (v (Complex.equivRealProdCLM z))
  let S : (Fin d → ℂ) →L[ℝ] Fin d → ℂ := T
  have h2 : L (D (0, 1)) = Complex.I • L (D (1, 0)) := by
    rw [eq_neg_of_add_eq_zero_left (show D (1, 0) + S (D (0, 1)) = 0 from h), map_neg,
      show L (S (D (0, 1))) = Complex.I • L (D (0, 1)) from hT _, smul_neg, smul_smul,
      Complex.I_mul_I, neg_one_smul, neg_neg]
  have h3 (c : ℂ) (q : ℝ × ℝ) (hc : Complex.equivRealProdCLM c = q) :
      ((L.comp D).comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) c = L (D q) := by
    rw [← hc]
    rfl
  exact (h3 _ (0, 1) (by simp)).trans (h2.trans (congrArg _ (h3 1 (1, 0) (by simp)).symm))

/-- **Complex coordinates of a strip are holomorphic** where the strip is. -/
theorem IsComplexAt.differentiableAt {v : ℝ × ℝ → X} {Φ : X → F} {z : ℂ}
    (h : IsComplexAt (d := d) v (Complex.equivRealProdCLM z))
    (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (Complex.equivRealProdCLM z))
    (hΦ : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, F) Φ (v (Complex.equivRealProdCLM z)))
    (hI : ∀ w : Fin d → ℂ, derivAt Φ (v (Complex.equivRealProdCLM z)) (Complex.I • w) =
      Complex.I • derivAt Φ (v (Complex.equivRealProdCLM z)) w) :
    DifferentiableAt ℂ (planeForm Φ v) z :=
  differentiableAt_planeForm_of_derivAt hv hΦ h hI

/-- A disc is smooth on the inner part of the strip. -/
theorem mdifferentiableAt_stripForm {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u) {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (stripForm u) (Complex.equivRealProdCLM z) :=
  ((StripDisc.contMDiffOn_stripForm hu.1).contMDiffAt
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)).mdifferentiableAt (by simp)

/-- The points of the open disc are those of the open strip. -/
theorem exists_stripMap_eq {a w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (hwa : w ≠ stripMap a) :
    ∃ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 ∧ z ≠ a ∧ stripMap z = w := by
  have h1 := mem_ball_zero_iff.1 hw
  have h2 := stripMap_stripInv h1
  exact ⟨stripInv w, ⟨re_stripInv_pos h1, re_stripInv_lt_one h1⟩, fun h3 => hwa (by rw [← h3, h2]),
    h2⟩

/-- The inverse of the function has the residue `r` at the pole. -/
theorem _root_.SeidelSmith.HasResidue.tendsto_mul_inv {X : Type*} {U : Set X} {f : X → ℂ}
    {v : ℝ × ℝ → X} {a r : ℂ} (h : HasResidue U f v a r) :
    Tendsto (fun z => (z - a) * (planeForm f v z)⁻¹) (𝓝[≠] a) (𝓝 r) := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h.hasDerivAt).inv₀ (inv_ne_zero h.ne_zero)
  rw [inv_inv] at h1
  refine h1.congr fun z => ?_
  rw [slope_def_field, ((h.eq_zero_iff a (Ioo_subset_Icc_self h.re_mem)).2 rfl).2, sub_zero,
    inv_div, div_eq_mul_inv]

omit [ChartedSpace (Fin d → ℂ) X] [NormedSpace ℂ F] in
/-- Maps with simple poles along the zeros of the function have a simple pole along the disc. -/
theorem _root_.SeidelSmith.HasResidue.exists_norm_mul_le {g : X → F} {U : Set X} {f : X → ℂ}
    {a r : ℂ} {u : C(closedBall (0 : ℂ) 1, X)} (h : HasResidue U f (stripForm u) a r)
    (hg : ∀ x ∈ U, f x = 0 → ∃ C, ∀ᶠ y in 𝓝 x, f y ≠ 0 → ‖f y‖ * ‖g y‖ ≤ C) :
    ∃ C, ∀ᶠ z in 𝓝[≠] a, ‖z - a‖ * ‖planeForm g (stripForm u) z‖ ≤ C := by
  have hc : ContinuousAt (fun z => stripForm u (Complex.equivRealProdCLM z)) a :=
    ContinuousAt.comp (f := Complex.equivRealProdCLM)
      ((StripDisc.continuousOn_stripForm u).continuousAt (prod_mem_nhds
        (Icc_mem_nhds h.re_mem.1 h.re_mem.2) univ_mem)) Complex.equivRealProdCLM.continuousAt
  obtain ⟨haU, ha0⟩ := (h.eq_zero_iff a (Ioo_subset_Icc_self h.re_mem)).2 rfl
  obtain ⟨C, hC⟩ := hg _ haU ha0
  refine ⟨(‖r‖ + 1) * C, ?_⟩
  filter_upwards [h.hasDerivAt.eventually_ne (inv_ne_zero h.ne_zero) (c := 0),
    mem_nhdsWithin_of_mem_nhds (hc.eventually hC),
    h.tendsto_mul_inv.norm.eventually_le_const (lt_add_one ‖r‖)] with z hz hzC hzr
  rw [norm_mul, norm_inv] at hzr
  have h2 : ‖planeForm f (stripForm u) z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  calc ‖z - a‖ * ‖planeForm g (stripForm u) z‖ = ‖z - a‖ * ‖planeForm f (stripForm u) z‖⁻¹ *
        (‖planeForm f (stripForm u) z‖ * ‖planeForm g (stripForm u) z‖) := by field_simp
    _ ≤ (‖r‖ + 1) * C := by
      gcongr
      exact hzC hz

omit [ChartedSpace (Fin d → ℂ) X] in
/-- A map is holomorphic in the disc where it is so in the strip. -/
theorem differentiableAt_comp_diskExtension {g : X → F} {u : C(closedBall (0 : ℂ) 1, X)} {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (h : (stripInv w).re ∈ Ioo (0 : ℝ) 1 →
      planeForm g (stripForm u) (stripInv w) = (g ∘ diskExtension u) w →
        DifferentiableAt ℂ (planeForm g (stripForm u)) (stripInv w)) :
    DifferentiableAt ℂ (g ∘ diskExtension u) w := by
  have h1 : ∀ w ∈ ball (0 : ℂ) 1,
      planeForm g (stripForm u) (stripInv w) = (g ∘ diskExtension u) w := fun w hw => by
    rw [planeForm_stripForm, stripMap_stripInv (mem_ball_zero_iff.1 hw), Function.comp_apply]
  have h2 := mem_ball_zero_iff.1 hw
  refine ((h ⟨re_stripInv_pos h2, re_stripInv_lt_one h2⟩ (h1 w hw)).comp w
    (differentiableOn_stripInv.differentiableAt
      (isOpen_ball.mem_nhds hw))).congr_of_eventuallyEq ?_
  exact eventually_of_mem (isOpen_ball.mem_nhds hw) fun w hw => (h1 w hw).symm

omit [ChartedSpace (Fin d → ℂ) X] in
/-- **Maps with simple poles along the zeros** of the function have a simple pole in the disc, if
they are holomorphic there where they are large. -/
theorem isPoleMap_of_hasResidue {g : X → F} {U : Set X} {f : X → ℂ} {R : ℝ} {a r : ℂ}
    {u : C(closedBall (0 : ℂ) 1, X)} (ho : IsOpen {x | x ∈ U → f x ≠ 0})
    (hc : ContinuousOn g {x | x ∈ U → f x ≠ 0})
    (hg : ∀ x ∈ U, f x = 0 → ∃ C, ∀ᶠ y in 𝓝 x, f y ≠ 0 → ‖f y‖ * ‖g y‖ ≤ C)
    (hr : HasResidue U f (stripForm u) a r)
    (hR : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (u z ∈ U → f (u z) ≠ 0) ∧ ‖g (u z)‖ ≤ R)
    (hd : ∀ z : ℂ, z.re ∈ Ioo (0 : ℝ) 1 → z ≠ a → R < ‖planeForm g (stripForm u) z‖ →
      DifferentiableAt ℂ (planeForm g (stripForm u)) z) :
    IsPoleMap R a (g ∘ diskExtension u) where
  re_mem := hr.re_mem
  continuousOn w hw := by
    have hV : diskExtension u w ∈ {x | x ∈ U → f x ≠ 0} := by
      rcases (mem_closedBall_zero_iff.1 hw.1).eq_or_lt with h1 | h1
      · rw [StripDisc.diskExtension_apply hw.1]
        exact (hR ⟨w, hw.1⟩ h1).1
      · obtain ⟨z, hz, hza, rfl⟩ := exists_stripMap_eq (mem_ball_zero_iff.2 h1) hw.2
        refine fun hzU h0 => hza ((hr.eq_zero_iff z (Ioo_subset_Icc_self hz)).1 ?_)
        rw [planeForm_stripForm, StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply]
        exact ⟨hzU, h0⟩
    exact (hc.continuousAt (ho.mem_nhds hV)).comp_continuousWithinAt
      ((StripDisc.continuousOn_diskExtension w hw.1).mono sdiff_subset)
  norm_le w hw := by
    have hw' : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
    rw [Function.comp_apply, StripDisc.diskExtension_apply hw']
    exact (hR ⟨w, hw'⟩ hw).2
  differentiableAt w hw hwa hwR := differentiableAt_comp_diskExtension hw fun hz hzw =>
    hd _ hz (fun h => hwa (by rw [← h, stripMap_stripInv (mem_ball_zero_iff.1 hw)]))
      (by rwa [hzw])
  exists_norm_mul_le := by
    obtain ⟨C, hC⟩ := hr.exists_norm_mul_le hg
    exact ⟨C, hC.mono fun z hz => by rwa [planeForm_stripForm] at hz⟩

namespace IsPoleDisc

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Φ : X → F} {ℓ : F →L[ℂ] ℂ} {U : Set X}
  {f : X → ℂ} {Ψ : X → F'} {R ρ : ℝ} {a r : ℂ} {u : C(closedBall (0 : ℂ) 1, X)}
  (hu : IsPoleDisc J Φ U f R ρ a r u) (h : HasPoleCoordinates (d := d) Φ ℓ U f Ψ)

include hu

omit [NormedSpace ℂ F] in
/-- Off the pole the disc lies in the first part. -/
theorem ne_zero {z : ℂ} (hz : z.re ∈ Icc (0 : ℝ) 1) (hza : z ≠ a)
    (hzU : stripForm u (Complex.equivRealProdCLM z) ∈ U) : planeForm f (stripForm u) z ≠ 0 :=
  fun h => hza ((hu.hasResidue.eq_zero_iff z hz).1 ⟨hzU, h⟩)

include h

/-- Near the pole the coordinates have a simple pole with the given residue. -/
theorem tendsto_mul : Tendsto (fun z => (z - a) * ℓ (planeForm Φ (stripForm u) z)) (𝓝[≠] a) (𝓝 r) ∧
    ∃ C, ∀ᶠ z in 𝓝[≠] a, ‖z - a‖ * ‖planeForm Φ (stripForm u) z‖ ≤ C := by
  have hr := hu.hasResidue
  refine ⟨hr.tendsto_mul_inv.congr' ?_, hr.exists_norm_mul_le h.exists_norm_mul_le⟩
  have hc : ContinuousAt (fun z => stripForm u (Complex.equivRealProdCLM z)) a :=
    ContinuousAt.comp (f := Complex.equivRealProdCLM)
      ((StripDisc.continuousOn_stripForm u).continuousAt (prod_mem_nhds
        (Icc_mem_nhds hr.re_mem.1 hr.re_mem.2) univ_mem)) Complex.equivRealProdCLM.continuousAt
  filter_upwards [hr.hasDerivAt.eventually_ne (inv_ne_zero hr.ne_zero) (c := 0),
    mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds (h.inner.isOpen.mem_nhds
      ((hr.eq_zero_iff a (Ioo_subset_Icc_self hr.re_mem)).2 rfl).1))] with z hz hzU
  exact congrArg _ (h.apply_eq_inv _ hzU hz).symm

/-- Off the pole the coordinates are holomorphic where they are large or near the pole. -/
theorem differentiableAt_planeForm {z : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1) (hza : z ≠ a)
    (hzR : R < ‖planeForm Φ (stripForm u) z‖ ∨ dist z a < ρ) :
    DifferentiableAt ℂ (planeForm Φ (stripForm u)) z :=
  have hV := hu.ne_zero (Ioo_subset_Icc_self hz) hza
  (hu.isComplexAt z hz hzR).differentiableAt (mdifferentiableAt_stripForm hu.isHolomorphicDisk hz)
    (((h.outer.contMDiffOn _ hV).contMDiffAt (h.outer.isOpen.mem_nhds hV)).mdifferentiableAt
      (by simp)) (h.outer_smul _ hV)

/-- In the disc the coordinates have a simple pole. -/
theorem isPoleMap : IsPoleMap R a (Φ ∘ diskExtension u) :=
  isPoleMap_of_hasResidue h.outer.isOpen h.outer.contMDiffOn.continuousOn h.exists_norm_mul_le
    hu.hasResidue hu.norm_le fun _ hz hza hzR => hu.differentiableAt_planeForm h hz hza (.inl hzR)

end IsPoleDisc

namespace HasPoleCoordinates

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Φ : X → F} {ℓ : F →L[ℂ] ℂ} {U : Set X}
  {f : X → ℂ} {Ψ : X → F'} (h : HasPoleCoordinates (d := d) Φ ℓ U f Ψ) {Q : Set ℂ}
  (hQ : IsCompact Q) (hQs : ∀ a ∈ Q, a.re ∈ Ioo (0 : ℝ) 1)

include h hQ hQs

/-- **The values off the pole** grow at most as the inverse of the distance. -/
theorem exists_mul_norm_outer_le (R ρ : ℝ) :
    ∃ R' : ℝ, ∀ a ∈ Q, ∀ r u, IsPoleDisc J Φ U f R ρ a r u → ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 →
      z ≠ a → min 1 (dist z a) * ‖planeForm Φ (stripForm u) z‖ ≤ R' := by
  obtain ⟨c, hc, hdist⟩ := exists_le_dist_stripMap hQ hQs
  refine ⟨R * 2 / c, fun a ha r u hu z hz hza => ?_⟩
  have h1 := (hu.isPoleMap h).norm_stripMap_sub_mul_le hz hza
  have hR : 0 ≤ R := (norm_nonneg _).trans ((hu.isPoleMap h).norm_le 1 norm_one)
  have hab := norm_stripMap_lt (hQs a ha).1 (hQs a ha).2
  rw [← dist_eq_norm, Function.comp_apply, ← planeForm_stripForm Φ u z] at h1
  rw [le_div_iff₀' hc, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hdist a ha z hz) (norm_nonneg _)).trans (h1.trans ?_)
  gcongr
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul, RCLike.norm_conj]
  nlinarith [mul_le_one₀ hab.le (norm_nonneg _) (norm_stripMap_le hz.1 hz.2)]

/-- At a distance from the pole the values are bounded. -/
theorem exists_norm_outer_le (R ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R' : ℝ, ∀ a ∈ Q, ∀ r u, IsPoleDisc J Φ U f R ρ a r u → ∀ z : ℂ, z.re ∈ Icc (0 : ℝ) 1 →
      ε ≤ dist z a → ‖planeForm Φ (stripForm u) z‖ ≤ R' := by
  obtain ⟨R', hR'⟩ := h.exists_mul_norm_outer_le (J := J) hQ hQs R ρ
  refine ⟨R' / min 1 ε, fun a ha r u hu z hz hza => ?_⟩
  rw [le_div_iff₀' (by positivity)]
  exact (mul_le_mul_of_nonneg_right (min_le_min_left _ hza) (norm_nonneg _)).trans
    (hR' a ha r u hu z hz (dist_pos.1 (hε.trans_le hza)))

/-- **The values near the pole** are bounded in the second part, if the residues are not small. -/
theorem exists_norm_inner_le [FiniteDimensional ℂ F] (R : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) :
    ∃ ε > 0, ∃ R' : ℝ, ∀ a ∈ Q, closedBall a ε ⊆ Complex.re ⁻¹' Ioo 0 1 ∧ ∀ r u,
      IsPoleDisc J Φ U f R ρ a r u → δ ≤ ‖r‖ →
        DifferentiableOn ℂ (planeForm Ψ (stripForm u)) (ball a ε) ∧ ∀ z ∈ closedBall a ε,
          stripForm u (Complex.equivRealProdCLM z) ∈ U ∧ ‖planeForm Ψ (stripForm u) z‖ ≤ R' := by
  obtain ⟨ρ₀, hρ₀, hsub⟩ := hQ.exists_cthickening_subset_open
    (isOpen_Ioo.preimage Complex.continuous_re) hQs
  set ρ₁ := min ρ ρ₀ with hρ₁
  have h0 : 0 < ρ₁ := lt_min hρ hρ₀
  have hball : ∀ a ∈ Q, closedBall a ρ₁ ⊆ Complex.re ⁻¹' Ioo 0 1 := fun a ha =>
    ((closedBall_subset_closedBall (min_le_right _ _)).trans
      (closedBall_subset_cthickening ha _)).trans hsub
  obtain ⟨R₁, hR₁⟩ := h.exists_norm_outer_le (J := J) hQ hQs R ρ (half_pos h0)
  obtain ⟨ε, ⟨hε, hερ⟩, hlarge⟩ := exists_le_norm_near_pole h0
    (mul_nonneg (norm_nonneg ℓ) (le_max_right R₁ 0)) hδ zero_le_one
  obtain ⟨R₂, hR₂⟩ := h.exists_norm_outer_le (J := J) hQ hQs R ρ hε
  have hK : IsCompact ({x | x ∈ U → f x ≠ 0} ∩ Φ ⁻¹' (closedBall 0 R₂ ∩ {y | 1 ≤ ‖ℓ y‖})) := by
    have : ProperSpace F := FiniteDimensional.proper ℂ F
    exact h.outer.isCompact_preimage _ ((isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const ℓ.continuous.norm))
  have hmem : ∀ x, 1 ≤ ‖ℓ (Φ x)‖ → x ∈ U := fun x hx => not_not.1 fun hxU => by
    rw [h.apply_eq_zero x hxU, norm_zero] at hx
    exact hx.not_gt one_pos
  obtain ⟨R', hR'⟩ := hK.exists_bound_of_continuousOn
    (h.inner.contMDiffOn.continuousOn.mono fun x hx => hmem x hx.2.2)
  refine ⟨ε, hε, R', fun a ha => ⟨(closedBall_subset_closedBall (by linarith)).trans (hball a ha),
    fun r u hu hr => ?_⟩⟩
  have hεball : ∀ {z}, dist z a ≤ ε → z.re ∈ Ioo (0 : ℝ) 1 ∧ dist z a < ρ := fun {z} hz =>
    ⟨hball a ha (hz.trans (by linarith)), hz.trans_lt (by linarith [min_le_left ρ ρ₀])⟩
  have hone : ∀ z, dist z a ≤ ε → z ≠ a → 1 ≤ ‖ℓ (planeForm Φ (stripForm u) z)‖ := by
    refine hlarge _ a r (fun z hz => ?_) (hu.tendsto_mul h).1 (fun z hz => ?_) hr
    · exact (ℓ.differentiableAt.comp z (hu.differentiableAt_planeForm h
        (hball a ha (ball_subset_closedBall hz.1)) hz.2
          (.inr ((mem_ball.1 hz.1).trans_le (min_le_left _ _))))).differentiableWithinAt
    · refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (hR₁ a ha r u hu z (Ioo_subset_Icc_self (hball a ha (by
        rw [mem_closedBall, hz]; linarith))) hz.ge).trans (le_max_left _ _)
  have hU : ∀ z, dist z a ≤ ε → stripForm u (Complex.equivRealProdCLM z) ∈ U := fun z hz => by
    rcases eq_or_ne z a with rfl | hza
    · exact ((hu.hasResidue.eq_zero_iff z (Ioo_subset_Icc_self hu.hasResidue.re_mem)).2 rfl).1
    · exact hmem _ (hone z hz hza)
  have hd : ∀ z, dist z a ≤ ε → DifferentiableAt ℂ (planeForm Ψ (stripForm u)) z := fun z hz =>
    have ⟨hz1, hz2⟩ := hεball hz
    (hu.isComplexAt z hz1 (.inr hz2)).differentiableAt
      (mdifferentiableAt_stripForm hu.isHolomorphicDisk hz1)
      (((h.inner.contMDiffOn _ (hU z hz)).contMDiffAt
        (h.inner.isOpen.mem_nhds (hU z hz))).mdifferentiableAt (by simp)) (h.inner_smul _ (hU z hz))
  refine ⟨fun z hz => (hd z (mem_ball.1 hz).le).differentiableWithinAt, fun z hz => ⟨hU z hz, ?_⟩⟩
  have hcl : closure (ball a ε) = closedBall a ε := closure_ball a hε.ne'
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (DifferentiableOn.diffContOnCl (by
      rw [hcl]
      exact fun z hz => (hd z hz).differentiableWithinAt)) (fun w hw => ?_) (hcl.ge hz)
  rw [frontier_ball a hε.ne'] at hw
  have hwa : w ≠ a := ne_of_mem_sphere hw hε.ne'
  have hw1 := (hεball (mem_sphere.1 hw).le).1
  exact hR' _ ⟨hu.ne_zero (Ioo_subset_Icc_self hw1) hwa, mem_closedBall_zero_iff.2
    (hR₂ a ha r u hu w (Ioo_subset_Icc_self hw1) (mem_sphere.1 hw).ge),
      hone w (mem_sphere.1 hw).le hwa⟩

end HasPoleCoordinates

end SymplecticKhovanov
