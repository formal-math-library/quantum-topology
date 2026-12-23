/-
The orientation of a surface with boundary given by positive parametrizations.
-/
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.PlanarDomain.Orientation

/-!
# The orientation given by positive parametrizations

Let `F` be a connected orientable surface with boundary, smoothly immersed in a normed space `E`,
which lies in a set `S` covered by parametrizations on which a pair of forms is positive
(`Knot.IsPositiveChart`).  Near every point, `F` is the parametrization composed with a local
coordinate `g : F → ℂ`.  One of the two orientations of `F` makes all these coordinates reverse
orientation.

## Main results

* `Knot.IsPositiveChart.exists_lift`: a smooth map into `S` read in a parametrization.
* `Knot.IsPositiveChart.exists_coordinate`: the local coordinate of `F` in a parametrization.
* `Knot.preservesAt_of_positiveChart`: two coordinates have the same orientation.
* `Knot.exists_orientation_of_positiveChart`: the orientation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module PlanarDomain

noncomputable section

namespace Knot

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E}
  {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {χ : ℝ × ℝ → E}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ W H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth map into `S` is, near each point that it sends into the image of a positive
parametrization, the parametrization composed with a smooth map into the plane. -/
theorem IsPositiveChart.exists_lift (hχ : IsPositiveChart S c V χ) {ι : M → E}
    (hι : ContMDiff I 𝓘(ℝ, E) ∞ ι) (hιS : ∀ y, ι y ∈ S) {x : M} (hx : ι x ∈ χ '' V) :
    ∃ g : M → ℝ × ℝ, ∀ᶠ y in 𝓝 x,
      ContMDiffAt I 𝓘(ℝ, ℝ × ℝ) ∞ g y ∧ g y ∈ V ∧ ι y = χ (g y) := by
  obtain ⟨r, hr, hrx⟩ := hx
  obtain ⟨P, hP⟩ := (fderiv ℝ χ r).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hχ.injective_fderiv hr))
  obtain ⟨Pc, hPc⟩ : ∃ Pc : E →L[ℝ] ℝ × ℝ, Pc = LinearMap.toContinuousLinearMap P := ⟨_, rfl⟩
  have hcomp : Pc.comp (fderiv ℝ χ r) = ContinuousLinearMap.id ℝ (ℝ × ℝ) :=
    ContinuousLinearMap.ext fun v => by rw [hPc]; exact LinearMap.congr_fun hP v
  have hd : HasFDerivAt (Pc ∘ χ)
      ((ContinuousLinearEquiv.refl ℝ (ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)) r := by
    have h1 := Pc.hasFDerivAt.comp r (hχ.differentiableAt hr).hasFDerivAt
    rwa [hcomp] at h1
  obtain ⟨e, hre, heV, hee, -, hesymm⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn
    hχ.isOpen hr (Pc.contDiff.comp_contDiffOn hχ.contDiffOn) hd
  obtain ⟨U, hU, hUeq⟩ := hχ.exists_isOpen_image heV e.open_source
  have hxU : ι x ∈ U := by
    have h1 : χ r ∈ χ '' e.source := ⟨r, hre, rfl⟩
    rw [hUeq, hrx] at h1
    exact h1.2
  refine ⟨fun y => e.symm (Pc (ι y)), ?_⟩
  filter_upwards [hι.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)] with y hy
  obtain ⟨w, hw, hwy⟩ : ι y ∈ χ '' e.source := by
    rw [hUeq]
    exact ⟨hιS y, hy⟩
  have hew : e w = Pc (ι y) := by rw [hee, Function.comp_apply, hwy]
  have hsw : e.symm (Pc (ι y)) = w := by rw [← hew, e.left_inv hw]
  refine ⟨?_, by rw [hsw]; exact heV hw, by rw [hsw, hwy]⟩
  have h1 : ContDiffAt ℝ ∞ (fun z : E => e.symm (Pc z)) (ι y) :=
    (hesymm.contDiffAt (e.open_target.mem_nhds (hew ▸ e.map_source hw))).comp _
      Pc.contDiff.contDiffAt
  exact h1.contMDiffAt.comp y (hι y)

end Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E}
  {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {V V' : Set (ℝ × ℝ)} {χ χ' : ℝ × ℝ → E} {F : Set E}
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A surface with smooth inclusion in `S` is, near each of its points in the image of a
positive parametrization, the parametrization composed with a smooth coordinate. -/
theorem IsPositiveChart.exists_coordinate (hχ : IsPositiveChart S c V χ) (hFS : F ⊆ S)
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (Subtype.val : F → E)) {x : F} (hx : (x : E) ∈ χ '' V) :
    ∃ g : F → ℂ, ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g y ∧
      Complex.equivRealProdCLM (g y) ∈ V ∧ (y.1 : E) = χ (Complex.equivRealProdCLM (g y)) := by
  obtain ⟨g, hg⟩ := hχ.exists_lift hι (fun y => hFS y.2) hx
  refine ⟨fun y => Complex.equivRealProdCLM.symm (g y), hg.mono fun y hy => ?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨Complex.equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt.comp y hy.1, hy.2⟩

omit [FiniteDimensional ℝ E] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The differential of the inclusion is that of the parametrization after that of the
coordinate. -/
theorem mfderiv_val_eq_of_coordinate {g : F → ℂ} {x : F} (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g x)
    (hχ : DifferentiableAt ℝ χ (Complex.equivRealProdCLM (g x)))
    (hev : ∀ᶠ y : F in 𝓝 x, (y.1 : E) = χ (Complex.equivRealProdCLM (g y)))
    (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (Subtype.val : F → E) x : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) v =
      fderiv ℝ χ (Complex.equivRealProdCLM (g x)) (Complex.equivRealProdCLM
        ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) v)) := by
  have hd : HasFDerivAt (fun z : ℂ => χ (Complex.equivRealProdCLM z))
      ((fderiv ℝ χ (Complex.equivRealProdCLM (g x))).comp
        (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) (g x) :=
    hχ.hasFDerivAt.comp (g x) Complex.equivRealProdCLM.hasFDerivAt
  have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (Subtype.val : F → E) x =
      mfderiv (𝓡∂ 2) 𝓘(ℝ, E) ((fun z : ℂ => χ (Complex.equivRealProdCLM z)) ∘ g) x :=
    Filter.EventuallyEq.mfderiv_eq (by filter_upwards [hev] with y hy using hy)
  rw [h1, mfderiv_comp x hd.differentiableAt.mdifferentiableAt hg, mfderiv_eq_fderiv, hd.fderiv]
  rfl

omit [FiniteDimensional ℝ E] in
/-- Two coordinates of the surface in positive parametrizations have the same orientation. -/
theorem preservesAt_of_positiveChart (hχ : IsPositiveChart S c V χ)
    (hχ' : IsPositiveChart S c V' χ')
    {o : Manifold.Orientation (𝓡∂ 2) F} {g g' : F → ℂ} {x : F}
    (hg : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g x) (hgV : Complex.equivRealProdCLM (g x) ∈ V)
    (hev : ∀ᶠ y : F in 𝓝 x, (y.1 : E) = χ (Complex.equivRealProdCLM (g y)))
    (hg' : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g' x) (hgV' : Complex.equivRealProdCLM (g' x) ∈ V')
    (hev' : ∀ᶠ y : F in 𝓝 x, (y.1 : E) = χ' (Complex.equivRealProdCLM (g' y)))
    (hP : o.PreservesAt (-planeOrientation) g x) :
    o.PreservesAt (-planeOrientation) g' x := by
  obtain ⟨a, b, c₀, d, hdet, e1, e2⟩ := hχ.exists_fderiv_eq hχ' hgV hgV'
    (hev.self_of_nhds.symm.trans hev'.self_of_nhds)
  obtain ⟨A, hA, hAo⟩ := hP
  -- the change of coordinates
  let M : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => ⟨a * z.re + b * z.im, c₀ * z.re + d * z.im⟩
      map_add' := fun z w => Complex.ext (by simp; ring) (by simp; ring)
      map_smul' := fun t z => Complex.ext (by simp; ring) (by simp; ring) }
  have hdM : LinearMap.det M = a * d - b * c₀ := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, M]
  have hMne : LinearMap.det M ≠ 0 := by rw [hdM]; exact hdet.ne'
  let Me : ℂ ≃ₗ[ℝ] ℂ := LinearMap.equivOfDetNeZero M hMne
  let A₀ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℂ := A
  have hkey : ∀ v : EuclideanSpace ℝ (Fin 2),
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g' x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) v = M (A₀ v) := by
    intro v
    have h1 := mfderiv_val_eq_of_coordinate hg (hχ.differentiableAt hgV) hev v
    have h2 := mfderiv_val_eq_of_coordinate hg' (hχ'.differentiableAt hgV') hev' v
    have h3 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) v = A₀ v :=
      (hA v).symm
    rw [h3] at h1
    apply Complex.equivRealProdCLM.injective
    apply hχ'.injective_fderiv hgV'
    refine (h2.symm.trans h1).trans ?_
    rw [show Complex.equivRealProdCLM (A₀ v) = ((A₀ v).re, (A₀ v).im) from rfl,
      show Complex.equivRealProdCLM (M (A₀ v)) =
        (a * (A₀ v).re + b * (A₀ v).im, c₀ * (A₀ v).re + d * (A₀ v).im) from rfl]
    conv_lhs => rw [continuousLinearMap_apply_prodMk, e1, e2]
    conv_rhs => rw [continuousLinearMap_apply_prodMk]
    simp only [smul_add, smul_smul, add_smul, mul_comm a, mul_comm b, mul_comm c₀, mul_comm d]
    abel
  have hc : Fintype.card (Fin (finrank ℝ ℂ)) = finrank ℝ ℂ := Fintype.card_fin _
  refine ⟨A₀.trans Me, fun v => (hkey v).symm, ?_⟩
  refine (Manifold.Orientation.PreservesAt.reindex_map_trans A₀ Me A₀.finrank_eq Me.finrank_eq
    (A₀.trans Me).finrank_eq (o.toFun x)).trans ?_
  refine (congrArg (fun t => _root_.Orientation.reindex ℝ ℂ (finCongr Me.finrank_eq)
    (_root_.Orientation.map _ Me t)) hAo).trans ?_
  rw [finCongr_refl, _root_.Orientation.reindex_refl]
  show _root_.Orientation.map _ Me (-complexOrientation) = -complexOrientation
  exact (_root_.Orientation.map_eq_iff_det_pos _ Me hc).2 (by rw [← hdM] at hdet; exact hdet)

/-- **The orientation given by positive parametrizations.**  On a connected orientable surface
immersed in a set covered by positive parametrizations there is an orientation which all
coordinates in positive parametrizations reverse. -/
theorem exists_orientation_of_positiveChart [PreconnectedSpace F] (hFS : F ⊆ S)
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (Subtype.val : F → E))
    (hinj : ∀ x : F, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (Subtype.val : F → E) x))
    (ho : Manifold.IsOrientableB (𝓡∂ 2) F)
    (hcov : ∀ x : F, ∃ V χ, IsPositiveChart S c V χ ∧ (x : E) ∈ χ '' V) :
    ∃ o : Manifold.Orientation (𝓡∂ 2) F, ∀ (V : Set (ℝ × ℝ)) (χ : ℝ × ℝ → E),
      IsPositiveChart S c V χ → ∀ (g : F → ℂ) (x : F),
        MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g x → Complex.equivRealProdCLM (g x) ∈ V →
        (∀ᶠ y : F in 𝓝 x, (y.1 : E) = χ (Complex.equivRealProdCLM (g y))) →
        o.PreservesAt (-planeOrientation) g x := by
  obtain ⟨o₀⟩ := ho
  obtain ⟨P, hP⟩ : ∃ P : Manifold.Orientation (𝓡∂ 2) F → Set F,
      P = fun o => {x | ∃ (V : Set (ℝ × ℝ)) (χ : ℝ × ℝ → E) (g : F → ℂ),
        IsPositiveChart S c V χ ∧ MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g x ∧
        Complex.equivRealProdCLM (g x) ∈ V ∧
        (∀ᶠ y : F in 𝓝 x, (y.1 : E) = χ (Complex.equivRealProdCLM (g y))) ∧
        o.PreservesAt (-planeOrientation) g x} := ⟨_, rfl⟩
  -- near every point one coordinate decides
  have hlocal : ∀ x : F, ∃ g : F → ℂ, ∀ᶠ y in 𝓝 x,
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g y ∧
      ∀ o : Manifold.Orientation (𝓡∂ 2) F,
        (y ∈ P o ↔ o.PreservesAt (-planeOrientation) g y) ∧
        (o.PreservesAt (-planeOrientation) g y ∨ o.PreservesAt planeOrientation g y) := by
    intro x
    obtain ⟨V, χ, hχ, hx⟩ := hcov x
    obtain ⟨g, hg⟩ := hχ.exists_coordinate hFS hι hx
    refine ⟨g, ?_⟩
    filter_upwards [hg, hg.eventually_nhds] with y hy hy'
    have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) g y := hy.1.mdifferentiableAt (by simp)
    have hev : ∀ᶠ z : F in 𝓝 y, (z.1 : E) = χ (Complex.equivRealProdCLM (g z)) :=
      hy'.mono fun z hz => hz.2.2
    refine ⟨hy.1, fun o => ⟨⟨?_, fun h => ?_⟩, ?_⟩⟩
    · rw [hP]
      rintro ⟨V', χ', g', hχ', hd', hV', hev', hpres⟩
      exact preservesAt_of_positiveChart hχ' hχ hd' hV' hev' hd hy.2.1 hev hpres
    · rw [hP]
      exact ⟨V, χ, g, hχ, hd, hy.2.1, hev, h⟩
    · have hi : Function.Injective
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := by
        intro u w huw
        apply hinj y
        have h1 := mfderiv_val_eq_of_coordinate hd (hχ.differentiableAt hy.2.1) hev u
        have h2 := mfderiv_val_eq_of_coordinate hd (hχ.differentiableAt hy.2.1) hev w
        rw [huw] at h1
        exact h1.trans h2.symm
      have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) y) :=
        inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
      have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) (g y)) :=
        inferInstanceAs (FiniteDimensional ℝ ℂ)
      have hb : Function.Bijective
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g y : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) := by
        refine ⟨hi, ?_⟩
        exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g y :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ).toLinearMap :
              EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ))
          (finrank_euclideanSpace_fin.trans Complex.finrank_real_complex.symm)).1 hi
      rcases Manifold.Orientation.preservesAt_or_neg o planeOrientation hb with h | h
      · exact Or.inr h
      · exact Or.inl h
  have hclopen : IsClopen (P o₀) := by
    refine ⟨⟨isOpen_iff_eventually.2 fun x hx => ?_⟩, isOpen_iff_eventually.2 fun x hx => ?_⟩
    all_goals obtain ⟨g, hg⟩ := hlocal x
    all_goals obtain ⟨hgx, hgx'⟩ := hg.self_of_nhds
    · have h1 : o₀.PreservesAt planeOrientation g x :=
        (hgx' o₀).2.resolve_left fun h => hx ((hgx' o₀).1.2 h)
      filter_upwards [hg, h1.eventually (hgx.of_le (by simp))] with y hy hy1 hyP
      exact hy1.not_neg ((hy.2 o₀).1.1 hyP)
    · filter_upwards [hg, ((hgx' o₀).1.1 hx).eventually (hgx.of_le (by simp))] with y hy hy1
      exact (hy.2 o₀).1.2 hy1
  -- the orientation or its opposite
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡∂ 2) F, ∀ x, x ∈ P o := by
    rcases isClopen_iff.1 hclopen with h | h
    · refine ⟨-o₀, fun x => ?_⟩
      obtain ⟨g, hg⟩ := hlocal x
      obtain ⟨hgx, hgx'⟩ := hg.self_of_nhds
      refine (hgx' (-o₀)).1.2 ?_
      have h1 : o₀.PreservesAt planeOrientation g x := (hgx' o₀).2.resolve_left fun h' => by
        have := (hgx' o₀).1.2 h'
        rw [h] at this
        exact this
      exact Manifold.Orientation.preservesAt_neg_neg_iff.2 h1
    · exact ⟨o₀, fun x => h ▸ mem_univ x⟩
  refine ⟨o, fun V χ hχ g x hg hgV hev => ?_⟩
  have hx := ho x
  rw [hP] at hx
  obtain ⟨V', χ', g', hχ', hd', hV', hev', hpres⟩ := hx
  exact preservesAt_of_positiveChart hχ' hχ hd' hV' hev' hg hgV hev hpres

end Knot
