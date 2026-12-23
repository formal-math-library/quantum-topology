import Canon.Lemmas.Links2.Proofs.Surface.SimpleClosedCurve
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Skein.FillPunctures.Push
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Flow
import Canon.Published2.NonseparatingCurve

/-!
# Non-separating curves that are near each other

`Canon.NonseparatingCurve U` consists of the smooth simple closed curves of a surface, with their
parameter of period one, that run in the open set `U` and do not separate it.  The official
non-separating curves of `U` are smooth embeddings of the unit circle in `U`.

## Main results

* `Published2.Links.NonseparatingCurve.equiv`: the two kinds of curves correspond to each other.
* `Published2.Links.NonseparatingCurve.isNear_iff`: two curves are near each other exactly when the
  official curves are.
-/

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff Real

namespace Published2.Links.NonseparatingCurve

section Range

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- The range of the differential of a map on the circle is spanned by the velocity of the curve
`t ↦ e (exp (2πit))`. -/
theorem exists_mfderiv_range_eq {e : Circle → N} {γ : ℝ → N}
    (h : ∀ t, e (Circle.exp (2 * π * t)) = γ t) {t : ℝ}
    (he : MDifferentiableAt (𝓡 1) I e (Circle.exp (2 * π * t))) :
    ∃ (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] E) (v : E),
      A = mfderiv (𝓡 1) I e (Circle.exp (2 * π * t)) ∧ v = mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) ∧
        LinearMap.range A.toLinearMap = Submodule.span ℝ {v} := by
  obtain ⟨A, B, hA, hB, hAB⟩ := Manifold.mfderiv_comp_circleExp he
  have hγ : γ = (e ∘ Circle.exp) ∘ fun s => 2 * π * s := funext fun s => (h s).symm
  have hd : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hB0 : B (2 * π) ≠ 0 := fun h0 => Manifold.mfderiv_circleExp_ne_zero (2 * π * t) <| by
    have hB1 : B = 0 := by
      refine ContinuousLinearMap.ext_ring ?_
      have h1 : B 1 = (2 * π)⁻¹ • B (2 * π) := by
        rw [← map_smul, smul_eq_mul, inv_mul_cancel₀ (by positivity)]
      rw [h1, h0, smul_zero]
      rfl
    exact hB.symm.trans hB1
  refine ⟨A, A (B (2 * π)), hA, ?_, ?_⟩
  · rw [hγ, mfderiv_comp t (he.comp _ ((contMDiff_circleExp (m := 1)).mdifferentiableAt
      one_ne_zero)) hd.differentiableAt.mdifferentiableAt, hAB, mfderiv_eq_fderiv]
    have h1 : fderiv ℝ (fun s : ℝ => 2 * π * s) t (1 : ℝ) = 2 * π := hd.deriv
    exact congrArg (fun s => A (B s)) h1.symm
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨_, rfl⟩)
  rintro _ ⟨v, rfl⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (K := ℝ) _ hB0).1 finrank_euclideanSpace_fin v
  exact Submodule.mem_span_singleton.2 ⟨c, hc ▸ (A.map_smul c _).symm⟩

/-- Two maps on the circle are transverse, in the official sense, exactly when at their common
points the velocities of the curves `t ↦ e (exp (2πit))` span the tangent space. -/
theorem transverse_iff {e e' : Circle → N} {γ γ' : ℝ → N}
    (he : MDifferentiable (𝓡 1) I e) (he' : MDifferentiable (𝓡 1) I e')
    (h : ∀ t, e (Circle.exp (2 * π * t)) = γ t) (h' : ∀ t, e' (Circle.exp (2 * π * t)) = γ' t) :
    Manifold.Transverse (𝓡 1) (𝓡 1) I e e' ↔ ∀ s t, γ s = γ' t → ∀ v v' : E,
      v = mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) → v' = mfderiv 𝓘(ℝ, ℝ) I γ' t (1 : ℝ) →
        Submodule.span ℝ {v, v'} = ⊤ := by
  have key (s t : ℝ) : Surjective (Manifold.sumDeriv (𝓡 1) (𝓡 1) I e e'
      (Circle.exp (2 * π * s)) (Circle.exp (2 * π * t))) ↔ ∀ v v' : E,
      v = mfderiv 𝓘(ℝ, ℝ) I γ s (1 : ℝ) → v' = mfderiv 𝓘(ℝ, ℝ) I γ' t (1 : ℝ) →
        Submodule.span ℝ {v, v'} = ⊤ := by
    obtain ⟨A, v, hA, hv, hr⟩ := exists_mfderiv_range_eq h (he (Circle.exp (2 * π * s)))
    obtain ⟨A', v', hA', hv', hr'⟩ := exists_mfderiv_range_eq h' (he' (Circle.exp (2 * π * t)))
    rw [← LinearMap.range_eq_top, Manifold.sumDeriv, ← hA, ← hA', LinearMap.range_coprod]
    change LinearMap.range A.toLinearMap ⊔ LinearMap.range A'.toLinearMap = ⊤ ↔ _
    rw [hr, hr', ← Submodule.span_insert]
    refine ⟨fun hs w w' hw hw' => ?_, fun hs => hs v v' hv hv'⟩
    rwa [show w = v from hw.trans hv.symm, show w' = v' from hw'.trans hv'.symm]
  have hexp (z : Circle) : ∃ t, Circle.exp (2 * π * t) = z :=
    ⟨(z : ℂ).arg / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩
  constructor
  · intro ht s t hst
    exact (key s t).1 (ht _ _ (by rw [h, h', hst]))
  · intro ht z w hzw
    obtain ⟨s, rfl⟩ := hexp z
    obtain ⟨t, rfl⟩ := hexp w
    exact (key s t).2 (ht s t (by rw [← h, ← h', hzw]))

end Range

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {U : Opens F}

open Links.Surface (onCircle onCircle_exp range_onCircle contMDiff_onCircle injective_onCircle)

/-- Every point of the unit circle is `exp (2πit)` for some `t`. -/
theorem exists_exp_eq (z : Circle) : ∃ t : ℝ, Circle.exp (2 * π * t) = z :=
  ⟨(z : ℂ).arg / (2 * π), by rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]⟩

/-- The velocity of the curve on the circle vanishes nowhere. -/
theorem injective_mfderiv_onCircle (γ : Canon.SimpleClosedCurve (𝓡 2) F) (z : Circle) :
    Injective (mfderiv (𝓡 1) (𝓡 2) (onCircle γ) z) := by
  obtain ⟨t, rfl⟩ := exists_exp_eq z
  obtain ⟨A, v, hA, hv, hr⟩ := exists_mfderiv_range_eq (onCircle_exp γ) (t := t)
    ((contMDiff_onCircle γ).mdifferentiableAt (by simp))
  rw [← hA]
  refine Manifold.injective_of_ne_zero_of_finrank_eq_one (V := EuclideanSpace ℝ (Fin 1)) (A := A)
    (by simp) fun h0 => γ.immersion t (hv.symm.trans ?_)
  have h1 : v ∈ LinearMap.range A.toLinearMap := hr ▸ Submodule.mem_span_singleton_self v
  obtain ⟨w, rfl⟩ := h1
  rw [h0]
  rfl

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- A smooth curve on the circle in a surface without boundary is non-separating in the official
sense if it is injective and its complement is preconnected. -/
theorem isNonseparatingCurve_range {f : Circle → U} (hf : ContMDiff (𝓡 1) (𝓡 2) ∞ f)
    (hinj : Injective f) (hc : IsPreconnected (range f)ᶜ) :
    Surface.IsNonseparatingCurve (range f) := by
  refine ⟨⟨f, (hf.continuous.isClosedEmbedding hinj).isEmbedding, rfl⟩, ?_, hc⟩
  rw [nonempty_compl]
  intro h
  have h1 := Manifold.interior_range_eq_empty_of_contMDiff (by simp)
    (hf.comp (contMDiff_circleExp (m := ∞)))
  rw [Surjective.range_comp fun z => ⟨_, Circle.exp_arg z⟩, h, interior_univ] at h1
  exact (h1 ▸ mem_univ (f 1) : f 1 ∈ (∅ : Set U))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The complement of a set of points of `U` in `U`, as a subset of the surface. -/
theorem isPreconnected_compl_iff {R : Set U} :
    IsPreconnected Rᶜ ↔ IsPreconnected ((U : Set F) \ Subtype.val '' R) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, image_compl_eq_range_sdiff_image
    Subtype.val_injective, Subtype.range_coe]
  rfl

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- The differential of the inclusion of `U` in the surface is bijective. -/
theorem bijective_mfderiv_val (x : U) :
    Bijective (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : U → F) x) :=
  (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
    (U.isLocalDiffeomorph_val (n := ∞) x) (by simp)).bijective

/-- An official non-separating curve is determined by its map on the circle. -/
theorem ext_toFun {c d : Published2.NonseparatingCurve (𝓡 2) U} (h : ∀ z, c z = d z) : c = d := by
  obtain ⟨f, _, _, _, _⟩ := c
  obtain ⟨g, _, _, _, _⟩ := d
  obtain rfl : f = g := funext h
  rfl

/-- A curve of `U` that does not separate it as an official non-separating curve. -/
def toOfficial (a : Canon.NonseparatingCurve (U : Set F)) :
    Published2.NonseparatingCurve (𝓡 2) U :=
  have ha (z : Circle) : onCircle a.1 z ∈ U := a.2.1 (range_onCircle a.1 ▸ mem_range_self z)
  have hs : ContMDiff (𝓡 1) (𝓡 2) ∞ fun z => (⟨onCircle a.1 z, ha z⟩ : U) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 (contMDiff_onCircle a.1)
  have hi : Injective fun z => (⟨onCircle a.1 z, ha z⟩ : U) :=
    fun _ _ h => injective_onCircle a.1 (congrArg Subtype.val h)
  { toFun z := ⟨onCircle a.1 z, ha z⟩
    contMDiff := hs
    injective := hi
    injective_mfderiv z := by
      have h := injective_mfderiv_onCircle a.1 z
      have hc : onCircle a.1 = Subtype.val ∘ fun z => (⟨onCircle a.1 z, ha z⟩ : U) := rfl
      rw [hc, mfderiv_comp z ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp))] at h
      exact Injective.of_comp h
    isNonseparatingCurve := isNonseparatingCurve_range hs hi <| isPreconnected_compl_iff.2 <| by
      rw [← range_comp]
      exact (range_onCircle a.1).symm ▸ a.2.2 }

/-- An official non-separating curve with its parameter of period one. -/
def ofOfficial (c : Published2.NonseparatingCurve (𝓡 2) U) :
    Canon.NonseparatingCurve (U : Set F) :=
  have hc : ContMDiff (𝓡 1) (𝓡 2) ∞ fun z => (c z : F) := contMDiff_subtype_val.comp c.contMDiff
  have hr : range (fun t : ℝ => (c (Circle.exp (2 * π * t)) : F)) = Subtype.val '' range c := by
    rw [← range_comp]
    exact Surjective.range_comp exists_exp_eq fun z => (c z : F)
  { val :=
    { toFun t := (c (Circle.exp (2 * π * t)) : F)
      contMDiff_toFun :=
        hc.comp (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)
      periodic t := by
        beta_reduce
        rw [mul_add, mul_one, Circle.periodic_exp]
      injective_mod s t h := by
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (c.injective (Subtype.ext h))
        have h2 : (2 * π) * s = (2 * π) * (t + m) := by linarith
        have h3 := mul_left_cancel₀ (by positivity) h2
        exact ⟨-m, by push_cast; linarith⟩
      immersion t h := by
        obtain ⟨A, v, hA, hv, hr⟩ := exists_mfderiv_range_eq (e := fun z => (c z : F))
          (fun t => rfl) (t := t) (hc.mdifferentiableAt (by simp))
        have hA' : Injective A := by
          rw [hA]
          change Injective (mfderiv (𝓡 1) (𝓡 2) (Subtype.val ∘ c) _)
          rw [mfderiv_comp _ ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
            (c.contMDiff.mdifferentiableAt (by simp))]
          exact (bijective_mfderiv_val _).1.comp (c.injective_mfderiv _)
        have h1 : A (EuclideanSpace.single 0 1) ∈ Submodule.span ℝ {v} := hr ▸ ⟨_, rfl⟩
        rw [show v = 0 from hv.trans h, Submodule.span_zero_singleton, Submodule.mem_bot] at h1
        have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) => w 0)
          (hA' (h1.trans A.map_zero.symm))
        simp at h2 }
    property := by
      refine ⟨hr.subset.trans ?_, ?_⟩
      · rintro _ ⟨x, -, rfl⟩
        exact x.2
      · change IsPreconnected (_ \ range fun t : ℝ => (c (Circle.exp (2 * π * t)) : F))
        exact hr.symm ▸ isPreconnected_compl_iff.1 c.isNonseparatingCurve.2.isPreconnected }

/-- The curves of `U` that do not separate it, with their parameter of period one, are the official
non-separating curves of `U`. -/
def equiv : Canon.NonseparatingCurve (U : Set F) ≃ Published2.NonseparatingCurve (𝓡 2) U where
  toFun := toOfficial
  invFun := ofOfficial
  left_inv a := Subtype.ext (Canon.SimpleClosedCurve.ext_toFun (funext (onCircle_exp a.1)))
  right_inv c := ext_toFun fun z => Subtype.ext <| by
    obtain ⟨t, rfl⟩ := exists_exp_eq z
    exact onCircle_exp (ofOfficial c).1 t

/-- The value of the official curve at `exp (2πit)`. -/
theorem equiv_exp (a : Canon.NonseparatingCurve (U : Set F)) (t : ℝ) :
    (equiv a (Circle.exp (2 * π * t)) : F) = a.1 t :=
  onCircle_exp a.1 t

/-- The official curve has the same points. -/
theorem image_range_equiv (a : Canon.NonseparatingCurve (U : Set F)) :
    Subtype.val '' range (equiv a) = a.1.range := by
  rw [← range_comp]
  exact range_onCircle a.1

/-- The velocity in the surface is the image of that in `U`. -/
theorem exists_velocity_eq (a : Canon.NonseparatingCurve (U : Set F)) (t : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 2),
      v = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => equiv a (Circle.exp (2 * π * t))) t (1 : ℝ) ∧
        a.1.velocity t = mfderiv (𝓡 2) (𝓡 2) (Subtype.val : U → F)
          (equiv a (Circle.exp (2 * π * t))) v := by
  refine ⟨_, rfl, ?_⟩
  have h : a.1.toFun = Subtype.val ∘ fun t : ℝ => equiv a (Circle.exp (2 * π * t)) :=
    funext fun t => (equiv_exp a t).symm
  have hs : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t : ℝ => equiv a (Circle.exp (2 * π * t)) :=
    (equiv a).contMDiff.comp
      (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)
  rw [Canon.SimpleClosedCurve.velocity, h, mfderiv_comp t
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))]
  rfl

/-- Curves of `U` are transverse exactly when the official curves are. -/
theorem isTransverse_iff (a b : Canon.NonseparatingCurve (U : Set F)) :
    a.1.IsTransverse b.1 ↔ Manifold.Transverse (𝓡 1) (𝓡 1) (𝓡 2) (equiv a) (equiv b) := by
  rw [transverse_iff ((equiv a).contMDiff.mdifferentiable (by simp))
    ((equiv b).contMDiff.mdifferentiable (by simp)) (fun _ => rfl) fun _ => rfl]
  refine forall₂_congr fun s t => ?_
  rw [← equiv_exp, ← equiv_exp, Subtype.val_inj]
  refine forall_congr' fun hst => ?_
  obtain ⟨v, hv, hav⟩ := exists_velocity_eq a s
  obtain ⟨w, hw, hbw⟩ := exists_velocity_eq b t
  have hL := bijective_mfderiv_val (F := F) (equiv a (Circle.exp (2 * π * s)))
  rw [← hst] at hbw
  rw [hav, hbw]
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : U → F) (equiv a (Circle.exp (2 * π * s)))).toLinearMap
  have h1 : Submodule.span ℝ {L v, L w} = (Submodule.span ℝ {v, w}).map L := by
    rw [Submodule.map_span, image_pair]
  have h2 : Submodule.span ℝ {L v, L w} = ⊤ ↔ Submodule.span ℝ {v, w} = ⊤ := by
    have h3 : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).map L = ⊤ := by
      rw [Submodule.map_top, LinearMap.range_eq_top]
      exact hL.2
    conv_lhs => rw [h1, ← h3]
    exact (Submodule.map_injective_of_injective (f := L) hL.1).eq_iff
  refine h2.trans ⟨fun h v' w' hv' hw' => ?_, fun h => h v w hv hw⟩
  rwa [show v' = v from hv'.trans hv.symm, show w' = w from hw'.trans hw.symm]

/-- Curves of `U` are near each other exactly when the official curves are. -/
theorem isNear_iff (a b : Canon.NonseparatingCurve (U : Set F)) :
    a.IsNear b ↔ (equiv a).IsNear (equiv b) := by
  refine or_congr ?_ ?_
  · rw [← image_range_equiv, ← image_range_equiv, (image_injective.2 Subtype.val_injective).eq_iff]
  refine (and_congr_left' (isTransverse_iff a b)).trans (and_congr_right fun ht => ?_)
  rw [← image_range_equiv, ← image_range_equiv, ← image_inter Subtype.val_injective,
    ncard_image_of_injective _ Subtype.val_injective]
  have hf : (range (equiv a) ∩ range (equiv b)).Finite := by
    refine ((ht.finite_setOf_eq ((equiv a).contMDiff.of_le (by simp))
      ((equiv b).contMDiff.of_le (by simp)) (by simp)).image fun p => equiv a p.1).subset ?_
    rintro _ ⟨⟨z, rfl⟩, w, hw⟩
    exact ⟨(z, w), hw.symm, rfl⟩
  have := hf.to_subtype
  exact ncard_le_one_iff_subsingleton

end Published2.Links.NonseparatingCurve
