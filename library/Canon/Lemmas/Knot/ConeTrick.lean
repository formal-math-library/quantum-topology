/-
The cone trick: smooth orientation-preserving embeddings carry links to isotopic links.
-/
import Canon.Lemmas.Knot.AmbientEquivalence

/-!
# The cone trick

An orientation-preserving diffeomorphism of a finite-dimensional real normed space carries every
link to an isotopic one (`Knot.Link.isotopic_mapDiffeo_of_det_pos`).  The proof of that fact only
uses the map on the cone over the link with apex the origin, and so it applies to maps that are
not onto: this file proves it for smooth injective maps of the whole space with positive Jacobian
determinant, and then for such maps that are only given on an embedded copy of the space.

## Main results

* `Knot.Link.isotopic_of_injective_of_det_pos`: a smooth injective map `J` of the space into
  itself with positive Jacobian determinant carries every link to an isotopic link.
* `Knot.Link.isotopic_of_injOn_range`: the same for a map `G` that is smooth, injective and of
  positive Jacobian determinant on the image `V` of such a map `ρ` of the whole space, and links
  inside `V`.  Thus `G` need only be defined on an open set `V` which is a copy of the space, for
  instance the complement of a closed ray.
-/

open scoped Manifold ContDiff

namespace Knot

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n : ℕ}

/-- **Cone trick.** A smooth injective map `J` of a finite-dimensional real normed space into
itself whose Jacobian determinant is positive everywhere (an orientation-preserving smooth
embedding, which need not be onto) carries every link to an isotopic link.  The radial family
`x ↦ u⁻¹ • (J (u • x) - J 0)` joins the image of the link to its image under the differential of
`J` at the origin. -/
theorem isotopic_of_injective_of_det_pos {J : F → F} (hJ : ContDiff ℝ ∞ J)
    (hinj : Function.Injective J) (hdet : ∀ x, 0 < (fderiv ℝ J x).det)
    (L L' : Link 𝓘(ℝ, F) F n) (h : ∀ i t, L' i t = J (L i t)) : L'.IsotopicB L := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  set f : F → F := fun x => J x - J 0 with hf
  have hf1 : ContDiff ℝ ∞ f := hJ.sub contDiff_const
  have hf0 : f 0 = 0 := sub_self _
  have hfd : ∀ x, fderiv ℝ f x = fderiv ℝ J x := fun x => fderiv_sub_const _
  have hfinj : Function.Injective f := fun x y hxy => hinj (sub_left_injective hxy)
  have hinjd : ∀ x, Function.Injective (fderiv ℝ f x) := by
    intro x
    rw [hfd]
    exact ((fderiv ℝ J x).toContinuousLinearEquivOfDetNeZero (hdet x).ne').injective
  have hdet0 : (fderiv ℝ f 0).det ≠ 0 := by
    rw [hfd]
    exact (hdet 0).ne'
  set A : F ≃L[ℝ] F := (fderiv ℝ f 0).toContinuousLinearEquivOfDetNeZero hdet0 with hA
  have hAapp : ∀ x, A x = fderiv ℝ f 0 x := fun x => rfl
  have hAdet : 0 < (A : F →L[ℝ] F).det := by
    rw [hA, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero, hfd]
    exact hdet 0
  have hlin : (L.mapEquiv A).IsotopicB L := isotopic_mapEquiv_of_det_pos L A hAdet
  have hLd : ∀ i t, HasDerivAt (L i) (deriv (L i) t) t := fun i t =>
    ((L.contDiff i).differentiable (by simp) t).hasDerivAt
  have hrad : (L.mapEquiv A).IsotopicB (L'.translate (-J 0)) := by
    refine isotopic_of_curveFamily _ _
      (fun u i t => Hadamard.meanFDeriv f (u • L i t) (L i t)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, L i p.2) :=
        contDiff_fst.prodMk ((L.contDiff i).comp contDiff_snd)
      exact (Hadamard.contDiff_meanFDeriv_smul_apply hf1).comp h1
    · intro u _ i t
      simp only [L.periodic i t]
    · intro u _ i t
      by_cases hu : u = 0
      · subst hu
        have heq : (fun s => Hadamard.meanFDeriv f ((0 : ℝ) • L i s) (L i s)) =
            fun s => fderiv ℝ f 0 (L i s) := by
          funext s
          rw [zero_smul, Hadamard.meanFDeriv_zero]
        rw [heq]
        have hd : HasDerivAt (fun s => fderiv ℝ f 0 (L i s)) (fderiv ℝ f 0 (deriv (L i) t)) t :=
          (fderiv ℝ f 0).hasFDerivAt.comp_hasDerivAt t (hLd i t)
        rw [hd.deriv]
        intro h0
        exact L.deriv_ne_zero i t (hinjd 0 (by rw [h0, map_zero]))
      · have heq : (fun s => Hadamard.meanFDeriv f (u • L i s) (L i s)) =
            fun s => u⁻¹ • f (u • L i s) := by
          funext s
          exact Hadamard.meanFDeriv_smul_apply hf1 hf0 hu _
        rw [heq]
        have hd1 : HasDerivAt (fun s => u • L i s) (u • deriv (L i) t) t :=
          (hLd i t).const_smul u
        have hd : HasDerivAt (fun s => u⁻¹ • f (u • L i s))
            (u⁻¹ • fderiv ℝ f (u • L i t) (u • deriv (L i) t)) t :=
          (((hf1.differentiable (by simp)) (u • L i t)).hasFDerivAt.comp_hasDerivAt t
            hd1).const_smul u⁻¹
        rw [hd.deriv, map_smul, smul_smul, inv_mul_cancel₀ hu, one_smul]
        intro h0
        exact L.deriv_ne_zero i t (hinjd _ (by rw [h0, map_zero]))
    · intro u _ i j s t hst
      by_cases hu : u = 0
      · subst hu
        simp only [zero_smul, Hadamard.meanFDeriv_zero] at hst
        exact L.injective (hinjd 0 hst)
      · rw [Hadamard.meanFDeriv_smul_apply hf1 hf0 hu,
          Hadamard.meanFDeriv_smul_apply hf1 hf0 hu] at hst
        have h2 : f (u • L i s) = f (u • L j t) :=
          smul_right_injective F (inv_ne_zero hu) hst
        exact L.injective (smul_right_injective F hu (hfinj h2))
    · intro i t
      simp only [zero_smul, Hadamard.meanFDeriv_zero, mapEquiv_apply, hAapp]
    · intro i t
      rw [Hadamard.meanFDeriv_smul_apply hf1 hf0 one_ne_zero, translate_apply, h i t]
      simp [hf, sub_eq_add_neg]
  exact ((translate_isotopic L' (-J 0)).symm.trans hrad.symm).trans hlin

/-- A link inside the image of a smooth injective map `ρ` with invertible differentials is the
image under `ρ` of a link. -/
theorem exists_eq_comp_of_forall_mem_range {ρ : F → F} (hρ : ContDiff ℝ ∞ ρ)
    (hρi : Function.Injective ρ) (hρd : ∀ x, (fderiv ℝ ρ x).det ≠ 0) (L : Link 𝓘(ℝ, F) F n)
    (hL : ∀ i t, L i t ∈ Set.range ρ) :
    ∃ L₀ : Link 𝓘(ℝ, F) F n, ∀ i t, ρ (L₀ i t) = L i t := by
  classical
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  choose γ hγ using hL
  have hρdiff : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hsmooth : ∀ i, ContDiff ℝ ∞ (γ i) := by
    intro i
    rw [contDiff_iff_contDiffAt]
    intro t₀
    set a := γ i t₀ with ha
    set f' : F ≃L[ℝ] F := (fderiv ℝ ρ a).toContinuousLinearEquivOfDetNeZero (hρd a) with hf'
    have hf'd : HasFDerivAt ρ (f' : F →L[ℝ] F) a := by
      rw [hf', ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
      exact (hρdiff a).hasFDerivAt
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hg : ContDiffAt ℝ ∞ (hρ.contDiffAt.localInverse hf'd hn) (ρ a) :=
      hρ.contDiffAt.to_localInverse hf'd hn
    have hright : ∀ᶠ y in nhds (ρ a), ρ (hρ.contDiffAt.localInverse hf'd hn y) = y :=
      (hρ.contDiffAt.hasStrictFDerivAt' hf'd hn).eventually_right_inverse
    have hcont : Filter.Tendsto (L i) (nhds t₀) (nhds (ρ a)) := by
      rw [ha, hγ i t₀]
      exact (L.contDiff i).continuous.continuousAt
    have hev : γ i =ᶠ[nhds t₀] fun t => hρ.contDiffAt.localInverse hf'd hn (L i t) := by
      filter_upwards [hcont.eventually hright] with t ht
      exact hρi (by rw [ht, hγ i t])
    have hcomp : ContDiffAt ℝ ∞ (fun t => hρ.contDiffAt.localInverse hf'd hn (L i t)) t₀ := by
      have hg' : ContDiffAt ℝ ∞ (hρ.contDiffAt.localInverse hf'd hn) (L i t₀) := by
        rw [← hγ i t₀]
        exact hg
      exact hg'.comp t₀ (L.contDiff i).contDiffAt
    exact hcomp.congr_of_eventuallyEq hev
  have hγd : ∀ i t, HasDerivAt (γ i) (deriv (γ i) t) t := fun i t =>
    ((hsmooth i).differentiable (by simp) t).hasDerivAt
  refine ⟨ofContDiff γ hsmooth (fun i t => hρi ?_) (fun i t h0 => ?_) fun i j s t hst => ?_,
    fun i t => hγ i t⟩
  · rw [hγ, hγ, L.periodic i t]
  · have hd : HasDerivAt (fun s => ρ (γ i s)) (fderiv ℝ ρ (γ i t) (deriv (γ i) t)) t :=
      (hρdiff (γ i t)).hasFDerivAt.comp_hasDerivAt t (hγd i t)
    have heq : (fun s => ρ (γ i s)) = L i := funext fun s => hγ i s
    rw [heq, h0, map_zero] at hd
    exact L.deriv_ne_zero i t hd.deriv
  · exact L.injective (by rw [← hγ i s, ← hγ j t, hst])

/-- **Cone trick on a copy of the space.** Let `ρ` be a smooth injective map of a
finite-dimensional real normed space into itself with positive Jacobian determinant, with image
inside an open set `V`, and let `G` be smooth and injective on `V` with positive Jacobian
determinant there.  Then `G` carries every link that lies in the image of `ρ` to an isotopic
link.  So a smooth orientation-preserving open embedding of an open set `V` preserves the
isotopy classes of the links that lie in an embedded copy of the whole space inside `V`. -/
theorem isotopic_of_injOn_range {ρ G : F → F} {V : Set F} (hV : IsOpen V)
    (hρ : ContDiff ℝ ∞ ρ) (hρi : Function.Injective ρ) (hρd : ∀ x, 0 < (fderiv ℝ ρ x).det)
    (hρV : Set.range ρ ⊆ V) (hG : ContDiffOn ℝ ∞ G V) (hGi : Set.InjOn G V)
    (hGd : ∀ x ∈ V, 0 < (fderiv ℝ G x).det) (L L' : Link 𝓘(ℝ, F) F n)
    (hL : ∀ i t, L i t ∈ Set.range ρ) (h : ∀ i t, L' i t = G (L i t)) : L'.IsotopicB L := by
  obtain ⟨L₀, hL₀⟩ := exists_eq_comp_of_forall_mem_range hρ hρi (fun x => (hρd x).ne') L hL
  have hmem : ∀ x, ρ x ∈ V := fun x => hρV ⟨x, rfl⟩
  have hGat : ∀ x, ContDiffAt ℝ ∞ G (ρ x) := fun x =>
    hG.contDiffAt (hV.mem_nhds (hmem x))
  have hJ : ContDiff ℝ ∞ (G ∘ ρ) := by
    rw [contDiff_iff_contDiffAt]
    exact fun x => (hGat x).comp x hρ.contDiffAt
  have hJi : Function.Injective (G ∘ ρ) := fun x y hxy => hρi (hGi (hmem x) (hmem y) hxy)
  have hJd : ∀ x, 0 < (fderiv ℝ (G ∘ ρ) x).det := by
    intro x
    have h1 : fderiv ℝ (G ∘ ρ) x = (fderiv ℝ G (ρ x)).comp (fderiv ℝ ρ x) :=
      fderiv_comp x ((hGat x).differentiableAt (by simp)) ((hρ.differentiable (by simp)) x)
    rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
    exact mul_pos (hGd _ (hmem x)) (hρd x)
  have h1 : L'.IsotopicB L₀ := isotopic_of_injective_of_det_pos hJ hJi hJd L₀ L' fun i t => by
    rw [h i t, ← hL₀ i t]
    rfl
  have h2 : L.IsotopicB L₀ := isotopic_of_injective_of_det_pos hρ hρi hρd L₀ L fun i t =>
    (hL₀ i t).symm
  exact h1.trans h2.symm

end Link

end Knot
