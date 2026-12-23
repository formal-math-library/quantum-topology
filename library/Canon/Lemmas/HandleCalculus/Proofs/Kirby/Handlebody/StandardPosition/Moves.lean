/-
Moving the dotted circles of a diagram onto round circles.
-/
import Canon.HandleCalculus.KirbyDiagram
import Canon.Bridge.Proofs.Kirby.DotTorus
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Handlebody.StandardPosition.Germ
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.BallMoves
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Round dotted circles

Components of a link that bound disjoint discs shrink along their discs to small circles about
the centres, which balls around the centres carry onto circles `{w = c}` of the sphere; the rest
of the link follows.

## Main results

* `HandleCalculus.exists_isotopicB_shrink`: the components shrink along their discs.
* `HandleCalculus.exists_isotopicB_roundDots`: they become round circles.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The 3-sphere. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ}

/-- A link follows a smooth family of diffeomorphisms that starts at the identity by an isotopy. -/
private theorem isotopicB_mapDiffeo_family (L : Knot.Link (𝓡 3) S3 n)
    {ψ : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × S3 => ψ p.1 p.2)
    (h0 : ∀ x, ψ 0 x = x) : L.IsotopicB (L.mapDiffeo (ψ 1)) :=
  (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => (h0 (L i t)).symm)).trans
    (Knot.Link.isotopic_of_isSmoothFamily (F := fun u => L.mapDiffeo (ψ u))
      (fun i => hψ.comp (contMDiff_fst.prodMk ((L.contMDiff i).comp contMDiff_snd))) 0 1)

/-- Components with disjoint spanning discs shrink to circles about the centres of their discs,
the whole link following by an isotopy. -/
theorem exists_isotopicB_shrink (L : Knot.Link (𝓡 3) S3 n) {d : Set (Fin n)}
    {Δ : Fin n → ℂ → S3} (hΔ : IsSpanningDiscFamily L d Δ) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (hr1 : ∀ i, r i ≤ 1) :
    ∃ L' : Knot.Link (𝓡 3) S3 n, L.IsotopicB L' ∧
      ∀ i ∈ d, ∀ t : ℝ, L' i t = Δ i (r i • Complex.exp (t * Complex.I)) := by
  classical
  let f : Fin (Fintype.card d) ↪ Fin n :=
    (Fintype.equivFin d).symm.toEmbedding.trans (Embedding.subtype _)
  have hfd : ∀ j, f j ∈ d := fun j => ((Fintype.equivFin d).symm j).2
  let l : Fin n → ℝ → ℝ := fun i u => 1 + Real.smoothTransition u * (r i - 1)
  have hl : ∀ i u, 0 < l i u ∧ l i u ≤ 1 := fun i u =>
    ⟨by nlinarith [hr i, hr1 i, Real.smoothTransition.le_one u, Real.smoothTransition.nonneg u],
      by nlinarith [hr1 i, Real.smoothTransition.nonneg u]⟩
  have hmem : ∀ i u (t : ℝ), l i u • Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 :=
    fun i u t => by
      rw [mem_closedBall_zero_iff, norm_smul_of_nonneg (hl i u).1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact (hl i u).2
  have hexp : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (t * Complex.I) :=
    (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have hsm : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
      fun p : ℝ × ℝ => Δ (f j) (l (f j) p.1 • Complex.exp (p.2 * Complex.I)) := fun j => by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => l (f j) p.1 • Complex.exp (p.2 * Complex.I) :=
      (contDiff_const.add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        contDiff_const)).smul (hexp.comp contDiff_snd)
    have h2 := (hΔ.1 _ (hfd j)).1.comp h.contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h2
  let G : ℝ → Knot.Link (𝓡 3) S3 (Fintype.card d) := fun u =>
    { isManifold := L.isManifold
      t2Space := L.t2Space
      toFun := fun j t => Δ (f j) (l (f j) u • Complex.exp (t * Complex.I))
      contMDiff' := fun j => (hsm j).comp (contMDiff_const.prodMk contMDiff_id)
      periodic' := fun j t => by
        show Δ (f j) (_ • Complex.exp ((t + 2 * Real.pi : ℝ) * Complex.I)) = _
        rw [Complex.ofReal_add, add_mul, Complex.exp_add,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, mul_one]
      mfderiv_ne_zero' := fun j t h => by
        have hγ : HasDerivAt (fun s : ℝ => l (f j) u • Complex.exp (s * Complex.I))
            (l (f j) u • (Complex.exp (t * Complex.I) * Complex.I)) t := by
          have h := ((((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp).const_smul
            (l (f j) u))
          simpa [Pi.smul_def] using h
        have hc := mfderiv_comp (I' := 𝓘(ℝ, ℂ)) t
          ((hΔ.1 _ (hfd j)).1.mdifferentiableAt (by simp))
          hγ.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
        have hm := hγ.hasFDerivAt.hasMFDerivAt.mfderiv
        have h1 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (Δ (f j)) (l (f j) u • Complex.exp (t * Complex.I))
            (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => l (f j) u • Complex.exp (s * Complex.I)) t
              (1 : ℝ)) = 0 := DFunLike.congr_fun (hc.symm.trans h) (1 : ℝ)
        rw [hm] at h1
        have h2 := (hΔ.1 _ (hfd j)).2.2.1 _ (hmem (f j) u t) (h1.trans (map_zero _).symm)
        have h3 : (1 : ℝ) • (l (f j) u • (Complex.exp (t * Complex.I) * Complex.I)) = (0 : ℂ) := h2
        simp [(hl (f j) u).1.ne', Complex.I_ne_zero] at h3
      injective' := fun i j s t h => by
        obtain rfl : i = j := f.injective <| by
          by_contra hne
          exact disjoint_left.1 (hΔ.2 _ (hfd i) _ (hfd j) hne) (mem_image_of_mem _ (hmem _ u s))
            ⟨_, hmem _ u t, h.symm⟩
        have h1 := smul_right_injective ℂ (hl (f i) u).1.ne'
          ((hΔ.1 _ (hfd i)).2.1 (hmem _ u s) (hmem _ u t) h)
        obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
        refine ⟨rfl, k, ?_⟩
        have := congrArg Complex.im hk
        simp at this
        linarith }
  have hG : Knot.Link.IsSmoothFamily G := hsm
  have hiso : (L.sublink f).IsotopicB (G 1) := by
    refine (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun j t => ?_)).trans
      (Knot.Link.isotopic_of_isSmoothFamily hG 0 1)
    show L (f j) t = Δ (f j) _
    rw [show l (f j) 0 = 1 by simp [l], one_smul]
    exact ((hΔ.1 _ (hfd j)).2.2.2 t).symm
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hiso.exists_diffeomorph_family_sphere
  refine ⟨L.mapDiffeo (ψ 1), isotopicB_mapDiffeo_family L hψ fun x => by rw [hψ0]; rfl,
    fun i hi t => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, f j = i := ⟨Fintype.equivFin d ⟨i, hi⟩, by simp [f]⟩
  show ψ 1 (L (f j) t) = _
  rw [show L (f j) t = L.sublink f j t from rfl, hψ1 j t]
  show Δ (f j) _ = _
  rw [show l (f j) 1 = r (f j) by simp [l]]

/-- The reflection of space keeps the horizontal plane. -/
private theorem flipSpace_flat {A : E3 ≃ₗᵢ[ℝ] E3}
    (hA : A = LinearIsometryEquiv.refl ℝ E3 ∨ A = Calculus.flipSpace) (a b : ℝ) :
    A !₂[a, b, 0] = !₂[a, b, 0] := by
  rcases hA with rfl | rfl
  · rfl
  · refine Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_)
    simp [PiLp.inner_apply, Matrix.cons_val_two]

/-- Flat discs of the sphere, one for each of finitely many directions, with their centres. -/
private theorem exists_flatDiscs (n : ℕ) :
    ∃ (ζ : Fin n → ℂ) (Δ : Fin n → ℂ → S3), (∀ i, ‖ζ i‖ = 1) ∧ Injective ζ ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (Δ i)) ∧
      (∀ i, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (Δ i) 0)) ∧
      ∀ i z, (Δ i z : EuclideanSpace ℝ (Fin 4)) =
        (√(1 + ‖z‖ ^ 2))⁻¹ • !₂[z.re, z.im, (ζ i).re, (ζ i).im] := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let ζ : Fin n → ℂ := fun i => Circle.exp ((i : ℝ) / n)
  have hζ : ∀ i, ‖ζ i‖ = 1 := fun i => Circle.norm_coe _
  let F : Fin n → ℂ → EuclideanSpace ℝ (Fin 4) := fun i z =>
    (√(1 + ‖z‖ ^ 2))⁻¹ • !₂[z.re, z.im, (ζ i).re, (ζ i).im]
  have hF1 : ∀ i z, ‖F i z‖ = 1 := fun i z => by
    have hw : (ζ i).re ^ 2 + (ζ i).im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq (ζ i)
      rw [hζ, Complex.normSq_apply] at this
      linarith [sq (ζ i).re, sq (ζ i).im]
    rw [norm_smul_of_nonneg (by positivity), EuclideanSpace.norm_eq, Fin.sum_univ_four,
      inv_mul_eq_one₀ (Real.sqrt_pos.2 (by positivity)).ne']
    congr 1
    simp [Complex.sq_norm, Complex.normSq_apply]
    linarith [sq z.re, sq z.im]
  have hFs : ∀ i, ContDiff ℝ ∞ (F i) := fun i => by
    have h1 : ContDiff ℝ ∞ fun z : ℂ => !₂[z.re, z.im, (ζ i).re, (ζ i).im] := by
      refine contDiff_euclidean.2 fun k => ?_
      fin_cases k
      exacts [Complex.reCLM.contDiff, Complex.imCLM.contDiff, contDiff_const, contDiff_const]
    exact (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun z => by positivity).inv fun z =>
      (Real.sqrt_pos.2 (by positivity)).ne').smul h1
  let Δ : Fin n → ℂ → S3 := fun i z => ⟨F i z, mem_sphere_zero_iff_norm.2 (hF1 i z)⟩
  have hΔs : ∀ i, ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (Δ i) := fun i =>
    ContMDiff.codRestrict_sphere (hFs i).contMDiff fun z => mem_sphere_zero_iff_norm.2 (hF1 i z)
  refine ⟨ζ, Δ, hζ, fun i j h => ?_, hΔs, fun i => ?_, fun i z => rfl⟩
  · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.ext h)
    have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    have hi : ((i : ℝ)) / n < 1 := (div_lt_one hn).2 (by exact_mod_cast i.isLt)
    have hj : ((j : ℝ)) / n < 1 := (div_lt_one hn).2 (by exact_mod_cast j.isLt)
    have hi0 : 0 ≤ (i : ℝ) / n := by positivity
    have hj0 : 0 ≤ (j : ℝ) / n := by positivity
    obtain rfl : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hlt | hgt
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [Real.two_le_pi]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hgt
        nlinarith [Real.two_le_pi]
    simp only [Int.cast_zero, zero_mul, add_zero, div_left_inj' hn.ne'] at hk
    exact Fin.ext (by exact_mod_cast hk)
  · let P : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ :=
      Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 4)) +
        Complex.I • Complex.ofRealCLM.comp (EuclideanSpace.proj (1 : Fin 4))
    have hP : P ∘ F i = Knot.radialShrink 1 := funext fun z => by
      apply Complex.ext <;>
        simp [P, F, Knot.radialShrink, Complex.sq_norm, mul_comm]
    have hd : Injective (fderiv ℝ (F i) 0) := by
      have h := P.hasFDerivAt.comp (0 : ℂ) ((hFs i).differentiable (by simp) 0).hasFDerivAt
      rw [hP] at h
      intro u v e
      refine Knot.fderiv_radialShrink_injective zero_le_one 0 ?_
      rw [h.fderiv]
      exact congrArg P e
    have hc := mfderiv_comp (0 : ℂ) (contMDiff_coe_sphere.mdifferentiable (n := ∞) (by simp) _)
      ((hΔs i).mdifferentiable (by simp) 0)
    intro u v e
    refine hd ?_
    have he : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (F i) 0 = fderiv ℝ (F i) 0 :=
      mfderiv_eq_fderiv
    rw [← he]
    exact (DFunLike.congr_fun hc u).trans ((congrArg _ e).trans (DFunLike.congr_fun hc v).symm)

/-- Components with disjoint spanning discs are carried by an isotopy of the link onto round
circles `{w = c}` of the sphere with different `c`. -/
theorem exists_isotopicB_roundDots (L : Knot.Link (𝓡 3) S3 n) {d : Set (Fin n)}
    (hd : ∃ Δ, IsSpanningDiscFamily L d Δ) :
    ∃ (L' : Knot.Link (𝓡 3) S3 n) (c : Fin n → ℂ), L.IsotopicB L' ∧ (∀ i ∈ d, ‖c i‖ < 1) ∧
      InjOn c d ∧ ∀ i ∈ d, ∀ t : ℝ,
        (L' i t : EuclideanSpace ℝ (Fin 4)) = Kirby.overDisc ((Circle.exp t : ℂ), c i) := by
  classical
  obtain ⟨Δ, hΔ⟩ := hd
  obtain ⟨ζ, Δ', hζ, hζinj, hΔ's, hΔ'i, hΔ'⟩ := exists_flatDiscs n
  have h0 : InjOn (fun i => Δ i 0) d := fun i hi j hj h => by
    by_contra hne
    exact disjoint_left.1 (hΔ.2 i hi j hj hne) (mem_image_of_mem _ (by simp)) ⟨0, by simp, h.symm⟩
  have h0' : Injective fun i => Δ' i 0 := fun i j h => by
    have h1 : (Δ' i 0 : EuclideanSpace ℝ (Fin 4)) = Δ' j 0 := congrArg Subtype.val h
    rw [hΔ', hΔ'] at h1
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_one, inv_one, one_smul] at h1
    exact hζinj (Complex.ext (congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) h1)
      (congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) h1))
  obtain ⟨V, hV, hVd⟩ := (Set.toFinite ((fun i => Δ i 0) '' d)).t2_separation
  obtain ⟨V', hV', hVd'⟩ := (Set.toFinite (range fun i => Δ' i 0)).t2_separation
  choose φ a hφ hφi hφV ha ha1 hφc using fun i : d => exists_discGerm (hΔ.1 i i.2).1
    ((hΔ.1 i i.2).2.2.1 0 (by simp)) (hV (Δ i 0)).2 (hV (Δ i 0)).1
  choose φ' a' hφ' hφi' hφV' ha' ha1' hφc' using fun i : d => exists_discGerm (hΔ's i)
    (hΔ'i i) (hV' (Δ' i 0)).2 (hV' (Δ' i 0)).1
  let o : Canon.ManifoldOrientation (𝓡 3) S3 := Canon.ManifoldOrientation.sphere 3
  let p : Orientation ℝ E3 (Fin (Module.finrank ℝ E3)) :=
    (Module.finBasis ℝ E3).orientation
  choose A hA hAo using fun i => Calculus.exists_oriented_reparam o p (hφ i 0)
  choose A' hA' hAo' using fun i => Calculus.exists_oriented_reparam o p (hφ' i 0)
  have hloc : ∀ {e : E3 → S3}, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ e → ∀ B : E3 ≃ₗᵢ[ℝ] E3,
      IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (e ∘ B) := fun he B x =>
    IsLocalDiffeomorphAt.comp _ _
      (B.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph x) (he _)
  have : PreconnectedSpace S3 := Subtype.preconnectedSpace (isPreconnected_sphere (by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ _)
  obtain ⟨g, ⟨Φ, hΦ, -, hΦ0, hΦ1, -⟩, hge⟩ :=
    Calculus.exists_isIsotopicToIdIn_balls (U := univ) isOpen_univ
      (isPreconnected_univ (α := S3)) (p := p) (e := fun i => φ i ∘ A i)
      (e' := fun i => φ' i ∘ A' i) (fun i => hloc (hφ i) _)
      (fun i => (hφi i).comp (A i).injective) (fun i => subset_univ _)
      (fun i j hij => (hVd (mem_image_of_mem _ i.2) (mem_image_of_mem _ j.2)
        fun h => hij (Subtype.ext (h0 i.2 j.2 h))).mono
          ((range_comp_subset_range _ _).trans (hφV i))
          ((range_comp_subset_range _ _).trans (hφV j)))
      (fun i => hloc (hφ' i) _) (fun i => (hφi' i).comp (A' i).injective)
      (fun i => subset_univ _)
      (fun i j hij => (hVd' (mem_range_self _) (mem_range_self _)
        fun h => hij (Subtype.ext (h0' h))).mono
          ((range_comp_subset_range _ _).trans (hφV' i))
          ((range_comp_subset_range _ _).trans (hφV' j)))
      (fun i => ⟨o, hAo i, hAo' i⟩) 1
  obtain ⟨L₁, hL₁, hL₁d⟩ := exists_isotopicB_shrink L hΔ
    (r := fun i => if h : i ∈ d then a ⟨i, h⟩ else 1)
    (fun i => by
      by_cases h : i ∈ d <;> simp only [h, dite_true, dite_false]
      exacts [ha _, one_pos])
    (fun i => by
      by_cases h : i ∈ d <;> simp only [h, dite_true, dite_false]
      exacts [ha1 _, le_rfl])
  let c : Fin n → ℂ := fun i =>
    if h : i ∈ d then (√(1 + a' ⟨i, h⟩ ^ 2))⁻¹ • ζ i else 0
  refine ⟨L₁.mapDiffeo (Φ 1), c, hL₁.trans (isotopicB_mapDiffeo_family L₁ hΦ hΦ0),
    fun i hi => ?_, fun i hi j hj h => ?_, fun i hi t => ?_⟩
  · simp only [c, hi, dite_true]
    rw [norm_smul_of_nonneg (by positivity), hζ, mul_one, inv_lt_one_iff₀]
    exact Or.inr (Real.lt_sqrt_of_sq_lt (by nlinarith [ha' ⟨i, hi⟩]))
  · simp only [c, hi, hj, dite_true] at h
    refine hζinj ?_
    have hn := congrArg norm h
    rw [norm_smul_of_nonneg (by positivity), norm_smul_of_nonneg (by positivity), hζ, hζ,
      mul_one, mul_one] at hn
    rw [hn] at h
    exact smul_right_injective ℂ
      (inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne') h
  · have h1 := hge ⟨i, hi⟩ !₂[Real.cos t, Real.sin t, 0] (by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp)
    simp only [comp_apply, flipSpace_flat (hA _), flipSpace_flat (hA' _), hφc, hφc'] at h1
    show ((Φ 1 (L₁ i t) : S3) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hL₁d i hi t, congrFun hΦ1]
    simp only [hi, dite_true]
    rw [h1, hΔ']
    have hα : ‖a' ⟨i, hi⟩ • Complex.exp (t * Complex.I)‖ = a' ⟨i, hi⟩ := by
      rw [norm_smul_of_nonneg (ha' _).le, Complex.norm_exp_ofReal_mul_I, mul_one]
    set α := a' ⟨i, hi⟩ with hαdef
    have hα0 : 0 < α := ha' _
    have hc : c i = (√(1 + α ^ 2))⁻¹ • ζ i := by simp only [c, hi, dite_true, hαdef]
    have hs : √(1 - ‖c i‖ ^ 2) = (√(1 + α ^ 2))⁻¹ * α := by
      rw [hc, norm_smul_of_nonneg (by positivity), hζ, mul_one, inv_pow,
        Real.sq_sqrt (by positivity),
        show 1 - (1 + α ^ 2)⁻¹ = ((√(1 + α ^ 2))⁻¹ * α) ^ 2 by
          rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]; field_simp; ring,
        Real.sqrt_sq (by positivity)]
    rw [hα, Kirby.overDisc, hs, hc]
    ext k
    fin_cases k <;> simp [Circle.coe_exp, mul_assoc]

end HandleCalculus

end
