/-
The fibration of the complement of the trefoil over a pair of pants.
-/
import Canon.Lemmas.Knot.TorusKnotComplement
import Canon.Lemmas.Knot.TorusKnotTube
import Canon.Lemmas.Knot.TubeFrame
import Canon.Lemmas.Knot.TubeOrientation
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod.Basic
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.TorusKnotSurgery.OrbitMap
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Topology.CircleMaps
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The fibration of the complement of the trefoil

The right-handed trefoil `T(2, 3)` is an orbit of the action `θ • (z, w) = (θ ^ 3 z, θ ^ 2 w)` of the
circle on the unit sphere of `ℂ²`.  Away from the axes `z = 0` and `w = 0` the sphere is the product of
a cylinder and the circle, by the map `((s, u), θ) ↦ (cos χ u θ ^ 3, sin χ u θ ^ 2)` with the latitude
`χ = arctan (exp s)`.  Its circles are the orbits, and the trefoil is the one over `(0, 1)`.

## Main results

* `Knot.TrefoilPants.drilling`: the product of the circle and the cylinder without the point
  `(0, 1)`, placed in the sphere.
* `Knot.TrefoilPants.isOpenEmbedding_drilling`, `Knot.TrefoilPants.preserves_drilling`,
  `Knot.TrefoilPants.range_drilling`, `Knot.TrefoilPants.isOrbit_drilling`
* `Knot.TrefoilPants.isOrbit_iff_fst_eq`, `Knot.TrefoilPants.isOfType_of_range_eq`,
  `Knot.TrefoilPants.nonempty_diffeomorph`: the circles of every such product are the orbits, and its
  surface is the cylinder without a point, a sphere without three points.
-/

noncomputable section

namespace Knot.TrefoilPants

open scoped Manifold ContDiff
open Set Metric Module Manifold3.WeightedAction

/-- In positive dimension every orientation is that of a frame. -/
private theorem exists_basis_orientation
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (o : Manifold.Orientation I M) (x : M) (h : 0 < finrank ℝ E) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), b.orientation = o.toFun x := by
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, h⟩⟩
  let o' : _root_.Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun x
  exact ⟨(finBasis ℝ E).adjustToOrientation o', (finBasis ℝ E).orientation_adjustToOrientation o'⟩

/-- A map preserves orientation where it carries one positive frame to a positive frame. -/
private theorem preservesAt_of_basis
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N} {f : M → N} {x : M}
    (h : finrank ℝ E = finrank ℝ F)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x)
    (c : Basis (Fin (finrank ℝ F)) ℝ (TangentSpace J (f x))) (hc : c.orientation = o'.toFun (f x))
    (hbc : ∀ i, mfderiv I J f x (b i) = c (Fin.cast h i)) : o.PreservesAt o' f x := by
  have hA : (b.equiv c (finCongr h)).toLinearMap = (mfderiv I J f x).toLinearMap :=
    b.ext fun i => by
      have h1 : b.equiv c (finCongr h) (b i) = c (Fin.cast h i) := Basis.equiv_apply ..
      exact h1.trans (hbc i).symm
  have hm : (b.map (b.equiv c (finCongr h))).reindex (finCongr h) = c :=
    Basis.eq_of_apply_eq fun i => by
      rw [Basis.reindex_apply, Basis.map_apply, Basis.equiv_apply, Equiv.apply_symm_apply]
  have ho := hc
  rw [← hm, Basis.orientation_reindex, Basis.orientation_map, hb] at ho
  exact ⟨b.equiv c (finCongr h), fun v => LinearMap.congr_fun hA v, ho⟩

/-- A map that preserves orientation carries every positive frame to a positive frame. -/
private theorem exists_basis_of_preservesAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N} {f : M → N} {x : M}
    (hf : o.PreservesAt o' f x) (h : finrank ℝ E = finrank ℝ F)
    (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x)) (hb : b.orientation = o.toFun x) :
    ∃ c : Basis (Fin (finrank ℝ F)) ℝ (TangentSpace J (f x)), c.orientation = o'.toFun (f x) ∧
      ∀ i, mfderiv I J f x (b i) = c (Fin.cast h i) := by
  obtain ⟨A, hA, hAo⟩ := hf
  refine ⟨(b.map A).reindex (finCongr h), ?_, fun i => ?_⟩
  · rw [Basis.orientation_reindex, Basis.orientation_map, hb]
    exact hAo
  · rw [Basis.reindex_apply, Basis.map_apply]
    exact (hA (b i)).symm

/-- The product of two maps that preserve orientation preserves orientation. -/
private theorem preservesAt_prodMap
    {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁]
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ 1 M₂]
    {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    {G₁ : Type*} [TopologicalSpace G₁] {J₁ : ModelWithCorners ℝ F₁ G₁}
    {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace G₁ N₁] [IsManifold J₁ 1 N₁]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {G₂ : Type*} [TopologicalSpace G₂] {J₂ : ModelWithCorners ℝ F₂ G₂}
    {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace G₂ N₂] [IsManifold J₂ 1 N₂]
    {o₁ : Manifold.Orientation I₁ M₁} {o₂ : Manifold.Orientation I₂ M₂}
    {q₁ : Manifold.Orientation J₁ N₁} {q₂ : Manifold.Orientation J₂ N₂}
    {f : M₁ → N₁} {g : M₂ → N₂} {p : M₁ × M₂}
    (hf : o₁.PreservesAt q₁ f p.1) (hg : o₂.PreservesAt q₂ g p.2)
    (hf' : MDifferentiableAt I₁ J₁ f p.1) (hg' : MDifferentiableAt I₂ J₂ g p.2)
    (h₁ : 0 < finrank ℝ E₁ := by simp) (h₂ : 0 < finrank ℝ E₂ := by simp) :
    (o₁.prod o₂).PreservesAt (q₁.prod q₂) (Prod.map f g) p := by
  have e₁ : finrank ℝ E₁ = finrank ℝ F₁ := by
    obtain ⟨A, -, -⟩ := hf
    let A₀ : E₁ ≃ₗ[ℝ] F₁ := A
    exact A₀.finrank_eq
  have e₂ : finrank ℝ E₂ = finrank ℝ F₂ := by
    obtain ⟨A, -, -⟩ := hg
    let A₀ : E₂ ≃ₗ[ℝ] F₂ := A
    exact A₀.finrank_eq
  have hn : finrank ℝ (E₁ × E₂) = finrank ℝ E₁ + finrank ℝ E₂ := by rw [finrank_prod]
  have h : finrank ℝ (E₁ × E₂) = finrank ℝ (F₁ × F₂) := by
    rw [finrank_prod, finrank_prod, e₁, e₂]
  obtain ⟨b, hb⟩ := exists_basis_orientation o₁ p.1 h₁
  obtain ⟨c, hc⟩ := exists_basis_orientation o₂ p.2 h₂
  obtain ⟨b', hb', hbb⟩ := exists_basis_of_preservesAt hf e₁ b hb
  obtain ⟨c', hc', hcc⟩ := exists_basis_of_preservesAt hg e₂ c hc
  obtain ⟨B, hB, hBl, hBr⟩ := Manifold.Orientation.exists_basis_prod o₁ o₂ p.1 p.2 b hb c hc
  obtain ⟨B', hB', hBl', hBr'⟩ :=
    Manifold.Orientation.exists_basis_prod q₁ q₂ (f p.1) (g p.2) b' hb' c' hc'
  have hd : ∀ (v : E₁) (w : E₂),
      mfderiv (I₁.prod I₂) (J₁.prod J₂) (Prod.map f g) p (v, w) =
        (mfderiv I₁ J₁ f p.1 v, mfderiv I₂ J₂ g p.2 w) := fun v w => by
    rw [mfderiv_prodMap hf' hg']
    rfl
  refine preservesAt_of_basis h B hB B' hB' fun i => ?_
  by_cases hi : (i : ℕ) < finrank ℝ E₁
  · have k₁ := hBl ⟨i, hi⟩ i rfl
    have k₂ := hBl' (Fin.cast e₁ ⟨i, hi⟩) (Fin.cast h i) rfl
    refine (congrArg (fun v : E₁ × E₂ =>
      mfderiv (I₁.prod I₂) (J₁.prod J₂) (Prod.map f g) p v) k₁).trans ?_
    refine (hd (b ⟨i, hi⟩) 0).trans ?_
    exact (congrArg₂ Prod.mk (hbb ⟨i, hi⟩) (map_zero (mfderiv I₂ J₂ g p.2))).trans k₂.symm
  · have hlt := i.2
    obtain ⟨k, hk⟩ : ∃ k : Fin (finrank ℝ E₂), (i : ℕ) = finrank ℝ E₁ + (k : ℕ) :=
      ⟨⟨(i : ℕ) - finrank ℝ E₁, by omega⟩, (Nat.add_sub_of_le (not_lt.1 hi)).symm⟩
    have hk' : ((Fin.cast h i : Fin (finrank ℝ (F₁ × F₂))) : ℕ) =
        finrank ℝ F₁ + ((Fin.cast e₂ k : Fin (finrank ℝ F₂)) : ℕ) :=
      hk.trans (congrArg (fun n : ℕ => n + (k : ℕ)) e₁)
    have k₁ := hBr k i (by omega)
    have k₂ := hBr' (Fin.cast e₂ k) (Fin.cast h i) (by first | exact hk' | omega)
    refine (congrArg (fun v : E₁ × E₂ =>
      mfderiv (I₁.prod I₂) (J₁.prod J₂) (Prod.map f g) p v) k₁).trans ?_
    refine (hd 0 (c k)).trans ?_
    exact (congrArg₂ Prod.mk (map_zero (mfderiv I₁ J₁ f p.1)) (hcc k)).trans k₂.symm

/-- The cylinder without a point. -/
def pants : TopologicalSpace.Opens (ℝ × Circle) := ⟨{(0, 1)}ᶜ, isOpen_compl_singleton⟩

/-- It is a sphere without three points. -/
theorem isOfType_pants : Surface.IsOfType pants 0 0 3 := by
  have h := (Surface.isOfType_circle_prod_real.of_homeomorph
    (Homeomorph.prodComm Circle ℝ)).compl_finset {(0, 1)}
  exact h.of_homeomorph (Homeomorph.setCongr (Set.ext fun x => not_congr Finset.mem_singleton))

/-- The latitude of the points of height `s` in the cylinder. -/
def latitude (s : ℝ) : ℝ := Real.arctan (Real.exp s)

/-- The latitudes lie strictly between those of the two axes. -/
theorem latitude_mem (s : ℝ) : latitude s ∈ Ioo 0 (Real.pi / 2) :=
  ⟨Real.arctan_pos.2 (Real.exp_pos s), Real.arctan_lt_pi_div_two _⟩

theorem hasDerivAt_latitude (s : ℝ) :
    ∃ c, 0 < c ∧ HasDerivAt latitude c s :=
  ⟨_, by positivity, (Real.hasDerivAt_exp s).arctan⟩

/-- The point `(cos χ u θ ^ 3, sin χ u θ ^ 2)` of the sphere, for the latitude `χ`. -/
def fibrePoint (p : (ℝ × Circle) × Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ofCoord (Real.cos (latitude p.1.1) * (p.1.2 * p.2 ^ 3 : Circle))
    (Real.sin (latitude p.1.1) * (p.1.2 * p.2 ^ 2 : Circle)) (by
      rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, Complex.norm_real,
        Complex.norm_real]
      simp)

/-- The map is smooth. -/
theorem contMDiff_fibrePoint :
    ContMDiff ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod (𝓡 1)) (𝓡 3) ∞ fibrePoint := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let z (x : ℝ × ℂ × ℂ) : ℂ := Real.cos (latitude x.1) * (x.2.1 * x.2.2 ^ 3)
  let w (x : ℝ × ℂ × ℂ) : ℂ := Real.sin (latitude x.1) * (x.2.1 * x.2.2 ^ 2)
  have hl : ContDiff ℝ ∞ latitude := Real.contDiff_exp.arctan
  have hz : ContDiff ℝ ∞ z := (Complex.ofRealCLM.contDiff.comp (hl.comp contDiff_fst).cos).mul
    ((contDiff_fst.comp contDiff_snd).mul ((contDiff_snd.comp contDiff_snd).pow 3))
  have hw : ContDiff ℝ ∞ w := (Complex.ofRealCLM.contDiff.comp (hl.comp contDiff_fst).sin).mul
    ((contDiff_fst.comp contDiff_snd).mul ((contDiff_snd.comp contDiff_snd).pow 2))
  have hG : ContDiff ℝ ∞ fun x => !₂[(z x).re, (z x).im, (w x).re, (w x).im] := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    exacts [Complex.reCLM.contDiff.comp hz, Complex.imCLM.contDiff.comp hz,
      Complex.reCLM.contDiff.comp hw, Complex.imCLM.contDiff.comp hw]
  have hp : ContMDiff ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod (𝓡 1)) 𝓘(ℝ, ℝ × ℂ × ℂ) ∞
      fun p : (ℝ × Circle) × Circle => (p.1.1, (p.1.2 : ℂ), (p.2 : ℂ)) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk_space
      ((Manifold.contMDiff_circle_coe.comp (contMDiff_snd.comp contMDiff_fst)).prodMk_space
        (Manifold.contMDiff_circle_coe.comp contMDiff_snd))
  exact (hG.comp_contMDiff hp).codRestrict_sphere fun p => (fibrePoint p).2

/-- The cylinder times the circle is covered by three-space. -/
def cover : (ℝ × ℝ) × ℝ → (ℝ × Circle) × Circle := Prod.map (Prod.map id Circle.exp) Circle.exp

/-- The map in the coordinates of the covering space. -/
theorem coe_fibrePoint_cover (x : (ℝ × ℝ) × ℝ) :
    (fibrePoint (cover x) : EuclideanSpace ℝ (Fin 4)) =
      torusPoint (Real.cos (latitude x.1.1)) (Real.sin (latitude x.1.1)) (x.1.2 + 3 * x.2)
        (x.1.2 + 2 * x.2) := by
  have h : ∀ (c : ℝ) (n : ℕ), (c * (Circle.exp x.1.2 * Circle.exp x.2 ^ n : Circle) : ℂ) =
      ⟨c * Real.cos (x.1.2 + n * x.2), c * Real.sin (x.1.2 + n * x.2)⟩ := fun c n => by
    rw [← Circle.exp_nsmul, ← Circle.exp_add, Circle.coe_exp, nsmul_eq_mul]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have h3 := h (Real.cos (latitude x.1.1)) 3
  have h2 := h (Real.sin (latitude x.1.1)) 2
  rw [euclidean_four_ext_iff]
  refine ⟨congrArg Complex.re h3, congrArg Complex.im h3, congrArg Complex.re h2,
    congrArg Complex.im h2⟩

theorem hasMFDerivAt_space {F : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 4)}
    {D : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4)} {x : (ℝ × ℝ) × ℝ} (h : HasFDerivAt F D x) :
    HasMFDerivAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 4) F x D := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, ← modelWithCornersSelf_prod]
  exact h.hasMFDerivAt

/-- The orientation of three-space for which the derivatives in the three directions, in their
order, are positive. -/
def spaceOrientation :
    Manifold.Orientation ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((ℝ × ℝ) × ℝ) :=
  (Manifold.lineOrientation.prod Manifold.lineOrientation).prod Manifold.lineOrientation

theorem exists_basis_space (x : (ℝ × ℝ) × ℝ) :
    ∃ b : Basis (Fin (finrank ℝ ((ℝ × ℝ) × ℝ))) ℝ
        (TangentSpace ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) x),
      b.orientation = spaceOrientation.toFun x ∧
        ∀ h : 3 = finrank ℝ ((ℝ × ℝ) × ℝ), b (Fin.cast h 0) = ((1, 0), 0) ∧
          b (Fin.cast h 1) = ((0, 1), 0) ∧ b (Fin.cast h 2) = ((0, 0), 1) := by
  let e : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
    (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)
  have he : ∀ i, e i = 1 := fun i => by simp [e]
  have h1 : finrank ℝ ℝ = 1 := finrank_self ℝ
  have h2 : finrank ℝ (ℝ × ℝ) = 2 := by simp
  obtain ⟨B, hB, hBl, hBr⟩ := Manifold.Orientation.exists_basis_prod Manifold.lineOrientation
    Manifold.lineOrientation x.1.1 x.1.2 e rfl e rfl
  obtain ⟨C, hC, hCl, hCr⟩ := Manifold.Orientation.exists_basis_prod
    (Manifold.lineOrientation.prod Manifold.lineOrientation) Manifold.lineOrientation x.1 x.2 B hB
    e rfl
  refine ⟨C, hC, fun h => ⟨?_, ?_, ?_⟩⟩
  · rw [hCl ⟨0, by omega⟩ _ rfl, hBl ⟨0, by omega⟩ _ rfl]
    exact congrArg (fun a : ℝ => ((a, (0 : ℝ)), (0 : ℝ))) (he _)
  · rw [hCl ⟨1, by omega⟩ _ rfl, hBr ⟨0, by omega⟩ _ (by simp)]
    exact congrArg (fun a : ℝ => (((0 : ℝ), a), (0 : ℝ))) (he _)
  · rw [hCr ⟨0, by omega⟩ _ (by simp)]
    exact congrArg (fun a : ℝ => (((0 : ℝ), (0 : ℝ)), a)) (he _)

theorem contMDiff_cover :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod (𝓡 1)) ∞ cover :=
  (contMDiff_id.prodMap contMDiff_circleExp).prodMap contMDiff_circleExp

theorem preserves_fibrePoint_cover :
    spaceOrientation.Preserves (Manifold.sphereOrientation 3) (fibrePoint ∘ cover) := by
  intro x
  obtain ⟨b, hb, hb'⟩ := exists_basis_space x
  have h3 : finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by simp
  obtain ⟨b0, b1, b2⟩ := hb' h3.symm
  rw [Manifold.Orientation.preservesAt_sphere_iff_det_pos h3
    ((contMDiff_fibrePoint.comp contMDiff_cover).mdifferentiable (by simp) x) b hb]
  obtain ⟨c, hc, hχ⟩ := hasDerivAt_latitude x.1.1
  let F (x : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 4) :=
    torusPoint (Real.cos (latitude x.1.1)) (Real.sin (latitude x.1.1)) (x.1.2 + 3 * x.2)
        (x.1.2 + 2 * x.2)
  have hl : ContDiff ℝ 1 latitude := Real.contDiff_exp.arctan
  have hF : HasFDerivAt F (fderiv ℝ F x) x :=
    ((torusPoint.contDiff (n := 1) (hl.comp (contDiff_fst.comp contDiff_fst)).cos
      (hl.comp (contDiff_fst.comp contDiff_fst)).sin (by fun_prop)
      (by fun_prop)).differentiable one_ne_zero x).hasFDerivAt
  have e : (fun p => ((fibrePoint ∘ cover) p : EuclideanSpace ℝ (Fin 4))) = F :=
    funext coe_fibrePoint_cover
  have hD : ∀ v : (ℝ × ℝ) × ℝ, fderiv ℝ F x v =
      torusPoint (-Real.sin (latitude x.1.1) * (c * v.1.1)) (Real.cos (latitude x.1.1) * (c * v.1.1))
        (x.1.2 + 3 * x.2) (x.1.2 + 2 * x.2) +
      torusPoint (Real.cos (latitude x.1.1) * (v.1.2 + 3 * v.2))
        (Real.sin (latitude x.1.1) * (v.1.2 + 2 * v.2)) (x.1.2 + 3 * x.2 + Real.pi / 2)
        (x.1.2 + 2 * x.2 + Real.pi / 2) := fun v => by
    have hline : ∀ a v : ℝ, HasDerivAt (fun τ : ℝ => a + τ * v) v 0 := fun a v => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add a
    have h0 : HasDerivAt (fun τ : ℝ => latitude (x.1.1 + τ * v.1.1)) (c * v.1.1) 0 :=
      HasDerivAt.comp (0 : ℝ) (h₂ := latitude) (by simpa using hχ) (hline _ _)
    have h := TorusKnotTube.hasDerivAt_torusPoint h0.cos h0.sin
      ((hline x.1.2 v.1.2).add ((hline x.2 v.2).const_mul 3))
      ((hline x.1.2 v.1.2).add ((hline x.2 v.2).const_mul 2))
    simp only [Pi.add_apply, zero_mul, add_zero] at h
    exact (TorusKnotTube.hasDerivAt_comp_line hF.differentiableAt v).unique h
  rw [e, (hasMFDerivAt_space hF).mfderiv, Manifold.basisFun_det_eq_det_of]
  have h0 := hD ((1, 0), 0)
  have h1 := hD ((0, 1), 0)
  have h2 := hD ((0, 0), 1)
  obtain ⟨l0, l1⟩ := latitude_mem x.1.1
  have hcos : 0 < Real.cos (latitude x.1.1) := Real.cos_pos_of_mem_Ioo ⟨by linarith, l1⟩
  have hsin : 0 < Real.sin (latitude x.1.1) := Real.sin_pos_of_pos_of_lt_pi l0 (by linarith)
  have hv : (Fin.cons ((fibrePoint ∘ cover) x : EuclideanSpace ℝ (Fin 4)) fun j =>
      fderiv ℝ F x (b (Fin.cast h3.symm j)) : Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![F x, fderiv ℝ F x ((1, 0), 0), fderiv ℝ F x ((0, 1), 0), fderiv ℝ F x ((0, 0), 1)] := by
    funext i
    fin_cases i
    exacts [congrFun e x, congrArg (fderiv ℝ F x) b0, congrArg (fderiv ℝ F x) b1,
      congrArg (fderiv ℝ F x) b2]
  refine lt_of_lt_of_eq (mul_pos hc (mul_pos hcos hsin)) (Eq.symm ?_)
  refine (congrArg (fun v : Fin 4 → EuclideanSpace ℝ (Fin 4) =>
    (Matrix.of fun a b => v a b).det) hv).trans ?_
  rw [Tube.det_rows, hD, hD, hD]
  simp only [F, PiLp.add_apply, torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
    torusPoint.apply_three, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have h1 := Real.cos_sq_add_sin_sq (latitude x.1.1)
  have h2 := Real.cos_sq_add_sin_sq (x.1.2 + 3 * x.2)
  have h3 := Real.cos_sq_add_sin_sq (x.1.2 + 2 * x.2)
  generalize Real.cos (latitude x.1.1) = C at *
  generalize Real.sin (latitude x.1.1) = S at *
  generalize Real.cos (x.1.2 + 3 * x.2) = A at *
  generalize Real.sin (x.1.2 + 3 * x.2) = B at *
  generalize Real.cos (x.1.2 + 2 * x.2) = A' at *
  generalize Real.sin (x.1.2 + 2 * x.2) = B' at *
  linear_combination c * C * S * (A' ^ 2 + B' ^ 2) * (C ^ 2 + S ^ 2) * h2 +
    c * C * S * (C ^ 2 + S ^ 2) * h3 + c * C * S * h1

theorem surjective_cover : Function.Surjective cover :=
  (Function.surjective_id.prodMap Circle.exp_surjective).prodMap Circle.exp_surjective

/-- The orientation of the cylinder: first the line, then the circle. -/
def cylinderOrientation : Manifold.Orientation (𝓘(ℝ, ℝ).prod (𝓡 1)) (ℝ × Circle) :=
  Manifold.lineOrientation.prod Surface.circleOrientation

theorem preserves_cover :
    spaceOrientation.Preserves (cylinderOrientation.prod Surface.circleOrientation) cover := fun x =>
  have h := (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero
  preservesAt_prodMap
    (preservesAt_prodMap (Manifold.Orientation.preservesAt_id _ _)
      (Surface.preserves_circleExp x.1.2) mdifferentiableAt_id (h _))
    (Surface.preserves_circleExp x.2) (mdifferentiableAt_id.prodMap (h _)) (h _)

/-- The map preserves orientation. -/
theorem preserves_fibrePoint :
    (cylinderOrientation.prod Surface.circleOrientation).Preserves (Manifold.sphereOrientation 3)
      fibrePoint := fun p => by
  obtain ⟨x, rfl⟩ := surjective_cover p
  exact (preserves_cover x).of_comp_right (preserves_fibrePoint_cover x)
    (contMDiff_fibrePoint.mdifferentiable (by simp) _)
    (contMDiff_cover.mdifferentiable (by simp) _)

theorem injective_latitude : Function.Injective latitude :=
  Real.arctan_injective.comp Real.exp_injective

theorem fstCoord_fibrePoint (p : (ℝ × Circle) × Circle) : fstCoord (fibrePoint p) =
    Real.cos (latitude p.1.1) * (p.1.2 * p.2 ^ 3 : Circle) := rfl

theorem sndCoord_fibrePoint (p : (ℝ × Circle) × Circle) : sndCoord (fibrePoint p) =
    Real.sin (latitude p.1.1) * (p.1.2 * p.2 ^ 2 : Circle) := rfl

theorem norm_fstCoord_fibrePoint (p : (ℝ × Circle) × Circle) :
    ‖fstCoord (fibrePoint p)‖ = Real.cos (latitude p.1.1) := by
  have h := latitude_mem p.1.1
  rw [fibrePoint, fstCoord_ofCoord, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [h.1, Real.pi_pos], h.2.le⟩)]

theorem norm_sndCoord_fibrePoint (p : (ℝ × Circle) × Circle) :
    ‖sndCoord (fibrePoint p)‖ = Real.sin (latitude p.1.1) := by
  have h := latitude_mem p.1.1
  rw [fibrePoint, sndCoord_ofCoord, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h.1.le (by linarith [h.2, Real.pi_pos]))]

theorem fstCoord_fibrePoint_ne_zero (p : (ℝ × Circle) × Circle) : fstCoord (fibrePoint p) ≠ 0 := by
  have h := latitude_mem p.1.1
  rw [← norm_ne_zero_iff, norm_fstCoord_fibrePoint]
  exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [h.1, Real.pi_pos], h.2⟩).ne'

theorem sndCoord_fibrePoint_ne_zero (p : (ℝ × Circle) × Circle) : sndCoord (fibrePoint p) ≠ 0 := by
  have h := latitude_mem p.1.1
  rw [← norm_ne_zero_iff, norm_sndCoord_fibrePoint]
  exact (Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, Real.pi_pos])).ne'

/-- The map is injective. -/
theorem injective_fibrePoint : Function.Injective fibrePoint := by
  rintro ⟨⟨s, u⟩, θ⟩ ⟨⟨t, v⟩, η⟩ h
  have hs : s = t := by
    refine injective_latitude (Real.injOn_cos ?_ ?_ ?_)
    · exact ⟨(latitude_mem s).1.le, by linarith [(latitude_mem s).2, Real.pi_pos]⟩
    · exact ⟨(latitude_mem t).1.le, by linarith [(latitude_mem t).2, Real.pi_pos]⟩
    · rw [← norm_fstCoord_fibrePoint ((s, u), θ), h, norm_fstCoord_fibrePoint]
  subst hs
  have h1 : u * θ ^ 3 = v * η ^ 3 := by
    have h' := congrArg fstCoord h
    have h0 := fstCoord_fibrePoint_ne_zero ((s, u), θ)
    rw [fstCoord_fibrePoint] at h0
    rw [fstCoord_fibrePoint, fstCoord_fibrePoint] at h'
    exact Circle.ext (mul_left_cancel₀ (left_ne_zero_of_mul h0) h')
  have h2 : u * θ ^ 2 = v * η ^ 2 := by
    have h' := congrArg sndCoord h
    have h0 := sndCoord_fibrePoint_ne_zero ((s, u), θ)
    rw [sndCoord_fibrePoint] at h0
    rw [sndCoord_fibrePoint, sndCoord_fibrePoint] at h'
    exact Circle.ext (mul_left_cancel₀ (left_ne_zero_of_mul h0) h')
  have h3 : θ = η := by
    rw [pow_succ, ← mul_assoc, h2, pow_succ _ 2, ← mul_assoc] at h1
    exact mul_left_cancel h1
  subst h3
  rw [mul_right_cancel h2]

/-- Its image is the complement of the two axes. -/
theorem range_fibrePoint : range fibrePoint = {x | fstCoord x ≠ 0 ∧ sndCoord x ≠ 0} := by
  refine Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨p, rfl⟩
    exact ⟨fstCoord_fibrePoint_ne_zero p, sndCoord_fibrePoint_ne_zero p⟩
  · obtain ⟨hz, hw⟩ := hx
    have hn := norm_sq_add_norm_sq x
    set z := fstCoord x
    set w := sndCoord x
    have hz0 := norm_pos_iff.2 hz
    have hw0 := norm_pos_iff.2 hw
    let a : Circle := ⟨dir z, mem_sphere_zero_iff_norm.2 (norm_dir hz)⟩
    let b : Circle := ⟨dir w, mem_sphere_zero_iff_norm.2 (norm_dir hw)⟩
    have ha : z = ‖z‖ * (a : ℂ) := (mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 hz0.ne')).symm
    have hb : w = ‖w‖ * (b : ℂ) := (mul_div_cancel₀ w (Complex.ofReal_ne_zero.2 hw0.ne')).symm
    have hl : latitude (Real.log (‖w‖ / ‖z‖)) = Real.arctan (‖w‖ / ‖z‖) := by
      rw [latitude, Real.exp_log (by positivity)]
    have hs : √(1 + (‖w‖ / ‖z‖) ^ 2) = 1 / ‖z‖ := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      field_simp
      linarith
    refine ⟨((Real.log (‖w‖ / ‖z‖), b * (a / b)⁻¹ ^ 2), a / b), ext_coord ?_ ?_⟩
    · rw [fstCoord_fibrePoint, hl, Real.cos_arctan, hs, one_div_one_div]
      refine Eq.trans ?_ ha.symm
      congr 2
      show b * (a / b)⁻¹ ^ 2 * (a / b) ^ 3 = a
      rw [pow_succ _ 2, ← mul_assoc, inv_pow, inv_mul_cancel_right, mul_div_cancel]
    · rw [sndCoord_fibrePoint, hl, Real.sin_arctan, hs]
      refine Eq.trans ?_ hb.symm
      congr 2
      · field_simp
      · show b * (a / b)⁻¹ ^ 2 * (a / b) ^ 2 = b
        rw [inv_pow, inv_mul_cancel_right]

/-- The trefoil is the circle over the point `(0, 1)` of the cylinder. -/
theorem fibrePoint_mem_trefoil_iff (p : (ℝ × Circle) × Circle) :
    fibrePoint p ∈ (torusKnot 2 3 (by decide)).carrier ↔ p.1 = (0, 1) := by
  have h0 : latitude 0 = Real.pi / 4 := by rw [latitude, Real.exp_zero, Real.arctan_one]
  have hc : Real.cos (Real.pi / 4) = (√2)⁻¹ := by
    rw [Real.cos_pi_div_four, inv_eq_one_div, div_eq_div_iff two_ne_zero (by positivity)]
    norm_num
  have hs : Real.sin (Real.pi / 4) = (√2)⁻¹ := by
    rw [Real.sin_pi_div_four, ← Real.cos_pi_div_four, hc]
  have key : ∀ θ : Circle, fstCoord (fibrePoint ((0, 1), θ)) =
      (θ ^ (3 : ℤ) : Circle) * (((√2)⁻¹ : ℝ) : ℂ) ∧ sndCoord (fibrePoint ((0, 1), θ)) =
      (θ ^ (2 : ℤ) : Circle) * (((√2)⁻¹ : ℝ) : ℂ) := fun θ => by
    rw [fstCoord_fibrePoint, sndCoord_fibrePoint, h0, hc, hs, one_mul, one_mul]
    exact ⟨mul_comm _ _, mul_comm _ _⟩
  rw [mem_carrier_torusKnot_iff_exists]
  constructor
  · rintro ⟨θ, h1, h2⟩
    have h := injective_fibrePoint (a₁ := p) (a₂ := ((0, 1), θ))
      (ext_coord (h1.trans (key θ).1.symm) (h2.trans (key θ).2.symm))
    rw [h]
  · intro h
    obtain ⟨p, θ⟩ := p
    obtain rfl : p = (0, 1) := h
    exact ⟨θ, key θ⟩

/-- The product of the pair of pants and the circle, placed in the sphere. -/
def drilling (p : pants × Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  fibrePoint (p.1, p.2)

/-- The map is smooth. -/
theorem contMDiff_drilling :
    ContMDiff ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod (𝓡 1)) (𝓡 3) ∞ drilling :=
  contMDiff_fibrePoint.comp (contMDiff_subtype_val.prodMap contMDiff_id)

/-- The map preserves orientation. -/
theorem preserves_drilling :
    ((cylinderOrientation.restrictOpens pants).prod Surface.circleOrientation).Preserves
      (Manifold.sphereOrientation 3) drilling := fun p =>
  have h := contMDiff_subtype_val.mdifferentiable (n := 1) one_ne_zero p.1
  (preserves_fibrePoint _).comp (preservesAt_prodMap
    (cylinderOrientation.restrictOpens_preserves pants p.1)
    (Manifold.Orientation.preservesAt_id _ p.2) h mdifferentiableAt_id)
    (contMDiff_fibrePoint.mdifferentiable (by simp) _) (h.prodMap mdifferentiableAt_id)

/-- The map is an open embedding. -/
theorem isOpenEmbedding_drilling : Topology.IsOpenEmbedding drilling :=
  (preserves_drilling.isLocalDiffeomorph
    contMDiff_drilling).isLocalHomeomorph.isOpenEmbedding_of_injective
      (injective_fibrePoint.comp (Subtype.val_injective.prodMap Function.injective_id))

/-- Its image is the complement of the trefoil and of the two axes. -/
theorem range_drilling : range drilling = {x | x ∈ (torusKnot 2 3 (by decide)).complement ∧
    fstCoord x ≠ 0 ∧ sndCoord x ≠ 0} := by
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨fun h => p.1.2 ((fibrePoint_mem_trefoil_iff _).1 h), range_fibrePoint.le ⟨_, rfl⟩⟩
  · rintro ⟨h, hx⟩
    obtain ⟨p, rfl⟩ := range_fibrePoint.ge hx
    exact ⟨(⟨p.1, fun hp => h ((fibrePoint_mem_trefoil_iff p).2 hp)⟩, p.2), rfl⟩

/-- Each circle is an orbit. -/
theorem isOrbit_drilling (b : pants) (θ η : Circle) :
    IsOrbit 3 2 (drilling (b, θ)) (drilling (b, η)) := by
  have h : ∀ (c : ℝ) (n : ℕ) (u : Circle), c * ((u * η ^ n : Circle) : ℂ) =
      ((η / θ) ^ (n : ℤ) : Circle) * (c * (u * θ ^ n : Circle)) := fun c n u => by
    rw [mul_left_comm, ← Circle.coe_mul, zpow_natCast, mul_left_comm _ u, ← mul_pow, div_mul_cancel]
  exact ⟨η / θ, h _ 3 _, h _ 2 _⟩

/-- If the circles of a product lie in orbits outside the axes, they are the orbits. -/
theorem isOrbit_iff_fst_eq {P : Type*} [TopologicalSpace P]
    {φ : P × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hφ : Continuous φ)
    (hi : Function.Injective φ) (h0 : ∀ p, fstCoord (φ p) ≠ 0 ∧ sndCoord (φ p) ≠ 0)
    (ho : ∀ b θ η, IsOrbit 3 2 (φ (b, θ)) (φ (b, η))) (p q : P × Circle) :
    IsOrbit 3 2 (φ p) (φ q) ↔ p.1 = q.1 := by
  obtain ⟨b, θ₀⟩ := p
  obtain ⟨c, θ₁⟩ := q
  refine ⟨?_, ?_⟩
  · rintro ⟨η, h1, h2⟩
    choose ζ hz hw using ho b θ₀
    have hζ : ∀ θ, (ζ θ : ℂ) = fstCoord (φ (b, θ)) / fstCoord (φ (b, θ₀)) /
        (sndCoord (φ (b, θ)) / sndCoord (φ (b, θ₀))) := fun θ => by
      rw [hz, hw, mul_div_cancel_right₀ _ (h0 _).1, mul_div_cancel_right₀ _ (h0 _).2,
        ← Circle.coe_div, div_eq_mul_inv, ← zpow_sub]
      norm_num
    have hb : Continuous fun θ => φ (b, θ) := hφ.comp (by fun_prop)
    have hc : Continuous ζ := continuous_induced_rng.2 <|
      (((continuous_fstCoord.comp hb).div_const _).div ((continuous_sndCoord.comp hb).div_const _)
        fun θ => div_ne_zero (h0 _).2 (h0 _).2).congr fun θ => (hζ θ).symm
    have hinj : Function.Injective ζ := fun θ θ' e => congrArg Prod.snd (hi (ext_coord
      ((hz θ).trans (e ▸ (hz θ').symm)) ((hw θ).trans (e ▸ (hw θ').symm))))
    obtain ⟨θ, rfl⟩ := Circle.surjective_of_continuous_of_injective hc hinj η
    have := hi (a₁ := (b, θ)) (a₂ := (c, θ₁))
      (ext_coord ((hz θ).trans h1.symm) ((hw θ).trans h2.symm))
    exact (Prod.mk.inj this).1
  · rintro rfl
    exact ho b θ₀ θ₁

/-- If the complement of the trefoil and of the two axes is the product of a space and the circle, the
circles being orbits, then the product is the one with the cylinder without a point. -/
theorem exists_homeomorph {P : Type*} [TopologicalSpace P]
    {φ : P × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hφ : Topology.IsEmbedding φ)
    (hr : range φ = {x | x ∈ (torusKnot 2 3 (by decide)).complement ∧
      fstCoord x ≠ 0 ∧ sndCoord x ≠ 0})
    (ho : ∀ b θ η, IsOrbit 3 2 (φ (b, θ)) (φ (b, η))) :
    ∃ g : P × Circle ≃ₜ pants × Circle, (∀ p, drilling (g p) = φ p) ∧
      ∀ p q, (g p).1 = (g q).1 ↔ p.1 = q.1 := by
  let g : P × Circle ≃ₜ pants × Circle :=
    hφ.toHomeomorph.trans ((Homeomorph.setCongr (hr.trans range_drilling.symm)).trans
      isOpenEmbedding_drilling.isEmbedding.toHomeomorph.symm)
  have hg : ∀ p, drilling (g p) = φ p := fun p => congrArg Subtype.val
    (isOpenEmbedding_drilling.isEmbedding.toHomeomorph.apply_symm_apply _)
  refine ⟨g, hg, fun p q => ?_⟩
  rw [← isOrbit_iff_fst_eq isOpenEmbedding_drilling.continuous isOpenEmbedding_drilling.injective
    (fun p => (range_drilling.le ⟨p, rfl⟩).2) isOrbit_drilling, hg, hg,
    isOrbit_iff_fst_eq hφ.continuous hφ.injective (fun p => (hr.le ⟨p, rfl⟩).2) ho]

/-- The space is then a sphere without three points. -/
theorem isOfType_of_range_eq {P : Type*} [TopologicalSpace P]
    {φ : P × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hφ : Topology.IsEmbedding φ)
    (hr : range φ = {x | x ∈ (torusKnot 2 3 (by decide)).complement ∧
      fstCoord x ≠ 0 ∧ sndCoord x ≠ 0})
    (ho : ∀ b θ η, IsOrbit 3 2 (φ (b, θ)) (φ (b, η))) : Surface.IsOfType P 0 0 3 := by
  obtain ⟨g, -, key⟩ := exists_homeomorph hφ hr ho
  let e : pants ≃ₜ P :=
    { toFun := fun c => (g.symm (c, 1)).1
      invFun := fun b => (g (b, 1)).1
      left_inv := fun c => ((key ((g.symm (c, 1)).1, 1) (g.symm (c, 1))).2 rfl).trans
        (by rw [g.apply_symm_apply])
      right_inv := fun b => (key _ (b, 1)).1 (by rw [g.apply_symm_apply])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact isOfType_pants.of_homeomorph e

/-- If the product is smooth, the space is diffeomorphic to the cylinder without a point. -/
theorem nonempty_diffeomorph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
    {φ : P × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hφ : IsLocalDiffeomorph (I.prod (𝓡 1)) (𝓡 3) ∞ φ) (hi : Function.Injective φ)
    (hr : range φ = {x | x ∈ (torusKnot 2 3 (by decide)).complement ∧
      fstCoord x ≠ 0 ∧ sndCoord x ≠ 0})
    (ho : ∀ b θ η, IsOrbit 3 2 (φ (b, θ)) (φ (b, η))) :
    Nonempty (P ≃ₘ^∞⟮I, 𝓘(ℝ, ℝ).prod (𝓡 1)⟯ pants) := by
  obtain ⟨g, hg, key⟩ := exists_homeomorph
    (hφ.isLocalHomeomorph.isOpenEmbedding_of_injective hi).isEmbedding hr ho
  have hd : IsLocalDiffeomorph ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod (𝓡 1)) (𝓡 3) ∞ drilling :=
    preserves_drilling.isLocalDiffeomorph contMDiff_drilling
  have h1 : ContMDiff (I.prod (𝓡 1)) ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod (𝓡 1)) ∞ g := fun p =>
    (IsLocalDiffeomorphAt.of_comp_left g.continuous.continuousAt (hd _)
      ((funext hg : drilling ∘ g = φ) ▸ hφ p)).contMDiffAt
  have h2 : ContMDiff ((𝓘(ℝ, ℝ).prod (𝓡 1)).prod (𝓡 1)) (I.prod (𝓡 1)) ∞ g.symm := fun p =>
    (IsLocalDiffeomorphAt.of_comp_left g.symm.continuous.continuousAt (hφ _)
      ((funext fun q => (hg _).symm.trans (congrArg drilling (g.apply_symm_apply q)) :
        φ ∘ g.symm = drilling) ▸ hd p)).contMDiffAt
  exact ⟨{
    toFun := fun b => (g (b, 1)).1
    invFun := fun c => (g.symm (c, 1)).1
    left_inv := fun b => (key _ (b, 1)).1 (by rw [g.apply_symm_apply])
    right_inv := fun c => ((key ((g.symm (c, 1)).1, 1) (g.symm (c, 1))).2 rfl).trans
      (by rw [g.apply_symm_apply])
    contMDiff_toFun := contMDiff_fst.comp (h1.comp (contMDiff_id.prodMk contMDiff_const))
    contMDiff_invFun := contMDiff_fst.comp (h2.comp (contMDiff_id.prodMk contMDiff_const)) }⟩

end Knot.TrefoilPants

end
