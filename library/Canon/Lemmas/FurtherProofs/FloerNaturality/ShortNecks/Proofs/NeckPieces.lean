/-
The two pieces of a short neck.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiagramPrimitives
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckMarking

/-!
# The pieces of a short neck

A short neck consists of the old surface outside a circle and of the torus off a small disc about
the puncture, read in a coordinate that turns the structure of the torus into `i`.

## Main definitions

* `FurtherProofs.FloerNaturality.ShortNeck`: a short neck with its data.
* `FurtherProofs.FloerNaturality.ShortNeck.outer`, `ShortNeck.inner`, `ShortNeck.split`: the two
  sides and the tuples with one point inside.
* `FurtherProofs.FloerNaturality.ShortNeck.torusPart`: the coordinate of the torus.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer SymmetricProductSpace
open FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram}

/-- A short neck with all its data. -/
structure ShortNeck (N : NeckPlace D) (A : AnalyticData D) (J : D.target.Path D.d)
    (U : Set AngleTorus) (K : ℝ≥0) (b : ℝ) (P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus) where
  /-- The size of the neck. -/
  size : ℝ
  /-- The coordinate divided by the size. -/
  small : BoundaryCoordinates D.Surface 1
  shrunk : IsShrunkCoordinate small N.coord size
  size_le : size ≤ b
  lt : 256 * b < 1
  isTorusStructure : IsTorusStructure P
  /-- The surface. -/
  marking : MarkedSurface (ModelSurface small)
  /-- The data of the stabilised diagram. -/
  data : AnalyticData (N.model shrunk)
  /-- The path of structures. -/
  path : (markedDiagram (N.model shrunk) marking).target.Path (D.d + 1)
  isShortNeck : IsShortNeck N shrunk A J U K b P marking data path

namespace ShortNeck

variable {N : NeckPlace D} {A : AnalyticData D} {J : D.target.Path D.d} {U : Set AngleTorus}
  {K : ℝ≥0} {b : ℝ} {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} (M : ShortNeck N A J U K b P)

/-- The diagram on the surface of the neck. -/
abbrev diagram : PointedDiagram := markedDiagram (N.model M.shrunk) M.marking

/-- The part of the old surface outside `‖ζ‖ = 2 √b`. -/
def outer : OpenPartialHomeomorph D.Surface M.marking.Carrier :=
  neckOuter N.coord M.marking.map.toHomeomorph (2 * √b)

/-- The part inside `‖ζ‖ = √b / 2`. -/
def inner : Set M.marking.Carrier := neckInner N.coord M.marking.map.toHomeomorph (√b / 2)

/-- The part inside is open. -/
theorem isOpen_inner : IsOpen M.inner := isOpen_neckInner _ _

/-- The two parts are apart. -/
theorem disjoint_outer_inner : Disjoint M.outer.target M.inner :=
  disjoint_neckOuter_neckInner _ (by linarith [Real.sqrt_nonneg b])

/-- The tuples with one point inside and the others outside. -/
def split : OpenPartialHomeomorph (SymmetricProductSpace D.Surface D.d × M.marking.Carrier)
    (SymmetricProductSpace M.marking.Carrier (D.d + 1)) :=
  splitChart M.outer M.isOpen_inner M.disjoint_outer_inner

/-- The outer part acts as the old piece. -/
theorem outer_apply (x : D.Surface) : M.outer x = M.marking.map (oldMap M.small x) := rfl

include M in
/-- The size of the band is below its square root. -/
theorem sqrt_bounds : 0 < √b ∧ b = √b ^ 2 ∧ 16 * √b < 1 ∧ 4 * M.size ≤ √b / 4 := by
  have hb : 0 < b := M.shrunk.pos.trans_le M.size_le
  have h0 : 0 < √b := Real.sqrt_pos.2 hb
  have h1 : b = √b ^ 2 := (Real.sq_sqrt hb.le).symm
  have h2 : 16 * √b < 1 := by nlinarith [M.lt]
  exact ⟨h0, h1, h2, by nlinarith [M.size_le]⟩

/-- The points of the outer part. -/
theorem mem_outer_source {x : D.Surface} : x ∈ M.outer.source ↔
    ¬(x ∈ (N.coord.coord 0).source ∧ ‖N.coord.coord 0 x‖ ≤ 2 * √b) := by
  obtain ⟨h0, h1, h2, h3⟩ := M.sqrt_bounds
  refine Iff.trans ?_ (M.shrunk.mem_outerPiece_source (by linarith) (by linarith))
  exact and_iff_left (mem_univ _)

/-- The points of the outer part are old points. -/
theorem outer_source_subset : M.outer.source ⊆ (oldMap M.small).source := fun _ hx => hx.1.1

/-- The points off the disc are outside. -/
theorem mem_outer_source_of_notMem {x : D.Surface} (hx : x ∉ (N.coord.coord 0).source) :
    x ∈ M.outer.source := M.mem_outer_source.2 fun h => hx h.1

/-- The points of the torus off the disc at the puncture are inside. -/
theorem map_newMap_mem_inner {y : AngleTorus} (hy : y ∈ (newMap M.small).source) :
    M.marking.map (newMap M.small y) ∈ M.inner := ⟨_, Or.inl ((newMap M.small).map_source hy), rfl⟩

/-- The points of the torus off the disc of its coordinate are in the new piece. -/
theorem mem_newMap_source {y : AngleTorus} (hy : y ∉ (torusCoordinates.coord 0).source) :
    y ∈ (newMap M.small).source := by
  rw [newMap_source _ M.shrunk.target]
  exact notMem_small_disc torusCoordinates hy

/-- The outer part is holomorphic both ways. -/
theorem contMDiffOn_outer : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω M.outer M.outer.source ∧
    ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω M.outer.symm M.outer.target :=
  M.isShortNeck.toIsNeckMarking.contMDiffOn_neckOuter N.coord _

/-- The marking is holomorphic at the old points. -/
theorem mdifferentiableAt_map {p : ModelSurface M.small} (hp : p ∈ (oldMap M.small).target) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) M.marking.map p := by
  have hx := (oldMap M.small).map_target hp
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (M.marking.map ∘ oldMap M.small)
      ((oldMap M.small).symm p) :=
    (M.isShortNeck.toIsNeckMarking.contMDiffOn_old.1.contMDiffAt ((oldMap M.small ≫ₕ
      M.marking.map.toHomeomorph.toOpenPartialHomeomorph).open_source.mem_nhds
        ⟨hx, mem_univ _⟩)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (oldMap M.small).symm p :=
    ((contMDiffOn_oldMap M.small).2.contMDiffAt
      ((oldMap M.small).open_target.mem_nhds hp)).mdifferentiableAt (by simp)
  refine (h1.comp p h2).congr_of_eventuallyEq ?_
  filter_upwards [(oldMap M.small).open_target.mem_nhds hp] with q hq
  exact congrArg M.marking.map ((oldMap M.small).right_inv hq).symm

/-- **The coordinate of the torus** on the inner side.  It turns the structure of the torus into
`i`, and its area form is at most `K` times that of the neck. -/
theorem exists_torusPart : ∃ e : OpenPartialHomeomorph AngleTorus M.marking.Carrier,
    e.source = {y | M.size / 4 < ‖centredLift y‖} ∧
    e.target = M.marking.map '' innerSide M.small N.coord 1 ∧
    (∀ y ∈ (newMap M.small).source, e y = M.marking.map (newMap M.small y)) ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm e.target ∧
    (∀ y ∈ e.source, ∀ u : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y (P y u)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y u)) ∧
    ∀ y ∈ e.source, ∀ u v : ℂ, 0 ≤ ((starRingEnd ℂ) u * v).im →
      ((starRingEnd ℂ) u * v).im ≤
        K * (markedData (D := N.model M.shrunk) M.marking M.data).metric.inner (e y)
          (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y u) : ℂ)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e y v) := by
  obtain ⟨h0, h1, h2, h3⟩ := M.sqrt_bounds
  obtain ⟨E, hEs, hEt, hE, hE', hEn, hEd⟩ := M.shrunk.exists_innerChart (by linarith)
  have hEd' : ∀ y ∈ E.source, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) E y := fun y hy =>
    (hE.contMDiffAt (E.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hd : ∀ y ∈ E.source, ∀ u : ℂ,
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.marking.map ∘ E) y u : ℂ) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.marking.map (E y) (Stab.planeDeriv E y u) := fun y hy u =>
    DFunLike.congr_fun (mfderiv_comp y (M.marking.map.mdifferentiable (by simp) _)
      (mdifferentiableAt_real_of_complex (hEd' y hy))) u
  have hsrc : (E ≫ₕ M.marking.map.toHomeomorph.toOpenPartialHomeomorph).source = E.source :=
    inter_eq_left.2 fun _ _ => mem_univ _
  refine ⟨E ≫ₕ M.marking.map.toHomeomorph.toOpenPartialHomeomorph, hsrc.trans hEs, ?_,
    fun y hy => congrArg M.marking.map (hEn hy), ?_, ?_, fun y hy u => ?_, fun y hy u v huv => ?_⟩
  · rw [← hEt]
    ext q
    constructor
    · exact fun h => ⟨_, h.2, M.marking.map.apply_symm_apply q⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨mem_univ _, show M.marking.map.symm (M.marking.map p) ∈ E.target by
        rwa [M.marking.map.symm_apply_apply]⟩
  · rw [hsrc]
    exact M.marking.map.contMDiff.comp_contMDiffOn (contMDiffOn_real hE)
  · exact (contMDiffOn_real hE').comp M.marking.map.symm.contMDiff.contMDiffOn fun q hq => hq.2
  · rw [hsrc] at hy
    show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.marking.map ∘ E) y (P y u) : ℂ) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.marking.map ∘ E) y u)
    by_cases hyn : y ∈ (newMap M.small).source
    · have hev : M.marking.map ∘ E =ᶠ[𝓝 y] M.marking.map ∘ newMap M.small := by
        filter_upwards [(newMap M.small).open_source.mem_nhds hyn] with q hq
        exact congrArg M.marking.map (hEn hq)
      rw [hev.mfderiv_eq]
      exact M.isShortNeck.new y hyn u
    rw [newMap_source _ M.shrunk.target, mem_compl_iff, mem_torusDisc_iff (by norm_num),
      not_not] at hyn
    rw [M.isTorusStructure.eq_I y (by linarith)]
    have hp : E y ∈ (oldMap M.small).target := by
      rw [hEs] at hy
      have hl := M.shrunk.pos
      have hη : 0 < ‖centredLift y‖ := (by linarith : 0 < M.size / 4).trans hy.out
      set ζ : ℂ := ((M.size / 4 : ℝ) : ℂ) / centredLift y with hζ
      have hn : ‖ζ‖ = (M.size / 4) / ‖centredLift y‖ := by
        rw [hζ, norm_div, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have h₁ : M.size < ‖ζ‖ := by rw [hn, lt_div_iff₀ hη]; nlinarith
      have h₂ : ‖ζ‖ < 1 := by rw [hn, div_lt_one hη]; exact hy.out
      have h := hEd ζ h₁ h₂
      rw [div_div_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith : M.size / 4 ≠ 0)),
        centredProj_centredLift] at h
      exact h ▸ (oldMap M.small).map_source (M.shrunk.symm_mem_oldMap_source h₁ (by linarith)).1
    exact HeegaardFloer.ModuliTransport.mfderiv_real_smul_I
      ((M.mdifferentiableAt_map hp).comp y (hEd' y hy)) u
  · rw [hsrc] at hy
    set L : ℂ →L[ℝ] ℂ := Stab.planeDeriv E y with hLdef
    have hLI : L Complex.I = Complex.I * L 1 := by
      have h : L (Complex.I * 1) = Complex.I * L 1 :=
        HeegaardFloer.ModuliTransport.mfderiv_real_smul_I (hEd' y hy) 1
      rwa [mul_one] at h
    have hL : ∀ w : ℂ, L w = w * L 1 := fun w => by
      conv_lhs => rw [show w = w.re • (1 : ℂ) + w.im • Complex.I by simp [Complex.real_smul]]
      rw [map_add, map_smul, map_smul, hLI, Complex.real_smul, Complex.real_smul]
      linear_combination L 1 * Complex.re_add_im w
    have key : ∀ B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ, (∀ a b, B a b = B b a) →
        (∀ a b, B (Complex.I * a) (Complex.I * b) = B a b) → ∀ w : ℂ,
        B (Complex.I * (u * w)) (v * w) = B w w * ((starRingEnd ℂ) u * v).im := fun B hs hi w => by
      rw [Beltrami.hermitian_apply hs hi, Beltrami.hermitian_apply hs hi w]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re,
        Complex.conj_im]
      ring
    have h4 := M.isShortNeck.norm_le E hEs hEn hEd y hy 1
    rw [norm_one, one_pow] at h4
    refine (le_mul_of_one_le_left huv h4).trans_eq ((mul_assoc _ _ _).trans ?_)
    refine congrArg ((K : ℝ) * ·) (((key _ (M.data.metric.symm _)
      (M.data.isInvariantI_metric _) (L 1)).symm.trans ?_).trans
      ((metric_markedData (D := N.model M.shrunk) M.marking M.data (E y) (L u) (L v)).symm.trans
        (congrArg₂ (fun a b : ℂ => (markedData (D := N.model M.shrunk) M.marking
          M.data).metric.inner (M.marking.map (E y)) (Complex.I * a : ℂ) b)
          (hd y hy u).symm (hd y hy v).symm)))
    rw [← hL, ← hL]
    rfl

/-- The coordinate of the torus on the inner side. -/
def torusPart : OpenPartialHomeomorph AngleTorus M.marking.Carrier := M.exists_torusPart.choose

/-- The domain of the coordinate. -/
theorem torusPart_source : M.torusPart.source = {y | M.size / 4 < ‖centredLift y‖} :=
  M.exists_torusPart.choose_spec.1

/-- The coordinate on the new piece. -/
theorem torusPart_apply {y : AngleTorus} (hy : y ∈ (newMap M.small).source) :
    M.torusPart y = M.marking.map (newMap M.small y) :=
  M.exists_torusPart.choose_spec.2.2.1 y hy

/-- The coordinate is smooth both ways. -/
theorem contMDiffOn_torusPart : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ M.torusPart M.torusPart.source ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ M.torusPart.symm M.torusPart.target :=
  ⟨M.exists_torusPart.choose_spec.2.2.2.1, M.exists_torusPart.choose_spec.2.2.2.2.1⟩

/-- The coordinate turns the structure of the torus into `i`. -/
theorem mfderiv_torusPart {y : AngleTorus} (hy : y ∈ M.torusPart.source) (u : ℂ) :
    (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.torusPart y (P y u)) =
      Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.torusPart y u) :=
  M.exists_torusPart.choose_spec.2.2.2.2.2.1 y hy u

/-- The area form of the torus is at most `K` times that of the neck. -/
theorem area_torusPart {y : AngleTorus} (hy : y ∈ M.torusPart.source) {u v : ℂ}
    (h : 0 ≤ ((starRingEnd ℂ) u * v).im) : ((starRingEnd ℂ) u * v).im ≤
      K * (markedData (D := N.model M.shrunk) M.marking M.data).metric.inner (M.torusPart y)
        (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.torusPart y u) : ℂ)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.torusPart y v) :=
  M.exists_torusPart.choose_spec.2.2.2.2.2.2 y hy u v h

/-- The inner part is in the part of the torus. -/
theorem inner_subset_torusPart_target : M.inner ⊆ M.torusPart.target := by
  obtain ⟨h0, h1, h2, h3⟩ := M.sqrt_bounds
  rw [torusPart, M.exists_torusPart.choose_spec.2.1]
  exact image_mono (innerSide_mono (by linarith))

/-- The part of the torus has the new piece in its domain. -/
theorem newMap_source_subset : (newMap M.small).source ⊆ M.torusPart.source := by
  intro y hy
  rw [M.torusPart_source, mem_ofPred_eq]
  rw [newMap_source _ M.shrunk.target, mem_compl_iff, mem_torusDisc_iff (by norm_num),
    not_le] at hy
  linarith [M.lt, M.size_le]

/-- **The metric outside** is the old one. -/
theorem metric_outer {x : D.Surface} (hx : x ∈ M.outer.source) (u v : ℂ) :
    (markedData (D := N.model M.shrunk) M.marking M.data).metric.inner (M.outer x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.outer x u) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.outer x v) =
        A.metric.inner x u v := by
  have hxo := M.outer_source_subset hx
  have ho : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (oldMap M.small) x :=
    ((contMDiffOn_real (contMDiffOn_oldMap M.small).1).contMDiffAt
      ((oldMap M.small).open_source.mem_nhds hxo)).mdifferentiableAt (by simp)
  have hd : ∀ u : ℂ, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.outer x u : ℂ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.marking.map (oldMap M.small x)
        (Stab.planeDeriv (oldMap M.small) x u) := fun u =>
    DFunLike.congr_fun (mfderiv_comp x (M.marking.map.mdifferentiable (by simp) _) ho) u
  have hI : ∀ w : ℂ, Complex.I * (-Complex.I * w) = w := fun w => by
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have h1 : (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.outer x (-Complex.I * u : ℂ)) :
      ℂ) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) M.outer x u :=
    (mfderiv_mul_I M.outer M.contMDiffOn_outer.1 hx _).symm.trans (by rw [hI])
  have h2 : (Complex.I * Stab.planeDeriv (oldMap M.small) x (-Complex.I * u : ℂ) : ℂ) =
      Stab.planeDeriv (oldMap M.small) x u :=
    (mfderiv_mul_I (oldMap M.small) (contMDiffOn_oldMap M.small).1 hxo _).symm.trans
      (congrArg _ (hI u))
  refine (congrArg₂ (fun a b : ℂ => (markedData (D := N.model M.shrunk) M.marking
    M.data).metric.inner (M.outer x) a b) (h1.symm.trans (congrArg (Complex.I * ·) (hd _)))
      (hd v)).trans ((metric_markedData (D := N.model M.shrunk) M.marking M.data
        (oldMap M.small x) _ _).trans ((congrArg (fun a : ℂ => M.data.metric.inner
          (oldMap M.small x) a (Stab.planeDeriv (oldMap M.small) x v)) h2).trans
            (M.isShortNeck.metric_old x hxo (fun h => ?_) u v)))
  obtain ⟨h3, h4, h5, h6⟩ := M.sqrt_bounds
  have h7 : √M.size ≤ √b := Real.sqrt_le_sqrt M.size_le
  have h8 := (M.shrunk.oldMap_mem_innerSide_iff (?_ : 4 * M.size ≤ 2 * √M.size) hxo).1 h
  · exact M.mem_outer_source.1 hx ⟨h8.1, by linarith [h8.2]⟩
  · nlinarith [Real.sq_sqrt M.shrunk.pos.le, Real.sqrt_nonneg M.size]

end ShortNeck

end FurtherProofs.FloerNaturality
