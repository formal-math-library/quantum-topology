/-
The orientation of a surface bundle over the pair of pants at the fibre over the origin.
-/
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.FurtherNotions.PantsBundle.Edges
import Canon.Lemmas.FurtherNotions.PantsBundle.Outward

/-!
# Corner coordinates at the fibre over the origin

Two half lines are mapped to the square about the origin of the pair of pants by two decreasing
coordinates.  With the coordinate of the fibre this gives a map of the product of two half lines
and the fibre to the bundle which carries the class of the product orientation at a point over the
origin to that of the orientation of the bundle.

## Main definitions

* `FurtherNotions.PantsBundle.cornerPoint`.

## Main results

* `FurtherNotions.PantsBundle.isLocalCycleAt_push_snd`: the fibre as the boundary of a half collar.
* `FurtherNotions.PantsBundle.isLocalCycleAt_push_corner`: the orientation at the fibre.
-/

open Set Function Module AlgebraicTopology Topology TopologicalSpace
open BordismPresentation.SignatureLayer
open Bundle (Trivialization)
open Manifold (halfLineCoord halfLineMk lineOrientation)
open PlanarDomain (planeOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PantsBundle

/-- A map `κ` of oriented manifolds carries the local class to the local class when a map `f`,
orientation preserving and injective at the point, makes the composite with `f` such a map. -/
theorem isLocalCycleAt_push_of_comp
    {E₁ : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    {H₁ : Type} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
    {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
    {E₂ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
    {H₂ : Type} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H₂ M] [IsManifold I₂ 1 M]
    {E₃ : Type} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
    {H₃ : Type} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
    {M' : Type} [TopologicalSpace M'] [T2Space M'] [ChartedSpace H₃ M'] [IsManifold I₃ 1 M']
    {o₁ : Manifold.Orientation I₁ N} {o₂ : Manifold.Orientation I₂ M}
    {o₃ : Manifold.Orientation I₃ M'} {d : ℕ} (h₁ : finrank ℝ E₁ = d + 1)
    (h₂ : finrank ℝ E₂ = d + 1) (h₃ : finrank ℝ E₃ = d + 1) (κ : C(N, M)) (f : C(M, M')) {x : N}
    (hx : I₁.IsInteriorPoint x) (hκ : I₂.IsInteriorPoint (κ x))
    (hfκ : I₃.IsInteriorPoint (f (κ x))) (hf : MDifferentiableAt I₂ I₃ f (κ x))
    (hfo : o₂.PreservesAt o₃ f (κ x)) (hfx : ∀ y, f y = f (κ x) → y = κ x)
    (hg : MDifferentiableAt I₁ I₃ (f.comp κ) x) (hgo : o₁.PreservesAt o₃ (f.comp κ) x)
    (hκx : ∀ y, κ y = κ x → y = x) {e : singularChain N (d + 1)}
    (he : Manifold.IsLocalCycleAt o₁ e x) :
    Manifold.IsLocalCycleAt o₂ (singularChainPush (d + 1) κ e) (κ x) := by
  obtain ⟨e', he', hloc⟩ := Manifold.exists_forall_isLocalCycleAt o₁ h₁
    (isCompact_singleton (x := x)) fun y hy => (show y = x from hy) ▸ hx
  have hgx : ∀ y, f.comp κ y = f.comp κ x → y = x := fun y hy => hκx y (hfx _ hy)
  have hz := (hloc x rfl).push h₁ (f.comp κ) hx hfκ hg hgo hgx
  obtain ⟨ψ, hψ, hψx, hψ1⟩ := hz.exists_cocycle_isVanishingOn_compl_singleton h₃ hfκ
  have h := Manifold.IsLocalCycleAt.of_linearCombination_eq_one h₂ h₃ f hκ hfκ hf hfo hfx
    (a := singularChainPush (d + 1) κ e') (by
      rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn d κ (S := {x}ᶜ) (T := {κ x}ᶜ)
        (fun y hy hy' => hy (hκx y hy')) he')
    hψ hψx hz hψ1 (by rw [← singularChainPush_comp]; exact hψ1)
  obtain ⟨w, u, hu, hw⟩ := (hloc x rfl).homologousRel h₁ hx he
  refine h.of_homologousRel ⟨singularChainPush _ κ w, singularChainPush _ κ u,
    singularChainPush_mem_singularChainsIn _ κ (S := {x}ᶜ) (T := {κ x}ᶜ)
      (fun y hy hy' => hy (hκx y hy')) hu, ?_⟩
  rw [singularChainBoundary_singularChainPush]
  rw [show singularChainBoundary N (d + 1 + 1) w = _ from hw, map_sub, map_sub]
  rfl

/-- A chain of an open part which represents the orientation there represents it in the
manifold. -/
theorem isLocalCycleAt_push_subtype {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {n : ℕ}
    (hn : finrank ℝ V = n) {U : Opens M} {x : U} (hx : I.IsInteriorPoint (x : M))
    {z : singularChain U n} (hz : Manifold.IsLocalCycleAt (o.restrictOpens U) z x) :
    Manifold.IsLocalCycleAt o (singularChainPush n ⟨Subtype.val, continuous_subtype_val⟩ z) x :=
  hz.push hn (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M))
    (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 hx) hx
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero) (o.restrictOpens_preserves U _)
    fun _ hy => Subtype.ext hy

/-- A point of a half collar with positive height over an interior point is an interior point. -/
theorem isInteriorPoint_halfLineMk {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] {s : ℝ} (hs : 0 < s) {y : M} (hy : I.IsInteriorPoint y) :
    ((𝓡∂ 1).prod I).IsInteriorPoint (halfLineMk s, y) := by
  show _ ∈ ((𝓡∂ 1).prod I).interior _
  rw [ModelWithCorners.interior_prod]
  refine ⟨((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => hs.ne' ?_, hy⟩
  rw [← Manifold.halfLineCoord_mk_of_nonneg hs.le]
  exact (Manifold.mem_boundary_euclideanHalfSpace_iff _).1 h

/-- The part below the height `1` of the boundary of a chain of the half collar which represents
the orientation opposite to the product one at the height `1` represents that of the fibre. -/
theorem isLocalCycleAt_push_snd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
    {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold I ∞ F]
    {oF : Manifold.Orientation I F} {m : ℕ} (hm : finrank ℝ V = m + 1)
    {b : singularChain (EuclideanHalfSpace 1 × F) (m + 1 + 1)} {y : F} (hy : I.IsInteriorPoint y)
    (hb : Manifold.IsLocalCycleAt (-(BordismB.halfLine.prod oF)) b (halfLineMk 1, y))
    {t r : singularChain (EuclideanHalfSpace 1 × F) (m + 1)}
    (ht : t ∈ singularChainsIn _ {q | halfLineCoord q.1 < 1} (m + 1))
    (hr : r ∈ singularChainsIn _ {q | 1 < halfLineCoord q.1} (m + 1))
    (hbd : singularChainBoundary _ (m + 1 + 1) b = t + r)
    (ht0 : singularChainBoundary _ (m + 1) t = 0) :
    Manifold.IsLocalCycleAt oF (singularChainPush (m + 1) ⟨Prod.snd, continuous_snd⟩ t) y := by
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have hc : Continuous fun q : EuclideanHalfSpace 1 × F => halfLineCoord q.1 :=
    Manifold.continuous_halfLineCoord.comp continuous_fst
  obtain ⟨d, rfl⟩ := ht
  have hd0 : singularChainBoundary _ (m + 1) d = 0 :=
    singularChainPush_injective _ (f := (ContinuousMap.id (EuclideanHalfSpace 1 × F)).restrict _)
      Subtype.val_injective (by rw [← singularChainBoundary_singularChainPush, map_zero]; exact ht0)
  have key := isLocalCycleAt_push_of_isLocalCycleAt (o := oF) (m := m) (q := y) (s := 1)
    (oX := -(BordismB.halfLine.prod oF)) (a := b) (A := univ) (L := {q | halfLineCoord q.1 < 1})
    (N := {q | 1 < halfLineCoord q.1} ∪ {q | q.2 ≠ y}) hm (by simp [hm, add_comm])
    hy one_pos (ContinuousMap.id _) (fun e he => ?_)
    (isInteriorPoint_halfLineMk one_pos hy) isOpen_univ
    (isOpen_lt hc continuous_const) ((isOpen_lt continuous_const hc).union
      (isOpen_ne_fun continuous_snd continuous_const)) ?_ (fun _ => trivial) ?_ ?_
    (ContinuousMap.comp ⟨Prod.snd, continuous_snd⟩ ((ContinuousMap.id _).restrict _)) ?_ ?_ ?_ hb
    (singularChainsIn_mono subset_union_left _ hr) hbd ?_
  · rwa [singularChainPush_comp] at key
  · have h1 : singularSimplexMap (m + 1 + 1) (ContinuousMap.id (EuclideanHalfSpace 1 × F)) = id :=
      funext fun _ => SingularSimplex.ext_toMap fun _ => rfl
    rw [singularChainPush, h1]
    simpa using he
  · rintro ⟨t, z⟩ ⟨-, hz⟩
    by_cases hzy : z = y
    · subst hzy
      rcases lt_trichotomy (halfLineCoord t) 1 with h1 | h1 | h1
      · exact Or.inl h1
      · exact (hz (Prod.ext (Manifold.halfLine_ext
          (h1.trans (Manifold.halfLineCoord_mk_of_nonneg zero_le_one).symm)) rfl)).elim
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr hzy)
  · intro z
    show halfLineCoord (halfLineMk 0) < 1
    rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    exact one_pos
  · intro q hq
    by_cases hqy : q.2 = y
    · exact Or.inl (not_le.1 fun h1 => hq ⟨h1, hqy⟩)
    · exact Or.inr hqy
  · rintro ⟨q, hq⟩ (h1 | h1)
    · exact (lt_asymm (show halfLineCoord q.1 < 1 from hq) h1).elim
    · exact h1
  · exact Filter.Eventually.of_forall fun _ => rfl
  · exact (mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _
  · rw [hd0, map_zero]
    exact Submodule.zero_mem _

/-! ### The plane -/

/-- The identification of the real plane with the complex numbers, as a differentiable map of the
product of two lines. -/
theorem hasMFDerivAt_equivRealProdCLM_symm (q : ℝ × ℝ) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) (Complex.equivRealProdCLM.symm : ℝ × ℝ → ℂ) q
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasMFDerivAt

/-- The identification of the real plane with the complex numbers preserves orientation. -/
theorem preservesAt_equivRealProdCLM_symm (q : ℝ × ℝ) :
    (lineOrientation.prod lineOrientation).PreservesAt planeOrientation
      Complex.equivRealProdCLM.symm q := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos Manifold.finrank_real_prod_real
    Complex.finrank_real_complex (Basis.finTwoProd ℝ) Complex.basisOneI
    (_root_.Orientation.prod_singleton_orientation (R := ℝ))
    (PlanarDomain.planeOrientation_toFun _) ?_
  rw [(hasMFDerivAt_equivRealProdCLM_symm q).mfderiv]
  have h : (fun i => (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) (Basis.finTwoProd ℝ i)) =
      Complex.basisOneI := by
    funext i
    fin_cases i
    · show Complex.equivRealProdCLM.symm (Basis.finTwoProd ℝ 0) = Complex.basisOneI 0
      simp [Complex.equivRealProdCLM_symm_apply]
    · show Complex.equivRealProdCLM.symm (Basis.finTwoProd ℝ 1) = Complex.basisOneI 1
      simp [Complex.equivRealProdCLM_symm_apply]
  have h1 : Complex.basisOneI.det (fun i => (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
    (Basis.finTwoProd ℝ i)) = 1 := by rw [h, Basis.det_self]
  exact h1.symm ▸ one_pos

section Corner

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ V H} {F : Type} [TopologicalSpace F] [ChartedSpace H F]

/-- Two real coordinates and a point of the fibre give a complex coordinate and a point of the
fibre. -/
def planeCoord (q : ℝ × (ℝ × F)) : ℂ × F := (Complex.equivRealProdCLM.symm (q.1, q.2.1), q.2.2)

/-- The map `planeCoord` is differentiable. -/
theorem mdifferentiableAt_planeCoord (q : ℝ × (ℝ × F)) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℂ).prod I) planeCoord q := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
      (fun q : ℝ × (ℝ × F) => (q.1, q.2.1)) q :=
    mdifferentiableAt_fst.prodMk (mdifferentiableAt_fst.comp q mdifferentiableAt_snd)
  exact ((hasMFDerivAt_equivRealProdCLM_symm _).mdifferentiableAt.comp q h1).prodMk
    (mdifferentiableAt_snd.comp q mdifferentiableAt_snd)

variable [FiniteDimensional ℝ V] [IsManifold I 1 F] {oF : Manifold.Orientation I F}

/-- The map `planeCoord` preserves orientation. -/
theorem preservesAt_planeCoord (q : ℝ × (ℝ × F)) :
    (lineOrientation.prod (lineOrientation.prod oF)).PreservesAt (planeOrientation.prod oF)
      planeCoord q := by
  refine Manifold.Orientation.PreservesAt.of_comp_right (j := Equiv.prodAssoc ℝ ℝ F)
    (w := ((q.1, q.2.1), q.2.2))
    (Manifold.Orientation.preserves_prodAssoc lineOrientation lineOrientation oF _) ?_
    (mdifferentiableAt_planeCoord q) ?_
  · exact Manifold.Orientation.PreservesAt.prodMap (preservesAt_equivRealProdCLM_symm _)
      (Manifold.Orientation.preservesAt_id oF _)
      (hasMFDerivAt_equivRealProdCLM_symm _).mdifferentiableAt mdifferentiableAt_id
  · exact (mdifferentiableAt_fst.comp _ mdifferentiableAt_fst).prodMk
      ((mdifferentiableAt_snd.comp _ mdifferentiableAt_fst).prodMk mdifferentiableAt_snd)

/-! ### The corner -/

/-- The function which falls from `s` to `-s`, with slope `-1`, and is constant from then on. -/
def fall (s t : ℝ) : ℝ := s - min t (2 * s)

/-- The function `fall s` vanishes at `s` only. -/
theorem fall_eq_zero_iff {s t : ℝ} (hs : 0 < s) : fall s t = 0 ↔ t = s := by
  unfold fall
  rcases le_total t (2 * s) with h | h
  · rw [min_eq_left h]
    constructor <;> intro h' <;> linarith
  · rw [min_eq_right h]
    constructor <;> intro h' <;> linarith

/-- The function `fall s` is nonnegative up to `s`. -/
theorem fall_nonneg_iff {s t : ℝ} (hs : 0 < s) : 0 ≤ fall s t ↔ t ≤ s := by
  unfold fall
  rcases le_total t (2 * s) with h | h
  · rw [min_eq_left h, sub_nonneg]
  · rw [min_eq_right h]
    constructor <;> intro h' <;> linarith

/-- The values of `fall s` on the half line lie between `-s` and `s`. -/
theorem abs_fall_le {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) : |fall s t| ≤ s := by
  unfold fall
  rw [abs_le]
  constructor
  · linarith [min_le_right t (2 * s)]
  · linarith [le_min ht (by linarith : 0 ≤ 2 * s)]

/-- The decreasing coordinate of the half line is differentiable and reverses orientation. -/
theorem preservesAt_fall {s : ℝ} (hs : 0 < s) :
    MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fall s ∘ halfLineCoord) (halfLineMk s) ∧
      BordismB.halfLine.PreservesAt (-lineOrientation) (fall s ∘ halfLineCoord) (halfLineMk s) := by
  have h : HasDerivAt (fall s) (-1) (halfLineCoord (halfLineMk s)) := by
    rw [Manifold.halfLineCoord_mk_of_nonneg hs.le]
    refine ((hasDerivAt_id s).const_sub s).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds (show s < 2 * s by linarith)] with t ht
    rw [fall, min_eq_left ht.le]
    rfl
  have hd := (Manifold.hasMFDerivAt_halfLineCoord (halfLineMk s)).mdifferentiableAt
  exact ⟨MDifferentiableAt.comp (I' := 𝓘(ℝ, ℝ)) _ h.differentiableAt.mdifferentiableAt hd,
    Manifold.Orientation.PreservesAt.comp
      (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg h (by norm_num) _)
      (Manifold.preservesAt_halfLineCoord _) h.differentiableAt.mdifferentiableAt hd⟩

/-- The map of the product of two half lines with the fibre to the product of the plane with the
fibre by two decreasing coordinates. -/
def cornerMap (q : EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × F)) : ℂ × F :=
  planeCoord (fall (1 / 8) (halfLineCoord q.1), (fall 1 (halfLineCoord q.2.1), q.2.2))

/-- The map `cornerMap` is differentiable and preserves orientation over the origin. -/
theorem preservesAt_cornerMap (y : F) :
    MDifferentiableAt ((𝓡∂ 1).prod ((𝓡∂ 1).prod I)) (𝓘(ℝ, ℂ).prod I) cornerMap
        (halfLineMk (1 / 8), (halfLineMk 1, y)) ∧
      (BordismB.halfLine.prod (BordismB.halfLine.prod oF)).PreservesAt (planeOrientation.prod oF)
        cornerMap (halfLineMk (1 / 8), (halfLineMk 1, y)) := by
  obtain ⟨d₁, h₁⟩ := preservesAt_fall (s := 1 / 8) (by norm_num)
  obtain ⟨d₂, h₂⟩ := preservesAt_fall (s := 1) (by norm_num)
  have d₃ : MDifferentiableAt ((𝓡∂ 1).prod I) (𝓘(ℝ, ℝ).prod I)
    (Prod.map (fall 1 ∘ halfLineCoord) (id : F → F)) (halfLineMk 1, y) :=
      d₂.prodMap mdifferentiableAt_id
  have h₃ := Manifold.Orientation.PreservesAt.prodMap (p := (halfLineMk 1, y)) h₂
    (Manifold.Orientation.preservesAt_id oF y) d₂ mdifferentiableAt_id
  have d₄ := d₁.prodMap d₃
  have h₄ := Manifold.Orientation.PreservesAt.prodMap (p := (halfLineMk (1 / 8), (halfLineMk 1, y)))
    h₁ h₃ d₁ d₃
  rw [Manifold.Orientation.neg_prod, Manifold.Orientation.neg_prod, Manifold.Orientation.prod_neg,
    Manifold.Orientation.neg_neg] at h₄
  exact ⟨(mdifferentiableAt_planeCoord _).comp _ d₄, Manifold.Orientation.PreservesAt.comp
    (preservesAt_planeCoord _) h₄ (mdifferentiableAt_planeCoord _) d₄⟩

end Corner

/-- The point of the square about the origin with two decreasing coordinates. -/
def cornerPoint (q : EuclideanHalfSpace 1 × EuclideanHalfSpace 1) : pants :=
  ⟨Complex.equivRealProdCLM.symm (fall (1 / 8) (halfLineCoord q.1), fall 1 (halfLineCoord q.2)), by
    have h1 := abs_fall_le (s := 1 / 8) (by norm_num) (Manifold.halfLineCoord_nonneg q.1)
    have h2 := abs_fall_le (s := 1) (by norm_num) (Manifold.halfLineCoord_nonneg q.2)
    have h3 := abs_le.1 h1
    refine mem_pants_of_sq (c := 1) (Or.inl rfl)
      ((Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add h1 h2).trans (by norm_num))) ?_ ?_
    · show 1 / 4 ≤ (fall (1 / 8) _ - 1) ^ 2 + (fall 1 _) ^ 2
      nlinarith [sq_nonneg (fall 1 (halfLineCoord q.2))]
    · show 1 / 4 ≤ (fall (1 / 8) _ + 1) ^ 2 + (fall 1 _) ^ 2
      nlinarith [sq_nonneg (fall 1 (halfLineCoord q.2))]⟩

/-- The point of the square depends continuously on the two coordinates. -/
theorem continuous_cornerPoint : Continuous cornerPoint := by
  have h : ∀ s : ℝ, Continuous fun t : EuclideanHalfSpace 1 => fall s (halfLineCoord t) := fun s =>
    continuous_const.sub (Manifold.continuous_halfLineCoord.min continuous_const)
  exact (Complex.equivRealProdCLM.symm.continuous.comp
    (((h _).comp continuous_fst).prodMk ((h _).comp continuous_snd))).subtype_mk _

/-- The two half lines meet over the origin. -/
theorem cornerPoint_eq_origin : cornerPoint (halfLineMk (1 / 8), halfLineMk 1) = origin := by
  refine Subtype.ext ?_
  show Complex.equivRealProdCLM.symm (fall (1 / 8) (halfLineCoord (halfLineMk (1 / 8))),
    fall 1 (halfLineCoord (halfLineMk 1))) = 0
  rw [Manifold.halfLineCoord_mk_of_nonneg (by norm_num),
    Manifold.halfLineCoord_mk_of_nonneg (by norm_num), (fall_eq_zero_iff (by norm_num)).2 rfl,
    (fall_eq_zero_iff one_pos).2 rfl]
  exact map_zero _

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) 1 F] {oF : Manifold.Orientation (𝓡 2) F}
  {E : Type} [TopologicalSpace E] [T2Space E]
  [ChartedSpace (EuclideanHalfSpace 4) E] [IsManifold (𝓡∂ 4) 1 E]
  {oE : Manifold.Orientation (𝓡∂ 4) E} {p : E → pants}

/-- **The orientation at the fibre over the origin.**  The corner coordinates carry the class of
the product orientation to that of the orientation of the bundle. -/
theorem isLocalCycleAt_push_corner (hp : ∀ b, ∃ e : Trivialization F p, b ∈ e.baseSet)
    {R : E → F} {J : pants × F → E} (h : IsStripCoord p R J) {e : Trivialization F p}
    (he : ∀ᶠ z in 𝓝 origin, ∀ x, p x = z → R x = (e x).2)
    (ho : ∀ x, p x = origin →
      oE.PreservesAt (planeOrientation.prod oF) (fun y => ((p y : ℂ), (e y).2)) x)
    (κ : C(EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × F), E))
    (hκ : ∀ q, κ q = J (cornerPoint (q.1, q.2.1), q.2.2)) (y : F)
    {a : singularChain (EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × F)) (3 + 1)}
    (ha : Manifold.IsLocalCycleAt (BordismB.halfLine.prod (BordismB.halfLine.prod oF)) a
      (halfLineMk (1 / 8), (halfLineMk 1, y))) :
    Manifold.IsLocalCycleAt oE (singularChainPush (3 + 1) κ a)
      (κ (halfLineMk (1 / 8), (halfLineMk 1, y))) := by
  have hpc := continuous_of_trivialization hp
  have hpC : Continuous fun x => (p x : ℂ) := continuous_subtype_val.comp hpc
  have hre : ∀ q, |(cornerPoint q : ℂ).re| ≤ 1 / 8 := fun q =>
    abs_fall_le (by norm_num) (Manifold.halfLineCoord_nonneg q.1)
  have hpκ : ∀ q, p (κ q) = cornerPoint (q.1, q.2.1) := fun q => by
    rw [hκ]
    exact h.proj_param _ _ ((hre _).trans (by norm_num))
  have hRκ : ∀ q, R (κ q) = q.2.2 := fun q => by
    rw [hκ]
    exact h.coord_param _ _ ((hre _).trans (by norm_num))
  let U : Opens E := ⟨{x | |(p x : ℂ).re| < 1 / 4},
    isOpen_lt (Complex.continuous_re.comp hpC).abs continuous_const⟩
  let κ' : C(EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × F), U) :=
    ⟨fun q => ⟨κ q, show |(p (κ q) : ℂ).re| < 1 / 4 by
      rw [hpκ]
      exact (hre _).trans_lt (by norm_num)⟩, κ.continuous.subtype_mk _⟩
  let f : C(U, ℂ × F) := ⟨fun x => ((p x : ℂ), R x),
    (hpC.comp continuous_subtype_val).prodMk (h.continuousOn_coord.comp_continuous
      continuous_subtype_val fun x => (show |(p x : ℂ).re| < 1 / 4 from x.2).le)⟩
  let ι : C(U, E) := ⟨Subtype.val, continuous_subtype_val⟩
  set q₀ : EuclideanHalfSpace 1 × (EuclideanHalfSpace 1 × F) :=
    (halfLineMk (1 / 8), (halfLineMk 1, y)) with hq₀
  have hfκ : ⇑(f.comp κ') = cornerMap := funext fun q =>
    Prod.ext (congrArg Subtype.val (hpκ q)) (hRκ q)
  have h0 : p (κ q₀) = origin := (hpκ q₀).trans cornerPoint_eq_origin
  have hint : (𝓡∂ 4).IsInteriorPoint (κ q₀) :=
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => by
      have h1 := (mem_boundary_iff hp (κ q₀)).1 hb
      rw [h0] at h1
      norm_num [origin] at h1
  have hd : MDifferentiableAt (𝓡∂ 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) (fun y => ((p y : ℂ), (e y).2))
      (κ q₀) := by
    obtain ⟨A, hA, -⟩ := ho _ h0
    exact mdifferentiableAt_of_mfderiv_injective ((funext hA : ⇑A = _) ▸ A.injective)
  have hdι : MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) ι (κ' q₀) :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have hev : (fun y => ((p y : ℂ), (e y).2)) ∘ ι =ᶠ[𝓝 (κ' q₀)] f := by
    have h1 : Filter.Tendsto (fun x : U => p x) (𝓝 (κ' q₀)) (𝓝 origin) :=
      h0 ▸ (hpc.comp continuous_subtype_val).tendsto (κ' q₀)
    filter_upwards [h1.eventually he] with x hx
    exact Prod.ext rfl (hx x rfl).symm
  have hfx : ∀ x, f x = f (κ' q₀) → x = κ' q₀ := fun x hx => Subtype.ext (by
    have h1 : p x = p (κ q₀) := Subtype.ext (congrArg Prod.fst hx)
    have h2 : R x = R (κ q₀) := congrArg Prod.snd hx
    rw [← h.param_coord x (le_of_lt x.2), h1, h2]
    exact h.param_coord _ (le_of_lt (κ' q₀).2))
  have hκx : ∀ q, κ' q = κ' q₀ → q = q₀ := fun q hq => by
    have h1 : κ q = κ q₀ := congrArg Subtype.val hq
    have h2 : (cornerPoint (q.1, q.2.1) : ℂ) = 0 := by rw [← hpκ, h1, h0]; rfl
    have h3 : ∀ s : ℝ, 0 < s → ∀ t : EuclideanHalfSpace 1, fall s (halfLineCoord t) = 0 →
        t = halfLineMk s := fun s hs t ht => Manifold.halfLine_ext (by
      rw [Manifold.halfLineCoord_mk_of_nonneg hs.le]
      exact (fall_eq_zero_iff hs).1 ht)
    exact Prod.ext (h3 _ (by norm_num) _ (congrArg Complex.re h2)) (Prod.ext
      (h3 _ one_pos _ (congrArg Complex.im h2))
      ((hRκ q).symm.trans ((congrArg R h1).trans (hRκ q₀))))
  have hdf : MDifferentiableAt (𝓡∂ 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) f (κ' q₀) :=
    (MDifferentiableAt.comp (κ' q₀) (f := ι) hd hdι).congr_of_eventuallyEq hev.symm
  have hof : (oE.restrictOpens U).PreservesAt (planeOrientation.prod oF) f (κ' q₀) :=
    (Manifold.Orientation.PreservesAt.comp (f := ι) (x := κ' q₀) (ho _ h0)
      (oE.restrictOpens_preserves U _) hd hdι).congr_of_eventuallyEq hev
  have hgd : MDifferentiableAt ((𝓡∂ 1).prod ((𝓡∂ 1).prod (𝓡 2))) (𝓘(ℝ, ℂ).prod (𝓡 2))
      (f.comp κ') q₀ := by
    rw [hfκ]
    exact (preservesAt_cornerMap (oF := oF) y).1
  have hgo : (BordismB.halfLine.prod (BordismB.halfLine.prod oF)).PreservesAt
      (planeOrientation.prod oF) (f.comp κ') q₀ := by
    rw [hfκ]
    exact (preservesAt_cornerMap y).2
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have key := isLocalCycleAt_push_of_comp (o₂ := oE.restrictOpens U)
    (o₃ := planeOrientation.prod oF) (d := 3) (by simp) (by simp) (by simp) κ' f (x := q₀)
    (isInteriorPoint_halfLineMk (by norm_num)
      (isInteriorPoint_halfLineMk one_pos BoundarylessManifold.isInteriorPoint))
    (ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 hint)
    BoundarylessManifold.isInteriorPoint hdf hof
    hfx hgd hgo hκx ha
  have h2 := isLocalCycleAt_push_subtype (U := U) (x := κ' q₀) (o := oE) (by simp) hint key
  exact (singularChainPush_comp (3 + 1) ι κ' a).symm ▸ h2

end FurtherNotions.PantsBundle
