/-
A flat brane whose four-chain has a part without boundary.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ClosedChain
import Canon.Lemmas.FurtherProofs.SkeinCount.FlatBrane
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# A chain with a part without boundary

The open half-space `v₀ > 0` of `ℝ⁴` is a proper submanifold of `ℂ³` away from real three-space, by
the map `v ↦ (log v₀ + i, v₁ + i v₂, v₃)`.  With either orientation it may be added to the flat
chain.

## Main definitions

* `SkeinCount.Flat.Part`, `SkeinCount.Flat.partMap`: the open half-space and the map.
* `SkeinCount.Flat.closedBrane 𝔰 p`: the flat brane with this part, oriented by `p`.

## Main result

* `SkeinCount.Flat.false_of_reverses`: no smooth family of chains reverses the part.
-/

open Set
open SkeinsOnBranes.Flat (real field complexStructure Chain boundaryParam)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount.Flat

/-- The open half-space. -/
def Part : TopologicalSpace.Opens (EuclideanHalfSpace 4) :=
  ⟨{v | 0 < v.val 0}, isOpen_lt continuous_const
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.comp continuous_subtype_val)⟩

/-- The map `v ↦ (log v₀ + i, v₁ + i v₂, v₃)`. -/
def partMap (v : Part) : Fin 3 → ℂ :=
  ![⟨Real.log (v.1.val 0), 1⟩, ⟨v.1.val 1, v.1.val 2⟩, (v.1.val 3 : ℂ)]

/-- The open half-space has no boundary. -/
theorem boundary_part : (𝓡∂ 4).boundary Part = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  have h : extChartAt (𝓡∂ 4) p p ∈ frontier (range (𝓡∂ 4)) := hp
  rw [show extChartAt (𝓡∂ 4) p p = p.1.val from rfl,
    frontier_range_modelWithCornersEuclideanHalfSpace] at h
  exact (show 0 < p.1.val 0 from p.2).ne h

/-- The inclusion of the open half-space in `ℝ⁴`. -/
theorem contMDiff_part_val : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ fun v : Part => v.1.val :=
  (ModelWithCorners.contMDiff (I := 𝓡∂ 4)).comp contMDiff_subtype_val

/-- The map of the open half-space is smooth. -/
theorem contMDiff_partMap : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ partMap := by
  intro v
  have hp : ∀ k : Fin 4, ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin 4) => w k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hl : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 4) => Real.log (w 0)) v.1.val :=
    (hp 0).contDiffAt.log (show 0 < v.1.val 0 from v.2).ne'
  have hc : ∀ f g : EuclideanSpace ℝ (Fin 4) → ℝ, ContDiffAt ℝ ∞ f v.1.val →
      ContDiffAt ℝ ∞ g v.1.val → ContDiffAt ℝ ∞ (fun w => (⟨f w, g w⟩ : ℂ)) v.1.val :=
    fun f g hf hg => Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp _ (hf.prodMk hg)
  have h : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 4) =>
      ![(⟨Real.log (w 0), 1⟩ : ℂ), ⟨w 1, w 2⟩, (w 3 : ℂ)]) v.1.val := by
    refine contDiffAt_pi.2 fun k => ?_
    fin_cases k
    · exact hc _ _ hl contDiffAt_const
    · exact hc _ _ (hp 1).contDiffAt (hp 2).contDiffAt
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hp 3).contDiffAt
  exact h.contMDiffAt.comp v (contMDiff_part_val v)

/-- The map of the open half-space is proper. -/
theorem isProperMap_partMap : IsProperMap partMap := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨contMDiff_partMap.continuous, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let B : Set (EuclideanSpace ℝ (Fin 4)) := {w | w 0 ∈ Icc (Real.exp (-R)) (Real.exp R) ∧
    ∀ k : Fin 3, w k.succ ∈ Icc (-R) R}
  have hB : IsCompact B := by
    have h := (isCompact_univ_pi fun k : Fin 4 => isCompact_Icc
      (a := Fin.cons (α := fun _ => ℝ) (Real.exp (-R)) (fun _ => -R) k)
      (b := Fin.cons (α := fun _ => ℝ) (Real.exp R) (fun _ => R) k)).image
        (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℝ)
    convert h using 1
    ext w
    refine ⟨fun hw => ⟨w.ofLp, fun k _ => Fin.cases hw.1 hw.2 k, rfl⟩, ?_⟩
    rintro ⟨w, hw, rfl⟩
    exact ⟨hw 0 trivial, fun k => hw k.succ trivial⟩
  have hi : Topology.IsEmbedding fun v : Part => v.1.val :=
    Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  refine (hi.isInducing.isCompact_preimage' hB fun w hw => ⟨⟨⟨w, ?_⟩, ?_⟩, rfl⟩).of_isClosed_subset
    (hK.isClosed.preimage contMDiff_partMap.continuous) fun v hv => ?_
  · exact (Real.exp_pos _).le.trans hw.1.1
  · exact (Real.exp_pos _).trans_le hw.1.1
  · have h0 := (norm_le_pi_norm _ 0).trans (hR _ hv)
    have h1 := (norm_le_pi_norm _ 1).trans (hR _ hv)
    have h2 := (norm_le_pi_norm _ 2).trans (hR _ hv)
    have h0r := abs_le.1 ((Complex.abs_re_le_norm _).trans h0)
    have h1r := (Complex.abs_re_le_norm _).trans h1
    have h1i := (Complex.abs_im_le_norm _).trans h1
    have hv0 : 0 < v.1.val 0 := v.2
    refine ⟨⟨(Real.le_log_iff_exp_le hv0).1 h0r.1, (Real.log_le_iff_le_exp hv0).1 h0r.2⟩,
      fun k => ?_⟩
    fin_cases k
    · exact abs_le.1 h1r
    · exact abs_le.1 h1i
    · exact abs_le.1 (by simpa [partMap] using h2)

/-- The image of the open half-space misses `ℝ³`. -/
theorem partMap_notMem (v : Part) : partMap v ∉ range real := by
  rintro ⟨x, hx⟩
  have h := congrArg Complex.im (congrFun hx 0)
  simp [partMap, SkeinsOnBranes.Flat.real_apply] at h

/-- The chain that leaves `ℝ³` in a straight line. -/
theorem isProfile_id : IsProfile 0 id where
  contDiff_fst := contDiff_const
  contDiff_snd := contDiff_id
  fst_zero := rfl
  snd_zero := rfl
  deriv_fst := by simp
  deriv_snd := by simp
  ne_zero _ ht := Or.inr ht.ne'
  tendsto := by simpa using Filter.tendsto_abs_atTop_atTop

variable {p₀ : Manifold.OrientedFrameBundle (Manifold.Orientation.euclidean 3)}
  (𝔰 : Manifold.SpinStructureB (Manifold.Orientation.euclidean 3) p₀)

/-- The flat brane with the open half-space, oriented by `p`, added to its chain. -/
def closedBrane (p : Manifold.Orientation (𝓡∂ 4) Part) : Brane complexStructure real 𝔰 :=
  { brane isProfile_id one_pos 𝔰 with
    chain :=
      have h := (isFourChain isProfile_id one_pos).sumElim boundary_part p contMDiff_partMap
        isProperMap_partMap partMap_notMem
      ⟨h.isAlmostComplexStructure, h.exists_isLagrangianEmbedding, h.contMDiff_field,
        h.field_ne_zero, Chain ⊕ Part, SkeinsOnBranes.Flat.chainOrientation.sum p,
        Sum.elim (chainMap 0 id) partMap, h.contMDiff, h.isProperMap, Sum.inl ∘ boundaryParam,
        h.isBoundary, h.apply_edge, h.mem_range, h.exists_ray⟩ }

/-- The orientation of the open half-space as a part of `ℝ⁴`. -/
def partOrientation : Manifold.Orientation (𝓡∂ 4) Part :=
  (Manifold.Orientation.ofModel (𝓡∂ 4) ((Manifold.Orientation.euclidean 4).toFun 0)).restrictOpens
    Part

/-- The map `z ↦ (exp (Re z₀), Re z₁, Im z₁, Re z₂)`, which is inverse to the map of the open
half-space. -/
def readOff (z : Fin 3 → ℂ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![Real.exp (z 0).re, (z 1).re, (z 1).im, (z 2).re]

/-- A point of the open half-space can be read off from its image. -/
theorem readOff_partMap (v : Part) : readOff (partMap v) = v.1.val := by
  ext k
  fin_cases k <;> simp [readOff, partMap, Real.exp_log (show 0 < v.1.val 0 from v.2)]

/-- The inverse map is smooth on all of `ℂ³`. -/
theorem contDiff_readOff : ContDiff ℝ ∞ readOff := by
  refine (PiLp.contDiff_toLp).comp (contDiff_pi.2 fun k => ?_)
  have hp : ∀ k : Fin 3, ContDiff ℝ ∞ fun z : Fin 3 → ℂ => z k := fun k => contDiff_apply ℝ ℂ k
  fin_cases k
  · exact (Complex.reCLM.contDiff.comp (hp 0)).exp
  · exact Complex.reCLM.contDiff.comp (hp 1)
  · exact Complex.imCLM.contDiff.comp (hp 1)
  · exact Complex.reCLM.contDiff.comp (hp 2)

/-- On the open half-space the chain, read off in `ℝ⁴`, is a local isomorphism of the orientation
`p`. -/
theorem preservesAt_readOff {p : Manifold.Orientation (𝓡∂ 4) Part}
    {o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))} (q : Part)
    (h : p.toFun q = o.toFun q.1.val) :
    (SkeinsOnBranes.Flat.chainOrientation.sum p).PreservesAt o
      (readOff ∘ Sum.elim (chainMap 0 id) partMap) (Sum.inr q : Chain ⊕ Part) := by
  have hs : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (readOff ∘ Sum.elim (chainMap 0 id) partMap) :=
    contDiff_readOff.contMDiff.comp ((contMDiff_chainMap isProfile_id).sumElim contMDiff_partMap)
  have h1 := mfderiv_comp q (hs.mdifferentiable (by simp) (Sum.inr q))
    (ContMDiff.inr.mdifferentiable (n := ∞) (by simp) q)
  rw [mfderiv_sumInr (q' := q)] at h1
  have h2 : (readOff ∘ Sum.elim (chainMap 0 id) partMap) ∘ Sum.inr = fun v : Part => v.1.val :=
    funext readOff_partMap
  have h3 : mfderiv (𝓡∂ 4) (𝓡 4) (fun v : Part => v.1.val) q =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) := by
    have h4 := ((𝓡∂ 4).hasMFDerivAt (x := q.1)).comp q
      ((contMDiff_subtype_val (I := 𝓡∂ 4) (n := ∞) (U := Part)).mdifferentiable (by simp)
        q).hasMFDerivAt
    refine h4.mfderiv.trans ?_
    rw [Manifold.mfderiv_opens_subtype_val]
    rfl
  rw [h2, h3] at h1
  refine ⟨LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 4)), fun v => DFunLike.congr_fun h1 v, ?_⟩
  have h5 : ∀ x y : EuclideanSpace ℝ (Fin 4), x = y → (o.toFun x : _root_.Orientation ℝ
      (EuclideanSpace ℝ (Fin 4)) (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4))))) =
        o.toFun y := by
    rintro x _ rfl
    rfl
  refine (Manifold.Orientation.reindex_finCongr_self _ _).trans
    ((Manifold.Orientation.map_refl_apply (V := EuclideanSpace ℝ (Fin 4)) (p.toFun q)).trans
      (h.trans (h5 _ _ (readOff_partMap q).symm)))

/-- Linear isomorphisms whose determinants have the same sign move an orientation alike. -/
private theorem map_eq_map_of_det {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {D D' : V →L[ℝ] V} (h : 0 < D.det * D'.det) (A B : V ≃ₗ[ℝ] V)
    (hA : ∀ v, A v = D v) (hB : ∀ v, B v = D' v)
    (x : _root_.Orientation ℝ V (Fin (Module.finrank ℝ V))) :
    _root_.Orientation.map (Fin (Module.finrank ℝ V)) A x =
      _root_.Orientation.map (Fin (Module.finrank ℝ V)) B x := by
  have hA' : (A : V →ₗ[ℝ] V) = (D : V →ₗ[ℝ] V) := LinearMap.ext hA
  have hB' : (B : V →ₗ[ℝ] V) = (D' : V →ₗ[ℝ] V) := LinearMap.ext hB
  have h' : 0 < LinearMap.det (A : V →ₗ[ℝ] V) * LinearMap.det (B : V →ₗ[ℝ] V) := by
    rw [hA', hB']
    exact h
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h' with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ((_root_.Orientation.map_eq_iff_det_pos x A (Fintype.card_fin _)).2 ha).trans
      ((_root_.Orientation.map_eq_iff_det_pos x B (Fintype.card_fin _)).2 hb).symm
  · exact ((_root_.Orientation.map_eq_neg_iff_det_neg x A (Fintype.card_fin _)).2 ha).trans
      ((_root_.Orientation.map_eq_neg_iff_det_neg x B (Fintype.card_fin _)).2 hb).symm

/-- A jointly `C¹` family of maps to `ℝ⁴` whose differentials at a fixed point `x` are all bijective
preserves orientation at `x` for every value of the parameter as soon as it does so for one
value. -/
private theorem preservesAt_of_family {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) 1 M]
    {o : Manifold.Orientation (𝓡∂ 4) M} {f : ℝ → M → EuclideanSpace ℝ (Fin 4)} {x : M}
    (hf : ∀ t, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡 4) 1 (Function.uncurry f) (t, x))
    (hbij : ∀ t, Function.Bijective (mfderiv (𝓡∂ 4) (𝓡 4) (f t) x)) {t₀ : ℝ}
    (h₀ : o.PreservesAt (Manifold.Orientation.euclidean 4) (f t₀) x) (t : ℝ) :
    o.PreservesAt (Manifold.Orientation.euclidean 4) (f t) x := by
  let D : ℝ → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fun s => mfderiv (𝓡∂ 4) (𝓡 4) (f s) x
  have hD : Continuous D := continuous_iff_continuousAt.2 fun s => by
    have hc : ContinuousAt (inTangentCoordinates (𝓡∂ 4) (𝓡 4) (fun _ : ℝ => x) (fun r => f r x)
        (fun r => mfderiv (𝓡∂ 4) (𝓡 4) (f r) x) s) s :=
      (ContMDiffAt.mfderiv (m := 0) f (fun _ : ℝ => x) (hf s) contMDiffAt_const
        le_rfl).continuousAt
    refine hc.congr (Filter.Eventually.of_forall fun r => ?_)
    have key := inTangentCoordinates_eq (I := 𝓡∂ 4) (I' := 𝓡 4) (fun _ : ℝ => x)
      (fun r => f r x) (fun r => mfderiv (𝓡∂ 4) (𝓡 4) (f r) x) (x₀ := s) (x := r)
      (mem_chart_source _ x) (mem_univ _)
    refine key.trans (ContinuousLinearMap.ext fun v => ?_)
    have h1 : tangentCoordChange (𝓡∂ 4) x x x v = v :=
      tangentCoordChange_self (mem_extChartAt_source x)
    have h2 : ∀ u, tangentCoordChange (𝓡 4) (f r x) (f s x) (f r x) u = u := fun u =>
      tangentCoordChange_self (I := 𝓡 4) (x := f r x) (z := f r x) (v := u)
        (mem_extChartAt_source (f r x))
    exact (h2 _).trans (congrArg (mfderiv (𝓡∂ 4) (𝓡 4) (f r) x) h1)
  have hdet : Continuous fun s => (D s).det := ContinuousLinearMap.continuous_det.comp hD
  let B : ℝ → EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := fun s =>
    LinearEquiv.ofBijective (D s : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      (hbij s)
  have hne : ∀ s, (D s).det ≠ 0 := fun s => by
    have h := (B s).isUnit_det'.ne_zero
    exact h
  have hpos : 0 < (D t).det * (D t₀).det := by
    by_contra h
    rcases mul_nonpos_iff.1 (not_lt.1 h) with h | h
    · obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hdet ⟨t₀, h.2⟩ ⟨t, h.1⟩
      exact hne s hs
    · obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hdet ⟨t, h.1⟩ ⟨t₀, h.2⟩
      exact hne s hs
  obtain ⟨A, hA, ho⟩ := h₀
  have key := map_eq_map_of_det (V := EuclideanSpace ℝ (Fin 4)) hpos (B t) A (fun _ => rfl) hA
    (o.toFun x)
  refine ⟨B t, fun _ => rfl, Eq.trans ?_ ho⟩
  exact congrArg _ key

/-- In a smooth family of diffeomorphisms that moves the chain smoothly the orientation of the part
without boundary does not jump. -/
theorem false_of_reverses {φ : ℝ → (Chain ⊕ Part) ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ (Chain ⊕ Part)}
    {p : ℝ → Manifold.Orientation (𝓡∂ 4) Part} (hp : p 0 = partOrientation)
    (hp' : p 1 = -partOrientation)
    (hφo : ∀ s, (SkeinsOnBranes.Flat.chainOrientation.sum (p 0)).Preserves
      (SkeinsOnBranes.Flat.chainOrientation.sum (p s)) (φ s))
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) 𝓘(ℝ, Fin 3 → ℂ) ∞ fun q : ℝ × (Chain ⊕ Part) =>
      Sum.elim (chainMap 0 id) partMap (φ q.1 q.2)) : False := by
  set C := Sum.elim (chainMap 0 id) partMap
  have hC : ContMDiff (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) ∞ C :=
    (contMDiff_chainMap isProfile_id).sumElim contMDiff_partMap
  have hR : ContMDiff (𝓡∂ 4) (𝓡 4) ∞ (readOff ∘ C) := contDiff_readOff.contMDiff.comp hC
  let q₀ : Part := ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp [Part]⟩
  let w := (φ 0).symm (Sum.inr q₀)
  have hC0 : ∀ v : Chain, (C (Sum.inl v) 0).im = 0 := by
    rintro (v | v) <;> simp [C, chainMap, halfMap]
  have hC1 : ∀ v : Part, (C (Sum.inr v) 0).im = 1 := fun v => by simp [C, partMap]
  -- the point stays in the part without boundary
  have hw : ∀ s, ∃ q, φ s w = Sum.inr q := by
    have hc : Continuous fun s => (C (φ s w) 0).im :=
      Complex.continuous_im.comp ((continuous_apply 0).comp
        (hφ.continuous.comp (continuous_id.prodMk continuous_const)))
    intro s
    rcases hs : φ s w with v | v
    · exfalso
      obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := 1 / 2) hc
        ⟨s, by simp only [hs, hC0]; norm_num⟩ ⟨0, by simp [w, hC1]; norm_num⟩
      rcases h : φ t w with v | v
      · simp only [h, hC0] at ht
        norm_num at ht
      · simp only [h, hC1] at ht
        norm_num at ht
    · exact ⟨v, rfl⟩
  have hbij : ∀ {o : Manifold.Orientation (𝓡∂ 4) (Chain ⊕ Part)}
      {o' : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
      {f : Chain ⊕ Part → EuclideanSpace ℝ (Fin 4)} {x : Chain ⊕ Part}, o.PreservesAt o' f x →
        Function.Bijective (mfderiv (𝓡∂ 4) (𝓡 4) f x) := by
    rintro o o' f x ⟨A, hA, -⟩
    exact (funext hA : (A : _ → _) = _) ▸ A.bijective
  have hcomp : ∀ s (o : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
      (∀ q : Part, (p s).toFun q = o.toFun q.1.val) →
      (SkeinsOnBranes.Flat.chainOrientation.sum (p 0)).PreservesAt o ((readOff ∘ C) ∘ φ s) w :=
    fun s o ho => by
      obtain ⟨q, hq⟩ := hw s
      refine Manifold.Orientation.PreservesAt.comp (hq ▸ preservesAt_readOff q (ho q)) (hφo s w)
        (hR.mdifferentiable (by simp) _) ((φ s).contMDiff.mdifferentiable (by simp) _)
  have h0 := hcomp 0 (Manifold.Orientation.euclidean 4) fun q => by rw [hp]; rfl
  have h1 := hcomp 1 (-Manifold.Orientation.euclidean 4) fun q => by rw [hp']; rfl
  refine Manifold.Orientation.PreservesAt.not_neg
    (preservesAt_of_family (f := fun s => (readOff ∘ C) ∘ φ s) (t₀ := 0)
      (fun t => ?_) (fun t => ?_) h0 1) h1
  · exact ((contDiff_readOff.contMDiff.comp hφ).of_le (by simp)).contMDiffAt
  · obtain ⟨q, hq⟩ := hw t
    rw [mfderiv_comp w (hR.mdifferentiable (by simp) _)
      ((φ t).contMDiff.mdifferentiable (by simp) _)]
    have h2 : Function.Bijective (mfderiv (𝓡∂ 4) (𝓡 4) (readOff ∘ C) (φ t w)) :=
      hbij (hq ▸ preservesAt_readOff q (p := partOrientation)
        (o := Manifold.Orientation.euclidean 4) rfl)
    exact h2.comp (((φ t).isLocalDiffeomorph w).mfderivToContinuousLinearEquiv (by simp)).bijective

end SkeinCount.Flat
