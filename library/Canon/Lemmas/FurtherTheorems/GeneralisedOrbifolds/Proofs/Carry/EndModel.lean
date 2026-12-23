/-
A graph read in another chart near one of its ends.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.DiagramTransport
import Canon.Homfly.GraphBasis.Proofs.Spanning.EndReading

/-!
# One chart in another near an end

Near a common marked point the chart of a graph is, in another chart, the product of a map of the
plane and an increasing height.  The height is changed near the face so that it is smooth up to the
face, and this changes no figure.  Both faces of the cube are treated alike.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.EndModel`: the changed product.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_endModel`.
-/

open BordismB CategoryTheory DGGPR DGGPR.Gluing Filter Function Manifold Metric MonoidalCategory
  RibbonGraphB Set
open CGP (nearLevel mem_nearLevel_iff isOpen_nearLevel convex_nearLevel)
open CGP.GluingExists (area)
open RibbonGraphB.Diagram (depth)
open SkeinStructure.GraphBasis (CarriesEnd exists_height_extension fderiv_planeLine)
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- **A height continued up to a face** of the cube. -/
private theorem exists_faceHeight {top : Bool} {κ : ℝ → ℝ} {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    (hκ : ContDiffOn ℝ ∞ κ (nearLevel top s)) (hκd : ∀ z ∈ nearLevel top s, 0 < deriv κ z)
    (hκ1 : ∀ z ∈ nearLevel top s, 0 < outward top * (level top - κ z))
    (hsup : ∀ e > 0, ∃ z ∈ nearLevel top s, outward top * (level top - κ z) < e) {m : ℝ}
    (hm : m ∈ Ioo 0 s) :
    ∃ k : ℝ → ℝ, ContDiffOn ℝ ∞ k {z | outward top * (level top - z) < s} ∧
      (∀ z, outward top * (level top - z) < s → 0 < deriv k z) ∧ k (level top) = level top ∧
      (∀ z, m ≤ outward top * (level top - z) → k z = κ z) ∧
      (∀ z ∈ nearLevel top s, ∃ z' ∈ nearLevel top s, k z = κ z') ∧
      ∀ z ∈ nearLevel top s, ∃ z' ∈ nearLevel top s, κ z = k z' := by
  cases top
  · have hI : nearLevel false s = Ioo 0 s := by
      ext z
      simp only [mem_nearLevel_iff, Bool.false_eq_true, if_false, mem_Ioo]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h.2.trans_le hs.2, h.2⟩⟩
    simp only [hI, outward, level, Bool.false_eq_true, if_false, neg_mul, one_mul, zero_sub,
      neg_neg] at *
    have hI' : ∀ z ∈ Ioo (1 - s) 1, 1 - z ∈ Ioo 0 s := fun z hz =>
      ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hI'' : ∀ z ∈ Ioo 0 s, 1 - z ∈ Ioo (1 - s) 1 := fun z hz =>
      ⟨by linarith [hz.2], by linarith [hz.1]⟩
    have hd : ∀ f : ℝ → ℝ, ∀ z, deriv (fun z => 1 - f (1 - z)) z = deriv f (1 - z) := fun f z => by
      rw [deriv_const_sub, deriv_comp_const_sub, neg_neg]
    obtain ⟨k, hk, hkd, hk1, hkm, hk', hk''⟩ := exists_height_extension
      (κ := fun z => 1 - κ (1 - z)) (r := 1 - s) (m := 1 - m) (by linarith [hs.2])
      (by linarith [hs.1])
      (contDiffOn_const.sub (hκ.comp (by fun_prop) fun z hz => hI' z hz))
      (fun z hz => by rw [hd]; exact hκd _ (hI' z hz)) (fun z hz => by linarith [hκ1 _ (hI' z hz)])
      (fun w hw => by
        obtain ⟨z, hz, h⟩ := hsup (1 - w) (sub_pos.2 hw)
        exact ⟨1 - z, hI'' z hz, by rw [sub_sub_cancel]; linarith⟩)
      ⟨by linarith [hm.2], by linarith [hm.1]⟩
    refine ⟨fun z => 1 - k (1 - z), contDiffOn_const.sub (hk.comp (by fun_prop) fun z hz => ?_),
      fun z hz => ?_, by simp only [sub_zero, hk1, sub_self], fun z hz => ?_, fun z hz => ?_,
      fun z hz => ?_⟩
    · show 1 - s < 1 - z
      linarith [show z < s from hz]
    · rw [hd]
      exact hkd _ (by linarith)
    · simp only [hkm (1 - z) (by linarith), sub_sub_cancel]
    · obtain ⟨z', hz', e⟩ := hk' _ (hI'' z hz)
      exact ⟨1 - z', hI' z' hz', by simp only [e, sub_sub_cancel]⟩
    · obtain ⟨z', hz', e⟩ := hk'' _ (hI'' z hz)
      refine ⟨1 - z', hI' z' hz', ?_⟩
      simp only [sub_sub_cancel] at e ⊢
      rw [← e, sub_sub_cancel]
  · have hI : nearLevel true s = Ioo (1 - s) 1 := by
      ext z
      simp only [mem_nearLevel_iff, if_true, mem_Ioo]
      exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨by linarith [hs.2, h.1], h.2, h.1⟩⟩
    simp only [hI, outward, level, if_true, one_mul] at *
    obtain ⟨k, hk, hkd, hk1, hkm, hk', hk''⟩ := exists_height_extension (r := 1 - s) (m := 1 - m)
      (by linarith [hs.2]) (by linarith [hs.1]) hκ hκd (fun z hz => by linarith [hκ1 z hz])
      (fun w hw => by
        obtain ⟨z, hz, h⟩ := hsup (1 - w) (sub_pos.2 hw)
        exact ⟨z, hz, by linarith⟩) ⟨by linarith [hm.2], by linarith [hm.1]⟩
    exact ⟨k, hk.mono fun z hz => show 1 - s < z by linarith [show 1 - z < s from hz],
      fun z hz => hkd z (by linarith), hk1, fun z hz => hkm z (by linarith), hk', hk''⟩

variable {C : Type u} {F : ClosedOrientedManifold 2} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] {c : EuclideanHalfSpace 1 × F.carrier → X}
  {N V O : Set (ℝ × ℝ × ℝ)} {φ χ : ℝ × ℝ × ℝ → X} {L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {top : Bool}
  {a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] in
/-- The collar parameter of a germ decreases towards the face. -/
theorem height_lt_height (G : FaceGerm c N φ top a p) {z z' : ℝ}
    (hz : z ∈ nearLevel top G.width) (hz' : z' ∈ nearLevel top G.width)
    (h : outward top * (level top - z) < outward top * (level top - z')) :
    G.height z < G.height z' := by
  have hm : StrictMonoOn (fun z => -outward top * G.height z) (nearLevel top G.width) := by
    refine strictMonoOn_of_deriv_pos (convex_nearLevel top _)
      (continuousOn_const.mul G.contDiffOn_height.continuousOn) fun z hz => ?_
    rw [deriv_const_mul_field, neg_mul]
    exact G.height_deriv z (interior_subset hz)
  cases top
  · have := hm hz hz' (by simpa [outward, level] using h)
    simpa [outward] using this
  · have := hm hz' hz (by simpa [outward, level] using h)
    simpa [outward] using this

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] in
/-- The collar parameter of a germ is small near the face. -/
theorem exists_height_lt (G : FaceGerm c N φ top a p) {s e : ℝ} (hs : 0 < s) (he : 0 < e) :
    ∃ z ∈ nearLevel top s, z ∈ nearLevel top G.width ∧ G.height z < e := by
  obtain ⟨z₁, hz₁, h1⟩ := G.height_small e he
  have hd₁ : outward top * (level top - z₁) ∈ Ioo (0 : ℝ) 1 := by
    cases top <;> simp [outward, level] <;> exact ⟨by linarith [hz₁.1.1, hz₁.1.2],
      by linarith [hz₁.1.1, hz₁.1.2]⟩
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hs hd₁.1)
  obtain ⟨z, rfl⟩ : ∃ z, outward top * (level top - z) = r :=
    ⟨level top - outward top * r, by cases top <;> simp [outward]⟩
  have hz : z ∈ Ioo (0 : ℝ) 1 := by
    have := hr'.trans_le (min_le_right _ _) |>.trans hd₁.2
    cases top <;> simp [outward, level] at this hr <;> exact ⟨by linarith, by linarith⟩
  have hzw : z ∈ nearLevel top G.width := ⟨hz, (hr'.trans_le (min_le_right _ _)).trans hz₁.2⟩
  exact ⟨z, ⟨hz, hr'.trans_le (min_le_left _ _)⟩, hzw,
    (height_lt_height G hzw hz₁ (hr'.trans_le (min_le_right _ _))).trans h1⟩

omit [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] in
/-- **The product near an end.** Over a common marked point the map that reads one chart in
another is the product of a map of the plane and an increasing height. -/
theorem exists_endProduct (GT : FaceGerm c N φ top a p) (GM : FaceGerm c V χ top b p)
    (hinj : Injective c) (hχi : InjOn χ V) (hO : O = N ∩ openCube ∩ φ ⁻¹' (χ '' V))
    (hOo : IsOpen O) (hL : ContDiffOn ℝ ∞ L O)
    (hLs : ∀ x ∈ O, L x ∈ V ∧ χ (L x) = φ x ∧
      0 < det3 (fderiv ℝ L x (1, 0, 0)) (fderiv ℝ L x (0, 1, 0)) (fderiv ℝ L x (0, 0, 1)))
    {η : ℝ} (hη : 0 < η) :
    ∃ (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ × ℝ) (s : ℝ) (κ : ℝ → ℝ), IsOpen D ∧ a.1 ∈ D ∧
      D ⊆ GT.dom ∧ s ∈ Ioc (0 : ℝ) 1 ∧ s ≤ η ∧ nearLevel top s ⊆ nearLevel top GT.width ∧
      ContDiffOn ℝ ∞ f D ∧ f a.1 = b.1 ∧ fderiv ℝ f a.1 a.2.1 = b.2.1 ∧
      0 < area (fderiv ℝ f a.1 (1, 0)) (fderiv ℝ f a.1 (0, 1)) ∧
      (∀ q ∈ D, f q ∈ GM.dom ∧ GM.map (f q) = GT.map q) ∧
      ContDiffOn ℝ ∞ κ (nearLevel top s) ∧ (∀ z ∈ nearLevel top s, 0 < deriv κ z) ∧
      (∀ z ∈ nearLevel top s, κ z ∈ nearLevel top GM.width ∧ GM.height (κ z) = GT.height z) ∧
      ∀ q ∈ D, ∀ z ∈ nearLevel top s, (q.1, q.2, z) ∈ O ∧
        L (q.1, q.2, z) = ((f q).1, (f q).2, κ z) := by
  obtain ⟨z₁, hz₁, -⟩ := GM.height_small 1 one_pos
  obtain ⟨z₀, hz₀, hz₀'⟩ := GT.height_small _ (GM.height_pos z₁ hz₁)
  have hd₀ : outward top * (level top - z₀) ∈ Ioo (0 : ℝ) 1 := by
    cases top <;> simp [outward, level] <;> exact ⟨by linarith [hz₀.1.1, hz₀.1.2],
      by linarith [hz₀.1.1, hz₀.1.2]⟩
  set s := min η (outward top * (level top - z₀))
  have hs : s ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hη hd₀.1, (min_le_right _ _).trans hd₀.2.le⟩
  have hlt : ∀ z ∈ nearLevel top s,
      outward top * (level top - z) < outward top * (level top - z₀) := fun z hz =>
    lt_of_lt_of_le hz.2 (min_le_right _ _)
  have hI : nearLevel top s ⊆ nearLevel top GT.width := fun z hz =>
    ⟨hz.1, (hlt z hz).trans hz₀.2⟩
  have hκ : ∀ z ∈ nearLevel top s, ∃ w ∈ nearLevel top GM.width, GM.height w = GT.height z :=
    fun z hz => GM.exists_height_eq hz₁ (GT.height_pos z (hI hz))
      ((height_lt_height GT (hI hz) hz₀ (hlt z hz)).trans hz₀').le
  choose! κ hκm hκe using hκ
  have hkey : ∀ q ∈ GT.dom, ∀ z ∈ nearLevel top s, ∀ q' ∈ GM.dom, GM.map q' = GT.map q →
      ((q.1, q.2, z) : ℝ × ℝ × ℝ) ∈ O ∧ L (q.1, q.2, z) = (q'.1, q'.2, κ z) := by
    intro q hq z hz q' hq' e
    obtain ⟨hTm, hTe⟩ := GT.product q hq z (hI hz)
    obtain ⟨hGm, hGe⟩ := GM.product q' hq' (κ z) (hκm z hz)
    have he : χ (q'.1, q'.2, κ z) = φ (q.1, q.2, z) := by rw [hGe, hTe, hκe z hz, e]
    have hmem : ((q.1, q.2, z) : ℝ × ℝ × ℝ) ∈ O :=
      hO ▸ ⟨⟨hTm, GT.dom_subset hq, hz.1⟩, _, hGm, he⟩
    exact ⟨hmem, hχi (hLs _ hmem).1 hGm ((hLs _ hmem).2.1.trans he.symm)⟩
  -- the map of the plane is read at one height
  obtain ⟨zs, hzs, -⟩ := exists_height_lt GT hs.1 one_pos
  set f : ℝ × ℝ → ℝ × ℝ := fun q => ((L (q.1, q.2, zs)).1, (L (q.1, q.2, zs)).2.1)
  have hline : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((q.1, q.2, zs) : ℝ × ℝ × ℝ) := by fun_prop
  set P : Set (ℝ × ℝ × ℝ) := {x | (x.1, x.2.1) ∈ GM.dom ∧ x.2.2 ∈ nearLevel top GM.width}
  have hP : IsOpen P := (GM.isOpen_dom.preimage (by fun_prop)).inter
    ((isOpen_nearLevel top GM.width).preimage (by fun_prop))
  set D : Set (ℝ × ℝ) :=
    GT.dom ∩ (fun q : ℝ × ℝ => ((q.1, q.2, zs) : ℝ × ℝ × ℝ)) ⁻¹' (O ∩ L ⁻¹' P)
  have hD : IsOpen D :=
    GT.isOpen_dom.inter ((hL.continuousOn.isOpen_inter_preimage hOo hP).preimage hline.continuous)
  have ha0 : ((a.1.1, a.1.2, zs) : ℝ × ℝ × ℝ) ∈ O ∧
      L (a.1.1, a.1.2, zs) = (b.1.1, b.1.2, κ zs) :=
    hkey a.1 GT.mem_dom zs hzs b.1 GM.mem_dom (GM.map_eq.trans GT.map_eq.symm)
  have haD : a.1 ∈ D := by
    refine ⟨GT.mem_dom, ha0.1, ?_⟩
    show L _ ∈ P
    rw [ha0.2]
    exact ⟨GM.mem_dom, hκm zs hzs⟩
  have hfmem : ∀ q ∈ D, f q ∈ GM.dom := fun q hq => hq.2.2.1
  have hfmap : ∀ q ∈ D, GM.map (f q) = GT.map q := fun q hq => by
    have e1 := (GM.product (f q) (hfmem q hq) _ hq.2.2.2).2
    have e2 := (GT.product q hq.1 zs (hI hzs)).2
    have e3 := (hLs _ hq.2.1).2.1
    rw [show ((f q).1, (f q).2, (L (q.1, q.2, zs)).2.2) = L (q.1, q.2, zs) from rfl] at e1
    exact (Prod.mk.inj (hinj (e1.symm.trans (e3.trans e2)))).2
  have hlift : ∀ q ∈ D, ∀ z ∈ nearLevel top s, ((q.1, q.2, z) : ℝ × ℝ × ℝ) ∈ O ∧
      L (q.1, q.2, z) = ((f q).1, (f q).2, κ z) := fun q hq z hz =>
    hkey q hq.1 z hz (f q) (hfmem q hq) (hfmap q hq)
  have hfs : ContDiffOn ℝ ∞ f D :=
    (show ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) by fun_prop).comp_contDiffOn
      (hL.comp hline.contDiffOn fun q hq => hq.2.1)
  have hfd : DifferentiableAt ℝ f a.1 :=
    (hfs.contDiffAt (hD.mem_nhds haD)).differentiableAt (by simp)
  have hκs : ContDiffOn ℝ ∞ κ (nearLevel top s) := by
    refine ((show ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => x.2.2 by fun_prop).comp_contDiffOn
      (hL.comp (show ContDiff ℝ ∞ fun z : ℝ => ((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ) by
        fun_prop).contDiffOn fun z hz => (hlift a.1 haD z hz).1)).congr fun z hz => ?_
    exact (congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) (hlift a.1 haD z hz).2).symm
  have hκdiff : ∀ z ∈ nearLevel top s, DifferentiableAt ℝ κ z := fun z hz =>
    (hκs.contDiffAt ((isOpen_nearLevel top s).mem_nhds hz)).differentiableAt (by simp)
  have hκd : ∀ z ∈ nearLevel top s, 0 < deriv κ z := fun z hz => by
    have hdiff : DifferentiableAt ℝ GM.height (κ z) := (GM.contDiffOn_height.contDiffAt
      ((isOpen_nearLevel _ _).mem_nhds (hκm z hz))).differentiableAt (by simp)
    have hd : HasDerivAt GT.height (deriv GM.height (κ z) * deriv κ z) z :=
      (hdiff.hasDerivAt.comp z (hκdiff z hz).hasDerivAt).congr_of_eventuallyEq
        (by filter_upwards [(isOpen_nearLevel top s).mem_nhds hz] with y hy using (hκe y hy).symm)
    have h1 := GT.height_deriv z (hI hz)
    have h2 := GM.height_deriv (κ z) (hκm z hz)
    rw [hd.deriv, ← mul_assoc, ← neg_mul] at h1
    exact (pos_iff_pos_of_mul_pos h1).1 h2
  have hfa : f a.1 = b.1 := by
    show ((L (a.1.1, a.1.2, zs)).1, (L (a.1.1, a.1.2, zs)).2.1) = b.1
    rw [ha0.2]
  refine ⟨D, f, s, κ, hD, haD, inter_subset_left, hs, min_le_left _ _, hI, hfs, hfa, ?_, ?_,
    fun q hq => ⟨hfmem q hq, hfmap q hq⟩, hκs, hκd, fun z hz => ⟨hκm z hz, hκe z hz⟩, hlift⟩
  · refine GM.bijective_map.injective ?_
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) GM.map (f a.1) := by
      rw [hfa]
      exact (GM.contMDiffOn_map.contMDiffAt
        (GM.isOpen_dom.mem_nhds GM.mem_dom)).mdifferentiableAt (by simp)
    have hev : GT.map =ᶠ[𝓝 a.1] GM.map ∘ f := by
      filter_upwards [hD.mem_nhds haD] with q hq using (hfmap q hq).symm
    refine Eq.trans ?_ GM.mfderiv_map.symm
    have h1 := GT.mfderiv_map
    rw [hev.mfderiv_eq, mfderiv_comp a.1 hg hfd.mdifferentiableAt, mfderiv_eq_fderiv, hfa] at h1
    exact h1
  · have hev : L =ᶠ[𝓝 ((a.1.1, a.1.2, zs) : ℝ × ℝ × ℝ)]
        fun y => ((f (y.1, y.2.1)).1, (f (y.1, y.2.1)).2, κ y.2.2) := by
      filter_upwards [((show Continuous fun y : ℝ × ℝ × ℝ => (y.1, y.2.1) by fun_prop).continuousAt
        ).eventually_mem (hD.mem_nhds haD),
        ((show Continuous fun y : ℝ × ℝ × ℝ => y.2.2 by fun_prop).continuousAt).eventually_mem
          ((isOpen_nearLevel top s).mem_nhds hzs)] with y h1 h2
      exact (hlift _ h1 _ h2).2
    have h3 := (fderiv_planeLine (x := (a.1.1, a.1.2, zs)) hfd (hκdiff zs hzs) hev).2.2
    have h4 := (hLs _ (hlift a.1 haD zs hzs).1).2.2
    rw [h3] at h4
    exact pos_of_mul_pos_left h4 (hκd zs hzs).le

/-- **A model near an end.** On a box round the point `a` of the face `top` a map that carries this
end to `b`.  It is the map `L` away from the face, and after `χ` it pushes the points of `P` over
`a` to where `φ` does. -/
structure EndModel (P : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C))
    (φ χ : ℝ × ℝ × ℝ → X) (O : Set (ℝ × ℝ × ℝ)) (L : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (top : Bool)
    (a b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool) (η : ℝ) where
  /-- The radius of the box. -/
  radius : ℝ
  /-- The depth of the box. -/
  width : ℝ
  /-- The depth from which on the map is `L`. -/
  inner : ℝ
  /-- The map. -/
  map : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  /-- The height over `a`. -/
  height : ℝ → ℝ
  radius_mem : radius ∈ Ioc 0 η
  width_le : width ≤ η
  inner_mem : inner ∈ Ioo 0 width
  contDiffOn_map : ContDiffOn ℝ ∞ map {x | (x.1, x.2.1) ∈ ball a.1 radius ∧ depth top x < width}
  carriesEnd : CarriesEnd map top a b
  map_line : ∀ z, map (a.1.1, a.1.2, z) = (b.1.1, b.1.2, height z)
  injOn_height : InjOn height {z | outward top * (level top - z) < width}
  det_pos : ∀ z, outward top * (level top - z) < width →
    0 < det3 (fderiv ℝ map (a.1.1, a.1.2, z) (1, 0, 0)) (fderiv ℝ map (a.1.1, a.1.2, z) (0, 1, 0))
      (fderiv ℝ map (a.1.1, a.1.2, z) (0, 0, 1))
  eq_lift : ∀ x : ℝ × ℝ × ℝ, (x.1, x.2.1) ∈ ball a.1 radius → depth top x ∈ Ico inner width →
    x ∈ O ∧ map x = L x
  exists_lift : ∀ z ∈ nearLevel top width, ∃ z' ∈ nearLevel top width,
    (a.1.1, a.1.2, z') ∈ O ∧ L (a.1.1, a.1.2, z') = map (a.1.1, a.1.2, z)
  image_segment : ∀ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
    (∀ z ∈ nearLevel top width, Θ =ᶠ[𝓝 ((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ)] map) →
      pushPoint (χ ∘ Θ) '' {w ∈ P | ∃ z ∈ nearLevel top width, w.1 = (a.1.1, a.1.2, z)} =
        pushPoint φ '' {w ∈ P | ∃ z ∈ nearLevel top width, w.1 = (a.1.1, a.1.2, z)}

/-- A product end has a germ. -/
theorem exists_faceGerm (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c)
    (hinj : Injective c) (hN : IsOpen N) (hφ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ φ N)
    (hφd : ∀ z ∈ N, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ z)) (hφi : InjOn φ N)
    (h : IsProductEnd c N φ top a p) (ha : a.1 ∈ openSquare) :
    Nonempty (FaceGerm c N φ top a p) := by
  obtain ⟨-, -, g, k, U, δ, hU, haU, hδ, hk, hk01, hlim, hga, hgv, hpr₀⟩ := h
  obtain ⟨η, κ, -, -, hgs, hgb, -, hκ, hκ0, hκd, hκs, hpr⟩ := CGP.exists_height_of_product hU haU hδ
    hk hk01 hlim hpr₀ hc hinj hN hφ hφd hφi one_pos
  exact ⟨{
    dom := U ∩ openSquare
    map := g
    width := η
    height := κ
    isOpen_dom := hU.inter (isOpen_Ioo.prod isOpen_Ioo)
    mem_dom := ⟨haU, ha⟩
    dom_subset := inter_subset_right
    map_eq := hga
    mfderiv_map := hgv
    contMDiffOn_map := hgs.mono inter_subset_left
    bijective_map := hgb
    contDiffOn_height := hκ
    height_pos := hκ0
    height_deriv := hκd
    height_small := hκs
    product := fun q hq => hpr q hq.1 }⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {D : Diagram A B}

/-- **The model near an end exists.** -/
theorem exists_endModel (GT : FaceGerm c N φ top a p) (GM : FaceGerm c V χ top b p)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    (hφ : ∀ x ∈ N, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x)
    (hχ : ∀ x ∈ V, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ x) (hχi : InjOn χ V)
    {ε : ℝ} (hgood : IsGoodGerm D GT ε) (ha : a ∈ (if top then B else A).pts)
    (hap : a.2.2 = (p.colour, p.positive)) (hbp : b.2.2 = (p.colour, p.positive))
    (hO : O = N ∩ openCube ∩ φ ⁻¹' (χ '' V)) (hOo : IsOpen O) (hL : ContDiffOn ℝ ∞ L O)
    (hLs : ∀ x ∈ O, L x ∈ V ∧ χ (L x) = φ x ∧
      0 < det3 (fderiv ℝ L x (1, 0, 0)) (fderiv ℝ L x (0, 1, 0)) (fderiv ℝ L x (0, 0, 1)))
    {η : ℝ} (hη : 0 < η) : Nonempty (EndModel D.figure.1 φ χ O L top a b η) := by
  obtain ⟨Q, f, s, κ, hQ, haQ, hQd, hs, hsη, hI, hf, hfa, hfv, harea, hfm, hκ, hκd, hκm, hlift⟩ :=
    exists_endProduct GT GM hinj hχi hO hOo hL hLs hη
  obtain ⟨k, hk, hkd, hk1, hkm, hk', hk''⟩ := exists_faceHeight hs hκ hκd (fun z hz => by
      have := (hκm z hz).1.1
      cases top <;> simp [outward, level] <;> linarith [this.1, this.2])
    (fun e he => by
      obtain ⟨w, hw, hw', -⟩ := exists_height_lt GM he one_pos
      obtain ⟨z, hz, hz', hlt⟩ := exists_height_lt GT hs.1 (GM.height_pos w hw')
      refine ⟨z, hz, lt_of_not_ge fun hle => ?_⟩
      have := height_lt_height GM hw' (hκm z hz).1 (hw.2.trans_le hle)
      rw [(hκm z hz).2] at this
      exact (this.trans hlt).false)
    (m := s / 2) ⟨half_pos hs.1, half_lt_self hs.1⟩
  obtain ⟨ρ₀, hρ₀, hρQ₀⟩ := Metric.isOpen_iff.1 hQ a.1 haQ
  set ρ := min ρ₀ η
  have hρQ : ball a.1 ρ ⊆ Q := (ball_subset_ball (min_le_left _ _)).trans hρQ₀
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun y => ((f (y.1, y.2.1)).1, (f (y.1, y.2.1)).2, k y.2.2) with hΦ
  have hso : IsOpen {z : ℝ | outward top * (level top - z) < s} :=
    isOpen_lt (by fun_prop) continuous_const
  have hfd : DifferentiableAt ℝ f a.1 :=
    (hf.contDiffAt (hQ.mem_nhds haQ)).differentiableAt (by simp)
  have hkdiff : ∀ z, outward top * (level top - z) < s → DifferentiableAt ℝ k z := fun z hz =>
    (hk.contDiffAt (hso.mem_nhds hz)).differentiableAt (by simp)
  have hΦd := fun z hz => fderiv_planeLine (x := (a.1.1, a.1.2, z)) hfd (hkdiff z hz)
    (EventuallyEq.refl _ Φ)
  have hline : ∀ z, Φ (a.1.1, a.1.2, z) = (b.1.1, b.1.2, k z) := fun z => by simp only [hΦ, hfa]
  have hconv : Convex ℝ {z : ℝ | outward top * (level top - z) < s} := by
    have e : {z : ℝ | outward top * (level top - z) < s} = if top then Ioi (1 - s) else Iio s := by
      ext z
      cases top <;> simp [outward, level]
      constructor <;> intro h <;> linarith
    rw [e]
    split_ifs
    exacts [convex_Ioi _, convex_Iio _]
  have hlevel : outward top * (level top - level top) < s := by simpa using hs.1
  refine ⟨{
    radius := ρ
    width := s
    inner := s / 2
    map := Φ
    height := k
    radius_mem := ⟨lt_min hρ₀ hη, min_le_right _ _⟩
    width_le := hsη
    inner_mem := ⟨half_pos hs.1, half_lt_self hs.1⟩
    contDiffOn_map := ?_
    carriesEnd := ⟨hbp.trans hap.symm, by rw [hline, hk1], ?_⟩
    map_line := hline
    injOn_height := (strictMonoOn_of_deriv_pos hconv hk.continuousOn fun z hz => by
      have h := interior_subset hz
      exact hkd z h).injOn
    det_pos := fun z hz => by
      rw [(hΦd z hz).2.2]
      exact mul_pos harea (hkd z hz)
    eq_lift := fun x hx hd => ?_
    exists_lift := fun z hz => ?_
    image_segment := fun Θ hΘ => ?_ }⟩
  · have h1 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => f (y.1, y.2.1))
        {x | (x.1, x.2.1) ∈ ball a.1 ρ ∧ depth top x < s} :=
      hf.comp (by fun_prop) fun y hy => hρQ hy.1
    have h2 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => k y.2.2)
        {x | (x.1, x.2.1) ∈ ball a.1 ρ ∧ depth top x < s} :=
      hk.comp (by fun_prop) fun y hy => hy.2
    exact (contDiff_fst.comp_contDiffOn h1).prodMk ((contDiff_snd.comp_contDiffOn h1).prodMk h2)
  · filter_upwards [hso.mem_nhds hlevel] with z hz
    refine ⟨by rw [hline], by rw [hline], ?_⟩
    rw [(hΦd z hz).1]
    simp only [hfv]
  · have hz : x.2.2 ∈ nearLevel top s := by
      obtain ⟨h1, h2⟩ := hd
      simp only [depth] at h1 h2
      refine ⟨?_, h2⟩
      have := hs.1
      have := hs.2
      cases top <;> simp [outward, level] at h1 h2 <;> exact ⟨by linarith, by linarith⟩
    obtain ⟨h1, h2⟩ := hlift _ (hρQ hx) x.2.2 hz
    exact ⟨h1, (h2.trans (by simp only [hΦ, hkm _ hd.1])).symm⟩
  · obtain ⟨z', hz', e⟩ := hk' z hz
    obtain ⟨h1, h2⟩ := hlift _ haQ z' hz'
    exact ⟨z', hz', h1, by rw [h2, hline, hfa, e]⟩
  · -- the new map has a germ at the point
    have hkm' : ∀ z ∈ nearLevel top s, k z ∈ nearLevel top GM.width := fun z hz => by
      obtain ⟨z', hz', e⟩ := hk' z hz
      exact e ▸ (hκm z' hz').1
    let H : FaceGerm c univ (χ ∘ Φ) top a p :=
      { dom := Q
        map := GT.map
        width := s
        height := GM.height ∘ k
        isOpen_dom := hQ
        mem_dom := haQ
        dom_subset := hQd.trans GT.dom_subset
        map_eq := GT.map_eq
        mfderiv_map := GT.mfderiv_map
        contMDiffOn_map := GT.contMDiffOn_map.mono hQd
        bijective_map := GT.bijective_map
        contDiffOn_height := GM.contDiffOn_height.comp (hk.mono fun z hz => hz.2) hkm'
        height_pos := fun z hz => GM.height_pos _ (hkm' z hz)
        height_deriv := fun z hz => by
          have h2 : DifferentiableAt ℝ GM.height (k z) := (GM.contDiffOn_height.contDiffAt
            ((isOpen_nearLevel _ _).mem_nhds (hkm' z hz))).differentiableAt (by simp)
          rw [deriv_comp z h2 (hkdiff z hz.2), ← mul_assoc, ← neg_mul]
          exact mul_pos (GM.height_deriv _ (hkm' z hz)) (hkd z hz.2)
        height_small := fun e he => by
          obtain ⟨z, hz, -, hlt⟩ := exists_height_lt GT hs.1 he
          obtain ⟨z', hz', e'⟩ := hk'' z hz
          exact ⟨z', hz', by rwa [comp_apply, ← e', (hκm z hz).2]⟩
        product := fun q hq z hz => by
          refine ⟨trivial, ?_⟩
          show χ ((f q).1, (f q).2, k z) = _
          rw [(GM.product _ (hfm q hq).1 _ (hkm' z hz)).2, (hfm q hq).2]
          rfl }
    set Ψ := collarLine c top with hΨdef
    have hjc : ∀ u : ℝ, 0 ≤ u → ∀ y, id (c (halfLineMk u, y)) = Ψ (-outward top * u, y) :=
      fun u _ y => by simp only [id_eq, hΨdef, collarLine, DGGPR.outward_mul_self]
    have hΨd : ∀ u > (0 : ℝ), MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) Ψ
        (-outward top * u, p.pt) := fun u hu =>
      mdifferentiableAt_collarLine hc (by rw [DGGPR.outward_mul_self]; exact hu) _
    have hcol : a.2.2.1 = p.colour := by rw [hap]
    have hpos : a.2.2.2 = p.positive := by rw [hap]
    have hT : ∀ z ∈ nearLevel top s,
        pushPoint φ '' {w ∈ D.figure.1 | w.1 = (a.1.1, a.1.2, z)} =
          coreFigure Ψ p (-outward top * GT.height z) := fun z hz =>
      GT.image_eq_coreFigure (j := id) hjc hgood.2.1 hgood.2.2.1 ha hcol hpos (hI hz)
        (hΨd _ (GT.height_pos _ (hI hz))) (hφ _ (GT.product _ GT.mem_dom z (hI hz)).1)
    have hM : ∀ z ∈ nearLevel top s,
        pushPoint (χ ∘ Θ) '' {w ∈ D.figure.1 | w.1 = (a.1.1, a.1.2, z)} =
          coreFigure Ψ p (-outward top * GM.height (k z)) := fun z hz => by
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (χ ∘ Φ) (a.1.1, a.1.2, z) := by
        refine (hχ _ (GM.product _ (hfm _ haQ).1 _ (hkm' z hz)).1).comp
          ((a.1.1, a.1.2, z) : ℝ × ℝ × ℝ) (DifferentiableAt.mdifferentiableAt ?_)
        have h1 : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => f (y.1, y.2.1)) (a.1.1, a.1.2, z) :=
          hfd.comp (f := fun y : ℝ × ℝ × ℝ => (y.1, y.2.1)) (a.1.1, a.1.2, z) (by fun_prop)
        have h2 : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => k y.2.2) (a.1.1, a.1.2, z) :=
          (hkdiff z hz.2).comp (f := fun y : ℝ × ℝ × ℝ => y.2.2) (a.1.1, a.1.2, z) (by fun_prop)
        exact h1.fst.prodMk (h1.snd.prodMk h2)
      refine (image_congr fun w hw => pushPoint_congr w ?_).trans
        (H.image_eq_coreFigure (j := id) hjc (fun ρ s hs y hy => hgood.2.1 ρ s hs y (hI hy))
          (fun y hy => hgood.2.2.1 y (hI hy)) ha hcol hpos hz
          (hΨd _ (GM.height_pos _ (hkm' z hz))) hd)
      rw [hw.2]
      exact (hΘ z hz).fun_comp χ
    ext x
    constructor
    · rintro ⟨w, ⟨hw, z, hz, e⟩, rfl⟩
      obtain ⟨z', hz', e'⟩ := hk' z hz
      have hx := (hM z hz).subset (mem_image_of_mem (pushPoint (χ ∘ Θ))
        (show w ∈ {w ∈ D.figure.1 | w.1 = (a.1.1, a.1.2, z)} from ⟨hw, e⟩))
      rw [e', (hκm z' hz').2, ← hT z' hz'] at hx
      obtain ⟨w', hw', ew⟩ := hx
      exact ⟨w', ⟨hw'.1, z', hz', hw'.2⟩, ew⟩
    · rintro ⟨w, ⟨hw, z, hz, e⟩, rfl⟩
      obtain ⟨z', hz', e'⟩ := hk'' z hz
      have hx := (hT z hz).subset (mem_image_of_mem (pushPoint φ)
        (show w ∈ {w ∈ D.figure.1 | w.1 = (a.1.1, a.1.2, z)} from ⟨hw, e⟩))
      rw [← (hκm z hz).2, e', ← hM z' hz'] at hx
      obtain ⟨w', hw', ew⟩ := hx
      exact ⟨w', ⟨hw'.1, z', hz', hw'.2⟩, ew⟩

/-- **The models at a face.** -/
theorem exists_faceModels {A' B' : Boundary C} {P : Set (MarkedPoint C F)}
    (hP : InjOn MarkedPoint.pt P)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c) (hinj : Injective c)
    (hφ : ∀ x ∈ N, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x)
    (hV : IsOpen V) (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ V)
    (hχd : ∀ z ∈ V, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) χ z)) (hχi : InjOn χ V)
    {a : ↥P → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : range a = (if top then B else A).pts)
    (hap : ∀ i, (a i).2.2.1 = i.1.colour ∧ (a i).2.2.2 = i.1.positive) {ε : ℝ}
    (hgood : ∀ i, ∃ G : FaceGerm c N φ top (a i) i.1, IsGoodGerm D G ε)
    (hend : ∀ b ∈ (if top then B' else A').pts, ∃ p ∈ P, IsProductEnd c V χ top b p)
    (hmarks : ∀ p ∈ P, ∃ b ∈ (if top then B' else A').pts, IsProductEnd c V χ top b p)
    (hO : O = N ∩ openCube ∩ φ ⁻¹' (χ '' V)) (hOo : IsOpen O) (hL : ContDiffOn ℝ ∞ L O)
    (hLs : ∀ x ∈ O, L x ∈ V ∧ χ (L x) = φ x ∧
      0 < det3 (fderiv ℝ L x (1, 0, 0)) (fderiv ℝ L x (0, 1, 0)) (fderiv ℝ L x (0, 0, 1)))
    {η : ℝ} (hη : 0 < η) :
    ∃ b : ↥P → (ℝ × ℝ) × (ℝ × ℝ) × C × Bool, range b = (if top then B' else A').pts ∧
      Function.Injective b ∧ ∀ i, Nonempty (EndModel D.figure.1 φ χ O L top (a i) (b i) η) := by
  choose b hb hbend using fun i : ↥P => hmarks i.1 i.2
  have hgerm : ∀ b ∈ (if top then B' else A').pts, ∀ p, IsProductEnd c V χ top b p →
      Nonempty (FaceGerm c V χ top b p) := fun b hb p h =>
    exists_faceGerm hc hinj hV hχ hχd hχi h ((if top then B' else A').mem_openSquare b hb)
  refine ⟨b, Subset.antisymm (range_subset_iff.2 hb) fun b' hb' => ?_, fun i j e => ?_,
    fun i => ?_⟩
  · obtain ⟨p, hp, h⟩ := hend b' hb'
    obtain ⟨G⟩ := hgerm _ (hb ⟨p, hp⟩) _ (hbend ⟨p, hp⟩)
    obtain ⟨H⟩ := hgerm b' hb' p h
    exact ⟨⟨p, hp⟩, (if top then B' else A').position_injective _ (hb _) _ hb'
      (G.position_eq hχi H rfl)⟩
  · obtain ⟨G⟩ := hgerm _ (hb i) _ (hbend i)
    obtain ⟨H⟩ := hgerm _ (hb j) _ (hbend j)
    exact Subtype.ext (hP i.2 j.2 (G.pt_eq hinj H (congrArg Prod.fst e)))
  · obtain ⟨GT, hg⟩ := hgood i
    obtain ⟨GM⟩ := hgerm _ (hb i) _ (hbend i)
    exact exists_endModel GT GM hc hinj hφ
      (fun x hx => (hχ.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)) hχi hg
      (ha ▸ mem_range_self i) (Prod.ext (hap i).1 (hap i).2)
      (Prod.ext (hbend i).1 (hbend i).2.1) hO hOo hL hLs hη

end FurtherTheorems.GeneralisedOrbifolds

end
