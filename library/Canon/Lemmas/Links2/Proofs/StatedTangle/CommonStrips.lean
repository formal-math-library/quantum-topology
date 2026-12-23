/-
Strips of bands which several stated tangles have in common.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.ToBands
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.GeneralFamily

/-!
# Strips common to several stated tangles

The tangles of a skein relation agree outside a small part of the thickened surface.  To give them
bands which agree there too, the strip across a framed curve must depend only on the point of the
curve, and not on the curve or its parameter.  Such strips are swept out by a motion of the surface
whose coefficients are a smooth function near all curves; this function is chosen on the side of the
framings, and vertical at the ends and over a closed set over which the framings point upwards.

## Main definitions and results

* `Published2.Links.StatedTangle.exists_contMDiffOn_forall_mem_convex`: smooth selections near a
  compact set.
* `Published2.Links.StatedTangle.exists_commonCoeff`: a field on the side of several framings.
* `Published2.Links.StatedTangle.fieldStrip`: the strips of a field.
* `Published2.Links.StatedTangle.exists_commonStrips`: strips common to several tangles.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

/-! ### Selections near a compact set -/

/-- **Smooth selections near a compact set.**  From convex sets `C x` which are locally nonempty in
common at the points of a compact set one can choose smoothly near this set. -/
theorem exists_contMDiffOn_forall_mem_convex {E H M W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {K : Set M} (hK : IsCompact K) {C : M → Set W} (hC : ∀ x, Convex ℝ (C x))
    (h : ∀ x ∈ K, ∃ c, ∀ᶠ y in 𝓝 x, c ∈ C y) :
    ∃ (U : Set M) (f : M → W), IsOpen U ∧ K ⊆ U ∧ ContMDiffOn I 𝓘(ℝ, W) ∞ f U ∧
      ∀ x ∈ U, f x ∈ C x := by
  classical
  choose! c hc using h
  have hg : ∀ x ∈ K, ∃ g : SmoothBumpFunction I x, ∀ y ∈ support g, c x ∈ C y := fun x hx => by
    obtain ⟨g, -, hg⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1 (hc x hx)
    exact ⟨g, fun y hy => hg (subset_closure hy)⟩
  choose g hg using hg
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => support (g x hx)) fun x hx =>
    (g x hx).support_mem_nhds
  have h0 : ∀ y, ∀ x ∈ t, 0 ≤ g x.1 x.2 y := fun y x _ => (g x.1 x.2).nonneg
  have hpos : ∀ y ∈ ⋃ x ∈ t, support (g x.1 x.2), 0 < ∑ x ∈ t, g x.1 x.2 y := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.1 hy
    exact Finset.sum_pos' (h0 y) ⟨x, hx, (h0 y x hx).lt_of_ne' hxy⟩
  refine ⟨⋃ x ∈ t, support (g x.1 x.2), fun y => t.centerMass (fun x => g x.1 x.2 y) fun x => c x.1,
    isOpen_biUnion fun x _ => (g x.1 x.2).isOpen_support, ht, ?_, fun y hy => ?_⟩
  · have hs : ContMDiff I 𝓘(ℝ) ∞ fun y => ∑ x ∈ t, g x.1 x.2 y :=
      contMDiff_finsetSum fun x _ => (g x.1 x.2).contMDiff
    have hv : ContMDiff I 𝓘(ℝ, W) ∞ fun y => ∑ x ∈ t, g x.1 x.2 y • c x.1 :=
      contMDiff_finsetSum fun x _ => (g x.1 x.2).contMDiff.smul contMDiff_const
    exact (hs.contMDiffOn.inv₀ fun y hy => (hpos y hy).ne').smul hv.contMDiffOn
  · beta_reduce
    rw [← Finset.centerMass_filter_ne_zero]
    refine (hC y).centerMass_mem (fun x hx => h0 y x (Finset.mem_filter.1 hx).1) ?_ fun x hx =>
      hg x.1 x.2 y (Finset.mem_filter.1 hx).2
    rw [Finset.sum_filter_ne_zero]
    exact hpos y hy

/-- An open condition on a compact set which holds over a point of the image of this set holds over
the points nearby. -/
theorem eventually_forall_of_isCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {s : Set X} (hs : IsCompact s) {p : X → Y} (hp : ContinuousOn p s) {Q : X → Prop}
    (hQ : ∀ x ∈ s, Q x → ∀ᶠ y in 𝓝[s] x, Q y) {z : Y} (h : ∀ x ∈ s, p x = z → Q x) :
    ∀ᶠ y in 𝓝 z, ∀ x ∈ s, p x = y → Q x := by
  have := isCompact_iff_compactSpace.1 hs
  have hc : IsClosed {x : s | ¬ Q x} := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    rw [nhds_subtype_eq_comap_nhdsWithin]
    filter_upwards [preimage_mem_comap (hQ x x.2 (not_not.1 hx))] with y hy
    exact not_not.2 hy
  filter_upwards [(hc.isCompact.image hp.domRestrict).isClosed.isOpen_compl.mem_nhds
    (show z ∈ _ from fun ⟨x, hx, e⟩ => hx (h x x.2 e))] with y hy x hx e
  by_contra hn
  exact hy ⟨⟨x, hx⟩, hn, e⟩

/-! ### A field across several curves -/

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V × F → F}

/-- **A field transversal to the framing of a curve** with the velocities `A` and the framings `W`,
given by coefficients of a spanning motion. -/
theorem exists_transversalCoeff (o : ManifoldOrientation (𝓡∂ 2) F) (hP : IsMotion P)
    {A W : ℝ → FramedPoint F} (hA : ContinuousOn A (Icc 0 1)) (hW : ContinuousOn W (Icc 0 1))
    (hAW : ∀ t, (W t).proj = (A t).proj)
    (hspan : ∀ t ∈ Icc (0 : ℝ) 1, IsSpanningAt P (A t).proj.1)
    (hind : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![(A t).vector, (W t).vector])
    (hbd : ∀ t ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (A t).proj.1 →
      (A t).vector.1 0 ≠ 0 ∧ ∃ k > (0 : ℝ), (W t).vector = (0, k)) :
    ∃ g : ℝ → V × ℝ, ContinuousOn g (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      0 < vol o (A t).proj.1 (A t).vector (liftVec P (A t).proj (g t)).vector (W t).vector := by
  obtain ⟨U, g, -, hU, hg, hgC⟩ := exists_contMDiffOn_forall_mem_convex (I := 𝓘(ℝ))
    (K := Icc (0 : ℝ) 1) isCompact_Icc (C := fun t => {c | t ∈ Icc (0 : ℝ) 1 →
      c ∈ {c : V × ℝ | 0 < vol o (A t).proj.1 (A t).vector
        (pushVec P (A t).proj.1 c.1, c.2) (W t).vector}})
    (fun t c hc d hd α β hα hβ hαβ ht =>
      convex_setOf_vol_middle_pos o P _ _ _ (hc ht) (hd ht) hα hβ hαβ) fun t ht => by
      obtain ⟨c, hc⟩ : ∃ c : V × ℝ, 0 < vol o (A t).proj.1 (A t).vector
          (pushVec P (A t).proj.1 c.1, c.2) (W t).vector := by
        rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (A t).proj.1 with h | h
        · exact exists_coeff_of_isInteriorPoint o h (hspan t ht) (hind t ht)
        · obtain ⟨h1, k, hk, h2⟩ := hbd t ht h
          obtain ⟨c, -, hc⟩ := exists_coeff_of_isBoundaryPoint o hP h (hspan t ht) h1 hk.ne'
          exact ⟨c, h2 ▸ hc⟩
      exact ⟨c, eventually_nhdsWithin_iff.1 (eventually_vol_middle_pos o hP (hA t ht)
        (hW t ht) (fun y _ => hAW y) c hc)⟩
  exact ⟨g, hg.continuousOn.mono hU, fun t ht => hgC t (hU ht) ht⟩

/-- **A common field across framed curves.**  Finitely many curves with the velocities `A i` and the
framings `W i` have the same framing where they meet.  Then there are smooth coefficients of a
spanning motion near the curves whose velocity is on the side of the framing for every curve, and
vertical over a closed set over which the framings point upwards. -/
theorem exists_commonCoeff [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F) (hP : IsMotion P)
    {ι : Type*} [Finite ι] {A W : ι → ℝ → FramedPoint F} (hA : ∀ i, ContinuousOn (A i) (Icc 0 1))
    (hW : ∀ i, ContinuousOn (W i) (Icc 0 1)) (hAW : ∀ i t, (W i t).proj = (A i t).proj)
    (hspan : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, IsSpanningAt P (A i t).proj.1)
    (hind : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![(A i t).vector, (W i t).vector])
    {E : Set (F × ℝ)} (hE : IsClosed E)
    (hbd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (A i t).proj.1 →
      (A i t).proj ∈ E ∧ (A i t).vector.1 0 ≠ 0)
    (hup : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (A i t).proj ∈ E → ∃ k > (0 : ℝ), (W i t).vector = (0, k))
    (hcom : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (A i s).proj = (A j t).proj →
      (W i s).vector = (W j t).vector) :
    ∃ (U : Set (F × ℝ)) (f : F × ℝ → V × ℝ), IsOpen U ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (A i t).proj ∈ U) ∧
      ContMDiffOn thickeningModel 𝓘(ℝ, V × ℝ) ∞ f U ∧ (∀ z ∈ U, z ∈ E → f z = (0, 1)) ∧
      ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : Vec3,
        0 < vol o (A i t).proj.1 (A i t).vector w (liftVec P (A i t).proj (f (A i t).proj)).vector ∧
        0 < vol o (A i t).proj.1 (A i t).vector w (W i t).vector := by
  have hproj : ∀ i, ContinuousOn (fun t => (A i t).proj) (Icc 0 1) := fun i =>
    (FiberBundle.continuous_proj _ _).comp_continuousOn (hA i)
  have hlift : Continuous fun z : (F × ℝ) × (V × ℝ) => liftVec P z.1 z.2 :=
    (contMDiff_liftVec hP).continuous
  choose g hg hgpos using fun i => exists_transversalCoeff o hP (hA i) (hW i) (hAW i) (hspan i)
    (hind i) fun t ht h => ⟨(hbd i t ht h).2, hup i t ht (hbd i t ht h).1⟩
  have hB : ∀ i, ContinuousOn (fun t => liftVec P (A i t).proj (g i t)) (Icc 0 1) := fun i =>
    hlift.comp_continuousOn ((hproj i).prodMk (hg i))
  -- the condition on the coefficients at a point of a curve
  let G : ι → ℝ → Set (V × ℝ) := fun i t => {c | 0 < vol o (A i t).proj.1 (A i t).vector
    (liftVec P (A i t).proj (g i t)).vector (liftVec P (A i t).proj c).vector}
  have hG : ∀ i t, Convex ℝ (G i t) := fun i t => by
    simpa only [one_mul] using convex_setOf_vol_liftVec_pos o P (A i t).proj (A i t).vector
      (liftVec P (A i t).proj (g i t)).vector 1
  have hGW : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : V × ℝ, ∀ k > (0 : ℝ),
      (W i t).vector = k • (liftVec P (A i t).proj c).vector → c ∈ G i t := by
    intro i t ht c k hk h
    have h' := hgpos i t ht
    rw [h, vol_smul_right] at h'
    exact (pos_iff_pos_of_mul_pos h').1 hk
  have hGo : ∀ z (c : V × ℝ), (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (A i t).proj = z → c ∈ G i t) →
      ∀ᶠ y in 𝓝 z, ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (A i t).proj = y → c ∈ G i t := fun z c hc =>
    eventually_all.2 fun i => eventually_forall_of_isCompact isCompact_Icc (hproj i)
      (fun t ht => eventually_vol_pos o (A := A i) (B := fun t => liftVec P (A i t).proj (g i t))
        (C := fun t => liftVec P (A i t).proj c) (hA i t ht) (hB i t ht)
        (hlift.comp_continuousOn ((hproj i).prodMk continuousOn_const) t ht)
        (fun _ _ => rfl) (fun _ _ => rfl)) (hc i)
  have hone : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (A i t).proj ∈ E → ((0, 1) : V × ℝ) ∈ G i t :=
    fun i t ht hE => by
      obtain ⟨k, hk, h⟩ := hup i t ht hE
      have e1 : (liftVec P (A i t).proj ((0, 1) : V × ℝ)).vector = (0, 1) :=
        Prod.ext (map_zero _) rfl
      refine hGW i t ht (0, 1) k hk ?_
      rw [e1, h, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]
  obtain ⟨U, f, hUo, hKU, hf, hfC⟩ := exists_contMDiffOn_forall_mem_convex (I := thickeningModel)
    (K := ⋃ i, (fun t => (A i t).proj) '' Icc 0 1)
    (isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hproj i))
    (C := fun z => {c : V × ℝ | (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (A i t).proj = z → c ∈ G i t) ∧
      (z ∈ E → c = (0, 1))})
    (fun z c hc d hd α β hα hβ hαβ => ⟨fun i t ht e =>
      hG i t (hc.1 i t ht e) (hd.1 i t ht e) hα hβ hαβ, fun hz => by
        rw [hc.2 hz, hd.2 hz, ← add_smul, hαβ, one_smul]⟩)
    fun z hz => by
      obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.1 hz
      by_cases hzE : (A j s).proj ∈ E
      · exact ⟨(0, 1), (hGo _ (0, 1) fun i t ht e => hone i t ht (e ▸ hzE)).mono fun y hy =>
          ⟨hy, fun _ => rfl⟩⟩
      · have hint : (𝓡∂ 2).IsInteriorPoint (A j s).proj.1 :=
          ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => hzE (hbd j s hs h).1
        obtain ⟨v, hv⟩ := (hspan j s hs).1 hint (W j s).vector.1
        refine ⟨(v, (W j s).vector.2), ?_⟩
        filter_upwards [hGo (A j s).proj (v, (W j s).vector.2) fun i t ht e =>
            hGW i t ht _ 1 one_pos (by
              rw [one_smul, hcom i t ht j s hs e, e]
              exact (Prod.ext hv rfl : (liftVec P (A j s).proj (v, (W j s).vector.2)).vector =
                (W j s).vector).symm),
          hE.isOpen_compl.mem_nhds hzE] with y hy hyE
        exact ⟨hy, fun h => absurd h hyE⟩
  have hK : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (A i t).proj ∈ U := fun i t ht =>
    hKU (mem_iUnion.2 ⟨i, t, ht, rfl⟩)
  exact ⟨U, f, hUo, hK, hf, fun z hz => (hfC z hz).2, fun i t ht => ⟨_,
    (hfC _ (hK i t ht)).1 i t ht rfl, hgpos i t ht⟩⟩

/-! ### The strips of a field -/

/-- The point `z`, pushed by `s` times the coefficients which the field `f` has there. -/
def fieldStrip (P : V × F → F) (f : F × ℝ → V × ℝ) (z : F × ℝ) (s : ℝ) : F × ℝ :=
  pushMap P (s • f z, z)

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Where the field is vertical its strips are vertical. -/
theorem fieldStrip_of_eq (hP : IsMotion P) {f : F × ℝ → V × ℝ} {z : F × ℝ} {k : ℝ}
    (h : f z = (0, k)) (s : ℝ) : fieldStrip P f z s = (z.1, z.2 + s * k) := by
  simp [fieldStrip, MarkedBridge.pushMap, h, hP.zero]

/-- A function smooth on the unit interval agrees there with one smooth on the line. -/
theorem exists_contDiff_eqOn_Icc {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {f : ℝ → V} (hf : ContDiffOn ℝ ∞ f (Icc 0 1)) :
    ∃ g : ℝ → V, ContDiff ℝ ∞ g ∧ EqOn g f (Icc 0 1) := by
  obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex
    (P := ℝ) (V := V) convex_univ (by rw [interior_univ]; exact univ_nonempty) isClosed_univ
    zero_lt_one (f := fun q => f q.2) (hf.comp contDiff_snd.contDiffOn fun q hq => hq.2)
  rw [univ_prod_univ, contDiffOn_univ] at hg
  exact ⟨fun t => g (0, t), hg.comp (contDiff_const.prodMk contDiff_id),
    fun t ht => hgf 0 trivial t ht⟩

/-- **The strips of a field across the curves of a tangle** are germs of bands which run along the
curves, when the field is on the side of the framing and vertical over the boundary. -/
theorem exists_isTangleGerm_fieldStrip (o : ManifoldOrientation (𝓡∂ 2) F) {N : ℕ}
    {P : (Fin N → ℝ) × F → F} (hP : IsMotion P) {U : Set (F × ℝ)} {f : F × ℝ → (Fin N → ℝ) × ℝ}
    (hf : ContMDiffOn thickeningModel 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ f U) (β : Tangle F)
    (hU : ∀ p ∈ β.support, p.proj ∈ U)
    (hend : ∀ p ∈ β.support, (𝓡∂ 2).IsBoundaryPoint p.proj.1 → f p.proj = (0, 1))
    (hl : ∀ i t, ∃ w : Vec3,
      0 < vol o (β.loop i t).proj.1
        (curveVelocity thickeningModel (fun x => (β.loop i x).proj) t) w
        (liftVec P (β.loop i t).proj (f (β.loop i t).proj)).vector ∧
      0 < vol o (β.loop i t).proj.1
        (curveVelocity thickeningModel (fun x => (β.loop i x).proj) t) w (β.loop i t).vector)
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : Vec3,
      0 < vol o (β.arc j t).proj.1 (arcVelocity (fun x => (β.arc j x).proj) t) w
        (liftVec P (β.arc j t).proj (f (β.arc j t).proj)).vector ∧
      0 < vol o (β.arc j t).proj.1 (arcVelocity (fun x => (β.arc j x).proj) t) w
        (β.arc j t).vector) :
    ∃ (c : Fin β.numLoops → ℝ × ℝ → F × ℝ) (a : Fin β.numArcs → ℝ × ℝ → F × ℝ),
      IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a ∧
      (∀ i t s, c i (t, s) = fieldStrip P f (β.loop i t).proj s) ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, a j (t, s) = fieldStrip P f (β.arc j t).proj s) ∧
      (∀ i t, Follows (β.loop i t) (c i (t, 0)) (loopVel (c i) (t, 0))
        (loopAcross (c i) (t, 0))) ∧
      ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Follows (β.arc j t) (a j (t, 0)) (bandVel (a j) (t, 0))
        (bandAcross (a j) (t, 0)) := by
  have hβ := β.isTangleBand
  have hla : ∀ i t, β.loop i t ∈ β.support := fun i t => .inl (mem_iUnion.2 ⟨i, t, rfl⟩)
  have haa : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, β.arc j t ∈ β.support := fun j t ht =>
    .inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)
  have hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ fun z : ℝ × ℝ => β.loop i z.2 :=
    fun i => (hβ.loops.smooth i).comp contDiff_snd.contMDiff
  have hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun z : ℝ × ℝ => β.arc j z.2) (univ ×ˢ Icc 0 1) := fun j =>
    (hβ.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2
  have hΦp : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ fun z : ℝ × ℝ => (β.loop i z.2).proj :=
    fun i => (Bundle.contMDiff_proj _).comp (hΦ i)
  have hΨp : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞
      (fun z : ℝ × ℝ => (β.arc j z.2).proj) (univ ×ˢ Icc 0 1) := fun j =>
    (Bundle.contMDiff_proj _).comp_contMDiffOn (hΨ j)
  have hF : ∀ i, ContDiff ℝ ∞ fun z : ℝ × ℝ => f (β.loop i z.2).proj := fun i =>
    contMDiff_iff_contDiff.1 (hf.comp_contMDiff (hΦp i) fun z => hU _ (hla i z.2))
  choose g hg hgf using fun j => exists_contDiff_eqOn_Icc (contMDiffOn_iff_contDiffOn.1
    (hf.comp ((Bundle.contMDiff_proj _).comp_contMDiffOn (hβ.smooth j)) fun t ht =>
      hU _ (haa j t ht)))
  have hgf' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, g j t = f (β.arc j t).proj := hgf
  have hG : ∀ j, ContDiff ℝ ∞ fun z : ℝ × ℝ => g j z.2 := fun j => (hg j).comp contDiff_snd
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hfam := isTangleGermFamily_familyStrip o hΦ hΨ
    (fun _ => (isTallTangle_of_isTangleBand hβ).isMarkedCurves) (fun _ => hβ.heights_ne) hP hF
    (fun i u t => congrArg (fun p => f p.proj) (hβ.loops.periodic i t))
    (fun i u _ t => (hl i t).imp fun w hw => hw.1) hG
    (fun j u _ t ht => (ha j t ht).imp fun w hw => by rw [hgf' j t ht]; exact hw.1)
    fun j u _ b => by
      have e : g j (endTime b) = (0, 1) := (hgf' j _ (endTime_mem_Icc b)).trans
        (hend _ (haa j _ (endTime_mem_Icc b)) (hβ.end_boundary j b))
      simp [e]
  refine ⟨_, _, hfam.isTangleGerm hz, fun i t s => ?_, fun j t ht s => ?_, fun i t => ⟨?_, ?_⟩,
    fun j t ht => ⟨?_, ?_⟩⟩
  · rw [familyStrip_apply]
    rfl
  · rw [familyStrip_apply, hgf' j t ht]
    rfl
  · rw [familyStrip_zero hP]
  · obtain ⟨w, h, h'⟩ := hl i t
    intro x y e
    rw [loopVel_familyStrip hP (hF i) (hΦp i), loopAcross_familyStrip hP (hF i) (hΦp i)] at e
    exact pos_of_vol o h h' e
  · rw [familyStrip_zero hP]
  · obtain ⟨w, h, h'⟩ := ha j t ht
    intro x y e
    rw [bandVel_familyStrip hP (hG j) (hΨp j) _ ht, bandAcross_familyStrip hP (hG j) (hΨp j) _ ht,
      hgf' j t ht] at e
    exact pos_of_vol o h h' e

/-- **Strips common to several tangles.**  Finitely many tangles have the same framing where they
meet, and over a closed set `W` their framings point upwards.  Then there is one strip `R z` across
every point `z` of the tangles, depending only on this point, such that for each of the tangles its
strips are a germ of bands along its curves; over `W` the strips are vertical. -/
theorem exists_commonStrips [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F) {ι : Type*} [Finite ι]
    (β : ι → Tangle F) {W : Set (F × ℝ)} (hW : IsClosed W)
    (hup : ∀ i, ∀ p ∈ (β i).support, p.proj ∈ W → ∃ k > (0 : ℝ), p.vector = (0, k))
    (hcom : ∀ i, ∀ p ∈ (β i).support, ∀ j, ∀ q ∈ (β j).support, p.proj = q.proj →
      p.vector = q.vector) :
    ∃ (U : Set (F × ℝ)) (R : F × ℝ → ℝ → F × ℝ), IsOpen U ∧
      (∀ i, ∀ p ∈ (β i).support, p.proj ∈ U) ∧
      ContinuousOn (fun q : (F × ℝ) × ℝ => R q.1 q.2) (U ×ˢ univ) ∧
      (∀ z, R z 0 = z) ∧ (∀ z ∈ U, z ∈ W → ∀ s, R z s = (z.1, z.2 + s)) ∧
      ∀ i, ∃ (c : Fin (β i).numLoops → ℝ × ℝ → F × ℝ) (a : Fin (β i).numArcs → ℝ × ℝ → F × ℝ),
        IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a ∧
        (∀ k t s, c k (t, s) = R ((β i).loop k t).proj s) ∧
        (∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, a k (t, s) = R ((β i).arc k t).proj s) ∧
        (∀ k t, Follows ((β i).loop k t) (c k (t, 0)) (loopVel (c k) (t, 0))
          (loopAcross (c k) (t, 0))) ∧
        ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, Follows ((β i).arc k t) (a k (t, 0)) (bandVel (a k) (t, 0))
          (bandAcross (a k) (t, 0)) := by
  have hβ := fun i => (β i).isTangleBand
  have hla : ∀ i k t, (β i).loop k t ∈ (β i).support := fun i k t => .inl (mem_iUnion.2 ⟨k, t, rfl⟩)
  have haa : ∀ i k, ∀ t ∈ Icc (0 : ℝ) 1, (β i).arc k t ∈ (β i).support := fun i k t ht =>
    .inr (mem_iUnion.2 ⟨k, t, ht, rfl⟩)
  have hlp : ∀ i k, ContMDiff 𝓘(ℝ) thickeningModel ∞ fun t => ((β i).loop k t).proj := fun i k =>
    (Bundle.contMDiff_proj _).comp ((hβ i).loops.smooth k)
  have hap : ∀ i k, ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => ((β i).arc k t).proj) (Icc 0 1) :=
    fun i k => (Bundle.contMDiff_proj _).comp_contMDiffOn ((hβ i).smooth k)
  -- all curves of the tangles, with their velocities and framings
  let C : (Σ i, Fin (β i).numLoops ⊕ Fin (β i).numArcs) → ℝ → FramedPoint F := fun κ =>
    Sum.elim (β κ.1).loop (β κ.1).arc κ.2
  let A : (Σ i, Fin (β i).numLoops ⊕ Fin (β i).numArcs) → ℝ → FramedPoint F := fun κ =>
    Sum.elim (fun k t => ⟨((β κ.1).loop k t).proj,
        curveVelocity thickeningModel (fun x => ((β κ.1).loop k x).proj) t⟩)
      (fun k t => ⟨((β κ.1).arc k t).proj, arcVelocity (fun x => ((β κ.1).arc k x).proj) t⟩) κ.2
  have hCA : ∀ κ t, (C κ t).proj = (A κ t).proj := by
    rintro ⟨i, k | k⟩ t <;> rfl
  have hCs : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, C κ t ∈ (β κ.1).support := by
    rintro ⟨i, k | k⟩ t ht
    exacts [hla i k t, haa i k t ht]
  have hC : ∀ κ, ContinuousOn (C κ) (Icc 0 1) := by
    rintro ⟨i, k | k⟩
    exacts [((hβ i).loops.smooth k).continuous.continuousOn, ((hβ i).smooth k).continuousOn]
  have hA : ∀ κ, ContinuousOn (A κ) (Icc 0 1) := by
    rintro ⟨i, k | k⟩
    exacts [(contMDiff_curveVelocityField (hlp i k)).continuous.continuousOn,
      (contMDiffOn_arcVelocityField (hap i k)).continuousOn]
  obtain ⟨N, P, hP, hspan⟩ := exists_motion_spanning o
    (K := ⋃ κ, (fun t => (A κ t).proj.1) '' Icc 0 1)
    (isCompact_iUnion fun κ => isCompact_Icc.image_of_continuousOn (continuous_fst.comp_continuousOn
      ((FiberBundle.continuous_proj _ _).comp_continuousOn (hA κ))))
  have hend : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (A κ t).proj.1 →
      (A κ t).vector.1 0 ≠ 0 ∧ ∃ k > (0 : ℝ), (C κ t).vector = (0, k) := by
    rintro ⟨i, k | k⟩ t ht h
    · exact absurd ((hβ i).loop_interior k t)
        (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 h)
    · obtain ⟨b, rfl⟩ := (β i).mem_endTimes_of_boundary k ht h
      exact ⟨(hβ i).transverse k b, (hβ i).vertical k b⟩
  obtain ⟨U, f, hU, hAU, hf, hfE, hpos⟩ := exists_commonCoeff o hP hA hC hCA
    (fun κ t ht => hspan _ (mem_iUnion.2 ⟨κ, t, ht, rfl⟩))
    (by
      rintro ⟨i, k | k⟩ t ht
      exacts [(hβ i).loops.independent k t, (hβ i).independent k t ht])
    (E := W ∪ Prod.fst ⁻¹' (𝓡∂ 2).boundary F)
    (hW.union (((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).preimage continuous_fst))
    (fun κ t ht h => ⟨.inr h, (hend κ t ht h).1⟩)
    (fun κ t ht h => h.elim (fun h => hup κ.1 _ (hCs κ t ht) (by rwa [hCA])) fun h =>
      (hend κ t ht h).2)
    fun κ s hs κ' t ht e => hcom κ.1 _ (hCs κ s hs) κ'.1 _ (hCs κ' t ht) (by rw [hCA, hCA, e])
  have hfr : ∀ t : ℝ, Int.fract t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  have hper : ∀ i k t, (β i).loop k (Int.fract t) = (β i).loop k t := fun i k t => by
    rw [Int.fract, ← mul_one (⌊t⌋ : ℝ)]
    exact ((hβ i).loops.periodic k).sub_int_mul_eq ⌊t⌋
  have hsU : ∀ i, ∀ p ∈ (β i).support, p.proj ∈ U := by
    rintro i p (hp | hp)
    · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hp
      rw [← hper]
      exact hAU ⟨i, .inl k⟩ _ (hfr t)
    · obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.1 hp
      exact hAU ⟨i, .inr k⟩ t ht
  refine ⟨U, fieldStrip P f, hU, hsU, ?_, fun z => ?_, fun z hz hzW s => ?_, fun i =>
    exists_isTangleGerm_fieldStrip o hP hf (β i) (hsU i) (fun p hp h => hfE _ (hsU i p hp) (.inr h))
      (fun k t => ?_) fun k t ht => hpos ⟨i, .inr k⟩ t ht⟩
  · refine (contMDiff_pushMap hP).continuous.comp_continuousOn
      ((continuous_snd.continuousOn.smul (hf.continuousOn.comp continuous_fst.continuousOn
        fun q hq => hq.1)).prodMk continuous_fst.continuousOn)
  · rw [fieldStrip, zero_smul, pushMap_zero hP]
  · rw [fieldStrip_of_eq hP (hfE z hz (.inl hzW)), mul_one]
  · have hv : (curveVelocity thickeningModel (fun x => ((β i).loop k x).proj)
        (Int.fract t) : Vec3) =
        curveVelocity thickeningModel (fun x => ((β i).loop k x).proj) t := by
      rw [← curveVelocity_add_intCast (hlp i k)
        (fun x => congrArg Bundle.TotalSpace.proj ((hβ i).loops.periodic k x)) _ ⌊t⌋,
        Int.fract_add_floor]
    let Q : FramedPoint F → Vec3 → Prop := fun p v => ∃ w : Vec3,
      0 < vol o p.proj.1 v w (liftVec P p.proj (f p.proj)).vector ∧ 0 < vol o p.proj.1 v w p.vector
    have h : Q ((β i).loop k (Int.fract t)) _ := hpos ⟨i, .inl k⟩ (Int.fract t) (hfr t)
    rw [hper] at h
    exact hv ▸ h

end Published2.Links.StatedTangle
