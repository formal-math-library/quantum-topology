/-
The middle handles of a filling: the data of the proofs and the official slabs of handles.
-/
import Canon.Lemmas.Links2.Proofs.Morse.SelfIndexing
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.BandSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.GeneralPosition
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelLift
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MiddleCount
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MorseFilling
import Canon.Published2.Morse.HandleSlab

/-!
# The middle handles of a filling

The middle handles of the proofs are data between two levels of a Morse function on a filling:
saddle charts reaching past both levels and the orbits off their axes, which exhibit the upper level
as a surgery of the lower one.  Officially the part between the levels is a slab of handles of index
two.  The slabs of handles of index two are exactly the parts that have such data.

## Main result

* `Published2.Links.Morse.nonempty_middleHandles_iff`
-/

noncomputable section

open Canon Module Set Function Filter Bundle Topology
open scoped Manifold ContDiff

namespace Published2.Links.Morse

variable {M N N' : Canon.ClosedOrientedManifold 3}
  {W : Canon.Bordism M (Canon.ClosedOrientedManifold.empty 3)} {f : W.carrier → ℝ} {a b : ℝ}
  {ι : N.carrier → W.carrier} {ι' : N'.carrier → W.carrier}

/-- The centres of the middle handles have index two. -/
theorem hessianIndex_chart (K : W.MiddleHandles f a b ι ι')
    (hf : ContMDiff (collarModel 3) 𝓘(ℝ, ℝ) ∞ f) (j : Fin K.count)
    (hc : Canon.IsCriticalPoint (collarModel 3) f (K.chart j 0))
    (hi : (collarModel 3).IsInteriorPoint (K.chart j 0)) :
    hessianIndex (collarModel 3) f (K.chart j 0) = 2 := by
  set e := saddleEquiv (LinearIsometryEquiv.refl ℝ ℂ)
  have hval := K.value_mem j
  have hopen : IsOpen (saddleDomain K.width K.lo K.hi (K.value j)) :=
    (isOpen_lt (continuous_fst.norm.mul continuous_snd.norm) continuous_const).inter
      (isOpen_Ioo.preimage (f := fun p : ℂ × ℂ ↦ K.value j - ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) (by fun_prop))
  have h0 : (0 : ℂ × ℂ) ∈ saddleDomain K.width K.lo K.hi (K.value j) :=
    ⟨by simpa using K.width_pos,
      by simpa using ⟨K.lo_lt.trans hval.1, hval.2.trans K.lt_hi⟩⟩
  have hd : IsLocalDiffeomorphAt (𝓡 4) (collarModel 3) ∞ (K.chart j ∘ e.symm) 0 :=
    (e.symm.toDiffeomorph.isLocalDiffeomorph 0).comp (K := collarModel 3) (P := W.carrier)
      ((map_zero e.symm).symm ▸ K.chart_isLocalDiffeomorphAt j 0 h0)
  have hs : K.chart j 0 = (K.chart j ∘ e.symm) 0 := by simp
  rw [hs] at hc hi ⊢
  have hsm : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f ∘ (K.chart j ∘ e.symm)) 0 :=
    (hf _).comp 0 hd.contMDiffAt
  rw [← hessianIndex_comp_isLocalDiffeomorphAt hd hi ((hf _).of_le (by norm_cast)) hc]
  refine IsMorseChart.hessianIndex_eq (χ := OpenPartialHomeomorph.ofSet (e.symm ⁻¹' _)
    (hopen.preimage e.symm.continuous)) ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
      contMDiffOn_id contMDiffOn_id, ?_, rfl, fun x hx ↦ ?_⟩ (by norm_num)
    (hsm.of_le (by norm_cast))
  · simpa using h0
  · have h1 := form_saddleEquiv (LinearIsometryEquiv.refl ℝ ℂ) (e.symm x)
    have h2 : f (K.chart j 0) = K.value j := by simpa using K.chart_height j 0 h0
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    simp only [comp_apply, map_zero, h2, K.chart_height j _ hx]
    rw [show (OpenPartialHomeomorph.ofSet (e.symm ⁻¹' _) (hopen.preimage e.symm.continuous)) x = x
      from rfl, h1]
    ring

/-- The critical points of a slab, over the interior of the filling. -/
private theorem slab_facts (hf : Canon.IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary)
    (h : Published2.Morse.IsHandleSlab (collarModel 3) f 2 a b) {p : W.Interior}
    (hp : Canon.IsCriticalPoint (𝓡 4) (f ∘ W.interiorIncl) p) :
    f (W.interiorIncl p) ≠ a ∧ f (W.interiorIncl p) ≠ b ∧
      (f (W.interiorIncl p) ∈ Ioo a b → hessianIndex (𝓡 4) (f ∘ W.interiorIncl) p = 2) := by
  have hc := (W.isCriticalPoint_interiorIncl_iff hf.isMorse.1 p).1 hp
  refine ⟨fun e ↦ h.not_isCriticalPoint _ (.inl e) hc, fun e ↦ h.not_isCriticalPoint _ (.inr e) hc,
    fun hI ↦ ?_⟩
  rw [hessianIndex_comp_isLocalDiffeomorphAt (W.isLocalDiffeomorph_interiorIncl p)
    (W.isInteriorPoint_interiorIncl p) ((hf.isMorse.1 _).of_le (by norm_cast)) hc,
    hessianIndex_eq_morseIndexB f (W.isInteriorPoint_interiorIncl p)]
  exact h.morseIndexB_eq _ hI hc

/-- Over a slab of handles of index two there is a gradient-like field along which every orbit into
a critical point of the slab comes from the lower level. -/
private theorem exists_field (hf : Canon.IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary)
    (h : Published2.Morse.IsHandleSlab (collarModel 3) f 2 a b) :
    ∃ V φ, IsGradientLike (n := 4) (f ∘ W.interiorIncl) V ∧ IsFlowOf φ V ∧
      ∀ p, Canon.IsCriticalPoint (𝓡 4) (f ∘ W.interiorIncl) p → f (W.interiorIncl p) ∈ Ioo a b →
        DescendsOff (f ∘ W.interiorIncl) φ a ∅ p := by
  have hF := W.isMorseFunction_comp_interiorIncl hf.isMorse
  have hchart : ∀ p, Canon.IsCriticalPoint (𝓡 4) (f ∘ W.interiorIncl) p →
      ∃ i ≤ 4, ∃ χ, IsMorseChart (n := 4) (f ∘ W.interiorIncl) p i χ := fun p hp ↦ by
    obtain ⟨i, χ, hi, hχ⟩ := exists_isMorseChart hF.1 (hF.2 p hp)
    exact ⟨i, hi, χ, hχ⟩
  obtain ⟨V, φ, hV, -⟩ := W.exists_isGradientLike_interior hf fun p hp ↦
    let ⟨i, _, χ, hχ⟩ := hchart p hp
    ⟨i, χ, hχ⟩
  obtain ⟨V', φ', hV', hφ', hdesc, -⟩ := exists_isGradientLike_descendsOff hF (top := 1) (b := b)
    (fun x ↦ (hf.mem_Icc _).2.lt_of_ne fun h ↦ by
      have hb : W.interiorIncl x ∈ (collarModel 3).boundary W.carrier := by
        rw [hf.boundary_eq, empty_union, ← hf.preimage_one]; exact h
      exact ((collarModel 3).disjoint_interior_boundary).le_bot
        ⟨W.isInteriorPoint_interiorIncl x, hb⟩)
    (fun c hc ↦ Bordism.isCompact_interior_sublevel hf hc)
    (Bordism.finite_criticalPoints_interior hf)
    (fun x hx y hy h ↦ W.isOpenEmbedding_interiorIncl.injective
      (hf.injOn_criticalPoints ((W.isCriticalPoint_interiorIncl_iff hf.isMorse.1 x).1 hx)
        ((W.isCriticalPoint_interiorIncl_iff hf.isMorse.1 y).1 hy) h))
    (fun x hx ↦ (slab_facts hf h hx).1)
    (fun x hx hI ↦ by
      obtain ⟨i, hi, χ, hχ⟩ := hchart x hx
      have h2 := (slab_facts hf h hx).2.2 hI
      rw [hχ.hessianIndex_eq hi ((hF.1 x).of_le (by norm_cast))] at h2
      exact ⟨by norm_num, χ, h2 ▸ hχ⟩)
    (Z := ∅) isClosed_empty
    ⟨∅, countable_empty, fun _ h ↦ h.elim, empty_subset _⟩ hV
  exact ⟨V', φ', hV', hφ', hdesc⟩

/-- The critical points of a slab of handles of index two, with oriented linear coordinates of the
field, in a compact band. -/
private theorem exists_band (hf : Canon.IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary)
    (h : Published2.Morse.IsHandleSlab (collarModel 3) f 2 a b) (h0 : 0 < a) (h1 : b < 1)
    {V : W.Interior → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → W.Interior → W.Interior}
    (hV : IsGradientLike (n := 4) (f ∘ W.interiorIncl) V) (hφ : IsFlowOf φ V)
    (hdesc : ∀ p, Canon.IsCriticalPoint (𝓡 4) (f ∘ W.interiorIncl) p →
      f (W.interiorIncl p) ∈ Ioo a b → DescendsOff (f ∘ W.interiorIncl) φ a ∅ p) :
    ∃ (k : ℕ) (S : Fin k → SaddleData (f ∘ W.interiorIncl) V) (lo hi : ℝ),
      IsSaddleBand (f ∘ W.interiorIncl) V φ S lo a b hi ∧ 0 < lo ∧ hi < 1 ∧
      ∀ i, IsPositiveTangentFrame W.interiorOrientation fun j ↦
        tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡 4) (S i).embed
          ⟨(0 : ℂ × ℂ), (![(Complex.I, 0), (1, 0), (0, 1), (0, Complex.I)] j : ℂ × ℂ)⟩ := by
  set F := f ∘ W.interiorIncl with hFdef
  have hF : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ F := hf.isMorse.1.comp W.contMDiff_interiorIncl
  have hfin := Bordism.finite_criticalPoints_interior (d := 3) hf
  set Cs := {p | Canon.IsCriticalPoint (𝓡 4) F p ∧ F p ∈ Ioo a b}
  have : Finite Cs := (hfin.subset fun p hp ↦ hp.1).to_subtype
  obtain ⟨k, ⟨enum⟩⟩ := Finite.exists_equiv_fin Cs
  choose S hS hSor using fun i : Fin k ↦ exists_saddleData W.interiorOrientation hV hF
    (enum.symm i).2.1 ((slab_facts hf h (enum.symm i).2.1).2.2 (enum.symm i).2.2)
  obtain ⟨ε, ⟨⟨hεa, hεb⟩, hεc⟩, hε⟩ : ∃ ε : ℝ, ((ε < a ∧ ε < 1 - b) ∧
      ∀ p ∈ {p | Canon.IsCriticalPoint (𝓡 4) F p}, ε < |F p - a| ∧ ε < |F p - b|) ∧ ε ∈ Ioi 0 :=
    ((eventually_nhdsWithin_of_eventually_nhds
      ((eventually_lt_nhds h0).and (eventually_lt_nhds (sub_pos.2 h1)))).and
      ((hfin.eventually_all (l := 𝓝[>] (0 : ℝ))).2 fun p hp ↦
        eventually_nhdsWithin_of_eventually_nhds
          ((eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 (slab_facts hf h hp).1))).and
          (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 (slab_facts hf h hp).2.1)))))).and
      self_mem_nhdsWithin |>.exists
  rw [mem_Ioi] at hε
  refine ⟨k, S, a - ε, b + ε,
    { gradientLike := hV
      isFlow := hφ
      contMDiff := hF
      lo_lt := by linarith
      lt_hi := by linarith
      isCompact_band := (Bordism.isCompact_interior_sublevel hf (by linarith)).of_isClosed_subset
        (isClosed_Icc.preimage hF.continuous) fun x hx ↦ hx.2
      injOn_criticalPoints := fun p hp q hq he ↦ W.isOpenEmbedding_interiorIncl.injective
        (hf.injOn_criticalPoints ((W.isCriticalPoint_interiorIncl_iff hf.isMorse.1 p).1 hp)
          ((W.isCriticalPoint_interiorIncl_iff hf.isMorse.1 q).1 hq) he)
      injective_point := fun i j he ↦ enum.symm.injective
        (Subtype.ext (((hS i).symm.trans he).trans (hS j)))
      value_mem := fun i ↦ by rw [hS i]; exact (enum.symm i).2.2
      exists_eq_point := fun p hp hI ↦ ?_
      descending := fun i x hne hl ↦ ?_ }, by linarith, by linarith, hSor⟩
  · obtain ⟨h2, h3⟩ := hεc p hp
    rw [lt_abs] at h2 h3
    have hI' : F p ∈ Ioo a b := by
      constructor
      · rcases h2 with h2 | h2 <;> linarith [hI.1]
      · rcases h3 with h3 | h3 <;> linarith [hI.2]
    exact ⟨enum ⟨p, hp, hI'⟩, by rw [hS, enum.symm_apply_apply]⟩
  · rw [hS i] at hne hl
    obtain ⟨t, ht, -⟩ := hdesc _ (enum.symm i).2.1 (enum.symm i).2.2 x hne hl
    exact ⟨t, ht⟩

/-- A slab of handles of index two has middle handles. -/
private theorem nonempty_middleHandles
    (hf : Canon.IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary)
    (h : Published2.Morse.IsHandleSlab (collarModel 3) f 2 a b) (h0 : 0 < a) (h1 : b < 1)
    (hι : W.IsRegularLevel f a ι) (hι' : W.IsRegularLevel f b ι') :
    Nonempty (W.MiddleHandles f a b ι ι') := by
  have hfc := hf.isMorse.1
  set F := f ∘ W.interiorIncl
  obtain ⟨V, φ, hV, hφ, hdesc⟩ := exists_field hf h
  obtain ⟨k, S, lo, hi, B, hlo, hhi, hSor⟩ := exists_band hf h h0 h1 hV hφ hdesc
  set κ₀ := hι.lift with hκ₀
  set κ₁ := hι'.lift with hκ₁
  have hlev : ∀ y, F (κ₀ y) = a := hι.apply_eq
  have hlev' : ∀ y, F (κ₁ y) = b := hι'.apply_eq
  have hrange : range κ₀ = F ⁻¹' {a} :=
    Subset.antisymm (range_subset_iff.2 hlev) fun y hy ↦ hι.exists_lift_eq hy
  have hrange' : range κ₁ = F ⁻¹' {b} :=
    Subset.antisymm (range_subset_iff.2 hlev') fun y hy ↦ hι'.exists_lift_eq hy
  obtain ⟨e, δ, O, T, σ, C, w, hdisj, hT, hσ, hA, hC, hglue, -⟩ := B.exists_surgeryGluing
    h.lt hSor (hι.isFlowSlice_lift hfc hV) hι.isEmbedding_lift hrange
    (hι'.isFlowSlice_lift hfc hV) hι'.isEmbedding_lift hrange' isClosed_empty
    fun _ _ hz ↦ hz.elim
  have hg : ∀ i, IsOrientedSaddleChart W.interiorOrientation F δ lo hi (F (S i).point)
      ((S i).chart φ e) := fun i ↦ w.isOrientedSaddleChart B i (hSor i)
  have ha : a ∈ Ioo lo hi := ⟨B.lo_lt, h.lt.trans B.lt_hi⟩
  have hnA : ∀ y, y ∉ (⋃ i, coreCircle (T i)) → y ∉ saddleLimitSet φ S κ₀ atTop :=
    fun y hy ↦ hA ▸ hy
  have hAo : IsOpen (saddleLimitSet φ S κ₀ atTop)ᶜ := by
    rw [hA]
    refine @IsClosed.isOpen_compl _ _ _ (isClosed_iUnion_of_finite fun i ↦ ?_)
    exact (isCompact_range ((hglue.link.tube i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  have hloc : ∀ i, ∀ p ∈ saddleDomain δ lo hi (F (S i).point),
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (collarModel 3) ∞ (W.interiorIncl ∘ (S i).chart φ e) p :=
    fun i p hp ↦ ((hg i).isLocalDiffeomorphAt p hp).comp
      (K := collarModel 3) (P := W.carrier) (W.isLocalDiffeomorph_interiorIncl _)
  let orbit : N.carrier × ℝ → W.carrier := fun q ↦ W.interiorIncl (hitPoint F φ (κ₀ q.1, q.2))
  refine ⟨
    { count := k
      lo := lo
      hi := hi
      width := δ
      value := fun i ↦ F (S i).point
      chart := fun i ↦ W.interiorIncl ∘ (S i).chart φ e
      tube := T
      newTube := σ
      orbit := orbit
      climb := C
      lo_lt := B.lo_lt
      lt_hi := B.lt_hi
      lo_pos := hlo
      hi_lt_one := hhi
      width_pos := w.width_pos
      value_mem := B.value_mem
      chart_isLocalDiffeomorphAt := hloc
      chart_injOn := fun i ↦ W.isOpenEmbedding_interiorIncl.injective.comp_injOn (hg i).injOn
      chart_disjoint := fun i j h ↦ by
        simp only [image_comp]
        exact disjoint_image_of_injective W.isOpenEmbedding_interiorIncl.injective (hdisj h)
      chart_height := fun i ↦ (hg i).height
      chart_oriented := fun i p hp ↦ ?_
      orbit_height := fun y hy t ht ↦
        apply_hitPoint (B.mem_hitDomain_level h.lt.le (hlev y) (hnA y hy) ht)
      orbit_start := fun y hy ↦ by
        show W.interiorIncl (hitPoint F φ (κ₀ y, a)) = ι y
        rw [← hlev y, hV.hitPoint_self hφ B.contMDiff (hι.not_isCriticalPoint_lift hfc y)]
        rfl
      orbit_isLocalDiffeomorphAt := fun y hy t ht ↦
        (B.isLocalDiffeomorphAt_orbit h.lt.le (hι.isFlowSlice_lift hfc hV) hι.injective_lift hlev
          hAo (q := (y, t)) ⟨hnA y hy, ht⟩).comp (K := collarModel 3) (P := W.carrier)
          (W.isLocalDiffeomorph_interiorIncl _)
      orbit_injOn := hA ▸
        (W.isOpenEmbedding_interiorIncl.injective.comp_injOn
          (B.injOn_orbit h.lt.le hι.injective_lift hlev))
      orbit_image := ?_
      orbit_tube := fun i z v hv t ht ↦ congrArg W.interiorIncl (by
        show hitPoint F φ (κ₀ (T i (z, v)), t) = _
        rw [show κ₀ (T i (z, v)) = _ from hT i z v]
        exact w.hitPoint_saddlePoint B i z hv ha ht)
      tube_eq := fun i z v ↦ congrArg W.interiorIncl (hT i z v)
      newTube_eq := fun i u v ↦ congrArg W.interiorIncl (hσ i u v)
      climb_eq := fun y hy ↦ congrArg W.interiorIncl (hC y hy)
      gluing := hglue }⟩
  · refine (iff_of_eq (congrArg _ (funext fun j ↦ ?_))).1
      (IsOrientationPreserving.isPositiveTangentFrame W.isOrientationPreserving_interiorIncl
        ((hg i).oriented p hp))
    exact (tangentMap_comp_at _ (W.contMDiff_interiorIncl.mdifferentiable (by simp) _)
      (((hg i).isLocalDiffeomorphAt p hp).mdifferentiableAt (by simp))).symm
  · rw [← hA, show orbit = W.interiorIncl ∘ fun q : N.carrier × ℝ ↦
      hitPoint F φ (κ₀ q.1, q.2) from rfl, image_comp, w.image_orbit B h.lt.le hrange,
      image_sdiff W.isOpenEmbedding_interiorIncl.injective, image_iUnion]
    simp only [image_comp]
    congr 1
    refine Subset.antisymm (image_subset_iff.2 fun x hx ↦ hx) fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := W.range_interiorIncl.ge
      (Bordism.isInteriorPoint_of_lt_one hf ((show f x < hi from hx.2).trans hhi))
    exact ⟨y, hx, rfl⟩

/-- **The middle handles of a filling.**  Let `f` be an adapted Morse function on a filling, and let
`a < b` be values between `0` and `1` with regular levels, embedded by `ι` and `ι'`.  There are
middle handles between the two levels in the sense of the proofs exactly when the part of the
filling between them is officially a slab of handles of index two. -/
theorem nonempty_middleHandles_iff
    (hf : Canon.IsAdaptedMorseFunction (collarModel 3) f ∅ W.inBoundary) (h0 : 0 < a) (hab : a < b)
    (h1 : b < 1) (hι : W.IsRegularLevel f a ι) (hι' : W.IsRegularLevel f b ι') :
    Nonempty (W.MiddleHandles f a b ι ι') ↔
      Published2.Morse.IsHandleSlab (collarModel 3) f 2 a b := by
  refine ⟨fun ⟨K⟩ ↦ ?_, fun h ↦ nonempty_middleHandles hf h h0 h1 hι hι'⟩
  have hi : ∀ x, f x ∈ Ioo a b → (collarModel 3).IsInteriorPoint x := fun x hx ↦
    Bordism.isInteriorPoint_of_lt_one hf (hx.2.trans h1)
  exact
    { lt := hab
      isCompact := (isClosed_Icc.preimage hf.isMorse.1.continuous).isCompact
      contMDiffAt := fun x _ ↦ hf.isMorse.1 x
      isInteriorPoint := hi
      not_isCriticalPoint := fun x hx ↦ hx.elim (hι.regular x) (hι'.regular x)
      nondegenerate := fun x _ hc ↦ (isNondegenerateCriticalPoint_iff
        ((hf.isMorse.1 x).of_le (by norm_cast))).1 (hf.isMorse.2 x hc)
      morseIndexB_eq := fun x hx hc ↦ by
        obtain ⟨j, rfl⟩ := K.eq_chart_zero_of_isCriticalPoint hc hx
        rw [← hessianIndex_eq_morseIndexB f (hi _ hx)]
        exact hessianIndex_chart K hf.isMorse.1 j hc (hi _ hx) }

end Published2.Links.Morse
