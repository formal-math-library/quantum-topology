/-
The ends of a slab, and the slabs of a function on a bordism.
-/
import Canon.Lemmas.Bordism.RegularBicollar
import Canon.Lemmas.Links2.Bordism.Slab
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold

/-!
# The ends of a slab

The incoming end of the slab `f⁻¹ [a, b]` is the level set `f = a` and its outgoing end the level
set `f = b`.  The collars of a slab climb and descend.  A smooth function on a bordism has a slab
between any two regular levels.

## Main results

* `Published2.BordismSlab.IsSlab.preimage_left`, `Published2.BordismSlab.IsSlab.preimage_right`
* `Published2.BordismSlab.IsSlab.exists_isClimbingCollar`,
  `Published2.BordismSlab.IsSlab.exists_isDescendingCollar`
* `Published2.BordismSlab.exists_isSlab`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.BordismSlab

open BordismB Bordism Manifold

variable {m : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] {o : Manifold.Orientation (𝓡∂ (m + 1)) X}
  {A B : ClosedOrientedManifold m} {f : X → ℝ} {a b ε ε' : ℝ} {P : OrientedPiece o A B}

/-- At a local extremum of a function on a piece the value is not regular, unless the extremum is on
the boundary of the piece. -/
theorem mem_boundary_of_isLocalExtr {w : P.carrier}
    (h : IsRegularValue (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f (f (P.incl w)))
    (hw : IsLocalExtr (f ∘ P.incl) w) : w ∈ (𝓡∂ (m + 1)).boundary P.carrier := by
  refine ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint w).resolve_left fun hi => ?_
  obtain ⟨hd, hs⟩ := h _ rfl
  have hP := (P.isDomain_incl.2.1 w).mdifferentiableAt (by simp)
  have h0 := HalfSpace.mfderiv_eq_zero_of_isLocalExtr hi (hd.comp w hP) hw
  obtain ⟨v, hv⟩ := hs (1 : ℝ)
  obtain ⟨u, hu⟩ := (P.bijective_mfderiv_incl w).surjective v
  rw [mfderiv_comp w hd hP] at h0
  have h1 := congrArg (fun L => L u) h0
  change mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f (P.incl w)
    (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) P.incl w u) = (0 : ℝ) at h1
  rw [hu, hv] at h1
  exact (one_ne_zero : (1 : ℝ) ≠ 0) h1

/-- The values of the function on a slab. -/
theorem IsSlab.apply_mem_Icc (h : IsSlab f a b P) (w : P.carrier) : f (P.incl w) ∈ Icc a b :=
  h.range_incl.subset (mem_range_self w)

/-- The height of the incoming end. -/
theorem IsSlab.apply_inCollar_of_eq_zero (h : IsSlab f a b P) {p : EuclideanHalfSpace 1 × A.carrier}
    (hp : p.1.1 0 = 0) : f (P.incl (P.inCollar p)) = a := by
  obtain ⟨ε, hε, h1⟩ := h.apply_inCollar
  rw [h1 p (hp.trans_lt hε), hp, add_zero]

/-- The height of the outgoing end. -/
theorem IsSlab.apply_outCollar_of_eq_zero (h : IsSlab f a b P)
    {p : EuclideanHalfSpace 1 × B.carrier} (hp : p.1.1 0 = 0) :
    f (P.incl (P.outCollar p)) = b := by
  obtain ⟨ε, hε, h1⟩ := h.apply_outCollar
  rw [h1 p (hp.trans_lt hε), hp, sub_zero]

/-- The incoming end of a slab is the level set `f = a`. -/
theorem IsSlab.preimage_left (h : IsSlab f a b P) :
    {w | f (P.incl w) = a} = P.inCollar '' {p | p.1.1 0 = 0} := by
  ext w
  constructor
  · intro hw
    have hw' : f (P.incl w) = a := hw
    have h1 := mem_boundary_of_isLocalExtr (hw'.symm ▸ h.isRegularValue_left)
      (Or.inl (Eventually.of_forall fun v => hw'.le.trans (h.apply_mem_Icc v).1))
    rw [P.boundary_eq] at h1
    refine h1.resolve_right ?_
    rintro ⟨p, hp, rfl⟩
    exact h.lt.ne (hw'.symm.trans (h.apply_outCollar_of_eq_zero hp))
  · rintro ⟨p, hp, rfl⟩
    exact h.apply_inCollar_of_eq_zero hp

/-- The outgoing end of a slab is the level set `f = b`. -/
theorem IsSlab.preimage_right (h : IsSlab f a b P) :
    {w | f (P.incl w) = b} = P.outCollar '' {p | p.1.1 0 = 0} := by
  ext w
  constructor
  · intro hw
    have hw' : f (P.incl w) = b := hw
    have h1 := mem_boundary_of_isLocalExtr (hw'.symm ▸ h.isRegularValue_right)
      (Or.inr (Eventually.of_forall fun v => (h.apply_mem_Icc v).2.trans hw'.ge))
    rw [P.boundary_eq] at h1
    refine h1.resolve_left ?_
    rintro ⟨p, hp, rfl⟩
    exact h.lt.ne ((h.apply_inCollar_of_eq_zero hp).symm.trans hw')
  · rintro ⟨p, hp, rfl⟩
    exact h.apply_outCollar_of_eq_zero hp

/-- The points of a compact space where a function is close to its minimum lie near the points where
it is minimal. -/
theorem exists_forall_lt_mem {W : Type*} [TopologicalSpace W] [CompactSpace W] {g : W → ℝ}
    (hg : Continuous g) (ha : ∀ w, a ≤ g w) {U : Set W} (hU : IsOpen U) (h : ∀ w, g w = a → w ∈ U) :
    ∃ η : ℝ, 0 < η ∧ ∀ w, g w < a + η → w ∈ U := by
  rcases (Uᶜ).eq_empty_or_nonempty with h1 | h1
  · exact ⟨1, one_pos, fun w _ => by_contra fun hw => h1.subset hw⟩
  · obtain ⟨v, hv, hv'⟩ := hU.isClosed_compl.isCompact.exists_isMinOn h1 hg.continuousOn
    have h2 : a < g v := (ha v).lt_of_ne fun h3 => hv (h v h3.symm)
    exact ⟨g v - a, sub_pos.2 h2, fun w hw => by_contra fun h3 => by
      have h4 : g v ≤ g w := hv' h3
      linarith⟩

/-- A collar of the set of the minima of a function on a compact manifold climbs from this level,
when the function has unit speed on it near the minima. -/
theorem exists_isClimbingCollar_of_subset {W : Type} [TopologicalSpace W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) 1 W]
    {o' : Manifold.Orientation (𝓡∂ (m + 1)) W} {g : W → ℝ}
    {c : EuclideanHalfSpace 1 × A.carrier → W}
    (hg : Continuous g) (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (hi : Injective c) (hc' : (halfLine.prod A.orientation).Preserves o' c)
    (h1 : ∃ ε : ℝ, 0 < ε ∧ ∀ p, p.1.1 0 < ε → g (c p) = a + p.1.1 0) (ha : ∀ w, a ≤ g w)
    (h2 : {w | g w = a} ⊆ c '' {p | p.1.1 0 = 0}) : ∃ ε, IsClimbingCollar o' g a ε c := by
  obtain ⟨ε, hε, h1⟩ := h1
  obtain ⟨η, hη, h3⟩ := exists_forall_lt_mem hg ha (U := c '' {p | p.1.1 0 < ε})
    (hc.isOpenMap _ (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const))
    fun w hw => by
      obtain ⟨p, hp, rfl⟩ := h2 hw
      exact ⟨p, (hp.trans_lt hε : _ < ε), rfl⟩
  refine ⟨min ε η, lt_min hε hη, fun p _ => (hc p).contMDiffAt, fun p _ => hc' p, hi.injOn, ?_,
    fun p hp => h1 p (hp.trans_le (min_le_left _ _))⟩
  ext w
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' : p.1.1 0 < min ε η := hp
    exact ⟨ha _, (h1 p (hp'.trans_le (min_le_left _ _))).trans_lt (by linarith)⟩
  · intro hw
    have hw' : g w < a + min ε η := hw.2
    obtain ⟨p, hp, rfl⟩ := h3 w (hw'.trans_le (by linarith [min_le_right ε η]))
    rw [h1 p hp] at hw'
    exact ⟨p, (lt_of_add_lt_add_left hw' : _ < _), rfl⟩

/-- The incoming collar of a slab climbs from the level `a`. -/
theorem IsSlab.exists_isClimbingCollar (h : IsSlab f a b P) (hf : Continuous f) :
    ∃ ε, IsClimbingCollar P.orientation (f ∘ P.incl) a ε P.inCollar :=
  exists_isClimbingCollar_of_subset (hf.comp P.isDomain_incl.2.1.continuous)
    P.isLocalDiffeomorph_inCollar P.injective_inCollar P.preserves_inCollar h.apply_inCollar
    (fun w => (h.apply_mem_Icc w).1) h.preimage_left.subset

/-- The outgoing collar of a slab descends from the level `b`. -/
theorem IsSlab.exists_isDescendingCollar (h : IsSlab f a b P) (hf : Continuous f) :
    ∃ ε, IsDescendingCollar P.orientation (f ∘ P.incl) b ε P.outCollar := by
  obtain ⟨ε, hε, h1⟩ := h.apply_outCollar
  refine exists_isClimbingCollar_of_subset (hf.comp P.isDomain_incl.2.1.continuous).neg
    P.isLocalDiffeomorph_outCollar P.injective_outCollar P.reverses_outCollar
    ⟨ε, hε, fun p hp => ?_⟩ (fun w => neg_le_neg (h.apply_mem_Icc w).2)
    fun w hw => h.preimage_right.subset (neg_injective hw)
  exact (congrArg Neg.neg (h1 p hp)).trans (by ring)

/-- A regular level of a function on a bordism, strictly between two values that it takes only in
the interior, has a collar that climbs and a collar that descends. -/
theorem exists_collars_of_regular {M N : ClosedOrientedManifold m} (W : BordismB M N)
    {f : W.carrier → ℝ} (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) {u v c : ℝ}
    (hint : ∀ x, f x ∈ Ioo u v → (𝓡∂ (m + 1)).IsInteriorPoint x) (huc : u < c) (hcv : c < v)
    (hreg : ∀ x, f x = c → ¬ IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    ∃ (L : ClosedOrientedManifold m) (δ : ℝ) (φ ψ : EuclideanHalfSpace 1 × L.carrier → W.carrier),
      IsClimbingCollar W.orientation f c δ φ ∧ IsDescendingCollar W.orientation f c δ ψ := by
  obtain ⟨L, δ, β, hδ, -, -, hβ, hinj, ho, hfβ, hcov⟩ :=
    exists_bicollar_of_regular W hf hint huc hcv hreg
  have h1 : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ → |halfLineCoord p.1| < δ :=
    fun p hp => by rwa [abs_of_nonneg (halfLineCoord_nonneg p.1)]
  have h2 : ∀ p : EuclideanHalfSpace 1 × L.carrier, p.1.1 0 < δ → |-halfLineCoord p.1| < δ :=
    fun p hp => by rw [abs_neg]; exact h1 p hp
  have hc : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞
      fun p : EuclideanHalfSpace 1 × L.carrier => halfLineCoord p.1 :=
    contMDiff_halfLineCoord.comp contMDiff_fst
  refine ⟨L, δ, fun p => β (p.1.1 0, p.2), fun p => β (-(p.1.1 0), p.2), ⟨hδ, fun p hp => ?_,
    fun p hp => ?_, fun p hp q hq h => ?_, ?_, fun p hp => hfβ (_, p.2) (h1 p hp)⟩,
    hδ, fun p hp => ?_, fun p hp => ?_, fun p hp q hq h => ?_, ?_, fun p hp => ?_⟩
  · exact (hβ (_, p.2) (h1 p hp)).contMDiffAt.comp p (hc.prodMk contMDiff_snd p)
  · exact (ho (_, p.2) (h1 p hp)).halfCollar ((hβ (_, p.2) (h1 p hp)).mdifferentiableAt (by simp))
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hinj (h1 p hp) (h1 q hq) h)
    exact Prod.ext (halfLine_ext h3) h4
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p.1.1 0 < δ := hp
      have h3 : f (β (p.1.1 0, p.2)) = c + p.1.1 0 := hfβ (_, p.2) (h1 p hp)
      exact ⟨h3.ge.trans' (le_add_of_nonneg_right (halfLineCoord_nonneg p.1)),
        h3.trans_lt (by linarith)⟩
    · rintro ⟨h3, h4⟩
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := hcov x (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [hfβ _ ht] at h3 h4
      have ht' : (halfLineMk t).1 0 = t := halfLineCoord_mk_of_nonneg (by simpa using h3)
      exact ⟨(halfLineMk t, y), (ht'.trans_lt (lt_of_add_lt_add_left h4) : _ < _),
        congrArg (fun s => β (s, y)) ht'⟩
  · exact (hβ (_, p.2) (h2 p hp)).contMDiffAt.comp p (hc.neg.prodMk contMDiff_snd p)
  · exact (ho (_, p.2) (h2 p hp)).halfCollar_neg
      ((hβ (_, p.2) (h2 p hp)).mdifferentiableAt (by simp))
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hinj (h2 p hp) (h2 q hq) h)
    exact Prod.ext (halfLine_ext (neg_injective h3)) h4
  · ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p.1.1 0 < δ := hp
      have h3 : -f (β (-(p.1.1 0), p.2)) = -c + p.1.1 0 :=
        (congrArg Neg.neg (hfβ (_, p.2) (h2 p hp))).trans (by ring_nf; rfl)
      exact ⟨h3.ge.trans' (le_add_of_nonneg_right (halfLineCoord_nonneg p.1)),
        h3.trans_lt (by linarith)⟩
    · rintro ⟨h3, h4⟩
      obtain ⟨⟨t, y⟩, ht, rfl⟩ := hcov x (abs_lt.2 ⟨by linarith, by linarith⟩)
      have h5 : f (β (t, y)) = c + t := hfβ _ ht
      have ht' : (halfLineMk (-t)).1 0 = -t := halfLineCoord_mk_of_nonneg (by linarith)
      exact ⟨(halfLineMk (-t), y), (ht'.trans_lt (by linarith) : _ < _),
        congrArg (fun s => β (s, y)) (neg_eq_iff_eq_neg.2 ht')⟩
  · exact (congrArg Neg.neg (hfβ (_, p.2) (h2 p hp))).trans (by ring_nf; rfl)

/-- The part of a bordism between two regular levels of a function, strictly between two values that
it takes only in the interior, is a slab. -/
theorem exists_isSlab {M N : ClosedOrientedManifold m} (W : BordismB M N) {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) {u v : ℝ}
    (hint : ∀ x, f x ∈ Ioo u v → (𝓡∂ (m + 1)).IsInteriorPoint x) (hua : u < a) (hab : a < b)
    (hbv : b < v) (ha : ∀ x, f x = a → ¬ IsCriticalPoint (𝓡∂ (m + 1)) f x)
    (hb : ∀ x, f x = b → ¬ IsCriticalPoint (𝓡∂ (m + 1)) f x) :
    ∃ (A B : ClosedOrientedManifold m) (P : OrientedPiece W.orientation A B), IsSlab f a b P := by
  obtain ⟨A, δ, φ, -, hφ, -⟩ := exists_collars_of_regular W hf hint hua (hab.trans hbv) ha
  obtain ⟨B, δ', -, ψ, -, hψ⟩ := exists_collars_of_regular W hf hint (hua.trans hab) hbv hb
  obtain ⟨P, hP, -⟩ := exists_slab hf hab (isClosed_Icc.preimage hf.continuous).isCompact
    (fun x hx => hint x ⟨hua.trans hx.1, hx.2.trans hbv⟩) hφ hψ
  exact ⟨A, B, P, hP⟩

end Published2.BordismSlab
