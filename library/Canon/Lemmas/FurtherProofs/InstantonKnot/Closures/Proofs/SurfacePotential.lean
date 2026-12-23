/-
Double covers that are trivial on the surface of a closure.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.FiniteTypeFoundations.Regluing.LoopCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Covers
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.Comparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Signs
import Canon.Lemmas.Surface.KernelCovering

/-!
# Double covers that are trivial on the surface of a closure

The surface of a closure and its product piece together have one more kind of loop than the surface,
through the product piece from the top to the bottom.  So a double cover that is trivial on the
surface is trivial near both, if it is multiplied with the double cover dual to the surface should
this be necessary.

## Main results

* `InstantonKnot.isTrivialNear_surface`
-/

open Set Topology Function Filter
open scoped Manifold ContDiff
open Sutured

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A double cover that is trivial on the circles in the image of a path-connected space is trivial
there. -/
theorem exists_potential_of_forall_circleLoop {X Z : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] [TopologicalSpace Z] (ρ : PathTransport Z ℤˣ) (f : C(X, Z))
    (h : ∀ c : C(Circle, Z), range c ⊆ range f →
      ρ.toFun (FundamentalGroup.circleLoop c) = 1) :
    ∃ σ : X → ℤˣ, ∀ (a b : X) (p : Path a b), ρ.toFun (p.map f.continuous) = σ a * σ b := by
  obtain ⟨x⟩ : Nonempty X := inferInstance
  let q (a : X) : Path x a := PathConnectedSpace.somePath x a
  refine ⟨fun a => ρ.toFun ((q a).map f.continuous), fun a b p => ?_⟩
  obtain ⟨c, -, hc⟩ := FiniteTypeFoundations.Regluing.exists_circleLoop_eq
    (((q a).trans p).trans (q b).symm)
  have h1 : ρ.toFun ((((q a).trans p).trans (q b).symm).map f.continuous) = 1 :=
    (ρ.toFun_congr _ _ fun t => congrArg f (hc t).symm).trans
      (h (f.comp c) (range_subset_iff.2 fun z => mem_range_self _))
  rw [Path.map_trans, Path.map_trans, ρ.map_trans, ρ.map_trans, ← Path.map_symm, ρ.toFun_symm,
    Int.units_inv_eq_self, mul_right_comm] at h1
  rw [eq_inv_of_mul_eq_one_right h1, Int.units_inv_eq_self]

/-- A path in the circle that leaves `1` downwards and comes back from above, once, has an angle
that decreases from `1` to `0`. -/
theorem exists_angle {p : unitInterval → ℂ} (hp : Continuous p) (h1 : ∀ t, ‖p t‖ = 1)
    (hp0 : p 0 = 1) (hp1 : p 1 = 1) (hne : ∀ t, t ≠ 0 → t ≠ 1 → p t ≠ 1)
    (hneg : ∀ᶠ t in 𝓝 0, t ≠ 0 → (p t).im < 0) (hpos : ∀ᶠ t in 𝓝 1, t ≠ 1 → 0 < (p t).im) :
    ∃ φ : unitInterval → ℝ, Continuous φ ∧ φ 0 = 1 ∧ φ 1 = 0 ∧
      ∀ t, p t = Complex.exp (2 * Real.pi * φ t * .I) := by
  let φ : unitInterval → ℝ := fun t =>
    if t = 1 then 0 else Complex.arg (-p t) / (2 * Real.pi) + 1 / 2
  have hφ : ∀ t, t ≠ 1 → φ t = Complex.arg (-p t) / (2 * Real.pi) + 1 / 2 := fun t ht => if_neg ht
  have hz : ∀ {t}, p t = 1 → (-p t).re < 0 ∧ (-p t).im = 0 := fun {t} h => by simp [h]
  refine ⟨φ, continuous_iff_continuousAt.2 fun t => ?_, ?_, if_pos rfl, fun t => ?_⟩
  · by_cases ht : t = 1
    · subst ht
      have h2 := (Complex.tendsto_arg_nhdsWithin_im_neg_of_re_neg_of_im_zero (hz hp1).1
        (hz hp1).2).comp (f := fun t => -p t) (x := 𝓝[≠] 1) (tendsto_nhdsWithin_iff.2
          ⟨hp.neg.continuousAt.mono_left nhdsWithin_le_nhds, ?_⟩)
      · have h3 := (h2.div_const (2 * Real.pi)).add_const (1 / 2)
        rw [show -Real.pi / (2 * Real.pi) + 1 / 2 = φ 1 by simp [φ]; field_simp; norm_num] at h3
        exact continuousAt_iff_punctured_nhds.2 (h3.congr' (eventually_of_mem self_mem_nhdsWithin
          fun t ht => (hφ t ht).symm))
      · filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with t ht ht'
        simpa using ht ht'
    · have hev : φ =ᶠ[𝓝 t] fun t => Complex.arg (-p t) / (2 * Real.pi) + 1 / 2 :=
        (isOpen_ne.eventually_mem ht).mono hφ
      refine (ContinuousAt.add_const (ContinuousAt.div_const ?_ _) _).congr hev.symm
      by_cases h0 : t = 0
      · subst h0
        refine (Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (hz hp0).1
          (hz hp0).2).tendsto.comp (f := fun t => -p t)
            (tendsto_nhdsWithin_iff.2 ⟨hp.neg.continuousAt, ?_⟩)
        filter_upwards [hneg] with t ht'
        by_cases h0 : t = 0
        · simp [h0, hp0]
        · simpa using (ht' h0).le
      · exact (Complex.continuousAt_arg (PropertyP.neg_mem_slitPlane (h1 t) (hne t h0 ht))).comp
          (f := fun t => -p t) hp.neg.continuousAt
  · rw [hφ 0 zero_ne_one, hp0, Complex.arg_neg_one]
    field_simp
    norm_num
  · by_cases ht : t = 1
    · simp [ht, hp1, φ]
    · have h2 := Complex.norm_mul_exp_arg_mul_I (-p t)
      rw [norm_neg, h1, Complex.ofReal_one, one_mul] at h2
      rw [hφ t ht, show (2 * Real.pi * (Complex.arg (-p t) / (2 * Real.pi) + 1 / 2 : ℝ) * .I : ℂ) =
        Complex.arg (-p t) * .I + Real.pi * .I by push_cast; field_simp, Complex.exp_add, h2,
        Complex.exp_pi_mul_I]
      ring

/-- A path in a disjoint union that begins in the first part stays there. -/
theorem exists_path_inl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {b : X ⊕ Y}
    (p : Path (.inl x) b) : ∃ (x' : X) (q : Path x x'), b = .inl x' ∧ ∀ t, p t = .inl (q t) := by
  have h : ∀ t, p t ∈ range (Sum.inl : X → X ⊕ Y) := fun t =>
    (isPreconnected_range p.continuous).subset_isClopen isClopen_range_inl
      ⟨_, mem_range_self 0, p.source.symm ▸ mem_range_self x⟩ (mem_range_self t)
  obtain ⟨x', rfl⟩ : b ∈ range (Sum.inl : X → X ⊕ Y) := p.target ▸ h 1
  have hr : Continuous (Sum.elim id fun _ => x : X ⊕ Y → X) :=
    continuous_id.sumElim continuous_const
  refine ⟨x', p.map hr, rfl, fun t => ?_⟩
  obtain ⟨z, hz⟩ := h t
  show p t = .inl (Sum.elim id (fun _ => x) (p t))
  rw [← hz]
  rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Z : Type} [TopologicalSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 3) Z} (D : γ.Closure oZ)

/-- The point of the surface on top of the point `y` of the auxiliary surface. -/
def topPoint : C(D.T, D.surface) where
  toFun y := ⟨D.inclT (⟨1, by norm_num⟩, y), .inr ⟨_, rfl, rfl⟩⟩
  continuous_toFun := by fun_prop

/-- The point of the surface beneath the point `y` of the auxiliary surface. -/
def bottomPoint : C(D.T, D.surface) where
  toFun y := ⟨D.inclT (⟨-1, by norm_num⟩, y), D.top_eq_bottom.superset (.inr ⟨_, rfl, rfl⟩)⟩
  continuous_toFun := by fun_prop

/-- The product piece slides to the top. -/
def slide : (D.inclT.comp ⟨fun p => (⟨1, by norm_num⟩, p.2), by fun_prop⟩).Homotopy D.inclT where
  toFun p := D.inclT (⟨1 + p.1 * (p.2.1 - 1), by
    have h := p.2.1.2
    constructor <;> nlinarith [p.1.2.1, p.1.2.2, h.1, h.2]⟩, p.2.2)
  continuous_toFun := by fun_prop
  map_zero_left p := by simp
  map_one_left p := by simp

/-- The product piece meets the surface in its top and its bottom. -/
theorem eq_or_eq_of_inclT_mem {t : Icc (-1 : ℝ) 1} {y : D.T} (h : D.inclT (t, y) ∈ D.surface) :
    (t : ℝ) = 1 ∨ (t : ℝ) = -1 := by
  refine or_iff_not_imp_right.2 fun ht => ?_
  rcases h with ⟨x, hx, hxy⟩ | ⟨⟨t', y'⟩, ht', h⟩
  · obtain ⟨i, z, -, rfl⟩ :=
      D.meet_plus x (disjoint_left.1 γ.disjoint_rPlus_rMinus hx) t ht y hxy
    exact le_antisymm t.2.2 ((γ.mem_rPlus_iff i _).1 hx)
  · have h1 : (t' : ℝ) = 1 := ht'
    have := D.injOn_inclT_plus (x₁ := (t', y')) (x₂ := (t, y))
      (show (t' : ℝ) ≠ -1 by rw [h1]; norm_num) ht h
    rw [← (Prod.mk.inj this).1, h1]

/-- A double cover is trivial near a set. -/
def IsTrivialNear {Z : Type*} [TopologicalSpace Z] (ρ : PathTransport Z ℤˣ) (K : Set Z) : Prop :=
  ∃ s : Z → ℤˣ, ∀ z ∈ K, ∃ N ∈ 𝓝 z, ∀ (x y : Z) (p : Path x y), (∀ t, p t ∈ N) →
    ρ.toFun p = s x * s y

variable {D} {ρ : PathTransport Z ℤˣ} {σ : D.surface → ℤˣ}
  (hσ : ∀ (a b : D.surface) (p : Path a b), ρ.toFun (p.map continuous_subtype_val) = σ a * σ b)

include hσ in
/-- A double cover that is trivial on the surface is trivial on the product piece. -/
theorem toFun_map_inclT {a b : Icc (-1 : ℝ) 1 × D.T} (p : Path a b) :
    ρ.toFun (p.map D.inclT.continuous) = σ (topPoint D a.2) * ρ.toFun ((slide D).evalAt a) *
      (σ (topPoint D b.2) * ρ.toFun ((slide D).evalAt b)) := by
  have h1 := congrArg (fun τ => PathTransport.toFun τ p) (ρ.comap_eq_gauge_of_homotopy (slide D))
  have h2 := hσ _ _ (p.map ((topPoint D).continuous.comp continuous_snd))
  rw [PathTransport.gauge_toFun, Int.units_inv_eq_self] at h1
  refine h1.trans ((congrArg (_ * · * _) ((ρ.toFun_congr _ _ fun t => rfl).trans h2)).trans ?_)
  ac_rfl

include hσ in
/-- The loops through the product piece have one value. -/
theorem exists_monodromy : ∃ ε : ℤˣ, ∀ y, σ (bottomPoint D y) =
    ε * (σ (topPoint D y) * ρ.toFun ((slide D).evalAt (⟨-1, by norm_num⟩, y))) := by
  have := D.isOfType.pathConnectedSpace
  obtain ⟨y₀⟩ : Nonempty D.T := inferInstance
  refine ⟨σ (bottomPoint D y₀) *
    (σ (topPoint D y₀) * ρ.toFun ((slide D).evalAt (⟨-1, by norm_num⟩, y₀))), fun y => ?_⟩
  let q := PathConnectedSpace.somePath y₀ y
  have h1 := toFun_map_inclT hσ (q.map (f := fun y => ((⟨-1, by norm_num⟩ : Icc (-1 : ℝ) 1), y))
    (by fun_prop))
  have h2 := hσ _ _ (q.map (bottomPoint D).continuous)
  have h3 := h2.symm.trans ((ρ.toFun_congr _ _ fun t => rfl).trans h1)
  rw [mul_assoc, ← h3, ← mul_assoc, Int.units_mul_self, one_mul]

variable [T2Space Z] [CompactSpace Z]

include hσ in
/-- A double cover that is trivial on the surface and on the loops through the product piece is
trivial near both. -/
theorem isTrivialNear_of_forall [LocallyPathConnectedSpace D.surface]
    (h : ∀ y, σ (bottomPoint D y) =
      σ (topPoint D y) * ρ.toFun ((slide D).evalAt (⟨-1, by norm_num⟩, y))) :
    IsTrivialNear ρ (D.surface ∪ range D.inclT) := by
  have := D.isOfType.locallyPathConnectedSpace
  have := D.isOfType.compactSpace
  have hc : D.dual ⁻¹' {1} = D.surface := Set.ext D.dual_eq_one
  have : CompactSpace D.surface := isCompact_iff_compactSpace.1
    (hc ▸ isClosed_singleton.preimage D.contMDiff_dual.continuous).isCompact
  have : LocallyPathConnectedSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).locallyPathConnectedSpace
  let τ : Icc (-1 : ℝ) 1 × D.T → ℤˣ := fun a => σ (topPoint D a.2) * ρ.toFun ((slide D).evalAt a)
  let f : C(D.surface ⊕ Icc (-1 : ℝ) 1 × D.T, Z) :=
    ⟨Sum.elim Subtype.val D.inclT, continuous_subtype_val.sumElim D.inclT.continuous⟩
  have hf1 : ∀ a b (p : Path a b),
      ρ.toFun (p.map f.continuous) = Sum.elim σ τ a * Sum.elim σ τ b := by
    rintro (a | a) b p
    · obtain ⟨b, q, rfl, hq⟩ := exists_path_inl p
      exact (ρ.toFun_congr _ (q.map continuous_subtype_val) fun t =>
        congrArg f (hq t)).trans (hσ a b q)
    · obtain ⟨b', q, hb, hq⟩ := exists_path_inl
        (show Path (.inl a : (Icc (-1 : ℝ) 1 × D.T) ⊕ D.surface) b.swap from
          p.map continuous_sum_swap)
      obtain rfl : b = .inr b' := Sum.swap_leftInverse.injective hb
      exact (ρ.toFun_congr _ (q.map D.inclT.continuous) fun t => congrArg f
        (Sum.swap_leftInverse.injective (a₂ := .inr (q t)) (hq t))).trans (toFun_map_inclT hσ q)
  have h1 : ∀ y, τ (⟨1, by norm_num⟩, y) = σ (topPoint D y) := fun y => by
    refine mul_eq_left.2 ((ρ.toFun_congr _ (.refl (topPoint D y : Z)) fun t => ?_).trans
      (ρ.map_refl _))
    show D.inclT (⟨1 + t * (1 - 1), _⟩, y) = D.inclT (⟨1, _⟩, y)
    simp only [sub_self, mul_zero, add_zero]
  have key : ∀ (a : D.surface) (b : Icc (-1 : ℝ) 1 × D.T), (a : Z) = D.inclT b → σ a = τ b := by
    rintro a ⟨⟨t, ht⟩, y⟩ hab
    rcases eq_or_eq_of_inclT_mem D (hab ▸ a.2) with h2 | h2
    · obtain rfl : t = 1 := h2
      rw [h1, show a = topPoint D y from Subtype.ext hab]
    · obtain rfl : t = -1 := h2
      exact (congrArg σ (Subtype.ext hab)).trans (h y)
  have hf2 : ∀ a b, f a = f b → Sum.elim σ τ a = Sum.elim σ τ b := by
    rintro (a | a) (b | b) hab
    · exact congrArg σ (Subtype.ext hab)
    · exact key a b hab
    · exact (key b a hab.symm).symm
    · by_cases hm : D.inclT a ∈ D.surface
      · exact (key ⟨_, hm⟩ a rfl).symm.trans (key ⟨_, hm⟩ b hab)
      · have hne : ∀ c, D.inclT c ∉ D.surface → (c.1 : ℝ) ≠ -1 := fun c hc h1 => hc
          (D.top_eq_bottom.superset (.inr ⟨c, h1, rfl⟩))
        exact congrArg τ (D.injOn_inclT_plus (hne a hm) (hne b (hab ▸ hm)) hab)
  obtain ⟨s, -, hs⟩ := exists_potential ρ f hf1 hf2
  refine ⟨s, fun z hz => hs z ?_⟩
  rwa [← Subtype.range_coe (s := D.surface), ← Sum.elim_range] at hz

/-- The double cover dual to the surface is not trivial on the loops through the product piece. -/
theorem toFun_slide (hb : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty) (i : Fin γ.numAnnuli)
    {δ : PathTransport Z ℤˣ} (hδ : ∀ (x y : Z) (p : Path x y) (φ : unitInterval → ℝ), Continuous φ →
      (∀ t, D.dual (p t) = Complex.exp (2 * Real.pi * φ t * .I)) →
        δ.toFun p = (-1) ^ (⌊φ 1⌋ - ⌊φ 0⌋)) (y : D.T) :
    δ.toFun ((slide D).evalAt (⟨-1, by norm_num⟩, y)) = -1 := by
  obtain ⟨f, g, h⟩ := exists_isHeight (GaugeAnalysis.Closure.tori_eq_empty_of_meets_annuli hb)
  obtain ⟨S, _, _, _, _, _, _, -, -, u, -, -, hu, hd, -⟩ := exists_closureCollar hb D
  let t (s : unitInterval) : Icc (-1 : ℝ) 1 := ⟨1 + s * (-1 - 1), by
    constructor <;> linarith [s.2.1, s.2.2]⟩
  have ht : Continuous t := by fun_prop
  have hD : Continuous fun s => D.dual (D.inclT (t s, y)) :=
    D.contMDiff_dual.continuous.comp (by fun_prop)
  have him := fun s (hs : D.inclT (t s, y) ∈ D.surface) =>
    (show Continuous fun s => D.inclT (t s, y) by fun_prop).continuousAt.eventually
      (eventually_im_dual h i D (.refl D.T) hu hd hs)
  have ht0 : ∀ s, (t s : ℝ) = 1 → s = 0 := fun s (hs : 1 + (s : ℝ) * (-1 - 1) = 1) =>
    Subtype.ext (show (s : ℝ) = 0 by linarith)
  have ht1 : ∀ s, (t s : ℝ) = -1 → s = 1 := fun s (hs : 1 + (s : ℝ) * (-1 - 1) = -1) =>
    Subtype.ext (show (s : ℝ) = 1 by linarith)
  have h0 : (t 0 : ℝ) = 1 := by simp [t]
  have h1 : (t 1 : ℝ) = -1 := by norm_num [t]
  have hm0 : D.inclT (t 0, y) ∈ D.surface := .inr ⟨_, h0, rfl⟩
  have hm1 : D.inclT (t 1, y) ∈ D.surface := D.top_eq_bottom.superset (.inr ⟨_, h1, rfl⟩)
  have hg : Continuous fun s => g (t s) := h.continuous'.comp (continuous_subtype_val.comp ht)
  have hneg : ∀ᶠ s in 𝓝 0, s ≠ 0 → (D.dual (D.inclT (t s, y))).im < 0 := by
    filter_upwards [him 0 hm0, hg.continuousAt.eventually (lt_mem_nhds (show 0 < g (t 0) by
      rw [(h.eq_one_iff' _ (t 0).2).2 h0]; exact one_pos))] with s h2 h3 hs
    exact (h2 (.inr (t s, y)) rfl).1 h3 fun h4 => hs (ht0 s ((h.eq_one_iff' _ (t s).2).1 h4))
  have hpos : ∀ᶠ s in 𝓝 1, s ≠ 1 → 0 < (D.dual (D.inclT (t s, y))).im := by
    filter_upwards [him 1 hm1, hg.continuousAt.eventually (gt_mem_nhds (show g (t 1) < 0 by
      rw [(h.eq_neg_one_iff' _ (t 1).2).2 h1]; norm_num))] with s h2 h3 hs
    exact (h2 (.inr (t s, y)) rfl).2 h3 fun h4 => hs (ht1 s ((h.eq_neg_one_iff' _ (t s).2).1 h4))
  obtain ⟨φ, hφ, hφ0, hφ1, hφe⟩ := exists_angle hD (fun s => D.norm_dual _)
    ((D.dual_eq_one _).2 hm0) ((D.dual_eq_one _).2 hm1) (fun s hs0 hs1 hs =>
      (eq_or_eq_of_inclT_mem D ((D.dual_eq_one _).1 hs)).elim (fun h => hs0 (ht0 s h))
        fun h => hs1 (ht1 s h)) hneg hpos
  rw [hδ _ _ ((slide D).evalAt (⟨-1, by norm_num⟩, y)) φ hφ hφe, hφ0, hφ1]
  simp

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] [T2Space Z]
  [CompactSpace Z] in
/-- A double cover that is trivial near all points is trivial on closed curves. -/
theorem IsTrivialNear.eq_one {w : Set Z} {ε : ℤˣ} (h : IsTrivialNear ρ univ) (hw : HasSign ρ w ε) :
    ε = 1 := by
  obtain ⟨s, hs⟩ := h
  choose N hN hNs using fun z => hs z (mem_univ z)
  have hpot : ρ.IsPotentialOn (⋃ z, interior (N z)) s :=
    PathTransport.IsPotentialOn.iUnion (fun z => isOpen_interior) fun z x y p hp => by
      rw [hNs z x y p fun t => interior_subset (hp t), Int.units_inv_eq_self]
  obtain ⟨n, c, -, -, -, rfl⟩ := hw
  refine Finset.prod_eq_one fun k _ => ?_
  rw [hpot _ fun t => mem_iUnion.2 ⟨_, mem_interior_iff_mem_nhds.2 (hN _)⟩, inv_mul_cancel]

/-- **Double covers that are trivial on the surface of a closure.**  Near the surface and the
product piece such a cover is trivial, or its product with the double cover dual to the surface is.
-/
theorem isTrivialNear_surface (hγ : γ.IsBalanced) {δ : PathTransport Z ℤˣ}
    (hδ : ∀ (x y : Z) (p : Path x y) (φ : unitInterval → ℝ), Continuous φ →
      (∀ t, D.dual (p t) = Complex.exp (2 * Real.pi * φ t * .I)) →
        δ.toFun p = (-1) ^ (⌊φ 1⌋ - ⌊φ 0⌋)) {w : Set Z} (hw : HasSign δ w (-1))
    (hρ : ∀ c : C(Circle, Z), range c ⊆ D.surface →
      ρ.toFun (FundamentalGroup.circleLoop c) = 1) :
    IsTrivialNear ρ (D.surface ∪ range D.inclT) ∨
      IsTrivialNear (ρ.mul δ) (D.surface ∪ range D.inclT) := by
  obtain ⟨S, _, _, _, _, _, _, -, -, u, -, -, hu, hd, -⟩ := exists_closureCollar hγ.2.2 D
  have hr : range (fun p : S => u (p, 0)) = D.surface :=
    Set.ext fun y => (hd.eq_one_iff y).symm.trans (D.dual_eq_one y)
  let e : S ≃ₜ D.surface := (hu.isEmbedding.comp (isEmbedding_prodMkLeft 0)).toHomeomorph.trans
    (.setCongr hr)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have := e.isQuotientMap.locallyPathConnectedSpace
  have := e.surjective.connectedSpace e.continuous
  have : PathConnectedSpace D.surface := .of_locallyPathConnectedSpace
  obtain ⟨σ, hσ⟩ := exists_potential_of_forall_circleLoop ρ
    (⟨Subtype.val, continuous_subtype_val⟩ : C(D.surface, Z)) fun c hc =>
      hρ c (hc.trans Subtype.range_coe.subset)
  have hδ1 : ∀ (a b : D.surface) (p : Path a b), δ.toFun (p.map continuous_subtype_val) = 1 :=
    fun a b p => by
      have h := hδ _ _ (p.map continuous_subtype_val) 0 continuous_const fun t => ?_
      · simpa using h
      · simp only [Pi.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
        exact (D.dual_eq_one _).2 (p t).2
  have hδ2 : ∀ y, δ.toFun ((slide D).evalAt (⟨-1, by norm_num⟩, y)) = -1 := by
    by_cases hi : Nonempty (Fin γ.numAnnuli)
    · exact toFun_slide hγ.2.2 hi.some hδ
    have hM : IsEmpty M := ⟨fun x => by
      obtain ⟨z, -, hz⟩ := hγ.1 x
      obtain ⟨z', -, hz'⟩ := hγ.2.2 z hz
      obtain ⟨i, -⟩ := mem_iUnion.1 hz'
      exact hi ⟨i⟩⟩
    obtain ⟨ε, hε⟩ := exists_monodromy (σ := 1) fun a b p => hδ1 a b p
    rcases Int.units_eq_one_or ε with rfl | rfl
    · have h := isTrivialNear_of_forall (σ := 1) (fun a b p => hδ1 a b p) fun y => by
        rw [hε, one_mul]
      rw [eq_univ_of_univ_subset (s := D.surface ∪ range D.inclT) ?_] at h
      · exact absurd (h.eq_one hw) (by decide)
      · rw [← D.cover, range_eq_empty, empty_union]
        exact subset_union_right
    · intro y
      have h := hε y
      rw [Pi.one_apply, Pi.one_apply, one_mul, neg_one_mul] at h
      exact neg_eq_iff_eq_neg.1 h.symm
  obtain ⟨ε, hε⟩ := exists_monodromy hσ
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact .inl (isTrivialNear_of_forall hσ fun y => by rw [hε, one_mul])
  · refine .inr (isTrivialNear_of_forall (σ := σ) (fun a b p => ?_) fun y => ?_)
    · rw [PathTransport.mul_toFun, hσ, hδ1, mul_one]
    · rw [PathTransport.mul_toFun, hδ2, hε]
      simp

end FurtherProofs.InstantonKnot
