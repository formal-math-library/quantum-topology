/-
Reglued 3-manifolds as crosswise gluings with mapping tori, as excision needs them.
-/
import Canon.Lemmas.BordismPresentation.Markings.Decomposition.Circles
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.BundleSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Direction
import Canon.Lemmas.Topology.MappingTorus.Restrict

/-!
# Regluing and excision

A marked manifold that is cut along its surface and glued again is made of the manifold and of a
mapping torus.  The curves of the two run in the same lines next to the surfaces.

## Main results

* `InstantonKnot.IsSmoothlyReglued.exists_excision`
-/

open scoped Manifold ContDiff
open Set Topology Function
open InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A stretched collar has the same middle. -/
theorem IsDual.stretch {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {θ : Y → ℂ}
    {u : S × ℝ → Y} (h : IsDual θ u) {a : ℝ → ℝ} (ha : Continuous a) (hm : StrictMono a)
    (h0 : a 0 = 0) : IsDual θ fun p => u (p.1, a p.2) where
  continuous := h.continuous
  norm_eq_one := h.norm_eq_one
  eq_one_iff y := by simpa only [h0] using h.eq_one_iff y
  im_pos p := by
    have h1 := ha.continuousWithinAt.tendsto_nhdsWithin (s := Ioi 0) (t := Ioi (a 0)) (x := 0)
      fun t ht => hm ht
    rw [h0] at h1
    exact h1.eventually (h.im_pos p)
  im_neg p := by
    have h1 := ha.continuousWithinAt.tendsto_nhdsWithin (s := Iio 0) (t := Iio (a 0)) (x := 0)
      fun t ht => hm ht
    rw [h0] at h1
    exact h1.eventually (h.im_neg p)

/-- The surface of a marked manifold is the image of the embedding `j`. -/
theorem Marked.isOddSurface {S : Type} [TopologicalSpace S] [CompactSpace S] {A : Marked} {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) {j : S → A.Y} (hj : Continuous j) (hj' : Injective j)
    (h : ∀ y, A.surface y = 1 ↔ y ∈ range j) : IsOddSurface A.curve A.surface g where
  contMDiff := A.contMDiff_surface
  norm_eq_one := A.norm_surface
  mfderiv_ne_zero y hy h0 := A.regular_surface y hy <| by
    ext v
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ => (2 * Real.pi)⁻¹ *
      (starRingEnd ℂ (A.surface y) * L (v 0)).im) h0).trans ?_
    change (2 * Real.pi)⁻¹ * (starRingEnd ℂ (A.surface y) * 0).im = 0
    simp
  isOfType := Surface.IsOfType.of_homeomorph hS <|
    (hj.isClosedEmbedding hj').isEmbedding.toHomeomorph.trans <|
      .setCongr (ext fun y => (h y).symm)
  isTransverseCurve := A.isTransverseCurve
  odd_ncard := A.odd_ncard

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {f : S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S}

section MappingTorus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M} {q : S × ℝ → M}

/-- Two points over fixed points of the diffeomorphism. -/
theorem apply_eq_iff_of_fixed (hq : Manifold3.IsMappingTorusMap oS f oM q) {p p' : S}
    (hp : f p = p) {t t' : ℝ} : q (p, t) = q (p', t') ↔ p' = p ∧ ∃ n : ℤ, t' = t + n := by
  have h (n : ℤ) : (f.toHomeomorph ^ n) p = p :=
    MappingTorusB.zpow_apply_of_semiconj (φ' := .refl Unit) (ι := fun _ => p) (fun _ => hp) n ()
  simp only [hq.apply_eq_iff, h, Prod.mk.injEq, exists_and_left]

/-- The height is dual to the fibre. -/
theorem isDual_of_height (hq : Manifold3.IsMappingTorusMap oS f oM q) {θ : M → ℂ}
    (hθ : Continuous θ) (h : ∀ p t, θ (q (p, t)) = Complex.exp (2 * Real.pi * t * .I)) :
    IsDual θ q := by
  have him : ∀ p (t : ℝ), (θ (q (p, t))).im = Real.sin (2 * Real.pi * t) := fun p t => by
    rw [h, ← Complex.exp_ofReal_mul_I_im]
    push_cast
    rfl
  refine ⟨hθ, fun y => ?_, fun y => ⟨fun hy => ?_, ?_⟩, fun p => ?_, fun p => ?_⟩
  · obtain ⟨⟨p, t⟩, rfl⟩ := hq.surjective y
    rw [h]
    exact_mod_cast Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t)
  · obtain ⟨⟨p, t⟩, rfl⟩ := hq.surjective y
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 ((h p t).symm.trans hy)
    have h1 : (t : ℂ) = n := by
      refine mul_right_cancel₀ (b := 2 * (Real.pi : ℂ) * .I) Complex.two_pi_I_ne_zero ?_
      rw [← hn]
      ring
    obtain rfl : t = n := by exact_mod_cast h1
    exact ⟨(f.toHomeomorph ^ (-n)) p, (hq.apply_eq_iff.2 ⟨-n, by simp⟩).symm⟩
  · rintro ⟨p, rfl⟩
    simp [h]
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
    rw [him]
    exact Real.sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity)
      (by nlinarith [ht.2, Real.pi_pos])
  · filter_upwards [Ioo_mem_nhdsLT (show (-(1 / 2) : ℝ) < 0 by norm_num)] with t ht
    rw [him]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [ht.2, Real.pi_pos])
      (by nlinarith [ht.1, Real.pi_pos])

/-- The line over a fixed point of the diffeomorphism is a circle. -/
theorem exists_circle_of_fixed (hq : Manifold3.IsMappingTorusMap oS f oM q) {p : S}
    (hp : f p = p) : ∃ δ : Circle → M, Continuous δ ∧ Injective δ ∧
      range δ = range fun t => q (p, t) := by
  have hπ := Real.two_pi_pos
  have key : ∀ s t : ℝ, q (p, s / (2 * Real.pi)) = q (p, t / (2 * Real.pi)) ↔
      Circle.exp s = Circle.exp t := fun s t => by
    rw [eq_comm, apply_eq_iff_of_fixed hq hp, Circle.exp_eq_exp]
    simp only [true_and]
    refine exists_congr fun n => ?_
    field_simp
  let δ : Circle → M := fun z => q (p, surjInv Circle.exp_surjective z / (2 * Real.pi))
  have hδ : δ ∘ Circle.exp = fun t => q (p, t / (2 * Real.pi)) :=
    funext fun t => (key _ _).2 (surjInv_eq _ _)
  refine ⟨δ, ?_, fun z w h => ?_, ?_⟩
  · rw [(Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff, hδ]
    exact hq.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop)
  · simpa only [surjInv_eq] using (key _ _).1 h
  · rw [← Circle.exp_surjective.range_comp, hδ]
    exact (Equiv.divRight₀ _ hπ.ne').surjective.range_comp fun t => q (p, t)

/-- The closed curve of a mapping torus runs straight over the points of `P`, up to a set `L` off
the fibre. -/
theorem apply_mem_image_iff (hq : Manifold3.IsMappingTorusMap oS f oM q) {P : Set S}
    (hfP : ∀ p ∈ P, f p = p) {L : Set (S × ℝ)} (hL : L ⊆ univ ×ˢ Ioo (1 / 4) (3 / 4)) (p : S)
    {t : ℝ} (ht : t ∈ Ioo (-(1 / 4) : ℝ) (5 / 4)) :
    q (p, t) ∈ q '' (P ×ˢ univ ∪ L) ↔ p ∈ P ∨ (p, t) ∈ L := by
  refine ⟨?_, fun hp => ⟨(p, t), hp.imp_left fun hp => ⟨hp, ⟨⟩⟩, rfl⟩⟩
  rintro ⟨⟨p', t'⟩, hp' | hp', e⟩
  · obtain ⟨rfl, -⟩ := (apply_eq_iff_of_fixed hq (hfP p' hp'.1)).1 e
    exact .inl hp'.1
  · have h5 := (hL hp').2
    refine .inr (eq_of_apply_eq hq (abs_lt.2 ?_) e ▸ hp')
    exact ⟨by linarith [ht.1, h5.2], by linarith [ht.2, h5.1]⟩

end MappingTorus

variable [CompactSpace S] {A B C : Marked} {u : S × ℝ → A.Y} {v : S × ℝ → B.Y} {Ψ : A.Y ≃ B.Y}
  {P : Set S} {g : ℕ}

/-- Two circles in a closed curve which meet are equal. -/
theorem range_eq_of_isTransverseCurve {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {θ : Y → ℂ} {w : Set Y}
    (h : IsTransverseCurve (𝓡 3) θ w) {c d : Circle → Y} (hc : Continuous c) (hc' : Injective c)
    (hcw : range c ⊆ w) (hd : Continuous d) (hd' : Injective d) (hdw : range d ⊆ w) {x y : Circle}
    (hxy : c x = d y) : range c = range d := by
  obtain ⟨n, e, he, hed, rfl, -⟩ := h
  have h1 := fun {c : Circle → Y} (hc : Continuous c) (hc' : Injective c) hcw =>
    BordismPresentation.Markings.exists_range_eq_of_subset_iUnion
      (fun i => (e i).contMDiff.continuous)
      (fun i => (he i).injective) hed hc hc' hcw
  obtain ⟨i, hi⟩ := h1 hc hc' hcw
  obtain ⟨j, hj⟩ := h1 hd hd' hdw
  obtain rfl : i = j := by_contra fun hij => disjoint_left.1 (hed hij)
    (hi ▸ mem_range_self x) (hj ▸ hxy ▸ mem_range_self y)
  rw [hi, hj]

/-- A manifold cut along a surface and glued again after `f` is made of the manifold and the mapping
torus of `f`. -/
theorem IsSmoothlyReglued.exists_excision (hS : Surface.IsOfType S g 0 0)
    (h : IsSmoothlyReglued A.orientation B.orientation u v f Ψ)
    (hu : (oS.prod Manifold3.realLine).Preserves A.orientation u) (hdu : IsDual A.surface u)
    (hdv : IsDual B.surface v) (hP : u ⁻¹' A.curve = P ×ˢ univ) (hfP : ∀ p ∈ P, f p = p)
    {q : S × ℝ → C.Y} (hq : Manifold3.IsMappingTorusMap oS f C.orientation q)
    (hC : ∀ p t, C.surface (q (p, t)) = Complex.exp (2 * Real.pi * t * .I)) {L : Set (S × ℝ)}
    (hL : L ⊆ univ ×ˢ Ioo (1 / 4) (3 / 4)) (hwC : C.curve = q '' (P ×ˢ univ ∪ L))
    (hwB : B.curve = Ψ '' A.curve ∪ v '' L) :
    ∃ E : Excision A C B, E.genus = g ∧ E.dualLeft = A.surface ∧ E.dualRight = C.surface ∧
      E.dual = B.surface ∧ (IsProduct S B.surface → IsProduct E.S E.dual) ∧
      ∀ {θ₁ : A.Y → ℂ} {θ₂ : C.Y → ℂ} {θ : B.Y → ℂ} {e : S → ℂ}, (∀ p t, θ₁ (u (p, t)) = e p) →
        (∀ p t, θ₂ (q (p, t)) = e p) → (∀ p t, θ (v (p, t)) = e p) →
          (∀ y ∉ range u, θ (Ψ y) = θ₁ y) → E.Fits θ₁ θ₂ θ := by
  obtain ⟨a, Φ, ha, had, ha0, has, hX, h1, h2, h3, h4⟩ := h.exists_isCrossGluing hu hq
  have ham : StrictMono a := strictMono_of_deriv_pos had
  have hui := h.isOpenEmbedding_source
  have hvi := h.isOpenEmbedding_target
  have hdq := isDual_of_height hq C.contMDiff_surface.continuous hC
  have hq0 : Continuous fun p => q (p, 0) :=
    hq.isLocalDiffeomorph.contMDiff.continuous.comp (.prodMk_left 0)
  have hq0' : Injective fun p => q (p, 0) := fun p p' e =>
    congrArg Prod.fst (eq_of_apply_eq hq (by simp) e)
  have hA1 : ∀ p t, u (p, t) ∈ A.curve ↔ p ∈ P := fun p t => by
    rw [← mem_preimage, hP, mem_prod, and_iff_left (mem_univ _)]
  have hL1 : ∀ {p t}, (p, t) ∈ L → 1 / 4 < t ∧ t < 3 / 4 := fun hp => (hL hp).2
  have hC1 : ∀ p, ∀ t ∈ Ioo (-(1 / 4) : ℝ) (5 / 4), q (p, t) ∈ C.curve ↔ p ∈ P ∨ (p, t) ∈ L :=
    fun p t ht => hwC ▸ apply_mem_image_iff hq hfP hL p ht
  have hΨ : ∀ p ∈ P, ∀ t, Ψ (u (p, t)) = v (p, t) := fun p hp t => by
    rcases le_or_gt t 0 with ht | ht
    · exact h.apply_of_nonpos p t ht
    · exact (h.apply_of_pos p t ht).trans (congrArg (fun p => v (p, t)) (hfP p hp))
  have hΨr : ∀ y, Ψ y ∈ range v → y ∈ range u := by
    rintro y ⟨⟨p, t⟩, hp⟩
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨_, Ψ.injective ((h.apply_of_nonpos p t ht).trans hp)⟩
    · refine ⟨(f.symm p, t), Ψ.injective ((h.apply_of_pos _ t ht).trans ?_)⟩
      exact (congrArg (fun p => v (p, t)) (f.apply_symm_apply p)).trans hp
  have hB1 : ∀ p t, v (p, t) ∈ B.curve ↔ p ∈ P ∨ (p, t) ∈ L := by
    refine fun p t => ⟨fun hp => ?_, fun hp => hwB ▸ ?_⟩
    · obtain ⟨y, hy, e⟩ | ⟨x, hx, e⟩ := hwB ▸ hp
      · obtain ⟨⟨p', t'⟩, rfl⟩ := hΨr y ⟨_, e.symm⟩
        have hp' := (hA1 _ _).1 hy
        rw [hΨ p' hp'] at e
        obtain rfl : p' = p := congrArg Prod.fst (hvi.injective e)
        exact .inl hp'
      · exact .inr (hvi.injective e ▸ hx)
    · exact hp.imp (fun hp => ⟨_, (hA1 _ _).2 hp, hΨ p hp t⟩) fun hp => ⟨_, hp, rfl⟩
  have hfP' : ∀ p, f p ∈ P ↔ p ∈ P := fun p =>
    ⟨fun hp => f.injective (hfP _ hp) ▸ hp, fun hp => (hfP p hp).symm ▸ hp⟩
  have hB2 : ∀ x, Φ x ∈ B.curve ↔ x ∈ Sum.inl '' A.curve ∪ Sum.inr '' C.curve := by
    rintro (y | y)
    · simp only [mem_union, Sum.inl_injective.mem_set_image, mem_image, reduceCtorEq, and_false,
        exists_false, or_false]
      by_cases hy : y ∈ range u
      · obtain ⟨⟨p, t⟩, rfl⟩ := hy
        rw [hA1]
        rcases le_or_gt t 0 with ht | ht
        · rw [h2 p t ht, hB1, or_iff_left fun hp => by linarith [hL1 hp]]
        · obtain ⟨s, hs⟩ := h3 p t ht
          rw [hs, hB1, hfP', or_iff_left fun hp => ?_]
          have h5 := hL1 hp
          exact Sum.inl_ne_inr <| Φ.injective <| hs.trans
            (h4 (f p) s ⟨by linarith, by linarith⟩).symm
      · rw [h1 y hy, hwB, mem_union, Ψ.injective.mem_set_image, or_iff_left]
        rintro ⟨x, -, hx⟩
        exact hy (hΨr y ⟨x, hx⟩)
    · simp only [mem_union, Sum.inr_injective.mem_set_image, mem_image, reduceCtorEq, and_false,
        exists_false, false_or]
      obtain ⟨p, t, ht, rfl⟩ := exists_mem_Ioc_apply_eq hq y
      rw [h4 p t ht, hB1, hC1 p t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hdir : ∃ (ε : A.Y → ℝ) (ε' : C.Y → ℝ), HasDirection A.curve A.surface ε ∧
      HasDirection C.curve C.surface ε' ∧ ∀ s, ε (u (s, a 0)) = ε' (q (s, a 0)) := by
    obtain ⟨ε, hε⟩ := exists_hasDirection A.contMDiff_surface A.isTransverseCurve
    let ε' : C.Y → ℝ := extend (fun p => q (p, 0)) (fun p => ε (u (p, 0))) 0
    have hε' : ∀ p, ε' (q (p, 0)) = ε (u (p, 0)) :=
      fun p => hq0'.extend_apply (fun p => ε (u (p, 0))) 0 p
    have hC0 : ∀ y ∈ C.curve, C.surface y = 1 → ∃ p ∈ P, q (p, 0) = y := fun y hy hy1 => by
      obtain ⟨p, rfl⟩ := (hdq.eq_one_iff y).1 hy1
      exact ⟨p, ((hC1 p 0 (by norm_num)).1 hy).resolve_right fun hp => by linarith [hL1 hp], rfl⟩
    refine ⟨ε, ε', hε, hasDirection_of_forall_eq C.contMDiff_surface C.isTransverseCurve
      (fun c hc hcw x y hx hy => ?_) fun y hy hy1 => ?_, fun s => by rw [ha0, hε']⟩
    · obtain ⟨p, hp, hpx⟩ := hC0 _ (hcw ⟨x, rfl⟩) hx
      obtain ⟨p', hp', hpy⟩ := hC0 _ (hcw ⟨y, rfl⟩) hy
      obtain ⟨δ, hδ, hδ', hδr⟩ := exists_circle_of_fixed hq (hfP p hp)
      obtain ⟨z, hz⟩ : q (p, 0) ∈ range δ := hδr ▸ ⟨0, rfl⟩
      have hδw : range δ ⊆ C.curve := by
        rw [hδr, hwC]
        rintro _ ⟨t, rfl⟩
        exact ⟨(p, t), .inl ⟨hp, ⟨⟩⟩, rfl⟩
      obtain ⟨t, ht⟩ : c y ∈ range fun t => q (p, t) := by
        rw [← hδr, ← range_eq_of_isTransverseCurve C.isTransverseCurve hc.continuous hc.injective
          hcw hδ hδ' hδw (hpx.symm.trans hz.symm)]
        exact ⟨y, rfl⟩
      obtain ⟨rfl, -⟩ := (apply_eq_iff_of_fixed hq (hfP p hp)).1 (ht.trans hpy.symm)
      exact hc.injective (hpx.symm.trans hpy)
    · obtain ⟨p, hp, rfl⟩ := hC0 y hy hy1
      rw [hε']
      exact hε.ne_zero ((hA1 _ _).2 hp) ((hdu.eq_one_iff _).2 ⟨p, rfl⟩)
  refine ⟨{
    S := S
    genus := g
    left := fun p => u (p.1, a p.2)
    right := fun p => q (p.1, a p.2)
    fst := fun p => v (p.1, a p.2)
    snd := fun p => v (f p.1, 1 + a p.2)
    glue := Φ
    isCrossGluing := hX
    dualLeft := A.surface
    dualRight := C.surface
    dual := B.surface
    isDual_left := hdu.stretch ha.continuous ham ha0
    isDual_right := hdq.stretch ha.continuous ham ha0
    isDual := hdv.stretch ha.continuous ham ha0
    isOddSurface_left := Marked.isOddSurface hS (hui.continuous.comp (.prodMk_left 0))
      (fun p p' e => congrArg Prod.fst (hui.injective e)) hdu.eq_one_iff
    isOddSurface_right := Marked.isOddSurface hS hq0 hq0' hdq.eq_one_iff
    isOddSurface := Marked.isOddSurface hS (hvi.continuous.comp (.prodMk_left 0))
      (fun p p' e => congrArg Prod.fst (hvi.injective e)) hdv.eq_one_iff
    exists_preimage_eq_prod := ⟨P, ?_, ?_⟩
    exists_hasDirection := hdir
    curve_eq := ?_ }, rfl, rfl, rfl, rfl, id, fun {θ₁ θ₂ θ e} k1 k2 k3 k4 => ⟨?_, ?_⟩⟩
  · ext ⟨p, t⟩
    simp [hA1]
  · ext ⟨p, t⟩
    have ht := abs_lt.1 (has t)
    rw [mem_preimage, hC1 p (a t) ⟨ht.1, by linarith⟩, or_iff_left fun hp => by linarith [hL1 hp]]
    simp
  · ext b
    obtain ⟨x, rfl⟩ := Φ.surjective b
    rw [hB2, Φ.injective.mem_set_image]
  · intro y _
    change θ (Φ (.inl y)) = θ₁ y
    by_cases hy : y ∈ range u
    · obtain ⟨⟨p, t⟩, rfl⟩ := hy
      rcases le_or_gt t 0 with ht | ht
      · rw [h2 p t ht, k1, k3]
      · obtain ⟨s, hs⟩ := h3 p t ht
        rw [hs, k1, k3, ← k2 p 0, ← hq.apply_apply_add_one, k2]
    · rw [h1 y hy, k4 y hy]
  · intro y _
    change θ (Φ (.inr y)) = θ₂ y
    obtain ⟨p, t, ht, rfl⟩ := exists_mem_Ioc_apply_eq hq y
    rw [h4 p t ht, k2, k3]

end FurtherProofs.InstantonKnot
