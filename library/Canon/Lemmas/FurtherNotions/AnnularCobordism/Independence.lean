/-
Surfaces of revolution with different dots are linearly independent.
-/
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Bowls
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Evaluation
import Canon.Lemmas.FurtherNotions.AnnularCobordism.RevolutionSphere

/-!
# Surfaces of revolution with different dots

The surface of revolution of a picture without compact components is closed up by nested bowls to a
union of spheres, one for each component.  Its value is `1` if every sphere carries one dot and `0`
otherwise.  So the surfaces that differ in the components with a dot are linearly independent.

## Main definitions and results

* `FurtherNotions.AnnularCobordism.DottedSurface.closeUp`: a surface closed up by bowls.
* `FurtherNotions.AnnularCobordism.closing`: the functional that closes up and evaluates.
* `FurtherNotions.AnnularCobordism.exists_closing`: it tells on which components there are dots.
* `FurtherNotions.AnnularCobordism.linearIndependent_cls`: linear independence.
-/

open Set TopologicalSpace Function Filter
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.AnnularCobordism

variable {n m : ℕ} {k : Type*} [CommRing k]

/-- The surface between round curves, closed up by bowls below and above, which have dots at those
of their points on the axis that lie in `N`. -/
def DottedSurface.closeUp (W : DottedSurface (roundCurve n) (roundCurve m)) (N : Set (ℂ × ℝ)) :
    DottedSurface ((roundCurve 0).incl (le_top : annulus ≤ ⊤))
      ((roundCurve 0).incl (le_top : annulus ≤ ⊤)) :=
  ((bowls n (squeeze (1 / 4) 0 ⁻¹' N)).stack (W.incl le_top)).stack
    (bowls m (squeeze (-1 / 2) 1 ⁻¹' N)).reverse

/-- The point of the picture that corresponds to a point of the surface closed up by bowls. -/
def meridian (n m : ℕ) (q : ℂ × ℝ) : ℂ :=
  ⟨√(‖q.1‖ ^ 2 + depth n (4 * q.2) + depth m (2 - 2 * q.2)), max 0 (min 1 (4 * q.2 - 1))⟩

/-- The point of the picture depends continuously on the point of the closed surface. -/
theorem continuous_meridian : Continuous (meridian n m) := by
  have h1 : meridian n m = fun q : ℂ × ℝ =>
      (√(‖q.1‖ ^ 2 + depth n (4 * q.2) + depth m (2 - 2 * q.2)) : ℂ) +
        (max 0 (min 1 (4 * q.2 - 1)) : ℝ) * Complex.I := by
    ext q
    apply Complex.ext <;> simp [meridian]
  have h2 := (contDiff_depth (n := n)).continuous
  have h3 := (contDiff_depth (n := m)).continuous
  rw [h1]
  fun_prop

/-- A point lies on one of the bowls exactly if its radius, corrected by the depth at its level, is
one of the numbers `1, …, n`. -/
theorem mem_bowls_iff {E : Set (ℂ × ℝ)} {z : ℂ} {t : ℝ} : (z, t) ∈ (bowls n E).carrier ↔
    ∃ i < n, √(‖z‖ ^ 2 + depth n t) = i + 1 := by
  refine exists_congr fun i => and_congr_right fun _ => ?_
  rw [Real.sqrt_eq_iff_mul_self_eq (by have := depth_nonneg (n := n) (t := t); positivity)
    (by positivity), ← sq]
  rfl

/-- Points of the lower bowls correspond to lower ends of the picture. -/
theorem meridian_of_le {z : ℂ} {t : ℝ} (h : t ≤ 1 / 4) :
    meridian n m (z, t) = ⟨√(‖z‖ ^ 2 + depth n (4 * t)), 0⟩ := by
  rw [meridian, depth_of_ge (n := m) (by linarith), add_zero,
    max_eq_left ((min_le_right _ _).trans (by linarith))]

/-- Between the bowls a point corresponds to the point of the picture with its radius and its
rescaled level. -/
theorem meridian_of_mem_Icc {z : ℂ} {t : ℝ} (h : t ∈ Icc (1 / 4) (1 / 2)) :
    meridian n m (z, t) = ⟨‖z‖, 4 * t - 1⟩ := by
  rw [meridian, depth_of_ge (n := m) (by linarith [h.2]), depth_of_ge (n := n) (by linarith [h.1]),
    add_zero, add_zero, Real.sqrt_sq (norm_nonneg z), min_eq_right (by linarith [h.2]),
    max_eq_right (by linarith [h.1])]

/-- Points of the upper bowls correspond to upper ends of the picture. -/
theorem meridian_of_ge {z : ℂ} {t : ℝ} (h : 1 / 2 ≤ t) :
    meridian n m (z, t) = ⟨√(‖z‖ ^ 2 + depth m (2 - 2 * t)), 1⟩ := by
  rw [meridian, depth_of_ge (n := n) (by linarith), add_zero, min_eq_left (by linarith),
    max_eq_right zero_le_one]

variable {α : Picture n m} {W V : DottedSurface (roundCurve n) (roundCurve m)} {N : Set (ℂ × ℝ)}

/-- At the level `0` a picture has exactly the points with the radii `1, …, n`. -/
theorem Picture.mem_zero_iff (α : Picture n m) {r : ℝ} :
    (⟨r, 0⟩ : ℂ) ∈ α.carrier ↔ ∃ i < n, r = i + 1 := by
  obtain ⟨ε, hε, h⟩ := α.exists_collar
  exact (h ⟨r, 0⟩).1 hε

/-- At the level `1` a picture has exactly the points with the radii `1, …, m`. -/
theorem Picture.mem_one_iff (α : Picture n m) {r : ℝ} :
    (⟨r, 1⟩ : ℂ) ∈ α.carrier ↔ ∃ i < m, r = i + 1 := by
  obtain ⟨ε, hε, h⟩ := α.exists_collar
  exact (h ⟨r, 1⟩).2 (by show 1 - ε < 1; linarith)

/-- The surface closed up by bowls is described by the picture. -/
theorem mem_closeUp_iff (hW : W.carrier = revolve α.carrier) {q : ℂ × ℝ} :
    q ∈ (W.closeUp N).carrier ↔ meridian n m q ∈ α.carrier := by
  obtain ⟨z, t⟩ := q
  rcases le_total t (1 / 2) with h | h
  · rw [DottedSurface.closeUp, mem_stack_of_le _ _ h]
    rcases le_total t (1 / 4) with h' | h'
    · rw [mem_stack_of_le _ _ (by linarith), mem_bowls_iff, meridian_of_le h', α.mem_zero_iff,
        ← mul_assoc]
      norm_num
    · rw [mem_stack_of_ge _ _ (by linarith), meridian_of_mem_Icc ⟨h', h⟩, ← mul_assoc]
      norm_num
      exact Set.ext_iff.1 hW _
  · rw [DottedSurface.closeUp, mem_stack_of_ge _ _ h, meridian_of_ge h, α.mem_one_iff]
    refine (mem_bowls_iff (E := squeeze (-1 / 2) 1 ⁻¹' N)).trans ?_
    ring_nf

/-- The dots of the surface closed up by bowls. -/
theorem mem_dots_closeUp_iff {q : ℂ × ℝ} : q ∈ (W.closeUp N).dots ↔
    (q ∈ N ∧ q.1 = 0 ∧ q ∈ (W.closeUp N).carrier) ∨ q ∈ squeeze (1 / 4) (1 / 4) '' W.dots := by
  obtain ⟨z, t⟩ := q
  constructor
  · intro hq
    have hqc := ((W.closeUp N).dots_subset hq).1
    rcases hq with ⟨_, ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩, hq⟩ | ⟨b, hb, hq⟩
    · rw [squeeze_squeeze] at hq
      norm_num at hq
      refine Or.inl ⟨hq ▸ hb.1, ?_, hqc⟩
      rw [← hq]
      exact hb.2.1
    · rw [squeeze_squeeze] at hq
      norm_num at hq
      exact Or.inr ⟨b, hb, hq⟩
    · have h1 := hb.1
      rw [mem_preimage, squeeze_squeeze] at h1
      norm_num at h1
      refine Or.inl ⟨hq ▸ h1, ?_, hqc⟩
      rw [← hq]
      exact hb.2.1
  · rintro (⟨hN, hz, hq⟩ | ⟨p, hp, hq⟩)
    · obtain rfl : z = 0 := hz
      rcases le_total t (1 / 2) with h | h
      · have h1 := (mem_stack_of_le _ _ h).1 hq
        rcases le_total (2 * t) (1 / 2) with h' | h'
        · have h2 := (mem_stack_of_le _ _ h').1 h1
          refine Or.inl ⟨(0, 2 * t), Or.inl ⟨(0, 2 * (2 * t)), ⟨?_, rfl, h2⟩, ?_⟩, ?_⟩
          · have e : squeeze (1 / 4) 0 ((0 : ℂ), 2 * (2 * t)) = (0, t) :=
              Prod.ext rfl (by simp only [squeeze]; ring)
            rwa [mem_preimage, e]
          · exact Prod.ext rfl (by simp only [squeeze]; ring)
          · exact Prod.ext rfl (by simp only [squeeze]; ring)
        · have h2 : ((0 : ℂ), 2 * (2 * t) - 1) ∈ (W.incl (le_top : annulus ≤ ⊤)).carrier :=
            (mem_stack_of_ge _ _ h').1 h1
          obtain ⟨K, -, hK, hWK⟩ := W.exists_isCompact
          exact absurd rfl (hK (hWK h2).1)
      · have h1 := (mem_stack_of_ge _ _ h).1 hq
        refine Or.inr ⟨(0, 2 * t - 1), ⟨?_, rfl, h1⟩, ?_⟩
        · have e : squeeze (-1 / 2) 1 (squeeze (-1) 1 ((0 : ℂ), 2 * t - 1)) = (0, t) :=
            Prod.ext rfl (by simp only [squeeze]; ring)
          rwa [mem_preimage, e]
        · exact Prod.ext rfl (by simp only [squeeze]; ring)
    · refine Or.inl ⟨squeeze (1 / 2) (1 / 2) p, Or.inr ⟨p, hp, rfl⟩, ?_⟩
      rw [squeeze_squeeze, ← hq]
      norm_num

/-- The surface closed up by bowls has finitely many points on the axis. -/
theorem finite_axis_closeUp (hW : W.carrier = revolve α.carrier) :
    {t : ℝ | ((0 : ℂ), t) ∈ (W.closeUp N).carrier}.Finite := by
  refine ((W.closeUp univ).finite_dots.preimage (f := fun t : ℝ => ((0 : ℂ), t))
    (fun s _ t _ h => (Prod.mk.inj h).2)).subset fun t ht => ?_
  exact mem_dots_closeUp_iff.2
    (Or.inl ⟨mem_univ _, rfl, (mem_closeUp_iff hW).2 ((mem_closeUp_iff hW).1 ht)⟩)

/-- A component of a picture that is not compact leaves the slab. -/
theorem Picture.exists_mem_connectedComponentIn (α : Picture n m) {p : ℂ} (hp : p ∈ α.carrier)
    (h : ¬ IsCompact (connectedComponentIn α.carrier p)) :
    ∃ q ∈ connectedComponentIn α.carrier p, q.im ≤ 0 ∨ 1 ≤ q.im := by
  by_contra! h'
  obtain ⟨a, b, ha, hab⟩ := α.exists_bound
  refine h (((isCompact_Icc (a := a) (b := b)).reProdIm
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
      (isClosed_of_mem_pieces α.isClosed (mem_image_of_mem _ hp)) fun q hq => ?_)
  exact ⟨hab q (connectedComponentIn_subset _ _ hq), (h' q hq).1.le, (h' q hq).2.le⟩

/-- If the picture has no compact components, all components of the surface closed up by bowls meet
the axis. -/
theorem exists_mem_connectedComponentIn_closeUp (hW : W.carrier = revolve α.carrier)
    (hα : ∀ p ∈ α.carrier, ¬ IsCompact (connectedComponentIn α.carrier p))
    {x : ℂ × ℝ} (hx : x ∈ (W.closeUp N).carrier) :
    ∃ t : ℝ, ((0 : ℂ), t) ∈ connectedComponentIn (W.closeUp N).carrier x := by
  set X := (W.closeUp N).carrier
  have hX : ∀ q, q ∈ X ↔ meridian n m q ∈ α.carrier := fun q => mem_closeUp_iff hW
  -- a bowl meets the axis
  have key : ∀ {l i : ℕ} (c d : ℝ), i < l → (∀ q ∈ bowl l i, (q.1, c * min q.2 1 + d) ∈ X) →
      ∀ q ∈ bowl l i, ∃ t : ℝ, ((0 : ℂ), t) ∈ connectedComponentIn X (q.1, c * min q.2 1 + d) := by
    intro l i c d hi h q hq
    obtain ⟨t, ht⟩ := exists_mem_bowl hi
    refine ⟨_, ((isPreconnected_bowl l i).image (fun q => (q.1, c * min q.2 1 + d))
      (by fun_prop)).subset_connectedComponentIn ⟨q, hq, rfl⟩ ?_ ⟨_, ht, rfl⟩⟩
    rintro _ ⟨r, hr, rfl⟩
    exact h r hr
  have hmem : ∀ {l i : ℕ} {z : ℂ} {t : ℝ}, √(‖z‖ ^ 2 + depth l t) = i + 1 ↔ (z, t) ∈ bowl l i := by
    intro l i z t
    rw [Real.sqrt_eq_iff_mul_self_eq (by have := depth_nonneg (n := l) (t := t); positivity)
      (by positivity), ← sq]
    rfl
  have hmin : ∀ (l : ℕ) (t : ℝ), depth l (min t 1) = depth l t := fun l t => by
    rcases le_total t 1 with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, depth_of_ge (by norm_num), depth_of_ge (by linarith)]
  have hends : ∀ {z : ℂ} {t : ℝ}, (z, t) ∈ X → t ≤ 1 / 4 ∨ 1 / 2 ≤ t →
      ∃ s : ℝ, ((0 : ℂ), s) ∈ connectedComponentIn X (z, t) := by
    rintro z t hz (ht | ht)
    · rw [hX, meridian_of_le ht, α.mem_zero_iff] at hz
      obtain ⟨i, hi, hz⟩ := hz
      have h1 := key (1 / 4) 0 hi (fun q hq => ?_) _ (hmem.1 hz)
      · rwa [min_eq_left (by linarith), show 1 / 4 * (4 * t) + 0 = t by ring] at h1
      · rw [hX, meridian_of_le (by linarith [min_le_right q.2 1]), α.mem_zero_iff]
        refine ⟨i, hi, ?_⟩
        rw [show 4 * (1 / 4 * min q.2 1 + 0) = min q.2 1 by ring, hmin]
        exact hmem.2 hq
    · rw [hX, meridian_of_ge ht, α.mem_one_iff] at hz
      obtain ⟨i, hi, hz⟩ := hz
      have h1 := key (-1 / 2) 1 hi (fun q hq => ?_) _ (hmem.1 hz)
      · rwa [min_eq_left (by linarith), show -1 / 2 * (2 - 2 * t) + 1 = t by ring] at h1
      · rw [hX, meridian_of_ge (by linarith [min_le_right q.2 1]), α.mem_one_iff]
        refine ⟨i, hi, ?_⟩
        rw [show 2 - 2 * (-1 / 2 * min q.2 1 + 1) = min q.2 1 by ring, hmin]
        exact hmem.2 hq
  obtain ⟨z, t⟩ := x
  by_cases ht : t ≤ 1 / 4 ∨ 1 / 2 ≤ t
  · exact hends hx ht
  rw [not_or, not_le, not_le] at ht
  have hm := meridian_of_mem_Icc (n := n) (m := m) (z := z) ⟨ht.1.le, ht.2.le⟩
  have hp : (⟨‖z‖, 4 * t - 1⟩ : ℂ) ∈ α.carrier := hm ▸ (hX _).1 hx
  obtain ⟨q, hq, hqe⟩ := α.exists_mem_connectedComponentIn hp (hα _ hp)
  -- the picture is pushed into the surface
  let R : ℂ → ℂ × ℝ := fun p => (p.re, (1 + max 0 (min 1 p.im)) / 4)
  have hR : MapsTo R α.carrier X := by
    intro p hp
    obtain ⟨a, b, ha, hab⟩ := α.exists_bound
    obtain ⟨ε, hε, hcol⟩ := α.exists_collar
    have h0 : 0 ≤ p.re := ha.le.trans (hab p hp).1
    have h1 : max 0 (min 1 p.im) ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    rw [hX, meridian_of_mem_Icc ⟨by linarith [h1.1], by linarith [h1.2]⟩, Complex.norm_real,
      Real.norm_of_nonneg h0, mul_div_cancel₀ _ four_ne_zero, add_sub_cancel_left]
    rcases le_total p.im 0 with h2 | h2
    · rw [max_eq_left ((min_le_right _ _).trans h2), α.mem_zero_iff]
      exact ((hcol p).1 (by linarith)).1 hp
    · rcases le_total 1 p.im with h3 | h3
      · rw [min_eq_left h3, max_eq_right zero_le_one, α.mem_one_iff]
        exact ((hcol p).2 (by linarith)).1 hp
      · rwa [min_eq_right h3, max_eq_right h2]
  have hRc : Continuous R := by fun_prop
  have h1 : R q ∈ connectedComponentIn X (R ⟨‖z‖, 4 * t - 1⟩) :=
    (isPreconnected_connectedComponentIn.image R hRc.continuousOn).subset_connectedComponentIn
      ⟨_, mem_connectedComponentIn hp, rfl⟩
      ((image_mono (connectedComponentIn_subset _ _)).trans hR.image_subset) ⟨q, hq, rfl⟩
  have h2 : R ⟨‖z‖, 4 * t - 1⟩ ∈ connectedComponentIn X (z, t) := by
    have h3 : IsPreconnected (Metric.sphere (0 : ℂ) ‖z‖ ×ˢ {t}) :=
      (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 _).prod
        isPreconnected_singleton
    refine h3.subset_connectedComponentIn ⟨by simp, mem_singleton t⟩ ?_ ⟨by simp [R], ?_⟩
    · rintro ⟨v, s⟩ ⟨hv, rfl⟩
      rw [hX, meridian, mem_sphere_zero_iff_norm.1 hv]
      exact (hX _).1 hx
    · show (1 + max 0 (min 1 (4 * t - 1))) / 4 = t
      rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring
  rw [connectedComponentIn_eq h2, connectedComponentIn_eq h1]
  refine hends (hR (connectedComponentIn_subset _ _ hq)) (hqe.imp (fun h => ?_) fun h => ?_)
  · rw [max_eq_left ((min_le_right _ _).trans h)]
    norm_num
  · rw [min_eq_left h, max_eq_right zero_le_one]
    norm_num

/-- The union of no circles is empty. -/
theorem circles_zero : circles 0 = ∅ := by
  ext z
  simp [circles]

variable (k) in
/-- Closing up by bowls and evaluation. -/
def closing (n m : ℕ) (N : Set (ℂ × ℝ)) : Mor k (roundCurve n) (roundCurve m) →ₗ[k] k :=
  evaluation k circles_zero circles_zero ∘ₗ
    (comp _ _ _).flip (cls k (bowls m (squeeze (-1 / 2) 1 ⁻¹' N)).reverse) ∘ₗ
      comp _ _ _ (cls k (bowls n (squeeze (1 / 4) 0 ⁻¹' N))) ∘ₗ
        (isPlacement_incl (roundCurve n) (roundCurve m) (le_top : annulus ≤ ⊤)).map

/-- On the class of a dotted surface the closing functional is the value of the surface that is
closed up by bowls. -/
theorem closing_cls (W : DottedSurface (roundCurve n) (roundCurve m)) (N : Set (ℂ × ℝ)) :
    closing k n m N (cls k W) = dottedValue (W.closeUp N).carrier (W.closeUp N).dots := by
  simp only [closing, LinearMap.comp_apply, IsPlacement.map_cls, comp_cls, LinearMap.flip_apply]
  exact lift_cls _ _ _

/-- **The dual functional.**  If the picture has no compact components, then there is a functional
that tells on which components of its surface of revolution there are dots. -/
theorem exists_closing (hW : W.carrier = revolve α.carrier)
    (hα : ∀ p ∈ α.carrier, ¬ IsCompact (connectedComponentIn α.carrier p))
    (hd : ∀ p ∈ W.dots, ∀ q ∈ W.dots,
      profile q ∈ connectedComponentIn α.carrier (profile p) → p = q) :
    ∃ φ : Mor k (roundCurve n) (roundCurve m) →ₗ[k] k, φ (cls k W) = 1 ∧
      ∀ V : DottedSurface (roundCurve n) (roundCurve m), V.carrier = W.carrier →
        φ (cls k V) ≠ 0 →
          (∀ p ∈ V.dots, ∃ q ∈ W.dots, profile q ∈ connectedComponentIn α.carrier (profile p)) ∧
          ∀ p ∈ W.dots, ∃ q ∈ V.dots, profile q ∈ connectedComponentIn α.carrier (profile p) := by
  classical
  set X := meridian n m ⁻¹' α.carrier with hXdef
  let σ := squeeze (1 / 4) (1 / 4)
  have hX : ∀ {V : DottedSurface (roundCurve n) (roundCurve m)} {N}, V.carrier = W.carrier →
      (V.closeUp N).carrier = X := fun hV => by
    ext q
    exact mem_closeUp_iff (hV.trans hW)
  have hne : ∀ K ∈ pieces X, ∃ t : ℝ, ((0 : ℂ), t) ∈ K := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← hX (V := W) (N := ∅) rfl] at hx ⊢
    exact exists_mem_connectedComponentIn_closeUp hW hα hx
  choose! a ha using hne
  let N : Set (ℂ × ℝ) := {q | ∃ K ∈ pieces X, Disjoint K (σ '' W.dots) ∧ q = (0, a K)}
  -- the value of the surfaces closed up by bowls
  have hval : ∀ V : DottedSurface (roundCurve n) (roundCurve m), V.carrier = W.carrier →
      closing k n m N (cls k V) =
        if ∀ K ∈ pieces X, ((V.closeUp N).dots ∩ K).ncard = 1 then 1 else 0 := by
    intro V hV
    have hS : IsHypersurface X := hX hV ▸ (V.closeUp N).isSurfaceAt
    have hc : IsCompact X := hX hV ▸ (V.closeUp N).isCompact circles_zero circles_zero
    rw [closing_cls, hX hV, hS.dottedValue_of_revolution hc ?_ ?_ fun K hK => ⟨_, ha K hK⟩]
    · split_ifs <;> simp
    · intro z w t hzw hz
      simpa only [hXdef, mem_preimage, meridian, hzw] using hz
    · rw [← hX (N := N) hV]
      exact finite_axis_closeUp (hV.trans hW)
  have hpiece : ∀ {K K' : Set (ℂ × ℝ)} {x}, K ∈ pieces X → K' ∈ pieces X → x ∈ K → x ∈ K' →
      K = K' := by
    rintro _ _ x ⟨y, -, rfl⟩ ⟨y', -, rfl⟩ h h'
    exact (connectedComponentIn_eq h).trans (connectedComponentIn_eq h').symm
  have hdots : ∀ {V : DottedSurface (roundCurve n) (roundCurve m)} {q}, V.carrier = W.carrier →
      (q ∈ (V.closeUp N).dots ↔ q ∈ N ∨ q ∈ σ '' V.dots) := fun {V q} hV => by
    rw [mem_dots_closeUp_iff, hX hV]
    refine or_congr_left (and_iff_left_of_imp ?_)
    rintro ⟨K, hK, -, rfl⟩
    exact ⟨rfl, subset_of_mem_pieces hK (ha K hK)⟩
  have hσ : ∀ {V : DottedSurface (roundCurve n) (roundCurve m)} {p}, V.carrier = W.carrier →
      p ∈ V.dots → σ p ∈ X := fun {V p} hV hp => by
    rw [← hX (N := N) hV]
    exact ((V.closeUp N).dots_subset ((hdots hV).2 (Or.inr ⟨p, hp, rfl⟩))).1
  have hcomp : ∀ {K p q}, K ∈ pieces X → p.2 ∈ Ioo (0 : ℝ) 1 → q.2 ∈ Ioo (0 : ℝ) 1 → σ p ∈ K →
      σ q ∈ K → profile q ∈ connectedComponentIn α.carrier (profile p) := by
    intro K p q hK hp hq hpK hqK
    have hm : ∀ {p : ℂ × ℝ}, p.2 ∈ Ioo (0 : ℝ) 1 → meridian n m (σ p) = profile p := by
      intro p hp
      refine (meridian_of_mem_Icc ⟨by linarith [hp.1], by linarith [hp.2]⟩).trans ?_
      rw [profile]
      ring_nf
    rw [← hm hp, ← hm hq]
    refine IsPreconnected.subset_connectedComponentIn ?_ (mem_image_of_mem _ hpK)
      (image_subset_iff.2 (subset_of_mem_pieces hK)) (mem_image_of_mem _ hqK)
    obtain ⟨x, -, rfl⟩ := hK
    exact isPreconnected_connectedComponentIn.image _ continuous_meridian.continuousOn
  refine ⟨closing k n m N, ?_, fun V hV hφ => ?_⟩
  · rw [hval W rfl, if_pos]
    intro K hK
    rw [ncard_eq_one]
    by_cases h : Disjoint K (σ '' W.dots)
    · refine ⟨(0, a K), eq_singleton_iff_unique_mem.2
        ⟨⟨(hdots rfl).2 (Or.inl ⟨K, hK, h, rfl⟩), ha K hK⟩, ?_⟩⟩
      rintro q ⟨hq, hqK⟩
      rcases (hdots rfl).1 hq with ⟨K', hK', -, rfl⟩ | hq
      · rw [hpiece hK hK' hqK (ha K' hK')]
      · exact absurd hq (disjoint_left.1 h hqK)
    · obtain ⟨_, hpK, p, hp, rfl⟩ := not_disjoint_iff.1 h
      refine ⟨σ p, eq_singleton_iff_unique_mem.2
        ⟨⟨(hdots rfl).2 (Or.inr ⟨p, hp, rfl⟩), hpK⟩, ?_⟩⟩
      rintro q ⟨hq, hqK⟩
      rcases (hdots rfl).1 hq with ⟨K', hK', hd', rfl⟩ | ⟨q, hq', rfl⟩
      · rw [← hpiece hK hK' hqK (ha K' hK')] at hd'
        exact absurd hd' h
      · rw [hd p hp q hq' (hcomp hK (W.dots_subset hp).2.2 (W.dots_subset hq').2.2 hpK hqK)]
  · rw [hval V hV, ne_eq, ite_eq_right_iff, not_forall] at hφ
    obtain ⟨h1, -⟩ := hφ
    constructor
    · intro p hp
      have hK : connectedComponentIn X (σ p) ∈ pieces X := mem_image_of_mem _ (hσ hV hp)
      have hpK := mem_connectedComponentIn (hσ hV hp)
      by_contra! h
      have hdis : Disjoint (connectedComponentIn X (σ p)) (σ '' W.dots) := by
        rw [disjoint_right]
        rintro _ ⟨q, hq, rfl⟩ hqK
        exact h q hq (hcomp hK (V.dots_subset hp).2.2 (W.dots_subset hq).2.2 hpK hqK)
      obtain ⟨r, hr⟩ := ncard_eq_one.1 (h1 _ hK)
      have e1 : σ p = r := hr.le ⟨(hdots hV).2 (Or.inr ⟨p, hp, rfl⟩), hpK⟩
      have e2 : (0, a (connectedComponentIn X (σ p))) = r :=
        hr.le ⟨(hdots hV).2 (Or.inl ⟨_, hK, hdis, rfl⟩), ha _ hK⟩
      exact (V.dots_subset_slab hp).1 (congrArg Prod.fst (e1.trans e2.symm))
    · intro p hp
      have hK : connectedComponentIn X (σ p) ∈ pieces X := mem_image_of_mem _ (hσ rfl hp)
      have hpK := mem_connectedComponentIn (hσ rfl hp)
      obtain ⟨r, hr⟩ := ncard_eq_one.1 (h1 _ hK)
      obtain ⟨hrd, hrK⟩ := hr.ge (mem_singleton r)
      rcases (hdots hV).1 hrd with ⟨K', hK', hd', rfl⟩ | ⟨q, hq, rfl⟩
      · rw [← hpiece hK hK' hrK (ha K' hK')] at hd'
        exact absurd ⟨p, hp, rfl⟩ (disjoint_left.1 hd' hpK)
      · exact ⟨q, hq, hcomp hK (W.dots_subset hp).2.2 (V.dots_subset hq).2.2 hpK hrK⟩

/-- **Surfaces of revolution with different dots are linearly independent**, if the picture has no
compact components: no component carries two dots, and different surfaces have dots on different
components. -/
theorem linearIndependent_cls {ι : Type*}
    {W : ι → DottedSurface (roundCurve n) (roundCurve m)}
    (hW : ∀ i, (W i).carrier = revolve α.carrier)
    (hα : ∀ p ∈ α.carrier, ¬ IsCompact (connectedComponentIn α.carrier p))
    (hd : ∀ i, ∀ p ∈ (W i).dots, ∀ q ∈ (W i).dots,
      profile q ∈ connectedComponentIn α.carrier (profile p) → p = q)
    (hne : ∀ i j,
      (∀ p ∈ (W i).dots, ∃ q ∈ (W j).dots, profile q ∈ connectedComponentIn α.carrier (profile p)) →
      (∀ p ∈ (W j).dots, ∃ q ∈ (W i).dots, profile q ∈ connectedComponentIn α.carrier (profile p)) →
      i = j) :
    LinearIndependent k fun i => cls k (W i) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨φ, h1, h2⟩ := exists_closing (k := k) (hW i) hα (hd i)
  have := congrArg φ hg
  rw [map_sum, map_zero, Finset.sum_eq_single i ?_ fun h => absurd hi h, map_smul, h1,
    smul_eq_mul, mul_one] at this
  · exact this
  · intro j _ hji
    rw [map_smul, smul_eq_zero_of_right]
    by_contra h
    obtain ⟨h3, h4⟩ := h2 (W j) ((hW j).trans (hW i).symm) h
    exact hji (hne j i h3 h4)

end FurtherNotions.AnnularCobordism
