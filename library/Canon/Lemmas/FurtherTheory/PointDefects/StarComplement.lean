import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces
import Canon.Lemmas.DefectTQFT.Bord.LinkEmbedding
import Canon.Lemmas.DefectTQFT.Bord.Push
import Canon.Lemmas.DefectTQFT.Bord.Staircase

/-!
# What is left of a cone around the star of its apex

A complex subdivides a cone, linearly on simplices, with a vertex `p` at the apex whose star
misses the base.  Then the simplices without `p` form a cylinder on the link of `p`: the vertex
`3 v + j` of the cylinder sits on the ray from the apex through the vertex `v` of the link, for
`j = 0` at `v` and for `j = 2` in the base.  Up to positive factors these places are the images of
the vertices of the product of the link with an interval under one linear map, so everything about
them follows from the triangulation of the product.

## Main results

* `FurtherTheory.exists_iso_prism_of_isConeAt`: the isomorphism, the identity on the link.
* `FurtherTheory.PointDefects.rayPlace`: the places of the vertices of the cylinder.
-/

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Prebordism

noncomputable section

universe u

namespace FurtherTheory.PointDefects

section Weights

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {W : StratifiedComplex L c} {κ : ℕ → ℝ}

/-- Positive weights carry a point to one of the same open simplex. -/
theorem exists_reweight (hκ : ∀ v ∈ W.vertices, 0 < κ v) (y : W.Space) :
    ∃ (x : W.Space) (S : ℝ), 0 < S ∧ ∀ v, x.1 v = S * (κ v * y.1 v) := by
  have hy : ∀ v, 0 ≤ κ v * y.1 v := fun v => by
    by_cases hv : v ∈ W.vertexFinset
    · exact mul_nonneg (hκ v (mem_vertexFinset.1 hv)).le (y.2.1 v)
    · rw [y.2.2.1 v hv, mul_zero]
  have hS : 0 < ∑ v ∈ W.support y.1, κ v * y.1 v :=
    sum_pos (fun v hv => mul_pos (hκ v (mem_vertices_of_mem y.2.2.2.1 hv))
      ((y.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support y v).2 hv)))
      (nonempty_of_mem_faces y.2.2.2.1)
  refine ⟨⟨fun v => (∑ v ∈ W.support y.1, κ v * y.1 v)⁻¹ * (κ v * y.1 v),
    mem_points_of_mem_faces y.2.2.2.1 (fun v => mul_nonneg (inv_pos.2 hS).le (hy v))
      (fun v hv => ?_) ?_⟩, _, inv_pos.2 hS, fun v => rfl⟩
  · rw [eq_zero_of_support_subset y subset_rfl hv, mul_zero, mul_zero]
  · rw [← mul_sum, inv_mul_cancel₀ hS.ne']

variable {x y : W.Space} {S : ℝ}

theorem labelAt_eq_of_weights (hκ : ∀ v ∈ W.vertices, 0 < κ v) (hS : 0 < S)
    (h : ∀ v, x.1 v = S * (κ v * y.1 v)) : W.labelAt x = W.labelAt y := by
  rw [labelAt, labelAt]
  congr 1
  ext v
  simp only [mem_support, h]
  refine and_congr_right fun hv => ?_
  simp [hS.ne', (hκ v (mem_vertexFinset.1 hv)).ne']

theorem evalAt_eq_of_weights {V : Type*} [AddCommGroup V] [Module ℝ V]
    (h : ∀ v, x.1 v = S * (κ v * y.1 v)) {f f' : ℕ → V} (hf : ∀ v ∈ W.vertices, κ v • f v = f' v) :
    evalAt W f x = S • evalAt W f' y := by
  rw [evalAt, evalAt, smul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [h, ← hf v (mem_vertexFinset.1 hv), smul_smul, smul_smul]
  ring_nf

/-- The place of a point on a marked simplex. -/
theorem evalAt_eq_of_markPoint {V : Type*} [AddCommGroup V] [Module ℝ V] {f : ℕ → ℕ}
    {s : Finset ℕ} {w : ℕ → ℝ} (hs : ∀ v ∈ s, f v ∈ W.vertexFinset) (hx : x.1 = markPoint f s w)
    (h : ℕ → V) : evalAt W h x = ∑ v ∈ s, w v • h (f v) := by
  rw [evalAt, ← sum_fiberwise_of_maps_to hs]
  refine sum_congr rfl fun u _ => ?_
  rw [hx, markPoint, sum_smul]
  exact sum_congr rfl fun v hv => by rw [(mem_filter.1 hv).2]

/-- A coordinate that is nonnegative at the vertices vanishes at a point when it does at the
vertices of its simplex. -/
theorem evalAt_apply_eq_zero_iff {f : ℕ → ℕ → ℝ} {l : ℕ} (hf : ∀ v ∈ W.vertices, 0 ≤ f v l) :
    evalAt W f x l = 0 ↔ ∀ v ∈ W.support x.1, f v l = 0 := by
  rw [evalAt_eq_sum W f x (subset_vertexFinset x.2.2.2.1) subset_rfl, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [sum_eq_zero_iff_of_nonneg fun v hv =>
    mul_nonneg (x.2.1 v) (hf v (mem_vertices_of_mem x.2.2.2.1 hv))]
  exact forall₂_congr fun v hv => mul_eq_zero.trans
    (or_iff_right ((ne_zero_iff_mem_support x v).2 hv))

end Weights

section Chart

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {A P : StratifiedComplex L c} {g : ℕ → ℕ → ℝ}
  {C : A.Space ≃ₜ P.Space}

theorem sum_single_smul {p : ℕ} (hp : p ∈ A.vertices) (τ : ℝ) :
    ∑ v ∈ A.vertexFinset, Pi.single (M := fun _ => ℝ) p τ v • g v = τ • g p := by
  rw [sum_eq_single_of_mem p (mem_vertexFinset.2 hp) fun v _ hv => by
    rw [Pi.single_eq_of_ne hv, zero_smul], Pi.single_eq_same]

/-- A linear chart is injective on the cone over the complex. -/
theorem eq_of_sum_smul_eq (H : IsLinearChart A P g C) {α β : ℕ → ℝ} {s t : Finset ℕ}
    (hs : s ∈ A.faces) (ht : t ∈ A.faces) (hα : ∀ v, 0 ≤ α v) (hβ : ∀ v, 0 ≤ β v)
    (hαs : ∀ v ∉ s, α v = 0) (hβt : ∀ v ∉ t, β v = 0)
    (h : ∑ v ∈ A.vertexFinset, α v • g v = ∑ v ∈ A.vertexFinset, β v • g v) : α = β := by
  have hsum : ∀ γ : ℕ → ℝ, ∑ l ∈ P.vertexFinset, (∑ v ∈ A.vertexFinset, γ v • g v) l =
      ∑ v ∈ A.vertexFinset, γ v := fun γ => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    refine sum_congr rfl fun v hv => ?_
    rw [← mul_sum, (H.mem_points (mem_vertexFinset.1 hv)).2.2.2, mul_one]
  have h1 : ∑ v ∈ A.vertexFinset, α v = ∑ v ∈ A.vertexFinset, β v := by rw [← hsum, h, hsum]
  have hout : ∀ {γ : ℕ → ℝ} {r : Finset ℕ}, r ∈ A.faces → (∀ v ∉ r, γ v = 0) →
      ∑ v ∈ r, γ v = ∑ v ∈ A.vertexFinset, γ v := fun hr hγ =>
    sum_subset (subset_vertexFinset hr) fun v _ hv => hγ v hv
  rcases (sum_nonneg fun v _ => hα v : 0 ≤ ∑ v ∈ A.vertexFinset, α v).eq_or_lt' with h0 | h0
  · have hz : ∀ {γ : ℕ → ℝ} {r : Finset ℕ}, r ∈ A.faces → (∀ v, 0 ≤ γ v) → (∀ v ∉ r, γ v = 0) →
        ∑ v ∈ A.vertexFinset, γ v = 0 → γ = 0 := fun {γ r} hr hγ hγr hγ0 => funext fun v => by
      by_cases hv : v ∈ r
      · exact (sum_eq_zero_iff_of_nonneg fun v _ => hγ v).1 hγ0 v (subset_vertexFinset hr hv)
      · exact hγr v hv
    rw [hz hs hα hαs h0, hz ht hβ hβt (h1 ▸ h0)]
  · set m := ∑ v ∈ A.vertexFinset, α v
    have hpt : ∀ {γ : ℕ → ℝ} {r : Finset ℕ}, r ∈ A.faces → (∀ v, 0 ≤ γ v) → (∀ v ∉ r, γ v = 0) →
        ∑ v ∈ A.vertexFinset, γ v = m → m⁻¹ • γ ∈ A.points := fun {γ r} hr hγ hγr hγm =>
      mem_points_of_mem_faces hr (fun v => mul_nonneg (inv_pos.2 h0).le (hγ v))
        (fun v hv => by simp [hγr v hv])
        (by simp only [Pi.smul_apply, smul_eq_mul]
            rw [← mul_sum, hout hr hγr, hγm, inv_mul_cancel₀ h0.ne'])
    have e : (⟨_, hpt hs hα hαs rfl⟩ : A.Space) = ⟨_, hpt ht hβ hβt h1.symm⟩ :=
      H.injective_evalAt (by
        simp only [evalAt, Pi.smul_apply, smul_assoc]
        rw [← smul_sum, ← smul_sum, h])
    exact smul_right_injective _ (inv_pos.2 h0).ne' (congrArg Subtype.val e)

end Chart

section Cylinder

variable {n : ℕ} {D : DefectData.{u} n} {A P : StratifiedComplex D.Label 0} {g : ℕ → ℕ → ℝ}
  {C : A.Space ≃ₜ P.Space} {a p : ℕ}

/-- A point on the ray from the apex through the point of the link with the coordinates `y.1`, up
to a positive factor, the farther from the apex the larger `y.2` is. -/
def rayMap (A : StratifiedComplex D.Label 0) (g : ℕ → ℕ → ℝ) (a p : ℕ) :
    (ℕ → ℝ) × ℝ →ₗ[ℝ] (ℕ → ℝ) :=
  ∑ v ∈ A.vertexFinset, (g v a)⁻¹ • (LinearMap.proj v ∘ₗ LinearMap.fst ℝ _ _).smulRight (g v) -
    (LinearMap.snd ℝ _ _).smulRight (g p)

theorem rayMap_apply (y : (ℕ → ℝ) × ℝ) : rayMap A g a p y =
    ∑ v ∈ A.vertexFinset, (y.1 v / g v a) • g v - y.2 • g p := by
  simp [rayMap, LinearMap.sum_apply, smul_smul, div_eq_inv_mul]

/-- The sum of the coordinates of the image of a vertex of the cylinder under `rayMap`. -/
def rayWeight (g : ℕ → ℕ → ℝ) (a q : ℕ) : ℝ := (g (q / 3) a)⁻¹ - (q % 3 : ℕ) * ((1 - 0) / 2)

/-- The place of a vertex of the cylinder, on the ray through a vertex of the link. -/
def rayPlace (A : StratifiedComplex D.Label 0) (g : ℕ → ℕ → ℝ) (a p q : ℕ) : ℕ → ℝ :=
  (rayWeight g a q)⁻¹ • rayMap A g a p (prismPlace 0 1 q)

theorem rayMap_prismPlace {q : ℕ} (hq : q / 3 ∈ A.vertices) :
    rayMap A g a p (prismPlace 0 1 q) =
      (g (q / 3) a)⁻¹ • g (q / 3) - ((q % 3 : ℕ) * ((1 - 0) / 2) : ℝ) • g p := by
  rw [rayMap_apply, sum_eq_single_of_mem _ (mem_vertexFinset.2 hq)]
  · simp [prismPlace]
  · intro v _ hv
    simp [prismPlace, Pi.single_eq_of_ne hv]

variable (H : IsLinearChart A P g C) (ha : IsConeAt P a) (hp : p ∈ A.vertices)
  (hgp : g p = Pi.single a 1) (hg : ∀ v ∈ (A.link p).vertices, 0 < g v a)

include H ha hp hgp in
/-- A vertex of the link is not at the apex. -/
theorem apply_apex_lt_one {v : ℕ} (hv : v ∈ (A.link p).vertices) : g v a < 1 := by
  have hvA := vertices_link_subset hv
  have hpv : p ≠ v := fun h =>
    (mem_faces_link.1 (show {v} ∈ (A.link p).faces from hv)).1 (by simp [h])
  by_contra h1
  have hle := IsConeAt.apex_weight_le_one (a := a) (⟨_, H.mem_points hvA⟩ : P.Space)
  have he : g v = g p := by
    rw [hgp]
    funext l
    by_cases hl : l = a
    · rw [hl, Pi.single_eq_same]
      exact le_antisymm hle (not_lt.1 h1)
    · rw [Pi.single_eq_of_ne hl]
      exact ha.eq_zero_of_apex_eq_one ⟨_, H.mem_points hvA⟩ (le_antisymm hle (not_lt.1 h1)) hl
  have h := H.injective_evalAt (a₁ := ⟨_, single_mem_points hvA⟩) (a₂ := ⟨_, single_mem_points hp⟩)
    ((sum_single_smul hvA 1).trans ((congrArg ((1 : ℝ) • ·) he).trans (sum_single_smul hp 1).symm))
  simpa [Pi.single_eq_of_ne hpv] using congrFun (congrArg Subtype.val h) p

include H ha hp hgp hg in
theorem rayWeight_pos {q : ℕ} (hq : q / 3 ∈ (A.link p).vertices) : 0 < rayWeight g a q := by
  have h1 := (one_lt_inv₀ (hg _ hq)).2 (apply_apex_lt_one H ha hp hgp hq)
  have h2 : ((q % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : q % 3 ≤ 2)
  rw [rayWeight]
  linarith

/-- The coefficients of a combination of the vertex `p` and a point `z` of its link. -/
def starWeight (g : ℕ → ℕ → ℝ) (a p : ℕ) (z : ℕ → ℝ) (r τ : ℝ) (v : ℕ) : ℝ :=
  r * (z v / g v a) + Pi.single (M := fun _ => ℝ) p τ v

include hp in
theorem sum_starWeight (y : (ℕ → ℝ) × ℝ) (r τ : ℝ) :
    ∑ v ∈ A.vertexFinset, starWeight g a p y.1 r τ v • g v =
      r • rayMap A g a p y + (r * y.2 + τ) • g p := by
  simp only [starWeight, add_smul, sum_add_distrib, sum_single_smul hp, rayMap_apply, smul_sub,
    smul_sum, mul_smul]
  abel

include hg in
theorem div_apex_nonneg {z : ℕ → ℝ} (hz : z ∈ (A.link p).points) (v : ℕ) : 0 ≤ z v / g v a := by
  by_cases hv : v ∈ (A.link p).vertexFinset
  · exact div_nonneg (hz.1 v) (hg v (mem_vertexFinset.1 hv)).le
  · rw [hz.2.1 v hv, zero_div]

include hg in
theorem starWeight_nonneg {z : ℕ → ℝ} (hz : z ∈ (A.link p).points) {r τ : ℝ} (hr : 0 ≤ r)
    (hτ : 0 ≤ τ) (v : ℕ) : 0 ≤ starWeight g a p z r τ v := by
  refine add_nonneg (mul_nonneg hr (div_apex_nonneg hg hz v)) ?_
  by_cases hv : v = p
  · rw [hv, Pi.single_eq_same]; exact hτ
  · rw [Pi.single_eq_of_ne hv]

theorem starWeight_eq_zero (z : (A.link p).Space) {r τ : ℝ} {v : ℕ}
    (hv : v ∉ insert p ((A.link p).support z.1)) : starWeight g a p z.1 r τ v = 0 := by
  rw [mem_insert, not_or] at hv
  rw [starWeight, eq_zero_of_support_subset z subset_rfl hv.2, Pi.single_eq_of_ne hv.1]
  simp

theorem starWeight_apex (z : (A.link p).Space) (r τ : ℝ) : starWeight g a p z.1 r τ p = τ := by
  rw [starWeight, eq_zero_of_support_subset z subset_rfl (mem_faces_link.1 z.2.2.2.1).1]
  simp

include H ha hp hgp hg in
/-- The place of a point of the cylinder through the point with the other weights. -/
theorem evalAt_rayPlace {x y : (prism (A.link p).reverse).Space} {S : ℝ}
    (hx : ∀ q, x.1 q = S * (rayWeight g a q * y.1 q)) :
    evalAt _ (rayPlace A g a p) x = S • rayMap A g a p (evalAt _ (prismPlace 0 1) y) := by
  rw [evalAt_eq_of_weights hx (f := rayPlace A g a p)
    (f' := fun q => rayMap A g a p (prismPlace 0 1 q)) fun q hq =>
      smul_inv_smul₀ (rayWeight_pos H ha hp hgp hg (mem_vertices_prism.1 hq)).ne' _]
  simp [evalAt, map_sum]

include H ha hp hgp hg in
theorem exists_weights (x : (prism (A.link p).reverse).Space) :
    ∃ (y : (prism (A.link p).reverse).Space) (S : ℝ), 0 < S ∧
      ∀ q, x.1 q = S * (rayWeight g a q * y.1 q) := by
  have hκ : ∀ q ∈ (prism (A.link p).reverse).vertices, 0 < rayWeight g a q := fun q hq =>
    rayWeight_pos H ha hp hgp hg (mem_vertices_prism.1 hq)
  obtain ⟨y, S, hS, hy⟩ := exists_reweight (κ := fun q => (rayWeight g a q)⁻¹)
    (fun q hq => inv_pos.2 (hκ q hq)) x
  refine ⟨y, S⁻¹, inv_pos.2 hS, fun q => ?_⟩
  by_cases hq : q ∈ (prism (A.link p).reverse).vertexFinset
  · have := (hκ q (mem_vertexFinset.1 hq)).ne'
    rw [hy]
    field_simp
  · rw [x.2.2.1 q hq, y.2.2.1 q hq, mul_zero, mul_zero]

include H ha hp hgp hg in
theorem evalAt_rayPlace_injective :
    Function.Injective (evalAt (prism (A.link p).reverse) (rayPlace A g a p)) := by
  intro x x' he
  obtain ⟨y, S, hS, hx⟩ := exists_weights H ha hp hgp hg x
  obtain ⟨y', S', hS', hx'⟩ := exists_weights H ha hp hgp hg x'
  rw [evalAt_rayPlace H ha hp hgp hg hx, evalAt_rayPlace H ha hp hgp hg hx'] at he
  have hprod := isProduct_prism (M := (A.link p).reverse) zero_lt_one
  obtain ⟨hz, hσ⟩ := hprod.range_eq.subset (Set.mem_range_self y)
  obtain ⟨hz', hσ'⟩ := hprod.range_eq.subset (Set.mem_range_self y')
  set z := evalAt _ (prismPlace 0 1) y
  set z' := evalAt _ (prismPlace 0 1) y'
  change z.1 ∈ (A.link p).points at hz
  change z'.1 ∈ (A.link p).points at hz'
  have key := eq_of_sum_smul_eq H (α := starWeight g a p z.1 S (S' * z'.2))
    (β := starWeight g a p z'.1 S' (S * z.2)) (mem_faces_link.1 hz.2.2.1).2.2
    (mem_faces_link.1 hz'.2.2.1).2.2 (starWeight_nonneg hg hz hS.le (mul_nonneg hS'.le hσ'.1))
    (starWeight_nonneg hg hz' hS'.le (mul_nonneg hS.le hσ.1))
    (fun v hv => starWeight_eq_zero ⟨_, hz⟩ hv) (fun v hv => starWeight_eq_zero ⟨_, hz'⟩ hv) (by
      rw [sum_starWeight hp, sum_starWeight hp, he, add_comm (S * z.2)])
  have h2 : S' * z'.2 = S * z.2 := by
    have := congrFun key p
    rwa [starWeight_apex ⟨_, hz⟩, starWeight_apex ⟨_, hz'⟩] at this
  have h1 : ∀ v, S * z.1 v = S' * z'.1 v := fun v => by
    by_cases hv : v ∈ (A.link p).vertexFinset
    · have hg' := (hg v (mem_vertexFinset.1 hv)).ne'
      have := congrFun key v
      rw [starWeight, starWeight, h2, add_left_inj] at this
      field_simp at this
      exact this
    · rw [hz.2.1 v hv, hz'.2.1 v hv, mul_zero, mul_zero]
  have h3 : S = S' := by
    have := sum_congr (rfl : (A.link p).vertexFinset = _) fun v _ => h1 v
    rwa [← mul_sum, ← mul_sum, hz.2.2.2, hz'.2.2.2, mul_one, mul_one] at this
  subst h3
  have h4 : y = y' := hprod.injective (Prod.ext (funext fun v => mul_left_cancel₀ hS.ne' (h1 v))
    (mul_left_cancel₀ hS.ne' h2.symm))
  exact Subtype.ext (funext fun q => by rw [hx, hx', h4])

include hg in
theorem rayPlace_three_mul {v : ℕ} (hv : v ∈ (A.link p).vertices) :
    rayPlace A g a p (3 * v) = g v := by
  have h3 : 3 * v / 3 = v ∧ 3 * v % 3 = 0 := ⟨by omega, by omega⟩
  have hvA : 3 * v / 3 ∈ A.vertices := h3.1.symm ▸ vertices_link_subset hv
  rw [rayPlace, rayMap_prismPlace hvA, rayWeight, h3.1, h3.2, Nat.cast_zero, zero_mul, sub_zero,
    zero_smul, sub_zero, inv_smul_smul₀ (inv_ne_zero (hg v hv).ne')]

include hgp in
theorem rayPlace_apply_of_ne {q : ℕ} (hq : q / 3 ∈ (A.link p).vertices) {l : ℕ} (hl : l ≠ a) :
    rayPlace A g a p q l = (rayWeight g a q)⁻¹ * ((g (q / 3) a)⁻¹ * g (q / 3) l) := by
  rw [rayPlace, rayMap_prismPlace (vertices_link_subset hq), hgp]
  simp [Pi.single_eq_of_ne hl]

include hgp hg in
theorem rayPlace_apply_apex {q : ℕ} (hq : q / 3 ∈ (A.link p).vertices) :
    rayPlace A g a p q a = (rayWeight g a q)⁻¹ * (1 - (q % 3 : ℕ) / 2) := by
  have := (hg _ hq).ne'
  rw [rayPlace, rayMap_prismPlace (vertices_link_subset hq), hgp]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
  rw [inv_mul_cancel₀ this]
  ring

include H ha hp hgp hg in
theorem rayPlace_nonneg {q : ℕ} (hq : q / 3 ∈ (A.link p).vertices) (l : ℕ) :
    0 ≤ rayPlace A g a p q l := by
  have h1 := (rayWeight_pos H ha hp hgp hg hq).le
  by_cases hl : l = a
  · have h2 : ((q % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : q % 3 ≤ 2)
    rw [hl, rayPlace_apply_apex hgp hg hq]
    exact mul_nonneg (inv_nonneg.2 h1) (by linarith)
  · rw [rayPlace_apply_of_ne hgp hq hl]
    exact mul_nonneg (inv_nonneg.2 h1) (mul_nonneg (inv_nonneg.2 (hg _ hq).le)
      ((H.mem_points (vertices_link_subset hq)).1 l))

include H ha hp hgp hg in
theorem sum_rayPlace {q : ℕ} (hq : q / 3 ∈ (A.link p).vertices) :
    ∑ l ∈ P.vertexFinset, rayPlace A g a p q l = 1 := by
  have h1 := (rayWeight_pos H ha hp hgp hg hq).ne'
  simp only [rayPlace, rayMap_prismPlace (vertices_link_subset hq), Pi.smul_apply, Pi.sub_apply,
    smul_eq_mul]
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum,
    (H.mem_points (vertices_link_subset hq)).2.2.2, (H.mem_points hp).2.2.2, mul_one, mul_one]
  exact inv_mul_cancel₀ h1

include H ha hp hgp hg in
/-- A point of the cylinder sits at a point of the complex away from the vertex at the apex. -/
theorem exists_evalAt_eq_rayPlace (x : (prism (A.link p).reverse).Space) :
    ∃ x' : A.Space, x'.1 p = 0 ∧ evalAt A g x' = evalAt _ (rayPlace A g a p) x := by
  obtain ⟨y, S, hS, hx⟩ := exists_weights H ha hp hgp hg x
  obtain ⟨hz, hσ⟩ := (isProduct_prism (M := (A.link p).reverse) zero_lt_one).range_eq.subset
    (Set.mem_range_self y)
  have e := evalAt_rayPlace H ha hp hgp hg hx
  set z := evalAt _ (prismPlace 0 1) y
  change z.1 ∈ (A.link p).points at hz
  set Y := evalAt _ (rayPlace A g a p) x with hY
  have hmem : ∀ q ∈ (prism (A.link p).reverse).vertexFinset, q / 3 ∈ (A.link p).vertices :=
    fun q hq => mem_vertices_prism.1 (mem_vertexFinset.1 hq)
  have hf := (mem_faces_link.1 hz.2.2.1).2.2
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hf
  have hT := H.label_imageSimplex hi
  have hYP : Y ∈ P.points := by
    have hT' : imageSimplex P g (insert p ((A.link p).support z.1)) ∈ P.faces :=
      mem_faces.2 (by rw [hT]; rfl)
    have h0 : ∀ l ∉ imageSimplex P g (insert p ((A.link p).support z.1)), Y l = 0 := fun l hl => by
      rw [e, rayMap_apply, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, sum_eq_zero fun v _ => ?_,
        Pi.smul_apply, H.apply_eq_zero hf (mem_insert_self _ _) hl]
      · simp
      · by_cases hv : v ∈ (A.link p).support z.1
        · rw [Pi.smul_apply, H.apply_eq_zero hf (mem_insert_of_mem hv) hl, smul_zero]
        · rw [show z.1 v = 0 from eq_zero_of_support_subset ⟨_, hz⟩ subset_rfl hv, zero_div,
            zero_smul, Pi.zero_apply]
    refine mem_points_of_mem_faces hT' (fun l => ?_) h0 ?_
    · rw [hY, evalAt, Finset.sum_apply]
      exact sum_nonneg fun q hq => mul_nonneg (x.2.1 q)
        (rayPlace_nonneg H ha hp hgp hg (hmem q hq) l)
    · rw [sum_subset (subset_vertexFinset hT') fun l _ hl => h0 l hl, hY, evalAt]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [sum_comm, ← x.2.2.2.2]
      exact sum_congr rfl fun q hq => by
        rw [← mul_sum, sum_rayPlace H ha hp hgp hg (hmem q hq), mul_one]
  have hCY : evalAt A g (C.symm ⟨Y, hYP⟩) = Y := by rw [← H.eval, C.apply_symm_apply]
  refine ⟨C.symm ⟨Y, hYP⟩, ?_, hCY⟩
  set x' := C.symm ⟨Y, hYP⟩
  by_contra hne
  have hpos := (x'.2.1 p).lt_of_ne' hne
  have hpx : p ∈ A.support x'.1 := (ne_zero_iff_mem_support x' p).1 hne
  have h0 : 0 ≤ S * z.2 := mul_nonneg hS.le hσ.1
  have key := eq_of_sum_smul_eq H (α := x'.1 + Pi.single p (S * z.2))
    (β := starWeight g a p z.1 S 0) x'.2.2.2.1 hf (fun v => ?_)
    (starWeight_nonneg hg hz hS.le le_rfl) (fun v hv => ?_)
    (fun v hv => starWeight_eq_zero ⟨_, hz⟩ hv) ?_
  · have := congrFun key p
    rw [starWeight_apex ⟨_, hz⟩, Pi.add_apply, Pi.single_eq_same] at this
    linarith
  · by_cases hv : v = p
    · rw [hv, Pi.add_apply, Pi.single_eq_same]; linarith
    · rw [Pi.add_apply, Pi.single_eq_of_ne hv, add_zero]; exact x'.2.1 v
  · rw [Pi.add_apply, eq_zero_of_support_subset x' subset_rfl hv,
      Pi.single_eq_of_ne (ne_of_mem_of_not_mem hpx hv).symm, add_zero]
  · rw [sum_starWeight hp, add_zero, ← e, ← hCY, evalAt]
    simp only [Pi.add_apply, add_smul, sum_add_distrib, sum_single_smul hp]

include hgp hg in
/-- A point of the star other than its vertex lies over a point of the link. -/
theorem exists_link_rayMap (x : A.Space) (h0 : 0 < x.1 p) (h1 : x.1 p < 1) :
    ∃ z ∈ (A.link p).points, 0 < evalAt A g x a - x.1 p ∧ ∀ σ : ℝ,
      (evalAt A g x a - x.1 p) • rayMap A g a p (z, σ) =
        evalAt A g x - (x.1 p + (evalAt A g x a - x.1 p) * σ) • g p := by
  have hpx : p ∈ A.support x.1 := (ne_zero_iff_mem_support x p).1 h0.ne'
  have hsum := sum_eq_one A x (subset_vertexFinset x.2.2.2.1) subset_rfl
  have hev := evalAt_eq_sum A g x (subset_vertexFinset x.2.2.2.1) subset_rfl
  rw [← add_sum_erase _ _ hpx] at hsum hev
  set u := (A.support x.1).erase p
  have hune : u.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.1 h, sum_empty] at hsum
    linarith
  have hu : u ∈ (A.link p).faces :=
    mem_faces_link.2 ⟨notMem_erase _ _, hune, by rw [insert_erase hpx]; exact x.2.2.2.1⟩
  have hterm : ∀ v ∈ u, 0 < x.1 v * g v a := fun v hv =>
    mul_pos ((x.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support x v).2 (mem_of_mem_erase hv)))
      (hg v (mem_vertices_of_mem hu hv))
  have hZ : evalAt A g x a - x.1 p = ∑ v ∈ u, x.1 v * g v a := by
    rw [hev, hgp]
    simp
  have hZ0 : 0 < evalAt A g x a - x.1 p := hZ ▸ sum_pos hterm hune
  set Z := evalAt A g x a - x.1 p
  refine ⟨fun v => if v ∈ u then x.1 v * g v a / Z else 0, mem_points_of_mem_faces hu
    (fun v => by split_ifs with h <;>
      first | exact div_nonneg (hterm v h).le hZ0.le | exact le_rfl)
    (fun v hv => if_neg hv)
    ((sum_congr rfl fun v hv => if_pos hv).trans (by
      rw [← Finset.sum_div, ← hZ, div_self hZ0.ne'])), hZ0, fun σ => ?_⟩
  have huA : u ⊆ A.vertexFinset := (erase_subset _ _).trans (subset_vertexFinset x.2.2.2.1)
  rw [rayMap_apply, smul_sub, ← sum_subset huA fun v _ hv => by
    simp only [if_neg hv, zero_div, zero_smul], hev, smul_sum, sum_congr rfl fun v hv => ?_,
    add_smul, smul_smul]
  · abel_nf
  · have := (hg v (mem_vertices_of_mem hu hv)).ne'
    simp only [if_pos hv]
    rw [smul_smul]
    congr 1
    field_simp

include H ha hp hgp hg in
/-- A point of the complex away from the vertex at the apex is one of the cylinder. -/
theorem exists_rayPlace_eq (x₀ : A.Space) (h0 : x₀.1 p = 0) :
    ∃ x, evalAt (prism (A.link p).reverse) (rayPlace A g a p) x = evalAt A g x₀ := by
  classical
  set Y := C x₀
  -- a point on the segment to the apex that lies in the star
  have hT : insert a (P.support Y.1) ∈ P.faces := ha.insert_mem _ Y.2.2.2.1
  have hY0 : ∀ l ∉ insert a (P.support Y.1), Y.1 l = 0 := fun l hl =>
    eq_zero_of_support_subset Y (subset_insert _ _) hl
  have hseg : ∀ s : unitInterval, (1 - s.1) • Y.1 + s.1 • Pi.single a 1 ∈ P.points := fun s => by
    refine mem_points_of_mem_faces hT (fun l => ?_) (fun l hl => ?_) ?_
    · have := mul_nonneg (sub_nonneg.2 s.2.2) (Y.2.1 l)
      by_cases hl : l = a
      · simpa [hl] using add_nonneg (hl ▸ this) s.2.1
      · simpa [Pi.single_eq_of_ne hl] using this
    · simp [hY0 l hl, Pi.single_eq_of_ne fun h : l = a => hl (h ▸ mem_insert_self _ _)]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum]
      rw [sum_eq_one P Y (subset_vertexFinset hT) (subset_insert _ _)]
      simp
  let F : unitInterval → A.Space := fun s => C.symm ⟨_, hseg s⟩
  have hF : Continuous fun s => (F s).1 p := (continuous_apply p).comp
    (continuous_subtype_val.comp (C.symm.continuous.comp (Continuous.subtype_mk (by fun_prop) _)))
  have hF0 : (F 0).1 p = 0 := by
    rw [show F 0 = x₀ from C.symm_apply_eq.2 (Subtype.ext (by simp [Y])), h0]
  have hF1 : (F 1).1 p = 1 := by
    have hCp : (C ⟨_, single_mem_points hp⟩).1 = Pi.single a 1 := by
      rw [H.eval, ← hgp]
      exact (sum_single_smul hp 1).trans (one_smul _ _)
    rw [show F 1 = ⟨_, single_mem_points hp⟩ from
      C.symm_apply_eq.2 (Subtype.ext (by simp [hCp]))]
    exact Pi.single_eq_same _ _
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 hF
    (show (1 / 2 : ℝ) ∈ Set.Icc ((F 0).1 p) ((F 1).1 p) by rw [hF0, hF1]; norm_num)
  have hs1 : 0 < 1 - s.1 := sub_pos.2 (s.2.2.lt_of_ne fun h => by
    have h' := hs
    simp only [show s = 1 from Subtype.ext h, hF1] at h'
    norm_num at h')
  have hx' : evalAt A g (F s) = (1 - s.1) • evalAt A g x₀ + s.1 • g p := by
    rw [← H.eval, ← H.eval, hgp]
    exact congrArg Subtype.val (C.apply_symm_apply _)
  set x' := F s
  replace hs : x'.1 p = 1 / 2 := hs
  have hpx' : p ∈ A.support x'.1 := (ne_zero_iff_mem_support x' p).1 (by rw [hs]; norm_num)
  have hs2 : 0 ≤ s.1 - 1 / 2 := by
    by_contra hlt
    have key := eq_of_sum_smul_eq H (α := (1 - s.1) • x₀.1) (β := x'.1 - Pi.single p s.1)
      x₀.2.2.2.1 x'.2.2.2.1 (fun v => mul_nonneg hs1.le (x₀.2.1 v)) (fun v => ?_)
      (fun v hv => by
        rw [Pi.smul_apply, eq_zero_of_support_subset x₀ subset_rfl hv, smul_zero])
      (fun v hv => ?_) ?_
    · have := congrFun key p
      rw [Pi.smul_apply, h0, smul_zero, Pi.sub_apply, Pi.single_eq_same, hs] at this
      linarith
    · by_cases hv : v = p
      · rw [hv, Pi.sub_apply, Pi.single_eq_same, hs]; linarith
      · rw [Pi.sub_apply, Pi.single_eq_of_ne hv, sub_zero]; exact x'.2.1 v
    · rw [Pi.sub_apply, eq_zero_of_support_subset x' subset_rfl hv,
        Pi.single_eq_of_ne (ne_of_mem_of_not_mem hpx' hv).symm, sub_zero]
    · refine Eq.trans (b := (1 - s.1) • evalAt A g x₀) (by simp [evalAt, smul_sum, smul_smul])
        ((eq_sub_of_add_eq hx'.symm).trans ?_)
      simp only [evalAt, Pi.sub_apply, sub_smul, sum_sub_distrib, sum_single_smul hp]
  -- the point of the cylinder
  obtain ⟨z, hz, hZ, hzσ⟩ := exists_link_rayMap hgp hg x' (by rw [hs]; norm_num)
    (by rw [hs]; norm_num)
  set Z := evalAt A g x' a - x'.1 p
  have hσ : (s.1 - 1 / 2) / Z ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg hs2 hZ.le, (div_le_one hZ).2 ?_⟩
    have h := congrFun hx' a
    have hYa : 0 ≤ evalAt A g x₀ a := H.eval x₀ ▸ Y.2.1 a
    rw [hgp] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h
    simp only [Z, hs, h]
    linarith [mul_nonneg hs1.le hYa]
  obtain ⟨y, hy⟩ := exists_evalAt_prism_eq (M := (A.link p).reverse) zero_lt_one
    (y := (z, (s.1 - 1 / 2) / Z)) hz hσ
  obtain ⟨x, S, -, hx⟩ := exists_reweight (W := prism (A.link p).reverse) (κ := rayWeight g a)
    (fun q hq => rayWeight_pos H ha hp hgp hg (mem_vertices_prism.1 hq)) y
  have e : evalAt (prism (A.link p).reverse) (rayPlace A g a p) x =
      (S * Z⁻¹ * (1 - s.1)) • evalAt A g x₀ := by
    have h := hzσ ((s.1 - 1 / 2) / Z)
    rw [mul_div_cancel₀ _ hZ.ne', hs, add_sub_cancel, hx', add_sub_cancel_right] at h
    rw [evalAt_rayPlace H ha hp hgp hg hx, hy, mul_assoc, mul_smul, mul_smul, ← h,
      inv_smul_smul₀ hZ.ne']
  obtain ⟨x₁, -, hx₁⟩ := exists_evalAt_eq_rayPlace H ha hp hgp hg x
  have h1 := congrArg (fun f : ℕ → ℝ => ∑ l ∈ P.vertexFinset, f l) (hx₁.trans e)
  simp only [← H.eval, Pi.smul_apply, smul_eq_mul, ← mul_sum, (C _).2.2.2.2, mul_one] at h1
  exact ⟨x, by rw [e, ← h1, one_smul]⟩

include H ha hp hgp hg in
/-- The strata of the cylinder are those of the complex. -/
theorem labelAt_eq_of_rayPlace {x : (prism (A.link p).reverse).Space} {x₀ : A.Space}
    (h0 : x₀.1 p = 0) (he : evalAt _ (rayPlace A g a p) x = evalAt A g x₀) :
    A.labelAt x₀ = (prism (A.link p).reverse).labelAt x := by
  obtain ⟨y, S, hS, hx⟩ := exists_weights H ha hp hgp hg x
  have hprod := isProduct_prism (M := (A.link p).reverse) zero_lt_one
  have hz := (hprod.range_eq.subset (Set.mem_range_self y)).1
  rw [evalAt_rayPlace H ha hp hgp hg hx] at he
  rw [labelAt_eq_of_weights (W := prism (A.link p).reverse) (fun q hq =>
      rayWeight_pos H ha hp hgp hg (mem_vertices_prism.1 hq)) hS hx, hprod.labelAt_eq y ⟨_, hz⟩ rfl]
  set z := evalAt _ (prismPlace 0 1) y
  change z.1 ∈ (A.link p).points at hz
  change _ = (A.link p).label ((A.link p).support z.1)
  rw [label_link_of_mem hz.2.2.1, ← H.labelAt_eq]
  have hf := (mem_faces_link.1 hz.2.2.1).2.2
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hf
  have hsupp : ∀ {v : ℕ}, v ∈ insert p ((A.link p).support z.1) → ∀ l,
      l ∈ P.support (g v) ↔ g v l ≠ 0 := fun hv l =>
    (ne_zero_iff_mem_support ⟨_, H.mem_points (mem_vertices_of_mem hf hv)⟩ l).symm
  have hT : insert a (P.support (C x₀).1) =
      imageSimplex P g (insert p ((A.link p).support z.1)) := by
    ext l
    rw [mem_insert, imageSimplex, mem_biUnion]
    by_cases hl : l = a
    · exact iff_of_true (.inl hl) ⟨p, mem_insert_self _ _, (hsupp (mem_insert_self _ _) l).2 (by
        rw [hgp, hl, Pi.single_eq_same]; exact one_ne_zero)⟩
    · have hY : (C x₀).1 l = S * ∑ v ∈ A.vertexFinset, z.1 v / g v a * g v l := by
        rw [H.eval, ← he, rayMap_apply, hgp]
        simp [Pi.single_eq_of_ne hl]
      rw [or_iff_right hl, ← ne_zero_iff_mem_support, hY]
      constructor
      · intro hne
        obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hne)
        have hvz : v ∈ (A.link p).support z.1 := (ne_zero_iff_mem_support ⟨_, hz⟩ v).1
          fun h : z.1 v = 0 => hv (by rw [h, zero_div, zero_mul])
        exact ⟨v, mem_insert_of_mem hvz,
          (hsupp (mem_insert_of_mem hvz) l).2 (right_ne_zero_of_mul hv)⟩
      · rintro ⟨v, hv, hlv⟩
        have hvl := (hsupp hv l).1 hlv
        have hvz : v ∈ (A.link p).support z.1 := (mem_insert.1 hv).resolve_left fun h =>
          hvl (by rw [h, hgp, Pi.single_eq_of_ne hl])
        have hpt : ∀ v ∈ A.vertexFinset, 0 ≤ g v l := fun v hv =>
          (H.mem_points (mem_vertexFinset.1 hv)).1 l
        have hvA := mem_vertexFinset.2 (mem_vertices_of_mem hf hv)
        exact (mul_pos hS (sum_pos' (fun v hv => mul_nonneg (div_apex_nonneg hg hz v) (hpt v hv))
          ⟨v, hvA, mul_pos (div_pos ((hz.1 v).lt_of_ne' ((ne_zero_iff_mem_support ⟨_, hz⟩ v).2 hvz))
            (hg v (mem_vertices_of_mem hz.2.2.1 hvz))) ((hpt v hvA).lt_of_ne' hvl)⟩)).ne'
  rw [hi, ← H.label_imageSimplex hi, ← hT, ha.label_insert _ (C x₀).2.2.2.1]
  · rfl
  · intro h
    have hY : evalAt A g x₀ = evalAt A g ⟨_, single_mem_points hp⟩ := by
      refine Eq.trans ?_ ((one_smul ℝ (g p)).symm.trans (sum_single_smul hp 1).symm)
      rw [hgp, ← H.eval, ← evalAt_single (C x₀), evalAt_eq_sum P _ _ (subset_vertexFinset ha.apex)
        h.le, sum_singleton]
      have := sum_eq_one P (C x₀) (subset_vertexFinset ha.apex) h.le
      rw [sum_singleton] at this
      rw [this, one_smul]
    rw [H.injective_evalAt hY] at h0
    simp at h0

/-- The determinant of the places of a top simplex of the cylinder. -/
theorem frameDet_rayPlace {s u T : Finset ℕ} (hs : s.card = u.card + 1) (hT : T.card = u.card + 1)
    (hu : u ⊆ A.vertexFinset) (hsu : ∀ q ∈ s, ∀ v ∉ u, (prismPlace 0 1 q).1 v = 0) :
    frameDet T hT (fun j => rayPlace A g a p (s.orderEmbOfFin hs j)) =
      (∏ j, (rayWeight g a (s.orderEmbOfFin hs j))⁻¹) *
        (productFrame (prismPlace 0 1) s hs u rfl).det *
        -(∏ l, (g (u.orderEmbOfFin rfl l) a)⁻¹) * sideDet g u T hT (g p) := by
  let δ : Fin (u.card + 1) → ℝ := Fin.snoc (fun l => (g (u.orderEmbOfFin rfl l) a)⁻¹) (-1)
  have hδ : ∏ i, δ i = -∏ l, (g (u.orderEmbOfFin rfl l) a)⁻¹ := by
    rw [Fin.prod_univ_castSucc]
    simp [δ]
  rw [← hδ, ← Matrix.det_diagonal, ← Matrix.det_diagonal, sideDet, frameDet, frameDet,
    ← Matrix.det_mul, ← Matrix.det_mul, ← Matrix.det_mul]
  congr 1
  ext r j
  rw [mul_assoc, mul_assoc, Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
  have hsum : ∀ f : ℕ → ℕ → ℝ, ∑ v ∈ u, f v = ∑ l, f (u.orderEmbOfFin rfl l) := fun f => by
    conv_lhs => rw [← map_orderEmbOfFin_univ u rfl, sum_map]
    rfl
  rw [Matrix.of_apply, rayPlace, rayMap_apply, ← sum_subset hu fun v _ hv => by
    rw [hsu _ (orderEmbOfFin_mem s hs r) v hv, zero_div, zero_smul], hsum]
  simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, Matrix.diagonal_mul,
    Matrix.of_apply, productFrame, δ, Fin.snoc_castSucc, Fin.snoc_last]
  rw [sub_eq_add_neg, neg_one_mul, mul_neg]
  congr 2
  exact sum_congr rfl fun l _ => by ring

include H ha hp hgp hg in
/-- The strata of the cylinder have the orientations of the complex. -/
theorem orient_mul_pos_of_rayPlace {s t : Finset ℕ} {k : ℕ} (hs : s.card = k) (ht : t.card = k)
    {B : Matrix (Fin k) (Fin k) ℝ} (hsT : (prism (A.link p).reverse).IsTop s) (htT : A.IsTop t)
    (hB : B.det ≠ 0) (hgB : ∀ i, g (t.orderEmbOfFin ht i) =
      ∑ j, B i j • rayPlace A g a p (s.orderEmbOfFin hs j)) :
    0 < (((prism (A.link p).reverse).orient s : ℤ) : ℝ) * ((A.orient t : ℤ) : ℝ) * B.det := by
  obtain ⟨x, hx, hcard⟩ := id hsT
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨x.1, by omega⟩
  obtain ⟨u, rfl, hgu, hpos⟩ := (isProduct_prism (M := (A.link p).reverse) zero_lt_one).frame_pos
    s k hs hsT
  -- the simplex of the link under `s`
  have hus : s.image (· / 3) = u := by
    refine subset_antisymm (image_subset_iff.2 fun q hq => ?_) fun v hv => ?_
    · by_contra h
      simpa [prismPlace] using hgu q hq _ h
    · obtain ⟨l, rfl⟩ : ∃ l, u.orderEmbOfFin rfl l = v :=
        Set.mem_range.1 (by rw [range_orderEmbOfFin]; exact hv)
      by_contra h
      refine hpos.ne' (mul_eq_zero_of_right _ (Matrix.det_eq_zero_of_column_eq_zero l.castSucc
        fun r => ?_))
      have : u.orderEmbOfFin rfl l ≠ s.orderEmbOfFin hs r / 3 := fun h' =>
        h (h' ▸ mem_image_of_mem _ (orderEmbOfFin_mem s hs r))
      simp [productFrame, prismPlace, this]
  have hxu : (A.link p).label u = some x := hus ▸ (label_prism hx).2
  have hul : u ∈ (A.link p).faces := mem_faces.2 (by rw [hxu]; rfl)
  obtain ⟨hpu, hune, hf⟩ := mem_faces_link.1 hul
  have huT : (A.link p).IsTop u := ⟨x, hxu, by omega⟩
  have hxf := (label_link_of_mem hul).symm.trans hxu
  have hT := H.label_imageSimplex hxf
  have hTc : (imageSimplex P g (insert p u)).card = u.card + 1 := by
    have h1 := P.card_le hT
    have h2 := H.card_le_imageSimplex hf
    rw [card_insert_of_notMem hpu] at h2
    omega
  have himage : imageSimplex P g u = imageSimplex P g (insert p u) := by
    rw [imageSimplex, imageSimplex, biUnion_insert, eq_comm, union_eq_right]
    intro l hl
    obtain ⟨v, hv⟩ := hune
    obtain rfl : l = a := by_contra fun h => (mem_support.1 hl).2 (by
      rw [hgp, Pi.single_eq_of_ne h])
    exact mem_biUnion.2 ⟨v, hv, (ne_zero_iff_mem_support ⟨_, H.mem_points
      (mem_vertices_of_mem hf (mem_insert_of_mem hv))⟩ l).1 (hg v (mem_vertices_of_mem hul hv)).ne'⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (A.isSome_of_subset hf (subset_insert _ _) hune)
  obtain rfl : y = x := Option.some_inj.1 ((H.label_imageSimplex hy).symm.trans (himage ▸ hT))
  have key1 := H.cofaceSign_pos hy (by omega) ⟨hpu, hxf.trans hy.symm⟩ hTc
  have key2 := H.orient_pos t _ _ ht hTc htT ⟨y, hT, by omega⟩
  have hfr : frameDet _ hTc (fun j => g (t.orderEmbOfFin ht j)) =
      B.det * frameDet _ hTc (fun j => rayPlace A g a p (s.orderEmbOfFin hs j)) := by
    rw [frameDet, frameDet, ← Matrix.det_mul]
    congr 1
    ext i l
    simp [Matrix.mul_apply, hgB i]
  rw [hfr, frameDet_rayPlace hs hTc ((subset_insert _ _).trans (subset_vertexFinset hf)) hgu]
    at key2
  rw [orient_reverse huT, orient_link huT, ← cofaceSign_eq] at hpos
  have hsu : ∀ j, s.orderEmbOfFin hs j / 3 ∈ u := fun j =>
    hus.subset (mem_image_of_mem _ (orderEmbOfFin_mem s hs j))
  have hκ : 0 < ∏ j, (rayWeight g a (s.orderEmbOfFin hs j))⁻¹ := prod_pos fun j _ =>
    inv_pos.2 (rayWeight_pos H ha hp hgp hg (mem_vertices_of_mem hul (hsu j)))
  have hγ : 0 < ∏ l, (g (u.orderEmbOfFin rfl l) a)⁻¹ := prod_pos fun l _ =>
    inv_pos.2 (hg _ (mem_vertices_of_mem hul (orderEmbOfFin_mem u rfl l)))
  have key := mul_pos (mul_pos hpos key1) (key2 (fun j l hl => ?_) (mul_ne_zero hB (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hκ.ne' (right_ne_zero_of_mul hpos.ne')) (neg_ne_zero.2 hγ.ne'))
    (right_ne_zero_of_mul key1.ne'))))
  · push_cast at key
    refine pos_of_mul_pos_left (lt_of_lt_of_eq key ?_) (mul_nonneg (mul_pos hκ hγ).le
      (mul_self_nonneg (((A.cofaceSign u p : ℤ) : ℝ) *
        ((P.orient (imageSimplex P g (insert p u)) : ℤ) : ℝ) *
        (productFrame (prismPlace 0 1) s hs u rfl).det *
        sideDet g u (imageSimplex P g (insert p u)) hTc (g p))))
    ring
  · rw [hgB j, Finset.sum_apply]
    refine sum_eq_zero fun i _ => ?_
    rw [rayPlace, rayMap_prismPlace (mem_vertices_of_mem hf (mem_insert_of_mem (hsu i)))]
    simp [H.apply_eq_zero hf (mem_insert_of_mem (hsu i)) hl,
      H.apply_eq_zero hf (mem_insert_self p u) hl]

end Cylinder

end PointDefects

/-- What is left of a subdivided cone around the star of a vertex at the apex is a cylinder on the
link of the vertex, with its end at the link and the other one at the base. -/
theorem exists_iso_prism_of_isConeAt {n : ℕ} {D : DefectTQFT.DefectData.{u} n}
    {A P : StratifiedComplex D.Label 0} {g : ℕ → ℕ → ℝ} {C : A.Space ≃ₜ P.Space}
    (H : IsLinearChart A P g C) {a p : ℕ} (ha : IsConeAt P a) (hp : p ∈ A.vertices)
    (hgp : g p = Pi.single a 1) (hg : ∀ v ∈ (A.link p).vertices, 0 < g v a) :
    ∃ E : Iso (prism (A.link p).reverse) (A.avoid p), E.Fixes (A.link p).faces (3 * ·) id ∧
      ∀ x, (∀ v ∈ (prism (A.link p).reverse).support x.1, v % 3 = 2) ↔
        ∀ v ∈ (A.avoid p).support (E.toHomeomorph x).1, g v a = 0 := by
  have hQ : Sub (A.avoid p) A := sub_restrict _ _ _
  have hev : ∀ x : (A.avoid p).Space, evalAt (A.avoid p) g x = evalAt A g (hQ.point x) := fun x =>
    (evalAt_eq_sum A g (hQ.point x) (fun v hv => mem_vertexFinset.2
      (hQ.mem_faces (mem_vertexFinset.1 hv))) (hQ.support_point x ▸ filter_subset _ _)).symm
  have hpQ : ∀ x : (A.avoid p).Space, x.1 p = 0 := fun x =>
    eq_zero_of_support_subset x subset_rfl (mem_faces_restrict.1 x.2.2.2.1).2
  have hinj : Function.Injective (evalAt (A.avoid p) g) := fun x y h =>
    hQ.injective_point (H.injective_evalAt (by rw [← hev, ← hev, h]))
  have hrange : Set.range (evalAt (prism (A.link p).reverse) (PointDefects.rayPlace A g a p)) =
      Set.range (evalAt (A.avoid p) g) := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun x => ?_)
      (Set.range_subset_iff.2 fun y => ?_)
    · obtain ⟨x', h0, hx'⟩ := PointDefects.exists_evalAt_eq_rayPlace H ha hp hgp hg x
      refine ⟨⟨x'.1, hQ.mem_points_of_support x' (mem_faces_restrict.2 ⟨x'.2.2.2.1, fun h =>
        (ne_zero_iff_mem_support x' p).2 h h0⟩) subset_rfl⟩, (hev _).trans hx'⟩
    · rw [hev]
      exact PointDefects.exists_rayPlace_eq H ha hp hgp hg _ (hpQ y)
  let E := isoOfEmbeddings (prism (A.link p).reverse) (A.avoid p) (PointDefects.rayPlace A g a p) g
    (PointDefects.evalAt_rayPlace_injective H ha hp hgp hg) hinj hrange
    (fun x y h => (hQ.labelAt_point y).symm.trans
      (PointDefects.labelAt_eq_of_rayPlace H ha hp hgp hg (hpQ y) (h.trans (hev y))))
    (fun s t k hs ht B hsT htT hB _ hgB => by
      rw [← hQ.orient_eq t htT]
      exact PointDefects.orient_mul_pos_of_rayPlace H ha hp hgp hg hs ht hsT (hQ.isTop htT) hB hgB)
  have hE : ∀ x, evalAt (A.avoid p) g (E.toHomeomorph x) = _ :=
    evalAt_isoOfEmbeddings _ _ _ _ _ _ _ _ _
  refine ⟨E, fun s hs w h0 h1 => ?_, fun x => ?_⟩
  · obtain ⟨hps, hne, hf⟩ := mem_faces_link.1 hs
    have hprod := isProduct_prism (M := (A.link p).reverse) zero_lt_one
    obtain ⟨x, hx, -⟩ := hprod.exists_end ⟨le_rfl, zero_le_one⟩ hprod.left_apply hprod.exists_left
      hprod.left_side hs w h0 h1
    refine ⟨x, hx, ?_⟩
    have hsA : s.image id ∈ (A.avoid p).faces := by
      rw [image_id]
      exact mem_faces_restrict.2 ⟨A.isSome_of_subset hf (subset_insert _ _) hne, hps⟩
    rw [hinj (a₁ := E.toHomeomorph x)
      (a₂ := ⟨_, markPoint_mem_points hsA Function.injective_id.injOn h0 h1⟩) ?_]
    have hsL : ∀ v ∈ s, v ∈ (A.link p).vertices := fun v => mem_vertices_of_mem hs
    rw [hE, PointDefects.evalAt_eq_of_markPoint (fun v hv => mem_vertexFinset.2
        (hprod.left_apply v (hsL v hv)).1) hx, PointDefects.evalAt_eq_of_markPoint (fun v hv =>
        subset_vertexFinset hsA (mem_image_of_mem id hv)) rfl]
    exact sum_congr rfl fun v hv => by rw [PointDefects.rayPlace_three_mul hg (hsL v hv), id]
  · have hW : ∀ q ∈ (prism (A.link p).reverse).vertices, q / 3 ∈ (A.link p).vertices :=
      fun q hq => mem_vertices_prism.1 hq
    rw [← PointDefects.evalAt_apply_eq_zero_iff fun v hv => (H.mem_points (hQ.mem_faces hv)).1 a,
      hE, PointDefects.evalAt_apply_eq_zero_iff fun q hq =>
        PointDefects.rayPlace_nonneg H ha hp hgp hg (hW q hq) a]
    refine forall₂_congr fun q hq => ?_
    have hqL := hW q (mem_vertices_of_mem x.2.2.2.1 hq)
    rw [PointDefects.rayPlace_apply_apex hgp hg hqL, mul_eq_zero, or_iff_right
      (inv_ne_zero (PointDefects.rayWeight_pos H ha hp hgp hg hqL).ne'), sub_eq_zero,
      eq_div_iff two_ne_zero, one_mul, eq_comm]
    norm_cast

end FurtherTheory

end
