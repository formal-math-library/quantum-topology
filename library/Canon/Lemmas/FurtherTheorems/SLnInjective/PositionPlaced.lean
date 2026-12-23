/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionZone
import Canon.Lemmas.Skein.SLnCounit.WallBox

/-!
# Standard position from the pictures over the faces

A web of a triangulated surface which over every open face is in standard position, and which near
the edges agrees with straight strands through the ports, is in standard position.

## Main definitions and results

* `FurtherTheorems.SLnInjective.portTurn`: the change of coordinates at an interior edge.
* `FurtherTheorems.SLnInjective.hasPicture_interior`, `inter_pairsOver_boundary`: the pictures at the
  ports.
* `FurtherTheorems.SLnInjective.isPlaced_of_forall`: standard position from the faces.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.WebPicture Skein.FramedWeb Manifold Function

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The half-turn by which the coordinates of the two faces at the port of an interior edge
differ. -/
def portTurn (a : ℝ) : Space → Space :=
  fibreMap (fun x => -x) (fun _ => a) (fun _ => -1) (fun _ => 0) fun _ => 1

theorem portTurn_apply (a : ℝ) (p : Space) : portTurn a p = !₂[-p 0, a - p 1, p 2] := by
  ext i
  fin_cases i <;> simp [portTurn, fibreMap, sub_eq_add_neg]

theorem contDiff_portTurn (a : ℝ) : ContDiff ℝ ∞ (portTurn a) :=
  (contDiff_fibreMap (μ := fun _ x => -x) (α := fun _ _ => a) (β := fun _ _ => -1)
    (γ := fun _ _ => 0) (δ := fun _ _ => 1) contDiff_snd.neg contDiff_const contDiff_const
    contDiff_const contDiff_const).comp (contDiff_prodMk_right (0 : ℝ))

theorem injective_portTurn (a : ℝ) : Injective (portTurn a) := fun p q h => by
  rw [portTurn_apply, portTurn_apply] at h
  have h0 := congrArg (fun v : Space => v 0) h
  have h1 := congrArg (fun v : Space => v 1) h
  have h2 := congrArg (fun v : Space => v 2) h
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- The half-turn turns vertical rays around. -/
theorem portTurn_image_upRay (a t y s : ℝ) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (portTurn a) '' upRay !₂[t, y, 0] (s • !₂[1, 0, 0]) =
      upRay !₂[-t, a - y, 0] (-s • !₂[1, 0, 0]) := by
  have hl : HasDerivAt (fun τ : ℝ => t + s * τ) s 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul s).const_add t
  have hc : ∀ {g : ℝ → ℝ} {g' : ℝ} (b : ℝ), HasDerivAt g g' 0 →
      HasDerivAt (fun τ : ℝ => (!₂[g τ, b, 0] : Space)) (g' • !₂[1, 0, 0]) 0 := fun b hg => by
    convert EuclideanSurface.hasDerivAt_vec3 hg (hasDerivAt_const 0 b) (hasDerivAt_const 0 0)
      using 1
    ext i
    fin_cases i <;> simp
  have h := fibreMap_image_upRay ((contDiff_portTurn a).differentiable (by simp)).differentiableAt
    differentiable_neg (differentiable_const a) (differentiable_const (-1))
    (differentiable_const 0) (differentiable_const 1) one_pos (hc y hl) rfl
    (d' := -s • !₂[1, 0, 0]) ?_
  · have h1 : fibreMap (fun x => -x) (fun _ => a) (fun _ => -1) (fun _ => 0) (fun _ => 1)
        !₂[t + s * 0, y, 0] = !₂[-(t + s * 0), a - y, 0] := portTurn_apply a _
    rwa [h1, mul_zero, add_zero] at h
  · convert hc (a - y) hl.neg using 1
    exact funext fun τ => portTurn_apply a _

/-- The half-turn reverses the strands at a port. -/
theorem portTurn_image_portPicture (k l : Fin 3) (w : List Bool) (B : Set Space) :
    tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (portTurn (portPlace k + portPlace l)) ''
        (portPicture k w ∩ pairsOver B) = portPicture l (w.map not).reverse ∩
      pairsOver (portTurn (portPlace k + portPlace l) '' B) := by
  have h : tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) (portTurn (portPlace k + portPlace l)) ''
      portPicture k w = portPicture l (w.map not).reverse := by
    obtain ⟨e, he⟩ := exists_equiv_reverse w
    have key : ∀ (j : Fin w.length) (t : ℝ), tangentPairMap (J := 𝓡 3) (J' := 𝓡 3)
        (portTurn (portPlace k + portPlace l)) ''
          upRay !₂[t, strandPlace k w.length j, 0] (dirSign (w.get j) • !₂[1, 0, 0]) =
        upRay !₂[-t, strandPlace l _ (e j), 0]
          (dirSign ((w.map not).reverse.get (e j)) • !₂[1, 0, 0]) := fun j t => by
      have h1 : portPlace k + portPlace l - strandPlace k w.length j = strandPlace l _ (e j) := by
        rw [strandPlace, strandPlace, (he j).1]
        ring
      have h2 : dirSign (!w.get j) = -dirSign (w.get j) := by
        cases w.get j <;> simp [dirSign]
      rw [portTurn_image_upRay, h1, (he j).2, h2]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨j, t, ht⟩ := mem_portPicture_iff.1 hy
      exact mem_portPicture_iff.2 ⟨e j, -t, (key j t).subset (mem_image_of_mem _ ht)⟩
    · intro hx
      obtain ⟨j, t, ht⟩ := mem_portPicture_iff.1 hx
      obtain ⟨i, rfl⟩ := e.surjective j
      rw [← neg_neg t] at ht
      obtain ⟨y, hy, rfl⟩ := (key i (-t)).superset ht
      exact ⟨y, mem_portPicture_iff.2 ⟨i, -t, hy⟩, rfl⟩
  rw [← h, image_inter_pairsOver (injective_portTurn _)]

/-- At a port the picture at the bottom consists of the strands through this port. -/
theorem mem_bottomPicture_iff_of_abs_lt {n : ℕ} {k : Fin 3} {w : Fin 3 → List Bool}
    {v : List Bool} {x : TangentPair (𝓡 3) Space} (hx : |x.1 1 - portPlace k| < 3 / 8) :
    x ∈ bottomPicture n w v ↔ x ∈ portPicture k (w k) := by
  refine ⟨fun h => ?_, fun h => Or.inl (mem_iUnion.2 ⟨k, h⟩)⟩
  have hk2 : -2 ≤ portPlace k := by fin_cases k <;> norm_num [portPlace]
  rcases h with h | h
  · obtain ⟨l, hl⟩ := mem_iUnion.1 h
    have h1 : |portPlace k - portPlace l| < 1 := by
      have h2 := abs_le.1 (abs_sub_portPlace_of_mem hl)
      have h3 := abs_lt.1 hx
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    have h4 : k = l := by
      fin_cases k <;> fin_cases l <;> first | rfl | (norm_num [portPlace, abs_lt] at h1)
    exact h4 ▸ hl
  · exfalso
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    rw [oriented_upFan] at hi
    obtain ⟨j, hi⟩ := mem_iUnion.1 hi
    obtain ⟨t, hi⟩ := mem_iUnion.1 hi
    rw [fst_of_mem_upRay hi] at hx
    have h1 := abs_strandPos_le j
    have h2 : |fan (16 * t - 1)| ≤ 1 := abs_fan_le (by linarith [show (1 / 16 : ℝ) ≤ t from t.2])
    have h3 : |strandPos n j * fan (16 * t - 1)| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ h1 (abs_nonneg _) h2
    have h4 := (abs_le.1 h3).2
    have h5 := (abs_lt.1 hx).1
    have h6 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, fanGraph, vertexPlace] at h5
    linarith

/-- The standard vertices are not at the ports. -/
theorem le_of_mem_bottomVertices {v : List Bool} {p : Space} (hp : p ∈ bottomVertices v)
    (k : Fin 3) : 3 / 8 ≤ |p 1 - portPlace k| := by
  obtain ⟨i, -, rfl⟩ := hp
  have hk2 : -2 ≤ portPlace k := by fin_cases k <;> norm_num [portPlace]
  have h6 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  refine le_trans ?_ (neg_le_abs _)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, vertexPlace]
  linarith

section Pictures

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] {H₁ H₂ : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂]
  {J₁ : ModelWithCorners ℝ E₁ H₁} {J₂ : ModelWithCorners ℝ E₂ H₂} {P N : Type*}
  [TopologicalSpace P] [ChartedSpace H₁ P] [TopologicalSpace N] [ChartedSpace H₂ N]

/-- A picture is given point by point. -/
theorem inter_pairsOver_of_forall {φ : P → N} {B : Set P} {A : Set (TangentPair J₁ P)}
    {X : Set (TangentPair J₂ N)} (h : ∀ b ∈ B, X ∩ pairsOver (φ '' {b}) =
      tangentPairMap φ '' (A ∩ pairsOver {b})) :
    X ∩ pairsOver (φ '' B) = tangentPairMap φ '' (A ∩ pairsOver B) := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx, b, hb, hbx⟩
    obtain ⟨y, hy, rfl⟩ := (h b hb).subset ⟨hx, b, rfl, hbx⟩
    exact ⟨y, ⟨hy.1, show y.1 ∈ B from (show y.1 = b from hy.2) ▸ hb⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h1, -⟩ := (h y.1 hy.2).superset ⟨y, ⟨hy.1, rfl⟩, rfl⟩
    exact ⟨h1, y.1, hy.2, rfl⟩

end Pictures

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {v : F → List Bool} {δ : ℝ}
  {W W' : FramedWeb (𝓡∂ 2) S n}

/-- A picture is given point by point. -/
theorem hasPicture_of_forall {φ : Space → S × ℝ} {B V : Set Space}
    {A : Set (TangentPair (𝓡 3) Space)} {T : Fin n → Set Space}
    (h : ∀ b ∈ B, W.HasPicture φ {b} A V T) : W.HasPicture φ B A V T := by
  have key : ∀ {X : Set (S × ℝ)} {Y : Set Space}, (∀ b ∈ B, X ∩ φ '' {b} = φ '' (Y ∩ {b})) →
      X ∩ φ '' B = φ '' (Y ∩ B) := fun {X Y} h => by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨hx, b, hb, rfl⟩
      obtain ⟨y, ⟨hy, rfl⟩, hyx⟩ := (h b hb).subset ⟨hx, b, rfl, rfl⟩
      exact ⟨y, ⟨hy, hb⟩, hyx⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨((h y hy.2).superset ⟨y, ⟨hy.1, rfl⟩, rfl⟩).1, y, hy.2, rfl⟩
  exact ⟨inter_pairsOver_of_forall fun b hb => (h b hb).1, key fun b hb => (h b hb).2.1,
    fun k => key fun b hb => (h b hb).2.2 k⟩

/-- A picture at a point with other sets. -/
theorem hasPicture_singleton_congr {φ : Space → S × ℝ} {b : Space} {V V' : Set Space}
    {A A' : Set (TangentPair (𝓡 3) Space)} {T : Fin n → Set Space} (h : W.HasPicture φ {b} A V T)
    (hA : ∀ x : TangentPair (𝓡 3) Space, x.1 = b → (x ∈ A ↔ x ∈ A')) (hV : b ∈ V ↔ b ∈ V') :
    W.HasPicture φ {b} A' V' T := by
  have h1 : A ∩ pairsOver {b} = A' ∩ pairsOver {b} := ext fun x => and_congr_left (hA x)
  have h2 : V ∩ {b} = V' ∩ {b} := ext fun x => and_congr_left fun hx => by
    rwa [show x = b from hx]
  exact ⟨h1 ▸ h.1, h2 ▸ h.2.1, h.2.2⟩

/-- The height that is added in the window of a port. -/
theorem heightTilt_of_abs_lt (η : Fin 3 → ℝ) (k : Fin 3) {s : ℝ} (hs : |s| < 1 / 2) :
    heightTilt η (portPlace k + s) = η k * portTilt s := by
  have hs' := abs_lt.1 hs
  rw [heightTilt, Finset.sum_eq_single k]
  · rw [add_sub_cancel_left]
  · intro j _ hj
    have h1 : 1 / 2 ≤ |portPlace k + s - portPlace j| := by
      rw [le_abs]
      fin_cases k <;> fin_cases j <;> first
        | exact absurd rfl hj
        | (norm_num [portPlace]; first | (left; linarith) | (right; linarith))
    rw [portTilt, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, mul_zero]
  · simp

/-- The tilt at a port is odd. -/
theorem portTilt_neg (s : ℝ) : portTilt (-s) = -portTilt s := by
  rw [portTilt, portTilt, abs_neg, neg_mul]

/-- The coordinates of the two faces at an interior edge differ by the half-turn. -/
theorem thickChart_eventuallyEq (hk : IsFaceCharts o lam κ) {f g : F} {k l : Fin 3}
    (hne : (f, k) ≠ (g, l)) (hs : lam.side f k = lam.side g l) (hε : ε f k = -ε g l) {b : Space}
    (hb0 : |b 0| < 1 / 2) (hb1 : |b 1 - portPlace k| < 1 / 2) :
    thickChart (κ f) (ε f) =ᶠ[𝓝 b]
      thickChart (κ g) (ε g) ∘ portTurn (portPlace k + portPlace l) := by
  have h0 : ∀ᶠ q : Space in 𝓝 b, |q 0| < 1 / 2 :=
    (by fun_prop : Continuous fun q : Space => |q 0|).continuousAt.eventually_lt
      continuousAt_const hb0
  have h1 : ∀ᶠ q : Space in 𝓝 b, |q 1 - portPlace k| < 1 / 2 :=
    (by fun_prop : Continuous fun q : Space => |q 1 - portPlace k|).continuousAt.eventually_lt
      continuousAt_const hb1
  filter_upwards [h0, h1] with q hq0 hq1
  have h2 : q 1 = portPlace k + (q 1 - portPlace k) := by ring
  have h3 : portPlace k + portPlace l - q 1 = portPlace l + -(q 1 - portPlace k) := by ring
  rw [comp_apply, portTurn_apply]
  refine Prod.ext ?_ ?_
  · show κ f !₂[q 0, q 1] = κ g !₂[-q 0, portPlace k + portPlace l - q 1]
    rw [h3, ← sub_eq_add_neg, ← hk.glued f k g l hne hs _ (abs_lt.1 hq0) _ (abs_lt.1 hq1), ← h2]
  · show q 2 + heightTilt (ε f) (q 1) = q 2 + heightTilt (ε g) (portPlace k + portPlace l - q 1)
    rw [h3, h2, heightTilt_of_abs_lt _ _ hq1, add_sub_cancel_left,
      heightTilt_of_abs_lt _ _ (by rwa [abs_neg]), portTilt_neg, hε]
    ring

/-- A picture at a point, read in other coordinates. -/
theorem hasPicture_singleton_comp {φ φ' : Space → S × ℝ} {ρ : Space → Space} {b : Space}
    {A A' : Set (TangentPair (𝓡 3) Space)} (h : W.HasPicture φ' {ρ b} A' ∅ fun _ => ∅)
    (he : φ =ᶠ[𝓝 b] φ' ∘ ρ) (hφ : MDifferentiableAt (𝓡 3) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ' (ρ b))
    (hρ : DifferentiableAt ℝ ρ b) (hA : tangentPairMap (J := 𝓡 3) (J' := 𝓡 3) ρ ''
      (A ∩ pairsOver {b}) = A' ∩ pairsOver {ρ b}) : W.HasPicture φ {b} A ∅ fun _ => ∅ := by
  have h1 : φ '' {b} = φ' '' {ρ b} := by rw [image_singleton, image_singleton, he.eq_of_nhds]; rfl
  have h2 : tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) φ '' (A ∩ pairsOver {b}) =
      tangentPairMap φ' '' (A' ∩ pairsOver {ρ b}) := by
    rw [← hA, ← image_comp]
    refine image_congr fun x hx => ?_
    obtain rfl : x.1 = b := hx.2
    rw [tangentPairMap_congr he, tangentPairMap_comp_apply hφ hρ.mdifferentiableAt, comp_apply]
  refine ⟨?_, ?_, fun k => ?_⟩
  · rw [h1, h2, h.1]
  · rw [h1, h.2.1]
    simp
  · rw [h1, h.2.2 k]
    simp

/-- The points of the edges in a port are not in the open faces. -/
theorem IsFaceCharts.disjoint_port (hk : IsFaceCharts o lam κ) {f : F} {k : Fin 3} {b : Space}
    (hb0 : b 0 = 0) (hb1 : |b 1 - portPlace k| < 1 / 2) :
    Disjoint (thickChart (κ f) (ε f) '' {b}) (⋃ g, thickChart (κ g) (ε g) '' {p | 0 < p 0}) := by
  rw [image_singleton, disjoint_singleton_left, mem_iUnion]
  rintro ⟨g, p, hp, h⟩
  refine hk.apply_notMem_edgeSet g (lam.side f k) (p := !₂[p 0, p 1]) hp ?_
  rw [show κ g !₂[p 0, p 1] = κ f !₂[b 0, b 1] from congrArg Prod.fst h]
  exact hk.apply_mem_edgeSet_of_eq_zero f hb0 hb1

section Assembly

variable (hk : IsFaceCharts o lam κ)
  (hε : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l → ε f k = -ε g l)
  (hw : ∀ f k g l, (f, k) ≠ (g, l) → lam.side f k = lam.side g l →
    w g l = ((w f k).map not).reverse)
  (hb : ∀ f, W'.HasPicture (thickChart (κ f) (ε f)) {p | p 0 ∈ Ioo (0 : ℝ) (1 / 4)}
    (bottomPicture n (w f) (v f)) (bottomVertices (v f)) fun _ => ∅)
  (hag : AgreeOutside (⋃ f, thickChart (κ f) (ε f) '' {p | 0 < p 0}) W W')

include hk hb in
/-- The picture at a port over the open face. -/
theorem hasPicture_port_of_pos (f : F) {k : Fin 3} {b : Space} (hb0 : b 0 ∈ Ioo (0 : ℝ) (1 / 4))
    (hb1 : |b 1 - portPlace k| < 3 / 8) :
    W'.HasPicture (thickChart (κ f) (ε f)) {b} (portPicture k (w f k)) ∅ fun _ => ∅ := by
  refine hasPicture_singleton_congr ((hb f).mono ((hk.injOn_thickChart f (ε f)).mono
    fun p hp => hp.1) (singleton_subset_iff.2 hb0)) (fun x hx => ?_) ?_
  · exact mem_bottomPicture_iff_of_abs_lt (hx ▸ hb1)
  · exact iff_of_false (fun h => (le_of_mem_bottomVertices h k).not_gt hb1) (notMem_empty b)

include hk hε hw hb hag in
/-- **The picture at the port of an interior edge.** -/
theorem hasPicture_interior (hI : HasInteriorPorts lam κ ε w δ W) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    {f : F} {k : Fin 3} (hfk : ¬ lam.IsBoundaryEdge (lam.side f k)) :
    W'.HasPicture (thickChart (κ f) (ε f)) {p | !₂[p 0, p 1] ∈ portWindow k (3 / 16)}
      (portPicture k (w f k)) ∅ fun _ => ∅ := by
  refine hasPicture_of_forall fun b hb' => ?_
  have hb0 : |b 0| < 3 / 16 := hb'.1
  have hb1 : |b 1 - portPlace k| < 3 / 8 := hb'.2
  rcases lt_trichotomy (b 0) 0 with h0 | h0 | h0
  · obtain ⟨g, l, hne, hs⟩ := exists_second_side hfk
    have h1 : portTurn (portPlace k + portPlace l) b 0 = -b 0 := by simp [portTurn_apply]
    have h2 : portTurn (portPlace k + portPlace l) b 1 - portPlace l = -(b 1 - portPlace k) := by
      simp only [portTurn_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      ring
    have h3 : portTurn (portPlace k + portPlace l) b 0 ∈ Ioo (0 : ℝ) (1 / 4) := by
      rw [h1]
      exact ⟨neg_pos.2 h0, ((neg_le_abs _).trans_lt hb0).trans (by norm_num)⟩
    refine hasPicture_singleton_comp (hasPicture_port_of_pos hk hb g h3 (k := l)
      (by rwa [h2, abs_neg])) (thickChart_eventuallyEq hk hne hs (hε f k g l hne hs)
        (hb0.trans (by norm_num)) (hb1.trans (by norm_num)))
      ((contMDiffAt_thickChart (p := portTurn (portPlace k + portPlace l) b)
        (hk.contMDiffAt g _ h3.1)).mdifferentiableAt (by simp))
      ((contDiff_portTurn _).differentiable (by simp)).differentiableAt ?_
    rw [portTurn_image_portPicture, image_singleton, hw f k g l hne hs]
  · refine hasPicture_of_agreeOutside ((hI.picture f k hfk).mono (injOn_thickChart
      ((hk.injOn_window hfk).mono fun p hp => ?_) (ε f)) (singleton_subset_iff.2 ?_)) hag
      (hk.disjoint_port h0 (hb1.trans (by norm_num)))
    · exact ⟨hp.1.trans_le hδ, hp.2.trans (by norm_num)⟩
    · exact ⟨by simpa [h0] using hδ0, hb1⟩
  · exact hasPicture_port_of_pos hk hb f ⟨h0, ((le_abs_self _).trans_lt hb0).trans (by norm_num)⟩
      hb1

include hk hb hag in
/-- **The picture at the port of a boundary edge.** -/
theorem inter_pairsOver_boundary (hB : HasBoundaryPorts lam κ ε w δ W) (hδ0 : 0 < δ) {f : F}
    {k : Fin 3} (hfk : lam.IsBoundaryEdge (lam.side f k)) :
    W'.frames ∩ pairsOver (halfThickChart (κ f) (ε f) '' {p | p.1.1 ∈ portWindow k (3 / 16)}) =
      tangentPairMap (halfThickChart (κ f) (ε f)) ''
        (halfPortPicture k (w f k) ∩ pairsOver {p | p.1.1 ∈ portWindow k (3 / 16)}) := by
  refine inter_pairsOver_of_forall fun b hb' => ?_
  have hb0 : |b.1.1 0| < 3 / 16 := hb'.1
  have hb1 : |b.1.1 1 - portPlace k| < 3 / 8 := hb'.2
  rcases (b.1.2 : 0 ≤ b.1.1 0).eq_or_lt with h0 | h0
  · have h1 : Disjoint (halfThickChart (κ f) (ε f) '' {b})
        (⋃ g, thickChart (κ g) (ε g) '' {p | 0 < p 0}) := by
      rw [halfThickChart_eq, image_comp, image_singleton]
      exact hk.disjoint_port h0.symm (hb1.trans (by norm_num))
    refine (inter_eq_of_sdiff_eq hag.1 (h1.preimage Sigma.fst)).symm.trans ?_
    refine inter_pairsOver_mono ?_ (singleton_subset_iff.2 ?_) (hB.picture f k hfk)
    · rw [halfThickChart_eq]
      exact (injOn_thickChart (hk.injOn_port f k) (ε f)).comp injective_toSpace.injOn
        fun p hp => ⟨p.1.2, hp.2.trans (by norm_num)⟩
    · exact ⟨by simpa [← h0] using hδ0, hb1⟩
  · rw [halfThickChart_eq]
    refine inter_pairsOver_comp (B := {toSpace b}) (A := portPicture k (w f k)) (fun p hp => ?_)
      (fun p hp => ?_) (fun p _ => (hasMFDerivAt_toSpace p).mdifferentiableAt)
      (injOn_singleton _ _) (image_halfPortPicture k (w f k) _)
      (hasPicture_port_of_pos hk hb f ⟨h0, ((le_abs_self _).trans_lt hb0).trans (by norm_num)⟩
        hb1).1
    · rw [show p = b from hp]
      rfl
    · rw [show p = b from hp]
      exact (contMDiffAt_thickChart (p := toSpace b) (hk.contMDiffAt f _ h0)).mdifferentiableAt
        (by simp)

include hk in
/-- The picture at the bottom of a face. -/
theorem hasPicture_bottom {f : F} {A : Set (TangentPair (𝓡 3) Space)}
    (h : W'.HasPicture (thickChart (κ f) (ε f)) {p | 0 < p 0} A (bottomVertices (v f)) fun _ => ∅)
    (hA : HasBottom n (w f) (v f) (1 / 4) A (bottomVertices (v f))) :
    W'.HasPicture (thickChart (κ f) (ε f)) {p | p 0 ∈ Ioo (0 : ℝ) (1 / 4)}
      (bottomPicture n (w f) (v f)) (bottomVertices (v f)) fun _ => ∅ :=
  hasPicture_of_forall fun b hb => hasPicture_singleton_congr (h.mono (hk.injOn_thickChart f (ε f))
    (singleton_subset_iff.2 hb.1)) (fun x hx => by
      subst hx
      exact ⟨fun h => (hA.frames.subset ⟨h, hb.2⟩).1, fun h => (hA.frames.superset ⟨h, hb⟩).1⟩)
        Iff.rfl

include hk hε hw hag in
/-- **Standard position from the faces.**  A web which is in standard position over the open faces,
and near the edges agrees with straight strands through the ports, is in standard position. -/
theorem isPlaced_of_forall (hB : HasBoundaryPorts lam κ ε w δ W)
    (hI : HasInteriorPorts lam κ ε w δ W) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2)
    (hpic : ∀ f, ∃ A, W'.HasPicture (thickChart (κ f) (ε f)) {p | 0 < p 0} A (bottomVertices (v f))
      (fun _ => ∅) ∧ HasBottom n (w f) (v f) (1 / 4) A (bottomVertices (v f)) ∧
        ∀ p ∈ Sigma.fst '' A, |p 2| < 1 ∧ p 1 < 3) :
    IsPlaced lam κ ε w v W' ∧ ∀ f, W'.HasPicture (thickChart (κ f) (ε f))
      {p | p 0 ∈ Ioo (0 : ℝ) (1 / 4)} (bottomPicture n (w f) (v f)) (bottomVertices (v f))
        fun _ => ∅ := by
  choose A hA hA' hreg using hpic
  have hb := fun f => hasPicture_bottom hk (hA f) (hA' f)
  have hcar : ∀ p ∈ W'.carrier, p ∉ ⋃ f, thickChart (κ f) (ε f) '' {p | 0 < p 0} →
      p ∈ W.carrier := by
    rintro _ ⟨x, hx, rfl⟩ hxU
    exact mem_image_of_mem _ (hag.1.superset ⟨hx, hxU⟩).1
  refine ⟨⟨⟨fun f k hfk => inter_pairsOver_boundary hk hb hag hB hδ0 hfk, ?_⟩,
    ⟨fun f k hfk => hasPicture_interior hk hε hw hb hag hI hδ0 hδ hfk, ?_⟩, fun f => (hb f).mono
      ((hk.injOn_thickChart f (ε f)).mono fun p hp => hp.1) fun p hp => ⟨hp.1, hp.2.trans
        (by norm_num)⟩, fun f p hp hpW => ?_, fun f p hp hpW => ?_⟩, hb⟩
  · intro p hp hpb
    refine hB.ends p (hcar p hp fun h => ?_) hpb
    obtain ⟨g, q, hq, rfl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S))
      ((hk.isOrientedChart g (ε g)).fst_mem_interior hq) hpb
  · intro p hp hpi
    refine hI.crossings p (hcar p hp fun h => ?_) hpi
    obtain ⟨g, q, hq, rfl⟩ := mem_iUnion.1 h
    obtain ⟨e, he⟩ := mem_iUnion.1 hpi
    exact hk.apply_notMem_edgeSet g e (p := !₂[q 0, q 1]) hq he
  · have hp0 : 0 < p 0 := lt_of_lt_of_le (by norm_num) hp
    obtain ⟨q, ⟨⟨i, -, rfl⟩, hq0⟩, hqp⟩ := (hA f).2.1.subset ⟨hpW, mem_image_of_mem _ hp0⟩
    rw [← hk.injOn_thickChart f (ε f) hq0 hp0 hqp] at hp
    norm_num at hp
  · obtain ⟨x, hx, hxp⟩ := hpW
    obtain ⟨y, hy, rfl⟩ := (hA f).1.subset ⟨hx, p, hp, hxp.symm⟩
    exact hreg f p ⟨y, hy.1, hk.injOn_thickChart f (ε f) hy.2 hp hxp⟩

end Assembly

end FurtherTheorems.SLnInjective
