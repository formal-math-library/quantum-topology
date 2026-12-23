/-
The facets of the walls of a foam outside a set.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.LinkPoly.FoamEvaluation.CollarFacets
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackColouring
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Walls outside a set

A foam between webs that has, off a closed convex set, only triangles in the walls over the lower
web is cut there by upright planes: over an inner point of a segment off the set at most two
triangles meet along an edge, so all triangles over it lie in one facet, that of the collars over
this segment at the two ends.  Every triangle that leaves the set has such a point.

* `FloerLinks.OneLine.false_of_overlap`, `FloerLinks.OneLine.eq_facet_of_mem`: neighbours
  in a wall.
* `FloerLinks.OneLine.facet_eq_bottomSide`, `FloerLinks.OneLine.facet_eq_topSide`: the
  facet of a triangle over a segment off the set.
* `FloerLinks.OneLine.mem_closure_wallPoints`: in a strictly convex set's walls such points
  are dense in every triangle that leaves the set.
-/

namespace FloerLinks.OneLine

open GlFoam GlFoam.Triangulation Set

/-- The upright plane through the line of the points `a + u • (b - a)`, in the coordinates `u` and
the height. -/
noncomputable def wallPoint (a b : ℝ × ℝ) (q : ℝ × ℝ) : (ℝ × ℝ) × ℝ :=
  (AffineMap.lineMap a b q.1, q.2)

/-- The coordinates of a wall are continuous. -/
theorem continuous_wallPoint (a b : ℝ × ℝ) : Continuous (wallPoint a b) := by
  unfold wallPoint
  simp only [AffineMap.lineMap_apply_module]
  fun_prop

/-- The coordinates of a wall over a segment determine the point. -/
theorem wallPoint_injective {a b : ℝ × ℝ} (h : a ≠ b) : Function.Injective (wallPoint a b) :=
  fun _ _ e => Prod.ext ((AffineMap.lineMap_injective ℝ h) (Prod.ext_iff.1 e).1)
    (Prod.ext_iff.1 e).2

/-- Two vectors of independent sides of a triangle give no vanishing combination but the trivial
one. -/
theorem eq_zero_of_combination {E : Type*} [AddCommGroup E] [Module ℝ E] {v : Fin 3 → E}
    (hv : AffineIndependent ℝ v) {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    {α β : ℝ} (h : α • (v j - v i) + β • (v l - v i) = 0) : α = 0 ∧ β = 0 := by
  classical
  have key := affineIndependent_iff.1 hv {i, j, l}
    (fun m => if m = i then -(α + β) else if m = j then α else β)
    (by simp [hij, hil, hjl, Ne.symm hij, Ne.symm hil, Ne.symm hjl])
    (by
      simp only [Finset.sum_insert (show i ∉ ({j, l} : Finset (Fin 3)) by simp [hij, hil]),
        Finset.sum_insert (show j ∉ ({l} : Finset (Fin 3)) by simp [hjl]), Finset.sum_singleton,
        if_pos, if_neg (Ne.symm hij), if_neg (Ne.symm hil), if_neg (Ne.symm hjl)]
      rw [← h]
      module)
  exact ⟨by simpa [Ne.symm hij] using key j (by simp),
    by simpa [Ne.symm hil, Ne.symm hjl] using key l (by simp)⟩

variable {Γ Γ' : PlaneWeb} {U : Set (ℝ × ℝ)} {W : FoamBetween Γ Γ'}

/-- Two triangles on one side of a common side in one plane overlap, which they may not. -/
theorem false_of_overlap {t t' : Fin W.numTriangles} {i j l i' j' l' : Fin 3} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l)
    (hi : W.vertex t' i' = W.vertex t i) (hj : W.vertex t' j' = W.vertex t j) {α β : ℝ}
    (hβ : 0 < β)
    (h : W.vertex t' l' - W.vertex t i =
      α • (W.vertex t j - W.vertex t i) + β • (W.vertex t l - W.vertex t i))
    (hcommon : range (W.vertex t) ∩ range (W.vertex t') ⊆ {W.vertex t i, W.vertex t j}) :
    False := by
  set A := W.vertex t i with hA
  set B := W.vertex t j with hB
  set C := W.vertex t l with hC
  set C' := W.vertex t' l' with hC'
  set ε : ℝ := 1 / (2 * (1 + |α| + β)) with hε
  have hden : (0 : ℝ) < 2 * (1 + |α| + β) := by positivity
  have hε0 : 0 < ε := by positivity
  have hε1 : ε * (2 * (1 + |α| + β)) = 1 := by rw [hε]; field_simp
  have hεα : |ε * α| ≤ ε * |α| := by rw [abs_mul, abs_of_pos hε0]
  obtain ⟨hlo, hhi⟩ := abs_le.1 hεα
  set X := (1 - ε) • ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) + ε • C' with hX
  have hX' : X = (1 - ((1 - ε) / 2 + ε * α) - ε * β) • A + ((1 - ε) / 2 + ε * α) • B +
      (ε * β) • C := by
    rw [hX, show C' = A + (α • (B - A) + β • (C - A)) by rw [← h]; abel]
    module
  have mem : ∀ (u : Fin W.numTriangles) (a b c : Fin 3) (x y z : ℝ), 0 ≤ x → 0 ≤ y → 0 ≤ z →
      x + y + z = 1 →
      x • W.vertex u a + y • W.vertex u b + z • W.vertex u c ∈
        convexHull ℝ (range (W.vertex u)) := fun u a b c x y z hx hy hz hxyz => by
    have := (convex_convexHull ℝ (range (W.vertex u))).sum_mem (t := Finset.univ)
      (w := ![x, y, z]) (z := ![W.vertex u a, W.vertex u b, W.vertex u c])
      (fun m _ => by fin_cases m <;> simp [hx, hy, hz]) (by simp [Fin.sum_univ_three, hxyz])
      fun m _ => by
        fin_cases m <;> exact subset_convexHull ℝ _ (mem_range_self _)
    simpa [Fin.sum_univ_three] using this
  have h₁ : X ∈ convexHull ℝ (range (W.vertex t)) := by
    rw [hX']
    refine mem t i j l _ _ _ ?_ ?_ (by positivity) (by ring) <;> nlinarith [hε1, hε0, hβ,
      abs_nonneg α]
  have h₂ : X ∈ convexHull ℝ (range (W.vertex t')) := by
    have e : X = ((1 - ε) / 2) • W.vertex t' i' + ((1 - ε) / 2) • W.vertex t' j' +
        ε • W.vertex t' l' := by rw [hX, hi, hj]; module
    rw [e]
    refine mem t' i' j' l' _ _ _ ?_ ?_ hε0.le (by ring) <;> nlinarith [hε1, hε0, hβ, abs_nonneg α]
  have h₃ := convexHull_mono hcommon (W.embedded.2.2.1 t t' ⟨h₁, h₂⟩ |>
    (show convexHull ℝ (id '' (range (W.vertex t) ∩ range (W.vertex t'))) ⊆ _ by rw [image_id]))
  rw [convexHull_pair, segment_eq_image'] at h₃
  obtain ⟨κ, -, hκ⟩ := h₃
  have hzero : ((1 - ε) / 2 + ε * α - κ) • (B - A) + (ε * β) • (C - A) = 0 := by
    have := hX'.symm.trans hκ.symm
    linear_combination (norm := module) this
  have := (eq_zero_of_combination (W.embedded.2.1 t) hij hil hjl hzero).2
  exact (mul_pos hε0 hβ).ne' this

/-- The hypothesis of the lemmas below: off the set the foam has only walls over the lower web. -/
def HasWalls (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') : Prop :=
  Convex ℝ U ∧ IsClosed U ∧
    (∀ t, (∃ i, (W.vertex t i).1 ∉ U) → convexHull ℝ (range (W.vertex t)) ⊆
      (FoamCat.webSupport Γ \ interior U) ×ˢ Icc (0 : ℝ) 1) ∧
    (FoamCat.webSupport Γ \ U) ×ˢ Icc (0 : ℝ) 1 ⊆ FoamCat.foamSupport W

/-- A triangle over an inner point of a segment off the set lies in the plane over the segment. -/
theorem exists_wallPoint_eq (hW : HasWalls U W) {e : Fin Γ.numEdges} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hout : AffineMap.lineMap (Γ.tail e) (Γ.head e) s ∉ U)
    {t : Fin W.numTriangles} {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (range (W.vertex t)))
    (hx₁ : x.1 = AffineMap.lineMap (Γ.tail e) (Γ.head e) s) (i : Fin 3) :
    ∃ q, W.vertex t i = wallPoint (Γ.tail e) (Γ.head e) q := by
  obtain ⟨hU, -, hwall, -⟩ := hW
  have hleave : ∃ i, (W.vertex t i).1 ∉ U := by
    by_contra hall
    push Not at hall
    refine hout (hx₁ ▸ ?_)
    exact convexHull_min (t := Prod.fst ⁻¹' U) (range_subset_iff.2 hall)
      (hU.linear_preimage (LinearMap.fst ℝ (ℝ × ℝ) ℝ)) hx
  set a := Γ.tail e with ha
  set b := Γ.head e with hb
  have hne : a ≠ b := Γ.tail_ne_head e
  have hself : x.1 ∈ segment ℝ a b := by
    rw [hx₁, segment_eq_image_lineMap]
    exact ⟨s, Ioo_subset_Icc_self hs, rfl⟩
  have hother : ∀ e' ≠ e, x.1 ∉ segment ℝ (Γ.tail e') (Γ.head e') := fun e' he' hm => by
    rcases (Γ.meet e e' (Ne.symm he') ⟨hself, hm⟩).1 with h | h
    · have : s = 0 := (AffineMap.lineMap_injective ℝ hne)
        (by rw [← hx₁, h, AffineMap.lineMap_apply_zero])
      exact hs.1.ne' this
    · have : s = 1 := (AffineMap.lineMap_injective ℝ hne)
        (by rw [← hx₁, show x.1 = b from h, AffineMap.lineMap_apply_one])
      exact hs.2.ne this
  have hopen : IsOpen (⋃ e' ∈ {e' | e' ≠ e}, segment ℝ (Γ.tail e') (Γ.head e'))ᶜ :=
    ((Set.toFinite _).isClosed_biUnion fun e' _ =>
      (convexHull_pair (𝕜 := ℝ) (Γ.tail e') (Γ.head e')) ▸
        (Set.toFinite _).isClosed_convexHull (𝕜 := ℝ)).isOpen_compl
  set v := W.vertex t i
  have hcont : Continuous fun ε : ℝ => (1 - ε) • x.1 + ε • v.1 := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage hcont) 0
    (by simpa using fun e' he' => hother e' he')
  set ε := min (δ / 2) 1 with hεdef
  have hε0 : 0 < ε := lt_min (by linarith) one_pos
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hmem : (1 - ε) • x + ε • v ∈ convexHull ℝ (range (W.vertex t)) :=
    convex_convexHull ℝ _ hx (subset_convexHull ℝ _ (mem_range_self i))
      (by linarith [min_le_right (δ / 2) 1]) hε0.le (by ring)
  obtain ⟨e', he'⟩ := mem_iUnion.1 ((hwall t hleave hmem).1.1)
  obtain rfl : e' = e := by
    by_contra hne'
    exact hball (show ε ∈ Metric.ball (0 : ℝ) δ by
      simp [abs_of_pos hε0, hεδ]) (mem_biUnion (x := e') hne' (by simpa using he'))
  rw [segment_eq_image_lineMap] at he'
  obtain ⟨u, -, hu⟩ := he'
  refine ⟨(s + (u - s) / ε, v.2), Prod.ext ?_ rfl⟩
  show v.1 = AffineMap.lineMap a b (s + (u - s) / ε)
  simp only [AffineMap.lineMap_apply_module, Prod.smul_fst, Prod.fst_add] at hu hx₁ ⊢
  have hv : ε • v.1 = ((1 - u) • a + u • b) - (1 - ε) • ((1 - s) • a + s • b) := by
    rw [← hx₁, hu]; abel
  apply smul_right_injective (ℝ × ℝ) hε0.ne'
  show ε • v.1 = ε • _
  simp only [hv, smul_add, smul_smul]
  rw [    show ε * (1 - (s + (u - s) / ε)) = ε - ε * s - (u - s) by field_simp; ring,
    show ε * (s + (u - s) / ε) = ε * s + (u - s) by field_simp]
  module

/-- Two vertices of a triangle are the ends of one of its sides. -/
theorem exists_edge_eq {t : Fin W.numTriangles} {i j : Fin 3} (h : i ≠ j) :
    ∃ k, edge W.vertex (t, k) = s(W.vertex t i, W.vertex t j) := by
  rcases (show j = i + 1 ∨ i = j + 1 by omega) with rfl | rfl
  · exact ⟨i, rfl⟩
  · exact ⟨j, Sym2.eq_swap⟩

/-- **Two triangles over one point of a wall, not a vertex, lie in one facet.** -/
theorem eq_facet_of_mem (hW : HasWalls U W) {e : Fin Γ.numEdges} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hout : AffineMap.lineMap (Γ.tail e) (Γ.head e) s ∉ U)
    {x : (ℝ × ℝ) × ℝ} (hx₁ : x.1 = AffineMap.lineMap (Γ.tail e) (Γ.head e) s)
    (hxv : ∀ u k, x ≠ W.vertex u k) {t t' : Fin W.numTriangles}
    (ht : x ∈ convexHull ℝ (range (W.vertex t))) (ht' : x ∈ convexHull ℝ (range (W.vertex t'))) :
    W.toFoam.facet t = W.toFoam.facet t' := by
  classical
  rcases eq_or_ne t t' with rfl | htt
  · rfl
  set P := Finset.univ.image (W.vertex t) with hP
  set Q := Finset.univ.image (W.vertex t') with hQ
  have hx : x ∈ convexHull ℝ ((P ∩ Q : Finset _) : Set ((ℝ × ℝ) × ℝ)) := by
    have h := W.embedded.2.2.1 t t' ⟨ht, ht'⟩
    rw [image_id] at h
    simpa [hP, hQ] using h
  have hcardP : P.card = 3 := by
    rw [hP, Finset.card_image_of_injective _ (W.vertex_injective t), Finset.card_univ,
      Fintype.card_fin]
  have hcardQ : Q.card = 3 := by
    rw [hQ, Finset.card_image_of_injective _ (W.vertex_injective t'), Finset.card_univ,
      Fintype.card_fin]
  have hle : (P ∩ Q).card ≤ 2 := by
    by_contra hlt
    have e₁ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left : P ∩ Q ⊆ P) (by omega)
    have e₂ := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : P ∩ Q ⊆ Q) (by omega)
    exact htt (W.triangle_injective (e₁.symm.trans e₂))
  have hge : 2 ≤ (P ∩ Q).card := by
    by_contra hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (by omega : (P ∩ Q).card ≤ 1) with h | h
    · simp [Finset.card_eq_zero.1 h] at hx
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h
      rw [hv, Finset.coe_singleton, convexHull_singleton] at hx
      have hvP : v ∈ P := Finset.inter_subset_left (hv ▸ Finset.mem_singleton_self v)
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hvP
      exact hxv t k (hx.trans hk.symm)
  obtain ⟨A, B, hAB, hPQ⟩ := Finset.card_eq_two.1 (le_antisymm hle hge)
  have hsub : ∀ v ∈ ({A, B} : Finset _), v ∈ range (W.vertex t) ∧ v ∈ range (W.vertex t') := by
    intro v hv
    rw [← hPQ] at hv
    simpa [hP, hQ] using hv
  obtain ⟨⟨i, hi⟩, i', hi'⟩ := hsub A (by simp)
  obtain ⟨⟨j, hj⟩, j', hj'⟩ := hsub B (by simp)
  have hij : i ≠ j := fun h => hAB (by rw [← hi, ← hj, h])
  have hij' : i' ≠ j' := fun h => hAB (by rw [← hi', ← hj', h])
  obtain ⟨k, hk⟩ := exists_edge_eq (W := W) (t := t) hij
  obtain ⟨k', hk'⟩ := exists_edge_eq (W := W) (t := t') hij'
  rw [hi, hj] at hk
  rw [hi', hj'] at hk'
  refine Quot.sound ⟨htt, k, k', hk.trans hk'.symm, ?_⟩
  have hmem₁ : (t, k) ∈ sidesAlong W.vertex (t, k) := by simp [sidesAlong]
  have hmem₂ : (t', k') ∈ sidesAlong W.vertex (t, k) := by simp [sidesAlong, hk, hk']
  have h2 : 2 ≤ (sidesAlong W.vertex (t, k)).card := Finset.one_lt_card.2
    ⟨_, hmem₁, _, hmem₂, fun h => htt (congrArg Prod.fst h)⟩
  have h3 := W.sides_le (t, k)
  unfold Triangulation.IsRegular
  by_contra hnot
  obtain ⟨⟨u, m⟩, hu, hu₁, hu₂⟩ : ∃ z ∈ sidesAlong W.vertex (t, k), z ≠ (t, k) ∧ z ≠ (t', k') := by
    by_contra hno
    push Not at hno
    have : sidesAlong W.vertex (t, k) ⊆ {(t, k), (t', k')} := fun z hz => by
      rcases eq_or_ne z (t, k) with rfl | h
      · simp
      · simp [hno z hz h]
    have := (Finset.card_le_card this).trans Finset.card_le_two
    omega
  have huedge : edge W.vertex (u, m) = s(A, B) := by
    rw [← hk]; simpa [sidesAlong] using hu
  have side_ne : ∀ (w : Fin W.numTriangles) (m m' : Fin 3),
      edge W.vertex (w, m) = edge W.vertex (w, m') → m = m' := fun w m m' he => by
    unfold edge tail head at he
    rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h, h'⟩
    · exact W.vertex_injective _ h
    · have e₁ := W.vertex_injective _ h
      have e₂ := W.vertex_injective _ h'
      omega
  have hut : u ≠ t := fun h => hu₁ (Prod.ext h (by
    subst h; exact side_ne u m k (huedge.trans hk.symm)))
  have hut' : u ≠ t' := fun h => hu₂ (Prod.ext h (by
    subst h; exact side_ne u m k' (huedge.trans hk'.symm)))
  obtain ⟨iu, hiu⟩ : A ∈ range (W.vertex u) := by
    have : A ∈ edge W.vertex (u, m) := by rw [huedge]; simp
    rcases Sym2.mem_iff.1 this with h | h <;> exact ⟨_, h.symm⟩
  obtain ⟨ju, hju⟩ : B ∈ range (W.vertex u) := by
    have : B ∈ edge W.vertex (u, m) := by rw [huedge]; simp
    rcases Sym2.mem_iff.1 this with h | h <;> exact ⟨_, h.symm⟩
  have hiju : iu ≠ ju := fun h => hAB (by rw [← hiu, ← hju, h])
  have hxu : x ∈ convexHull ℝ (range (W.vertex u)) := by
    refine convexHull_mono ?_ hx
    rw [hPQ]
    simp [insert_subset_iff, ← hiu, ← hju]
  have third : ∀ a b : Fin 3, a ≠ b → ∃ l, a ≠ l ∧ b ≠ l := by decide
  obtain ⟨l, hil, hjl⟩ := third i j hij
  obtain ⟨l', hil', hjl'⟩ := third i' j' hij'
  obtain ⟨lu, hilu, hjlu⟩ := third iu ju hiju
  obtain ⟨qA, hqA⟩ := exists_wallPoint_eq hW hs hout ht hx₁ i
  obtain ⟨qB, hqB⟩ := exists_wallPoint_eq hW hs hout ht hx₁ j
  obtain ⟨qC, hqC⟩ := exists_wallPoint_eq hW hs hout ht hx₁ l
  have diff : ∀ q q' : ℝ × ℝ, wallPoint (Γ.tail e) (Γ.head e) q -
      wallPoint (Γ.tail e) (Γ.head e) q' =
        ((q.1 - q'.1) • (Γ.head e - Γ.tail e), q.2 - q'.2) := fun q q' => by
    refine Prod.ext ?_ rfl
    simp only [wallPoint, AffineMap.lineMap_apply_module, Prod.fst_sub]
    module
  set D := (qB.1 - qA.1) * (qC.2 - qA.2) - (qB.2 - qA.2) * (qC.1 - qA.1) with hD
  have hD0 : D ≠ 0 := by
    intro h0
    have zero₁ : (qC.2 - qA.2) • (W.vertex t j - W.vertex t i) +
        (-(qB.2 - qA.2)) • (W.vertex t l - W.vertex t i) = 0 := by
      rw [hqA, hqB, hqC, diff, diff]
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, Prod.fst_add, smul_smul, ← add_smul, Prod.fst_zero]
        rw [show (qC.2 - qA.2) * (qB.1 - qA.1) + -(qB.2 - qA.2) * (qC.1 - qA.1) = 0 by
          rw [hD] at h0; linarith, zero_smul]
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Prod.snd_zero]; ring
    have zero₂ : (qC.1 - qA.1) • (W.vertex t j - W.vertex t i) +
        (-(qB.1 - qA.1)) • (W.vertex t l - W.vertex t i) = 0 := by
      rw [hqA, hqB, hqC, diff, diff]
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, Prod.fst_add, smul_smul, ← add_smul, Prod.fst_zero]
        rw [show (qC.1 - qA.1) * (qB.1 - qA.1) + -(qB.1 - qA.1) * (qC.1 - qA.1) = 0 by ring,
          zero_smul]
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Prod.snd_zero]
        rw [hD] at h0; linarith
    have e₁ := (eq_zero_of_combination (W.embedded.2.1 t) hij hil hjl zero₁).2
    have e₂ := (eq_zero_of_combination (W.embedded.2.1 t) hij hil hjl zero₂).2
    have : qB = qA := Prod.ext (by linarith) (by linarith)
    exact hij (W.vertex_injective t (by rw [hqA, hqB, this]))
  have span : ∀ q, ∃ α β : ℝ, wallPoint (Γ.tail e) (Γ.head e) q - W.vertex t i =
      α • (W.vertex t j - W.vertex t i) + β • (W.vertex t l - W.vertex t i) := fun q => by
    refine ⟨((q.1 - qA.1) * (qC.2 - qA.2) - (q.2 - qA.2) * (qC.1 - qA.1)) / D,
      ((qB.1 - qA.1) * (q.2 - qA.2) - (qB.2 - qA.2) * (q.1 - qA.1)) / D, ?_⟩
    rw [hqA, hqB, hqC, diff, diff, diff]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_fst, Prod.fst_add, smul_smul, ← add_smul]
      congr 1
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD0, hD]
      ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD0, hD]
      ring
  obtain ⟨q', hq'⟩ := exists_wallPoint_eq hW hs hout ht' hx₁ l'
  obtain ⟨qu, hqu⟩ := exists_wallPoint_eq hW hs hout hxu hx₁ lu
  obtain ⟨α', β', h'⟩ := span q'
  obtain ⟨α₂, β₂, h₂⟩ := span qu
  rw [← hq'] at h'
  rw [← hqu] at h₂
  have common : ∀ v w : Fin W.numTriangles, v ≠ w → A ∈ range (W.vertex v) →
      A ∈ range (W.vertex w) → B ∈ range (W.vertex v) → B ∈ range (W.vertex w) →
      range (W.vertex v) ∩ range (W.vertex w) ⊆ {A, B} := by
    intro v w hvw hAv hAw hBv hBw z hz
    by_contra hne
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hne
    set S : Finset ((ℝ × ℝ) × ℝ) := {A, B, z}
    have hS : S.card = 3 := by
      simp [S, hAB, Ne.symm hne.1, Ne.symm hne.2]
    have e₁ : Finset.univ.image (W.vertex v) = S := (Finset.eq_of_subset_of_card_le
      (by simp [S, Finset.subset_iff]; exact ⟨hAv, hBv, hz.1⟩) (by
        rw [hS, Finset.card_image_of_injective _ (W.vertex_injective v), Finset.card_univ,
          Fintype.card_fin])).symm
    have e₂ : Finset.univ.image (W.vertex w) = S := (Finset.eq_of_subset_of_card_le
      (by simp [S, Finset.subset_iff]; exact ⟨hAw, hBw, hz.2⟩) (by
        rw [hS, Finset.card_image_of_injective _ (W.vertex_injective w), Finset.card_univ,
          Fintype.card_fin])).symm
    exact hvw (W.triangle_injective (e₁.trans e₂.symm))
  have no : ∀ (v : Fin W.numTriangles) (a b c : Fin 3) (α β : ℝ), v ≠ t → a ≠ b → a ≠ c → b ≠ c →
      W.vertex v a = A → W.vertex v b = B →
      W.vertex v c - W.vertex t i =
        α • (W.vertex t j - W.vertex t i) + β • (W.vertex t l - W.vertex t i) → β < 0 := by
    intro v a b c α β hvt hab hac hbc ha hb h
    rcases lt_trichotomy β 0 with h0 | h0 | h0
    · exact h0
    · subst h0
      exfalso
      have hz : (-α) • (W.vertex v b - W.vertex v a) +
          (1 : ℝ) • (W.vertex v c - W.vertex v a) = 0 := by
        rw [ha, hb, ← hi, h, hj, hi]; module
      exact one_ne_zero (eq_zero_of_combination (W.embedded.2.1 v) hab hac hbc hz).2
    · refine (false_of_overlap (t := t) (t' := v) (l' := c) hij hil hjl (ha.trans hi.symm)
        (hb.trans hj.symm) h0 h ?_).elim
      rw [hi, hj]
      exact common t v (Ne.symm hvt) ⟨i, hi⟩ ⟨a, ha⟩ ⟨j, hj⟩ ⟨b, hb⟩
  have hβ' := no t' i' j' l' α' β' (Ne.symm htt) hij' hil' hjl' hi' hj' h'
  have hβ₂ := no u iu ju lu α₂ β₂ hut hiju hilu hjlu hiu hju h₂
  refine false_of_overlap (t := t') (t' := u) (l' := lu) hij' hil' hjl' (hiu.trans hi'.symm)
    (hju.trans hj'.symm) (β := β₂ / β') (α := α₂ - β₂ / β' * α')
    (div_pos_of_neg_of_neg hβ₂ hβ') ?_ ?_
  · rw [hi', hj', ← hi, h₂, h', smul_add, smul_smul, smul_smul,
      div_mul_cancel₀ β₂ hβ'.ne, hj]
    module
  · rw [hi', hj']
    exact common t' u (Ne.symm hut') ⟨i', hi'⟩ ⟨iu, hiu⟩ ⟨j', hj'⟩ ⟨ju, hju⟩

/-- A plane with finitely many points left out, drawn in an open rectangle, is connected. -/
theorem isPreconnected_rectangle_sdiff {α β : ℝ} (hαβ : α < β) {V : Set (ℝ × ℝ)} (hV : V.Finite) :
    IsPreconnected (Ioo α β ×ˢ Ioo (0 : ℝ) 1 \ V) := by
  set g : ℝ × ℝ → ℝ × ℝ := fun p =>
    (α + (β - α) * (Real.arctan p.1 / Real.pi + 1 / 2), Real.arctan p.2 / Real.pi + 1 / 2) with hg
  have hπ := Real.pi_pos
  have hinj : Function.Injective g := fun p q h => by
    simp only [hg, Prod.mk.injEq, add_left_inj, add_right_inj] at h
    have h₁ := mul_left_cancel₀ (by linarith : β - α ≠ 0) h.1
    rw [add_left_inj] at h₁
    exact Prod.ext (Real.arctan_injective ((div_left_inj' hπ.ne').1 h₁))
      (Real.arctan_injective ((div_left_inj' hπ.ne').1 h.2))
  have himage : g '' (g ⁻¹' V)ᶜ = Ioo α β ×ˢ Ioo (0 : ℝ) 1 \ V := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, hp⟩
      have hb : ∀ u, Real.arctan u / Real.pi + 1 / 2 ∈ Ioo (0 : ℝ) 1 := fun u => by
        have h := abs_lt.1 (abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan u],
          Real.arctan_lt_pi_div_two u⟩)
        constructor <;> field_simp <;> linarith [h.1, h.2]
      obtain ⟨h₁, h₂⟩ := hb p.1
      refine ⟨⟨?_, ?_⟩, hb p.2⟩ <;> simp only [hg] <;> nlinarith
    · rintro ⟨⟨hq₁, hq₂⟩, hqV⟩
      have hv : ∀ r ∈ Ioo (0 : ℝ) 1, Real.arctan (Real.tan ((r - 1 / 2) * Real.pi)) / Real.pi +
          1 / 2 = r := fun r hr => by
        rw [Real.arctan_tan (by nlinarith [hr.1]) (by nlinarith [hr.2])]
        field_simp
        ring
      have hr : (q.1 - α) / (β - α) ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith [hq₁.1]) (by linarith),
          (div_lt_one (by linarith)).2 (by linarith [hq₁.2])⟩
      have hgq : g (Real.tan (((q.1 - α) / (β - α) - 1 / 2) * Real.pi),
          Real.tan ((q.2 - 1 / 2) * Real.pi)) = q := by
        simp only [hg, hv _ hr, hv _ hq₂]
        refine Prod.ext ?_ rfl
        show α + (β - α) * ((q.1 - α) / (β - α)) = q.1
        rw [mul_div_cancel₀ _ (by linarith : β - α ≠ 0)]
        ring
      exact ⟨_, fun h => hqV (hgq ▸ h), hgq⟩
  rw [← himage]
  refine ((Set.Countable.isConnected_compl_of_one_lt_rank ?_
    (hV.preimage hinj.injOn).countable).isPreconnected).image g
      (by simp only [hg]; fun_prop : Continuous g).continuousOn
  rw [← Module.finrank_eq_rank ℝ (ℝ × ℝ), Module.finrank_prod, Module.finrank_self]
  norm_num

/-- Over an interval of a segment off the set a quantity that the triangles at a point share is
constant. -/
theorem eq_over_interval (hW : HasWalls U W) {e : Fin Γ.numEdges} {α β : ℝ} (hαβ : α < β)
    (h₀ : 0 ≤ α) (h₁ : β ≤ 1)
    (hout : ∀ s ∈ Ioo α β, AffineMap.lineMap (Γ.tail e) (Γ.head e) s ∉ U)
    {ι : Type*} (f : Fin W.numTriangles → ι)
    (hf : ∀ p ∈ Ioo α β ×ˢ Ioo (0 : ℝ) 1,
      (∀ u k, wallPoint (Γ.tail e) (Γ.head e) p ≠ W.vertex u k) → ∀ u u',
      wallPoint (Γ.tail e) (Γ.head e) p ∈ convexHull ℝ (range (W.vertex u)) →
      wallPoint (Γ.tail e) (Γ.head e) p ∈ convexHull ℝ (range (W.vertex u')) → f u = f u')
    {q q' : ℝ × ℝ} (hq : q ∈ Ioo α β ×ˢ Ioo (0 : ℝ) 1) (hq' : q' ∈ Ioo α β ×ˢ Ioo (0 : ℝ) 1)
    (hqv : ∀ u k, wallPoint (Γ.tail e) (Γ.head e) q ≠ W.vertex u k)
    (hqv' : ∀ u k, wallPoint (Γ.tail e) (Γ.head e) q' ≠ W.vertex u k)
    {t t' : Fin W.numTriangles}
    (ht : wallPoint (Γ.tail e) (Γ.head e) q ∈ convexHull ℝ (range (W.vertex t)))
    (ht' : wallPoint (Γ.tail e) (Γ.head e) q' ∈ convexHull ℝ (range (W.vertex t'))) :
    f t = f t' := by
  classical
  set w := wallPoint (Γ.tail e) (Γ.head e) with hw
  set Ω := Ioo α β ×ˢ Ioo (0 : ℝ) 1 \ w ⁻¹' (range fun p : Fin W.numTriangles × Fin 3 =>
    W.vertex p.1 p.2) with hΩ
  have hconn : IsPreconnected Ω := isPreconnected_rectangle_sdiff hαβ
    ((Set.finite_range _).preimage (wallPoint_injective (Γ.tail_ne_head e)).injOn)
  set C : Set (Fin W.numTriangles) → Set (ℝ × ℝ) :=
    fun S => ⋃ u ∈ S, w ⁻¹' convexHull ℝ (range (W.vertex u)) with hC
  have hclosed : ∀ S, IsClosed (C S) := fun S => S.toFinite.isClosed_biUnion fun u _ =>
    ((Set.finite_range _).isClosed_convexHull (𝕜 := ℝ)).preimage (continuous_wallPoint _ _)
  have hmemΩ : ∀ {p : ℝ × ℝ}, p ∈ Ioo α β ×ˢ Ioo (0 : ℝ) 1 → (∀ u k, w p ≠ W.vertex u k) → p ∈ Ω :=
    fun hp hv => ⟨hp, fun ⟨z, hz⟩ => hv z.1 z.2 hz.symm⟩
  have hin : ∀ p ∈ Ioo α β ×ˢ Ioo (0 : ℝ) 1, p.1 ∈ Ioo (0 : ℝ) 1 := fun p hp =>
    ⟨h₀.trans_lt hp.1.1, hp.1.2.trans_le h₁⟩
  have hcov : Ω ⊆ C {u | f u = f t} ∪
      C {u | f u ≠ f t} := fun p hp => by
    have hsupp : w p ∈ FoamCat.foamSupport W := hW.2.2.2 ⟨⟨mem_iUnion.2 ⟨e, by
      rw [segment_eq_image_lineMap]
      exact ⟨p.1, Ioo_subset_Icc_self (hin p hp.1), rfl⟩⟩, hout _ hp.1.1⟩,
      Ioo_subset_Icc_self hp.1.2⟩
    obtain ⟨u, hu⟩ := mem_iUnion.1 hsupp
    by_cases hfu : f u = f t
    · exact Or.inl (mem_biUnion (x := u) hfu hu)
    · exact Or.inr (mem_biUnion (x := u) hfu hu)
  by_contra hne
  obtain ⟨p, hp, hp₁, hp₂⟩ := isPreconnected_closed_iff.1 hconn _ _ (hclosed _) (hclosed _) hcov
    ⟨q, hmemΩ hq hqv, mem_biUnion (x := t) rfl ht⟩
    ⟨q', hmemΩ hq' hqv', mem_biUnion (x := t') (Ne.symm hne) ht'⟩
  obtain ⟨u, hu, hpu⟩ := mem_iUnion₂.1 hp₁
  obtain ⟨u', hu', hpu'⟩ := mem_iUnion₂.1 hp₂
  exact hu' ((hf p hp.1 (fun z k h => hp.2 ⟨(z, k), h.symm⟩) u' u hpu' hpu).trans hu)

/-- Over an interval of a segment off the set all triangles lie in one facet. -/
theorem facet_eq_over_interval (hW : HasWalls U W) {e : Fin Γ.numEdges} {α β : ℝ} (hαβ : α < β)
    (h₀ : 0 ≤ α) (h₁ : β ≤ 1)
    (hout : ∀ s ∈ Ioo α β, AffineMap.lineMap (Γ.tail e) (Γ.head e) s ∉ U)
    {q q' : ℝ × ℝ} (hq : q ∈ Ioo α β ×ˢ Ioo (0 : ℝ) 1) (hq' : q' ∈ Ioo α β ×ˢ Ioo (0 : ℝ) 1)
    (hqv : ∀ u k, wallPoint (Γ.tail e) (Γ.head e) q ≠ W.vertex u k)
    (hqv' : ∀ u k, wallPoint (Γ.tail e) (Γ.head e) q' ≠ W.vertex u k)
    {t t' : Fin W.numTriangles}
    (ht : wallPoint (Γ.tail e) (Γ.head e) q ∈ convexHull ℝ (range (W.vertex t)))
    (ht' : wallPoint (Γ.tail e) (Γ.head e) q' ∈ convexHull ℝ (range (W.vertex t'))) :
    W.toFoam.facet t = W.toFoam.facet t' :=
  eq_over_interval hW hαβ h₀ h₁ hout W.toFoam.facet
    (fun _ hp hv _ _ hu hu' => eq_facet_of_mem hW ⟨h₀.trans_lt hp.1.1, hp.1.2.trans_le h₁⟩
      (hout _ hp.1) rfl hv hu hu') hq hq' hqv hqv' ht ht'

/-- A triangle of a fan with two corners at the height of its rim stands on the segment. -/
theorem eq_zero_of_two_low {a b : ℝ × ℝ} {z z' : ℝ} (hz : z' ≠ z) (hm : (z + z') / 2 ≠ z)
    (j : Fin 4) (l₁ l₂ : Fin 3) (hne : collarFan a b z z' j l₁ ≠ collarFan a b z z' j l₂)
    (h₁ : (collarFan a b z z' j l₁).2 = z) (h₂ : (collarFan a b z z' j l₂).2 = z) :
    j = 0 ∧ (collarFan a b z z' j l₁).1 + (collarFan a b z z' j l₂).1 = a + b := by
  obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  all_goals obtain rfl | rfl | rfl : l₁ = 0 ∨ l₁ = 1 ∨ l₁ = 2 := by omega
  all_goals obtain rfl | rfl | rfl : l₂ = 0 ∨ l₂ = 1 ∨ l₂ = 2 := by omega
  all_goals simp_all [collarFan, add_comm]

/-- A triangle standing on a segment in one of the two planes holds, over each inner point of the
segment, points inside the slab that are no vertices. -/
theorem exists_point_over {a b : ℝ × ℝ} (hab : a ≠ b) {z₀ z₁ : ℝ} (hz₀ : z₀ ∈ Icc (0 : ℝ) 1)
    (hz₁ : z₁ ∈ Ioo (0 : ℝ) 1) (hne : z₀ ≠ z₁) {t : Fin W.numTriangles}
    (hA : (a, z₀) ∈ range (W.vertex t)) (hB : (b, z₀) ∈ range (W.vertex t))
    (hC : ((1 / 2 : ℝ) • (a + b), z₁) ∈ range (W.vertex t)) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ z ∈ Ioo (0 : ℝ) 1, (∀ u k, wallPoint a b (s, z) ≠ W.vertex u k) ∧
      wallPoint a b (s, z) ∈ convexHull ℝ (range (W.vertex t)) := by
  set m := min s (1 - s) with hm
  have hm0 : 0 < m := lt_min hs.1 (by linarith [hs.2])
  have hfin : {c : ℝ | wallPoint a b (s, (1 - c) * z₀ + c * z₁) ∈
      range fun p : Fin W.numTriangles × Fin 3 => W.vertex p.1 p.2}.Finite := by
    refine (Set.finite_range _).preimage
      (f := fun c : ℝ => wallPoint a b (s, (1 - c) * z₀ + c * z₁))
      fun c _ c' _ h => ?_
    have := (Prod.ext_iff.1 ((wallPoint_injective hab) h)).2
    have : (c - c') * (z₁ - z₀) = 0 := by simp only at this; linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · exact absurd (by linarith) hne
  obtain ⟨c, ⟨hc0, hcm⟩, hcv⟩ := ((Ioo_infinite hm0).sdiff hfin).nonempty
  refine ⟨(1 - c) * z₀ + c * z₁, ⟨?_, ?_⟩, fun u k h => hcv ⟨(u, k), h.symm⟩, ?_⟩
  · nlinarith [hz₀.1, hz₁.1, min_le_left s (1 - s), hs.2]
  · nlinarith [hz₀.2, hz₁.2, min_le_left s (1 - s), hs.2]
  have hsum := (convex_convexHull ℝ (range (W.vertex t))).sum_mem (t := Finset.univ)
    (w := ![1 - s - c / 2, s - c / 2, c])
    (z := ![(a, z₀), (b, z₀), ((1 / 2 : ℝ) • (a + b), z₁)])
    (fun i _ => by
      fin_cases i <;> simp <;> linarith [min_le_left s (1 - s), min_le_right s (1 - s), hc0])
    (by simp [Fin.sum_univ_three]; ring)
    fun i _ => by
      fin_cases i <;> first | exact subset_convexHull ℝ _ hA | exact subset_convexHull ℝ _ hB |
        exact subset_convexHull ℝ _ hC
  convert hsum using 1
  refine Prod.ext ?_ ?_
  · simp [wallPoint, AffineMap.lineMap_apply_module, Fin.sum_univ_three]
    module
  · simp [wallPoint, Fin.sum_univ_three]
    ring

/-- The triangle of the lower collar on a segment has points over every inner point of it. -/
theorem exists_point_bottomSide (e : Fin Γ.numEdges) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ z ∈ Ioo (0 : ℝ) 1, (∀ u k, wallPoint (Γ.tail e) (Γ.head e) (s, z) ≠ W.vertex u k) ∧
      wallPoint (Γ.tail e) (Γ.head e) (s, z) ∈
        convexHull ℝ (range (W.vertex (W.bottomSide e).1)) := by
  obtain ⟨ε, hε, fan, hfan, hcov⟩ := W.lower_collar
  choose _hth r hr using hfan
  obtain ⟨hA, hB, -⟩ := W.bottomSide_spec e
  obtain ⟨⟨e', j⟩, hfan'⟩ := hcov (W.bottomSide e).1 (W.bottomSide e).2
    (congrArg Prod.snd hA)
  have hr' : ∀ l, W.vertex (W.bottomSide e).1 (l + r e' j) =
      collarFan (Γ.head e') (Γ.tail e') 0 ε j l := fun l => hfan' ▸ hr e' j l
  have hrange : ∀ v, v ∈ range (W.vertex (W.bottomSide e).1) →
      ∃ l, v = collarFan (Γ.head e') (Γ.tail e') 0 ε j l := fun v ⟨k, hk⟩ =>
    ⟨k - r e' j, by rw [← hr', sub_add_cancel, hk]⟩
  obtain ⟨l₁, h₁⟩ := hrange (Γ.head e, 0) ⟨_, hA⟩
  obtain ⟨l₂, h₂⟩ := hrange (Γ.tail e, 0) ⟨_, hB⟩
  have hht : (Γ.head e, (0 : ℝ)) ≠ (Γ.tail e, 0) := fun h =>
    Γ.tail_ne_head e (congrArg Prod.fst h).symm
  have hε0 : (0 + ε) / 2 ≠ (0 : ℝ) := by have := hε.1; intro h; linarith
  have key : j = 0 ∧ (1 / 2 : ℝ) • (Γ.head e' + Γ.tail e') =
      (1 / 2 : ℝ) • (Γ.tail e + Γ.head e) := by
    have h := eq_zero_of_two_low hε.1.ne' hε0 j l₁ l₂ (h₁ ▸ h₂ ▸ hht)
      (h₁ ▸ rfl : (collarFan (Γ.head e') (Γ.tail e') 0 ε j l₁).2 = 0)
      (h₂ ▸ rfl : (collarFan (Γ.head e') (Γ.tail e') 0 ε j l₂).2 = 0)
    rw [← h₁, ← h₂] at h
    exact ⟨h.1, by rw [add_comm (Γ.tail e)]; exact congrArg _ h.2.symm⟩
  obtain ⟨rfl, hmid⟩ := key
  have hC : ((1 / 2 : ℝ) • (Γ.tail e + Γ.head e), (0 + ε) / 2) ∈
      range (W.vertex (W.bottomSide e).1) := ⟨2 + r e' 0, by rw [hr', ← hmid]; rfl⟩
  exact exists_point_over (W := W) (Γ.tail_ne_head e)
    ⟨le_rfl, zero_le_one⟩ (z₁ := (0 + ε) / 2) ⟨by linarith [hε.1], by linarith [hε.2]⟩ hε0.symm
    (t := (W.bottomSide e).1) ⟨_, hB⟩ ⟨_, hA⟩ hC hs

/-- **The facet of a triangle over a segment off the set is that of the lower collar.** -/
theorem facet_eq_bottomSide (hW : HasWalls U W) {e : Fin Γ.numEdges} {q : ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hout : AffineMap.lineMap (Γ.tail e) (Γ.head e) q.1 ∉ U)
    (hqv : ∀ u k, wallPoint (Γ.tail e) (Γ.head e) q ≠ W.vertex u k) {t : Fin W.numTriangles}
    (ht : wallPoint (Γ.tail e) (Γ.head e) q ∈ convexHull ℝ (range (W.vertex t))) :
    W.toFoam.facet t = W.toFoam.facet (W.bottomSide e).1 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((hW.2.1.isOpen_compl.preimage
    (f := fun s : ℝ => AffineMap.lineMap (Γ.tail e) (Γ.head e) s)
    (AffineMap.lineMap_continuous)).inter isOpen_Ioo) q.1 ⟨hout, hq.1⟩
  have hin : Ioo (q.1 - δ) (q.1 + δ) ⊆ {s | AffineMap.lineMap (Γ.tail e) (Γ.head e) s ∉ U} ∩
      Ioo (0 : ℝ) 1 := by rw [← Real.ball_eq_Ioo]; exact hball
  obtain ⟨z, hz, hzv, hzt⟩ := exists_point_bottomSide (W := W) e hq.1
  refine facet_eq_over_interval hW (α := max (q.1 - δ) 0) (β := min (q.1 + δ) 1)
    (lt_min (max_lt (by linarith) (by linarith [hq.1.1])) (max_lt (by linarith [hq.1.2]) one_pos))
    (le_max_right _ _) (min_le_right _ _) (fun s hs => (hin ⟨(le_max_left _ _).trans_lt hs.1,
      hs.2.trans_le (min_le_left _ _)⟩).1) (q := q) (q' := (q.1, z)) ⟨?_, hq.2⟩ ⟨?_, hz⟩ hqv hzv ht
    hzt <;> exact ⟨max_lt (by linarith) hq.1.1, lt_min (by linarith) hq.1.2⟩

/-- The facet over a segment off the set is also that of the upper collar over the same segment
of the upper web. -/
theorem facet_eq_topSide (hW : HasWalls U W) {e : Fin Γ.numEdges} {e₁ : Fin Γ'.numEdges}
    (ht₁ : Γ'.tail e₁ = Γ.tail e) (hh₁ : Γ'.head e₁ = Γ.head e) {q : ℝ × ℝ}
    (hq : q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (hout : AffineMap.lineMap (Γ.tail e) (Γ.head e) q.1 ∉ U)
    (hqv : ∀ u k, wallPoint (Γ.tail e) (Γ.head e) q ≠ W.vertex u k) {t : Fin W.numTriangles}
    (ht : wallPoint (Γ.tail e) (Γ.head e) q ∈ convexHull ℝ (range (W.vertex t))) :
    W.toFoam.facet t = W.toFoam.facet (W.topSide e₁).1 := by
  obtain ⟨ε, hε, fan, hfan, hcov⟩ := W.upper_collar
  choose _hth r hr using hfan
  obtain ⟨hA, hB, -⟩ := W.topSide_spec e₁
  rw [ht₁] at hA
  rw [hh₁] at hB
  obtain ⟨⟨e', j⟩, hfan'⟩ := hcov (W.topSide e₁).1 (W.topSide e₁).2
    (congrArg Prod.snd hA)
  have hr' : ∀ l, W.vertex (W.topSide e₁).1 (l + r e' j) =
      collarFan (Γ'.tail e') (Γ'.head e') 1 (1 - ε) j l := fun l => hfan' ▸ hr e' j l
  have hrange : ∀ v, v ∈ range (W.vertex (W.topSide e₁).1) →
      ∃ l, v = collarFan (Γ'.tail e') (Γ'.head e') 1 (1 - ε) j l := fun v ⟨k, hk⟩ =>
    ⟨k - r e' j, by rw [← hr', sub_add_cancel, hk]⟩
  obtain ⟨l₁, h₁⟩ := hrange (Γ.tail e, 1) ⟨_, hA⟩
  obtain ⟨l₂, h₂⟩ := hrange (Γ.head e, 1) ⟨_, hB⟩
  have hht : (Γ.tail e, (1 : ℝ)) ≠ (Γ.head e, 1) := fun h =>
    Γ.tail_ne_head e (congrArg Prod.fst h)
  have hε0 : (1 + (1 - ε)) / 2 ≠ (1 : ℝ) := by have := hε.1; intro h; linarith
  have hε' : (1 - ε) ≠ (1 : ℝ) := by have := hε.1; intro h; linarith
  have key : j = 0 ∧ (1 / 2 : ℝ) • (Γ'.tail e' + Γ'.head e') =
      (1 / 2 : ℝ) • (Γ.tail e + Γ.head e) := by
    have h := eq_zero_of_two_low hε' hε0 j l₁ l₂ (h₁ ▸ h₂ ▸ hht)
      (h₁ ▸ rfl : (collarFan (Γ'.tail e') (Γ'.head e') 1 (1 - ε) j l₁).2 = 1)
      (h₂ ▸ rfl : (collarFan (Γ'.tail e') (Γ'.head e') 1 (1 - ε) j l₂).2 = 1)
    rw [← h₁, ← h₂] at h
    exact ⟨h.1, congrArg _ h.2.symm⟩
  obtain ⟨rfl, hmid⟩ := key
  have hC : ((1 / 2 : ℝ) • (Γ.tail e + Γ.head e), (1 + (1 - ε)) / 2) ∈
      range (W.vertex (W.topSide e₁).1) := ⟨2 + r e' 0, by rw [hr', ← hmid]; rfl⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ((hW.2.1.isOpen_compl.preimage
    (f := fun s : ℝ => AffineMap.lineMap (Γ.tail e) (Γ.head e) s)
    (AffineMap.lineMap_continuous)).inter isOpen_Ioo) q.1 ⟨hout, hq.1⟩
  have hin : Ioo (q.1 - δ) (q.1 + δ) ⊆ {s | AffineMap.lineMap (Γ.tail e) (Γ.head e) s ∉ U} ∩
      Ioo (0 : ℝ) 1 := by rw [← Real.ball_eq_Ioo]; exact hball
  obtain ⟨z, hz, hzv, hzt⟩ := exists_point_over (W := W) (Γ.tail_ne_head e)
    ⟨zero_le_one, le_rfl⟩ (z₁ := (1 + (1 - ε)) / 2)
    ⟨by linarith [hε.2], by linarith [hε.1]⟩ hε0.symm
    (t := (W.topSide e₁).1) ⟨_, hA⟩ ⟨_, hB⟩ hC hq.1
  refine facet_eq_over_interval hW (α := max (q.1 - δ) 0) (β := min (q.1 + δ) 1)
    (lt_min (max_lt (by linarith) (by linarith [hq.1.1])) (max_lt (by linarith [hq.1.2]) one_pos))
    (le_max_right _ _) (min_le_right _ _) (fun s hs => (hin ⟨(le_max_left _ _).trans_lt hs.1,
      hs.2.trans_le (min_le_left _ _)⟩).1) (q := q) (q' := (q.1, z)) ⟨?_, hq.2⟩ ⟨?_, hz⟩ hqv hzv ht
    hzt <;> exact ⟨max_lt (by linarith) hq.1.1, lt_min (by linarith) hq.1.2⟩

/-- A vertex at height zero puts its triangle in the lower collar, which rises; so no triangle lies
in one of the two planes. -/
theorem exists_height_mem (t : Fin W.numTriangles) :
    (∃ k, 0 < (W.vertex t k).2) ∧ ∃ k, (W.vertex t k).2 < 1 := by
  constructor
  · by_contra h
    push Not at h
    obtain ⟨ε, hε, fan, hfan, hcov⟩ := W.lower_collar
    choose _hth r hr using hfan
    obtain ⟨⟨e, j⟩, rfl⟩ := hcov t 0
      (le_antisymm (h 0) (W.mem_slab _ (Finset.mem_image.2 ⟨(t, 0), Finset.mem_univ _, rfl⟩)).1)
    have h2 := h (2 + r e j)
    rw [hr] at h2
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals simp [collarFan] at h2; linarith [hε.1]
  · by_contra h
    push Not at h
    obtain ⟨ε, hε, fan, hfan, hcov⟩ := W.upper_collar
    choose _hth r hr using hfan
    obtain ⟨⟨e, j⟩, rfl⟩ := hcov t 0
      (le_antisymm (W.mem_slab _ (Finset.mem_image.2 ⟨(t, 0), Finset.mem_univ _, rfl⟩)).2 (h 0))
    have h2 := h (2 + r e j)
    rw [hr] at h2
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals simp [collarFan] at h2; linarith [hε.1]

/-- The points of a triangle over inner points of segments off the set, inside the slab and no
vertices. -/
def wallPoints (U : Set (ℝ × ℝ)) (W : FoamBetween Γ Γ') (t : Fin W.numTriangles) :
    Set ((ℝ × ℝ) × ℝ) :=
  {y | y ∈ convexHull ℝ (range (W.vertex t)) ∧ (∀ u k, y ≠ W.vertex u k) ∧
    ∃ (e : Fin Γ.numEdges) (q : ℝ × ℝ), y = wallPoint (Γ.tail e) (Γ.head e) q ∧
      q ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ AffineMap.lineMap (Γ.tail e) (Γ.head e) q.1 ∉ U}

/-- **Points over inner points of segments off a strictly convex set are dense in every triangle
that leaves it.** -/
theorem mem_closure_wallPoints (hW : HasWalls U W) (hU : StrictConvex ℝ U)
    {t : Fin W.numTriangles} (ht : ∃ i, (W.vertex t i).1 ∉ U) {x : (ℝ × ℝ) × ℝ}
    (hx : x ∈ convexHull ℝ (range (W.vertex t))) : x ∈ closure (wallPoints U W t) := by
  classical
  obtain ⟨-, -, hwall, -⟩ := hW
  set V := W.vertex t with hV
  obtain ⟨a, b, hab⟩ : ∃ a b, (V a).1 ≠ (V b).1 := by
    by_contra hno
    push Not at hno
    have e : ∀ i, V i - V 0 = (0, (V i).2 - (V 0).2) := fun i =>
      Prod.ext (by rw [Prod.fst_sub, hno i 0, sub_self]) rfl
    have hz : ((V 2).2 - (V 0).2) • (V 1 - V 0) + (-((V 1).2 - (V 0).2)) • (V 2 - V 0) = 0 := by
      rw [e 1, e 2]
      refine Prod.ext (by simp) ?_
      simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, Prod.snd_zero]
      ring
    have h := eq_zero_of_combination (W.embedded.2.1 t) (by decide) (by decide) (by decide) hz
    exact absurd (W.vertex_injective t (show V 1 = V 0 from
      Prod.ext (hno 1 0) (by linarith [h.2]))) (by decide)
  have hne : a ≠ b := fun h => hab (by rw [h])
  have comb : ∀ w : Fin 3 → ℝ, (∀ i, 0 < w i) → ∑ i, w i = 1 →
      ∑ i, w i • V i ∈ convexHull ℝ (range V) ∧ (∑ i, w i • V i).2 ∈ Ioo (0 : ℝ) 1 := by
    intro w hw hsum
    refine ⟨(convex_convexHull ℝ _).sum_mem (fun i _ => (hw i).le) hsum
      fun i _ => subset_convexHull ℝ _ (mem_range_self i), ?_, ?_⟩
    · obtain ⟨k, hk⟩ := (exists_height_mem (W := W) t).1
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
      exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (W.mem_slab _
        (Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, rfl⟩)).1)
        ⟨k, Finset.mem_univ _, mul_pos (hw k) hk⟩
    · obtain ⟨k, hk⟩ := (exists_height_mem (W := W) t).2
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
      calc ∑ i, w i * (V i).2 < ∑ i, w i := Finset.sum_lt_sum
            (fun i _ => mul_le_of_le_one_right (hw i).le (W.mem_slab _
              (Finset.mem_image.2 ⟨(t, i), Finset.mem_univ _, rfl⟩)).2)
            ⟨k, Finset.mem_univ _, mul_lt_of_lt_one_right (hw k) hk⟩
        _ = 1 := hsum
  set w₁ : Fin 3 → ℝ := fun _ => 1 / 3
  set w₂ : Fin 3 → ℝ := fun i => if i = a then 1 / 2 else if i = b then 1 / 6 else 1 / 3
  have hw₂ : ∑ i, w₂ i = 1 := by
    fin_cases a <;> fin_cases b <;>
      first | exact absurd rfl hne | (simp [w₂, Fin.sum_univ_three]; norm_num)
  obtain ⟨g, ⟨hg, hgz⟩, hgx⟩ : ∃ g : (ℝ × ℝ) × ℝ,
      (g ∈ convexHull ℝ (range V) ∧ g.2 ∈ Ioo (0 : ℝ) 1) ∧ g.1 ≠ x.1 := by
    by_cases h₁ : (∑ i, w₁ i • V i).1 = x.1
    · refine ⟨_, comb w₂ (fun i => by simp only [w₂]; split_ifs <;> norm_num) hw₂, fun h₂ => hab ?_⟩
      have hd : (∑ i, w₂ i • V i) - (∑ i, w₁ i • V i) = (1 / 6 : ℝ) • (V a - V b) := by
        rw [← Finset.sum_sub_distrib]
        fin_cases a <;> fin_cases b <;>
          first | exact absurd rfl hne | (simp [w₁, w₂, Fin.sum_univ_three]; module)
      have h0 := congrArg Prod.fst hd
      rw [Prod.fst_sub, h₁, h₂, sub_self, Prod.smul_fst, Prod.fst_sub] at h0
      exact sub_eq_zero.1 ((smul_eq_zero.1 h0.symm).resolve_left (by norm_num))
    · exact ⟨_, comb w₁ (fun i => by norm_num [w₁]) (by simp [w₁]),
        h₁⟩
  set y : ℝ → (ℝ × ℝ) × ℝ := fun ε => (1 - ε) • x + ε • g with hy
  have hyz : ∀ ε ∈ Ioc (0 : ℝ) 1, (y ε).2 ∈ Ioo (0 : ℝ) 1 := fun ε hε => by
    obtain ⟨-, hxI⟩ := hwall t ht hx
    simp only [hy, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    constructor <;> nlinarith [hε.1, hε.2, hxI.1, hxI.2, hgz.1, hgz.2]
  have hyV : ∀ ε ∈ Icc (0 : ℝ) 1, y ε ∈ convexHull ℝ (range V) := fun ε hε =>
    convex_convexHull ℝ _ hx hg (by linarith [hε.2]) hε.1 (by ring)
  have hinj : ∀ ε ε', (y ε).1 = (y ε').1 → ε = ε' := fun ε ε' h => by
    have : (ε - ε') • (g.1 - x.1) = 0 := by
      simp only [hy, Prod.fst_add, Prod.smul_fst] at h
      linear_combination (norm := module) h
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hgx))
  have hU1 : {ε | ε ∈ Ioc (0 : ℝ) 1 ∧ (y ε).1 ∈ U}.Subsingleton := by
    rintro ε ⟨hε, hεU⟩ ε' ⟨hε', hεU'⟩
    by_contra hee
    have hmid : (1 / 2 : ℝ) • (y ε).1 + (1 / 2 : ℝ) • (y ε').1 ∈ interior U :=
      hU hεU hεU' (fun h => hee (hinj _ _ h)) (by norm_num) (by norm_num) (by norm_num)
    refine (hwall t ht (hyV ((ε + ε') / 2) ⟨?_, ?_⟩)).1.2 ?_
    · linarith [hε.1, hε'.1]
    · linarith [hε.2, hε'.2]
    · convert hmid using 1
      simp only [hy, Prod.fst_add, Prod.smul_fst]
      module
  have hfin : {ε | ε ∈ Ioc (0 : ℝ) 1 ∧ y ε ∉ wallPoints U W t}.Finite := by
    refine ((hU1.finite.union ((Set.finite_range fun p : Fin Γ.numEdges × Bool =>
      bif p.2 then Γ.tail p.1 else Γ.head p.1).preimage (f := fun ε => (y ε).1)
        fun ε _ ε' _ h => hinj ε ε' h)).union
          ((Set.finite_range fun p : Fin W.numTriangles × Fin 3 =>
      W.vertex p.1 p.2).preimage (f := y)
        fun ε _ ε' _ h => hinj ε ε' (congrArg Prod.fst h))).subset ?_
    rintro ε ⟨hε, hbad⟩
    by_contra hgood
    simp only [mem_union, mem_ofPred_eq, mem_preimage, mem_range, not_or, not_and, not_exists]
      at hgood
    obtain ⟨⟨hεU, hend⟩, hvert⟩ := hgood
    obtain ⟨e, he⟩ := mem_iUnion.1 (hwall t ht (hyV ε (Ioc_subset_Icc_self hε))).1.1
    rw [segment_eq_image_lineMap] at he
    obtain ⟨s, hs, hse⟩ := he
    refine hbad ⟨hyV ε (Ioc_subset_Icc_self hε), fun u k h => hvert (u, k) h.symm, e,
      (s, (y ε).2), Prod.ext hse.symm rfl, ⟨⟨lt_of_le_of_ne hs.1 fun h => ?_,
        lt_of_le_of_ne hs.2 fun h => ?_⟩, hyz ε hε⟩, by rw [hse]; exact hεU hε⟩
    · exact hend (e, true) (by
        rw [← hse, show s = 0 from h.symm, AffineMap.lineMap_apply_zero]; rfl)
    · exact hend (e, false) (by rw [← hse, show s = 1 from h, AffineMap.lineMap_apply_one]; rfl)
  rw [mem_closure_iff_nhds]
  intro N hN
  have hcont : Continuous y := by simp only [hy]; fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (hcont.continuousAt.preimage_mem_nhds (show N ∈ nhds (y 0) by simpa [hy] using hN))
  obtain ⟨ε, ⟨hε₀, hεδ⟩, hεgood⟩ := ((Ioo_infinite (lt_min hδ one_pos)).sdiff hfin).nonempty
  refine ⟨y ε, hball (by
    simp [abs_of_pos hε₀, hεδ.trans_le (min_le_left δ 1)]), ?_⟩
  by_contra h
  exact hεgood ⟨⟨hε₀, (hεδ.trans_le (min_le_right δ 1)).le⟩, h⟩

end FloerLinks.OneLine
