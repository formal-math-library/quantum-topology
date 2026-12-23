/-
Every fundamental shadow link has a drawing.
-/
import Canon.Lemmas.Checks.ShadowLink.Layout
import Canon.Lemmas.NormalSurface.Tetrahedron
import Canon.Lemmas.FurtherNotions.ShadowDrawing.BlockBall
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Thin
import Canon.Lemmas.Topology.FundamentalShadowLink.BlockDouble
import Canon.Lemmas.Topology.FundamentalShadowLink.TreeFilling

/-!
# Drawings of fundamental shadow links

The graph of a fundamental shadow link is embedded in the 3-sphere so that the balls at the vertices
with the tubes along a maximal tree are locally flat, and there are strands in the tubes with room
for a circle around them.

## Main results

* `FurtherNotions.ShadowDrawing.exists_graph_isSubmanifold`,
  `FurtherNotions.ShadowDrawing.exists_graph_isSubmanifold_range`: the embedded graph.
* `FurtherNotions.ShadowDrawing.exists_braid`: the strands in the tubes.
-/

noncomputable section

open Metric Set Topology

open FundamentalShadowLink

open scoped unitInterval

namespace FurtherNotions.ShadowDrawing

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- **The graph of every fundamental shadow link is embedded in the 3-sphere**, with a locally flat
thickened tree. -/
theorem exists_graph_isSubmanifold :
    ∃ G : Checks.ShadowLinkGraph D, TopManifold.IsSubmanifold 3 3 G.treePart := by
  obtain ⟨F⟩ := D.nonempty_treeFilling
  obtain ⟨U⟩ := F.nonempty_tubes
  obtain ⟨up, down, hup, hdown, hc, hR⟩ := exists_double
  obtain ⟨θ, hθ⟩ := NormalSurface.exists_homeomorph_stdSimplex_closedBall
  refine ⟨Checks.ShadowLinkGraph.ofHalves U θ (s := fun e => Equiv.swap 0 e.1.2)
    (fun e => Equiv.swap_apply_left _ _) hR hθ hup hdown, ?_⟩
  rw [Checks.ShadowLinkGraph.treePart_ofHalves]
  exact isSubmanifold_range hup hdown hc hR

/-- **The balls with all tubes can be made locally flat** as well. -/
theorem exists_graph_isSubmanifold_range :
    ∃ G : Checks.ShadowLinkGraph D, TopManifold.IsSubmanifold 3 3 G.treePart ∧
      TopManifold.IsSubmanifold 3 3 (range G.ball ∪ range G.tube) := by
  obtain ⟨G, hG⟩ := exists_graph_isSubmanifold D
  exact ⟨thin G, (treePart_thin G).symm ▸ hG, isSubmanifold_thin G hG⟩

variable {D} (G : Checks.ShadowLinkGraph D)

/-- The end of a tube is a triangle. -/
theorem image_tube_end {e : D.ShadowEdge} {t : I} {v : Fin g} {π : Equiv.Perm (Fin 4)}
    (h : ∀ w, G.tube (e, G.disc w, t) = G.ball (v, permBlock π (slab 1 w))) :
    G.tube '' {x | x.1 = e ∧ x.2.2 = t} = G.ball '' {x | x.1 = v ∧ x.2.1 (π 0) = 2 / 3} := by
  ext s
  constructor
  · rintro ⟨⟨e', z, t'⟩, ⟨h1, h2⟩, rfl⟩
    obtain rfl : e' = e := h1
    obtain rfl : t' = t := h2
    obtain ⟨w, rfl⟩ := G.disc.surjective z
    exact ⟨_, ⟨rfl, (permBlock_slab_zero π 1 w).trans (by norm_num)⟩, (h w).symm⟩
  · rintro ⟨⟨v', p⟩, ⟨h1, hp⟩, rfl⟩
    obtain rfl : v' = v := h1
    obtain ⟨w, rfl⟩ := exists_permBlock_slab_one_eq hp
    exact ⟨_, ⟨rfl, rfl⟩, h w⟩

/-- A tube starts at the triangle at its first end. -/
theorem image_tube_zero (e : D.ShadowEdge) : G.tube '' {x | x.1 = e ∧ x.2.2 = 0} =
    G.ball '' {x | x.1 = e.1.1 ∧ x.2.1 e.1.2 = 2 / 3} :=
  G.start_zero e ▸ image_tube_end G (G.tube_zero e)

/-- It stops at the triangle at its second end. -/
theorem image_tube_one (e : D.ShadowEdge) : G.tube '' {x | x.1 = e ∧ x.2.2 = 1} =
    G.ball '' {x | x.1 = (D.partner e.1).1 ∧ x.2.1 (D.partner e.1).2 = 2 / 3} :=
  G.stop_zero e ▸ image_tube_end G (G.tube_one e)

/-! ### Strands in a tube -/

/-- The path from the corner `k` of a triangle to the corner `l`.  It bends towards the middle, at
different corners by different amounts. -/
def cornerPath (k l : Fin 3) : C(I, stdSimplex ℝ (Fin 3)) where
  toFun t := ⟨fun i => ((1 - t) * (Pi.single k 1 : Fin 3 → ℝ) i +
      t * (Pi.single l 1 : Fin 3 → ℝ) i + k * (t * (1 - t))) / (1 + 3 * (k * (t * (1 - t)))), by
    have h0 : 0 ≤ (t : ℝ) := t.2.1
    have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    have h2 : 0 ≤ (k : ℝ) * (t * (1 - t)) := by positivity
    refine ⟨fun i => ?_, ?_⟩
    · have h3 : ∀ j, 0 ≤ (Pi.single j 1 : Fin 3 → ℝ) i := fun j => by
        rw [Pi.single_apply]
        split_ifs <;> norm_num
      have := h3 k
      have := h3 l
      positivity
    · rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, Finset.sum_pi_single', Finset.sum_pi_single']
      simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
      rw [div_eq_one_iff_eq (by positivity)]
      ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => Continuous.div (by fun_prop) (by fun_prop)
      fun t => ?_) _
    have h0 : 0 ≤ (t : ℝ) := t.2.1
    have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.2.2
    positivity

theorem cornerPath_zero (k l : Fin 3) : cornerPath k l 0 = stdSimplex.vertex k := by
  refine Subtype.ext (funext fun i => ?_)
  simp [cornerPath]

theorem cornerPath_one (k l : Fin 3) : cornerPath k l 1 = stdSimplex.vertex l := by
  refine Subtype.ext (funext fun i => ?_)
  simp [cornerPath]

/-- The paths of different corners do not meet. -/
theorem injective_cornerPath {s : Fin 3 → Fin 3} (hs : Function.Injective s) (t : I) :
    Function.Injective fun k => cornerPath k (s k) t := by
  rcases eq_or_ne t 0 with rfl | h0
  · simpa only [cornerPath_zero] using stdSimplex.vertex_injective
  rcases eq_or_ne t 1 with rfl | h1
  · simp only [cornerPath_one]
    exact stdSimplex.vertex_injective.comp hs
  have h0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 fun h => h0 (Subtype.ext h.symm)
  have h1 : 0 < 1 - (t : ℝ) := sub_pos.2 (lt_of_le_of_ne t.2.2 fun h => h1 (Subtype.ext h))
  -- the least coordinate tells the corner
  have key : ∀ k l : Fin 3, cornerPath k (s k) t = cornerPath l (s l) t → (k : ℝ) ≤ l := by
    intro k l h
    obtain ⟨i, hi, hi'⟩ := (by decide : ∀ k l : Fin 3, ∃ i, i ≠ k ∧ i ≠ l) l (s l)
    have h2 := congrFun (congrArg Subtype.val h) i
    simp only [cornerPath, ContinuousMap.coe_mk, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi',
      mul_zero, zero_add] at h2
    have h3 : ∀ j, 0 ≤ (Pi.single j 1 : Fin 3 → ℝ) i := fun j => by
      rw [Pi.single_apply]
      split_ifs <;> norm_num
    have h4 := mul_nonneg h1.le (h3 k)
    have h5 := mul_nonneg h0.le (h3 (s k))
    have hu : 0 < (t : ℝ) * (1 - t) := mul_pos h0 h1
    rw [div_eq_div_iff (by positivity) (by positivity)] at h2
    refine le_of_mul_le_mul_right ?_ hu
    nlinarith [mul_nonneg (add_nonneg h4 h5) (by positivity : (0 : ℝ) ≤ l * (t * (1 - t)))]
  exact fun k l h => Fin.ext (Nat.cast_injective (le_antisymm (key k l h) (key l k h.symm)))

/-- The strands in a tube, with room for a circle around them. -/
theorem exists_strands (θ : stdSimplex ℝ (Fin 3) ≃ₜ closedBall (0 : ℂ) 1) {r : Fin 3 → Fin 3}
    (hr : Function.Injective r) : ∃ b : Fin 3 → C(I, closedBall (0 : ℂ) 1),
      (∀ t, Function.Injective fun k => b k t) ∧
        (∀ k t, ‖(b k t : ℂ)‖ ≤ max (1 / 2) |2 * (t : ℝ) - 1|) ∧
          ∀ k, b k 0 = θ (stdSimplex.vertex k) ∧ b k 1 = θ (stdSimplex.vertex (r k)) := by
  have h0 : ∀ t : I, 0 < max (1 / 2) |2 * (t : ℝ) - 1| := fun t =>
    lt_max_of_lt_left (by norm_num)
  have h1 : ∀ t : I, max (1 / 2) |2 * (t : ℝ) - 1| ≤ 1 := fun t =>
    max_le (by norm_num) (abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩)
  have h2 : ∀ (t : I) (z : closedBall (0 : ℂ) 1),
      ‖((max (1 / 2) |2 * (t : ℝ) - 1| : ℝ) : ℂ) * z‖ ≤ max (1 / 2) |2 * (t : ℝ) - 1| :=
    fun t z => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (h0 t)]
      exact mul_le_of_le_one_right (h0 t).le (mem_closedBall_zero_iff.1 z.2)
  refine ⟨fun k => ⟨fun t => ⟨_, mem_closedBall_zero_iff.2
    ((h2 t (θ (cornerPath k (r k) t))).trans (h1 t))⟩, ?_⟩, ?_, ?_, ?_⟩
  · fun_prop
  · intro t k l h
    refine injective_cornerPath hr t (θ.injective (Subtype.ext ?_))
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (h0 t).ne') (congrArg Subtype.val h)
  · exact fun k t => h2 t _
  · refine fun k => ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · norm_num [cornerPath_zero]
    · norm_num [cornerPath_one]

/-- **The strands in the tubes.**  They join the strands at the vertices as `D` prescribes. -/
theorem exists_braid : ∃ braid : D.ShadowEdge → Fin 3 → C(I, closedBall (0 : ℂ) 1),
    (∀ e t, Function.Injective fun k => braid e k t) ∧
      (∀ e k t, ‖(braid e k t : ℂ)‖ ≤ max (1 / 2) |2 * (t : ℝ) - 1|) ∧
      (∀ e k t, t = 0 ∨ t = 1 → G.tube (e, braid e k t, t) ∈
        G.ball '' {x | ∃ i j, i ≠ j ∧ x.2.1 i = 0 ∧ x.2.1 j = 0}) ∧
      ∀ e k x y, G.tube (e, braid e k 0, 0) = G.ball x → G.tube (e, braid e k 1, 1) = G.ball y →
        ∀ j, y.2.1 (D.gluing e.1 j) = x.2.1 j := by
  -- the permutation of the strands
  have hl : ∀ (e : D.ShadowEdge) (k : Fin 3), ∃ l : Fin 3,
      D.gluing e.1 (G.start e k.succ) = G.stop e l.succ := by
    intro e k
    have h : (G.stop e).symm (D.gluing e.1 (G.start e k.succ)) ≠ 0 := fun h => by
      rw [Equiv.symm_apply_eq, G.stop_zero, ← D.gluing_apply, ← G.start_zero e] at h
      exact Fin.succ_ne_zero k ((G.start e).injective ((D.gluing e.1).injective h))
    obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 h
    exact ⟨l, by rw [hl, Equiv.apply_symm_apply]⟩
  choose r hl using hl
  have hr : ∀ e, Function.Injective (r e) := fun e k l h => Fin.succ_injective _
    ((G.start e).injective ((D.gluing e.1).injective (by rw [hl, hl, h])))
  choose b h1 h2 h3 using fun e => exists_strands G.disc (hr e)
  have h4 : ∀ e k, G.tube (e, b e k 0, 0) =
      G.ball (e.1.1, permBlock (G.start e) (slab 1 (stdSimplex.vertex k))) := fun e k => by
    rw [(h3 e k).1, G.tube_zero]
  have h5 : ∀ e k, G.tube (e, b e k 1, 1) = G.ball ((D.partner e.1).1,
      permBlock (G.stop e) (slab 1 (stdSimplex.vertex (r e k)))) := fun e k => by
    rw [(h3 e k).2, G.tube_one]
  refine ⟨b, h1, h2, ?_, fun e k x y hx hy j => ?_⟩
  · rintro e k t (rfl | rfl)
    · exact ⟨_, permBlock_slab_mem_blockEdges_iff.2 ⟨_, rfl⟩, (h4 e k).symm⟩
    · exact ⟨_, permBlock_slab_mem_blockEdges_iff.2 ⟨_, rfl⟩, (h5 e k).symm⟩
  · obtain rfl := G.injective_ball ((h4 e k).symm.trans hx)
    obtain rfl := G.injective_ball ((h5 e k).symm.trans hy)
    obtain ⟨j, rfl⟩ := (G.start e).surjective j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [G.start_zero, D.gluing_apply, ← G.stop_zero, ← G.start_zero]
      exact (permBlock_slab_zero _ _ _).trans (permBlock_slab_zero _ _ _).symm
    · rw [hl]
      refine (permBlock_slab_succ _ _ _ _).trans (Eq.trans ?_ (permBlock_slab_succ _ _ _ _).symm)
      simp [Pi.single_apply, (hr e).eq_iff]

end FurtherNotions.ShadowDrawing
