/-
The product structure about the dual spine of glued tetrahedra.
-/
import Canon.Published2.CornerProduct

/-!
# The product structure about the dual spine

Off the vertices the proofs give every point of glued tetrahedra a level, and below the level one
they slide it to any other level.  The official product structure names the point that a point of
the surface made of the corners and a height give.  The level of that point is its height, and a
slide keeps the point of the surface.  Every point arises in this way, so this determines the
structure of the proofs.

## Main results

* `Published2.Links.SpineEnd.exists_productMap_eq`: every point comes from a point of the surface
  and a height.
* `Published2.Links.SpineEnd.level_productMap`: the level is the height.
* `Published2.Links.SpineEnd.ray_productMap`: a slide changes the height only.
-/

open Set Published2.CornerProduct

universe u

namespace Published2.Links.SpineEnd

/-- Inside a tetrahedron a slide changes the height only. -/
theorem slidePoint_cornerPoint {a : Fin 4} (y : Face a) {s : unitInterval} (h0 : s ≠ 0)
    (h1 : s ≠ 1) (r : unitInterval) :
    TetrahedralGluing.slidePoint (cornerPoint a y s) r = cornerPoint a y r := by
  obtain ⟨q, b, -, -, hmax, hq, hqs, hq0, hxa, hxc⟩ := exists_coord y s
  obtain ⟨q', -, -, -, -, hq', -, -, hra, hrc⟩ := exists_coord y r
  have hs0 : (s : ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
  have hgap := coordGap_cornerPoint y s
  have hlt : 0 < 1 - (s : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 h1)
  have hapex : TetrahedralGluing.apexWeights (cornerPoint a y s) = Pi.single a 1 := by
    refine TetrahedralGluing.apexWeights_eq (hgap ▸ hlt) fun c hc => ?_
    rw [hgap, hxa, hxc c hc]
    linarith [mul_le_mul_of_nonneg_left (hmax c) hq0]
  have hqq : (r : ℝ) / s * q = q' := by
    rw [hq, hq', ← mul_div_assoc, div_mul_cancel₀ _ hs0]
  funext c
  rw [TetrahedralGluing.slidePoint, hapex, hgap, sub_sub_cancel]
  obtain rfl | hc := eq_or_ne c a
  · rw [Pi.single_eq_same, hxa, hra, ← hqq]
    ring
  · rw [Pi.single_eq_of_ne hc, hxc c hc, hrc c hc, ← hqq]
    ring

variable {τ : Type u} (G : TetrahedralGluing τ)

/-- Every point of the glued tetrahedra comes from a point of the surface and a height. -/
theorem exists_productMap_eq (x : G.space) :
    ∃ (p : Surface G) (s : unitInterval), productMap G (Quot.mk _ (p, s)) = x := by
  induction x using Quot.ind with
  | mk p =>
    obtain ⟨t, p⟩ := p
    obtain ⟨a, y, s, rfl⟩ := exists_cornerPoint_eq p
    exact ⟨Quot.mk _ ⟨(t, a), y⟩, s, rfl⟩

variable {G} [Finite τ] {x : ↥(range fun v : τ × Fin 4 => G.vertex v.1 v.2)ᶜ} {p : Surface G}
  {s : unitInterval}

/-- **Levels.**  Off the vertices, the level of the proofs of a point is its height. -/
theorem level_productMap (h : productMap G (Quot.mk _ (p, s)) = x) : G.spineEnd.level x = s := by
  obtain ⟨⟨⟨t, a⟩, y⟩⟩ := p
  change 1 - G.spaceGap x.1 = s
  rw [← h]
  change 1 - TetrahedralGluing.coordGap (cornerPoint a y s) = s
  rw [coordGap_cornerPoint, sub_sub_cancel]

/-- **Slides.**  Off the vertices and the dual spine, the slide of the proofs to a level `r`
strictly between zero and one takes a point over a point `p` of the surface to the point at the
height `r` over `p`. -/
theorem ray_productMap (h : productMap G (Quot.mk _ (p, s)) = x) (h1 : s ≠ 1) {r : unitInterval}
    (hr : (r : ℝ) ∈ Ioo (0 : ℝ) 1) :
    G.spineEnd.ray x r = productMap G (Quot.mk _ (p, r)) := by
  have hlevel := G.spineEnd.level_mem x
  rw [level_productMap h] at hlevel
  have h0 : s ≠ 0 := fun h => hlevel.1.ne' (congrArg Subtype.val h)
  obtain ⟨⟨⟨t, a⟩, y⟩⟩ := p
  have hgap : TetrahedralGluing.coordGap (cornerPoint a y s) ∈ Ioo (0 : ℝ) 1 := by
    rw [coordGap_cornerPoint]
    exact ⟨sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 h1), sub_lt_self _ hlevel.1⟩
  change G.spaceSlide x.1 r = _
  rw [← h]
  refine (G.spaceSlide_mk (p := ⟨t, cornerPoint a y s⟩) hgap hr).trans ?_
  exact congrArg (fun w => Quot.mk G.Glued ⟨t, w⟩) (Subtype.ext (slidePoint_cornerPoint y h0 h1 r))

end Published2.Links.SpineEnd
