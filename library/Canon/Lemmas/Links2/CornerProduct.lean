/-
The product structure of glued tetrahedra off the vertices.
-/
import Canon.Published2.CornerProduct

/-!
# The product structure off the vertices

The height of a point of the product with identifications can be read off from its image in the
glued space.  Off the vertices, which are the points of height zero, the point itself can be read
off too: a face pairing carries the point at a given height over a point of a corner to the point
at the same height over a point of another corner, to which the first one is glued.

## Main results

* `Published2.CornerProduct.eq_of_productMap_eq`: off the vertices a point of the glued space comes
  from one point of the product only.
-/

noncomputable section

namespace Published2.CornerProduct

open TetrahedralGluing

variable {τ : Type*} {g : TetrahedralGluing τ} {s s' : unitInterval}

/-- The gluing of the corners is symmetric. -/
theorem SideGlued.symm {c d : Corners τ} (h : SideGlued g c d) : SideGlued g d c := by
  obtain ⟨⟨t, a⟩, y⟩ := c
  obtain ⟨⟨t', b⟩, z⟩ := d
  obtain ⟨j, hja, hj, rfl, rfl, hz⟩ := h
  refine ⟨(g.partner (t, j)).2, ?_, ?_, ?_, ?_, fun i => ?_⟩ <;> dsimp only at *
  · rw [← g.vertexMap_self]
    exact (g.vertexMap (t, j)).injective.ne hja
  · rw [← g.vertexMap_self, hz, hj]
  · rw [Prod.mk.eta, g.partner_partner]
  · simp [g.vertexMap_partner]
  · simp [g.vertexMap_partner, ← hz]

/-- The point of the product with identifications that a point of a corner and a height give. -/
abbrev overCorner (g : TetrahedralGluing τ) (t : τ) (a : Fin 4) (y : Face a) (s : unitInterval) :
    Product g :=
  Quot.mk _ (Quot.mk _ ⟨(t, a), y⟩, s)

/-- The height of a point of the product with identifications. -/
def height : Product g → unitInterval :=
  Quot.lift Prod.snd fun _ _ h => h.1.trans h.2.1.symm

/-- Over different corners and at the height one, points of a tetrahedron coincide when the points
of the product do. -/
theorem overCorner_eq {t : τ} {a b : Fin 4} {y : Face a} {z : Face b} (hs : s ≠ 0)
    (h : cornerPoint a y s = cornerPoint b z s) : overCorner g t a y s = overCorner g t b z s := by
  by_cases hab : a = b
  · subst hab
    rw [direction_eq hs h]
  · obtain rfl : s = 1 := by
      by_contra h1
      exact hab (corner_eq h1 h)
    exact Quot.sound ⟨rfl, rfl, ⟨(t, a), y⟩, ⟨(t, b), z⟩, rfl, rfl, rfl, hab,
      (cornerPoint_one_eq_iff hab).1 h⟩

/-- Off the vertices, a point to which a point of a tetrahedron is glued lies at the same height
over a point of a corner that is glued to the first one. -/
theorem exists_overCorner_eq {t : τ} {a : Fin 4} {y : Face a} (hs : s ≠ 0)
    {q : Σ _ : τ, stdSimplex ℝ (Fin 4)} (h : g.Glued ⟨t, cornerPoint a y s⟩ q) :
    ∃ b z, cornerPoint b z s = q.2 ∧ overCorner g q.1 b z s = overCorner g t a y s := by
  obtain ⟨c, hc0, ht, hq⟩ := h
  obtain ⟨r, b, hb, hb0, -, -, hr, hr0, ha, hy⟩ := exists_coord y s
  have hr0' : 0 < r := hr0.lt_of_ne (by
    rintro rfl
    exact hs (Subtype.ext (by rw [← hr, zero_mul]; rfl)))
  have hca : c ≠ a := by
    rintro rfl
    have : 1 - r = 0 := ha.symm.trans hc0
    nlinarith [s.2.2, mul_pos hr0' hb0]
  have hyc : y.1 c = 0 := (mul_eq_zero.1 ((hy c hca).symm.trans hc0)).resolve_left hr0'.ne'
  let z : Face (g.vertexMap (t, c) a) :=
    ⟨relabelPoint (g.vertexMap (t, c))⁻¹ y.1, by simpa using y.2⟩
  have hz (d : Fin 4) : z.1 (g.vertexMap (t, c) d) = y.1 d := by simp [z]
  refine ⟨_, z, Subtype.ext (funext fun d => ?_), ?_⟩
  · obtain ⟨d, rfl⟩ := (g.vertexMap (t, c)).surjective d
    exact (cornerPoint_perm _ hz s d).trans (hq d).symm
  · exact congrArg (fun p : Surface g => (Quot.mk _ (p, s) : Product g))
      (Quot.sound ⟨c, hca, hyc, ht, rfl, hz⟩).symm

/-- Off the vertices a point of the glued space comes from one point of the product only. -/
theorem eq_of_productMap_eq {x x' : Product g} (hx : height x ≠ 0)
    (h : productMap g x = productMap g x') : x = x' := by
  let F (p : Σ _ : τ, stdSimplex ℝ (Fin 4)) : Set (Product g) :=
    {w | ∃ a y s, s ≠ 0 ∧ cornerPoint a y s = p.2 ∧ overCorner g p.1 a y s = w}
  have hsub (p q) (hpq : g.Glued p q) : F p ⊆ F q := by
    rintro w ⟨a, y, s, hs, hp, rfl⟩
    obtain ⟨t, x⟩ := p
    obtain rfl : cornerPoint a y s = x := hp
    obtain ⟨b, z, hq, hz⟩ := exists_overCorner_eq hs hpq
    exact ⟨b, z, s, hs, hq, hz⟩
  obtain ⟨⟨⟨⟨t, a⟩, y⟩⟩, s⟩ := x
  obtain ⟨⟨⟨⟨t', b⟩, z⟩⟩, s'⟩ := x'
  have hF : F ⟨t, cornerPoint a y s⟩ = F ⟨t', cornerPoint b z s'⟩ :=
    congrArg (Quot.lift F fun p q hpq => (hsub p q hpq).antisymm (hsub q p hpq.symm)) h
  obtain ⟨a', y', s'', hs'', he, hw⟩ : overCorner g t a y s ∈ F ⟨t', cornerPoint b z s'⟩ :=
    hF ▸ ⟨a, y, s, hx, rfl, rfl⟩
  obtain rfl := height_eq he
  exact hw.symm.trans (overCorner_eq hs'' he)

end Published2.CornerProduct
