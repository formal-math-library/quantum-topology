/-
The geodesics of the Farey tessellation, given by their ends.
-/
import Canon.Lemmas.Links2.Farey.Label
import Canon.Lemmas.Links2.Farey.QuotientSurface

/-!
# The geodesics of the Farey tessellation

Two cusps are the ends of a geodesic of the upper half plane. The geodesics whose ends span an edge
of the Farey tessellation are the images of the imaginary axis under the modular group. Their images
in the quotient by a subgroup `Γ` correspond to the orbits of the pairs of cusps.

## Main definition

* `Published2.Farey.Tessellation.geodesic x y`: the geodesic between two cusps.

## Main results

* `Published2.Farey.Tessellation.image_geodesic`: the arcs in the quotient are the images of the
  geodesics.
* `Published2.Farey.Tessellation.exists_edge_equiv`: they correspond to the orbits of edges.
* `Published2.Farey.Tessellation.exists_equiv_arc`: they are the edges of every ideal triangulation
  that is labelled by the edges of the tessellation.
-/

open UpperHalfPlane ModularGroup FareySet.Modular
open scoped MatrixGroups ComplexConjugate

namespace Published2.Farey.Tessellation

/-- The geodesic of the upper half plane between the cusps `p / q` and `r / s`: the half circle with
these two ends, on which the lines from a point to the two ends are perpendicular, or the vertical
half line when one of the cusps is `∞`. -/
def geodesic (x y : Cusp) : Set ℍ :=
  {z | (((vec x).2 * (z : ℂ) - (vec x).1) * conj ((vec y).2 * (z : ℂ) - (vec y).1)).re = 0}

/-- The points of a geodesic, in terms of the real part and the modulus. -/
theorem mem_geodesic_iff {x y : Cusp} {z : ℍ} : z ∈ geodesic x y ↔
    ((vec x).2 * (vec y).2 * Complex.normSq z -
      ((vec x).1 * (vec y).2 + (vec x).2 * (vec y).1) * z.re + (vec x).1 * (vec y).1 : ℝ) = 0 := by
  refine Eq.congr_left ?_
  simp [Complex.normSq_apply]
  ring

/-- The elements of the modular group carry the geodesic between `∞` and `0`, the imaginary axis, to
the other geodesics. -/
theorem mem_geodesic_smul_iff (g : SL(2, ℤ)) {z : ℍ} :
    z ∈ geodesic (g • infty) (g • ofRat 0) ↔ (g⁻¹ • z).re = 0 := by
  obtain ⟨N, hN, -, e, -⟩ := exists_smul_eq g⁻¹ z
  have h1 : act g (vec infty) = (g 0 0, g 1 0) := by simp [act, vec_infty]
  have h2 : act g (vec (ofRat 0)) = (g 0 1, g 1 1) := by simp [act, vec_ofRat]
  have h3 : (g⁻¹ • z).re = 0 ↔ N * (g⁻¹ • z).re = 0 := by simp [hN.ne']
  rw [mem_geodesic_iff, h3, e, Matrix.SpecialLinearGroup.SL2_inv_expl]
  simp only [Matrix.cons_val]
  rcases vec_smul g infty with h | h <;> rcases vec_smul g (ofRat 0) with h' | h' <;>
    rw [h, h', h1, h2] <;> simp only [Prod.neg_mk] <;> push_cast <;> constructor <;> intro h <;>
    linarith

/-- The arcs in the quotient by `Γ` are the images of the geodesics between the ends of the edges of
the Farey tessellation. -/
theorem image_geodesic (Γ : Subgroup SL(2, ℤ)) (g : SL(2, ℤ)) :
    (Quotient.mk _ : ℍ → MulAction.orbitRel.Quotient Γ ℍ) ''
      geodesic (g • infty) (g • ofRat 0) = arc Γ g := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨g⁻¹ • z, (mem_geodesic_smul_iff g).1 hz, congrArg (Quotient.mk _) (smul_inv_smul g z)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨g • z, (mem_geodesic_smul_iff g).2 (by rwa [inv_smul_smul]), rfl⟩

/-- The geodesic between two cusps does not depend on their order. -/
theorem geodesic_comm (x y : Cusp) : geodesic x y = geodesic y x := by
  ext z
  rw [mem_geodesic_iff, mem_geodesic_iff]
  refine Eq.congr_left ?_
  ring

/-- The elements of the modular group that carry the edge between `∞` and `0` to itself. -/
theorem smul_eq_iff {m : SL(2, ℤ)} : s(m • infty, m • ofRat 0) = s(infty, ofRat 0) ↔
    (m = 1 ∨ m = -1) ∨ m = S ∨ m = -S := by
  constructor
  · intro h
    have h0 : geodesic (m • infty) (m • ofRat 0) = geodesic infty (ofRat 0) := by
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, geodesic_comm]
    have h1 : I ∈ geodesic infty (ofRat 0) := by
      rw [← one_smul SL(2, ℤ) infty, ← one_smul SL(2, ℤ) (ofRat 0), mem_geodesic_smul_iff]
      simp
    rw [← h0, mem_geodesic_smul_iff] at h1
    exact eq_of_re_eq_zero h1 (by simp)
  · have h (g : SL(2, ℤ)) (x : Cusp) : (-g) • x = g • x := by
      rw [smul_def, smul_def, ← ofVec_neg]
      congr 1
      ext <;> simp [act] <;> ring
    have hS : s(S • infty, S • ofRat 0) = s(infty, ofRat 0) := by
      rw [smul_def, smul_def, vec_infty, vec_ofRat]
      simp [act, coe_S, ofVec]
    rintro ((rfl | rfl) | rfl | rfl)
    · rw [one_smul, one_smul]
    · rw [h, h, one_smul, one_smul]
    · exact hS
    · rw [h, h, hS]

/-- Two arcs are equal exactly when an element of `Γ` carries one edge of the tessellation to the
other. -/
theorem arc_eq_iff_smul {Γ : Subgroup SL(2, ℤ)} {g g' : SL(2, ℤ)} : arc Γ g = arc Γ g' ↔
    ∃ γ : Γ, s(γ • g • infty, γ • g • ofRat 0) = s(g' • infty, g' • ofRat 0) := by
  rw [arc_eq_iff]
  constructor
  · rintro ⟨γ, hγ, m, hm, e⟩
    refine ⟨⟨γ, hγ⟩, ?_⟩
    rw [Subgroup.mk_smul, Subgroup.mk_smul, ← mul_smul, ← mul_smul, e, mul_smul, mul_smul]
    exact congrArg (Sym2.map (g' • ·)) (smul_eq_iff.2 hm)
  · rintro ⟨γ, h⟩
    refine ⟨γ, γ.2, g'⁻¹ * (γ * g), smul_eq_iff.1 ?_, by rw [mul_inv_cancel_left]⟩
    have h' := congrArg (Sym2.map (g'⁻¹ • ·)) h
    simpa only [Sym2.map_mk, inv_smul_smul, mul_smul, Subgroup.smul_def] using h'

/-- The edges of the Farey tessellation in the quotient by `Γ`, given as orbits of pairs of cusps,
correspond to the arcs. -/
theorem exists_edge_equiv (Γ : Subgroup SL(2, ℤ)) : ∃ e : Edge Γ ≃ Set.range (arc Γ),
    ∀ (x y : Cusp) (h : |det (vec x) (vec y)| = 1),
      (e (Quotient.mk _ ⟨(x, y), h⟩) : Set (MulAction.orbitRel.Quotient Γ ℍ)) =
        Quotient.mk _ '' geodesic x y := by
  have key (p q : {p : Cusp × Cusp // |det (vec p.1) (vec p.2)| = 1}) :
      (Quotient.mk _ '' geodesic p.1.1 p.1.2 : Set (MulAction.orbitRel.Quotient Γ ℍ)) =
        Quotient.mk _ '' geodesic q.1.1 q.1.2 ↔ edgeSetoid Γ p q := by
    obtain ⟨⟨x, y⟩, hp⟩ := p
    obtain ⟨⟨x', y'⟩, hq⟩ := q
    obtain ⟨g, rfl, rfl⟩ := exists_smul_infty_zero hp
    obtain ⟨g', rfl, rfl⟩ := exists_smul_infty_zero hq
    rw [image_geodesic, image_geodesic, arc_eq_iff_smul]
    rfl
  have h0 (p : {p : Cusp × Cusp // |det (vec p.1) (vec p.2)| = 1}) :
      Quotient.mk _ '' geodesic p.1.1 p.1.2 ∈ Set.range (arc Γ) := by
    obtain ⟨g, h1, h2⟩ := exists_smul_infty_zero p.2
    exact ⟨g, by rw [← image_geodesic, h1, h2]⟩
  refine ⟨Equiv.ofBijective (Quotient.lift (fun p => ⟨_, h0 p⟩)
    fun p q h => Subtype.ext ((key p q).2 h)) ⟨fun p q h => ?_, ?_⟩, fun x y h => rfl⟩
  · induction p, q using Quotient.ind₂ with
    | _ p q => exact Quotient.sound ((key p q).1 (congrArg Subtype.val h))
  · rintro ⟨_, g, rfl⟩
    refine ⟨Quotient.mk _ ⟨(g • infty, g • ofRat 0), ?_⟩, Subtype.ext (image_geodesic Γ g)⟩
    rw [abs_det_vec_smul, vec_infty, vec_ofRat]
    simp [det]

/-- An ideal triangulation of a surface that is given by a labelling of the pairs of cusps, and
whose lifted edges are the edges of the Farey tessellation, has the arcs as its edges: the label of
a pair of cusps belongs to the image of the geodesic between them. -/
theorem exists_equiv_arc {Γ : Subgroup SL(2, ℤ)} {S E ι : Type*} [TopologicalSpace S]
    [TopologicalSpace E] [SimplyConnectedSpace E] [MulAction Γ E] {p : E → S}
    {cusp : Cusp → Filter E} (T : FareySet.IdealTriangulation Γ p cusp ι)
    (h : ∀ x y, T.IsEdge s(x, y) ↔ |det (vec x) (vec y)| = 1) :
    ∃ e : ι ≃ Set.range (arc Γ), ∀ x y i, T.label s(x, y) = some i →
      (e i : Set (MulAction.orbitRel.Quotient Γ ℍ)) = Quotient.mk _ '' geodesic x y := by
  obtain ⟨e, he⟩ := exists_equiv_label T h
  obtain ⟨f, hf⟩ := exists_edge_equiv Γ
  refine ⟨e.trans f, fun x y i hi => ?_⟩
  have h1 : label Γ s(x, y) = some (e i) := by rw [he, hi]; rfl
  have h2 : |det (vec x) (vec y)| = 1 := by rw [← isSome_label Γ, h1]; rfl
  have h3 : label Γ s(x, y) = _ := orbitLabel_of_abs_det Γ h2
  rw [h3, Option.some_inj] at h1
  rw [← hf x y h2, h1]
  rfl

end Published2.Farey.Tessellation
