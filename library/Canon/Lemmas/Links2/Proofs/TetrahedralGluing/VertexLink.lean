/-
The link of a vertex of a gluing of tetrahedra, in the proofs and in the library.
-/
import Canon.Lemmas.Links2.Proofs.TetrahedralGluing.Vertices
import Canon.Lemmas.Topology.TetrahedralGluing.Link
import Canon.Published2.VertexLink

/-!
# Links of vertices of a gluing of tetrahedra

The proofs say of a gluing of triangles that it is the link of a vertex `w` of a gluing of
tetrahedra, by a choice of a tetrahedron and of an ordering of its corners for each triangle.
Officially the link of a vertex is a surface given by flags, those of the tetrahedra at the vertex.
The flags of a gluing of triangles are the triangles with an ordering of their corners, and the
choices of the proofs are those that carry these flags onto the official ones.

The proofs want the tetrahedra of the triangles to be different, so they have links only for the
vertices that no tetrahedron meets twice.

## Main results

* `Published2.Links.VertexLink.flagSurface`: a gluing of triangles as a surface given by flags.
* `Published2.Links.VertexLink.isLinkMap_iff`: the links of the proofs are the gluings of triangles
  whose flags are those of the official link.
-/

noncomputable section

namespace Published2.Links.VertexLink

open Equiv TetrahedralGluing

variable {σ α : Type}

/-- The steps between the flags of a gluing of triangles: inside a triangle they exchange the first
two or the last two corners, and the third one crosses the side between the first two corners. -/
def step (L : ClosedTriangleGluing α) (i : Fin 3) (φ : α × Perm (Fin 3)) : α × Perm (Fin 3) :=
  if i = 2 then ((L.partner (φ.1, φ.2 2)).1, L.map (φ.1, φ.2 2) * φ.2)
  else (φ.1, φ.2 * swap i (i + 1))

/-- A flag and the one across its side do not have this side in common. -/
theorem step_two_ne (L : ClosedTriangleGluing α) (φ : α × Perm (Fin 3)) :
    ((step L 2 φ).1, (step L 2 φ).2 2) ≠ (φ.1, φ.2 2) := fun h =>
  L.partner_ne (φ.1, φ.2 2) <|
    (Prod.ext rfl (L.map_self (φ.1, φ.2 2)).symm :
      L.partner (φ.1, φ.2 2) = ((step L 2 φ).1, (step L 2 φ).2 2)).trans h

/-- Every step leads back when it is repeated. -/
theorem step_step (L : ClosedTriangleGluing α) (i : Fin 3) (φ : α × Perm (Fin 3)) :
    step L i (step L i φ) = φ := by
  by_cases hi : i = 2
  · have h : ((L.partner (φ.1, φ.2 2)).1, (L.map (φ.1, φ.2 2) * φ.2) 2) = L.partner (φ.1, φ.2 2) :=
      Prod.ext rfl (L.map_self (φ.1, φ.2 2))
    simp only [step, if_pos hi, h, L.partner_partner, L.map_partner, inv_mul_cancel_left]
  · simp only [step, if_neg hi, mul_assoc, swap_mul_self, mul_one]

/-- **The surface given by flags** that is formed by glued triangles.  A flag is a triangle with an
ordering of its corners: it lies at the first corner, on the side between the first two. -/
def flagSurface (L : ClosedTriangleGluing α) : Published3.FlagSurface (α × Perm (Fin 3)) where
  switch i := Function.Involutive.toPerm (step L i) (step_step L i)
  switch_switch i := step_step L i
  switch_comm φ := by
    change step L 0 (step L 2 φ) = step L 2 (step L 0 φ)
    have : swap (0 : Fin 3) 1 2 = 2 := by decide
    simp [step, mul_assoc, this]
  switch_zero_ne φ h := by
    have h : (φ.1, φ.2 * swap 0 1) = φ := h
    simpa using congrArg (fun ψ => φ.2⁻¹ (ψ.2 0)) h
  switch_one_ne φ h := by
    have h : (φ.1, φ.2 * swap 1 2) = φ := h
    simpa using congrArg (fun ψ => φ.2⁻¹ (ψ.2 1)) h
  switch_two_ne φ h := by
    have h : step L 2 φ = step L 0 φ := h
    have : swap (0 : Fin 3) 1 2 = 2 := by decide
    exact step_two_ne L φ (by rw [h]; simp [step, this])

/-- The ordering of the corners of a tetrahedron that belongs to an ordering of the corners of its
triangle: first comes the framed vertex, then the corners in the given order. -/
def order (f : Perm (Fin 4)) (p : Perm (Fin 3)) : Perm (Fin 4) :=
  f * extendCorner p * (finRotate 4)⁻¹

/-- The first corner is the framed vertex. -/
theorem order_zero (f : Perm (Fin 4)) (p : Perm (Fin 3)) : order f p 0 = f 3 := by
  rw [order, Perm.mul_apply, Perm.mul_apply, show (finRotate 4)⁻¹ 0 = 3 by decide,
    extendCorner_three]

/-- The last corner is the last one of the triangle. -/
theorem order_three (f : Perm (Fin 4)) (p : Perm (Fin 3)) :
    order f p 3 = f (p 2).castSucc := by
  rw [order, Perm.mul_apply, Perm.mul_apply,
    show (finRotate 4)⁻¹ 3 = (2 : Fin 3).castSucc by decide, extendCorner_castSucc]

/-- Exchanging corners of the triangle exchanges the corners of the tetrahedron. -/
theorem order_mul_swap (f : Perm (Fin 4)) (p : Perm (Fin 3)) {i : Fin 3} (hi : i ≠ 2) :
    order f (p * swap i (i + 1)) = order f p * swap i.succ (i.succ + 1) := by
  have : ∀ i : Fin 3, i ≠ 2 → extendCorner (swap i (i + 1)) * (finRotate 4)⁻¹ =
      (finRotate 4)⁻¹ * swap i.succ (i.succ + 1) := by decide
  rw [order, order, extendCorner_mul, ← mul_assoc, mul_assoc, this i hi]
  simp only [mul_assoc]

/-- **The links of the proofs are the official ones.**  A gluing of triangles is the link of a
vertex in the sense of the proofs, by the tetrahedra `tet` and the frames `fr`, exactly when the
tetrahedra are different and the flags of the triangles correspond by these choices to the flags of
the official link, with the same steps between them. -/
theorem isLinkMap_iff {L : ClosedTriangleGluing α} {K : TetrahedralGluing σ} {tet : α → σ}
    {fr : α → Perm (Fin 4)} (c : σ × Fin 4) :
    IsLinkMap L K (K.cornerClass c) tet fr ↔ Function.Injective tet ∧
      ∃ e : α × Perm (Fin 3) ≃ Published2.VertexLink.FlagAt K (K.vertex c.1 c.2),
        (∀ φ, (e φ).1 = (tet φ.1, order (fr φ.1) φ.2)) ∧ ∀ i φ, e ((flagSurface L).switch i φ) =
          (Published2.VertexLink.link K (K.vertex c.1 c.2)).switch i (e φ) := by
  have hstep (φ : α × Perm (Fin 3)) : GluingFlag.adjacent K 3 (tet φ.1, order (fr φ.1) φ.2) =
      ((K.partner (tet φ.1, fr φ.1 (φ.2 2).castSucc)).1,
        K.vertexMap (tet φ.1, fr φ.1 (φ.2 2).castSucc) * fr φ.1 * extendCorner φ.2 *
          (finRotate 4)⁻¹) := by
    rw [GluingFlag.adjacent_three, order_three]
    simp only [order, mul_assoc]
  constructor
  · intro h
    refine ⟨h.injective, ?_⟩
    have hv (φ : α × Perm (Fin 3)) :
        K.vertex (tet φ.1) (order (fr φ.1) φ.2 0) = K.vertex c.1 c.2 := by
      rw [order_zero]
      exact (GluingCells.cornerClass_eq_iff K (tet φ.1, fr φ.1 3) c).1 (h.apex φ.1)
    refine ⟨Equiv.ofBijective (fun φ => ⟨(tet φ.1, order (fr φ.1) φ.2), hv φ⟩) ⟨?_, ?_⟩,
      fun φ => rfl, fun i φ => Subtype.ext ?_⟩
    · rintro ⟨t, p⟩ ⟨t', p'⟩ he
      obtain ⟨ht, hp⟩ := Prod.mk.inj (congrArg Subtype.val he)
      obtain rfl := h.injective ht
      refine Prod.ext rfl (Equiv.ext fun b => Fin.castSucc_injective 3 ?_)
      rw [← extendCorner_castSucc, ← extendCorner_castSucc,
        mul_left_cancel (mul_right_cancel hp)]
    · rintro ⟨⟨s, ρ⟩, hs⟩
      obtain ⟨t, rfl, ht⟩ := h.only s (ρ 0) ((GluingCells.cornerClass_eq_iff K (s, ρ 0) c).2 hs)
      obtain ⟨p, hp⟩ := exists_extendCorner_eq ((fr t)⁻¹ * ρ * finRotate 4) (by
        rw [Perm.mul_apply, Perm.mul_apply, show finRotate 4 3 = 0 by decide, ← ht]
        exact (fr t).symm_apply_apply 3)
      refine ⟨(t, p), Subtype.ext (Prod.ext rfl ?_)⟩
      simp [order, hp, mul_assoc]
    · change (tet (step L i φ).1, order (fr (step L i φ).1) (step L i φ).2) =
        GluingFlag.adjacent K i.succ (tet φ.1, order (fr φ.1) φ.2)
      by_cases hi : i = 2
      · subst hi
        refine Eq.trans ?_ (hstep φ).symm
        rw [h.partner, h.map]
        simp [step, order, extendCorner_mul, mul_assoc]
      · rw [GluingFlag.adjacent_of_ne (j := i.succ) (fun h => hi (Fin.succ_injective _ h)), step,
          if_neg hi, order_mul_swap _ _ hi]
  · rintro ⟨hinj, e, he, hr⟩
    have key (t : α) (a : Fin 3) :
        tet (L.partner (t, a)).1 = (K.partner (tet t, fr t a.castSucc)).1 ∧
          fr (L.partner (t, a)).1 * extendCorner (L.map (t, a)) =
            K.vertexMap (tet t, fr t a.castSucc) * fr t := by
      have h := (he _).symm.trans ((congrArg Subtype.val (hr 2 (t, swap 2 a))).trans
        ((congrArg (GluingFlag.adjacent K 3) (he _)).trans (hstep _)))
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h2 : order (fr (step L 2 (t, swap 2 a)).1) (step L 2 (t, swap 2 a)).2 = _ := h2
      have h1 : tet (step L 2 (t, swap 2 a)).1 = _ := h1
      simp only [step, if_true, swap_apply_left, order, extendCorner_mul, ← mul_assoc] at h1 h2
      exact ⟨h1, mul_right_cancel (mul_right_cancel h2)⟩
    refine ⟨hinj, fun t => ?_, fun s i hs => ?_, fun t a => ?_, fun t a => (key t a).2.symm⟩
    · refine (GluingCells.cornerClass_eq_iff K (tet t, fr t 3) c).2 ?_
      have h := (e (t, 1)).2
      rwa [he, order_zero] at h
    · have h := he (e.symm ⟨(s, swap 0 i), by
        rw [swap_apply_left]
        exact (GluingCells.cornerClass_eq_iff K (s, i) c).1 hs⟩)
      rw [e.apply_symm_apply] at h
      obtain ⟨h, h'⟩ := Prod.mk.inj h
      refine ⟨_, h.symm, ?_⟩
      rw [← order_zero, ← h', swap_apply_left]
    · refine Prod.ext (key t a).1.symm ?_
      rw [← K.vertexMap_self, ← L.map_self, ← extendCorner_castSucc]
      exact congrArg (fun p : Perm (Fin 4) => p a.castSucc) (key t a).2.symm

/-- The proofs also speak of the link of a class of pairs of different corners, which is an edge:
only the gluing without triangles is one. -/
theorem isLinkMap_iff_isEmpty {L : ClosedTriangleGluing α} {K : TetrahedralGluing σ}
    {w : K.EndPair} (hw : ∀ c, K.cornerClass c ≠ w) {tet : α → σ} {fr : α → Perm (Fin 4)} :
    IsLinkMap L K w tet fr ↔ IsEmpty α :=
  ⟨fun h => ⟨fun t => hw _ (h.apex t)⟩, fun _ => ⟨Function.injective_of_subsingleton tet,
    isEmptyElim, fun _ _ h => (hw _ h).elim, isEmptyElim, isEmptyElim⟩⟩

end Published2.Links.VertexLink
