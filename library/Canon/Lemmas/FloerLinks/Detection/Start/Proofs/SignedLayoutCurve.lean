/-
Lemmas only: the boundary of the positive squares of a layered interface is a lattice curve.
-/
import Canon.Lemmas.FloerLinks.Detection.LabelChains.Curve
import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.SignedLayoutRegular

/-!
# The curve of a signed interface

At a vertex with signs in two layers each layer has two squares, so at most one edge leaves the
vertex along the boundary of the positive squares.  Hence this boundary is a lattice curve, through
exactly the vertices at which both signs are present.

## Main results

* `FloerLinks.Lattice.IsTwoSided.eq_of_interfaceChain_eq_one`: valence two.
* `FloerLinks.Lattice.IsTwoSided.exists_isCurve_interfaceChain`: the curve.
-/

open Grid.Cubical
open FloerLinks.Detection (outerFaces squareVertices mem_squareVertices)

namespace FloerLinks.Lattice

variable {P : Finset Vertex} {σ : Square → Bool} {v : Vertex} {o o' : Octant} {p : Plane}

/-- A square at a vertex is a face of an octant on either side of the set. -/
theorem exists_face_of_mem {s : Square} (hs : s ∈ outerFaces P) (hv : v ∈ squareVertices s)
    (b : Bool) :
    ∃ o, octantFace v o s.plane = s ∧ IsExposed (↑(outerFaces P) : Set Square) v o s.plane ∧
      decide (octantCube v o ∈ P) = b := by
  obtain ⟨o, hf, -, -⟩ :=
    FloerLinks.exists_octantFace_eq (mem_squareVertices.1 hv) true
  have he : IsExposed (↑(outerFaces P) : Set Square) v o s.plane := by
    rw [IsExposed, hf]
    exact Finset.mem_coe.2 hs
  by_cases hob : decide (octantCube v o ∈ P) = b
  · exact ⟨o, hf, he, hob⟩
  refine ⟨o.flip s.plane, (octantFace_flip v o s.plane).trans hf, isExposed_flip_iff.2 he, ?_⟩
  rw [decide_eq_decide.2 (mem_iff_of_isExposed he), decide_not]
  revert hob
  cases decide (octantCube v o ∈ P) <;> cases b <;> simp

/-- An edge at a vertex depends on the side of the octant on its axis only. -/
theorem edgeEnd_eq_of_side {r : Plane} (h : o.side r = o'.side r) :
    edgeEnd v o r = edgeEnd v o' r := by
  cases r <;> simp only [Octant.side] at h <;> simp [edgeEnd, h]

/-- A face determines the sides of its octant on the axes in its plane. -/
theorem side_eq_of_octantFace_eq (h : octantFace v o p = octantFace v o' p) {a : Plane}
    (ha : a ≠ p) : o.side a = o'.side a := by
  obtain ⟨i, j, k⟩ := o
  obtain ⟨i', j', k'⟩ := o'
  cases p <;> cases a <;> first
    | exact absurd rfl ha
    | (revert h
       cases i <;> cases j <;> cases k <;> cases i' <;> cases j' <;> cases k' <;>
        simp [octantFace, Octant.side] <;> omega)

/-- Equal faces stay equal one step along an axis in their plane. -/
theorem octantFace_flip_congr {p' r : Plane} (hp : p ≠ r)
    (h : octantFace v o p = octantFace v o' p') :
    octantFace v (o.flip r) p = octantFace v (o'.flip r) p' := by
  obtain rfl : p = p' := by
    have := congrArg Square.plane h
    simpa [FloerLinks.Lattice.plane_octantFace] using this
  obtain ⟨i, j, k⟩ := o
  obtain ⟨i', j', k'⟩ := o'
  cases p <;> cases r <;> first
    | exact absurd rfl hp
    | (revert h
       cases i <;> cases j <;> cases k <;> cases i' <;> cases j' <;> cases k' <;>
        simp [octantFace, Octant.flip] <;> omega)

/-- At a vertex where all squares have one sign the boundary of the positive ones is zero. -/
theorem IsTwoSided.interfaceChain_eq_zero_of_uniform (h : IsTwoSided P)
    (huni : ∀ o o' p p', IsExposed (↑(outerFaces P) : Set Square) v o p →
      IsExposed (↑(outerFaces P) : Set Square) v o' p' →
        σ (octantFace v o p) = σ (octantFace v o' p'))
    (w : Vertex) : interfaceChain P σ v w = 0 := by
  by_contra hne
  obtain ⟨s, hs, hσs, hb, honly, -⟩ := h.exists_of_interfaceChain_ne_zero hne
  obtain ⟨s', hs', hne', hb', -, -⟩ := h.exists_other_face σ hs hb
  obtain ⟨o, hf, he, -⟩ :=
    exists_face_of_mem hs (FloerLinks.Detection.mem_squareVertices_of_boundary_ne_zero hb) true
  obtain ⟨o', hf', he', -⟩ :=
    exists_face_of_mem hs' (FloerLinks.Detection.mem_squareVertices_of_boundary_ne_zero hb') true
  have := huni o o' _ _ he he'
  rw [hf, hf', hσs] at this
  exact hne' (honly s' hs' this.symm hb')

/-- Two squares with different signs at an edge make the boundary nonzero there. -/
theorem IsTwoSided.interfaceChain_ne_zero (h : IsTwoSided P) {s s' : Square}
    (hs : s ∈ outerFaces P) (hs' : s' ∈ outerFaces P) (hσ : σ s' ≠ σ s) {u w : Vertex}
    (hb : s.boundary u w ≠ 0) (hb' : s'.boundary u w ≠ 0) : interfaceChain P σ u w ≠ 0 := by
  rw [h.interfaceChain_eq hs hs' (fun e => hσ (by rw [e])) hb hb', if_neg hσ]
  exact mul_ne_zero (Units.ne_zero _) hb

/-- Where both signs are present the boundary of the positive squares leaves the vertex. -/
theorem IsTwoSided.exists_interfaceChain_ne_zero (h : IsTwoSided P) (hσ : IsLayeredSign P σ)
    {o o' : Octant} {p p' : Plane} (he : IsExposed (↑(outerFaces P) : Set Square) v o p)
    (he' : IsExposed (↑(outerFaces P) : Set Square) v o' p')
    (hne : σ (octantFace v o p) ≠ σ (octantFace v o' p')) :
    ∃ w, interfaceChain P σ v w ≠ 0 := by
  rcases hσ v with huni | ⟨r, t, hr⟩
  · exact absurd (huni o o' p p' he he') hne
  have hflip := (hr o p he).2.1
  obtain ⟨a, hpa, hra⟩ := exists_plane_ne p r
  by_cases hray : σ (octantFace v (o.flip r) p) = σ (octantFace v o p)
  swap
  · refine ⟨edgeEnd v o a, h.interfaceChain_ne_zero he hflip hray
      (boundary_face_ne_zero v o hpa.symm) ?_⟩
    rw [← edgeEnd_flip v o hra]
    exact boundary_face_ne_zero v _ hpa.symm
  obtain ⟨c, hc, hcσ, hside⟩ : ∃ c, IsExposed (↑(outerFaces P) : Set Square) v c p ∧
      σ (octantFace v c p) = σ (octantFace v o p) ∧ c.side r = o'.side r := by
    by_cases hs : o.side r = o'.side r
    · exact ⟨o, he, rfl, hs⟩
    · refine ⟨o.flip r, hflip, hray, ?_⟩
      rw [Octant.side_flip_self]
      exact (Bool.eq_not_of_ne (Ne.symm hs)).symm
  refine ⟨edgeEnd v o' r, h.interfaceChain_ne_zero hc he' (by rw [hcσ]; exact hne.symm) ?_
    (boundary_face_ne_zero v o' (hr o' p' he').1.symm)⟩
  rw [← edgeEnd_eq_of_side hside]
  exact boundary_face_ne_zero v c (hr o p he).1.symm

/-- At a nonzero value a positive face against a negative one. -/
theorem IsTwoSided.exists_positive_face (h : IsTwoSided P) {w : Vertex}
    (hw : interfaceChain P σ v w = 1) :
    ∃ o p a, a ≠ p ∧ IsExposed (↑(outerFaces P) : Set Square) v o p ∧
      σ (octantFace v o p) = true ∧ w = edgeEnd v o a ∧
      signedValue P σ (octantFace v o p) v w = 1 ∧
      ∀ r ∈ outerFaces P, σ r = true → r.boundary v w ≠ 0 → r = octantFace v o p := by
  obtain ⟨s, hs, hσs, hb, honly, e⟩ :=
    h.exists_of_interfaceChain_ne_zero (σ := σ) (u := v) (w := w) (by omega)
  obtain ⟨o, a, ha, hf, he⟩ := exists_face_of_boundary hb
  refine ⟨o, s.plane, a, ha, ?_, ?_, he, ?_, ?_⟩
  · rw [IsExposed, hf]
    exact Finset.mem_coe.2 hs
  · rw [hf, hσs]
  · rw [hf, ← e, hw]
  · rw [hf]
    exact honly

/-- Two positive squares at an edge have opposite values. -/
theorem IsTwoSided.signedValue_eq_neg (h : IsTwoSided P) {x y : Square} {u : Vertex}
    (hx : x ∈ outerFaces P) (hy : y ∈ outerFaces P) (hne : y ≠ x) (hσx : σ x = true)
    (hσy : σ y = true) (hbx : x.boundary v u ≠ 0) (hby : y.boundary v u ≠ 0) :
    signedValue P σ y v u = -signedValue P σ x v u := by
  obtain ⟨z, -, -, -, hz, hval⟩ := h.exists_other_face σ hx hbx
  obtain rfl : y = z := (hz y hy hby).resolve_left hne
  rw [hval, if_pos (hσy.trans hσx.symm)]

section Layers

variable {r : Plane} {t : Bool}
  (hr : ∀ o p, IsExposed (↑(outerFaces P) : Set Square) v o p →
    p ≠ r ∧ IsExposed (↑(outerFaces P) : Set Square) v (o.flip r) p ∧
      (o.side r = t → σ (octantFace v (o.flip r) p) = true → σ (octantFace v o p) = true))
  {c c' : Octant} {q q' b : Plane}
include hr

/-- A positive square has a positive one in the upper layer. -/
theorem positive_flip_of_lower (hc : IsExposed (↑(outerFaces P) : Set Square) v c q)
    (hσc : σ (octantFace v c q) = true) (hct : c.side r ≠ t) :
    (c.flip r).side r = t ∧ σ (octantFace v (c.flip r) q) = true := by
  have hside : (c.flip r).side r = t := by
    rw [Octant.side_flip_self]
    exact (Bool.eq_not_of_ne (Ne.symm hct)).symm
  refine ⟨hside, ?_⟩
  have := (hr _ q (hr c q hc).2.1).2.2 hside
  rw [Octant.flip_flip] at this
  exact this hσc

/-- Along a ray the positive square is in the upper layer and the one below is negative. -/
theorem ray_layers (hc : IsExposed (↑(outerFaces P) : Set Square) v c q)
    (hσc : σ (octantFace v c q) = true) (hb : b ≠ q) (hbr : b ≠ r)
    (hu : ∀ x ∈ outerFaces P, σ x = true → x.boundary v (edgeEnd v c b) ≠ 0 →
      x = octantFace v c q) :
    c.side r = t ∧ σ (octantFace v (c.flip r) q) = false := by
  have hq := hr c q hc
  have hfalse : σ (octantFace v (c.flip r) q) = false := by
    by_contra hh
    refine FloerLinks.Detection.octantFace_flip_ne v c hq.1.symm
      (hu _ (Finset.mem_coe.1 hq.2.1) (Bool.eq_true_of_not_eq_false hh) ?_)
    rw [← edgeEnd_flip v c hbr.symm]
    exact boundary_face_ne_zero v _ hb
  refine ⟨?_, hfalse⟩
  by_contra hct
  simp [(positive_flip_of_lower hr hc hσc hct).2] at hfalse

/-- Two edges along the axis of the layers cannot both leave. -/
theorem IsTwoSided.not_axis_axis (h : IsTwoSided P)
    (hc' : IsExposed (↑(outerFaces P) : Set Square) v c' q')
    (hσc' : σ (octantFace v c' q') = true) (hct : c.side r = t) (hc't : c'.side r ≠ t)
    (hv : signedValue P σ (octantFace v c q) v (edgeEnd v c r) = 1)
    (hv' : signedValue P σ (octantFace v c' q') v (edgeEnd v c' r) = 1)
    (hu : ∀ x ∈ outerFaces P, σ x = true → x.boundary v (edgeEnd v c r) ≠ 0 →
      x = octantFace v c q) : False := by
  obtain ⟨hside, hσf⟩ := positive_flip_of_lower hr hc' hσc' hc't
  have hrq : r ≠ q' := (hr c' q' hc').1.symm
  have hflip := (hr c' q' hc').2.1
  have hE : edgeEnd v (c'.flip r) r = edgeEnd v c r := edgeEnd_eq_of_side (hside.trans hct.symm)
  have hsame := hu _ (Finset.mem_coe.1 hflip) hσf (hE ▸ boundary_face_ne_zero v _ hrq)
  obtain ⟨d, hqd, hrd⟩ := exists_plane_ne q' r
  have e₁ := signedValue_other_edge (P := P) (σ := σ) v (c'.flip r) hrq hqd.symm hrd
  have e₂ := h.signedValue_eq_neg (Finset.mem_coe.1 hflip) (Finset.mem_coe.1 hc')
    (FloerLinks.Detection.octantFace_flip_ne v c' hrq).symm hσf hσc'
    (boundary_face_ne_zero v (c'.flip r) hqd.symm)
    (edgeEnd_flip v c' hrd ▸ boundary_face_ne_zero v c' hqd.symm)
  have e₃ := signedValue_other_edge (P := P) (σ := σ) v c' hqd.symm hrq hrd.symm
  rw [hE, edgeEnd_flip v c' hrd, hsame] at e₁
  rw [edgeEnd_flip v c' hrd, hsame] at e₂
  omega

/-- An edge along the axis of the layers and a ray cannot both leave. -/
theorem IsTwoSided.not_axis_ray (h : IsTwoSided P)
    (hc : IsExposed (↑(outerFaces P) : Set Square) v c q)
    (hc' : IsExposed (↑(outerFaces P) : Set Square) v c' q') (hσc : σ (octantFace v c q) = true)
    (hσc' : σ (octantFace v c' q') = true) (hb : b ≠ q') (hbr : b ≠ r)
    (hv : signedValue P σ (octantFace v c q) v (edgeEnd v c r) = 1)
    (hv' : signedValue P σ (octantFace v c' q') v (edgeEnd v c' b) = 1)
    (hu : ∀ x ∈ outerFaces P, σ x = true → x.boundary v (edgeEnd v c r) ≠ 0 →
      x = octantFace v c q)
    (hu' : ∀ x ∈ outerFaces P, σ x = true → x.boundary v (edgeEnd v c' b) ≠ 0 →
      x = octantFace v c' q') : False := by
  obtain ⟨hc't, hc'f⟩ := ray_layers hr hc' hσc' hb hbr hu'
  have hrq : r ≠ q := (hr c q hc).1.symm
  have hrq' : r ≠ q' := (hr c' q' hc').1.symm
  have hother := signedValue_other_edge (P := P) (σ := σ) v c' hb hrq' hbr
  by_cases hct : c.side r = t
  · have hE : edgeEnd v c' r = edgeEnd v c r := edgeEnd_eq_of_side (hc't.trans hct.symm)
    have hsame := hu _ (Finset.mem_coe.1 hc') hσc' (hE ▸ boundary_face_ne_zero v c' hrq')
    rw [hsame, hE, hv] at hother
    rw [hsame] at hv'
    omega
  · obtain ⟨hside', hσf⟩ := positive_flip_of_lower hr hc hσc hct
    have hflip := (hr c q hc).2.1
    have hside : (c.flip r).side r = c'.side r := hside'.trans hc't.symm
    have hdiff : octantFace v (c.flip r) q ≠ octantFace v c' q' := fun e => by
      have e' := octantFace_flip_congr (r := r) hrq.symm e
      rw [Octant.flip_flip] at e'
      rw [e', hc'f] at hσc
      simp at hσc
    obtain ⟨d, hqd, hrd⟩ := exists_plane_ne q r
    have hbE : (octantFace v (c.flip r) q).boundary v (edgeEnd v c' r) ≠ 0 :=
      edgeEnd_eq_of_side hside ▸ boundary_face_ne_zero v _ hrq
    have e₁ := h.signedValue_eq_neg (Finset.mem_coe.1 hflip) (Finset.mem_coe.1 hc') hdiff.symm
      hσf hσc' hbE (boundary_face_ne_zero v c' hrq')
    have e₂ := signedValue_other_edge (P := P) (σ := σ) v (c.flip r) hrq hqd.symm hrd
    have e₃ := h.signedValue_eq_neg (Finset.mem_coe.1 hflip) (Finset.mem_coe.1 hc)
      (FloerLinks.Detection.octantFace_flip_ne v c hrq).symm hσf hσc
      (boundary_face_ne_zero v (c.flip r) hqd.symm)
      (edgeEnd_flip v c hrd ▸ boundary_face_ne_zero v c hqd.symm)
    have e₄ := signedValue_other_edge (P := P) (σ := σ) v c hqd.symm hrq hrd.symm
    rw [edgeEnd_flip v c hrd] at e₂ e₃
    rw [edgeEnd_eq_of_side hside] at e₂
    omega

end Layers

/-- **Valence two.**  At most one edge of the boundary of the positive squares leaves a vertex. -/
theorem IsTwoSided.eq_of_interfaceChain_eq_one (h : IsTwoSided P) (hσ : IsLayeredSign P σ)
    {w w' : Vertex} (hw : interfaceChain P σ v w = 1) (hw' : interfaceChain P σ v w' = 1) :
    w = w' := by
  rcases hσ v with huni | ⟨r, t, hr⟩
  · have := h.interfaceChain_eq_zero_of_uniform huni w
    omega
  obtain ⟨o, p, a, hap, he, hσo, rfl, hv, honly⟩ := h.exists_positive_face hw
  obtain ⟨o', p', a', hap', he', hσo', rfl, hv', honly'⟩ := h.exists_positive_face hw'
  by_cases ha : a = r <;> by_cases ha' : a' = r
  · rw [ha] at hv honly ⊢
    rw [ha'] at hv' honly' ⊢
    by_cases hside : o.side r = o'.side r
    · exact edgeEnd_eq_of_side hside
    by_cases hot : o.side r = t
    · exact (h.not_axis_axis hr he' hσo' hot (fun e => hside (hot.trans e.symm)) hv hv'
        honly).elim
    · refine (h.not_axis_axis hr he hσo ?_ hot hv' hv honly').elim
      revert hot hside
      cases o.side r <;> cases o'.side r <;> cases t <;> simp
  · rw [ha] at hv honly ⊢
    exact (h.not_axis_ray hr he he' hσo hσo' hap' ha' hv hv' honly honly').elim
  · rw [ha'] at hv' honly' ⊢
    exact (h.not_axis_ray hr he' he hσo' hσo hap ha hv' hv honly' honly).elim
  · obtain ⟨hot, -⟩ := ray_layers hr he hσo hap ha honly
    obtain ⟨hot', -⟩ := ray_layers hr he' hσo' hap' ha' honly'
    have hrp : r ≠ p := (hr o p he).1.symm
    have hrp' : r ≠ p' := (hr o' p' he').1.symm
    by_cases hsame : octantFace v o p = octantFace v o' p'
    · obtain rfl : p = p' := by
        simpa [FloerLinks.Lattice.plane_octantFace] using congrArg Square.plane hsame
      obtain rfl : a = a' := by
        rcases plane_cases (Ne.symm hrp) (Ne.symm hap) (fun e => ha e.symm) a' with e | e | e
        exacts [absurd e hap', absurd e ha', e.symm]
      exact edgeEnd_eq_of_side (side_eq_of_octantFace_eq hsame hap)
    exfalso
    have hE : edgeEnd v o' r = edgeEnd v o r := edgeEnd_eq_of_side (hot'.trans hot.symm)
    have e₁ := h.signedValue_eq_neg (Finset.mem_coe.1 he) (Finset.mem_coe.1 he') (Ne.symm hsame)
      hσo hσo' (boundary_face_ne_zero v o hrp) (hE ▸ boundary_face_ne_zero v o' hrp')
    have e₂ := signedValue_other_edge (P := P) (σ := σ) v o hap hrp ha
    have e₃ := signedValue_other_edge (P := P) (σ := σ) v o' hap' hrp' ha'
    rw [hE] at e₃
    omega

/-- **The curve of a signed interface.** -/
theorem IsTwoSided.exists_isCurve_interfaceChain (h : IsTwoSided P) (hσ : IsLayeredSign P σ) :
    ∃ (S : Finset Vertex) (next : Equiv.Perm Vertex), IsCurve S next ∧
      (∀ u w, interfaceChain P σ u w = curveChain S next u w) ∧
        ∀ u, u ∈ S ↔ ∃ w, interfaceChain P σ u w ≠ 0 := by
  classical
  set V : Finset Vertex := (outerFaces P).biUnion fun s => {s.base, s.middle₁, s.middle₂, s.top}
  refine FloerLinks.Detection.exists_isCurve_of_chain (interfaceChain P σ) V
    (fun u w => interfaceChain_swap u w) (fun u w hne => ?_)
    (fun u w => h.interfaceChain_le_one u w)
    (fun u w w' hw hw' => h.eq_of_interfaceChain_eq_one hσ hw hw') fun u => ?_
  · obtain ⟨s, hs, -, hb, -, -⟩ := h.exists_of_interfaceChain_ne_zero hne
    refine ⟨Finset.mem_biUnion.2 ⟨s, hs, ?_⟩,
      FloerLinks.Detection.adjacent_of_boundary_ne_zero hb⟩
    have := FloerLinks.Detection.mem_squareVertices_of_boundary_ne_zero hb
    rw [mem_squareVertices] at this
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · simp only [interfaceChain]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s hs => ?_
    simp only [signedValue]
    rw [← Finset.mul_sum, FloerLinks.Detection.sum_boundary_snd (V := V) ?_ u, mul_zero]
    have hsV : s ∈ outerFaces P := (Finset.mem_filter.1 hs).1
    simp only [V, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨⟨s, hsV, .inl rfl⟩, ⟨s, hsV, .inr (.inl rfl)⟩, ⟨s, hsV, .inr (.inr (.inl rfl))⟩,
      ⟨s, hsV, .inr (.inr (.inr rfl))⟩⟩

end FloerLinks.Lattice
