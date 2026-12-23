/-
Continuous branches of a Morse knot over a connected set of regular levels.
-/
import Canon.Lemmas.Kontsevich.Invariance.PictureOfKnot
import Canon.Lemmas.Kontsevich.Invariance.EdgeDiagram
import Canon.Lemmas.Kontsevich.Invariance.EdgeForms
import Canon.Lemmas.Kontsevich.Invariance.EdgeSmooth
import Canon.Lemmas.Kontsevich.Integrand

/-!
# Branches of a Morse knot

Over a connected set of regular levels a Morse knot is a finite union of graphs: the points of
the knot at a regular level are the points of the edges of a picture of the knot that live at
that level, the set of these edges does not change along a connected set of regular levels, and
a continuous branch of the knot over such a set follows one edge.

## Main results

* `Kontsevich.eq_of_height_eq_of_planar_eq`, `Kontsevich.csInf_param`: a point of a knot is
  given by its height and its complex coordinate, and its parameter in `[0, 2π)` is the least
  nonnegative one.
* `Picture.PresentsBy.exists_alive_pos_eq`, `Picture.PresentsBy.exists_height_planar_pos`: the
  points of the knot at a regular level are the points of the edges.
* `Picture.PresentsBy.alive_of_isPreconnected`: the edges that live at one level of a connected
  set of regular levels live at all its levels.
* `Picture.PresentsBy.eq_pos_of_continuous`: a continuous branch of the knot over a connected
  set of regular levels that starts on an edge stays on it.
* `Kontsevich.isPreconnected_eval_image`, `Kontsevich.isRegularLevel_of_mem_eval_image`: the
  heights number `j` of the points of a connected component of the decreasing sequences of
  regular levels form a connected set of regular levels.
-/

open scoped Manifold

open Set

noncomputable section

namespace Kontsevich

open Invariance

/-- A point of a knot in `ℝ³ = ℂ × ℝ` is given by its height and its complex coordinate. -/
theorem eq_of_height_eq_of_planar_eq (K : Knot3) {a b : ℝ} (hh : K.height 0 a = K.height 0 b)
    (hz : integral.planar K 0 a = integral.planar K 0 b) : K 0 a = K 0 b := by
  have h0 : K 0 a 0 = K 0 b 0 := congrArg Complex.re hz
  have h1 : K 0 a 1 = K 0 b 1 := congrArg Complex.im hz
  have h2 : K 0 a 2 = K 0 b 2 := hh
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The parameter in `[0, 2π)` of a point of a knot is the least nonnegative parameter with the
height and the complex coordinate of the point. -/
theorem csInf_param (K : Knot3) {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 2 * Real.pi) {t : ℝ} {z : ℂ}
    (ht : K.height 0 a = t) (hz : integral.planar K 0 a = z) :
    sInf {x : ℝ | 0 ≤ x ∧ K.height 0 x = t ∧ integral.planar K 0 x = z} = a := by
  refine IsLeast.csInf_eq ⟨⟨h0, ht, hz⟩, ?_⟩
  rintro x ⟨hx0, hxt, hxz⟩
  obtain ⟨-, k, hk⟩ := K.injective
    (eq_of_height_eq_of_planar_eq K (hxt.trans ht.symm) (hxz.trans hz.symm))
  have hpi := Real.two_pi_pos
  have hk1 : (-1 : ℝ) < k := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hpi.le
    linarith
  have hk0 : (0 : ℤ) ≤ k := by
    have : (-1 : ℤ) < k := by exact_mod_cast hk1
    omega
  have hk0' : (0 : ℝ) ≤ k := by exact_mod_cast hk0
  nlinarith [mul_nonneg hk0' hpi.le]

/-- The least nonnegative parameter with the height and the complex coordinate of a point of a
knot lies in `[0, 2π)` and is a parameter of the point. -/
theorem csInf_param_spec (K : Knot3) {t : ℝ} {z : ℂ}
    (h : ∃ x : ℝ, K.height 0 x = t ∧ integral.planar K 0 x = z) :
    (0 ≤ sInf {x : ℝ | 0 ≤ x ∧ K.height 0 x = t ∧ integral.planar K 0 x = z} ∧
      sInf {x : ℝ | 0 ≤ x ∧ K.height 0 x = t ∧ integral.planar K 0 x = z} < 2 * Real.pi) ∧
      K.height 0 (sInf {x : ℝ | 0 ≤ x ∧ K.height 0 x = t ∧ integral.planar K 0 x = z}) = t ∧
      integral.planar K 0 (sInf {x : ℝ | 0 ≤ x ∧ K.height 0 x = t ∧ integral.planar K 0 x = z})
        = z := by
  obtain ⟨x, hx, hz⟩ := h
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 x
  rw [zero_add] at hmem
  have hK : K 0 (toIcoMod Real.two_pi_pos 0 x) = K 0 x := by
    rw [toIcoMod]
    exact (K.periodic 0).sub_zsmul_eq _
  have ht : K.height 0 (toIcoMod Real.two_pi_pos 0 x) = t := by
    rw [← hx]
    exact congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) hK
  have hz' : integral.planar K 0 (toIcoMod Real.two_pi_pos 0 x) = z := by
    rw [← hz]
    exact congrArg (fun p : EuclideanSpace ℝ (Fin 3) => (⟨p 0, p 1⟩ : ℂ)) hK
  rw [csInf_param K hmem.1 hmem.2 ht hz']
  exact ⟨hmem, ht, hz'⟩

/-- A connected set contained in a set lies in the connected component, in that set, of each of
its points; a point of a set lies in its component; a component is connected and contained in
the set.  Hence the heights number `j` of the points of a component of a set of sequences form
a connected set. -/
theorem isPreconnected_eval_image {m : ℕ} (F : Set (Fin m → ℝ)) (τ : Fin m → ℝ) (j : Fin m) :
    IsPreconnected (Function.eval j '' connectedComponentIn F τ) :=
  isPreconnected_connectedComponentIn.image _ (continuous_apply j).continuousOn

/-- The heights of the points of a connected component of the decreasing sequences of regular
levels of a link are regular levels. -/
theorem isRegularLevel_of_mem_eval_image {n : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {m : ℕ}
    (τ : Fin m → ℝ) (j : Fin m) {t : ℝ}
    (ht : t ∈ Function.eval j '' connectedComponentIn (integral.levels L m) τ) :
    integral.IsRegularLevel L t := by
  obtain ⟨σ, hσ, rfl⟩ := ht
  exact (connectedComponentIn_subset _ _ hσ).2 j

namespace Invariance

namespace Picture.PresentsBy

variable {K : Knot3} {M : Picture} {s : Fin (M.c + 1) → ℝ}

/-- The height of the knot at the end of the arc of an edge is its height at a critical
parameter. -/
theorem exists_height_succ_eq (hP : M.PresentsBy K s) (e : Fin M.c) :
    ∃ e' : Fin M.c, K.height 0 (s e.succ) = K.height 0 (s e'.castSucc) := by
  by_cases h : (e : ℕ) + 1 < M.c
  · exact ⟨⟨e + 1, h⟩, congrArg _ (congrArg s (Fin.ext rfl))⟩
  · have hl : e.succ = Fin.last M.c := Fin.ext (by simp; omega)
    refine ⟨⟨0, e.pos⟩, ?_⟩
    rw [hl, hP.last]
    exact K.periodic_height 0 (s 0)

/-- A regular level of the knot is not an end of the interval of heights of an edge. -/
theorem ne_lo_hi_of_isRegularLevel (hP : M.PresentsBy K s) {t : ℝ}
    (ht : integral.IsRegularLevel K t) (e : Fin M.c) : t ≠ M.lo e ∧ t ≠ M.hi e := by
  have h1 := ((hP.isRegularLevel_iff t).1 ht).2
  obtain ⟨e', he'⟩ := hP.exists_height_succ_eq e
  have ha : K.height 0 (s e.castSucc) ≠ t := h1 e
  have hb : K.height 0 (s e.succ) ≠ t := he' ▸ h1 e'
  rw [hP.lo e, hP.hi e]
  constructor
  · rcases min_choice (K.height 0 (s e.castSucc)) (K.height 0 (s e.succ)) with h | h <;> rw [h]
    · exact ha.symm
    · exact hb.symm
  · rcases max_choice (K.height 0 (s e.castSucc)) (K.height 0 (s e.succ)) with h | h <;> rw [h]
    · exact ha.symm
    · exact hb.symm

/-- An edge that lives at one level of a connected set of regular levels lives at all its
levels. -/
theorem alive_of_isPreconnected (hP : M.PresentsBy K s) {I : Set ℝ} (hI : IsPreconnected I)
    (hreg : ∀ t ∈ I, integral.IsRegularLevel K t) {e : Fin M.c} {t t' : ℝ} (ht : t ∈ I)
    (ht' : t' ∈ I) (he : M.Alive e t) : M.Alive e t' := by
  have hord := hI.ordConnected
  obtain ⟨hlo, hhi⟩ := hP.ne_lo_hi_of_isRegularLevel (hreg t' ht') e
  constructor
  · by_contra hcon
    have hlt : t' < M.lo e := lt_of_le_of_ne (not_lt.1 hcon) hlo
    have hmem : M.lo e ∈ I := hord.out ht' ht ⟨hlt.le, he.1.le⟩
    exact (hP.ne_lo_hi_of_isRegularLevel (hreg _ hmem) e).1 rfl
  · by_contra hcon
    have hlt : M.hi e < t' := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm hhi)
    have hmem : M.hi e ∈ I := hord.out ht ht' ⟨he.2.le, hlt.le⟩
    exact (hP.ne_lo_hi_of_isRegularLevel (hreg _ hmem) e).2 rfl

/-- A point of the knot at a regular level is the point of an edge that lives at this level. -/
theorem exists_alive_pos_eq (hP : M.PresentsBy K s) {t : ℝ} (ht : integral.IsRegularLevel K t)
    {z : ℂ} (hz : ∃ x : ℝ, K.height 0 x = t ∧ integral.planar K 0 x = z) :
    ∃ e : Fin M.c, M.Alive e t ∧ M.pos e t = z := by
  obtain ⟨x, hxt, hxz⟩ := hz
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos 0 x
  rw [zero_add] at hmem
  have hh : K.height (0 : Fin 1) (toIcoMod Real.two_pi_pos 0 x) = t := by
    rw [height_toIcoMod, hxt]
  obtain ⟨e, he, hpe⟩ := hP.exists_edgePoint_eq ht
    (p := ((0 : Fin 1), toIcoMod Real.two_pi_pos 0 x)) ⟨hmem.1, hmem.2⟩ hh
  refine ⟨e, he, ?_⟩
  rw [← hP.planar_edgePoint he, hpe, ← hxz]
  exact apply_toIcoMod_two_pi (periodic_planar K) x

/-- The point of an edge at one of its heights is a point of the knot, with a parameter in
`[0, 2π)`. -/
theorem exists_height_planar_pos (hP : M.PresentsBy K s) {e : Fin M.c} {t : ℝ}
    (he : M.Alive e t) :
    (0 ≤ (edgePoint K s e t).2 ∧ (edgePoint K s e t).2 < 2 * Real.pi) ∧
      K.height 0 (edgePoint K s e t).2 = t ∧
        integral.planar K 0 (edgePoint K s e t).2 = M.pos e t :=
  ⟨edgePoint_mem K s e t, hP.height_edgePoint he, hP.planar_edgePoint he⟩

/-- The least nonnegative parameter of the point of an edge at one of its heights is the
parameter of the point of the edge. -/
theorem csInf_pos (hP : M.PresentsBy K s) {e : Fin M.c} {t : ℝ} (he : M.Alive e t) :
    sInf {x : ℝ | 0 ≤ x ∧ K.height 0 x = t ∧ integral.planar K 0 x = M.pos e t} =
      (edgePoint K s e t).2 :=
  csInf_param K (edgePoint_mem K s e t).1 (edgePoint_mem K s e t).2 (hP.height_edgePoint he)
    (hP.planar_edgePoint he)

/-- A continuous branch of the knot over a connected set of regular levels that is on an edge
at one level is on this edge at all levels. -/
theorem eq_pos_of_continuous (hP : M.PresentsBy K s) (hM : M.IsMorseLike) {I : Set ℝ}
    (hI : IsPreconnected I) (hreg : ∀ t ∈ I, integral.IsRegularLevel K t) {z : I → ℂ}
    (hz : Continuous z)
    (hpt : ∀ t : I, ∃ x : ℝ, K.height 0 x = t ∧ integral.planar K 0 x = z t) {t₀ : I}
    {e : Fin M.c} (he : M.Alive e t₀) (h0 : z t₀ = M.pos e t₀) (t : I) : z t = M.pos e t := by
  classical
  have : PreconnectedSpace I := Subtype.preconnectedSpace hI
  -- the positions of the edges that live on the set are continuous on it
  have hcont : ∀ f : Fin M.c, M.Alive f t₀ → Continuous fun t : I => M.pos f t := by
    intro f hf
    refine ContinuousOn.comp_continuous (hM.smooth f).continuousOn continuous_subtype_val ?_
    intro t
    exact hP.alive_of_isPreconnected hI hreg t₀.2 t.2 hf
  have hclosed : ∀ f : Fin M.c, IsClosed {t : I | M.Alive f t ∧ z t = M.pos f t} := by
    intro f
    by_cases hf : M.Alive f t₀
    · have : {t : I | M.Alive f t ∧ z t = M.pos f t} = {t : I | z t = M.pos f t} := by
        ext t
        exact ⟨fun h => h.2, fun h => ⟨hP.alive_of_isPreconnected hI hreg t₀.2 t.2 hf, h⟩⟩
      rw [this]
      exact isClosed_eq hz (hcont f hf)
    · have : {t : I | M.Alive f t ∧ z t = M.pos f t} = ∅ := by
        ext t
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h
        exact absurd (hP.alive_of_isPreconnected hI hreg t.2 t₀.2 h) hf
      rw [this]
      exact isClosed_empty
  -- the set where the branch is on the edge `e` is open and closed
  have hcompl : {t : I | M.Alive e t ∧ z t = M.pos e t}ᶜ =
      ⋃ f ∈ (Finset.univ.erase e : Finset (Fin M.c)),
        {t : I | M.Alive f t ∧ z t = M.pos f t} := by
    ext t
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_erase, Finset.mem_univ,
      and_true, exists_prop]
    constructor
    · intro h
      obtain ⟨f, hf, hzf⟩ := hP.exists_alive_pos_eq (hreg t t.2) (hpt t)
      refine ⟨f, ?_, hf, hzf.symm⟩
      rintro rfl
      exact h ⟨hf, hzf.symm⟩
    · rintro ⟨f, hfe, hf, hzf⟩ ⟨hea, hze⟩
      exact hM.pos_ne f e t hfe hf hea (hzf.symm.trans hze)
  have hopen : IsOpen {t : I | M.Alive e t ∧ z t = M.pos e t} := by
    rw [← isClosed_compl_iff, hcompl]
    exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun f _ => hclosed f
  have huniv : {t : I | M.Alive e t ∧ z t = M.pos e t} = univ :=
    IsClopen.eq_univ ⟨hclosed e, hopen⟩ ⟨t₀, he, h0⟩
  have ht : t ∈ {t : I | M.Alive e t ∧ z t = M.pos e t} := huniv ▸ mem_univ t
  exact ht.2

end Picture.PresentsBy

end Invariance

end Kontsevich

end
