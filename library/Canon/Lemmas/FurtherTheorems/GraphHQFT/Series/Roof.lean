/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Series.Filling

/-!
# An annulus replaced by three

Under an annulus of four triangles on a surface there is a solid torus.  Three annuli cover the
same part of the surface.  With the roof of the solid torus they meet as the four annuli of the
standard solid torus.

## Main definitions

* `FurtherTheorems.GraphHQFT.floorMap`, `roofMap`: the lower side of the solid torus and the upper
  ones, as annuli.
* `FurtherTheorems.GraphHQFT.IsSeries`: three annuli in place of one.

## Main results

* `FurtherTheorems.GraphHQFT.IsSeries.seriesFace_eq_iff`: how the annuli meet.
-/

open Set Function
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The place on the lower side of the triangle of a height on the annulus. -/
def floorMap : C(Circle × I, wedge × Circle) where
  toFun z := (⟨⟨2 * z.2 - 1, 0⟩, le_rfl, by
    have := z.2.2
    rw [sub_nonneg, abs_le]
    constructor <;> linarith [this.1, this.2]⟩, z.1)
  continuous_toFun := by
    have h : Continuous fun z : Circle × I => (z.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    exact (Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      (((continuous_const.mul h).sub continuous_const).prodMk continuous_const)) _).prodMk
        continuous_fst

/-- The place on the upper sides of the triangle of a height on the annulus. -/
def roofMap : C(Circle × I, wedge × Circle) where
  toFun z := (⟨⟨2 * z.2 - 1, 1 - |2 * (z.2 : ℝ) - 1|⟩, by
    have := z.2.2
    rw [sub_nonneg, abs_le]
    constructor <;> linarith [this.1, this.2], le_rfl⟩, z.1)
  continuous_toFun := by
    have h : Continuous fun z : Circle × I => 2 * (z.2 : ℝ) - 1 :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const
    exact (Continuous.subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      (h.prodMk (continuous_const.sub h.abs))) _).prodMk continuous_fst

theorem floorMap_injective : Injective floorMap := fun z z' e => by
  have h : 2 * (z.2 : ℝ) - 1 = 2 * z'.2 - 1 :=
    congrArg (fun p : wedge × Circle => (p.1 : ℂ).re) e
  have h' : z.1 = z'.1 := congrArg (fun p : wedge × Circle => p.2) e
  exact Prod.ext h' (Subtype.ext (by linarith))

theorem roofMap_injective : Injective roofMap := fun z z' e => by
  have h : 2 * (z.2 : ℝ) - 1 = 2 * z'.2 - 1 :=
    congrArg (fun p : wedge × Circle => (p.1 : ℂ).re) e
  have h' : z.1 = z'.1 := congrArg (fun p : wedge × Circle => p.2) e
  exact Prod.ext h' (Subtype.ext (by linarith))

/-- The lower and the upper sides meet in the corners. -/
theorem roofMap_eq_floorMap_iff {z z' : Circle × I} :
    roofMap z = floorMap z' ↔ z = z' ∧ ((z.2 : ℝ) = 0 ∨ (z.2 : ℝ) = 1) := by
  have key : |2 * (z.2 : ℝ) - 1| = 1 ↔ (z.2 : ℝ) = 0 ∨ (z.2 : ℝ) = 1 := by
    rw [abs_eq zero_le_one, or_comm]
    exact or_congr ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩
      ⟨fun h => by linarith, fun h => by rw [h]; norm_num⟩
  constructor
  · intro e
    have h : 2 * (z.2 : ℝ) - 1 = 2 * z'.2 - 1 :=
      congrArg (fun p : wedge × Circle => (p.1 : ℂ).re) e
    have h' : 1 - |2 * (z.2 : ℝ) - 1| = 0 :=
      congrArg (fun p : wedge × Circle => (p.1 : ℂ).im) e
    exact ⟨Prod.ext (congrArg (fun p : wedge × Circle => p.2) e) (Subtype.ext (by linarith)),
      key.1 (by linarith)⟩
  · rintro ⟨rfl, h⟩
    refine Prod.ext (Subtype.ext (Complex.ext rfl ?_)) rfl
    show 1 - |2 * (z.2 : ℝ) - 1| = 0
    rw [key.2 h, sub_self]

/-- **The two sides are the boundary** of the solid torus. -/
theorem exists_wedgeBoundary_eq_iff {p : wedge × Circle} :
    (∃ z, wedgeBoundary z = p) ↔ (∃ z, floorMap z = p) ∨ ∃ z, roofMap z = p := by
  constructor
  · rintro ⟨⟨⟨z, hz⟩, θ⟩, rfl⟩
    obtain ⟨⟨h₀, h₁⟩, h⟩ := mem_frontier_wedge.1 hz
    have hr := abs_le.1 (sub_nonneg.1 (h₀.trans h₁))
    have hu : (z.re + 1) / 2 ∈ I := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hu' : 2 * ((z.re + 1) / 2) - 1 = z.re := by ring
    refine h.imp (fun h => ⟨(θ, ⟨_, hu⟩), ?_⟩) fun h => ⟨(θ, ⟨_, hu⟩), ?_⟩
    · exact Prod.ext (Subtype.ext (Complex.ext hu' h.symm)) rfl
    · refine Prod.ext (Subtype.ext (Complex.ext hu' ?_)) rfl
      show 1 - |2 * ((z.re + 1) / 2) - 1| = z.im
      rw [hu', h]
  · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨(⟨_, mem_frontier_wedge.2 ⟨(floorMap z).1.2, .inl rfl⟩⟩, z.1), rfl⟩
    · exact ⟨(⟨_, mem_frontier_wedge.2 ⟨(roofMap z).1.2, .inr rfl⟩⟩, z.1), rfl⟩

variable {W : Type*} [TopologicalSpace W] (a : Bool)
  (G : Bool → Bool → Fin 4 → C(stdSimplex ℝ (Fin 3), W))

/-- Where two triangles of four annuli meet as those on the boundary of the solid torus. -/
def MeetsAs (o e : Bool) (m : Fin 4) (o' e' : Bool) (m' : Fin 4) : Prop :=
  ∀ q q', G o e m q = G o' e' m' q' ↔ wedgeFace o e m q = wedgeFace o' e' m' q'

/-- **Three annuli in place of one**: the annuli `G o e`, but for `G false a`, cover the same points
as this one.  They meet as on the boundary of the solid torus, and so do they with the boundary of
the annulus `G false a`.  The latter has a meridian off theirs. -/
structure IsSeries : Prop where
  meets : ∀ o e m o' e' m', (o, e) ≠ (false, a) → (o', e') ≠ (false, a) →
    MeetsAs G o e m o' e' m'
  isRing : IsRing (G false a)
  border : ∀ m q o e m' q', (o, e) ≠ (false, a) → ringHeight m q = 0 ∨ ringHeight m q = 1 →
    (G false a m q = G o e m' q' ↔ wedgeFace false a m q = wedgeFace o e m' q')
  cover : ∀ w, (∃ m q, G false a m q = w) ↔ ∃ o e m q, (o, e) ≠ (false, a) ∧ G o e m q = w
  apart : ∀ o e m q m' q', (o, e) ≠ (false, a) → (ring m q).1 = 1 → (ring m' q').1 = -1 →
    G o e m q ≠ G false a m' q'

variable {a G}

/-- The triangles with the annulus pushed to the roof of the solid torus. -/
def seriesFace (a : Bool) (G : Bool → Bool → Fin 4 → C(stdSimplex ℝ (Fin 3), W))
    (ν : C(wedge × Circle, W)) (o e : Bool) (m : Fin 4) : C(stdSimplex ℝ (Fin 3), W) :=
  if (o, e) = (false, a) then (ν.comp roofMap).comp (ring m) else G o e m

namespace IsSeries

/-- The copies may be exchanged. -/
theorem exchange {b : Bool} (h : IsSeries (!b) G) : IsSeries b fun o e => G o (!e) := by
  have key : ∀ {o e}, (o, e) ≠ (false, b) → (o, !e) ≠ (false, !b) := by simp
  have hw : ∀ {o e m q o' e' m' q'}, wedgeFace o (!e) m q = wedgeFace o' (!e') m' q' ↔
      wedgeFace o e m q = wedgeFace o' e' m' q' := by simp [wedgeFace_eq_iff]
  exact {
    meets := fun o e m o' e' m' ho ho' q q' =>
      (h.meets _ _ m _ _ m' (key ho) (key ho') q q').trans hw
    isRing := h.isRing
    border := fun m q o e m' q' ho hq => (h.border m q o _ m' q' (key ho) hq).trans hw
    cover := fun w => (h.cover w).trans
      ⟨fun ⟨o, e, m, q, ho, hw⟩ => ⟨o, !e, m, q, by simpa [Bool.not_eq_eq_eq_not] using ho, by
        rwa [Bool.not_not]⟩, fun ⟨o, e, m, q, ho, hw⟩ => ⟨o, !e, m, q, key ho, hw⟩⟩
    apart := fun o e m q m' q' ho => h.apart o _ m q m' q' (key ho) }

variable (h : IsSeries a G) {ν : C(wedge × Circle, W)} (hν : Injective ν)
  (hx : ∀ m q, ν (floorMap (ring m q)) = G false a m q)

include h hν hx

/-- The roof meets the other annuli as it should. -/
theorem roof_eq_iff {o e : Bool} (ho : (o, e) ≠ (false, a)) {m m' : Fin 4}
    {q q' : stdSimplex ℝ (Fin 3)} :
    ν (roofMap (ring m q)) = G o e m' q' ↔ wedgeFace false a m q = wedgeFace o e m' q' := by
  have key : ringHeight m q = 0 ∨ ringHeight m q = 1 →
      (ν (roofMap (ring m q)) = G o e m' q' ↔ wedgeFace false a m q = wedgeFace o e m' q') := by
    intro hq
    rw [← h.border m q o e m' q' ho hq, ← hx, ← roofMap_eq_floorMap_iff.2 ⟨rfl, hq⟩]
  constructor
  · intro e'
    obtain ⟨m₁, q₁, h₁⟩ := (h.cover _).2 ⟨o, e, m', q', ho, rfl⟩
    exact (key (roofMap_eq_floorMap_iff.1 (hν (e'.trans (h₁.symm.trans (hx m₁ q₁).symm)))).2).1 e'
  · intro e'
    refine (key ?_).2 e'
    obtain ⟨-, h₁, h₂⟩ := wedgeFace_eq_iff.1 e'
    by_contra! hq
    exact ho (Prod.ext (h₂.resolve_right hq.1).symm (h₁.resolve_right hq.2).symm)

/-- **How the annuli meet**, one of them pushed to the roof. -/
theorem seriesFace_eq_iff (o e : Bool) (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) (o' e' : Bool)
    (m' : Fin 4) (q' : stdSimplex ℝ (Fin 3)) :
    seriesFace a G ν o e m q = seriesFace a G ν o' e' m' q' ↔ ring m q = ring m' q' ∧
      (e = e' ∨ ringHeight m q = 1) ∧ (o = o' ∨ ringHeight m q = 0) := by
  rw [← wedgeFace_eq_iff]
  unfold seriesFace
  by_cases ho : (o, e) = (false, a) <;> by_cases ho' : (o', e') = (false, a)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho'
    rw [if_pos rfl, if_pos rfl, wedgeFace_eq_iff]
    exact (hν.eq_iff.trans roofMap_injective.eq_iff).trans
      ⟨fun h => ⟨h, .inl rfl, .inl rfl⟩, fun h => h.1⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho
    rw [if_pos rfl, if_neg ho']
    exact h.roof_eq_iff hν hx ho'
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho'
    rw [if_pos rfl, if_neg ho, eq_comm, eq_comm (a := wedgeFace o e m q)]
    exact h.roof_eq_iff hν hx ho
  · rw [if_neg ho, if_neg ho']
    exact h.meets o e m o' e' m' ho ho' q q'

omit hν in
/-- The annuli cover the boundary of the solid torus. -/
theorem exists_seriesFace_eq_iff (w : W) :
    (∃ o e m q, seriesFace a G ν o e m q = w) ↔ ∃ z, ν (wedgeBoundary z) = w := by
  have hb : (∃ z, ν (wedgeBoundary z) = w) ↔ ∃ p, (∃ z, wedgeBoundary z = p) ∧ ν p = w := by simp
  simp only [hb, exists_wedgeBoundary_eq_iff]
  constructor
  · rintro ⟨o, e, m, q, rfl⟩
    unfold seriesFace
    split_ifs with ho
    · exact ⟨_, .inr ⟨_, rfl⟩, rfl⟩
    · obtain ⟨m', q', h'⟩ := (h.cover _).2 ⟨o, e, m, q, ho, rfl⟩
      exact ⟨_, .inl ⟨_, rfl⟩, (hx m' q').trans h'⟩
  · rintro ⟨-, ⟨z, rfl⟩ | ⟨z, rfl⟩, rfl⟩
    · obtain ⟨m, q, rfl⟩ := exists_ring_eq z
      obtain ⟨o, e, m', q', ho, h'⟩ := (h.cover _).1 ⟨m, q, rfl⟩
      exact ⟨o, e, m', q', by rw [seriesFace, if_neg ho, h', hx]⟩
    · obtain ⟨m, q, rfl⟩ := exists_ring_eq z
      exact ⟨false, a, m, q, by rw [seriesFace, if_pos rfl]; rfl⟩

/-- A meridian of the annuli misses one of the solid torus. -/
theorem seriesFace_ne (o e : Bool) (m : Fin 4) (q : stdSimplex ℝ (Fin 3)) (p : frontier wedge)
    (hq : (ring m q).1 = 1) : seriesFace a G ν o e m q ≠ ν (wedgeBoundary (p, -1)) := by
  unfold seriesFace
  split_ifs with ho
  · intro e'
    have h₁ : (ring m q).1 = -1 := congrArg (fun p : wedge × Circle => p.2) (hν e')
    have h₂ := congrArg (fun z : Circle => (z : ℂ)) (hq.symm.trans h₁)
    norm_num at h₂
  · intro e'
    obtain ⟨m', q', h'⟩ := (h.cover _).2 ⟨o, e, m, q, ho, rfl⟩
    have h₁ : floorMap (ring m' q') = wedgeBoundary (p, -1) := hν ((hx m' q').trans (h'.trans e'))
    exact h.apart o e m q m' q' ho hq (congrArg (fun p : wedge × Circle => p.2) h₁) h'.symm

end IsSeries

end FurtherTheorems.GraphHQFT

end
