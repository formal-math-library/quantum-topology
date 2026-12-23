/-
The writhe and the link of framed links over plane surfaces depend on the framed points only.
-/
import Canon.Lemmas.Homfly.Writhe.EquivalentLink
import Canon.Lemmas.Homfly.SkeinPush
import Canon.Lemmas.Knot.Isotopy

/-!
# The writhe and the link of a framed link in a thickened surface

A framed link without ends in a thickened surface is a family of framed closed curves. Two such
with the same framed points differ by a renumbering and reparametrisations of degree one and by
positive changes of the fields, so they have the same writhe and equivalent links; isotopic ones
have the same writhe and equivalent links as well.

## Main definitions

* `Homfly.FramedCurves.writhe L`: the writhe of the closed curves of `L`.

## Main results

* `Homfly.IsSurfaceTangle.isFramed`: the closed curves are framed in the sense of the writhe.
* `Homfly.IsSurfaceTangle.exists_match`: the comparison of links with the same framed points.
* `Homfly.writhe_eq_of_isotopic`, `Homfly.equivalent_link_of_isotopic`: invariance.
-/

noncomputable section

namespace Homfly

open Set Function
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {F F' : Set ℂ} {L L' : FramedCurves}

/-- The writhe of the closed curves of a system of framed curves. -/
def FramedCurves.writhe (L : FramedCurves) : ℤ :=
  Writhe.writhe (fun j => (L.2.2.2 j).1) fun j => (L.2.2.2 j).2

/-- The closed curves of a framed link in a thickened surface are disjoint embedded framed closed
curves. -/
theorem IsSurfaceTangle.isFramed (hL : IsSurfaceTangle F ∅ ∅ L) :
    Writhe.IsFramed (fun j => (L.2.2.2 j).1) fun j => (L.2.2.2 j).2 := by
  obtain ⟨-, hc, -, hinj, -⟩ := hL
  refine ⟨fun j => (hc j).1, fun j => (hc j).2.1, fun j => (hc j).2.2.1, fun j => (hc j).2.2.2.1,
    fun i j s t e => ?_, fun j t => (LinearIndependent.pair_iff'
      ((hc j).2.2.2.2 t).1).2 fun a h => ((hc j).2.2.2.2 t).2 a h.symm⟩
  have e' : ∀ k r, (L.2.2.2 k).1 (Int.fract r) = (L.2.2.2 k).1 r := fun k r => by
    rw [Int.fract]
    simpa using (hc k).2.2.1.sub_int_mul_eq (x := r) ⌊r⌋
  obtain ⟨hij, hst⟩ := hinj i j _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ((e' i s).trans (e.trans (e' j t).symm))
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 hst
  exact ⟨hij, m, hm⟩

/-- The framed points of a framed link in a thickened surface are those of its closed curves. -/
theorem IsSurfaceTangle.mem_points_iff (hL : IsSurfaceTangle F ∅ ∅ L) {q : R3 × R3 × R3} :
    q ∈ L.points ↔ ∃ j t, ∃ a e b : ℝ, 0 < a ∧ 0 < e ∧ q = ((L.2.2.2 j).1 t,
      a • deriv (L.2.2.2 j).1 t, e • (L.2.2.2 j).2 t + b • deriv (L.2.2.2 j).1 t) := by
  have : IsEmpty (Fin L.1) := by
    rw [IsEmbeddingFamily.arcs_eq_zero hL]
    infer_instance
  simp [FramedCurves.points, framedPointsOn]

/-- The link of the closed curves of a framed link in a thickened surface, with curves of period
`2π`. -/
def IsSurfaceTangle.link (hL : IsSurfaceTangle F ∅ ∅ L) :
    Knot.Link (𝓡 3) R3 L.2.1 :=
  hL.isFramed.link

/-- The components of the link of a framed link. -/
@[simp]
theorem IsSurfaceTangle.link_apply (hL : IsSurfaceTangle F ∅ ∅ L) (j : Fin L.2.1) (s : ℝ) :
    hL.link j s = (L.2.2.2 j).1 (s / (2 * Real.pi)) :=
  rfl

/-- Framed links with the same framed points differ by a renumbering, reparametrisations of
degree one and positive changes of the fields. -/
theorem IsSurfaceTangle.exists_match (hL : IsSurfaceTangle F ∅ ∅ L)
    (hL' : IsSurfaceTangle F' ∅ ∅ L') (h : L.points = L'.points) :
    ∃ (σ : Fin L.2.1 ≃ Fin L'.2.1) (θ : Fin L.2.1 → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (θ i)) ∧
      (∀ i t, 0 < deriv (θ i) t) ∧ (∀ i t, θ i (t + 1) = θ i t + 1) ∧
      (∀ i t, (L.2.2.2 i).1 t = (L'.2.2.2 (σ i)).1 (θ i t)) ∧
      ∀ i t, ∃ e b : ℝ, 0 < e ∧ (L.2.2.2 i).2 t =
        e • (L'.2.2.2 (σ i)).2 (θ i t) + b • deriv (L'.2.2.2 (σ i)).1 (θ i t) := by
  have f := hL.isFramed
  have f' := hL'.isFramed
  have hpt : ∀ i t, ∃ j s, ∃ a e b : ℝ, 0 < a ∧ 0 < e ∧
      (L.2.2.2 i).1 t = (L'.2.2.2 j).1 s ∧
      deriv (L.2.2.2 i).1 t = a • deriv (L'.2.2.2 j).1 s ∧
      (L.2.2.2 i).2 t = e • (L'.2.2.2 j).2 s + b • deriv (L'.2.2.2 j).1 s := fun i t => by
    have hq : ((L.2.2.2 i).1 t, deriv (L.2.2.2 i).1 t, (L.2.2.2 i).2 t) ∈ L'.points :=
      h ▸ hL.mem_points_iff.2 ⟨i, t, 1, 1, 0, one_pos, one_pos, by simp⟩
    obtain ⟨j, s, a, e, b, ha, he, hq⟩ := hL'.mem_points_iff.1 hq
    simp only [Prod.mk.injEq] at hq
    exact ⟨j, s, a, e, b, ha, he, hq.1, hq.2.1, hq.2.2⟩
  obtain ⟨σ, θ, hθ, hpos, h1, hlift⟩ := f.exists_reparam f' (fun i t => by
    obtain ⟨j, s, a, e, b, ha, -, hc, hd, -⟩ := hpt i t
    exact ⟨j, s, hc, a, ha, hd⟩) fun j s => by
      have hq : ((L'.2.2.2 j).1 s, deriv (L'.2.2.2 j).1 s, (L'.2.2.2 j).2 s) ∈ L.points :=
        h.symm ▸ hL'.mem_points_iff.2 ⟨j, s, 1, 1, 0, one_pos, one_pos, by simp⟩
      obtain ⟨i, t, _, _, _, -, -, hq'⟩ := hL.mem_points_iff.1 hq
      exact ⟨i, t, congrArg Prod.fst hq'⟩
  refine ⟨σ, θ, hθ, hpos, h1, hlift, fun i t => ?_⟩
  obtain ⟨j, s, -, e, b, -, he, hc, -, hν⟩ := hpt i t
  obtain ⟨hj, hd, hν', -⟩ := f'.eq_of_eq (hc.symm.trans (hlift i t))
  subst hj
  rw [hd, hν'] at hν
  exact ⟨e, b, he, hν⟩

/-- Framed links with the same framed points have the same number of components. -/
theorem IsSurfaceTangle.card_eq (hL : IsSurfaceTangle F ∅ ∅ L)
    (hL' : IsSurfaceTangle F' ∅ ∅ L') (h : L.points = L'.points) : L.2.1 = L'.2.1 := by
  obtain ⟨σ, -⟩ := hL.exists_match hL' h
  simpa using Fintype.card_congr σ

/-- The writhe depends on the framed points only. -/
theorem IsSurfaceTangle.writhe_eq (hL : IsSurfaceTangle F ∅ ∅ L)
    (hL' : IsSurfaceTangle F' ∅ ∅ L') (h : L.points = L'.points) : L.writhe = L'.writhe := by
  obtain ⟨σ, θ, hθ, hpos, hθ1, hc, hv⟩ := hL.exists_match hL' h
  have f := hL.isFramed
  have f' := hL'.isFramed
  have hcf : (fun i t => (L'.2.2.2 (σ i)).1 (θ i t)) = fun i => (L.2.2.2 i).1 := by
    funext i t; exact (hc i t).symm
  refine Eq.trans ?_ (Writhe.writhe_comp f' σ hθ hθ1)
  rw [hcf]
  have hd : ∀ i t, deriv (L.2.2.2 i).1 t = deriv (θ i) t • deriv (L'.2.2.2 (σ i)).1 (θ i t) :=
    fun i t => f'.deriv_lift (hθ i) (hc i) t
  have hi : ∀ i t (e b : ℝ), 0 < e → LinearIndependent ℝ
      ![deriv (L.2.2.2 i).1 t,
        e • (L'.2.2.2 (σ i)).2 (θ i t) + b • deriv (L'.2.2.2 (σ i)).1 (θ i t)] := by
    intro i t e b he
    rw [hd, LinearIndependent.pair_iff]
    intro x y hxy
    have := LinearIndependent.pair_iff.1 (f'.indep (σ i) (θ i t))
      (x * deriv (θ i) t + y * b) (y * e) (by rw [← hxy]; module)
    have hy : y = 0 := (mul_eq_zero.1 this.2).resolve_right he.ne'
    exact ⟨(mul_eq_zero.1 (by simpa [hy] using this.1)).resolve_right (hpos i t).ne', hy⟩
  refine Writhe.writhe_eq_of_segment f ⟨f.contDiff, fun i => (f'.contDiff_field _).comp (hθ i),
    f.periodic, fun i t => by simp [hθ1, f'.periodic_field (σ i) _], f.inj,
    fun i t => by simpa using hi i t 1 0 one_pos⟩ fun s hs i t => ?_
  obtain ⟨e, b, he, hve⟩ := hv i t
  have hcoef : 0 < (1 - s) * e + s := by
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]; simpa using he
    · nlinarith [hs.2, mul_nonneg (sub_nonneg.2 hs.2) he.le]
  show LinearIndependent ℝ ![deriv (L.2.2.2 i).1 t,
    (1 - s) • (L.2.2.2 i).2 t + s • (L'.2.2.2 (σ i)).2 (θ i t)]
  rw [show (1 - s) • (L.2.2.2 i).2 t + s • (L'.2.2.2 (σ i)).2 (θ i t) =
      ((1 - s) * e + s) • (L'.2.2.2 (σ i)).2 (θ i t) +
        ((1 - s) * b) • deriv (L'.2.2.2 (σ i)).1 (θ i t) by rw [hve]; module]
  exact hi i t _ _ hcoef

/-- The link depends, up to equivalence, on the framed points only. -/
theorem IsSurfaceTangle.equivalent_link (hL : IsSurfaceTangle F ∅ ∅ L)
    (hL' : IsSurfaceTangle F' ∅ ∅ L') (h : L.points = L'.points) (hn : L.2.1 = L'.2.1) :
    (hn ▸ hL.link).Equivalent hL'.link := by
  obtain ⟨σ, θ, hθ, hpos, hθ1, hc, -⟩ := hL.exists_match hL' h
  obtain ⟨hn', he⟩ := hL.isFramed.exists_equivalent_link hL'.isFramed
    (fun i t => ⟨σ i, θ i t, hc i t, deriv (θ i) t, hpos i t,
      hL'.isFramed.deriv_lift (hθ i) (hc i) t⟩)
    fun j s => by
      obtain ⟨t, ht⟩ := Writhe.surjective_of_period (hθ (σ.symm j)).continuous
        (hθ1 (σ.symm j)) s
      exact ⟨σ.symm j, t, by rw [hc, ht, σ.apply_symm_apply]⟩
  exact he

/-- Isotopic framed links have the same writhe. -/
theorem writhe_eq_of_isotopic {T T' : {L // IsSurfaceTangle F ∅ ∅ L}}
    (h : FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅) T T') : T.1.writhe = T'.1.writhe := by
  obtain ⟨m, n, a, af, c, cf, -, hc, hadm, h0, h1⟩ := h
  have e0 := (hadm 0 ⟨le_rfl, zero_le_one⟩).writhe_eq T.2 h0
  have e1 := (hadm 1 ⟨zero_le_one, le_rfl⟩).writhe_eq T'.2 h1
  rw [← e0, ← e1]
  exact Writhe.writhe_eq_of_family (fun i => (hc i).1) (fun i => (hc i).2)
    fun u hu => (hadm u hu).isFramed

/-- Isotopic framed links have the same number of components and equivalent links. -/
theorem equivalent_link_of_isotopic {T T' : {L // IsSurfaceTangle F ∅ ∅ L}}
    (h : FramedCurves.Isotopic (IsSurfaceTangle F ∅ ∅) T T') :
    ∃ hn : T.1.2.1 = T'.1.2.1, (hn ▸ T.2.link).Equivalent T'.2.link := by
  obtain ⟨⟨mT, nT, aT, cT⟩, hT⟩ := T
  obtain ⟨⟨mT', nT', aT', cT'⟩, hT'⟩ := T'
  obtain ⟨m, n, a, af, c, cf, -, hc, hadm, h0, h1⟩ := h
  have hu : ∀ u : ℝ, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  obtain rfl : n = nT := (hadm 0 ⟨le_rfl, zero_le_one⟩).card_eq hT h0
  obtain rfl : n = nT' := (hadm 1 ⟨zero_le_one, le_rfl⟩).card_eq hT' h1
  refine ⟨rfl, ?_⟩
  have e0 := (hadm 0 ⟨le_rfl, zero_le_one⟩).equivalent_link hT h0 rfl
  have e1 := (hadm 1 ⟨zero_le_one, le_rfl⟩).equivalent_link hT' h1 rfl
  have hiso : (hadm 0 ⟨le_rfl, zero_le_one⟩).link.IsotopicB
      (hadm 1 ⟨zero_le_one, le_rfl⟩).link := by
    refine ⟨fun u => (hadm _ (hu u)).link, fun i => ?_, ?_, ?_⟩
    · have : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
          c (Real.smoothTransition p.1) i (p.2 / (2 * Real.pi)) :=
        (hc i).1.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
          (contDiff_snd.div_const _))
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact this.contMDiff
    · exact Knot.Link.ext fun i t => by simp [Real.smoothTransition.zero]
    · exact Knot.Link.ext fun i t => by simp [Real.smoothTransition.one]
  exact (e0.symm.trans hiso.equivalent).trans e1

end Homfly
