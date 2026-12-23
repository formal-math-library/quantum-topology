/-
The diagrams of a winding and their generators.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Diagram

/-!
# The diagrams of a winding

A small translate gives pointed diagrams with the lower circles and the circles of a winding, at
any point off them, once the circles of the winding do not disconnect the surface.  Their
generators are indexed by a bijection to the lower circles and a crossing on each circle, and so
do not depend on the translate; the cores themselves are small.

## Main definitions

* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.diagram`: the diagram at a point.
* `FloerTheory.TorsionNonvanishing.WindFrame.IsSmallTranslate.generatorEquiv`: its generators.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.isSmallTranslate_zero`: the cores are small.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3 SymmetricProductSpace

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery

namespace WindFrame

section Zero

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {d k : ℕ} (F : WindFrame X d k)

/-- The translate by zero is at the angle zero in each dual band. -/
theorem translateRadius_zero (i : Fin k) {t : ℝ} (ht : |t| < 1) :
    F.translateRadius 0 i t = 0 := by
  have hc : F.dual i (0, t) ∈ range (graphCircle (F.band (F.idx i)) 0) :=
    ⟨Circle.exp t, (F.isRadius i).apply_exp t ht⟩
  obtain ⟨hlt, u, hu⟩ := Classical.epsilon_spec (p := fun θ => |θ| < F.gap ∧
    F.dual i (θ, t) ∈ range (graphCircle (F.band (F.idx i)) ((0 : Fin d → ℝ → ℝ) (F.idx i))))
    ⟨0, by simpa using F.gap_pos, hc⟩
  obtain ⟨θ, hθ, rfl⟩ := (F.isRadius i).eq_exp u (F.translateRadius 0 i t, t) ht hu
  have e : F.dual i (F.translateRadius 0 i t, t) = F.dual i (0, θ) :=
    hu.symm.trans ((F.isRadius i).apply_exp θ hθ)
  have hsmall : |F.translateRadius 0 i t - 0| < 2 * π := by
    rw [sub_zero]
    exact (show |F.translateRadius 0 i t| < F.gap from hlt).trans
      (by linarith [F.gap_lt, Real.pi_pos])
  exact congrArg Prod.fst ((F.isBand_dual i).eq_of_abs_lt (p := (F.translateRadius 0 i t, t))
    (q := (0, θ)) ht hθ e hsmall)

/-- **The cores are small translates.** -/
theorem isSmallTranslate_zero (n : ℤ) : F.IsSmallTranslate n 0 where
  contDiff _ := contDiff_const
  periodic _ _ := rfl
  abs_lt _ _ := by simp
  abs_turns _ _ := by simp [turns_half]
  radius_mem i t ht := by
    rw [F.translateRadius_zero i (ht.trans (by norm_num))]
    exact ⟨by simpa using F.gap_pos,
      Circle.exp t, (F.isRadius i).apply_exp t (ht.trans (by norm_num))⟩
  contDiffOn_radius i := (contDiffOn_const (c := (0 : ℝ))).congr fun t ht =>
    F.translateRadius_zero i (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  eq_radius i p hp := by
    rintro ⟨u, hu⟩
    have hp1 : |p.2| < 1 := hp.trans (by norm_num)
    obtain ⟨θ, hθ, rfl⟩ := (F.isRadius i).eq_exp u p hp1 hu
    obtain ⟨-, m, hm⟩ := (F.isBand_dual i).injective p (0, θ) hp1 hθ
      (hu.symm.trans ((F.isRadius i).apply_exp θ hθ))
    exact ⟨m, by rw [F.translateRadius_zero i hp1]; simpa using hm⟩
  deriv_pos i P t ht hout := by
    have ht1 : |t| < 1 :=
      (Piece.abs_lt_of_mem_Icc (Ioo_subset_Icc_self ht)).trans (by norm_num)
    have hn : (n : ℝ) ≠ 0 := fun hn => by
      have h0 := hout 0
      rw [windAngle, F.translateRadius_zero i ht1, turnShift, turns_eq_mul, hn] at h0
      simp only [zero_mul, mul_zero, add_zero, Int.cast_zero, sub_zero, abs_zero] at h0
      linarith [F.gap_pos]
    have e : F.windAngle n 0 i =ᶠ[𝓝 t] fun u => 2 * π * n * turns 1 u := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds ht1] with u hu
      rw [windAngle, F.translateRadius_zero i hu, turnShift, turns_eq_mul]
      ring
    rw [e.deriv_eq, deriv_const_mul_field]
    push_cast
    rw [show (P.sign : ℝ) * n * (2 * π * n * deriv (turns 1) t) =
      2 * π * n ^ 2 * (P.sign * deriv (turns 1) t) by ring]
    exact mul_pos (mul_pos Real.two_pi_pos (by positivity)) (Piece.sign_mul_deriv_turns_pos ht)

end Zero

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {n : ℤ} {h : Fin d → ℝ → ℝ}

namespace IsSmallTranslate

variable (hh : F.IsSmallTranslate n h)

/-- The diagram of a winding at a point off its circles. -/
def diagram (hd : 0 < d) (A : Finset (Fin k)) (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
    (p : X) (hp : p ∉ circleSet F.lower ∪ circleSet (F.family A n h)) : PointedDiagram where
  genus := d
  k := 1
  d := d
  d_add_one := rfl
  d_pos := hd
  Surface := X
  nonemptySurface := ⟨p⟩
  isOfType := F.isOfType
  lower := F.lower
  upper := F.family A n h
  w _ := p
  lower_isSmoothEmbedding := F.lower_isSmoothEmbedding
  upper_isSmoothEmbedding j :=
    F.isSmoothEmbedding_family A n (hh.contDiff j) (hh.periodic j) (hh.abs_lt j)
  lower_disjoint := F.lower_disjoint
  upper_disjoint := F.disjoint_family A n hh.abs_lt
  transverse := hh.crosses_lower_family A
  w_injective := injective_of_subsingleton _
  w_notMem _ := hp
  lower_component _ hq := ⟨0, F.lower_isPreconnected.subset_connectedComponentIn hq subset_rfl
    (fun hpl => hp (Or.inl hpl)), fun _ _ => Subsingleton.elim _ _⟩
  upper_component _ hq := ⟨0, hA.subset_connectedComponentIn hq subset_rfl
    (fun hpf => hp (Or.inr hpf)), fun _ _ => Subsingleton.elim _ _⟩

include hh in
/-- The tuple of the crossings of an index is on both tori. -/
theorem mk_crossingPoint_mem (A : Finset (Fin k)) (c : F.GeneratorIndex A n) :
    SymmetricProductSpace.mk (fun j => F.crossingPoint A n h j (c.1.2 j)) ∈
      torus (range ∘ F.lower) ∩ torus (range ∘ F.family A n h) :=
  ⟨⟨fun a => F.crossingPoint A n h (c.1.1.symm a) (c.1.2 (c.1.1.symm a)),
      fun a => by
        simpa using ((hh.bijOn_crossingPoint A _ _).mapsTo (c.2 (c.1.1.symm a))).2,
      (mk_eq_mk_iff _ _).2 ⟨c.1.1, funext fun j => by simp⟩⟩,
    _, fun j => ((hh.bijOn_crossingPoint A _ _).mapsTo (c.2 j)).1, rfl⟩

/-- The generator of an index. -/
def generatorPoint (A : Finset (Fin k)) (c : F.GeneratorIndex A n) :
    ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.family A n h)) :=
  ⟨_, hh.mk_crossingPoint_mem A c⟩

/-- Each generator has one index. -/
theorem bijective_generatorPoint (A : Finset (Fin k)) : Bijective (hh.generatorPoint A) := by
  constructor
  · rintro ⟨⟨e, c⟩, hc⟩ ⟨⟨e', c'⟩, hc'⟩ he
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 (congrArg Subtype.val he)
    simp only at hσ
    have hσj : ∀ j, σ j = j := fun j => by
      by_contra hne
      refine (disjoint_left.1 (F.disjoint_family A n hh.abs_lt hne)
        ((hh.bijOn_crossingPoint A (σ j) _).mapsTo (hc (σ j))).1) ?_
      have e₁ := congrFun hσ j
      rw [comp_apply] at e₁
      rw [← e₁]
      exact ((hh.bijOn_crossingPoint A j _).mapsTo (hc' j)).1
    have hpt : ∀ j, F.crossingPoint A n h j (c' j) = F.crossingPoint A n h j (c j) := fun j =>
      (congrFun hσ j).trans (by rw [comp_apply, hσj])
    have hee : e = e' := Equiv.ext fun j => by
      by_contra hne
      exact disjoint_left.1 (F.lower_disjoint hne)
        ((hh.bijOn_crossingPoint A j _).mapsTo (hc j)).2
        (hpt j ▸ ((hh.bijOn_crossingPoint A j _).mapsTo (hc' j)).2)
    subst hee
    refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
    exact (hh.bijOn_crossingPoint A j (e j)).injOn (hc j) (hc' j) (hpt j).symm
  · rintro ⟨_, ⟨q, hq, rfl⟩, p, hp, he⟩
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 he.symm
    have hex : ∀ j, ∃ c ∈ F.crossings A n j (σ j), F.crossingPoint A n h j c = p j := fun j =>
      (hh.bijOn_crossingPoint A j (σ j)).surjOn
        ⟨hp j, by rw [show p j = q (σ j) from congrFun hσ j]; exact hq (σ j)⟩
    choose c hc hcp using hex
    exact ⟨⟨(σ, c), hc⟩, Subtype.ext ((congrArg _ (funext hcp)).trans he)⟩

/-- **The generators of a winding** are indexed by crossings, whatever the translate. -/
def generatorEquiv (hd : 0 < d) (A : Finset (Fin k))
    (hA : IsPreconnected (circleSet (F.family A n h))ᶜ) (p : X)
    (hp : p ∉ circleSet F.lower ∪ circleSet (F.family A n h)) :
    F.GeneratorIndex A n ≃ (hh.diagram hd A hA p hp).Generator :=
  Equiv.ofBijective (hh.generatorPoint A) (hh.bijective_generatorPoint A)

/-- The points of the generator of an index. -/
theorem generatorEquiv_apply (hd : 0 < d) (A : Finset (Fin k))
    (hA : IsPreconnected (circleSet (F.family A n h))ᶜ) (p : X)
    (hp : p ∉ circleSet F.lower ∪ circleSet (F.family A n h)) (c : F.GeneratorIndex A n) :
    (hh.generatorEquiv hd A hA p hp c).1 =
      SymmetricProductSpace.mk fun j => F.crossingPoint A n h j (c.1.2 j) :=
  rfl

end IsSmallTranslate

end WindFrame

end FloerTheory.TorsionNonvanishing
