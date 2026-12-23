/-
Flat strips along curves of a surface.
-/
import Canon.Lemmas.Skein.MullerBasisProof.Class.Heights
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.Wall.IsotopicTrans

/-!
# Flat strips

Over a system of disjoint embedded curves of a surface stand vertical strips at the height zero.
They have the properties of the bands of a tangle, whose arcs may end at the ends of the curves
only.  Hence two systems of curves with the same points differ by the order of the curves and by
smooth changes of their parameters.

## Main definitions and results

* `Published2.Links.StatedTangle.curvePoints`: the points of a system of curves.
* `Published2.Links.StatedTangle.isTangleParam_flatStrip`: flat strips along the curves.
* `Published2.Links.StatedTangle.exists_reparam_of_curvePoints_eq`: the changes of parameters.
-/

noncomputable section

open Set Skein
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {n m n' m' : ℕ}

/-- The points of a system of closed curves and arcs. -/
def curvePoints {M : Type*} (x : Fin n → ℝ → M) (y : Fin m → ℝ → M) : Set M :=
  (⋃ i, range (x i)) ∪ ⋃ j, y j '' Icc 0 1

/-- The strip of height two which stands vertically over a curve, all at one height. -/
def flatStrip {F : Type*} (γ : ℝ → F) : ℝ × ℝ → F × ℝ := verticalBand γ (fun _ => 0) 1

theorem flatStrip_apply {F : Type*} (γ : ℝ → F) (p : ℝ × ℝ) : flatStrip γ p = (γ p.1, p.2) :=
  Prod.ext rfl (by simp [flatStrip, verticalBand])

/-- The points of the flat strips along a system of curves. -/
theorem bandSystemSet_flatStrip {F : Type*} (x : Fin n → ℝ → F) (y : Fin m → ℝ → F) :
    bandSystemSet (fun i => flatStrip (x i)) (fun j => flatStrip (y j)) =
      curvePoints x y ×ˢ Icc (-1) 1 := by
  ext ⟨p, s⟩
  constructor
  · rintro (⟨i, t, s', hs, e⟩ | h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((flatStrip_apply (x i) _).symm.trans e)
      exact ⟨.inl (mem_iUnion.2 ⟨i, t, rfl⟩), abs_le.1 hs⟩
    · obtain ⟨j, q, hq, e⟩ := mem_iUnion.1 h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((flatStrip_apply (y j) _).symm.trans e)
      exact ⟨.inr (mem_iUnion.2 ⟨j, q.1, hq.1, rfl⟩), hq.2⟩
  · rintro ⟨h | h, hs⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      exact .inl ⟨i, t, s, abs_le.2 hs, flatStrip_apply _ _⟩
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 h
      exact .inr (mem_iUnion.2 ⟨j, (t, s), ⟨ht, hs⟩, flatStrip_apply _ _⟩)

variable {F : Type*} [TopologicalSpace F]

/-- A finite set of points has no components with two points. -/
theorem eq_of_connectedComponentIn_eq [T1Space F] {X : Set F} (hX : X.Finite) {p q : F}
    (hp : p ∈ X) (hq : q ∈ X) (h : connectedComponentIn X p = connectedComponentIn X q) :
    p = q := by
  by_contra hne
  exact isPreconnected_connectedComponentIn.infinite_of_nontrivial
    ⟨p, mem_connectedComponentIn hp, q, h ▸ mem_connectedComponentIn hq, hne⟩
    (hX.subset (connectedComponentIn_subset _ _))

variable [ChartedSpace (EuclideanHalfSpace 2) F] {x : Fin n → ℝ → F} {y : Fin m → ℝ → F}
  {x' : Fin n' → ℝ → F} {y' : Fin m' → ℝ → F}

/-- The boundary points of a system of curves are the ends of its arcs. -/
theorem curvePoints_inter_boundary (h : IsLoopArcSystem x y) :
    curvePoints x y ∩ (𝓡∂ 2).boundary F = ⋃ j, {y j 0, y j 1} := by
  ext p
  constructor
  · rintro ⟨hp | hp, hb⟩
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      exact (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (h.isCurveSystem.isInteriorPoint i t) hb).elim
    · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
      rcases (h.mem_boundary_iff j t ht).1 hb with rfl | rfl
      exacts [mem_iUnion.2 ⟨j, .inl rfl⟩, mem_iUnion.2 ⟨j, .inr rfl⟩]
  · have key (j) (t : ℝ) (ht : t = 0 ∨ t = 1) : y j t ∈ curvePoints x y ∩ (𝓡∂ 2).boundary F := by
      have hI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
      exact ⟨.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hI⟩), (h.mem_boundary_iff j t hI).2 ht⟩
    intro hp
    obtain ⟨j, rfl | rfl⟩ := mem_iUnion.1 hp
    exacts [key j 0 (.inl rfl), key j 1 (.inr rfl)]

/-- **The flat strips along a system of curves** are bands of a tangle whose arcs end at the
boundary points of the curves. -/
theorem isTangleParam_flatStrip [T1Space F] (h : IsLoopArcSystem x y) :
    IsTangleParam (𝓡∂ 2) (curvePoints x y ∩ (𝓡∂ 2).boundary F) (fun i => flatStrip (x i))
      fun j => flatStrip (y j) := by
  have hI {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) : t ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl <;> simp
  have hend {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) (j : Fin m) :
      y j t ∈ curvePoints x y ∩ (𝓡∂ 2).boundary F :=
    ⟨.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ (hI ht)⟩), (h.mem_boundary_iff j t (hI ht)).2 ht⟩
  have hfin : (curvePoints x y ∩ (𝓡∂ 2).boundary F).Finite :=
    curvePoints_inter_boundary h ▸ finite_iUnion fun j => toFinite _
  have hx := h.isCurveSystem
  refine isTangleParam_verticalArcs (η := fun _ _ => 0) (r := fun _ => 1)
    (isBandFamily_verticalBand (fun _ => one_pos) hx.contMDiff (fun _ => contDiff_const) hx.periodic
      (fun _ _ => rfl) hx.mfderiv_ne_zero (fun i j s t e => .inl (hx.eq_imp i j s t e))
      hx.isInteriorPoint) ?_ h.contMDiffOn h.mfderivWithin_ne_zero (fun _ => contDiffOn_const)
    (fun _ => one_pos) (fun i j s hs t ht e => .inl (h.eq_imp i j s hs t ht e)) h.mem_boundary_iff
    (fun j => ⟨hend (.inl rfl) j, hend (.inr rfl) j⟩) fun i j s hs t ht e => .inl
      (h.eq_imp i j s (hI hs) t (hI ht)
        (eq_of_connectedComponentIn_eq hfin (hend hs i) (hend ht j) e))
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨i, s, t, -, rfl⟩ hy
  obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 hy
  exact h.ne_curve j i s p.1 hp.1 (congrArg Prod.fst e)

/-- **Systems of curves with the same points** differ by the order of the curves and by changes of
parameters.  These are changes of parameters of strips which do not change the height. -/
theorem exists_reparam_of_curvePoints_eq [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
    (h : IsLoopArcSystem x y) (h' : IsLoopArcSystem x' y')
    (he : curvePoints x y = curvePoints x' y') :
    ∃ (π : Fin n → Fin n') (ρ : Fin m → Fin m') (Φ : Fin n → ℝ × ℝ → ℝ × ℝ)
      (Ψ : Fin m → ℝ × ℝ → ℝ × ℝ), Function.Bijective π ∧ Function.Bijective ρ ∧
      (∀ i, IsAnnulusReparam (Φ i)) ∧ (∀ j, IsRectReparam (Ψ j)) ∧
      (∀ i s t, |t| ≤ 1 → x' (π i) (Φ i (s, t)).1 = x i s ∧ (Φ i (s, t)).2 = t) ∧
      ∀ j, ∀ p ∈ bandRect, y' (ρ j) (Ψ j p).1 = y j p.1 ∧ (Ψ j p).2 = p.2 := by
  obtain ⟨π, ρ, Φ, Ψ, hπ, hρ, hΦ, hΨ, hc, ha⟩ := (isTangleParam_flatStrip h).exists_reparam
    (he ▸ isTangleParam_flatStrip h') (by rw [bandSystemSet_flatStrip, bandSystemSet_flatStrip, he])
  simp only [flatStrip_apply, Prod.mk.injEq] at hc ha
  exact ⟨π, ρ, Φ, Ψ, hπ, hρ, hΦ, hΨ, hc, ha⟩

end Published2.Links.StatedTangle
