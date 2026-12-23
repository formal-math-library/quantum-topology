/-
The cup product of a four-manifold with two-handles in terms of primitives below the handles.
-/
import Canon.Lemmas.FloerTheory.CobordismDegree.Handles.Box
import Canon.Lemmas.NegativeDefiniteFilling.CupSquare

/-!
# The cup product of a four-manifold with two-handles

Two classes relative to the boundary with primitives `K` and `L` below the handles have the product
`-∑ j, K (rim j) * L (core j)`, where `rim j` and `core j` are the two loops of the torus in the
attaching part of the handle `j`.

## Main results

* `FloerTheory.CobordismDegree.IsTwoHandles.linearCombination_cochainCup`.
-/

open Set Metric Filter Topology Module AlgebraicTopology CategoryTheory Simplicial Opposite
open SingularSimplex
open SingularCochain (clampI clampI_coe clampI_zero clampI_one)
open FloerTheory.NegativeDefinite.TraceSquare
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.CobordismDegree

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]

/-- A closed one-cochain of a closed disc has value zero on the circle. -/
theorem apply_circle_eq_zero {f : singularCochain ↥(closedBall (0 : Plane) 1) A 1}
    (hf : singularCoboundary R ↥(closedBall (0 : Plane) 1) A 1 f = 0)
    (L : C(ℝ, ↥(closedBall (0 : Plane) 1))) (hL : L 0 = L 1) : f (seg L 0 1) = 0 := by
  have hφ : f ∈ SingularCochain.oneCocycles ↥(closedBall (0 : Plane) 1) A := by
    have h1 := mem_oneCocycles_comap (R := R) (ContinuousMap.id ↥(closedBall (0 : Plane) 1))
      (Z := univ) (φ := f) (fun _ => mem_univ _) fun σ _ => congrFun hf σ
    rwa [singularCochainMap_id, LinearMap.id_apply] at h1
  let γ : C(unitInterval, ↥(closedBall (0 : Plane) 1)) :=
    L.comp ⟨Subtype.val, continuous_subtype_val⟩
  have e : seg L 0 1 = seg (((ContinuousMap.id _).comp γ).comp clampI) 0 1 :=
    seg_congr fun s hs => by
      simp only [ContinuousMap.comp_apply, smul_eq_mul, mul_zero, mul_one, zero_add]
      rw [show clampI s = ⟨s, hs⟩ from clampI_coe ⟨s, hs⟩]
      rfl
  rw [e]
  exact map_seg_eq_zero_of_convex hφ (convex_closedBall (0 : Plane) 1) (ContinuousMap.id _) γ hL

/-- **The handle is acyclic.**  A two-cocycle which vanishes at some point of a handle is a
coboundary on the handle. -/
theorem exists_primitive_fullHandle {Y : Type} [TopologicalSpace Y] (e : C(↥fullHandle, Y))
    {x : singularCochain Y A 2} (hx : singularCoboundary R Y A 2 x = 0) (q₀ : ↥fullHandle)
    (hx0 : IsVanishingOn x {e q₀}) :
    ∃ θ : singularCochain ↥fullHandle A 1,
      singularCoboundary R ↥fullHandle A 1 θ = singularCochainMap R A 2 e x := by
  have hC : Convex ℝ fullHandle := (convex_closedBall _ _).prod (convex_closedBall _ _)
  have : Subsingleton (relativeCohomology R ↥fullHandle A ({q₀} : Set ↥fullHandle) 2) := by
    refine relativeCohomology.subsingleton_of_homotopy R A 2
      ⟨fun p => ⟨(1 - (p.1 : ℝ)) • (p.2 : Plane × Plane) + (p.1 : ℝ) • (q₀ : Plane × Plane),
        hC p.2.2 q₀.2 (unitInterval.one_minus_nonneg _) p.1.2.1 (by ring)⟩,
        Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp
          continuous_fst)).smul (continuous_subtype_val.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul continuous_const)) _⟩
      (fun p => Subtype.ext (by simp)) (fun t p hp => ?_) fun p => Subtype.ext (by simp)
    rw [mem_singleton_iff] at hp
    subst hp
    exact Subtype.ext (by simp [← add_smul])
  have hφ : singularCochainMap R A 2 e x ∈
      relativeCocycles R ↥fullHandle A ({q₀} : Set ↥fullHandle) 2 := by
    refine mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, ?_⟩
    · rw [singularCochainMap_apply]
      refine hx0 _ fun s => ?_
      show e (SingularSimplex.toMap σ s : ↥fullHandle) ∈ ({e q₀} : Set Y)
      rw [mem_singleton_iff.1 (hσ s)]
      rfl
    · rw [← singularCochainMap_singularCoboundary R A 2 e x, hx, map_zero]
  obtain ⟨θ, -, hθ⟩ := mem_relativeCoboundaries_succ_iff.1
    (mem_relativeCoboundaries_of_subsingleton hφ)
  exact ⟨θ, hθ⟩

/-- The disc `D² × v₀` of the handle. -/
def rimDisc : C(↥(closedBall (0 : Plane) 1), ↥fullHandle) :=
  ⟨fun u => ⟨((u : Plane), unitVector), u.2, circlePoint_mem_closedBall 0⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

/-- The disc `u₀ × D²` of the handle. -/
def coreDisc : C(↥(closedBall (0 : Plane) 1), ↥fullHandle) :=
  ⟨fun v => ⟨(unitVector, (v : Plane)), circlePoint_mem_closedBall 0, v.2⟩,
    (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

/-- The circle of the closed disc. -/
def discLoop : C(ℝ, ↥(closedBall (0 : Plane) 1)) :=
  ⟨fun t => ⟨circlePoint t, circlePoint_mem_closedBall t⟩,
    (continuous_subtype_val.comp continuous_circlePoint).subtype_mk _⟩

/-- The circle of the closed disc is a loop. -/
theorem discLoop_zero_eq_one : discLoop 0 = discLoop 1 := Subtype.ext (by
  simp [discLoop, show circlePoint 1 = circlePoint 0 by rw [← circlePoint_add_one 0, zero_add]])

namespace IsTwoHandles

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 4) X} {C : Set X}
  {h : Fin n → Plane × Plane → X}

/-- The loop `t ↦ (e t, v₀)` of a handle, in the set to which it is attached. -/
def rim (H : IsTwoHandles o C h) (j : Fin n) : C(ℝ, ↥C) :=
  ⟨fun t => ⟨h j (rimLoop t),
      (H.mem_iff j (rimLoop t).2).2 (norm_eq_of_mem_sphere (circlePoint t))⟩,
    ((H.handleMap j).continuous.comp rimLoop.continuous).subtype_mk _⟩

/-- The disc `u₀ × D²` of a handle, in the set to which it is attached. -/
def attachingDisc (H : IsTwoHandles o C h) (j : Fin n) : C(↥(closedBall (0 : Plane) 1), ↥C) :=
  ⟨fun v => ⟨h j (coreDisc v), (H.mem_iff j (coreDisc v).2).2 norm_unitVector⟩,
    ((H.handleMap j).continuous.comp coreDisc.continuous).subtype_mk _⟩

/-- The loop `t ↦ (u₀, e t)` of a handle, in the set to which it is attached. -/
def core (H : IsTwoHandles o C h) (j : Fin n) : C(ℝ, ↥C) :=
  (H.attachingDisc j).comp discLoop

variable [T2Space X] [CompactSpace X]

/-- The formula for a second factor which vanishes near the boundary. -/
private theorem linearCombination_cochainCup_aux (H : IsTwoHandles o C h)
    {z : singularChain X (2 + 2)} (hz : Manifold.IsFundamentalCycle o z) {O : Set X}
    (hO : IsOpen O) (hbO : (𝓡∂ 4).boundary X ⊆ O)
    {w : singularCochain X R 2} (hw : singularCoboundary R X R 2 w = 0)
    (hwb : IsVanishingOn w ((𝓡∂ 4).boundary X))
    {x : singularCochain X R 2} (hx : singularCoboundary R X R 2 x = 0) (hxO : IsVanishingOn x O)
    {K L : singularCochain ↥C R 1}
    (hK : singularCoboundary R ↥C R 1 K =
      singularCochainMap R R 2 ((ContinuousMap.id X).restrict C) w)
    (hL : singularCoboundary R ↥C R 1 L =
      singularCochainMap R R 2 ((ContinuousMap.id X).restrict C) x) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 w x) z =
      -∑ j, K (seg (H.rim j) 0 1) * L (seg (H.core j) 0 1) := by
  obtain ⟨η, hηK, hηZ⟩ := H.exists_extension hw hK
  set w₂ := w - singularCoboundary R X R 1 η with hw₂
  have hw₂d : singularCoboundary R X R 2 w₂ = 0 := by
    rw [hw₂, map_sub, hw, singularCoboundary_sq_apply, sub_zero]
  have hxb : x ∈ relativeCocycles R X R ((𝓡∂ 4).boundary X) 2 :=
    mem_relativeCocycles_iff.2 ⟨mem_relativeCochains_iff_isVanishingOn.2 (hxO.mono hbO), hx⟩
  have hqw : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 w x) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 w₂ x) z := by
    obtain ⟨θ, hθ, hθd⟩ := exists_coboundaryTo_eq_cochainCup_left (LinearMap.mul R R)
      (S := (∅ : Set X)) (T := (𝓡∂ 4).boundary X)
      (φ := singularCoboundary R X R 1 η) (ψ := x)
      (mem_relativeCoboundaries_succ_iff.2 ⟨η, mem_relativeCochains_iff_forall.2
        fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, rfl⟩) hxb
    have h0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2
        (singularCoboundary R X R 1 η) x) z = 0 := by
      rw [← hθd]
      change Finsupp.linearCombination ℤ (singularCoboundaryTo R X R (2 + 2) θ) z = 0
      rw [linearCombination_singularCoboundaryTo]
      exact linearCombination_eq_zero_of_mem_relativeCochains hθ.2 hz.2.1
    have e2 : cochainCup (LinearMap.mul R R) 2 2 w x =
        cochainCup (LinearMap.mul R R) 2 2 w₂ x +
          cochainCup (LinearMap.mul R R) 2 2 (singularCoboundary R X R 1 η) x := by
      rw [← LinearMap.add_apply, ← map_add, hw₂, sub_add_cancel]
    rw [e2, linearCombination_add_cochain, h0, add_zero]
  obtain ⟨r, hr, hrO⟩ := H.exists_radius hO hbO
  rw [hqw, H.linearCombination_cochainCup_handles hz hO hbO hr hrO hw₂d hηZ hx hxO,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let qO : ↥fullHandle := ⟨(0, unitVector),
    mem_closedBall_self zero_le_one, circlePoint_mem_closedBall 0⟩
  let qZ : ↥fullHandle := ⟨(unitVector, 0),
    circlePoint_mem_closedBall 0, mem_closedBall_self zero_le_one⟩
  have hqO : H.handleMap j qO ∈ O := hrO j _ qO.2 (by
    show r ≤ ‖unitVector‖
    rw [norm_unitVector]; exact hr.2.le)
  have hqZ : H.handleMap j qZ ∈ middlesCompl h :=
    H.mem_middlesCompl j qZ.2 (ne_zero_of_mem_unit_sphere (circlePoint 0))
  obtain ⟨θw, hθw⟩ := exists_primitive_fullHandle (H.handleMap j) hw₂d qZ
    (hηZ.mono (singleton_subset_iff.2 hqZ))
  obtain ⟨θx, hθx⟩ := exists_primitive_fullHandle (H.handleMap j) hx qO
    (hxO.mono (singleton_subset_iff.2 hqO))
  have vw : IsVanishingOn (singularCoboundary R ↥fullHandle R 1 θw) offDisc := fun σ hσ => by
    rw [hθw, singularCochainMap_apply]
    exact hηZ _ fun s => H.mem_middlesCompl j (toMap σ s).2 (hσ s)
  have vx : IsVanishingOn (singularCoboundary R ↥fullHandle R 1 θx) (outerPart r) := fun σ hσ => by
    rw [hθx, singularCochainMap_apply]
    exact hxO _ fun s => hrO j _ (toMap σ s).2 (hσ s)
  have push : ∀ (G : C(Plane, ↥fullHandle)) (P : Fin 3 → Plane) (y : singularCochain X R 2),
      y (affineSimplex ((H.handleMap j).comp G) P) =
        singularCochainMap R R 2 (H.handleMap j) y (affineSimplex G P) := fun G P y => by
    rw [singularCochainMap_apply]
    exact congrArg y (ext_toMap fun _ => rfl)
  rw [push (frontMap hr) _ w₂, push (backMap hr) _ x, push (backMap hr) _ x, ← hθw, ← hθx,
    singularCoboundary_frontMap hr vw, singularCoboundary_backMap hr vx]
  -- the rim
  have hP : θw (seg rimLoop 0 1) = -K (seg (H.rim j) 0 1) := by
    let f := singularCochainMap R R 1 rimDisc
      (θw + singularCochainMap R R 1 (H.handleMap j) η)
    have hf : singularCoboundary R ↥(closedBall (0 : Plane) 1) R 1 f = 0 := by
      rw [← singularCochainMap_singularCoboundary R R 1 rimDisc, map_add, hθw,
        ← singularCochainMap_singularCoboundary R R 1 (H.handleMap j), ← map_add, hw₂,
        sub_add_cancel]
      funext σ
      rw [singularCochainMap_apply, singularCochainMap_apply]
      exact hwb _ fun s => H.isBoundaryPoint j _ (rimDisc (toMap σ s)).2 norm_unitVector
    have h0 : f (seg discLoop 0 1) = 0 := apply_circle_eq_zero hf discLoop discLoop_zero_eq_one
    simp only [f, map_add, Pi.add_apply, singularCochainMap_apply, map_seg_apply] at h0
    have e2 : η (seg ((H.handleMap j).comp (rimDisc.comp discLoop)) 0 1) =
        K (seg (H.rim j) 0 1) := by
      rw [← hηK, singularCochainMap_apply, map_seg_apply]
      rfl
    rw [e2] at h0
    exact eq_neg_of_add_eq_zero_left h0
  -- the core
  have hE : θx (seg coreLoop 0 1) = L (seg (H.core j) 0 1) := by
    let f := singularCochainMap R R 1 coreDisc θx - singularCochainMap R R 1 (H.attachingDisc j) L
    have hf : singularCoboundary R ↥(closedBall (0 : Plane) 1) R 1 f = 0 := by
      rw [map_sub, ← singularCochainMap_singularCoboundary R R 1 coreDisc,
        ← singularCochainMap_singularCoboundary R R 1 (H.attachingDisc j), hθx, hL, sub_eq_zero]
      funext σ
      simp only [singularCochainMap_apply]
      exact congrArg x (ext_toMap fun s => rfl)
    have h0 : f (seg discLoop 0 1) = 0 := apply_circle_eq_zero hf discLoop discLoop_zero_eq_one
    simp only [f, Pi.sub_apply, singularCochainMap_apply, map_seg_apply, sub_eq_zero] at h0
    exact h0
  rw [hP, hE, neg_mul]

/-- **The cup product of a compact four-manifold with two-handles** attached to a set on which two
classes relative to the boundary have primitives: it is minus the sum over the handles of the
product of the value of the first primitive on the loop `t ↦ (e t, v₀)` and the value of the second
one on the loop `t ↦ (u₀, e t)`. -/
theorem linearCombination_cochainCup (H : IsTwoHandles o C h)
    {z : singularChain X (2 + 2)} (hz : Manifold.IsFundamentalCycle o z)
    (w x : relativeCocycles R X R ((𝓡∂ 4).boundary X) 2) {K L : singularCochain ↥C R 1}
    (hK : singularCoboundary R ↥C R 1 K =
      singularCochainMap R R 2 ((ContinuousMap.id X).restrict C) w.1)
    (hL : singularCoboundary R ↥C R 1 L =
      singularCochainMap R R 2 ((ContinuousMap.id X).restrict C) x.1) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 w.1 x.1) z =
      -∑ j, K (seg (H.rim j) 0 1) * L (seg (H.core j) 0 1) := by
  obtain ⟨O, hO, hbO, hrep⟩ := Manifold.exists_isOpen_forall_exists_isVanishingOn
    (m := 3) (M := X) R R 2
  obtain ⟨x', hx', hxO⟩ := hrep (Submodule.Quotient.mk x)
  rw [relativeCohomology.mk_eq_mk_iff] at hx'
  obtain ⟨ξ, hξ, hξd⟩ := mem_relativeCoboundaries_succ_iff.1 hx'
  have hL' : singularCoboundary R ↥C R 1
      (L + singularCochainMap R R 1 ((ContinuousMap.id X).restrict C) ξ) =
        singularCochainMap R R 2 ((ContinuousMap.id X).restrict C) x'.1 := by
    rw [map_add, hL, ← singularCochainMap_singularCoboundary R R 1 _ ξ, hξd, ← map_add,
      add_sub_cancel]
  have key := H.linearCombination_cochainCup_aux hz hO hbO (mem_relativeCocycles_iff.1 w.2).2
    (mem_relativeCochains_iff_isVanishingOn.1 (mem_relativeCocycles_iff.1 w.2).1)
    (mem_relativeCocycles_iff.1 x'.2).2 hxO hK hL'
  have hcup : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 w.1 x'.1) z =
      Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 w.1 x.1) z := by
    obtain ⟨θ, hθ, hθd⟩ := exists_coboundaryTo_eq_cochainCup_right (LinearMap.mul R R) w.2 hx'
    have h0 : Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 w.1
        (x'.1 - x.1)) z = 0 := by
      rw [← hθd]
      change Finsupp.linearCombination ℤ (singularCoboundaryTo R X R (2 + 2) θ) z = 0
      rw [linearCombination_singularCoboundaryTo]
      exact linearCombination_eq_zero_of_mem_relativeCochains hθ.2 hz.2.1
    rwa [map_sub, linearCombination_sub_cochain, sub_eq_zero] at h0
  rw [← hcup, key]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => congrArg _ ?_)
  rw [Pi.add_apply, singularCochainMap_apply, add_eq_left, map_seg_apply]
  refine mem_relativeCochains_iff_isVanishingOn.1 hξ _ fun s => ?_
  rw [seg, affineSimplex, toMap_ofMap]
  exact H.isBoundaryPoint j _ (coreDisc (discLoop _)).2 (norm_eq_of_mem_sphere (circlePoint _))

end IsTwoHandles

end FloerTheory.CobordismDegree

end
