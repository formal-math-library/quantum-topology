/-
Spin-c structures glued along identifications.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Local

/-!
# Unions of spin-c structures

Let a four-manifold be covered by two pieces with spin-c structures that are identified on the
overlap.  Then it has a spin-c structure, and both pieces are identified with parts of it.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.union`: the structure.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.isIso_union_left`,
  `FurtherProofs.MonopoleKnot.SpincBundle.isIso_union_right`: its parts.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ G K} {W : Type*} [TopologicalSpace W]
  [ChartedSpace K W] [IsManifold J ∞ W] {T : MetricFrame I M 4} {T' : MetricFrame I' M' 4}
  {j : OpenPartialHomeomorph M W} {j' : OpenPartialHomeomorph M' W}

/-- The Leibniz rule is carried along identifications. -/
theorem SpincBundle.deriv_clifford_comp {U : MetricFrame J W 4} {S : SpincBundle T}
    {F F' : MetricBundle U ℍ[ℝ]} (hp : S.plus.IsIdentification F j)
    (hm : S.minus.IsIdentification F' j) {x : M} (hx : x ∈ j.source)
    {u : W → PiLp 2 fun _ : Fin 4 => ℝ} {v : W → ℍ[ℝ]}
    (hu : (MetricBundle.trivial U ℝ).forms.IsSmoothAt u (j x)) (hv : F.IsSmoothAt v (j x))
    (i : Fin 4) : F'.deriv i (fun y => clifford (u y) (v y)) (j x) =
      clifford ((MetricBundle.trivial U ℝ).forms.deriv i u (j x)) (v (j x)) +
        clifford (u (j x)) (F.deriv i v (j x)) := by
  have hf := (hp.toIsIdentification.trivial (V := ℝ)).forms
  have hu' := (hf.isSmoothAt_comp_iff hx).2 hu
  have hv' := (hp.isSmoothAt_comp_iff hx).2 hv
  have h1 := S.isParallelPairing_clifford.deriv hu'.isDiffAt hv'.isDiffAt i
  have h2 : S.minus.IsSmoothAt ((fun y => clifford (u y) (v y)) ∘ j) x :=
    S.isParallelPairing_clifford.isSmoothAt hu' hv'
  rw [hf.deriv_comp hx hu.isDiffAt, hp.deriv_comp hx hv.isDiffAt] at h1
  exact (hm.deriv_comp hx ((hm.isSmoothAt_comp_iff hx).1 h2).isDiffAt i).symm.trans h1

/-- The gauges of a piece respect the products. -/
private theorem union_aux (S : SpincBundle T) (j : OpenPartialHomeomorph M W) {k : T.Index} {q : W}
    (hk : q ∈ j.target ∩ j.symm ⁻¹' T.source k) :
    (∀ p, pushFun j (.refl ℝ ℍ[ℝ]) (S.plus.turn k) q (phase Complex.I p) =
      phase Complex.I (pushFun j (.refl ℝ ℍ[ℝ]) (S.plus.turn k) q p)) ∧
    (∀ i p, pushFun j 0 (S.plus.form k i) q (phase Complex.I p) =
      phase Complex.I (pushFun j 0 (S.plus.form k i) q p)) ∧
    ∀ v p, pushFun j (.refl ℝ ℍ[ℝ]) (S.minus.turn k) q (clifford v p) =
      clifford (WithLp.toLp 2 fun a => ∑ b, pushFun j 1 (T.turn k) q a b • v b)
        (pushFun j (.refl ℝ ℍ[ℝ]) (S.plus.turn k) q p) := by
  simp only [pushFun_of_mem _ _ hk.1]
  exact ⟨S.isParallel_plus.turn hk.2, S.isParallel_plus.form hk.2,
    S.isParallelPairing_clifford.turn hk.2⟩

/-- **The union** of two spin-c structures. -/
def SpincBundle.union (S : SpincBundle T) (h : T.IsUnion J T' j j') (S' : SpincBundle T')
    (hp : S.plus.IsIdentification S'.plus (j.trans j'.symm))
    (hm : S.minus.IsIdentification S'.minus (j.trans j'.symm)) : SpincBundle h.union where
  plus := S.plus.union h S'.plus hp
  minus := S.minus.union h S'.minus hm
  isParallel_plus :=
    { turn := by
        rintro (k | k) q hk p
        exacts [(union_aux S j hk).1 p, (union_aux S' j' hk).1 p]
      form := by
        rintro (k | k) q hk i p
        exacts [(union_aux S j hk).2.1 i p, (union_aux S' j' hk).2.1 i p] }
  isParallelPairing_clifford := by
    refine MetricBundle.isParallelPairing_of_forall ?_ fun u v q hu hv i => ?_
    · rintro (k | k) q hk v p
      exacts [(union_aux S j hk).2.2 v p, (union_aux S' j' hk).2.2 v p]
    · rcases h.union_target.ge (mem_univ q) with hq | hq
      · rw [← j.right_inv hq] at hu hv ⊢
        exact deriv_clifford_comp (MetricBundle.isIdentification_union_left h hp)
          (MetricBundle.isIdentification_union_left h hm) (j.map_target hq) hu hv i
      · rw [← j'.right_inv hq] at hu hv ⊢
        exact deriv_clifford_comp (MetricBundle.isIdentification_union_right h hp)
          (MetricBundle.isIdentification_union_right h hm) (j'.map_target hq) hu hv i

variable {S : SpincBundle T} (h : T.IsUnion J T' j j') {S' : SpincBundle T'}
  (hp : S.plus.IsIdentification S'.plus (j.trans j'.symm))
  (hm : S.minus.IsIdentification S'.minus (j.trans j'.symm))

theorem SpincBundle.isIso_union_left : S.IsIso (S.union h S' hp hm) j 1 :=
  .of_isIdentification (MetricBundle.isIdentification_union_left h hp)

theorem SpincBundle.isIso_union_right : S'.IsIso (S.union h S' hp hm) j' 1 :=
  .of_isIdentification (MetricBundle.isIdentification_union_right h hp)

end FurtherProofs.MonopoleKnot
