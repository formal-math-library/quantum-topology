/-
Systems of curves of a trisection diagram are moved into general position by isotopies.
-/
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LeftField
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.TubeIntersection.Generic
import Canon.Lemmas.Manifold3.AttachingCirclesArcMove
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Trisection.DiagramCurves
import Canon.Surface.Torus

/-!
# General position of trisection diagrams

The systems of curves of a trisection diagram are carried by smooth isotopies of the surface, one
for each system, to a diagram in general position with the same parameters. A flow sweeps the curves
of one system across the surface, and almost every time makes them transverse to given curves and
disjoint from given points; a Heegaard diagram stays one under isotopies of either system.

## Main results

* `FurtherTheory.TrisectionDiagram.exists_isotopy_transverse`: one system pushed off.
* `Trisection.IsDiagramOfSums.move`: invariance under isotopy.
* `FurtherTheory.TrisectionDiagram.exists_isotopy_areDiagramCurves`: general position.
-/

open Set Function Topology Manifold Module MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.TrisectionDiagram

open Trisection

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- Transverse closed curves have independent velocities where they meet. -/
theorem linearIndependent_velocity {a b : Circle → S} (ha : ContMDiff (𝓡 1) (𝓡 2) ∞ a)
    (hb : ContMDiff (𝓡 1) (𝓡 2) ∞ b) (h : Transverse (𝓡 1) (𝓡 1) (𝓡 2) a b) {s t : ℝ}
    (hst : a (Circle.exp s) = b (Circle.exp t)) :
    LinearIndependent ℝ ![velocity a s, velocity b t] := by
  have hv : ∀ {a : Circle → S}, ContMDiff (𝓡 1) (𝓡 2) ∞ a →
      ∀ (s : ℝ) (u : EuclideanSpace ℝ (Fin 1)), ∃ c : ℝ,
        (mfderiv (𝓡 1) (𝓡 2) a (Circle.exp s) u : EuclideanSpace ℝ (Fin 2)) =
          c • velocity a s := fun {a} ha s u => by
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one finrank_euclideanSpace_fin
      (circleExpVelocity_ne_zero s) u
    refine ⟨c, (map_smul (mfderiv (𝓡 1) (𝓡 2) a (Circle.exp s)) c (circleExpVelocity s)).trans
      (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => c • w) ?_)⟩
    exact (mfderiv_comp_apply s (ha.mdifferentiableAt (by simp)) (mdifferentiableAt_circleExp s)
      (1 : ℝ)).symm
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun w _ => ?_) (by simp)
  obtain ⟨⟨u, u'⟩, hw⟩ := h _ _ hst w
  obtain ⟨c, hc⟩ := hv ha s u
  obtain ⟨c', hc'⟩ := hv hb t u'
  rw [← hw, Matrix.range_cons_cons_empty]
  refine Submodule.mem_span_pair.2 ⟨c, c', ?_⟩
  rw [← hc, ← hc']
  rfl

/-- **Isotopy invariance.** A diagram of a sum stays one when the first system is moved by an
isotopy. -/
theorem _root_.Trisection.IsDiagramOfSums.move_left {g k : ℕ} {α β : Fin g → Circle → S}
    (h : IsDiagramOfSums g k α β) (hα : ∀ i, IsEmbedding (α i))
    {Φ : ℝ → (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S)}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S => Φ p.1 p.2)
    (hΦ0 : ∀ x, Φ 0 x = x) : IsDiagramOfSums g k (fun i => Φ 1 ∘ α i) β := by
  obtain ⟨j, H₁, H₂, hj, hr, hd⟩ := h
  let e : S ≃ₜ ↥(H₁ ∩ H₂) := hj.toHomeomorph.trans (Homeomorph.setCongr hr)
  have he : ∀ x, (e x : frontier (model k)) = j x := fun _ => rfl
  refine ⟨j, H₁, H₂, hj, hr, hd.map_lower_isotopy
    (Ψ := fun p => e (Φ (1 - (p.1 : ℝ)) (e.symm p.2))) ?_
    (fun t => e.bijective.comp ((Φ (1 - (t : ℝ))).bijective.comp e.symm.bijective)) (fun y => ?_)
    (fun i => hj.comp ((Φ 1).toHomeomorph.isEmbedding.comp (hα i))) fun i => ?_⟩
  · have := hΦ.continuous
    fun_prop
  · simp [hΦ0]
  · simp only [Icc.coe_zero, sub_zero, range_comp]
    ext x
    constructor
    · rintro ⟨-, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨e y, by rw [mem_preimage, he]; exact mem_image_of_mem j hy,
        by simp only [e.symm_apply_apply, he]⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hy
      have hy' : e.symm y = z := e.injective (Subtype.ext (by rw [e.apply_symm_apply, he, hzy]))
      exact ⟨Φ 1 z, mem_image_of_mem _ hz, by simp only [hy', he]⟩

/-- Invariance under isotopies of both systems. -/
theorem _root_.Trisection.IsDiagramOfSums.move {g k : ℕ} {α β : Fin g → Circle → S}
    (h : IsDiagramOfSums g k α β) (hα : ∀ i, IsEmbedding (α i)) (hβ : ∀ i, IsEmbedding (β i))
    {Φ Φ' : ℝ → (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S)}
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S => Φ p.1 p.2)
    (hΦ0 : ∀ x, Φ 0 x = x)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S => Φ' p.1 p.2)
    (hΦ'0 : ∀ x, Φ' 0 x = x) :
    IsDiagramOfSums g k (fun i => Φ 1 ∘ α i) (fun i => Φ' 1 ∘ β i) :=
  ((h.move_left hα hΦ hΦ0).symm.move_left hβ hΦ' hΦ'0).symm

variable [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]

/-- **A flow across circles.** Disjoint embedded circles on a closed oriented surface are swept
across it by one flow, each by a local diffeomorphism of the circle times the line. -/
theorem exists_flow_across (o : Manifold.Orientation (𝓡 2) S) {g : ℕ} {a : Fin g → Circle → S}
    (ha : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) :
    ∃ Φ : ℝ → (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S),
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × S => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      ∀ i, IsLocalDiffeomorph ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞
        fun p : Circle × EuclideanSpace ℝ (Fin 1) => Φ (p.2 0) (a i p.1) := by
  let u : (p : Fin g × Circle) → TangentSpace (𝓡 2) (a p.1 p.2) := fun p =>
    mfderiv (𝓡 1) (𝓡 2) (a p.1) p.2 (Surface.circleTangent p.2)
  have hsm := fun i => (isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 (ha i)
  have hu : Continuous fun p => (⟨a p.1 p.2, u p⟩ : TangentBundle (𝓡 2) S) :=
    continuous_prod_of_discrete_left.2 fun i =>
      ((hsm i).1.continuous_tangentMap (by simp)).comp Surface.continuous_circleTangent
  have hinj : Injective fun p : Fin g × Circle => a p.1 p.2 := by
    rintro ⟨i, z⟩ ⟨j, w⟩ h
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (mem_range_self z) ⟨w, h.symm⟩
    exact congrArg (Prod.mk i) ((hsm i).2.1 h)
  obtain ⟨V, hV, hpos⟩ := exists_field_isPositiveFrame (o := o)
    (b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) (hE := finrank_euclideanSpace_fin) hu hinj
    fun p h => Surface.circleTangent_ne_zero p.2 ((hsm p.1).2.2 p.2 (h.trans (map_zero _).symm))
  obtain ⟨Θ, hΘ, hΘ0, hΘV, hΘadd, -⟩ := exists_contMDiff_flow hV isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => (hx (mem_univ x)).elim
  have hΘt : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ (Θ t) := fun t =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let Φ : ℝ → (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) := fun t =>
    { toFun := Θ t
      invFun := Θ (-t)
      left_inv := fun x => by rw [← hΘadd, neg_add_cancel, hΘ0]
      right_inv := fun x => by rw [← hΘadd, add_neg_cancel, hΘ0]
      contMDiff_toFun := hΘt t
      contMDiff_invFun := hΘt (-t) }
  refine ⟨Φ, hΘ, hΘ0, fun i => ?_⟩
  rintro ⟨z, w⟩
  -- up to the diffeomorphism at its height, a point of the cylinder lies on the core
  let G : Circle × EuclideanSpace ℝ (Fin 1) → S := fun p => Θ (p.2 0 - w 0) (a i p.1)
  have hG : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 2) ∞ G :=
    hΘ.comp (((ContDiff.contMDiff (f := fun v : EuclideanSpace ℝ (Fin 1) => v 0 - w 0)
      (by fun_prop)).comp contMDiff_snd).prodMk ((hsm i).1.comp contMDiff_fst))
  have hGΦ : (fun p : Circle × EuclideanSpace ℝ (Fin 1) => Φ (p.2 0) (a i p.1)) = Φ (w 0) ∘ G :=
    funext fun p => by
      show Θ (p.2 0) (a i p.1) = Θ (w 0) (Θ (p.2 0 - w 0) (a i p.1))
      rw [← hΘadd, add_sub_cancel]
  rw [hGΦ]
  refine IsLocalDiffeomorphAt.comp (𝓡 2) S (isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun y => hG y) ?_)
    ((Φ (w 0)).isLocalDiffeomorph _)
  set D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) G (z, w)
  have hD : ∀ v, D v = (mfderiv (𝓡 1) (𝓡 2) (a i) z v.1 : EuclideanSpace ℝ (Fin 2)) +
      v.2 0 • (V (a i z) : EuclideanSpace ℝ (Fin 2)) := by
    intro v
    refine (mfderiv_prod_eq_add_apply (hG.mdifferentiableAt (by simp))).trans
      (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 2) => x + y) ?_ ?_)
    · rw [show (fun y => G (y, (z, w).2)) = a i from funext fun y => by simp [G, hΘ0]]
      rfl
    · have hlin : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 1) => v 0 - w 0)
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) w :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.sub_const _
      have h := HasMFDerivAt.comp w (hΘV (a i z) (w 0 - w 0)) hlin.hasMFDerivAt
      refine (DFunLike.congr_fun h.mfderiv v.2).trans
        (congrArg (fun y : EuclideanSpace ℝ (Fin 2) => v.2 0 • y) ?_)
      exact congrArg (fun x : S => (V x : EuclideanSpace ℝ (Fin 2))) (by simp [hΘ0])
  have hDi : Injective D := (injective_iff_map_eq_zero D).2 fun v hv => by
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one finrank_euclideanSpace_fin
      (Surface.circleTangent_ne_zero z) v.1
    have hli : LinearIndependent ℝ ![(u (i, z) : EuclideanSpace ℝ (Fin 2)), V (a i z)] :=
      ((Basis.is_basis_iff_det _).2 (isUnit_iff_ne_zero.2 (hpos (i, z)).det_ne_zero)).1
    obtain ⟨rfl, h2⟩ := LinearIndependent.pair_iff.1 hli c (v.2 0) <| by
      refine Eq.trans ?_ ((hD v).symm.trans hv)
      rw [← hc]
      exact congrArg (· + v.2 0 • (V (a i z) : EuclideanSpace ℝ (Fin 2)))
        (map_smul (mfderiv (𝓡 1) (𝓡 2) (a i) z) c (Surface.circleTangent z)).symm
    refine Prod.ext (hc.symm.trans (zero_smul _ _)) (PiLp.ext fun k => ?_)
    rw [Subsingleton.elim k 0, h2]
    rfl
  exact ⟨hDi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp)).1 hDi⟩

/-- **One system pushed off.** Disjoint embedded circles are carried by an isotopy to curves that
are transverse to finitely many given curves and miss finitely many given points. -/
theorem exists_isotopy_transverse (o : Manifold.Orientation (𝓡 2) S) {g : ℕ}
    {a : Fin g → Circle → S} (ha : ∀ i, IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (a i))
    (hd : Pairwise fun i j => Disjoint (range (a i)) (range (a j))) {ι : Type*} [Finite ι]
    {c : ι → Circle → S} (hc : ∀ l, ContMDiff (𝓡 1) (𝓡 2) ∞ (c l)) {P : Set S} (hP : P.Finite) :
    ∃ Φ : ℝ → (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S),
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × S => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      ∀ i, Disjoint P (range (Φ 1 ∘ a i)) ∧
        ∀ l, Transverse (𝓡 1) (𝓡 1) (𝓡 2) (c l) (Φ 1 ∘ a i) := by
  obtain ⟨Φ, hΦ, hΦ0, hΦa⟩ := exists_flow_across o ha hd
  choose Z hZ hZc using fun i l => exists_null_forall_transverse volume
    Surface.circleOrientation o (hΦa i) (hc l) isCompact_univ isCompact_univ 1
  have hpt : ∀ i p, ∃ N : Set (EuclideanSpace ℝ (Fin 1)), volume N = 0 ∧
      ∀ v, ‖v‖ ≤ 1 → v ∉ N → ∀ z, p ≠ Φ (v 0) (a i z) := fun i p =>
    ⟨_, measure_setOf_singular_pushoff_eq_zero volume Surface.circleOrientation o (hΦa i)
      isOpen_univ (g := fun _ => p) contMDiffOn_const (Z := {0}) (measure_singleton _)
      isCompact_univ 1, fun v hv hvN z h => hvN ⟨hv, 0, trivial, z, trivial, h, .inl rfl⟩⟩
  choose N hN hNP using hpt
  have hnull : volume (⋃ i, (⋃ l, Z i l) ∪ ⋃ p ∈ P, N i p) = 0 :=
    measure_iUnion_null fun i => measure_union_null (measure_iUnion_null (hZ i))
      ((measure_biUnion_null_iff hP.countable).2 fun p _ => hN i p)
  obtain ⟨v, hv, hvZ⟩ := not_subset.1 fun h =>
    (Metric.measure_closedBall_pos volume (0 : EuclideanSpace ℝ (Fin 1)) one_pos).ne'
      (measure_mono_null h hnull)
  rw [mem_closedBall_zero_iff] at hv
  simp only [mem_iUnion, mem_union, not_exists, not_or] at hvZ
  refine ⟨fun t => Φ (t * v 0), hΦ.comp (((ContDiff.contMDiff (f := fun t : ℝ => t * v 0)
    (by fun_prop)).comp contMDiff_fst).prodMk contMDiff_snd), fun x => by simp [hΦ0], fun i => ?_⟩
  simp only [one_mul]
  refine ⟨disjoint_right.2 ?_, fun l => hZc i l v hv ((hvZ i).1 l) fun _ _ _ => ⟨trivial, trivial⟩⟩
  rintro - ⟨z, rfl⟩ hp
  exact hNP i _ v hv ((hvZ i).2 _ hp) z rfl

/-- **General position.** The curves of an oriented trisection diagram are carried by smooth
isotopies of the surface, one for each system, to those of a diagram in general position with the
same parameters. -/
theorem exists_isotopy_areDiagramCurves (T : OrientedDiagram) :
    ∃ Φ : Fin 3 → ℝ → (T.surface.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ T.surface.carrier),
      (∀ c, ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × T.surface.carrier => Φ c p.1 p.2) ∧
      (∀ c x, Φ c 0 x = x) ∧
      AreDiagramCurves T.genus T.k fun c i => Φ c 1 ∘ T.curve c i := by
  obtain ⟨⟨S, o⟩, g, htype, k, γ, hγ, -, hd, hpair⟩ := T
  have : CompactSpace S := htype.compactSpace
  obtain ⟨Φ₁, hΦ₁, hΦ₁0, h₁⟩ := exists_isotopy_transverse o (hγ 1) (hd 1)
    (fun i => (hγ 0 i).contMDiff) finite_empty
  -- the crossings of the first two systems
  let P : Set S := ⋃ i, ⋃ j, range (γ 0 i) ∩ range (Φ₁ 1 ∘ γ 1 j)
  have hP : P.Finite := finite_iUnion fun i => finite_iUnion fun j =>
    ((((h₁ j).2 i).finite_setOf_eq ((hγ 0 i).contMDiff.of_le (by simp))
      (((Φ₁ 1).contMDiff.comp (hγ 1 j).contMDiff).of_le (by simp)) (by simp)).image
        fun p => γ 0 i p.1).subset <| by
      rintro - ⟨⟨z, rfl⟩, w, hw⟩
      exact ⟨(z, w), hw.symm, rfl⟩
  obtain ⟨Φ₂, hΦ₂, hΦ₂0, h₂⟩ := exists_isotopy_transverse o (hγ 2) (hd 2)
    (c := Sum.elim (γ 0) fun j => Φ₁ 1 ∘ γ 1 j)
    (Sum.rec (fun i => (hγ 0 i).contMDiff) fun j => (Φ₁ 1).contMDiff.comp (hγ 1 j).contMDiff) hP
  let Φ : Fin 3 → ℝ → (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S) := ![fun _ => Diffeomorph.refl _ _ _, Φ₁, Φ₂]
  have hΦ : ∀ c, ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S => Φ c p.1 p.2 := by
    intro c
    fin_cases c
    exacts [contMDiff_snd, hΦ₁, hΦ₂]
  have hΦ0 : ∀ c x, Φ c 0 x = x := by
    intro c
    fin_cases c
    exacts [fun _ => rfl, hΦ₁0, hΦ₂0]
  have hsm : ∀ c i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (Φ c 1 ∘ γ c i) := fun c i =>
    (hγ c i).diffeomorph_comp (Φ c 1)
  have hT : ∀ c c', c < c' → ∀ i j,
      Transverse (𝓡 1) (𝓡 1) (𝓡 2) (Φ c 1 ∘ γ c i) (Φ c' 1 ∘ γ c' j) := by
    intro c c' hc i j
    fin_cases c <;> fin_cases c' <;> try exact absurd hc (by decide)
    exacts [(h₁ j).2 i, (h₂ j).2 (.inl i), (h₂ j).2 (.inr i)]
  refine ⟨Φ, hΦ, hΦ0, hsm, fun c => ?_, fun c c' hc i j s t hst => ?_, fun i j l => ?_⟩
  · exact IsDiagramOfSums.move (hpair c) (fun i => (hγ c i).isEmbedding)
      (fun i => (hγ (c + 1) i).isEmbedding) (hΦ c) (hΦ0 c) (hΦ (c + 1)) (hΦ0 (c + 1))
  · rcases lt_or_gt_of_ne hc with h | h
    · exact linearIndependent_velocity (hsm c i).contMDiff (hsm c' j).contMDiff (hT c c' h i j) hst
    · exact LinearIndependent.pair_symm_iff.1 (linearIndependent_velocity (hsm c' j).contMDiff
        (hsm c i).contMDiff (hT c' c h j i) hst.symm)
  · exact (h₂ l).1.mono_left fun x hx => mem_iUnion₂.2 ⟨i, j, hx⟩

end FurtherTheory.TrisectionDiagram

end
