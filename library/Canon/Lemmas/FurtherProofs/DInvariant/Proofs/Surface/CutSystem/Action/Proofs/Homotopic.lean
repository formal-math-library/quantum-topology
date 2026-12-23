import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.CurveIsotopy.Proofs.CurveSystem
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.FillPunctures.Push
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.NormalCurveDisc
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurfaceDiagram.Basic
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer

/-!
# Freely homotopic cut systems are isotopic

Curves with connected complement bound no disc, so they are not null-homotopic, and the free
homotopy classes of such curves determine the isotopy class of their union.

## Main results

* `FurtherProofs.DInvariant.Surface.dense_compl_iUnion_range`: finitely many smooth closed curves
  have dense complement.
* `FurtherProofs.DInvariant.Surface.not_boundsSmoothDisk_of_isPreconnected_compl`: a curve among
  curves with connected complement bounds no smooth disc.
* `FurtherProofs.DInvariant.Surface.exists_isotopy_image_iUnion_eq`: disjoint curves which are
  freely homotopic, up to direction, to the curves of a cut system are carried onto them by one
  isotopy. -/

open Set Function Metric

open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

open FurtherProofs.DInvariant

/-- Finitely many smooth periodic curves of a manifold of dimension at least two without boundary
have dense complement. -/
theorem dense_compl_iUnion_range {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold J ∞ M]
    [BoundarylessManifold J M] (hE : 1 < Module.finrank ℝ E) {ι : Type*} [Finite ι]
    {γ : ι → ℝ → M} (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (γ i))
    (hp : ∀ i, Periodic (γ i) 1) : Dense (⋃ i, range (γ i))ᶜ := by
  refine interior_eq_empty_iff_dense_compl.1 ?_
  classical
  have := Fintype.ofFinite ι
  rw [show (⋃ i, range (γ i)) = ⋃ j ∈ (Finset.univ : Finset ι), range (γ j) by simp]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert a A _ ih =>
    rw [Finset.set_biUnion_insert, union_comm, interior_union_isClosed_of_interior_empty
      (isClosed_biUnion_finset fun j _ =>
        ((hp j).compact_of_continuous one_ne_zero (hγ j).continuous).isClosed)
      (Manifold.interior_range_eq_empty_of_contMDiff hE (hγ a))]
    exact ih

/-- A curve among finitely many smooth curves whose union has connected complement bounds no
smooth disc: the complement is dense, so it would meet the inside and the outside of the disc. -/
theorem not_boundsSmoothDisk_of_isPreconnected_compl {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [BoundarylessManifold (𝓡∂ 2) M] {n : ℕ} {γ : Fin n → ℝ → M} (hγ : IsCurveSystem γ)
    (hconn : IsPreconnected (⋃ i, range (γ i))ᶜ) (i : Fin n) :
    ¬ BoundsSmoothDisk (range (γ i)) := by
  rintro ⟨e, -, -, hball, hC⟩
  set K : Set M := ⋃ j, range (γ j) with hK
  have hcl : ∀ j, IsClosed (range (γ j)) := fun j =>
    ((hγ.periodic j).compact_of_continuous one_ne_zero (hγ.contMDiff j).continuous).isClosed
  have hdense : Dense Kᶜ := dense_compl_iUnion_range (by simp) hγ.contMDiff hγ.periodic
  set D : Set M := e.symm '' closedBall 0 1 with hD
  set B : Set M := e.symm '' ball 0 1 with hB
  have hBopen : IsOpen B :=
    e.symm.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans hball)
  have hDclosed : IsClosed D :=
    ((isCompact_closedBall 0 1).image_of_continuousOn (e.continuousOn_symm.mono hball)).isClosed
  obtain ⟨y, hy, hy1⟩ : ∃ y ∈ e.target, y ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    by_contra! h
    have heq : e.target = closedBall 0 1 := Subset.antisymm h hball
    have h1 := interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero
    rw [(heq ▸ e.open_target : IsOpen (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).interior_eq]
      at h1
    have h2 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈
        ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := h1 ▸ by simp
    simp at h2
  have hyD : e.symm y ∈ Dᶜ := by
    rintro ⟨z, hz, hzy⟩
    exact hy1 (e.symm.injOn (hball hz) hy hzy ▸ hz)
  have hcov : Kᶜ ⊆ B ∪ Dᶜ := fun x hx => by
    by_contra h
    rw [mem_union, not_or, notMem_compl_iff] at h
    obtain ⟨hB', z, hz, rfl⟩ := h
    rcases (mem_closedBall.1 hz).lt_or_eq with h1 | h1
    · exact hB' ⟨z, mem_ball.2 h1, rfl⟩
    · exact hx (mem_iUnion.2 ⟨i, hC.symm.subset ⟨z, mem_sphere.2 h1, rfl⟩⟩)
  obtain ⟨x, hxB, hx⟩ := hdense.inter_open_nonempty _ hBopen ⟨_, 0, mem_ball_self one_pos, rfl⟩
  obtain ⟨x', hxD, hx'⟩ := hdense.inter_open_nonempty _ hDclosed.isOpen_compl ⟨_, hyD⟩
  obtain ⟨z, -, hzB, hzD⟩ :=
    hconn B Dᶜ hBopen hDclosed.isOpen_compl hcov ⟨x, hx, hxB⟩ ⟨x', hx', hxD⟩
  exact hzD (image_mono ball_subset_closedBall hzB)

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- Disjoint smooth curves, run forwards or backwards and moved over the half-plane by a
diffeomorphism, form a curve system. -/
theorem isCurveSystem_diffeomorph_comp {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [BoundarylessManifold (𝓡∂ 2) M] (Φ : S ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ M) {n : ℕ}
    {z : Fin n → Canon.SimpleClosedCurve (𝓡 2) S} {δ : Fin n → ℝ}
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1) (hz : Pairwise fun i j => Disjoint (z i).range (z j).range) :
    IsCurveSystem fun i s => Φ ((z i).toFun (δ i * s)) := by
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun s => (z i).toFun (δ i * s) := fun i =>
    (z i).contMDiff_toFun.comp (contDiff_const.mul contDiff_id).contMDiff
  refine ⟨fun i => Φ.contMDiff.comp (hsm i), fun i s => congrArg Φ ?_, fun i t h0 => ?_,
    fun i j t t' he => ?_, fun i t => BoundarylessManifold.isInteriorPoint⟩
  · rcases hδ i with h1 | h1 <;> rw [h1]
    · simpa using (z i).periodic s
    · rw [show (-1 : ℝ) * (s + 1) = -1 * s - 1 by ring]
      exact (z i).periodic.sub_eq _
  · have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun s => (z i).toFun (δ i * s)) t :=
      (hsm i).mdifferentiableAt (by simp)
    rw [show (fun s => Φ ((z i).toFun (δ i * s))) = Φ ∘ fun s => (z i).toFun (δ i * s) from rfl,
      mfderiv_comp t (Φ.mdifferentiable (by simp) _) hd] at h0
    have h1 := DFunLike.congr_fun h0 (1 : ℝ)
    have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => (z i).toFun (δ i * s)) t (1 : ℝ) = 0 :=
      (Φ.mfderivToContinuousLinearEquiv (by simp) _).injective
        (h1.trans (map_zero _).symm)
    have hmul : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => δ i * s) t :=
      ((differentiableAt_const (δ i)).mul differentiableAt_id).mdifferentiableAt
    rw [show (fun s => (z i).toFun (δ i * s)) = (z i).toFun ∘ fun s => δ i * s from rfl,
      mfderiv_comp t ((z i).contMDiff_toFun.mdifferentiableAt (by simp)) hmul] at h2
    change mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (z i).toFun (δ i * t)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => δ i * s) t (1 : ℝ)) = 0 at h2
    rw [mfderiv_eq_fderiv] at h2
    have h3 : fderiv ℝ (fun s : ℝ => δ i * s) t (1 : ℝ) = δ i • (1 : ℝ) := by simp
    erw [h3] at h2
    have h4 :=
      (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (z i).toFun (δ i * t)) (δ i) (1 : ℝ)).symm.trans h2
    rcases smul_eq_zero.1 h4 with h5 | h5
    · rcases hδ i with h6 | h6 <;> simp [h6] at h5
    · exact (z i).immersion _ h5
  · have he' := Φ.injective he
    obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hz hij) (mem_range_self _) ⟨_, he'.symm⟩
    obtain ⟨k, hk⟩ := (z i).injective_mod _ _ he'
    refine ⟨rfl, ?_⟩
    rcases hδ i with h1 | h1 <;> rw [h1] at hk
    · exact ⟨k, by linarith⟩
    · exact ⟨-k, by push_cast; linarith⟩

omit [T2Space S] [IsManifold (𝓡 2) ∞ S] in
/-- The points of curves run forwards or backwards and moved by a map are the images of their
points. -/
theorem iUnion_range_comp_mul {M : Type*} (Φ : S → M) {n : ℕ}
    {z : Fin n → Canon.SimpleClosedCurve (𝓡 2) S} {δ : Fin n → ℝ}
    (hδ : ∀ i, δ i = 1 ∨ δ i = -1) :
    (⋃ i, range fun s => Φ ((z i).toFun (δ i * s))) = Φ '' ⋃ i, (z i).range := by
  rw [image_iUnion]
  refine iUnion_congr fun i => ?_
  refine Subset.antisymm (range_subset_iff.2 fun s => ⟨_, mem_range_self _, rfl⟩) ?_
  rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
  refine ⟨δ i * u, ?_⟩
  rcases hδ i with h1 | h1 <;> simp [h1]

/-- Disjoint smooth curves which are freely homotopic, up to direction, to the curves of a cut
system are carried onto them by one isotopy of the surface. -/
theorem exists_isotopy_image_iUnion_eq (o : Manifold.Orientation (𝓡 2) S) {n : ℕ}
    {x y : Fin n → Canon.SimpleClosedCurve (𝓡 2) S} (hx : Canon.IsCutSystem x)
    (hy : Pairwise fun i j => Disjoint (y i).range (y j).range) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (h : ∀ i, LoopHomotopic (x i).toFun fun s => (y i).toFun (ε i * s)) :
    ∃ F : I → S ≃ₜ S, Continuous (fun p : I × S => F p.1 p.2) ∧ F 0 = Homeomorph.refl S ∧
      F 1 '' (⋃ i, (x i).range) = ⋃ i, (y i).range := by
  obtain ⟨M, _, _, _, o', Φ, -⟩ :=
    Manifold.exists_overHalfSpace (m := 2) finrank_euclideanSpace_fin o
  have : T2Space M := Φ.toHomeomorph.t2Space
  have : BoundarylessManifold (𝓡∂ 2) M := ⟨fun p =>
    ((Φ.symm.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint⟩
  have hγ := isCurveSystem_diffeomorph_comp Φ (δ := fun _ => 1) (fun _ => .inl rfl) hx.1
  have hγ' := isCurveSystem_diffeomorph_comp Φ hε hy
  have hrange := fun (z : Fin n → Canon.SimpleClosedCurve (𝓡 2) S) (δ : Fin n → ℝ)
      (hδ : ∀ i, δ i = 1 ∨ δ i = -1) => iUnion_range_comp_mul Φ (z := z) hδ
  have hconn : IsPreconnected (⋃ i, range fun s => Φ ((x i).toFun (1 * s)))ᶜ := by
    rw [hrange x (fun _ => 1) (fun _ => .inl rfl)]
    exact Φ.toHomeomorph.image_compl _ ▸
      hx.2.isPreconnected.image _ Φ.contMDiff.continuous.continuousOn
  have hmulti : IsSmoothMulticurve (⋃ i, range fun s => Φ ((x i).toFun (1 * s))) :=
    ⟨n, _, fun i => ⟨hγ.isSmoothSimpleClosedCurve i,
      not_boundsSmoothDisk_of_isPreconnected_compl hγ hconn i⟩, hγ.pairwise_disjoint_range, rfl⟩
  obtain ⟨-, Ψ, h1, h0, him⟩ := CurveIsotopy.smoothIsotopic_of_forall_not_loopHomotopic o' hγ hγ'
    (CurveIsotopy.not_nullHomotopic o' hγ hmulti) fun i => by
      have := (h i).comp Φ.contMDiff.continuous
      simpa [Function.comp_def] using this
  rw [hrange x (fun _ => 1) (fun _ => .inl rfl), hrange y ε hε] at him
  -- back to the surface
  let F : I → S ≃ₜ S := fun t => Φ.toHomeomorph.trans
    ((Skein.SurfaceDiagram.timeMap Ψ.toHomeomorph h1 t).trans Φ.toHomeomorph.symm)
  refine ⟨F, ?_, Homeomorph.ext fun p => ?_, ?_⟩
  · exact Φ.toHomeomorph.symm.continuous.comp (continuous_snd.comp (Ψ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (Φ.toHomeomorph.continuous.comp continuous_snd))))
  · show Φ.symm (Ψ (((0 : I) : ℝ), Φ p)).2 = p
    rw [Set.Icc.coe_zero, h0, Φ.symm_apply_apply]
  · rw [show ⇑(F 1) = Φ.symm ∘ (fun p => (Ψ (1, p)).2) ∘ Φ from rfl,
      image_comp, image_comp, him, ← image_comp]
    simp

end FurtherProofs.DInvariant.Surface
