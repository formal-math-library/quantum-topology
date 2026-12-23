/-
The index of a trajectory on a marked bifold is a spectral flow.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.FlowLines
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Index
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.PairCompletions
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PerturbationTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TrajectoryFlow

/-!
# The index of a trajectory is a spectral flow

A trajectory of the perturbed Chern-Simons functional of a closed bifold between non-degenerate
critical points has exactly one index in the sense of `InstantonWeb.HasIndex`.  It is the spectral
flow of the extended Hessians along the trajectory.

## Main result

* `InstantonWeb.hasIndex_iff_isSpectralFlow`
-/

universe u

open scoped Manifold ContDiff
open Set Filter Module GaugeAnalysis
open FarTopology.Excision (restrictToCharts)
open FurtherProofs.Orbifold.Official

noncomputable section

namespace InstantonWeb

/-- The eigenvectors of an operator on a subspace which an isomorphism carries to an operator. -/
private theorem eigenspace_conj {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E]
    [Module ℝ E] {p : Submodule ℝ V} (e : E ≃ₗ[ℝ] p) (T : End ℝ E) (μ : ℝ) :
    SpectralFlow.eigenspace ⟨p, p.subtype ∘ₗ e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap⟩ μ =
      (SpectralFlow.eigenspace (T.toPMap ⊤) μ).map (p.subtype ∘ₗ e.toLinearMap) := by
  ext x
  rw [SpectralFlow.mem_eigenspace, Submodule.mem_map]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨e.symm ⟨x, hx⟩, SpectralFlow.mem_eigenspace.2 ⟨trivial, ?_⟩, by simp⟩
    rw [← map_smul]
    exact e.eq_symm_apply.2 (Subtype.ext h)
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(e v).2, ?_⟩
    obtain ⟨_, h⟩ := SpectralFlow.mem_eigenspace.1 hv
    have h1 : T v = μ • v := h
    show p.subtype (e (T (e.symm (e v)))) = μ • p.subtype (e v)
    rw [e.symm_apply_apply, h1, map_smul, map_smul]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A}

/-- A pair of forms is given by its values on the charts. -/
private theorem restrictToCharts_eq_iff {u v : FramePair A} (hv : v ∈ pairForms P) :
    restrictToCharts u = v ↔ ∀ i, ∀ x ∈ A.domain i, v.1 i x = u.1 i x ∧ v.2 i x = u.2 i x := by
  constructor
  · rintro rfl i x hx
    exact ⟨by simp [restrictToCharts, hx], funext fun μ => by simp [restrictToCharts, hx]⟩
  · intro h
    rw [← restrictToCharts_eq_self hv]
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_) <;>
    by_cases hx : x ∈ A.domain i <;> simp [restrictToCharts, hx, h i x]

/-- The isomorphism `e` carries the operators `T t` to the extended Hessians along `B` on the smooth
pairs, and `n` is their spectral flow over all long intervals and the only index of `B`. -/
private def IsIndexFlow (g : BifoldMetric A) (π : Perturbation A U w)
    (L : SpinLift P (U \ (S ∪ w))) (B : ℝ → FrameOneForm A) {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (e : E ≃ₗ[ℝ] pairForms P) (T : ℝ → End ℝ E) (n : ℤ) : Prop :=
  (∀ t v, ∀ i, ∀ x ∈ A.domain i,
    (e (T t v)).1.1 i x = (extendedHessian g π L (B t) (e v)).1 i x ∧
      (e (T t v)).1.2 i x = (extendedHessian g π L (B t) (e v)).2 i x) ∧
  (∀ d, HasIndex g π L B d ↔ d = n) ∧
    ∀ᶠ R in atTop, SpectralFlow.IsSpectralFlow (fun t => (T t).toPMap ⊤) (-R) R n

section Part

variable [IsManifold I ∞ M] [T2Space M] {ι : Type} {κ : ι → A.Index} {hκ : A.Covers κ}
  (hi : κ.Injective) {B : ℝ → FrameOneForm A}

/-- The extended Hessians over some charts which cover are those over all charts. -/
private theorem isIndexFlow_part_iff (hB : ∀ t, P.IsConnection (B t)) {L : SpinLift P (U \ (S ∪ w))}
    {L' : SpinLift (P.part hκ) (U \ (S ∪ w))}
    (hL : (L'.ofPart hi).IsCompatible L (U \ (S ∪ w)) fun _ _ => 1) (π : Perturbation A U w)
    (g : BifoldMetric A) (ho : A.IsOriented) {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {e : E ≃ₗ[ℝ] pairForms P} {T : ℝ → End ℝ E} {n : ℤ} :
    IsIndexFlow (g.part hκ) (π.onAtlas (A.part hκ)) L' (fun t => B t ∘ κ)
      (e.trans (partPairs hi (hB 0))) T n ↔ IsIndexFlow g π L B e T n := by
  refine and_congr (forall₂_congr fun t v => ?_) (and_congr (forall_congr' fun d => iff_congr
    (hasIndex_part_iff hB hL π g ho) Iff.rfl) Iff.rfl)
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    show ((partPairs hi (hB 0) (e v)).1 : FramePair (A.part hκ)) =
      ((e v).1.1 ∘ κ, (e v).1.2 ∘ κ) from rfl, extendedHessian_part (hB t) hL π g (e v).2.2]
  refine ⟨fun h i x hx => ?_, fun h j x hx => h (κ j) x hx⟩
  obtain ⟨z, h1, h2, h3⟩ := exists_extendedHessian_eq (L := L) (hB t) π g ho (e v).2.2 (e v).2.1
  obtain ⟨h4, h5⟩ := (pairForms P).sub_mem (e (T t v)).2 (y := z) ⟨h1, h2⟩
  rw [← (h3 i x hx).1, ← (h3 i x hx).2]
  exact ⟨sub_eq_zero.1 (h4.eq_zero_of_part hκ fun j y hy _ => sub_eq_zero.2
    ((h j y hy).1.trans (h3 _ y hy).1.symm)), sub_eq_zero.1 (h5.eq_zero_of_part hκ fun j y hy _ =>
      sub_eq_zero.2 ((h j y hy).2.trans (h3 _ y hy).2.symm))⟩

end Part

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]

/-- The index as a spectral flow, for charts with convex domains. -/
private theorem exists_isIndexFlow_of_convex (g : BifoldMetric A) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {π : Perturbation A U w} {L : SpinLift P (U \ (S ∪ w))}
    {α β : FrameOneForm A} {B : ℝ → FrameOneForm A} (hα : P.IsConnection α)
    (hβ : P.IsConnection β) (hnα : IsNondegenerate g π L α) (hnβ : IsNondegenerate g π L β)
    (hB : IsFlowLine g π L α β B) : ∃ (E : Type u) (_ : NormedAddCommGroup E)
      (_ : InnerProductSpace ℝ E) (e : E ≃ₗ[ℝ] pairForms P) (T : ℝ → End ℝ E) (n : ℤ),
        IsIndexFlow g π L B e T n := by
  borelize M
  obtain ⟨Q, -, hQ⟩ := exists_isSmoothTerm g ho hA π L hα
  obtain ⟨n, hn, hflow⟩ := exists_hasIndex_isSpectralFlow hQ hα hβ hnα hnβ hB
  let e := pairEquiv g ho hA hα
  refine ⟨_, _, _, e.symm, fun t => Q.hessian (isConnection_toForm g ho hA hα
    (isOneForm_sub (hB.1 t) hα)), n, fun t v => ?_, hn, hflow⟩
  obtain ⟨v, rfl⟩ := e.surjective v
  refine (restrictToCharts_eq_iff (Subtype.property _)).1 ?_
  rw [← restrictToCharts_extendedHessian g ho hA hα hQ (hB.1 t), e.symm_apply_apply]

/-- The index as a spectral flow over the charts `b` of an atlas, if the other charts have convex
domains and the charts `a` too. -/
private theorem exists_isIndexFlow_of_part {ι κ : Type} {a : ι → A.Index} {b : κ → A.Index}
    (ha : A.Covers a) {hb : A.Covers b} (hia : a.Injective) (hib : b.Injective)
    (hA : ∀ i, Convex ℝ (A.domain (a i))) (hA' : ∀ i ∉ range b, Convex ℝ (A.domain i))
    (ho : A.IsOriented) (g : BifoldMetric A) (π : Perturbation A U w) {P : BifoldBundle (A.part hb)}
    {L : SpinLift P (U \ (S ∪ w))} {α β : FrameOneForm (A.part hb)}
    {B : ℝ → FrameOneForm (A.part hb)} (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (hnα : IsNondegenerate (g.part hb) (π.onAtlas (A.part hb)) L α)
    (hnβ : IsNondegenerate (g.part hb) (π.onAtlas (A.part hb)) L β)
    (hB : IsFlowLine (g.part hb) (π.onAtlas (A.part hb)) L α β B) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (e : E ≃ₗ[ℝ] pairForms P) (T : ℝ → End ℝ E) (n : ℤ),
        IsIndexFlow (g.part hb) (π.onAtlas (A.part hb)) L B e T n := by
  obtain ⟨Q, rfl⟩ := exists_part_eq hb hib hA' P
  obtain ⟨α, h1, rfl⟩ := exists_isConnection_part hα
  obtain ⟨β, h2, rfl⟩ := exists_isConnection_part hβ
  have hL : (L.ofPart hib).IsCompatible (L.ofPart hib) (U \ (S ∪ w)) fun _ _ => 1 :=
    BifoldConnection.isCompatible_refl _
  obtain ⟨B, h3, rfl⟩ := exists_isFlowLine_part hL π g ho h1 h2 hB
  have hL' := (L.ofPart hib).part_isCompatible ha hia
  obtain ⟨E, _, _, e, T, n, h⟩ := exists_isIndexFlow_of_convex (g.part ha)
    (fun i j => ho (a i) (a j)) hA (h1.part ha) (h2.part ha)
    ((isNondegenerate_part_iff h1 hL' π g ho).2 ((isNondegenerate_part_iff h1 hL π g ho).1 hnα))
    ((isNondegenerate_part_iff h2 hL' π g ho).2 ((isNondegenerate_part_iff h2 hL π g ho).1 hnβ))
    ((isFlowLine_part_iff hL' π g ho h3.1 h1 h2).2 h3)
  let c := e.trans (partPairs hia (h3.1 0)).symm
  have hc : e = c.trans (partPairs hia (h3.1 0)) :=
    LinearEquiv.ext fun v => ((partPairs hia (h3.1 0)).apply_symm_apply (e v)).symm
  rw [hc] at h
  exact ⟨E, _, _, _, T, n, (isIndexFlow_part_iff hib h3.1 hL π g ho).2
    ((isIndexFlow_part_iff hia h3.1 hL' π g ho).1 h)⟩

/-- The index as a spectral flow. -/
private theorem exists_isIndexFlow {g : BifoldMetric A} {π : Perturbation A U w}
    {L : SpinLift P (U \ (S ∪ w))} {α β : FrameOneForm A} {B : ℝ → FrameOneForm A}
    (ho : A.IsOriented) (hα : P.IsConnection α) (hβ : P.IsConnection β)
    (hnα : IsNondegenerate g π L α) (hnβ : IsNondegenerate g π L β) (hB : IsFlowLine g π L α β B) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (e : E ≃ₗ[ℝ] pairForms P) (T : ℝ → End ℝ E) (n : ℤ), IsIndexFlow g π L B e T n := by
  obtain ⟨A', h, h', g', hA', ho', hg⟩ := ho.exists_joint_convex g
  have hC : ∀ i ∉ range (Sum.inr : A.Index → A'.Index ⊕ A.Index),
      Convex ℝ ((Sum.elim A'.domain A.domain : _ → Set (Coord 3)) i) := by
    rintro (i | j) hj
    exacts [hA' i, absurd (mem_range_self j) hj]
  have h1 := exists_isIndexFlow_of_part (A := A'.joint A h h') (a := Sum.inl) (b := Sum.inr)
    A'.exists_chart (hb := A.exists_chart) Sum.inl_injective Sum.inr_injective hA' hC ho' hg.joint
      (π.onAtlas _) (P := P) (L := L) (α := α) (β := β) (B := B) hα hβ
  rw [π.onAtlas_onAtlas] at h1
  rw [← π.onAtlas_self] at hnα hnβ hB ⊢
  exact h1 hnα hnβ hB

/-- **The index of a trajectory is the spectral flow of the extended Hessians.**  On a closed
oriented bifold let `B` be a trajectory between non-degenerate critical points.  Then the index `d`
exists, and it is the spectral flow, over all long intervals `[-R, R]`, of the operators `D t` which
the extended Hessians at `B t` give on the smooth pairs of a section and a 1-form. -/
theorem hasIndex_iff_isSpectralFlow {g : BifoldMetric A} {π : Perturbation A U w}
    {L : SpinLift P (U \ (S ∪ w))} {α β : FrameOneForm A} {B : ℝ → FrameOneForm A}
    (ho : A.IsOriented) (hα : α ∈ criticalForms g π L) (hβ : β ∈ criticalForms g π L)
    (hnα : IsNondegenerate g π L α) (hnβ : IsNondegenerate g π L β) (hB : IsFlowLine g π L α β B) :
    ∃ D : ℝ → FramePair A →ₗ.[ℝ] FramePair A,
      (∀ t u v, (u, v) ∈ (D t).graph ↔ (P.IsZeroForm u.1 ∧ P.IsOneForm u.2) ∧
        (P.IsZeroForm v.1 ∧ P.IsOneForm v.2) ∧ ∀ i, ∀ x ∈ A.domain i,
          v.1 i x = (extendedHessian g π L (B t) u).1 i x ∧
            v.2 i x = (extendedHessian g π L (B t) u).2 i x) ∧
      (∃ d, HasIndex g π L B d) ∧
      ∀ d, HasIndex g π L B d ↔ ∀ᶠ R in atTop, SpectralFlow.IsSpectralFlow D (-R) R d := by
  obtain ⟨E, _, _, e, T, n, hT, hn, hflow⟩ := exists_isIndexFlow ho hα.1 hβ.1 hnα hnβ hB
  have hT' (t : ℝ) (u : pairForms P) : restrictToCharts (extendedHessian g π L (B t) u) =
      (e (T t (e.symm u))).1 :=
    (restrictToCharts_eq_iff (e _).2).2 (by simpa only [e.apply_symm_apply] using hT t (e.symm u))
  have hflow' : ∀ᶠ R in atTop, SpectralFlow.IsSpectralFlow (fun t => ⟨pairForms P,
      (pairForms P).subtype ∘ₗ e.toLinearMap ∘ₗ T t ∘ₗ e.symm.toLinearMap⟩) (-R) R n :=
    hflow.mono fun R hR => hR.map_of_eigenspace_eq ((pairForms P).subtype ∘ₗ e.toLinearMap)
      (Subtype.val_injective.comp e.injective) fun t μ => eigenspace_conj e (T t) μ
  refine ⟨_, fun t u v => ?_, ⟨n, (hn n).2 rfl⟩, fun d => (hn d).trans
    ⟨fun h => h ▸ hflow', fun h => (h.and hflow').exists.elim fun R hR => hR.1.unique hR.2⟩⟩
  constructor
  · intro h
    obtain ⟨y, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 h
    exact ⟨y.2, (e _).2, (restrictToCharts_eq_iff (e _).2).1 (hT' t y)⟩
  · rintro ⟨hu, hv, h⟩
    exact (LinearPMap.mem_graph_iff _).2 ⟨⟨u, hu⟩, rfl,
      (hT' t ⟨u, hu⟩).symm.trans ((restrictToCharts_eq_iff hv).2 h)⟩

end InstantonWeb
