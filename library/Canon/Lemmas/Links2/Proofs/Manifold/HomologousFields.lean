import Canon.EulerStructure.Smooth
import Canon.Other.Proofs.Manifold.Torsion.SmoothEulerStructure
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Homotopy.Basic

/-!
# Homologous vector fields

`Canon.NonsingularVectorField.IsHomologous` asks for a homotopy of two vector fields without zeros
on the complement of one point of a connected manifold.  The official relation
`SmoothEulerStructure.Homologous` asks for one on the complement of every point.  On a connected
Hausdorff manifold of any dimension the two relations are the same, because the puncture can be
moved: inside a chart a push carries one point to another, and the fields are carried along by the
trivialisation of the tangent bundle.

## Main results

* `Published2.Links.Manifold.isHomologous_iff`: the two relations agree.
* `Published2.Links.Manifold.existsUnique_smoothEulerStructure_equiv`: the two sets of smooth Euler
  structures are the same.
-/

open Canon Metric Set Topology
open scoped Manifold unitInterval

noncomputable section

namespace Published2.Links.Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- **The push of a chart.**  Near every point `o` of a Hausdorff manifold any point `b` can be
pushed to any other point `a` inside the chart at `o`: a continuous family `φ t` of maps of the
manifold starts at the identity, moves no point outside a closed subset `K` of the chart, keeps the
chart, and `b` is the only point that `φ 1` can send to `a`. -/
private theorem exists_push [T2Space M] (o : M) :
    ∃ U ∈ 𝓝 o, ∀ a ∈ U, ∀ b ∈ U, ∃ (K : Set M) (φ : I × M → M), IsClosed K ∧
      K ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) o).source ∧ Continuous φ ∧ (∀ y, φ (0, y) = y) ∧
      (∀ t, ∀ y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) o).source,
        φ (t, y) ∈ (chartAt (EuclideanSpace ℝ (Fin n)) o).source) ∧
      (∀ t, ∀ y ∉ K, φ (t, y) = y) ∧ ∀ y, φ (1, y) = a → y = b := by
  classical
  set c := chartAt (EuclideanSpace ℝ (Fin n)) o
  have ho : o ∈ c.source := mem_chart_source _ o
  obtain ⟨R, hR, hball⟩ :=
    nhds_basis_closedBall.mem_iff.1 (c.open_target.mem_nhds (c.map_source ho))
  let β : ContDiffBump (c o) := ⟨R / 4, R / 2, by positivity, by linarith⟩
  have hβ0 : ∀ z, z ∉ closedBall (c o) (R / 2) → β z = 0 := fun z hz =>
    β.zero_of_le_dist (not_le.1 hz).le
  refine ⟨c.source ∩ c ⁻¹' ball (c o) (R / 4), (c.continuousAt ho).preimage_mem_nhds
    (ball_mem_nhds _ (by positivity)) |> Filter.inter_mem (c.open_source.mem_nhds ho),
    fun a ha b hb => ?_⟩
  -- the push in the model space, which keeps the target of the chart
  let f : I × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun p =>
    p.2 + ((p.1 : ℝ) * β p.2) • (c a - c b)
  have hf : Continuous f := continuous_snd.add (((continuous_subtype_val.comp continuous_fst).mul
    (β.continuous.comp continuous_snd)).smul continuous_const)
  have hft : ∀ t, ∀ z ∈ c.target, f (t, z) ∈ c.target := by
    intro t z hz
    by_cases h : z ∈ closedBall (c o) (R / 2)
    · refine hball (mem_closedBall_iff_norm.2 ?_)
      have h1 : ‖((t : ℝ) * β z) • (c a - c b)‖ ≤ 1 * (R / 4 + R / 4) := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg t.2.1 β.nonneg)]
        refine mul_le_mul (mul_le_one₀ t.2.2 β.nonneg β.le_one) ?_ (norm_nonneg _) zero_le_one
        rw [← dist_eq_norm]
        exact (dist_triangle_right _ _ (c o)).trans (add_le_add ha.2.le hb.2.le)
      have h2 := norm_add_le (z - c o) (((t : ℝ) * β z) • (c a - c b))
      rw [mem_closedBall_iff_norm] at h
      rw [show f (t, z) - c o = z - c o + ((t : ℝ) * β z) • (c a - c b) from add_sub_right_comm ..]
      linarith
    · simpa only [f, hβ0 z h, mul_zero, zero_smul, add_zero] using hz
  have hKs : c.symm '' closedBall (c o) (R / 2) ⊆ c.source := image_subset_iff.2 fun z hz =>
    c.map_target (hball (closedBall_subset_closedBall (by linarith) hz))
  have hKc : IsClosed (c.symm '' closedBall (c o) (R / 2)) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by linarith)).trans hball))).isClosed
  let φ : I × M → M := fun p => if p.2 ∈ c.source then c.symm (f (p.1, c p.2)) else p.2
  have hφK : ∀ t, ∀ y ∉ c.symm '' closedBall (c o) (R / 2), φ (t, y) = y := by
    intro t y hy
    by_cases hys : y ∈ c.source
    · have h : c y ∉ closedBall (c o) (R / 2) := fun h => hy ⟨c y, h, c.left_inv hys⟩
      simp only [φ, if_pos hys, f, hβ0 _ h, mul_zero, zero_smul, add_zero, c.left_inv hys]
    · exact if_neg hys
  refine ⟨_, φ, hKc, hKs, continuous_iff_continuousAt.2 fun p => ?_, fun y => ?_, fun t y hy => ?_,
    hφK, fun y hy => ?_⟩
  · by_cases hp : p.2 ∈ c.symm '' closedBall (c o) (R / 2)
    · have hs := hKs hp
      refine ContinuousAt.congr (f := fun p : I × M => c.symm (f (p.1, c p.2))) ?_ ?_
      · exact (c.continuousAt_symm (hft _ _ (c.map_source hs))).comp
          (f := fun p : I × M => f (p.1, c p.2)) (hf.continuousAt.comp
            (continuousAt_fst.prodMk ((c.continuousAt hs).comp continuousAt_snd)))
      · filter_upwards [(c.open_source.preimage continuous_snd).mem_nhds hs] with q hq
        exact (if_pos hq).symm
    · refine continuousAt_snd.congr ?_
      filter_upwards [(hKc.isOpen_compl.preimage continuous_snd).mem_nhds hp] with q hq
      exact (hφK q.1 q.2 hq).symm
  · by_cases hy : y ∈ c.source
    · simp [φ, hy, f]
    · exact if_neg hy
  · simp only [φ, if_pos hy]
    exact c.map_target (hft _ _ (c.map_source hy))
  · by_cases hys : y ∈ c.source
    · simp only [φ, if_pos hys] at hy
      have h1 : f (1, c y) = c a := by
        rw [← hy, c.right_inv (hft _ _ (c.map_source hys))]
      have h2 : c y = (1 - β (c y)) • c a + β (c y) • c b := by
        refine (eq_sub_of_add_eq h1).trans ?_
        rw [Icc.coe_one, one_mul]
        module
      have h3 : c y ∈ ball (c o) (R / 4) := by
        rw [h2]
        exact convex_ball _ _ ha.2 hb.2 (sub_nonneg.2 β.le_one) β.nonneg (by ring)
      rw [β.one_of_mem_closedBall (ball_subset_closedBall h3), sub_self, zero_smul, one_smul,
        zero_add] at h2
      exact c.injOn hys hb.1 h2
    · rw [show φ (1, y) = y from if_neg hys] at hy
      exact absurd (hy ▸ ha.1) hys

variable [IsManifold (𝓡 n) 1 M]

/-- A field without zeros on the set `A`, as a map to the tangent bundle. -/
private def IsField {A : Set M} (f : C(A, TangentBundle (𝓡 n) M)) : Prop :=
  ∀ x, (f x).proj = x ∧ (f x).2 ≠ 0

/-- A continuous vector field, as a map from the set `A` to the tangent bundle. -/
private def onSet (A : Set M) (u : NonsingularVectorField n M) : C(A, TangentBundle (𝓡 n) M) :=
  ⟨fun x => ⟨x, u x⟩, u.continuous_toFun.comp continuous_subtype_val⟩

/-- The homotopies of vector fields on a set, as homotopies of maps to the tangent bundle. -/
private theorem areHomotopicOn_iff {A : Set M} {u v : NonsingularVectorField n M} :
    AreHomotopicOn A u v ↔ (onSet A u).HomotopicWith (onSet A v) IsField := by
  constructor
  · rintro ⟨H, hH, hne, h0, h1⟩
    exact ⟨{
      toFun := fun p => ⟨p.2, H p.1 p.2⟩
      continuous_toFun := hH
      map_zero_left := fun x => by simp [h0, onSet]
      map_one_left := fun x => by simp [h1, onSet]
      prop' := fun t x => ⟨rfl, hne t x⟩ }⟩
  · rintro ⟨F⟩
    have hF : ∀ t (x : A), (⟨x, (F (t, x)).2⟩ : TangentBundle (𝓡 n) M) = F (t, x) := fun t x =>
      Bundle.TotalSpace.ext (F.prop t x).1.symm HEq.rfl
    refine ⟨fun t x => (F (t, x)).2, F.continuous.congr fun p => (hF p.1 p.2).symm,
      fun t x => (F.prop t x).2, fun x => ?_, fun x => ?_⟩
    · exact congrArg (fun P : TangentBundle (𝓡 n) M => (P.2 : EuclideanSpace ℝ (Fin n)))
        (F.apply_zero x)
    · exact congrArg (fun P : TangentBundle (𝓡 n) M => (P.2 : EuclideanSpace ℝ (Fin n)))
        (F.apply_one x)

/-- **Transport in a chart.**  Tangent vectors `f x` at points of the chart at `o` are carried to
given points `π x` of the chart by the trivialisation of the tangent bundle.  Where the points
already agree nothing happens, so a family which is at the right points outside a closed subset `K`
of the chart is carried along continuously, and without new zeros. -/
private theorem exists_transport (o : M) : ∃ T : M → TangentBundle (𝓡 n) M → TangentBundle (𝓡 n) M,
    (∀ P, T P.proj P = P) ∧ ∀ {X : Type _} [TopologicalSpace X] {K : Set M} {π : X → M}
      {f : X → TangentBundle (𝓡 n) M}, IsClosed K →
      K ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) o).source → Continuous π → Continuous f →
      (∀ x, π x ∈ (chartAt (EuclideanSpace ℝ (Fin n)) o).source →
        (f x).proj ∈ (chartAt (EuclideanSpace ℝ (Fin n)) o).source) →
      (∀ x, π x ∉ K → (f x).proj = π x) → (∀ x, (f x).2 ≠ 0) →
      (Continuous fun x => T (π x) (f x)) ∧
        ∀ x, (T (π x) (f x)).proj = π x ∧ (T (π x) (f x)).2 ≠ 0 := by
  classical
  set e := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) o with he
  have hes : (chartAt (EuclideanSpace ℝ (Fin n)) o).source = e.baseSet := by
    rw [he, TangentBundle.trivializationAt_baseSet]
  rw [hes]
  let T : M → TangentBundle (𝓡 n) M → TangentBundle (𝓡 n) M := fun y P =>
    if y ∈ e.baseSet then ⟨y, e.symm y (e P).2⟩ else P
  have hT : ∀ P, T P.proj P = P := fun P => by
    by_cases hP : P.proj ∈ e.baseSet
    · exact (if_pos hP).trans (congrArg (Bundle.TotalSpace.mk P.proj) (e.symm_proj_apply P hP))
    · exact if_neg hP
  refine ⟨T, hT, fun {X _ K π f} hK hKe hπ hf hfe hfK hf0 => ⟨?_, fun x => ?_⟩⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : π x ∈ K
    · have hxe := hKe hx
      refine ContinuousAt.congr (f := fun x => ⟨π x, e.symm (π x) (e (f x)).2⟩) ?_ ?_
      · have h1 := e.continuousOn_symm.continuousAt (x := (π x, (e (f x)).2))
          ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hxe, mem_univ _⟩)
        exact h1.comp (f := fun x => (π x, (e (f x)).2)) (hπ.continuousAt.prodMk
          (continuousAt_snd.comp ((e.continuousOn.continuousAt
            (e.open_source.mem_nhds (e.mem_source.2 (hfe x hxe)))).comp hf.continuousAt)))
      · filter_upwards [(e.open_baseSet.preimage hπ).mem_nhds hxe] with y hy
        exact (if_pos hy).symm
    · refine hf.continuousAt.congr ?_
      filter_upwards [(hK.isOpen_compl.preimage hπ).mem_nhds hx] with y hy
      rw [← hfK y hy, hT]
  · by_cases hx : π x ∈ e.baseSet
    · rw [show T (π x) (f x) = ⟨π x, e.symm (π x) (e (f x)).2⟩ from if_pos hx]
      refine ⟨rfl, fun h0 => hf0 x ?_⟩
      have h1 := e.apply_mk_symm hx (e (f x)).2
      rw [show e.symm (π x) (e (f x)).2 = 0 from h0] at h1
      have h2 : (e (f x)).2 = 0 := (congrArg Prod.snd h1).symm.trans (e.linear ℝ hx).map_zero
      have h3 := e.symm_proj_apply (f x) (hfe x hx)
      rw [h2, ← (e.linear ℝ (hfe x hx)).map_zero] at h3
      exact h3.symm.trans (e.symm_apply_apply_mk (hfe x hx) 0)
    · have h := hfK x fun h => hx (hKe h)
      rw [← h, hT]
      exact ⟨rfl, hf0 x⟩

/-- Near every point of a Hausdorff manifold the puncture of a homotopy can be moved. -/
private theorem exists_move [T2Space M] (u v : NonsingularVectorField n M) (o : M) :
    ∃ U ∈ 𝓝 o, ∀ a ∈ U, ∀ b ∈ U, AreHomotopicOn {a}ᶜ u v → AreHomotopicOn {b}ᶜ u v := by
  obtain ⟨U, hU, hpush⟩ := exists_push (n := n) o
  obtain ⟨T, hT, hT'⟩ := exists_transport (n := n) o
  refine ⟨U, hU, fun a ha b hb h => ?_⟩
  obtain ⟨K, φ, hK, hKo, hφ, hφ0, hφo, hφK, hφ1⟩ := hpush a ha b hb
  obtain ⟨H⟩ := areHomotopicOn_iff.1 h
  have hne : ∀ y : ({b}ᶜ : Set M), φ (1, y) ∈ ({a}ᶜ : Set M) := fun y hy => y.2 (hφ1 y hy)
  have hφ' : Continuous fun p : I × ({b}ᶜ : Set M) => φ (p.1, p.2) := by fun_prop
  -- a field is homotopic to the field that the push carries along
  have key (w : NonsingularVectorField n M) := hT' (X := I × ({b}ᶜ : Set M)) (π := fun p => p.2)
    (f := fun p => ⟨φ (p.1, p.2), w (φ (p.1, p.2))⟩) hK hKo (by fun_prop)
    (w.continuous_toFun.comp hφ') (fun p => hφo p.1 p.2) (fun p => hφK p.1 p.2) fun p => w.ne_zero _
  have hH : ∀ t (x : ({a}ᶜ : Set M)), (H (t, x)).proj = x ∧ (H (t, x)).2 ≠ 0 := H.prop
  have key' := hT' (X := I × ({b}ᶜ : Set M)) (π := fun p => p.2)
    (f := fun p => H (p.1, ⟨φ (1, p.2), hne p.2⟩)) hK hKo (by fun_prop) (by fun_prop)
    (fun p hp => (hH _ _).1 ▸ hφo 1 _ hp) (fun p hp => (hH _ _).1.trans (hφK 1 _ hp))
    fun p => (hH _ _).2
  let W (w : NonsingularVectorField n M) : C(({b}ᶜ : Set M), TangentBundle (𝓡 n) M) :=
    ⟨fun x => T x ⟨φ (1, x), w (φ (1, x))⟩, (key w).1.comp (continuous_const.prodMk continuous_id)⟩
  have h1 (w : NonsingularVectorField n M) : (onSet {b}ᶜ w).HomotopicWith (W w) IsField := ⟨{
    toFun := fun p => T p.2 ⟨φ (p.1, p.2), w (φ (p.1, p.2))⟩
    continuous_toFun := (key w).1
    map_zero_left := fun x => by
      rw [hφ0]
      exact hT ⟨x, w x⟩
    map_one_left := fun x => rfl
    prop' := fun t x => (key w).2 (t, x) }⟩
  have h2 : (W u).HomotopicWith (W v) IsField := ⟨{
    toFun := fun p => T p.2 (H (p.1, ⟨φ (1, p.2), hne p.2⟩))
    continuous_toFun := key'.1
    map_zero_left := fun x => congrArg (T x) (H.apply_zero _)
    map_one_left := fun x => congrArg (T x) (H.apply_one _)
    prop' := fun t x => key'.2 (t, x) }⟩
  exact areHomotopicOn_iff.2 (((h1 u).trans h2).trans (h1 v).symm)

/-- On a connected Hausdorff manifold it does not matter at which point the homotopy of two fields
without zeros is punctured. -/
theorem areHomotopicOn_compl_singleton [T2Space M] [PreconnectedSpace M]
    {u v : NonsingularVectorField n M} {a : M} (h : AreHomotopicOn {a}ᶜ u v) (b : M) :
    AreHomotopicOn {b}ᶜ u v := by
  have hs : IsClopen {b : M | AreHomotopicOn {b}ᶜ u v} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun o ho => ?_⟩, isOpen_iff_mem_nhds.2 fun o ho => ?_⟩
    all_goals obtain ⟨U, hU, hm⟩ := exists_move u v o
    · filter_upwards [hU] with b hb using fun h => ho (hm b hb o (mem_of_mem_nhds hU) h)
    · filter_upwards [hU] with b hb using hm o (mem_of_mem_nhds hU) b hb ho
  exact (hs.eq_univ ⟨a, h⟩).ge (mem_univ b)

/-- **Homologous vector fields.**  Two vector fields without zeros on a connected Hausdorff manifold
of any dimension are homologous in the sense of the library's proofs, homotopic through fields
without zeros on the complement of one point, exactly when they are homologous in the official
sense, homotopic through such fields on the complement of every point. -/
theorem isHomologous_iff [T2Space M] [ConnectedSpace M] (u v : NonsingularVectorField n M) :
    u.IsHomologous v ↔ SmoothEulerStructure.Homologous (𝓡 n) u v := by
  classical
  constructor
  · rintro ⟨a, h⟩ b
    obtain ⟨H, hH, hne, h0, h1⟩ := areHomotopicOn_compl_singleton h b
    let F : ℝ → ∀ y : M, TangentSpace (𝓡 n) y := fun t y =>
      if hy : y ∈ ({b}ᶜ : Set M) then H (projIcc 0 1 zero_le_one t) ⟨y, hy⟩ else 0
    have hF (t : ℝ) (y : M) (hy : y ∈ ({b}ᶜ : Set M)) :
        F t y = H (projIcc 0 1 zero_le_one t) ⟨y, hy⟩ := dif_pos hy
    refine ⟨F, continuousOn_iff_continuous_domRestrict.2 ?_, fun t _ y hy => ⟨?_, fun hb => ?_⟩,
      fun y hy => ⟨?_, ?_⟩⟩
    · refine (hH.comp (f := fun p : (Icc (0 : ℝ) 1 ×ˢ (connectedComponent b \ {b}) : Set (ℝ × M)) =>
        (projIcc 0 1 zero_le_one p.1.1, (⟨p.1.2, p.2.2.2⟩ : ({b}ᶜ : Set M)))) ?_).congr fun p => ?_
      · exact (continuous_projIcc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
      · exact congrArg (Bundle.TotalSpace.mk p.1.2) (hF _ _ p.2.2.2).symm
    · rw [hF t y hy.2]
      exact hne _ _
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
      exact absurd hb (notMem_empty y)
    · rw [hF 0 y hy.2, projIcc_left]
      exact h0 ⟨y, hy.2⟩
    · rw [hF 1 y hy.2, projIcc_right]
      exact h1 ⟨y, hy.2⟩
  · intro h
    obtain ⟨a⟩ := (inferInstance : Nonempty M)
    obtain ⟨F, hF, hne, h01⟩ := h a
    have ha (y : ({a}ᶜ : Set M)) : (y : M) ∈ connectedComponent a \ {a} :=
      ⟨PreconnectedSpace.connectedComponent_eq_univ a ▸ mem_univ _, y.2⟩
    exact ⟨a, fun t y => F t y, hF.comp_continuous (f := fun p : I × ({a}ᶜ : Set M) =>
      ((p.1 : ℝ), (p.2 : M))) (by fun_prop) fun p => ⟨p.1.2, ha p.2⟩,
      fun t y => (hne t t.2 y (ha y)).1, fun y => (h01 y (ha y)).1, fun y => (h01 y (ha y)).2⟩

/-- A vector field without zeros on a manifold without boundary is a relative vector field in the
official sense, since no condition along the boundary remains. -/
theorem isRelativeVectorField (u : NonsingularVectorField n M) :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 n) u :=
  ⟨u.continuous_toFun, u.ne_zero, fun x hx => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (notMem_empty x)⟩

/-- **Smooth Euler structures.**  On a closed connected manifold the smooth Euler structures of the
library's proofs are the official ones: exactly one bijection sends the class of every vector field
without zeros to the official class of the same field. -/
theorem existsUnique_smoothEulerStructure_equiv [T2Space M] [CompactSpace M] [ConnectedSpace M] :
    ∃! e : Canon.SmoothEulerStructure n M ≃ _root_.SmoothEulerStructure (𝓡 n) M,
      ∀ u : NonsingularVectorField n M, e (Canon.SmoothEulerStructure.mk u) =
        SmoothEulerStructure.mk u (isRelativeVectorField u) := by
  let f : Canon.SmoothEulerStructure n M → _root_.SmoothEulerStructure (𝓡 n) M :=
    Quot.lift (fun u => SmoothEulerStructure.mk u (isRelativeVectorField u)) fun u v h =>
      Quotient.sound ((isHomologous_iff u v).1 h)
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u⟩ ⟨v⟩ h
      exact Quot.sound ((isHomologous_iff u v).2 (Quotient.exact h))
    · rintro ⟨u, hu⟩
      exact ⟨Canon.SmoothEulerStructure.mk ⟨u, hu.1, hu.2.1⟩, rfl⟩
  refine ⟨Equiv.ofBijective f hf, fun u => rfl, fun e he => Equiv.ext ?_⟩
  rintro ⟨u⟩
  exact he u

end Published2.Links.Manifold
