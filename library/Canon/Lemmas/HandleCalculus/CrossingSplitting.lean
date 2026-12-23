/-
A splitting of genus one with two circles that cross once.
-/
import Canon.Lemmas.Manifold3.HeegaardRank
import Canon.Lemmas.Surface.Circle
import Canon.Manifold3.HeegaardDiagram
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Product
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Splittings of genus one with a crossing pair of circles

If the two circles of a Heegaard diagram of genus one are the two coordinate circles of the
torus, the space is simply connected: every loop is homotopic to one in the first handlebody,
hence to one in the torus, and both coordinate circles bound discs.

## Main results

* `HandleCalculus.subsingleton_fundamentalGroup_of_crossing`.
-/

open Set Topology unitInterval Manifold3

noncomputable section

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M]

/-- A loop on a circle that bounds a disc is null-homotopic. -/
theorem homotopic_refl_of_disc {F : Metric.closedBall (0 : ℂ) 1 → M} (hF : Continuous F)
    {c : C(Circle, M)} (hc : ∀ u : Circle, F (Circle.toClosedBall u) = c u) {u : Circle}
    (q : Path u u) : (q.map c.continuous).Homotopic (Path.refl (c u)) := by
  have : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have h := (SimplyConnectedSpace.paths_homotopic (q.map Circle.toClosedBall.continuous)
    (Path.refl _)).map ⟨F, hF⟩
  exact Path.Homotopic.of_forall_eq (p' := (q.map Circle.toClosedBall.continuous).map hF)
    (q' := (Path.refl (Circle.toClosedBall u)).map hF)
    (fun t => (hc (q t)).symm) (fun _ => (hc u).symm) h

/-- A loop in a handlebody at a point of height zero is homotopic to one of height zero. -/
theorem exists_homotopic_floor {g : ℕ} {w : handlebody g} (hw : (w : ℂ × ℝ).2 = 0)
    (q : Path w w) : ∃ q' : Path w w, (∀ t, (q' t : ℂ × ℝ) ∈ frontier (handlebody g)) ∧
      q.Homotopic q' := by
  let floor : C(handlebody g, handlebody g) :=
    ⟨fun p => ⟨(p.1.1, 0), p.2.1, left_mem_Icc.2 zero_le_one⟩, by fun_prop⟩
  have hf : floor w = w := Subtype.ext (Prod.ext rfl hw.symm)
  refine ⟨(q.map floor.continuous).cast hf.symm hf.symm, fun t => ⟨subset_closure (floor _).2,
    fun hi => ?_⟩, ⟨{
      toFun := fun x => ⟨((q x.2 : ℂ × ℝ).1, (1 - (x.1 : ℝ)) * (q x.2 : ℂ × ℝ).2),
        (q x.2).2.1, mul_nonneg (sub_nonneg.2 x.1.2.2) (q x.2).2.2.1,
        mul_le_one₀ (sub_le_self _ x.1.2.1) (q x.2).2.2.1 (q x.2).2.2.2⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun t => Subtype.ext (by simp)
      map_one_left := fun t => Subtype.ext (by simp [floor])
      prop' := fun s t ht => by
        rcases ht with rfl | rfl <;> exact Subtype.ext (by simp [hw, Prod.ext_iff]) }⟩⟩
  have h : ((q t : ℂ × ℝ).1, (0 : ℝ)) ∈ interior (discWithHoles g ×ˢ Icc (0 : ℝ) 1) := hi
  rw [interior_prod_eq, interior_Icc] at h
  exact lt_irrefl (0 : ℝ) h.2.1

/-- **A crossing pair of genus one bounds a simply connected space.** -/
theorem subsingleton_fundamentalGroup_of_crossing [T2Space M] {H₁ H₂ : Set M}
    {α β : Fin 1 → Circle → M} (h : IsHeegaardDiagram 1 H₁ H₂ α β)
    (Ψ : C(Circle × Circle, M)) (hr : range Ψ = H₁ ∩ H₂) (hi : Function.Injective Ψ)
    {a b : Circle} (hα : ∀ u, Ψ (u, a) = α 0 u) (hβ : ∀ u, Ψ (b, u) = β 0 u) (x : M) :
    Subsingleton (FundamentalGroup M x) := by
  have hs := h.isHeegaardSplitting
  obtain ⟨e, he⟩ := hs.exists_homeomorph_fst
  obtain ⟨F, hF, -, -, hFα⟩ := h.lower_bounds 0
  obtain ⟨G, hG, -, -, hGβ⟩ := h.upper_bounds 0
  -- loops of the torus at the corner die
  have hT : ∀ p : Path (b, a) (b, a), (p.map Ψ.continuous).Homotopic (Path.refl (Ψ (b, a))) := by
    intro p
    let p₁ : Path b b := p.map continuous_fst
    let p₂ : Path a a := p.map continuous_snd
    have h1 : p.Homotopic ((p₁.prod (Path.refl a)).trans ((Path.refl b).prod p₂)) := by
      rw [Path.trans_prod_eq_prod_trans]
      refine ⟨?_⟩
      have := Path.Homotopic.prodHomotopy (Path.Homotopy.transRefl p₁).symm
        (Path.Homotopy.reflTrans p₂).symm
      exact this.cast rfl rfl
    refine (h1.map Ψ).trans ?_
    rw [Path.map_trans]
    have h2 : ((p₁.prod (Path.refl a)).map Ψ.continuous).Homotopic (Path.refl (Ψ (b, a))) :=
      homotopic_refl_of_disc (c := Ψ.comp ⟨fun u => (u, a), by fun_prop⟩) hF.continuous
        (fun u => (hFα _ u rfl).trans (hα u).symm) p₁
    have h3 : (((Path.refl b).prod p₂).map Ψ.continuous).Homotopic (Path.refl (Ψ (b, a))) :=
      homotopic_refl_of_disc (c := Ψ.comp ⟨fun u => (b, u), by fun_prop⟩) hG.continuous
        (fun u => (hGβ _ u rfl).trans (hβ u).symm) p₂
    exact (h2.hcomp h3).trans ⟨Path.Homotopy.reflTrans _⟩
  -- a point of the torus of height zero
  obtain ⟨y, hy⟩ := frontier_handlebody_nonempty 1
  let w₀ : handlebody 1 :=
    ⟨(y.1, 0), ((isClosed_handlebody 1).frontier_subset hy).1, left_mem_Icc.2 zero_le_one⟩
  have hw₀ : (w₀ : ℂ × ℝ) ∈ frontier (handlebody 1) := by
    refine ⟨subset_closure w₀.2, fun hi => ?_⟩
    have h : (y.1, (0 : ℝ)) ∈ interior (discWithHoles 1 ×ˢ Icc (0 : ℝ) 1) := hi
    rw [interior_prod_eq, interior_Icc] at h
    exact lt_irrefl (0 : ℝ) h.2.1
  obtain ⟨v, hv⟩ := hr.symm.subset (⟨(e.symm w₀).2, (he _).2 (by rwa [e.apply_symm_apply])⟩ :
    (e.symm w₀ : M) ∈ H₁ ∩ H₂)
  have hh : PathConnectedSpace ↥(handlebody 1) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_handlebody 1)
  have hpath : ∀ {A : Set M}, A ≃ₜ handlebody 1 → IsPathConnected A := fun f =>
    isPathConnected_iff_pathConnectedSpace.2
      (f.symm.surjective.pathConnectedSpace f.symm.continuous)
  have hpc : PathConnectedSpace M := by
    obtain ⟨f, -⟩ := hs.exists_homeomorph_snd
    rw [pathConnectedSpace_iff_univ, ← hs.union_eq_univ]
    exact (hpath e).union (hpath f) hs.inter_nonempty
  let θ := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x (Ψ v)
  refine θ.toEquiv.subsingleton_congr.2 ⟨fun g g' => ?_⟩
  suffices key : ∀ γ : Path (Ψ v) (Ψ v), γ.Homotopic (Path.refl _) by
    induction g using Path.Homotopic.Quotient.ind with | _ γ =>
    induction g' using Path.Homotopic.Quotient.ind with | _ γ' =>
    exact Path.Homotopic.Quotient.eq.2 ((key γ).trans (key γ').symm)
  intro γ
  obtain ⟨q, hq, hqγ⟩ := hs.exists_path_fst_homotopic γ (hr.subset (mem_range_self v)).1
    (hr.subset (mem_range_self v)).1
  have hw : e ⟨Ψ v, (hr.subset (mem_range_self v)).1⟩ = w₀ :=
    (congrArg e (Subtype.ext hv)).trans (e.apply_symm_apply w₀)
  let q₁ : Path w₀ w₀ := ((q.subtypeMk hq).map e.continuous).cast hw.symm hw.symm
  obtain ⟨q₂, hq₂, h12⟩ := exists_homotopic_floor (w := w₀) rfl q₁
  have hmem : ∀ t, (e.symm (q₂ t) : M) ∈ range Ψ := fun t =>
    hr.symm.subset ⟨(e.symm (q₂ t)).2, (he _).2 (by rw [e.apply_symm_apply]; exact hq₂ t)⟩
  let Θ := (Ψ.continuous.isClosedEmbedding hi).isEmbedding.toHomeomorph
  have hv' : Θ.symm ⟨e.symm w₀, hv ▸ mem_range_self v⟩ = v :=
    Θ.symm_apply_eq.2 (Subtype.ext hv.symm)
  let p : Path v v :=
    { toFun := fun t => Θ.symm ⟨e.symm (q₂ t), hmem t⟩
      continuous_toFun := by fun_prop
      source' := by simp only [Path.source]; exact hv'
      target' := by simp only [Path.target]; exact hv' }
  have hp : ∀ t, Ψ (p t) = e.symm (q₂ t) := fun t =>
    congrArg Subtype.val (Θ.apply_symm_apply ⟨e.symm (q₂ t), hmem t⟩)
  have h3 : γ.Homotopic (p.map Ψ.continuous) := by
    refine hqγ.symm.trans ?_
    let f : C(handlebody 1, M) := ⟨fun z => (e.symm z : M), by fun_prop⟩
    exact Path.Homotopic.of_forall_eq (p' := q₁.map f.continuous) (q' := q₂.map f.continuous)
      (fun t => (congrArg Subtype.val (e.symm_apply_apply ⟨q t, hq t⟩)).symm) hp (h12.map f)
  refine h3.trans ?_
  let r : Path (b, a) v := (Path.prod (PathConnectedSpace.somePath b v.1)
    (PathConnectedSpace.somePath a v.2)).cast rfl rfl
  have h4 := hT ((r.trans p).trans r.symm)
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm] at h4
  have h5 := Path.Homotopic.Quotient.eq.2 h4
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_refl] at h5
  refine Path.Homotopic.Quotient.eq.1 ?_
  have h6 := congrArg (fun z => ((Path.Homotopic.Quotient.mk (r.map Ψ.continuous)).symm.trans
    z).trans (Path.Homotopic.Quotient.mk (r.map Ψ.continuous))) h5
  simp [← Path.Homotopic.Quotient.trans_assoc] at h6
  simpa [Path.Homotopic.Quotient.trans_assoc] using h6

end HandleCalculus

end
