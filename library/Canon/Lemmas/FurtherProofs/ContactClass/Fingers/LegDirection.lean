/-
The legs of a leg flow have constant directions.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Slabs.Orbit

/-!
# The direction of a leg

In the coordinates of a page of an open book a leg runs in one direction, as long as the leg flow
follows the Liouville field.

Route: off the binding the coordinates of the page are regular, because they keep the orientation.
So they carry the leg to an orbit of the Liouville field of the disc with bands.

## Main results

* `FurtherProofs.ContactClass.surjective_mfderiv_coord`: the coordinates of a page are regular.
* `FurtherProofs.ContactClass.IsLegFlow.exists_hasDirection`: the direction of a leg is constant.
-/

open Set Function Filter Topology Complex Module ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

/-- Two independent vectors and a vector off their plane are a positive basis, up to the sign of the
first. -/
theorem exists_orientation_eq (τ : _root_.Orientation ℝ Space3 (Fin (finrank ℝ Space3)))
    {θ : Space3 →ₗ[ℝ] ℝ} {a b u : Space3} (h : LinearIndependent ℝ ![a, b]) (ha : θ a = 0)
    (hb : θ b = 0) (hu : θ u ≠ 0) : ∃ c : Basis (Fin (finrank ℝ Space3)) ℝ Space3,
      c.orientation = τ ∧ (c (finCongr finrank_euclideanSpace_fin.symm 0) = a ∨
        c (finCongr finrank_euclideanSpace_fin.symm 0) = -a) ∧
      c (finCongr finrank_euclideanSpace_fin.symm 1) = b ∧
      c (finCongr finrank_euclideanSpace_fin.symm 2) = u := by
  have hli := h.finSnoc (x := u) fun hs => hu <| by
    refine LinearMap.mem_ker.1 (Submodule.span_le.2 ?_ hs)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [ha, hb]
  let c : Basis (Fin (finrank ℝ Space3)) ℝ Space3 :=
    (basisOfLinearIndependentOfCardEqFinrank hli (by simp)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)
  have hc : ∀ i, c (finCongr finrank_euclideanSpace_fin.symm i) =
      (Fin.snoc ![a, b] u : Fin 3 → Space3) i := fun i => by simp [c]
  by_cases h' : c.orientation = τ
  · exact ⟨c, h', Or.inl (hc 0), hc 1, hc 2⟩
  · refine ⟨c.unitsSMul (update 1 (finCongr finrank_euclideanSpace_fin.symm 0) (-1)), ?_, Or.inr ?_,
      ?_, ?_⟩
    · rw [Basis.orientation_neg_single]
      exact ((c.orientation_ne_iff_eq_neg τ).1 (Ne.symm h')).symm
    · rw [Basis.unitsSMul_apply, update_self, hc, Units.neg_smul, one_smul]
      rfl
    · rw [Basis.unitsSMul_apply, update_of_ne (by simp [Fin.ext_iff]), hc, Pi.one_apply, one_smul]
      rfl
    · rw [Basis.unitsSMul_apply, update_of_ne (by simp [Fin.ext_iff]), hc, Pi.one_apply, one_smul]
      rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace 2) P] {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type}
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}

/-- Off the binding the coordinates of a page are regular. -/
theorem surjective_mfderiv_coord (h : IsBookPage o π T H j B lam φ) {p : P}
    (hp : j p ∉ ⋃ i, range (L i)) : Surjective (mfderiv (𝓡∂ 2) (𝓡 2) φ p) := by
  have hx := h.isOpenBook.1 _ hp
  have hj := h.contMDiff_page.mdifferentiableAt (x := p) (by simp)
  -- the angle is constant on the page
  have hπ : ∀ a, dC π (j p) (mfderiv (𝓡∂ 2) (𝓡 3) j p a) = 0 := fun a => by
    have he : π ∘ j =ᶠ[𝓝 p] fun _ => -1 := by
      filter_upwards [hj.continuousAt.eventually (L.isClosed_carrier.isOpen_compl.mem_nhds hp)]
        with q hq
      exact (h.range_page ▸ mem_range_self q : j q ∈ _ ∪ {x | π x = -1}).resolve_left hq
    have h1 := mfderiv_comp_apply p (hx.1.mdifferentiableAt (by simp)) hj a
    rw [he.mfderiv_eq, mfderiv_const] at h1
    exact h1.symm
  -- the pages turn forward
  obtain ⟨u, hu⟩ : ∃ u, 0 < (conj (π (j p)) * dC π (j p) u).im := by
    have h1 := mfderiv_comp_apply (g := π) (f := fun t => H t (j p)) (0 : ℝ)
      (by rw [h.turn_zero]; exact hx.1.mdifferentiableAt (by simp))
      ((h.contMDiff_turn.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp))
      (1 : ℝ)
    have h2 : HasDerivAt (π ∘ fun t => H t (j p)) (I * π (j p)) 0 := by
      rw [show π ∘ (fun t => H t (j p)) = fun t : ℝ => exp (t * I) * π (j p) from
        funext fun t => h.angle_turn t _ hp]
      simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).cexp.mul_const (π (j p))
    have h3 : ∀ {x : M} (_ : x = j p) (w : Space3),
        (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x w) = dC π (j p) w := by
      rintro _ rfl w
      rfl
    rw [mfderiv_eq_fderiv] at h1
    have h4 := (h3 (h.turn_zero (j p)) _).symm.trans (h1.symm.trans h2.deriv)
    have h5 : (conj (π (j p)) * (I * π (j p))).im = 1 := by
      rw [mul_left_comm, conj_mul', hx.2.1]
      simp
    exact ⟨_, one_pos.trans_eq
      (h5.symm.trans (congrArg (fun z => (conj (π (j p)) * z).im) h4.symm))⟩
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] Space3 := mfderiv (𝓡∂ 2) (𝓡 3) j p
  let D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡∂ 2) (𝓡 2) φ p
  let θ : Space3 →ₗ[ℝ] ℝ := imLm.comp ((LinearMap.mulLeft ℝ (conj (π (j p)))).comp
    (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π (j p)).toLinearMap)
  have hθ : ∀ a, θ (J a) = 0 := fun a =>
    (congrArg (fun z => (conj (π (j p)) * z).im) (hπ a)).trans (by simp)
  refine (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1
    ((injective_iff_map_eq_zero _).2 fun a ha => ?_)
  by_contra h0
  obtain ⟨b, hb⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) (by simp) h0
  have hli : LinearIndependent ℝ ![J a, J b] :=
    LinearIndependent.pair_iff.2 fun r t hrt => LinearIndependent.pair_iff.1 hb r t
      (h.injective_mfderiv_page p
        (show J _ = J 0 by rw [map_add, map_smul, map_smul, hrt, map_zero]))
  obtain ⟨c, hc, hca, hcb, hcu⟩ := exists_orientation_eq (o.toFun (j p)) hli (hθ a) (hθ b) hu.ne'
  obtain ⟨a', ha', h1⟩ : ∃ a', D a' = 0 ∧ frame (x := j p) c 0 = J a' :=
    hca.elim (fun h => ⟨a, ha, h⟩) fun h => ⟨-a, (map_neg D a).trans (neg_eq_zero.2 ha),
      h.trans (map_neg J a).symm⟩
  exact (h.extDeriv_pos p hp a' b c hc h1 hcb (hu.trans_eq (congrArg θ hcu.symm))).ne'
    (ContinuousAlternatingMap.map_coord_zero _ 0 ha')

/-- **The direction of a leg is constant**, and its size grows. -/
theorem IsLegFlow.exists_hasDirection {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M}
    {S : Set M} {r c : ℝ} (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (h : IsBookPage o π T H j B lam φ) {p p' : P} {s y v : ℝ} (hs : 0 ≤ s) (hp : j p ∈ S)
    (hp' : j p' ∈ S) (hpp : Φ s (j p) = j p') (hd : HasDirection B (φ p) y v) :
    ∃ y' v' : ℝ, HasDirection B (φ p') y' v' ∧ (y : Real.Angle) = y' ∧ v ≤ v' ∧
      (v' = v → s = 0) := by
  have hoff : ∀ q, j q ∈ S → j q ∉ ⋃ i, range (L i) := fun q hq hb => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hb
    have := hΦ.lt_norm i (t, 0) (by rwa [T.core i t, ht])
    rw [norm_zero] at this
    exact this.not_gt hΦ.radius_pos
  have hpage := fun σ => hΦ.page σ (j p) (hoff p hp)
    ((h.range_page ▸ mem_range_self p : j p ∈ _ ∪ {x | π x = -1}).resolve_left (hoff p hp))
  -- the leg in the page
  choose x hx using fun σ => (h.range_page ▸ Or.inr (hpage σ).2 : Φ σ (j p) ∈ range j)
  have hxj : j ∘ x = fun σ => Φ σ (j p) := funext hx
  have hxs : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ x := contMDiffOn_univ.1 <| h.lift_page <| by
    rw [hxj]
    exact (hΦ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)).contMDiffOn
  have hmem : ∀ σ ∈ Icc 0 s, j (x σ) ∈ S := fun σ hσ => by
    rw [hx]
    refine hΦ.mem_of_flow (s - σ) (sub_nonneg.2 hσ.2) _ (hpage σ).1 (hpage σ).2 ?_
    rwa [← hΦ.add, sub_add_cancel, hpp]
  have heq : ∀ σ ∈ Icc 0 s, ∀ w : TangentSpace (𝓡 2) (φ (x σ)),
      Manifold.extDeriv (𝓡 2) lam (φ (x σ)) ![mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (φ ∘ x) σ (1 : ℝ), w] =
        c * lam (φ (x σ)) ![w] := fun σ hσ w => by
    obtain ⟨b, hb, hbw⟩ := hΦ.liouville (x σ) (hmem σ hσ)
    obtain ⟨w, rfl⟩ := surjective_mfderiv_coord h (hoff _ (hmem σ hσ)) w
    have h1 := mfderiv_comp_apply σ (h.contMDiff_page.mdifferentiableAt (by simp))
      (hxs.mdifferentiableAt (by simp)) (1 : ℝ)
    have h2 := (hΦ.isMIntegralCurve (j p) σ).mfderiv
    rw [← hxj] at h2
    have h3 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) x σ (1 : ℝ) = b := h.injective_mfderiv_page _ <|
      h1.symm.trans ((congrArg (fun D : ℝ →L[ℝ] Space3 => D 1) h2).trans
        ((one_smul ℝ _).trans hb.symm))
    rw [← hbw w, ← h3]
    exact congrArg (fun u : EuclideanSpace ℝ (Fin 2) => Manifold.extDeriv (𝓡 2) lam (φ (x σ))
      ![u, mfderiv (𝓡∂ 2) (𝓡 2) φ (x σ) w]) (mfderiv_comp_apply σ
        (h.contMDiff_coord.mdifferentiableAt (by simp)) (hxs.mdifferentiableAt (by simp)) (1 : ℝ))
  obtain ⟨y', hy, hd'⟩ := exists_hasDirection_of_field (γ := φ ∘ x) (c := c) h.isLiouville
    (h.contMDiff_coord.comp hxs) hs (fun σ _ => h.range_coord.subset (mem_range_self _)) heq
    (y := y) (v := v) (by rwa [comp_apply, h.injective_page ((hx 0).trans (hΦ.zero _))])
  have hv : 0 < v := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := hd
    exact exitSize_pos _
  rw [comp_apply, h.injective_page ((hx s).trans hpp)] at hd'
  refine ⟨y', _, hd', hy, le_mul_of_one_le_right hv.le
    (Real.one_le_exp (mul_nonneg hΦ.factor_pos.le hs)), fun h1 => ?_⟩
  have h2 := (mul_eq_left₀ hv.ne').1 h1
  exact (mul_eq_zero.1 ((Real.exp_eq_one_iff _).1 h2)).resolve_left hΦ.factor_pos.ne'

end FurtherProofs.ContactClass
