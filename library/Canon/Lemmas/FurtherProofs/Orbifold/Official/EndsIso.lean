/-
Marked bifold bundles over bifolds with cylindrical ends which are isomorphic near each point.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.RegaugePieces
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceModel
import Canon.Lemmas.FurtherProofs.Orbifold.Official.UnitRatios

/-!
# Isomorphisms over bifolds with ends

Two marked bundles over a bifold of dimension four with cylindrical ends are isomorphic if they are
so near each point and over each end.  For the zeros of a section can be moved out along the ends.

## Main results

* `FurtherProofs.Orbifold.Official.mem_singularSet_iff`: the singular points of a bifold.
* `FurtherProofs.Orbifold.Official.BifoldEnds.exists_isBundleIso`: the theorem.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function InstantonWeb
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

/-- **The singular points** of the orbifold of a bifold are those of the bifold. -/
theorem mem_singularSet_iff {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
    {m : Bifold A} : m ∈ singularSet 𝓘(ℝ, Coord n) (Bifold A) ↔ m ∈ S := by
  rw [← not_iff_not, ← lift_mem_regular_iff_notMem]
  simp only [singularSet, mem_ofPred_eq, not_forall, not_not, exists_prop]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [LindelofSpace W] [T2Space W] {R U : Set W} {A : BifoldAtlas 4 I W R} {κ : Type*} [Finite κ]
  {g : BifoldMetric A} {P Q : BifoldBundle A} {N : κ → BifoldSlice} {ε ρ : κ → ℝ}

/-- **Marked bundles over bifolds with ends** are isomorphic if they are so near each point and over
the ends. -/
theorem BifoldEnds.exists_isBundleIso (D : BifoldEnds g Q N ε ρ) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) {B : FrameOneForm A} (hB : Q.IsConnection B)
    (hd : IsLocallyDouble 𝓘(ℝ, Coord 4) (Bifold A)) {L : SpinLift P U} {L' : SpinLift Q U}
    (hU : IsSlight 𝓘(ℝ, Coord 4)
      (proj ⁻¹' (U : Set (Bifold A)) : Set (Cover 𝓘(ℝ, Coord 4) (Bifold A)))ᶜ)
    {ι : Type*} {O : ι → Set W} (hO : ∀ i, IsOpen (O i)) (hOW : ∀ m, ∃ i, m ∈ O i)
    (hOe : ∀ e, ∃ i, D.collar e '' {p | ρ e < ε e * p.1} ⊆ O i) {τ : ι → FrameZeroForm A}
    (hτ : ∀ i, IsIsoOver P Q (O i) (τ i)) (h : ∀ i, L.IsCompatible L' (O i ∩ U) (τ i))
    (hC : ∀ m, ∃ C : Set W, IsPreconnected C ∧ m ∈ C ∧
      (∃ e, (C ∩ D.collar e '' {p | ρ e < ε e * p.1}).Nonempty) ∧ ∀ y ∈ C, y ∈ R ↔ m ∈ R) :
    ∃ σ, P.IsBundleIso Q σ ∧ L.IsCompatible L' U σ := by
  classical
  obtain ⟨u, hu, hs, h1⟩ := exists_units g ho hA hB (L := L) (L' := L') hU hO hOW hτ h
  set F := quaternionBundle g ho hA hB
  obtain ⟨G, hG, hm, V, hV, hVm, hb, -, -⟩ := F.exists_forall_isBundleMap
    (F' := fun e => (N e).quaternions.cylinder) (j := fun e => (D.isPiece e).map)
    (U := fun e => pieceTurn Q (D.index e))
    (fun e => (D.isPiece e).isIsometry ho hA (N e).isOriented (N e).convex_domain)
    (fun _ _ => InstantonKnot.Official.quaternionTurn_mul _)
    (fun e => (D.isPiece e).isCovered (D.isPullBack e) ho hA (N e).isOriented (N e).convex_domain
      hB (N e).isConnection) (fun _ _ h =>
        (D.disjoint h).mono (image_mono fun _ hp => hp.1) (image_mono fun _ hp => hp.1))
  choose b hb using hb
  set F₁ := F.regauge hG hm V hV hVm
  have hF : F₁.toMetricBundle.IsCovered F.toMetricBundle (.refl (Bifold A)) fun x => (V x).symm :=
    (F.isBundleMap_regauge hG hm hV hVm).isCovered
  have hF1 {s : Bifold A → ℍ[ℝ]} {x} (hs : F.IsSmoothAt s x) :
      F₁.IsSmoothAt (fun y => V y (s y)) x := hF.isFibreMap.isSmoothAt (x := x) (mem_univ x) hs
  have hF2 {s : Bifold A → ℍ[ℝ]} {x} (hs : F₁.IsSmoothAt s x) :
      F.IsSmoothAt (fun y => (V y).symm (s y)) x :=
    hF.symm.isFibreMap.isSmoothAt (x := x) (mem_univ x) hs
  have hu0 (i x) : u i x ≠ 0 := norm_ne_zero_iff.1 ((hu i x).trans_ne one_ne_zero)
  have hVi (i x) : V x (u i x)⁻¹ = (V x (u i x))⁻¹ := by
    have h2 (q : ℍ[ℝ]) (hq : q ≠ 0) : V x q ≠ 0 := (map_ne_zero_iff _ (V x).injective).2 hq
    have h3 : V x 1 = 1 := mul_right_cancel₀ (h2 1 one_ne_zero) (by rw [← hVm, one_mul, one_mul])
    exact eq_inv_of_mul_eq_one_left (by rw [← hVm, inv_mul_cancel₀ (hu0 i x), h3])
  -- the ends, with positive times
  choose k hk using hOe
  have hε (e) : ε e ≠ 0 := fun h => by simpa [h] using D.sign_mul_self e
  have hsq (e) (t : ℝ) : ε e * (ε e * t) = t := by rw [← mul_assoc, D.sign_mul_self, one_mul]
  let t (e : κ) : ℝ ≃ₜ ℝ := (Homeomorph.addRight (ρ e)).trans (Homeomorph.mulLeft₀ (ε e) (hε e))
  let j (e : κ) : OpenPartialHomeomorph (ℝ × (N e).Slice) (Bifold A) :=
    ((t e).toOpenPartialHomeomorph.prod (.refl (N e).Slice)).trans (D.isPiece e).map
  have hj (e) : (j e).source = {p | 0 < p.1} := by
    ext p
    refine ⟨fun h => ?_, fun h => ⟨⟨mem_univ _, mem_univ _⟩, ?_, mem_univ _⟩⟩
    · have h2 : ρ e < ε e * (ε e * (p.1 + ρ e)) := h.2.1
      rw [hsq] at h2
      exact pos_of_lt_add_left h2
    · show ρ e < ε e * (ε e * (p.1 + ρ e))
      rw [hsq]
      exact lt_add_of_pos_left _ h
  have hi (e) (Z : Set ℝ) : j e '' {p | p.1 ∈ Z} = D.collar e '' {p | ε e * p.1 - ρ e ∈ Z} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨(ε e * (p.1 + ρ e), p.2), ?_, rfl⟩
      rwa [mem_ofPred_eq, hsq, add_sub_cancel_right]
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨(ε e * p.1 - ρ e, p.2), hp, ?_⟩
      show D.collar e (ε e * (ε e * p.1 - ρ e + ρ e), p.2) = _
      rw [sub_add_cancel, hsq]
  have hjt (e) : (j e).target = D.collar e '' {p | ρ e < ε e * p.1} := by
    rw [← (j e).image_source_eq_target, hj]
    exact (hi e (Ioi 0)).trans (congrArg _ (Set.ext fun p => by simp))
  have hjd : Pairwise fun e e' => Disjoint (j e).target (j e').target := fun e e' h => by
    show Disjoint (j e).target (j e').target
    rw [hjt, hjt]
    exact D.disjoint h
  -- the isomorphisms over the ends
  let f₀ (x : Bifold A) : ℍ[ℝ] :=
    if h : ∃ e, x ∈ (j e).target then V x (u (k h.choose) x)⁻¹ else 1
  have hf₀ {e x} (hx : x ∈ (j e).target) : f₀ x = V x (u (k e) x)⁻¹ := by
    have h2 : ∃ e, x ∈ (j e).target := ⟨e, hx⟩
    rw [show f₀ x = _ from dif_pos h2, hjd.eq (not_disjoint_iff.2 ⟨x, h2.choose_spec, hx⟩)]
  obtain ⟨f, hf1, hf, -⟩ := F₁.exists_forall_norm_eq_one hd hO hOW (g := fun i x => V x (u i x))
    (fun i x => by rw [LinearIsometryEquiv.norm_map, hu]) (fun i l x hx =>
      (hF1 (hs i l x hx)).congr_of_eventuallyEq (.of_forall fun y => by
        beta_reduce
        rw [hVm, hVi])) (F' := fun e => (N e).quaternions) hj (fun e =>
      (((N e).quaternions.isIdentification_refl.isCovered.prod (τ := (t e).toOpenPartialHomeomorph)
        (contDiff_const.mul (contDiff_id.add contDiff_const)).contDiffOn
        ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn).trans
          (hb e).isCovered).congr fun _ _ => rfl) hjd
    (fun e => by
      have h2 := D.isClosed e (lt_add_one (ρ e))
      rwa [show {p : ℝ × (N e).Space | ρ e + 1 ≤ ε e * p.1} = {p | ε e * p.1 - ρ e ∈ Ici 1} from
        Set.ext fun p => by simp [le_sub_iff_add_le'], ← hi] at h2) (by
      have h2 := D.isCompact zero_le_one
      simp only [show ∀ e, {p : ℝ × (N e).Space | ρ e + 1 < ε e * p.1} =
        {p | ε e * p.1 - ρ e ∈ Ioi 1} from fun e => Set.ext fun p => by simp [lt_sub_iff_add_lt'],
          ← hi] at h2
      exact h2) (fun x => by
      obtain ⟨C, hC, hx, ⟨e, he⟩, h2⟩ := hC x
      exact ⟨C, hC, hx, ⟨e, hjt e ▸ he⟩, fun y hy =>
        mem_singularSet_iff.trans ((h2 y hy).trans mem_singularSet_iff.symm)⟩) (f₀ := f₀)
    (fun e p hp => by
      rw [hf₀ ((j e).map_source (hj e ▸ hp)), LinearIsometryEquiv.norm_map, norm_inv, hu, inv_one])
    fun i x hx ⟨e, he⟩ => by
      refine (hF1 (hs i (k e) x ⟨hx, hk e (hjt e ▸ he)⟩)).congr_of_eventuallyEq ?_
      filter_upwards [(j e).open_target.mem_nhds he] with y hy
      rw [hf₀ hy, hVm]
  refine h1 (fun x => (V x).symm (f x)) (fun x h => ?_) fun i x hx =>
    (hF2 (hf i x hx)).congr_of_eventuallyEq (.of_forall fun y => ?_)
  · have h2 := congrArg norm h
    rw [LinearIsometryEquiv.norm_map, hf1, norm_zero] at h2
    exact one_ne_zero h2
  · refine (V y).injective ?_
    simp [hVm]

end FurtherProofs.Orbifold.Official
