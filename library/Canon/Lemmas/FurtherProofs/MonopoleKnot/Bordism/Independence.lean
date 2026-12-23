/-
Different metrics and perturbations on one bordism have the same effect on homology.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.EndLosses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Homotopy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.ExistsRegular

/-!
# Regular families on one bordism

Two regular metrics and perturbations on a bordism with fixed ends are joined by a regular path.  So
their maps are homotopic.  They commute with the differentials and have the same effect on homology.

## Main results

* `FurtherProofs.MonopoleKnot.Bordism.exists_sub_eq_of_isRegularTo`: the homotopy for a path.
* `FurtherProofs.MonopoleKnot.Bordism.exists_sub_eq_of_isRegularOver`: the homotopy.
* `FurtherProofs.MonopoleKnot.Bordism.agreeOnHomology_of_isRegularOver`: homology.
* `FurtherProofs.MonopoleKnot.Bordism.boundary_comp_of_isRegularOver`: **maps of complexes**.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module MeasureTheory
open FurtherProofs.AdmissibleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.Bordism

open InstantonKnot

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {S : SpincBundle T} {W : S.Cobordism (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum}

/-- A map which is homotopic to a map of complexes is one. -/
private theorem comp_eq_comp {A B : Type*} [AddCommGroup A] [AddCommGroup B] [IsAddTorsionFree B]
    {d : Module.End ℤ A} {d' : Module.End ℤ B} {f f' K : A →ₗ[ℤ] B} {c : ℤ} (hd : d ∘ₗ d = 0)
    (hd' : d' ∘ₗ d' = 0) (h : f' - f = K ∘ₗ d + d' ∘ₗ K) (hc : c ≠ 0)
    (h' : -c • f' ∘ₗ d + c • d' ∘ₗ f' = 0) : d' ∘ₗ f = f ∘ₗ d := by
  have h1 : d' ∘ₗ f' = f' ∘ₗ d := by
    refine LinearMap.ext fun a => zsmul_right_injective hc ?_
    have h2 := LinearMap.congr_fun h' a
    simp only [LinearMap.add_apply, LinearMap.smul_apply, neg_smul, LinearMap.zero_apply] at h2
    exact (neg_add_eq_zero.1 h2).symm
  obtain rfl : f' - (K ∘ₗ d + d' ∘ₗ K) = f := by rw [← h, sub_sub_cancel]
  rw [LinearMap.comp_sub, LinearMap.sub_comp, h1, LinearMap.comp_add, LinearMap.add_comp,
    ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hd', LinearMap.comp_assoc d d K, hd,
    LinearMap.zero_comp, LinearMap.comp_zero, add_zero, zero_add]

variable (hE : finrank ℝ E = 4) {r d o₀} (σ : W.SignSystem r d o₀) {s s' : ℤ} {P P' : S.Family Unit}

include hE in
/-- **A regular path** gives a homotopy of the maps of its ends. -/
theorem exists_sub_eq_of_isRegularTo (h : P.IsCylindrical W) (h' : P'.IsCylindrical W)
    {R : S.Family (Unit × ℝ)} (hR : R.HasRegularEnds W fun _ _ => ())
    (h0 : ∀ᶠ m in 𝓝 ((), -1), R.AgreesAt m P ()) (h1 : ∀ᶠ m in 𝓝 ((), 1), R.AgreesAt m P' ())
    (hr : ∀ x, (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 1)
    (hloss : R.IsRegularOver W (fun _ _ => ()) {l | |l.2| < 1} 1 →
      HasLosses (σ.signs hR.toIsCylindrical) (fun _ _ => ()) {l | |l.2| < 1} s s') :
    ∃ (K : Chains N →ₗ[ℤ] Chains N') (t : ℤ), (t = 1 ∨ t = -1) ∧
      mapOfMatrix (entries (σ.signs h') (P'.problem fun _ _ => ()) univ) -
          mapOfMatrix (entries (σ.signs h) (P.problem fun _ _ => ()) univ) =
        t • (s • K ∘ₗ boundary N + s' • boundary N' ∘ₗ K) := by
  let Q (i : ℤˣ) : S.Family Unit := if i = 1 then P' else P
  have hQ (i : ℤˣ) : (Q i).IsCylindrical W := by
    simp only [Q]
    split_ifs
    exacts [h', h]
  have h2 (i : ℤˣ) : ∀ᶠ m in 𝓝 ((), ((i : ℤ) : ℝ)), R.AgreesAt m (Q i) m.1 := by
    rcases Int.units_eq_one_or i with rfl | rfl
    · simpa [Q] using h1
    · simpa [Q] using h0
  have h3 : {l : Unit × ℝ | |l.2| < 1} = {l | (0 : ℝ) + l.2 ^ 2 < 1} := by
    simp [sq_lt_one_iff_abs_lt_one]
  have h4 : IsCompact {l : Unit × ℝ | (0 : ℝ) + l.2 ^ 2 ≤ 2} := by
    refine (isCompact_univ.prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2))).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun l hl => ⟨trivial, ?_⟩
    have h4 : 0 + l.2 ^ 2 ≤ 2 := hl
    exact abs_le.1 (abs_le_of_sq_le_sq (by linarith) zero_le_two)
  rw [h3] at hloss
  exact exists_sub_eq (P := Q) (c := fun _ _ _ => ()) (f := fun _ => 0) hR
    (fun i _ => (h2 i).mono fun m hm => ⟨hm.1, hm.2, rfl⟩) hr contDiff_const h4
    (fun _ _ _ _ _ _ => .rfl) (o := σ.signs hR.toIsCylindrical) (o' := fun i => σ.signs (hQ i))
    hE (σ.isCoherent hR.toIsCylindrical).isInvariant
    (fun i => (σ.isCoherent (hQ i)).isInvariant)
    (fun _ => S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
    (fun i x _ _ hv hv' _ _ L =>
      σ.sign_eq hR.toIsCylindrical (hQ i) (h2 i).self_of_nhds x hv hv' L) hloss

variable {o₀ : ∀ {Y : FramedSlice} (N : Y.FloerData), N.toSliceDatum.Signs}
  (ho₀ : ∀ {Y : FramedSlice} (N : Y.FloerData), N.IsOfficial (o₀ N))
  (τ : W.SignSystem (Sum.elim Fin.val Fin.val) degree
    fun | .inl i => o₀ (N i) | .inr i => o₀ (N' i))
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ x ∈ U, 0 < W.time x)
  (h : P.IsOver W) (h' : P'.IsOver W) (hr : P.IsRegularOver W (fun _ _ => ()) univ 0)
include hE ho₀ hM h h' hr

/-- The homotopy if one of the families has no perturbations on inner necks. -/
private theorem exists_sub_eq_of_forall_neckTerm (hP' : ∀ m, ∃ k, P'.neckTerm m = W.endTerm k)
    (hr' : P'.IsRegularOver W (fun _ _ => ()) univ 0) : ∃ K : Chains N →ₗ[ℤ] Chains N',
      mapOfMatrix (entries (τ.signs h'.isCylindrical) (P'.problem fun _ _ => ()) univ) -
          mapOfMatrix (entries (τ.signs h.isCylindrical) (P.problem fun _ _ => ()) univ) =
        K ∘ₗ boundary N + boundary N' ∘ₗ K := by
  have h1 {P : S.Family Unit} (hr : P.IsRegularOver W (fun _ _ => ()) univ 0) x :
      (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0 :=
    (hr.isRegularTo x).mono fun z hz => ⟨hz, subset_closure (mem_univ z.1)⟩
  have hN := hr.hasRegularEnds.isRegular
  have hA {R : S.Family (Unit × ℝ)} : R.KeepsAllowed W :=
    SpincBundle.Family.keepsAllowed_of_eq_univ (Sum.rec (fun _ => rfl) fun _ => rfl)
  obtain ⟨R₀, hR₀, -, h2, h3⟩ := h.exists_path h' hP' () ()
  have hf : ContDiff ℝ ∞ fun l : Unit × ℝ => l.2 + 1 / 2 := by fun_prop
  obtain ⟨R, hR, h2, h3, h4⟩ := SpincBundle.Family.exists_regular_path (A := fun R => R.IsOver W)
    (fun hU hUc hV hUV hr => ((hR₀.comp hf).exists_isRegularTo hN hM (f := fun _ => ())
      contDiff_const (fun _ _ _ => ⟨0, rfl⟩) hU hUc hV hUV hr).imp fun _ h => ⟨h.1, h.2.2.2.2⟩)
    (fun z hz => (R₀.agreesAt_comp hf z).trans (h2 _ (by linarith)))
    (fun z hz => (R₀.agreesAt_comp hf z).trans (h3 _ (by linarith))) (h1 hr) (h1 hr')
  have h5 := hR.hasRegularEnds hN hA hr.hasRegularEnds.exists_lt_time
    (S.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const)
  obtain ⟨K, t, -, h6⟩ := exists_sub_eq_of_isRegularTo hE τ h.isCylindrical h'.isCylindrical h5 h2
    h3 h4 fun h => IsCoherent.hasLosses (τ.isCoherent h5.toIsCylindrical) ho₀ h hE
  refine ⟨(t * productSign Unit ℝ) • K, h6.trans ?_⟩
  simp [finrank_zero_of_subsingleton (M := Unit), mul_smul, LinearMap.smul_comp,
    LinearMap.comp_smul]

/-- **Two regular metrics and perturbations** have homotopic maps. -/
theorem exists_sub_eq_of_isRegularOver (hr' : P'.IsRegularOver W (fun _ _ => ()) univ 0) :
    ∃ K : Chains N →ₗ[ℤ] Chains N',
      mapOfMatrix (entries (τ.signs h'.isCylindrical) (P'.problem fun _ _ => ()) univ) -
          mapOfMatrix (entries (τ.signs h.isCylindrical) (P.problem fun _ _ => ()) univ) =
        K ∘ₗ boundary N + boundary N' ∘ₗ K := by
  obtain ⟨P₀, -, h₀, hr₀, hP₀, -⟩ := W.exists_isRegularOver hr.hasRegularEnds.isRegular
    (Sum.rec (fun _ => rfl) fun _ => rfl) hM 0
  obtain ⟨K, hK⟩ := exists_sub_eq_of_forall_neckTerm hE ho₀ τ hM h h₀ hr hP₀ hr₀
  obtain ⟨K', hK'⟩ := exists_sub_eq_of_forall_neckTerm hE ho₀ τ hM h' h₀ hr' hP₀ hr₀
  refine ⟨K - K', ?_⟩
  rw [← sub_sub_sub_cancel_left, hK, hK', LinearMap.sub_comp, LinearMap.comp_sub]
  abel

/-- **Two regular metrics and perturbations** have the same effect on homology. -/
theorem agreeOnHomology_of_isRegularOver (hr' : P'.IsRegularOver W (fun _ _ => ()) univ 0) :
    AgreeOnHomology (boundary N) (boundary N')
      (mapOfMatrix (entries (τ.signs h'.isCylindrical) (P'.problem fun _ _ => ()) univ))
      (mapOfMatrix (entries (τ.signs h.isCylindrical) (P.problem fun _ _ => ()) univ)) :=
  (exists_sub_eq_of_isRegularOver hE ho₀ τ hM h h' hr hr').elim fun _ hK =>
    agreeOnHomology_of_sub_eq (t := 1) (s := 1) (s' := 1) (by simpa using hK)

omit h' in
/-- **The map of a regular metric and perturbation** commutes with the differentials. -/
theorem boundary_comp_of_isRegularOver (hN : boundary N ∘ₗ boundary N = 0)
    (hN' : boundary N' ∘ₗ boundary N' = 0) :
    boundary N' ∘ₗ mapOfMatrix (entries (τ.signs h.isCylindrical) (P.problem fun _ _ => ()) univ) =
      mapOfMatrix (entries (τ.signs h.isCylindrical) (P.problem fun _ _ => ()) univ) ∘ₗ
        boundary N := by
  obtain ⟨P₁, -, h₁, hr₁, hP₁, -⟩ := W.exists_isRegularOver hr.hasRegularEnds.isRegular
    (Sum.rec (fun _ => rfl) fun _ => rfl) hM 1
  obtain ⟨K, hK⟩ := exists_sub_eq_of_forall_neckTerm hE ho₀ τ hM h h₁ hr hP₁
    { hr₁ with isRegularTo := fun x z hz L hL hF hd => hr₁.isRegularTo x z hz L hL hF (by omega) }
  have h2 : {l : Unit | (-1 : ℝ) < 0} = univ := by simp
  have h3 := HasLosses.boundary_comp (φ := fun _ => -1) (c := 1) hE hr₁.hasRegularEnds
    (τ.isCoherent h₁.isCylindrical).isInvariant contDiff_const one_pos
    (isCompact_univ.of_isClosed_subset (isClosed_le continuous_const continuous_const)
      (subset_univ _))
    (fun x => (hr₁.isRegularTo x).mono fun z hz => ⟨hz.1, subset_closure (mem_univ z.1)⟩)
    (h2.symm ▸ IsCoherent.hasLosses (τ.isCoherent h₁.isCylindrical) ho₀ hr₁ hE)
    fun x z hz d hd hz' => by norm_num
  have h4 : productSign Unit ℝ ≠ 0 := left_ne_zero_of_mul_eq_one productSign_mul_self
  refine comp_eq_comp hN hN' hK h4 ?_
  simpa [finrank_zero_of_subsingleton (M := Unit)] using h3

end FurtherProofs.MonopoleKnot.Bordism
