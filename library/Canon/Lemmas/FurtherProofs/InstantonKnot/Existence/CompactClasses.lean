/-
Sets of connections that are compact up to isomorphisms of the marked bundle.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.GaugeAnalysis.CritFinite.IsolationCompatible
import Canon.Lemmas.GaugeAnalysis.Marking.Transport
import Canon.Lemmas.GaugeAnalysis.WebValueGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.Separation

/-!
# Compact sets of classes of connections

A set of connections is compact up to isomorphisms of the marked bundle if the classes of each
ultrafilter on it tend uniformly to the class of a member.  So what holds near each member with some
radius holds with one radius near all of them, and finitely many loops separate a connection without
parallel section from all members if none of them is in its class.

## Main definitions

* `FurtherProofs.InstantonKnot.IsCompactUpToIso g L Γ`: compactness.
* `FurtherProofs.InstantonKnot.VanishesNear g L Γ D`: the cylinder function of `D` vanishes near
  the members of `Γ`.

## Main results

* `FurtherProofs.InstantonKnot.IsCompactUpToIso.exists_eval_eq_zero`: one radius.
* `FurtherProofs.InstantonKnot.IsCompactUpToIso.exists_loops`: loops separate.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter TopologicalSpace InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.InstantonClosed (IsFlatPath curveTransport)
open InstantonFloer.Admissible (IsTransverseCurve)
open InstantonFloer.Closed (OrientedFrame)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Cylinder functions are invariant under automorphisms. -/
theorem eval_carriedForm {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
    [IsManifold (𝓡 3) ∞ M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A}
    {U w : Set M} {L : SpinLift P (U \ (∅ ∪ w))} {B : FrameOneForm A} (hB : P.IsConnection B)
    {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ ∧ L.IsCompatible L (U \ (∅ ∪ w)) τ)
    (D : CylinderDatum A U w) : D.eval L (carriedForm τ B) = D.eval L B :=
  (eval_eq_of_isBundleIso hτ.1 (carries_carriedForm hτ.1) hB (isConnection_carriedForm hτ.1 hB)
    (MarkedExamples.isOpen_range L) hτ.2 fun _ hk t _ hy => marked_mem D hk hy t).symm

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A}
  {g : BifoldMetric A} {w : Set M} {L : SpinLift P (univ \ (∅ ∪ w))} {Γ : Set (FrameOneForm A)}

/-- The one-form has at most the given size. -/
def IsWithin (g : BifoldMetric A) (ε : ℝ) (b : FrameOneForm A) : Prop :=
  ∀ i, ∀ x ∈ A.domain i, ∀ c : EuclideanSpace ℝ (Fin 3),
    ∑ μ, ∑ ν, g.gram i x μ ν * c μ * c ν ≤ 1 → ‖∑ μ, c μ • b i x μ‖ ≤ ε

omit [IsManifold (𝓡 3) ∞ M] in
/-- The triangle inequality, up to an isomorphism. -/
theorem IsWithin.carried {τ : FrameZeroForm A} (hτ : ∀ i, ∀ x ∈ A.domain i, IsRotation (τ i x))
    {B β γ : FrameOneForm A} {ε δ : ℝ} (h : IsWithin g ε (carriedForm τ β - γ))
    (h' : IsWithin g δ (B - β)) : IsWithin g (ε + δ) (carriedForm τ B - γ) := by
  intro i x hx c hc
  have h1 : ∑ μ, c μ • (carriedForm τ B - γ) i x μ =
      ∑ μ, c μ • (carriedForm τ β - γ) i x μ +
        ∑ μ, c μ • (τ i x * (B - β) i x μ * star (τ i x)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [← smul_add]
    congr 1
    simp only [carriedForm, Pi.sub_apply, if_pos hx, sub_mul, mul_sub]
    abel
  have h2 : ‖∑ μ, c μ • (B - β) i x μ‖ = ‖∑ μ, c μ • (τ i x * (B - β) i x μ * star (τ i x))‖ := by
    refine norm_eq_of_conj (hτ i x hx) ?_
    simp only [Finset.mul_sum, Finset.sum_mul, smul_mul_end3, mul_smul_end3, mul_assoc,
      (hτ i x hx).1, mul_one]
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add (h i x hx c hc) (h2 ▸ h' i x hx c hc))

/-- The cylinder function vanishes uniformly near each connection of a set. -/
def VanishesNear (g : BifoldMetric A) (L : SpinLift P (univ \ (∅ ∪ w))) (Γ : Set (FrameOneForm A))
    (D : CylinderDatum A univ w) : Prop :=
  ∀ γ ∈ Γ, ∃ ε > 0, ∀ B, P.IsConnection B → IsWithin g ε (B - γ) → D.eval L B = 0

/-- A set of connections is compact up to isomorphisms of the marked bundle. -/
def IsCompactUpToIso (g : BifoldMetric A) (L : SpinLift P (univ \ (∅ ∪ w)))
    (Γ : Set (FrameOneForm A)) : Prop :=
  ∀ l : Ultrafilter (FrameOneForm A), Γ ∈ l → ∃ γ ∈ Γ, ∀ ε > 0,
    ∀ᶠ B in (l : Filter (FrameOneForm A)), ∃ τ, P.IsBundleIso P τ ∧
      L.IsCompatible L (univ \ (∅ ∪ w)) τ ∧ IsWithin g ε (carriedForm τ B - γ)

omit [IsManifold (𝓡 3) ∞ M] in
/-- Finite sets of connections are compact. -/
theorem isCompactUpToIso_of_finite (hΓ : Γ.Finite) : IsCompactUpToIso g L Γ := by
  intro l hl
  obtain ⟨γ, hγ, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem hΓ hl
  refine ⟨γ, hγ, fun ε hε => eventually_pure.2 ⟨fun _ _ => 1, BifoldConnection.isBundleIso_refl P,
    BifoldConnection.isCompatible_refl L, fun i x hx c _ => ?_⟩⟩
  have h : (carriedForm (fun _ _ => 1) γ - γ) i x = 0 := funext fun μ => by
    simp [carriedForm, hx, pderiv]
  simpa [h] using hε.le

namespace IsCompactUpToIso

omit [IsManifold (𝓡 3) ∞ M] in
/-- Finitely many balls meet all classes of a compact set. -/
theorem exists_finset (hΓ : IsCompactUpToIso g L Γ) {ε : FrameOneForm A → ℝ}
    (hε : ∀ γ ∈ Γ, 0 < ε γ) :
    ∃ C : Finset (FrameOneForm A), (C : Set (FrameOneForm A)) ⊆ Γ ∧ ∀ B ∈ Γ, ∃ γ ∈ C, ∃ τ,
      P.IsBundleIso P τ ∧ L.IsCompatible L (univ \ (∅ ∪ w)) τ ∧
        IsWithin g (ε γ) (carriedForm τ B - γ) := by
  classical
  by_contra! hcon
  let s (γ : FrameOneForm A) : Set (FrameOneForm A) := {B | ∃ τ, P.IsBundleIso P τ ∧
    L.IsCompatible L (univ \ (∅ ∪ w)) τ ∧ IsWithin g (ε γ) (carriedForm τ B - γ)}
  obtain ⟨l, hl⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty
    ((fun γ => Γ \ s γ) '' Γ) fun T hT => by
      obtain ⟨C, hC, rfl⟩ := Finset.subset_set_image_iff.1 hT
      obtain ⟨B, hB, h⟩ := hcon C hC
      refine ⟨B, mem_sInter.2 fun t ht => ?_⟩
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
      exact ⟨hB, fun ⟨τ, h1, h2, h3⟩ => h γ hγ τ h1 h2 h3⟩
  obtain ⟨B, hB, -⟩ := hcon ∅ (by simp)
  obtain ⟨γ, hγ, h⟩ := hΓ l (mem_of_superset (hl (mem_image_of_mem _ hB)) sdiff_subset)
  obtain ⟨B', h1, h2⟩ := ((h (ε γ) (hε γ hγ)).and (hl (mem_image_of_mem _ hγ))).exists
  exact h2.2 h1

/-- **One radius.**  Cylinder functions which vanish at last near each member of a compact set
vanish at last near all members, with one radius. -/
theorem exists_eval_eq_zero (hΓ : IsCompactUpToIso g L Γ) {ι : Type*} {l : Filter ι}
    {D : ι → CylinderDatum A univ w} (hD : ∀ γ ∈ Γ, ∃ ε > 0, ∀ᶠ n in l, ∀ B, P.IsConnection B →
      IsWithin g ε (B - γ) → (D n).eval L B = 0) :
    ∃ ε > 0, ∀ᶠ n in l, ∀ γ ∈ Γ, ∀ B, P.IsConnection B → IsWithin g ε (B - γ) →
      (D n).eval L B = 0 := by
  choose! ε hε h using hD
  obtain ⟨C, hC, hCΓ⟩ := hΓ.exists_finset fun γ hγ => half_pos (hε γ hγ)
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ γ ∈ C, r ≤ ε γ / 2 := (eventually_all_finset C).2 fun γ hγ =>
    nhdsWithin_le_nhds (ge_mem_nhds (half_pos (hε γ (hC hγ))))
  obtain ⟨r, hr, hr0⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨r, hr0, ((eventually_all_finset C).2 fun γ hγ => h γ (hC hγ)).mono
    fun n hn β hβ B hB hBβ => ?_⟩
  obtain ⟨γ, hγ, τ, hτ, hL, hτγ⟩ := hCΓ β hβ
  rw [← eval_carriedForm hB ⟨hτ, hL⟩]
  refine hn γ hγ _ (isConnection_carriedForm hτ hB) fun i x hx c hc =>
    (hτγ.carried hτ.2.1 hBβ i x hx c hc).trans ?_
  linarith [hr γ hγ]

section Loops

variable [T2Space M] [CompactSpace M] [ConnectedSpace M] {θ : M → ℂ}
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) (hw : IsClosed w)
  {L : SpinLift P (offCurve hw)} (σ : LiftFrame L)

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Transports round a loop depend on the connection with a Lipschitz constant. -/
private theorem exists_norm_curveTransport_sub_le {c : ℝ → offCurve hw}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) : ∃ K, 0 ≤ K ∧ ∀ F F' : InstantonFloer.Closed.Form _,
      InstantonFloer.Closed.IsConnection F → InstantonFloer.Closed.IsConnection F' → ∀ r : ℝ,
        (∀ a u, ‖(F - F') a u‖ ≤ r) → ‖curveTransport (openFrame e _) F' c 1 -
          curveTransport (openFrame e _) F c 1‖ ≤ K * r := by
  obtain ⟨K, hK0, hK⟩ := FarTopology.InstantonClosed.exists_norm_alongCurve_le (openFrame e _) hc
  refine ⟨K, hK0, fun F F' hF hF' r hr => ?_⟩
  refine (FarTopology.InstantonClosed.norm_curveTransport_sub_form_le (openFrame e _) hc hF hF'
    zero_le_one).trans ((Real.le_norm_self _).trans
      ((intervalIntegral.norm_integral_le_of_norm_le_const (C := K * r) fun s hs => ?_).trans_eq
        (by simp)))
  rw [uIoc_of_le zero_le_one] at hs
  rw [norm_norm, show InstantonFloer.Closed.alongCurve (openFrame e _) F c s -
    InstantonFloer.Closed.alongCurve (openFrame e _) F' c s =
      InstantonFloer.Closed.alongCurve (openFrame e _) (F - F') c s by
        simp [InstantonFloer.Closed.alongCurve, smul_sub, Finset.sum_sub_distrib]]
  exact hK _ _ hr s ⟨hs.1.le, hs.2⟩

omit [ConnectedSpace M] in
/-- The real part of the transport round a loop depends only on the class of the connection. -/
private theorem re_curveTransport_carriedForm {τ : FrameZeroForm A} (hτ : P.IsBundleIso P τ)
    (hL : L.IsCompatible L (univ \ (∅ ∪ w)) τ) {B : FrameOneForm A} (hB : P.IsConnection B)
    {x₀ : offCurve hw} {c : ℝ → offCurve hw} (hc : IsFlatPath x₀ x₀ c) :
    (curveTransport (openFrame e _) (σ.form e (carriedForm τ B)) c 1).re =
      (curveTransport (openFrame e _) (σ.form e B) c 1).re := by
  by_contra hne
  obtain ⟨h, hh, hinv, h0, h1⟩ := exists_invariant_separating (ι := Fin 1)
    (fun _ => curveTransport (openFrame e _) (σ.form e B) c 1)
    (fun _ _ => curveTransport (openFrame e _) (σ.form e (carriedForm τ B)) c 1) fun _ => hne
  obtain ⟨D, -, -, -, hD⟩ := exists_seq_cylinderDatum e σ (c := fun _ : Fin 1 => c) (fun _ => hc)
    hh hinv
  have hr (B' : FrameOneForm A) {ε : ℝ} (hε : 0 < ε) (a u) : ‖σ.read e (B' - B') a u‖ ≤ ε := by
    simpa [LiftFrame.read, ← FarTopology.Excision.ParallelFrame.spinCLM_apply] using hε.le
  obtain ⟨ε, hε, h2⟩ := hD B hB h0
  obtain ⟨ε', hε', h3⟩ := hD _ (isConnection_carriedForm hτ hB) (h1 0)
  obtain ⟨n, h2, h3⟩ := (h2.and h3).exists
  have h4 := h3 _ (isConnection_carriedForm hτ hB) (hr _ hε')
  rw [eval_carriedForm hB ⟨hτ, hL⟩, h2 B hB (hr B hε)] at h4
  exact zero_ne_one h4

/-- **Finitely many loops separate** a connection without parallel section from a compact set of
connections in other classes. -/
theorem exists_loops (hwθ : IsTransverseCurve (𝓡 3) θ w) (hΓ : IsCompactUpToIso g L Γ)
    (hΓ' : ∀ γ ∈ Γ, P.IsConnection γ) {B : FrameOneForm A} (hB : P.IsConnection B)
    (hirr : HasNoParallel P B) (hne : ∀ γ ∈ Γ, ∀ τ, P.IsBundleIso P τ →
      L.IsCompatible L (univ \ (∅ ∪ w)) τ → ¬ Carries τ B γ) (x₀ : offCurve hw) :
    ∃ (n : ℕ) (c : Fin n → ℝ → offCurve hw), (∀ j, IsFlatPath x₀ x₀ (c j)) ∧ ∃ η > 0, ∀ γ ∈ Γ,
      η ≤ ∑ j, ((curveTransport (openFrame e _) (σ.form e γ) (c j) 1).re -
        (curveTransport (openFrame e _) (σ.form e B) (c j) 1).re) ^ 2 := by
  have : Inhabited (offCurve hw) := ⟨x₀⟩
  choose! c hc hcne using fun γ hγ =>
    exists_re_curveTransport_ne e hw hwθ σ hB hirr (hΓ' γ hγ) (hne γ hγ) x₀
  let T (B' : FrameOneForm A) (γ : FrameOneForm A) : ℝ :=
    (curveTransport (openFrame e _) (σ.form e B') (c γ) 1).re
  obtain ⟨K, hK, hread⟩ := exists_norm_read_le_of_gram e (U := offCurve hw) (L := L) σ g
  have hnear (γ) (hγ : γ ∈ Γ) : ∃ ε > 0, ∀ B', P.IsConnection B' → IsWithin g ε (B' - γ) →
      |T γ γ - T B γ| / 2 ≤ |T B' γ - T B γ| := by
    obtain ⟨K', hK', h⟩ := exists_norm_curveTransport_sub_le e hw (hc γ hγ).1
    have hd : 0 < |T γ γ - T B γ| := abs_pos.2 (sub_ne_zero.2 (hcne γ hγ))
    refine ⟨|T γ γ - T B γ| / 2 / (K' * K + 1), by positivity, fun B' hB' hB'γ => ?_⟩
    have h1 := h _ _ (isConnection_form e σ hB') (isConnection_form e σ (hΓ' γ hγ)) _ fun a u => by
      have h2 := σ.form_add_smul e γ (B' - γ) 1
      rw [one_smul, add_sub_cancel, one_smul] at h2
      rw [h2, add_sub_cancel_left]
      exact hread _ (isOneForm_sub hB' (hΓ' γ hγ)) _ (by positivity) hB'γ a u
    have h3 : |T γ γ - T B' γ| ≤ |T γ γ - T B γ| / 2 := by
      have h3 (q : ℍ[ℝ]) : |q.re| ≤ ‖q‖ := by
        simpa [Quaternion.inner_def] using abs_real_inner_le_norm q 1
      refine (h3 (_ - _)).trans (h1.trans ?_)
      rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    linarith [abs_sub_le (T γ γ) (T B' γ) (T B γ)]
  choose! ε hε hnear using hnear
  obtain ⟨C, hC, hCΓ⟩ := hΓ.exists_finset hε
  obtain ⟨η, hη, h1⟩ : ∃ η > 0, ∀ γ ∈ C, η ≤ (|T γ γ - T B γ| / 2) ^ 2 := by
    have h2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ γ ∈ C, η ≤ (|T γ γ - T B γ| / 2) ^ 2 :=
      (eventually_all_finset C).2 fun γ hγ => nhdsWithin_le_nhds (ge_mem_nhds (by
        have := abs_pos.2 (sub_ne_zero.2 (hcne γ (hC hγ)))
        positivity))
    exact (h2.and self_mem_nhdsWithin).exists.imp fun η h => ⟨h.2, h.1⟩
  refine ⟨C.card, fun j => c (C.equivFin.symm j), fun j => hc _ (hC (C.equivFin.symm j).2), η, hη,
    fun β hβ => ?_⟩
  obtain ⟨γ, hγ, τ, hτ, hL, h2⟩ := hCΓ β hβ
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (C.equivFin ⟨γ, hγ⟩)))
  change η ≤ (T β (C.equivFin.symm (C.equivFin ⟨γ, hγ⟩)) -
    T B (C.equivFin.symm (C.equivFin ⟨γ, hγ⟩))) ^ 2
  rw [Equiv.symm_apply_apply, ← sq_abs]
  refine (h1 γ hγ).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have h3 := hnear γ (hC hγ) _ (isConnection_carriedForm hτ (hΓ' β hβ)) h2
  simp only [T] at h3
  rwa [re_curveTransport_carriedForm e hw σ hτ hL (hΓ' β hβ) (hc γ (hC hγ))] at h3

end Loops

end IsCompactUpToIso

end FurtherProofs.InstantonKnot
