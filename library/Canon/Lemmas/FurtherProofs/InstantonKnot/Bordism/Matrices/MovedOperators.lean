/-
Surfaces and points may be moved through bordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.EndMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Losses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Invariance
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.OperatorLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.SmoothData

/-!
# Operators on the ends of a bordism

The operators of surfaces and of a point on the instanton complexes of the ends are integrals of
closed forms over trajectories.  If a sum of these forms is exact on a bordism, then the sum of the
products of its matrix with the operators is homotopic to zero, by Stokes' theorem.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.IsMatrix.sum_endMap_mem_range`: exact sums of forms.
* `FurtherProofs.InstantonKnot.Bordism.IsMatrix.isNullHomotopic_surfaceMatrix`: surfaces.
* `FurtherProofs.InstantonKnot.Bordism.IsMatrix.isNullHomotopic_pointMatrix`: points.
-/

open Function Set Filter Module
open scoped Quaternion
open FurtherProofs.PropertyP (FormSpace IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {X : Bordism N N'}

/-- The ends of a model meet the same components as those of the bordism. -/
theorem Model.exists_mem_target (m : X.Model) {e : ι ⊕ κ} {z : X.Space} (hz : z ∈ X.target e) :
    ∃ y ∈ (m.ends.endAt e).map.target, y ∈ connectedComponent z := by
  have key {Y : Type} [TopologicalSpace Y] (φ : OpenPartialHomeomorph (ℝ × Y) X.Space) {s : Set ℝ}
      (hs : IsPreconnected s) (hφ : φ.source = {p | p.1 ∈ s}) (hz : z ∈ φ.target) {t : ℝ}
      (ht : t ∈ s) : ∃ y, φ (t, y) ∈ connectedComponent z := by
    obtain ⟨p, hp, rfl⟩ := φ.image_source_eq_target.symm ▸ hz
    exact ⟨p.2, (hs.image (fun t => φ (t, p.2)) (φ.continuousOn.comp (by fun_prop) fun t ht =>
      hφ.ge ht)).subset_connectedComponent ⟨p.1, hφ.le hp, rfl⟩ ⟨t, ht, rfl⟩⟩
  rcases e with i | k
  · obtain ⟨r, hr⟩ := m.exists_incoming i
    obtain ⟨t, ht⟩ := exists_lt (min 0 (-r))
    have ht' := lt_min_iff.1 ht
    obtain ⟨y, hy⟩ := key (X.incoming i) isPreconnected_Iio (X.source_incoming i) hz ht'.1
    rw [← hr (t, y) ht'.2] at hy
    exact ⟨_, (m.ends.endAt (.inl i)).map.map_source
      (((m.ends.endAt (.inl i)).mem_source_map (t, y)).2 (show 0 < -1 * t by linarith [ht'.1])), hy⟩
  · obtain ⟨r, hr⟩ := m.exists_outgoing k
    obtain ⟨t, ht⟩ := exists_gt (max 0 r)
    have ht' := max_lt_iff.1 ht
    obtain ⟨y, hy⟩ := key (X.outgoing k) isPreconnected_Ioi (X.source_outgoing k) hz ht'.1
    rw [← hr (t, y) ht'.2] at hy
    exact ⟨_, (m.ends.endAt (.inr k)).map.map_source
      (((m.ends.endAt (.inr k)).mem_source_map (t, y)).2 (show 0 < 1 * t by linarith [ht'.1])), hy⟩

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {o₀ : ∀ N : FloerSlice, N.datum.Signs} {r : ι → ℕ} {r' : κ → ℕ}
  (ho₀ : ∀ N : FloerSlice, N.IsOfficial (o₀ N))
  (hσ : ∀ (m : X.Model) (Q : Perturbation m.bundle), Nonempty (SignSystem m.ends Q o₀ r r'))

section Forms

variable {l : ℕ} {Ψ : ∀ e, SectionForm (slice N N' e).Slice (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (l + 1)}
  {A : ∀ e, Matrix (Sum.elim N N' e).Generator (Sum.elim N N' e).Generator ℂ} {b : ℂ}
  {a : ι ⊕ κ → ℝ}
  (hl : Odd l) (hl' : l + 1 ≤ 4)
  (hΨ : ∀ e, (slice N N' e).bundle.forms.IsExtDeriv (slice N N' e).bundle.irreducibles (Ψ e) 0)
  (hΨb : ∀ e, (slice N N' e).bundle.IsBasic (slice N N' e).bundle.irreducibles (Ψ e))
  (hA : ∀ e s t, A e ((Sum.elim N N' e).classEquiv s) ((Sum.elim N N' e).classEquiv t) =
    b * SliceDatum.integral (N := slice N N' e) (o₀ (Sum.elim N N' e)) (Ψ e) s t)
  (hAd : ∀ e s t, A e s t ≠ 0 → (Sum.elim N N' e).parity t = (Sum.elim N N' e).parity s)
include ho₀ hσ hl hl' hΨ hΨb hA hAd

/-- **Exact sums of forms** give boundaries, for smooth data. -/
private theorem Model.exists_isCount_mem_range (m : X.Model)
    (hβ : ∀ P : Perturbation m.bundle, m.ends.IsRegularUpTo P 4 →
      ∀ᶠ t : ℝ in atTop, ∃ β : SectionForm X.Space FormSpace l,
        m.bundle.IsIntegrand (m.ends.solutions P) β (∑ e, a e • (Ψ e).comap
          (QuaternionBundle.sliceForm (m.ends.endAt e).map (endSign ι κ e * t)))) :
    ∃ c, m.IsCount m.ends.slicedData o₀ r r' c ∧
      ∑ e, (a e : ℂ) • Entries.endMap e (A e) c ∈ LinearMap.range (Entries.boundary r r') := by
  obtain ⟨P, hP, hs, hr, -⟩ := m.exists_isRegularUpTo one_pos one_pos
  obtain ⟨o, ho⟩ := m.exists_isCoherent (hσ m) hr.isCylindrical
  have h1 : m.ends.IsCounted P 4 (Sum.elim r r') (fun e => (Sum.elim N N' e).degree)
      (fun e => o₀ (Sum.elim N N' e)) o := ⟨hr, hP, ho, fun _ => m.exists_time_pos⟩
  have hE' : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hE : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by
    rw [finrank_prod, finrank_self, hE']
  have hr₀ := hr.of_le (show (0 : ℤ) ≤ 4 by norm_num)
  let ψ (x : ∀ e, (slice N N' e).CriticalClass) : ℂ :=
    m.ends.integral (o x) (SectionForm.ofFunction fun _ => 1)
  have h2 : entries o P.problem univ = fun x y => ψ (limits x y) := funext₂ fun x y => by
    refine Eq.trans ?_ (hr₀.integral_one hP hE (fun _ => m.exists_time_pos)
      (ho.isInvariant (limits x y))).symm
    simp [entries]
  obtain ⟨φ, hφ⟩ : ∃ φ : (∀ e, (slice N N' e).CriticalClass) → ℂ, ∀ x,
      ∑ e, (a e : ℂ) * m.ends.act (Sum.elim r r') (fun e => (Sum.elim N N' e).degree) e
        (SliceDatum.integral (N := slice N N' e) (o₀ (Sum.elim N N' e)) (Ψ e)) ψ x =
      ∑ e, m.ends.act (Sum.elim r r') (fun e => (Sum.elim N N' e).degree) e
        (trajectories N N' e) φ x :=
    h1.exists_act_eq (n := trajectories N N')
      (fun e => (ho₀ (Sum.elim N N' e)).isCounted) hE hE' (by norm_num) (k := 0) ⟨0, rfl⟩ hl
      (by omega) (QuaternionBundle.isIntegrand_one (F := m.bundle) (m.ends.solutions P)) hΨ hΨb a
      (hβ P hr)
  refine ⟨_, ⟨P.family Unit, o, hr.isCylindrical, ⟨1, (hs.isSliced one_pos one_pos).mem_slicedData⟩,
    hr₀.isRegularTo, ho, rfl⟩, ?_⟩
  refine ⟨fun x y => b * φ (limits x y), funext₂ fun x y => ?_⟩
  refine (sum_act_trajectories m.ends (fun x => b * φ x) x y
    FloerSlice.parity_of_differential_ne_zero).symm.trans ?_
  refine (Finset.sum_congr rfl fun e _ => m.ends.act_mul _ _ e _ b φ _).trans ?_
  refine ((Finset.mul_sum _ _ _).symm.trans (congrArg (b * ·) (hφ (limits x y)).symm)).trans ?_
  rw [h2, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => (mul_left_comm _ _ _).trans (congrArg ((a e : ℂ) * ·) ?_)
  refine Eq.trans ?_ (act_eq_endMap m.ends ψ x y (Sum.elim r r') (hAd e))
  refine (m.ends.act_mul _ _ e _ b _ _).symm.trans (finsum_congr fun s => ?_)
  have h3 (a c d : ℂ) : a * c * (b * d) = a * (b * c) * d := by ring
  split_ifs
  · exact (h3 _ _ _).trans (congrArg (_ * · * _) (hA e s _).symm)
  · exact (h3 _ _ _).trans (congrArg (_ * · * _) (hA e _ s).symm)

/-- **Exact sums of forms** give boundaries: if a sum of closed forms on the slices is exact on the
bordism, then the sum of the products of its matrix with their integrals is one. -/
theorem IsMatrix.sum_endMap_mem_range (hAc : ∀ e, Commute (Sum.elim N N' e).differential (A e))
    (hβ : ∀ (m : X.Model) (P : Perturbation m.bundle), m.ends.IsRegularUpTo P 4 →
      ∀ᶠ t : ℝ in atTop, ∃ β : SectionForm X.Space FormSpace l,
        m.bundle.IsIntegrand (m.ends.solutions P) β (∑ e, a e • (Ψ e).comap
          (QuaternionBundle.sliceForm (m.ends.endAt e).map (endSign ι κ e * t))))
    {c : Entries N N'} (hc : IsMatrix o₀ X r r' c) :
    ∑ e, (a e : ℂ) • Entries.endMap e (A e) c ∈ LinearMap.range (Entries.boundary r r') := by
  obtain ⟨q, -, c₀, hc, rfl⟩ := hc
  obtain ⟨m, h₀⟩ := hc.exists_model
  obtain ⟨c₁, h₁, h₂⟩ := m.exists_isCount_mem_range ho₀ hσ hl hl' hΨ hΨb hA hAd (hβ m)
  obtain ⟨e, K, h₃⟩ := h₁.isHomotopic h₀ (fun _ _ => QuaternionBundle.Ends.slicedData_mono)
    QuaternionBundle.Ends.mem_slicedData_congr (hσ m) (Model.comparisonLaws ho₀)
  have h₄ : c₀ = ((e : ℤ) : ℂ) • c₁ + Entries.boundary r r' K := by
    rw [h₃, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, add_sub_cancel]
  let L : Entries N N' →ₗ[ℂ] Entries N N' := ∑ e, (a e : ℂ) • Entries.endMap e (A e)
  have hL' (c : Entries N N') : L c = ∑ e, (a e : ℂ) • Entries.endMap e (A e) c := by simp [L]
  rw [← hL'] at h₂ ⊢
  rw [map_smul, h₄, map_add, map_smul]
  refine Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _ h₂) ⟨L K, ?_⟩)
  simp [hL', Entries.endMap_boundary r r' K _ (hAc _) (hAd _)]

end Forms

variable (hS : ∀ N : FloerSlice, ∃ η d τ, N.HasOfficialSigns η d (o₀ N) ∧
    Official.IsCarried N.orientation d τ) {c : Entries N N'} (hc : IsMatrix o₀ X r r' c)
include ho₀ hσ hS hc

/-- **Surfaces may be moved through a bordism**, up to homotopy. -/
theorem IsMatrix.isNullHomotopic_surfaceMatrix {θ f g} (h : X.IsCircleFunction θ f g) :
    Entries.IsNullHomotopic r r' fun x y =>
      factorSum (fun i => (N i).surfaceMatrix (f i)) (fun x => c x y) x -
        factorSum (fun k => ((N' k).surfaceMatrix (g k)).transpose) (c x) y := by
  let F (e : ι ⊕ κ) : (Sum.elim N N' e).Space → ℂ := Sum.rec f g e
  have hF : ∀ e, IsCircleMap (F e) := Sum.rec h.isCircleMap_incoming h.isCircleMap_outgoing
  have h2 := hc.sum_endMap_mem_range ho₀ hσ (l := 1) odd_one (by norm_num)
    (Ψ := fun e => (slice N N' e).surfaceForm (F e))
    (A := fun e => (Sum.elim N N' e).surfaceMatrix (F e)) (b := surfaceFactor) (a := endSign ι κ)
    (fun e => SliceDatum.isExtDeriv_surfaceForm (hF e).contMDiff (hF e).norm_eq_one)
    (fun e => SliceDatum.isBasic_surfaceForm (hF e).contMDiff (hF e).norm_eq_one) (fun e s t => ?_)
    (fun e _ _ => FloerSlice.parity_of_surfaceMatrix_ne_zero) (fun e => ?_) fun m P hP => ?_
  · refine Entries.isNullHomotopic_of_mem ?_
    convert neg_mem h2 using 1
    funext x y
    rw [Fintype.sum_sum_type]
    simp only [endSign, factorSum, Entries.endMap, TensorPairing.factorMap]
    simpa using sub_eq_neg_add _ _
  · obtain ⟨η, d, τ, h3, h4⟩ := hS (Sum.elim N N' e)
    exact h3.surfaceMatrix_eq h4 (ho₀ _).isCoherent.isInvariant (hF e) s t
  · obtain ⟨η, d, τ, h3, h4⟩ := hS (Sum.elim N N' e)
    exact h3.commute_surfaceMatrix h4 (ho₀ _) (hF e)
  · have h3 : ∀ e, ∃ a, ∀ p : ℝ × (slice N N' e).Slice, a < endSign ι κ e * p.1 →
        θ ((m.ends.endAt e).map p) = F e p.2 := by
      rintro (i | k)
      · obtain ⟨r, hr⟩ := m.exists_incoming i
        refine ⟨max r 1, fun p hp => ?_⟩
        rw [show endSign ι κ (.inl i) * p.1 = -p.1 from neg_one_mul _, max_lt_iff] at hp
        exact (congrArg θ (hr p (by linarith [hp.1]))).trans (h.incoming i p (by linarith [hp.2]))
      · obtain ⟨r, hr⟩ := m.exists_outgoing k
        refine ⟨max r 1, fun p hp => ?_⟩
        rw [show endSign ι κ (.inr k) * p.1 = p.1 from one_mul _, max_lt_iff] at hp
        exact (congrArg θ (hr p hp.1)).trans (h.outgoing k p hp.2)
    choose a ha using h3
    obtain ⟨b, hb⟩ := (finite_range a).bddAbove
    exact hP.exists_surfacePrimitive h.contMDiff h.norm_eq_one
      (fun e => (hF e).contMDiff) (fun e => (hF e).norm_eq_one)
      fun e p hp => ha e p ((hb (mem_range_self e)).trans_lt hp)

/-- **Points may be moved** from one end of a component to another, up to homotopy. -/
theorem IsMatrix.isNullHomotopic_pointMatrix :
    let a : ι ⊕ κ → Entries N N' := Sum.elim
      (fun i x y => ∑ s, (N i).pointMatrix (x i) s * c (update x i s) y)
      fun k x y => ∑ s, (N' k).pointMatrix s (y k) * c x (update y k s)
    ∀ e e', ∀ z ∈ X.target e, ∀ z' ∈ X.target e', z' ∈ connectedComponent z →
      Entries.IsNullHomotopic r r' (a e - a e') := by
  intro a e e' z hz z' hz' hzz'
  have h0 (e : ι ⊕ κ) : a e = Entries.endMap e (Sum.elim N N' e).pointMatrix c := by
    rcases e with i | k <;> rfl
  have (e : ι ⊕ κ) : ConnectedSpace (slice N N' e).Slice :=
    (Sum.elim N N' e).isMorse.connectedSpace
  have h1 := hc.sum_endMap_mem_range ho₀ hσ (l := 3) (by decide) le_rfl
    (Ψ := fun e => (slice N N' e).pointForm) (A := fun e => (Sum.elim N N' e).pointMatrix)
    (b := pointFactor) (a := Pi.single e 1 - Pi.single e' 1)
    (fun _ => SliceDatum.isExtDeriv_pointForm) (fun _ => SliceDatum.isBasic_pointForm)
    (fun e s t => ?_) (fun e _ _ => FloerSlice.parity_of_pointMatrix_ne_zero)
    (fun e => FloerSlice.commute_pointMatrix (fun N => (hS N).imp fun _ ⟨d, τ, h, h'⟩ =>
      ⟨d, τ, o₀ N, h, h', ho₀ N⟩) _) fun m P hP => ?_
  · simp only [Pi.sub_apply, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib, Pi.single_apply,
      apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1
    exact Entries.isNullHomotopic_of_mem (by rwa [h0, h0])
  · obtain ⟨η, d, τ, h3, h4⟩ := hS (Sum.elim N N' e)
    exact h3.pointMatrix_eq h4 (ho₀ _).isCoherent.isInvariant s t
  · obtain ⟨y, hy, hyz⟩ := m.exists_mem_target hz
    obtain ⟨y', hy', hyz'⟩ := m.exists_mem_target hz'
    exact hP.exists_pointPrimitive hy hy'
      ((connectedComponent_eq hyz).le ((connectedComponent_eq hzz').ge hyz'))

end FurtherProofs.InstantonKnot.Bordism
