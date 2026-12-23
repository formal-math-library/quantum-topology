/-
Families of perturbations for isomorphic bundles over an orbifold with ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Deform
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Carry.Perturbations
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cylindrical
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.InsideTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Framed.PerturbationCut
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapValues
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.EndWeights

/-!
# Families of perturbations for isomorphic bundles with ends

Let two bundles over a four-orbifold with ends be isomorphic, on the ends by isomorphisms of the
bundles of the slices, which carry the functions of the slices to each other. Then cylindrical
families of metrics and perturbations correspond. Far out the terms are those of the slices, and the
rest of them lives in a compact part.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.exists_family_of_isCarried`
-/

open scoped Manifold ContDiff Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap formMap_one_apply valueTurn_one)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F F' : QuaternionBundle T} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : M → FormSpace}

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {J : ModelWithCorners ℝ E₀ H₀} {κ : Type*} {S : κ → SliceDatum J} {ε : κ → ℝ} {R : ℝ}

/-- The weights of the terms of the slices: zero until the time `R` and one from `R + 1` on. -/
private def weight (ε R t : ℝ) : ℝ := Real.smoothTransition (ε * t - R)

/-- The terms of the slices with their weights. -/
private theorem exists_isWeightedTerm [J.Boundaryless] [Finite κ] (W : F.Ends S ε) (hR : 0 < R) :
    ∃ P : Perturbation F, P.support ⊆ {x | R ≤ W.time x} ∧ P.IsLocalOver W.time ∧
      ∀ k, (W.toEnd k).IsWeightedTerm (S k).term (weight (ε k) R) {t | 0 < ε k * t} P.toFun := by
  have h0 (k : κ) (t : ℝ) (ht : ε k * t ≤ R) : weight (ε k) R t = 0 :=
    Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ht)
  obtain ⟨P, h1, -, h2, h3, -⟩ := W.exists_isWeightedTerm (fun k => (S k).term)
    (Z := fun _ => univ) (φ := fun k => weight (ε k) R) (fun _ => isClosed_univ)
    (fun k f g hfg => congrArg _ (funext fun y => hfg y trivial))
    (fun k => Real.smoothTransition.contDiff.comp (by fun_prop)) hR h0
    fun k t (ht : R + 1 ≤ ε k * t) => Real.smoothTransition.one_of_one_le (by linarith)
  exact ⟨P, h1.trans_subset (W.iUnion_image_subset isClosed_Ici (fun t ht => hR.trans_le ht)
    fun k t ht => (not_le.1 fun h => ht (h0 k t h)).le), h2, h3⟩

/-- A term which is that of the slices far out is one with weights and one with a compact domain. -/
private theorem exists_eq_add (W : F.Ends S ε) (hR : 0 < R) {R₁ : ℝ} (hR₁ : R₁ < R)
    {P Q : Perturbation F} (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R₁)
    (hQ : ∀ k, (W.toEnd k).IsWeightedTerm (S k).term (weight (ε k) R) {t | 0 < ε k * t} Q.toFun)
    (hQR : Q.support ⊆ {x | R ≤ W.time x}) : ∃ P₀ : Perturbation F, P₀.HasCompactDomain ∧
      P₀.support ⊆ {x | W.time x ≤ R + 1} ∧
        ∀ A, F.IsConnection A → ∀ x, P.toFun A x = Q.toFun A x + P₀.toFun A x := by
  let χ (x : M) : ℝ := 1 - weight 1 R (W.time x)
  have h1 : tsupport χ ⊆ {x | W.time x ≤ R + 1} :=
    closure_minimal (fun x hx => not_lt.1 fun h : R + 1 < W.time x => hx (sub_eq_zero.2
      (Real.smoothTransition.one_of_one_le (by linarith)).symm))
      (isClosed_le W.isEndSystem.contMDiff.continuous continuous_const)
  have h2 : ContDiff ℝ ∞ fun t => 1 - weight 1 R t :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  obtain ⟨P₀, h3, -, h4, h5, -⟩ := P.exists_cut (χ := χ) (h2.contMDiff.comp W.isEndSystem.contMDiff)
    ((W.isEndSystem.isCompact_le (R + 1)).of_isClosed_subset (isClosed_tsupport χ) h1)
  refine ⟨P₀, h5, h4.trans_subset (inter_subset_right.trans h1), fun A hA x => ?_⟩
  rw [h3]
  obtain hx | hx := lt_or_ge (W.time x) R
  · rw [Q.eq_zero fun h => hx.not_ge (hQR h), zero_add, show χ x = 1 from
      sub_eq_self.2 (Real.smoothTransition.zero_of_nonpos (by linarith)), one_smul]
  obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hR.trans_le hx)
  have ht : W.time ((W.endAt k).map (t, y)) = ε k * t := W.isEndSystem.apply_map k (t, y) hp
  have h6 (r : ℝ) (a : FormSpace) : a = r • a + (1 - r) • a := by
    rw [← add_smul, add_sub_cancel, one_smul]
  refine (h6 (weight (ε k) R t) _).trans (congrArg₂ (· + ·) ?_ (congrArg (· • _) ?_))
  · exact (congrArg _ (hP k A hA t y (hR₁.trans_le (hx.trans_eq ht)))).trans
      (hQ k A hA t (hR.trans_le (hx.trans_eq ht)) y).symm
  · exact congrArg (fun s => 1 - Real.smoothTransition (s - R)) (ht.symm.trans (one_mul _).symm)

variable [T2Space M] [J.Boundaryless] {B : ∀ k, QuaternionBundle (S k).frame}
  {Q : ∀ k, SliceTerm (B k)}
  {V : ∀ k, (S k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : ∀ k, (S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {W' : F'.Ends (fun k => (S k).withBundle (B k) (Q k)) ε} {W : F.Ends S ε} (h : F'.IsTurn F U b)
  (hW : W'.IsCarried W U V R) (hV : ∀ k, (B k).IsTurn (S k).bundle (V k) (c k))
  (hQ : ∀ k A, (S k).bundle.IsConnection A →
    (Q k).function ((hV k).carry A) = (S k).term.function A)
include h hW hV hQ

/-- **Terms of the slices with weights** correspond. -/
private theorem toFun_carry_of_isWeightedTerm {φ : κ → ℝ → ℝ} {P : Perturbation F}
    {P' : Perturbation F'}
    (hP : ∀ k, (W.toEnd k).IsWeightedTerm (S k).term (φ k) {t | 0 < ε k * t} P.toFun)
    (hP' : ∀ k, (W'.toEnd k).IsWeightedTerm (Q k) (φ k) {t | 0 < ε k * t} P'.toFun)
    (hs : ∀ x, W.time x ≤ R → x ∉ P.support) (hs' : ∀ x, W.time x ≤ R → x ∉ P'.support)
    {A : M → FormSpace} (hA : F.IsConnection A) (x : M) :
    P'.toFun (h.carry A) x = formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.toFun A x) := by
  have hA' := h.isConnection_carry.2 hA
  refine MetricBundle.eq_of_regular (F := F'.values) (g := fun x =>
    formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.toFun A x)) ((P'.isSmooth hA').isSmoothAt x) ?_
      (.of_forall fun y hy => ?_)
  · have h1 := h.isBundleMap.isFibreMap_values fun _ _ => one_mem _
    simpa [valueTurn_one] using h1.isSmoothAt (x := x) trivial ((P.isSmooth hA).isSmoothAt x)
  obtain hyR | hyR := le_or_gt (W.time y) R
  · rw [P.eq_zero (hs y hyR), P'.eq_zero (hs' y hyR), map_zero]
  obtain ⟨k, ⟨t, z⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hW.nonneg.trans_lt hyR)
  have ht : R < ε k * t := hyR.trans_eq (W.isEndSystem.apply_map k (t, z) hp)
  have ht0 := hW.nonneg.trans_lt ht
  have h2 : (W'.toEnd k).slice (h.carry A) t = (hV k).carry ((W.toEnd k).slice A t) := by
    refine Eq.trans (funext fun y => PiLp.ext fun i => ?_)
      ((hV k).timeSlice_carry (A ∘ (W.endAt k).map) t)
    have h3 := h.isBundleMap.carry_map hW (hV k) (p := (t, y)) ht (hA.1.isSmoothAt _)
    rw [← h.carry_apply, ← hW.map_eq k ht0] at h3
    exact congrArg (fun a : FormSpace => a i.succ) h3
  have h3 : P'.toFun (h.carry A) ((W.endAt k).map (t, z)) = φ k t • liftForm (formMap 1
      ((V k z).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ((S k).term.toFun ((W.toEnd k).slice A t) z)) := by
    refine (congrArg _ (hW.map_eq k ht0).symm).trans ((hP' k _ hA' t ht0 z).trans
      (congrArg (fun a => φ k t • liftForm a) ?_))
    exact (congrFun (congrArg (Q k).toFun h2) z).trans
      ((hV k).toFun_carry (hQ k) ((W.toEnd k).isConnection_slice hA ht0) z)
  refine h3.trans (Eq.trans ?_ (congrArg₂ (fun L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => formMap 1
    (L.symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) (hW.apply_eq k ht hy) (hP k _ hA t ht0 z)).symm)
  rw [map_smul]
  refine congrArg _ (PiLp.ext fun i => Eq.trans ?_ (formMap_one_apply _ _ i).symm)
  exact Fin.cases (map_zero _).symm (fun i => formMap_one_apply _ _ i) i

/-- **Families of perturbations** for isomorphic bundles over an orbifold with ends. -/
theorem IsTurn.exists_family_of_isCarried [Finite κ] {Λ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] {P' : Family F' Λ} (hP' : P'.IsCylindrical W') :
    ∃ P : Family F Λ, P.IsCylindrical W ∧ P.metric = P'.metric ∧
      ∀ l A, F.IsConnection A → ∀ x, P'.term l (h.carry A) x =
        formMap 1 ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (P.term l A x) := by
  obtain ⟨R₁, hR₁⟩ := hP'.isAdapted
  obtain ⟨R₀, hR₁0, hR0⟩ : ∃ R₀, R₁ < R₀ ∧ R < R₀ :=
    ⟨_, max_lt_iff.1 (lt_add_one (max R₁ R))⟩
  have h0 := hW.nonneg.trans_lt hR0
  obtain ⟨P₁, h1, h2, h3⟩ := exists_isWeightedTerm W h0
  obtain ⟨P₁', h1', -, h3'⟩ := exists_isWeightedTerm W' h0
  obtain ⟨P₂', h4, h5, h6⟩ := exists_eq_add W' h0 hR₁0 hR₁ h3' h1'
  rw [hW.time_eq] at h1' h5
  obtain ⟨P₂, L, hL, h7, h8, h9⟩ := h.exists_isInside h4 (W.isEndSystem.isCompact_le _) h5
  choose P₃ L₃ hL₃ h10 h11 h12 using fun m => h.exists_isInside (P'.hasCompactDomain m)
    P'.isCompact_core (P'.support_subset m)
  refine ⟨{ P' with
    fixedTerm := P₁ + P₂
    localTerm := P₃
    hasCompactDomain := fun m => (h10 m).hasCompactDomain (hL₃ m)
    support_subset := fun m => (h11 m).trans_subset (P'.support_subset m) },
    ⟨hP'.isStraight, ⟨R₀ + 1, fun k A hA t y (ht : R₀ + 1 < ε k * t) => ?_⟩, ?_⟩, rfl,
    fun l A hA x => ?_⟩
  · have ht0 : 0 < ε k * t := by linarith
    refine (congrArg₂ (· + ·) ((h3 k A hA t ht0 y).trans ?_) (P₂.eq_zero fun h => ?_)).trans
      (add_zero _)
    · rw [weight, Real.smoothTransition.one_of_one_le (by linarith), one_smul]
      rfl
    · exact (h5 (h8.subset h)).not_gt (ht.trans_eq
        (W.isEndSystem.apply_map k (t, y) (((W.endAt k).mem_source_map _).2 ht0)).symm)
  · obtain ⟨R₃, hR₃⟩ := (hL.union (isCompact_iUnion hL₃)).bddAbove_image
      W.isEndSystem.contMDiff.continuous.continuousOn
    have h13 {C : Set M} (hC : C ⊆ L ∪ ⋃ m, L₃ m) (x) (hx : x ∈ C) : max R₃ (W.time x) = R₃ :=
      max_eq_left (hR₃ ⟨x, hC hx, rfl⟩)
    refine ⟨R₃, (h2.mono fun x y hxy => by rw [hxy]).add (h7.isLocalOver fun x hx y hy => ?_),
      fun m => (h10 m).isLocalOver fun x hx y hy => ?_⟩
    · rw [h13 subset_union_left x hx, h13 subset_union_left y hy]
    · have h14 := (subset_iUnion L₃ m).trans (subset_union_right (s := L))
      rw [h13 h14 x hx, h13 h14 y hy]
  · have h13 := toFun_carry_of_isWeightedTerm h hW hV hQ h3 h3'
      (fun x hx h => (hx.trans_lt hR0).not_ge (h1 h))
      (fun x hx h => (hx.trans_lt hR0).not_ge (h1' h)) hA x
    simp only [Family.term, h6 _ (h.isConnection_carry.2 hA), h13, h9 A hA, h12 _ A hA, map_add,
      map_sum, map_smul, Perturbation.add_toFun, Pi.add_apply]

end FurtherProofs.Orbifold.QuaternionBundle
