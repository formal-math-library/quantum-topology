/-
Regular families of data for all bundles which are the same near a closed set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Countable
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.SlicedData
import Canon.Lemmas.FurtherProofs.Orbifold.Count.PathEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Slicewise
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Ample
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Detected
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.UniformGroups

/-!
# Regular families on related bundles

Let a closed set in a four-dimensional orbifold contain the ends, and let the terms of a family of
equations lie in this set.  Small perturbations on the ends make the family regular on all bundles
which are the same near this set.  The perturbations commute with automorphisms of the slices, and
they are only needed on ends where these act freely, if all components have such ends.

## Main results

* `FurtherProofs.Orbifold.Family.exists_withTerms_isRegularBelow`: countably many families.
* `FurtherProofs.Orbifold.Family.IsIn.exists_isRegularBelow`: regular families.
-/

open scoped ContDiff Quaternion
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {T T' : MetricFrame I M 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {W : F.Ends N ε} {C : Set M} {R : ℝ}

section Terms

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [T2Space M] in
/-- Perturbations on the ends lie in each set which contains the ends. -/
theorem PerturbationSpace.isWithin_perturbation (D : PerturbationSpace F X) (hD : D.domain ⊆ C)
    (w : X) : (D.perturbation w).IsWithin C where
  support_subset := hD
  eqOn {f g} hfg x _ := by
    obtain ⟨S, hS, h1, -⟩ := D.exists_eq_series w
    rw [h1]
    exact tsum_congr fun i => congrFun (hS.majorant_congr i (hfg.mono hD)) x

omit [T2Space M] [J.Boundaryless] in
/-- **The same perturbations on both bundles.** -/
private theorem perturbation_eq (h : F'.IsRelative F C) (hW : ∀ x, 0 < W.time x → x ∈ C)
    {D : PerturbationSpace F X} {D' : PerturbationSpace F' X}
    (hc : ∀ m, D.coordinate m = D'.coordinate m) (hD : ∀ x ∈ D.domain, 0 < W.time x)
    (hD' : ∀ x ∈ D'.domain, 0 < W.time x) (hS : ∀ k m, ∃ (S : SliceTerm (N k).bundle) (φ : ℝ → ℝ),
      (W.toEnd k).IsWeightedTerm S φ {t | 0 < ε k * t} (D.term m).toFun ∧
        ((h.ends W hW).toEnd k).IsWeightedTerm S φ {t | 0 < ε k * t} (D'.term m).toFun)
    {A A' : M → FormSpace} (hA : F.IsConnection A) (hA' : F'.IsConnection A') (hAA' : EqOn A A' C)
    (w : X) : (D.perturbation w).toFun A = (D'.perturbation w).toFun A' := by
  funext x
  rw [D.perturbation_toFun, D'.perturbation_toFun]
  refine tsum_congr fun m => ?_
  rw [hc]
  refine congrArg _ ?_
  by_cases hx : 0 < W.time x
  · obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    have ht := ((W.endAt k).mem_source_map (t, y)).1 hp
    obtain ⟨S, φ, h1, h2⟩ := hS k m
    refine (h1 A hA t ht y).trans (Eq.trans ?_ (h2 A' hA' t ht y).symm)
    refine congrArg (fun a => φ t • liftForm (S.toFun a y)) (funext fun z => PiLp.ext fun i => ?_)
    have hz := ((W.endAt k).mem_source_map (t, z)).2 ht
    exact congrArg (fun a : FormSpace => a i.succ)
      (hAA' (hW _ (ht.trans_eq (W.isEndSystem.apply_map k _ hz).symm)))
  · rw [(D.term m).eq_zero fun h => hx (hD x (D.isSummable.support_subset m h)),
      (D'.term m).eq_zero fun h => hx (hD' x (D'.isSummable.support_subset m h))]

end Terms

variable [SigmaCompactSpace M] [Finite κ]
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} (hG : ∀ k, (N k).IsUniformGroup (G k))
  (hN : ∀ k, (N k).IsMorse)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ k, (N k).IsSymmetryGroup (G k) ∧
    (N k).IsDetected (G k) ∧ ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ U) {Q : Perturbation F}
include hG hN hM

/-- **Countably many families** are made regular on all bundles that are the same near `C`, by the
same perturbations on the ends. -/
theorem Family.exists_withTerms_isRegularBelow [FiniteDimensional ℝ Λ] {ι : Type*} [Countable ι]
    {P : ι → Family F Λ}
    (hP : ∀ i, (P i).IsIn W Q (W.slicedData R ∩ F.commutingData (W.symmetries G)))
    (hC : IsClosed C) (hW : ∀ x, 0 < W.time x → x ∈ C) {R' : ℝ} (hR : R ≤ R') (hR1 : 1 ≤ R')
    (hc : ∀ i, ∀ x ∈ (P i).core, W.time x ≤ R')
    (hPs : ∀ i k, (W.toEnd k).IsSliceTermAfter (P i).fixedTerm.toFun R') {O V : Set Λ}
    (hO : IsOpen O) (hOc : IsCompact (closure O)) (hV : IsOpen V) (hOV : frontier O ⊆ V) {k : ℤ}
    (hk : k ≤ 1) (hr : ∀ i, (P i).IsRegularBelow W C V k) :
    ∃ (𝓣 : ∀ k, Set (SliceTerm (N k).bundle)) (D : PerturbationSpace F (lp (fun _ : ℕ => ℝ) 1))
      (b : Unit → Λ → ℝ) (hb : ∀ i, ContDiff ℝ ∞ (b i)) (w : Unit → lp (fun _ : ℕ => ℝ) 1)
      (K : Set Λ), (∀ k, ∀ S ∈ insert (N k).term (𝓣 k), ∀ u ∈ G k, ∀ c,
        ∀ h : (N k).bundle.IsTurn (N k).bundle u c, h.Keeps S.toFun) ∧ D.IsDetecting W 𝓣 R' ∧
      K ⊆ O ∧ IsCompact K ∧ (∀ l ∉ K, b () l = 0) ∧ ∀ i (n : ℕ),
        ((P i).withTerms D ((n + 1 : ℝ)⁻¹ • w) hb).IsIn W Q
          (W.slicedData R ∩ F.commutingData (W.symmetries G)) ∧
        ((P i).withTerms D ((n + 1 : ℝ)⁻¹ • w) hb).IsRegularBelow W C (closure O) k := by
  have hNc (i) := (hN i).connectedSpace
  have hNf (i) := (hN i).finite
  -- countably many other bundles
  obtain ⟨T₀, F₀, h₀, h₀'⟩ := F.exists_seq_isRelative hC (W.isEndSystem.isCompact_le 0)
    fun x hx => not_lt.1 fun h => hx (hW x h)
  have hR0 : 0 ≤ R' := zero_le_one.trans hR1
  -- ends with perturbations
  let κ₀ : Set κ := {k | (N k).IsSymmetryGroup (G k) ∧ (N k).IsDetected (G k)}
  have hM₁ (U : Set M) (hU : IsClopen U) (hne : U.Nonempty) :
      ∃ k ∈ κ₀, ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ U :=
    (hM U hU hne).imp fun _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have hM₂ (U : Set M) (hU : IsClopen U) (hne : U.Nonempty) : ∃ y ∈ U, 0 < W.time y :=
    let ⟨_, _, _, hp, h⟩ := hM₁ U hU hne
    ⟨_, h, hp.trans_eq (W.time_map _ hp).symm⟩
  choose 𝓣₀ h𝓣₀ hk𝓣₀ hd using fun k : κ₀ => k.2.2
  let 𝓣 (k : κ) : Set (SliceTerm (N k).bundle) := ⋃ h : k ∈ κ₀, 𝓣₀ ⟨k, h⟩
  have h𝓣 (k : κ) : (𝓣 k).Countable := countable_iUnion fun h => h𝓣₀ ⟨k, h⟩
  have hk𝓣 (k) (S : SliceTerm (N k).bundle) (hS : S ∈ insert (N k).term (𝓣 k)) (u) (hu : u ∈ G k)
      (c) (h : (N k).bundle.IsTurn (N k).bundle u c) : h.Keeps S.toFun := by
    rcases hS with rfl | hS
    · exact (hG k).keeps h hu
    · obtain ⟨hk, hS⟩ := mem_iUnion.1 hS
      exact hk𝓣₀ ⟨k, hk⟩ S hS u hu c h
  choose c hc' using fun k (u : G k) => (N k).bundle.exists_isTurn ((hG k).le_automorphisms u.2)
  have key {T₁ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁} {W₁ : F₁.Ends N ε}
      (h1 : W₁.time = W.time) (h1' : ∀ k p, (W₁.endAt k).map p = (W.endAt k).map p) {i}
      {P₁ : Family F₁ Λ} (h2 : P₁.core = (P i).core)
      (h3 : ∀ l, (P₁.metric l, P₁.term l) ∈ W₁.slicedData R)
      (h4 : ∀ k, (W₁.toEnd k).IsSliceTermAfter P₁.fixedTerm.toFun R')
      {D : PerturbationSpace F₁ (lp (fun _ : ℕ => ℝ) 1)} (hD : D.IsDetecting W₁ 𝓣 R') :
      P₁.IsUniversallyRegular D W₁ O :=
    Family.isUniversallyRegular_of_isFreeSymmetry hR0
      (fun l _ => QuaternionBundle.Ends.slicedData_subset_of_forall (κ₀ := κ₀)
        (by simpa only [h1'] using hM₁) (QuaternionBundle.Ends.slicedData_mono hR (h3 l)))
      (fun x hx => h1 ▸ hc i x (h2 ▸ hx)) h4 (h1 ▸ hM₂)
      (fun k => (hN k).isRegular) (fun k hk u => hk.1.isFreeSymmetry (hc' k u) u.2) hD
      (fun k S hS u => hk𝓣 k S (.inr hS) u u.2 _ _) fun k hk a ha h5 h6 => by
        rw [show 𝓣 k = 𝓣₀ ⟨k, hk⟩ from iSup_pos hk]
        exact hd ⟨k, hk⟩ a ha h5 fun u hu b h hab =>
          h6 ⟨u, hu⟩ ((hc' k ⟨u, hu⟩).carry_eq h ha ▸ hab)
  let T' : Option ℕ → MetricFrame I M 4 := fun i => i.elim T T₀
  let F' : ∀ i, QuaternionBundle (T' i) := Option.rec F F₀
  let W' : ∀ i, (F' i).Ends N ε := Option.rec W fun i => (h₀ i).ends W hW
  let P₁ (i : ι) : ∀ j, Family (F' j) Λ :=
    Option.rec (P i) fun j => (h₀ j).carryFamily hC (hr i).isWithin
  obtain ⟨D, hD, hDS⟩ := QuaternionBundle.Ends.exists_isDetecting_of_countable W' h𝓣 R'
  have h2 (i j k) : ((W' j).toEnd k).IsSliceTermAfter (P₁ i j).fixedTerm.toFun R' := by
    rcases j with _ | j
    · exact hPs i k
    · exact (h₀ j).isSliceTermAfter hC hW (hr i).isWithin.fixedTerm hR0 (hPs i k)
  have h3 (i j) : (P₁ i j).IsUniversallyRegular (D j) (W' j) O := by
    rcases j with _ | j
    · exact key rfl (fun _ _ => rfl) rfl (fun l => ((hP i).mem l).1) (h2 i none) (hD none).1
    · exact key (W₁ := (h₀ j).ends W hW) (P₁ := (h₀ j).carryFamily hC (hr i).isWithin) rfl
        (fun _ _ => rfl) rfl (fun l => (h₀ j).mem_slicedData hC hW (hr i).isWithin ((hP i).mem l).1)
        (h2 i (some j)) (hD (some j)).1
  obtain ⟨b, hb, w, K, hK, hKO, hbK, h4⟩ := Family.exists_isRegularTo_withTerms_of_countable
    (P := fun p : ι × Option ℕ => P₁ p.1 p.2) (D := fun p => D p.2) (W := fun p => W' p.2)
      (fun p => ⟨R', h2 p.1 p.2⟩) (fun p => by rcases p with ⟨i, _ | j⟩ <;> exact hM₂)
      (fun k => (hN k).isRegular) hO hOc hV hOV (fun p => h3 p.1 p.2) hk fun p x => by
        rcases p with ⟨i, _ | j⟩
        · exact (hr i).isRegularTo_self x
        · exact (hr i).isRegularTo (h₀ j) x
  let D₀ : PerturbationSpace F (lp (fun _ : ℕ => ℝ) 1) := D none
  have hD₀ : D₀.IsDetecting W 𝓣 R' := (hD none).1
  refine ⟨𝓣, D₀, b, hb, w, K, hk𝓣, hD₀, hKO, hK, hbK, fun i n => ?_⟩
  set v := (n + 1 : ℝ)⁻¹ • w
  have h5 {T₁ : MetricFrame I M 4} {F₁ : QuaternionBundle T₁} (P₁ : Family F₁ Λ)
      (D₁ : PerturbationSpace F₁ (lp (fun _ : ℕ => ℝ) 1)) (l) (A : M → FormSpace) :
      (P₁.withTerms D₁ v hb).term l A = P₁.term l A + b () l • (D₁.perturbation (v ())).toFun A :=
    (P₁.addTerms_term _ _ _ _ l A).trans (congrArg _ (Fintype.sum_unique _))
  have h6 : ((P i).withTerms D₀ v hb).IsWithin C := ⟨(hr i).isWithin.fixedTerm,
    Sum.rec (hr i).isWithin.localTerm fun _ => D₀.isWithin_perturbation
      (fun x hx => hW x (hR0.trans_lt (hD₀.lt_time hx))) _⟩
  refine ⟨⟨⟨(hP i).toIsCylindrical.withTerms _ v hD₀.isLocalOver, (hP i).fixedTerm_eq,
    (hP i).eventually_eq_one⟩, fun l => ?_⟩,
      Family.isRegularBelow_of_forall_exists hC hW h6 h₀ h₀' fun j x => ?_⟩
  · rw [show ((P i).withTerms D₀ v hb).term l = _ from funext (h5 (P i) D₀ l)]
    refine ⟨(QuaternionBundle.Ends.isContinuationClass_slicedData hM₂).add_mem
      (q := b () l • D₀.perturbation (v ())) ((hP i).mem l).1
        (fun x hx => hR.trans (hD₀.lt_time hx).le)
          (((QuaternionBundle.Ends.isLate_of_isDetecting hD₀ _).const_smul _).mono
            fun x hx => hx.trans_le hR), fun U hU b' h A hA x => ?_⟩
    have h7 := (hD₀.isSlicewise hR0 hk𝓣 (v ())).mem_commutingData
      (fun k => (hG k).le_automorphisms) (fun k => (hG k).innerAutomorphisms_le) 1 U hU b' h A hA x
    refine (congrArg₂ (· + ·) (((hP i).mem l).2 U hU b' h A hA x)
      (congrArg (b () l • ·) h7)).trans ?_
    rw [← map_smul, ← map_add]
    rfl
  · refine (Family.coincides (P := (P₁ i (some j)).withTerms (D (some j)) v hb)
      (P' := (h₀ j).carryFamily hC h6) fun l => ⟨rfl, fun A hA => ?_⟩).isRegularTo_iff.2
        (h4 n (i, some j) x)
    obtain ⟨B, hB, hBA⟩ := (h₀ j).exists_eqOn hC hA
    refine Eq.trans (((h₀ j).term_carryFamily hC h6 hB hA hBA l).trans (h5 (P i) D₀ l B))
      (Eq.trans ?_ (h5 _ (D (some j)) l A).symm)
    refine congrArg₂ (fun p q => p + b () l • q)
      ((h₀ j).term_carryFamily hC (hr i).isWithin hB hA hBA l).symm ?_
    refine perturbation_eq (h₀ j) hW (fun m => ContinuousLinearMap.ext fun w =>
      ((hD none).2 m w).trans ((hD (some j)).2 m w).symm)
      (fun x hx => hR0.trans_lt (hD₀.lt_time hx))
      (fun x hx => hR0.trans_lt ((hD (some j)).1.lt_time hx)) (fun k m => ?_) hB hA hBA (v ())
    obtain ⟨S, φ, h7⟩ := hDS k m
    exact ⟨S, φ, h7 none, h7 (some j)⟩

/-- **Families which are regular on all bundles** that are the same near `C`, near a given
family. -/
theorem Family.IsIn.exists_isRegularBelow [FiniteDimensional ℝ Λ] {P : Family F Λ}
    (hP : P.IsIn W Q (W.slicedData R ∩ F.commutingData (W.symmetries G))) {O V : Set Λ}
    (hO : IsOpen O) (hOc : IsCompact (closure O)) (hV : IsOpen V) (hOV : frontier O ⊆ V) {k : ℤ}
    (hk : k ≤ 1) (hr : P.IsRegularBelow W C V k) :
    ∃ P' : Family F Λ, P'.IsIn W Q (W.slicedData R ∩ F.commutingData (W.symmetries G)) ∧
      (∃ K ⊆ O, IsCompact K ∧ ∀ l ∉ K, P'.AgreesAt l P l) ∧
        P'.IsRegularBelow W C (closure O) k ∧ ∀ l, P'.metric l = P.metric l ∧
          ∃ q, W.IsSlicewise G q ∧ P'.term l = q + P.term l := by
  -- perturbations on late ends
  obtain ⟨R₁, hR₁⟩ := (P.isCompact_core.image W.isEndSystem.contMDiff.continuous).bddAbove
  obtain ⟨R₂, hR₂⟩ := hP.isAdapted
  obtain ⟨R', hR, hR1, hRR₁, hRR₂⟩ : ∃ R', R ≤ R' ∧ 1 ≤ R' ∧ R₁ ≤ R' ∧ R₂ ≤ R' :=
    ⟨max (max R 1) (max R₁ R₂), by simp, by simp, by simp, by simp⟩
  obtain ⟨𝓣, D, b, hb, w, K, hk𝓣, hD, hKO, hK, hbK, h⟩ :=
    Family.exists_withTerms_isRegularBelow hG hN hM (fun _ : Unit => hP) hr.isClosed hr.mem hR
      hR1 (fun _ x hx => (hR₁ ⟨x, hx, rfl⟩).trans hRR₁)
      (fun _ k A hA t y ht => hR₂ k A hA t y (hRR₂.trans_lt ht)) hO hOc hV hOV hk fun _ => hr
  have h1 (v) (l) (A : M → FormSpace) : (P.withTerms D v hb).term l A =
      P.term l A + b () l • (D.perturbation (v ())).toFun A :=
    (P.addTerms_term _ _ _ _ l A).trans (congrArg _ (Fintype.sum_unique _))
  refine ⟨_, (h () 0).1, ⟨K, hKO, hK, fun l hl => ⟨rfl, funext fun A => ?_⟩⟩, (h () 0).2,
    fun l => ?_⟩
  · exact (h1 _ l A).trans (add_eq_left.2 ((congrArg (· • _) (hbK l hl)).trans (zero_smul _ _)))
  · exact ⟨rfl, _, (hD.isSlicewise (zero_le_one.trans hR1) hk𝓣 _).smul (b () l),
      funext fun A => (h1 _ l A).trans (add_comm _ _)⟩

end FurtherProofs.Orbifold
