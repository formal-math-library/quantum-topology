/-
Generic perturbations in windows of the ends of a four-orbifold are regular on all bundles which are
the same on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.OtherInnerLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.CarriedDimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.FinitelyMany
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Representatives
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Directed
import Canon.Lemmas.FurtherProofs.Orbifold.Good.DirectionDimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Good.DirectionSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Window.RegularTerms

/-!
# Generic perturbations in windows

On finitely many bundles over a four-orbifold, and on all bundles which are the same on the ends,
the equation is perturbed in a window of the ends, by combinations of functions on the slices.  If
these functions detect all obstructions, then for some small coefficients all solutions of dimension
at most one are regular, on all bundles at once.

## Main result

* `FurtherProofs.Orbifold.exists_forall_isRegularBelow`
-/

open scoped ContDiff Quaternion Topology
open Set Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {β : ℝ}

namespace QuaternionBundle.Ends

omit [T2Space M] in
/-- The dimension of solutions does not depend on the start of the ends. -/
private theorem solutionsUpTo_late (W : F.Ends N ε) (hβ : 0 ≤ β) (Q : Perturbation F) (j : ℤ) :
    (W.late hβ).solutionsUpTo Q j = W.solutionsUpTo Q j := by
  simp only [solutionsUpTo, ofDimension, (W.isShift_late hβ).withLimits_eq]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [Finite κ] in
/-- The later ends meet each part of the orbifold which meets the ends. -/
private theorem exists_pos_late (W : F.Ends N ε) (hβ : 0 ≤ β) {U : Set M} (hU : IsClopen U)
    (h : ∃ y ∈ U, 0 < W.time y) : ∃ y ∈ U, 0 < (W.late hβ).time y := by
  obtain ⟨y, hy, h0⟩ := h
  obtain ⟨k, ⟨t, y⟩, hp, rfl⟩ := W.isEndSystem.exists_map_eq h0
  have ht : 0 < ε k * t := ((W.endAt k).mem_source_map (t, y)).1 hp
  have h1 : IsPreconnected {s : ℝ | 0 < ε k * s} :=
    ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mul ℝ ℝ (ε k))).isPreconnected
  have h2 := (h1.image (fun s => (W.endAt k).map (s, y)) ((W.endAt k).map.continuousOn.comp
    (by fun_prop) fun s hs => ((W.endAt k).mem_source_map (s, y)).2 hs)).subset_isClopen hU
      ⟨_, mem_image_of_mem _ ht, hy⟩
  have h3 : ε k * (ε k * (β + 1)) = β + 1 := by rw [← mul_assoc, W.sign_mul_self, one_mul]
  have h4 : 0 < ε k * (ε k * (β + 1)) := by rw [h3]; positivity
  refine ⟨_, h2 (mem_image_of_mem _ h4), ?_⟩
  rw [W.time_late, W.time_map k (p := (ε k * (β + 1), y)) h4, h3]
  simp

namespace AreWindowTerms

variable {𝒟 : Type} {S : (𝒟 →₀ ℝ) → ∀ k, SliceTerm (N k).bundle} {φ b : ℝ → ℝ} {α : ℝ}
  {P : Perturbation F} {Q : (𝒟 →₀ ℝ) → Perturbation F} (h : W.AreWindowTerms S φ b α β P Q)
  (hβ : 0 ≤ β) (c : 𝒟 →₀ ℝ) (𝒮 : Finset 𝒟) {C : Set M}

/-- The perturbation with the coefficients `c`, changed in the directions of `𝒮`. -/
private def family : Family F (𝒮 → ℝ) :=
  ((h.areDirections hβ).comp ((↑) : 𝒮 → 𝒟)).family (P + Q c)

omit [T2Space M] [Finite κ] in
private theorem family_term (a : 𝒮 → ℝ) (A : M → FormSpace) : (h.family hβ c 𝒮).term a A =
    P.toFun A + (Q c).toFun A + ∑ D, a D • (Q (Finsupp.single D.1 1)).toFun A :=
  ((h.areDirections hβ).comp _).family_term _ a A

include h

omit [T2Space M] [Finite κ] [J.Boundaryless] in
private theorem isWithin_add (hC : {x | α ≤ W.time x} ⊆ C) : (P + Q c).IsWithin C where
  support_subset := union_subset (h.isWithin hC).support_subset
    (h.isWithin_window c hC).support_subset
  eqOn hfg _ hx := congrArg₂ (· + ·) ((h.isWithin hC).eqOn hfg hx)
    ((h.isWithin_window c hC).eqOn hfg hx)

omit [T2Space M] [Finite κ] in
private theorem isWithin_family (hC : {x | α ≤ W.time x} ⊆ C) :
    (h.family hβ c 𝒮).IsWithin C where
  fixedTerm := h.isWithin_add c hC
  localTerm := Sum.rec (fun m => m.elim) fun _ => h.isWithin_window _ hC

omit [T2Space M] [Finite κ] in
private theorem isCylindrical_family (h1 : ∀ t, β ≤ t → φ t = 1 ∧ b t = 0) :
    (h.family hβ c 𝒮).IsCylindrical W :=
  (((h.areDirections hβ).comp _).isCylindricalAfter _ le_rfl
    (h.isCylindricalAfter hβ h1 c)).isCylindrical.of_late

/-- **The dimensions of solutions** for the perturbations which are changed in some directions. -/
private theorem hasDimensionsBelow [∀ k, ConnectedSpace (N k).Slice]
    (h1 : ∀ t, β ≤ t → φ t = 1 ∧ b t = 0) (hN : ∀ k, (N k).term.IsRegular)
    (hWC : ∀ x, 0 < W.time x → x ∈ C) (hα : {x | α ≤ W.time x} ⊆ C) {k : ℤ}
    (hk : ((P + Q c).family Unit).IsRegularBelow W C univ k) :
    (h.family hβ c 𝒮).HasDimensionsBelow W C {0} (𝒮.card + min (k + 1) 0) := by
  have h2 := ((h.areDirections hβ).comp ((↑) : 𝒮 → 𝒟)).hasDimensionsBelow hN
    (fun _ => h.isWithin_window _ hα) (h.isCylindricalAfter hβ h1 c) (hk.late hβ)
  rw [Fintype.card_coe] at h2
  exact h2.of_late hWC

section

variable {T' : MetricFrame I M 4} {F' : QuaternionBundle T'} {hF : F'.IsRelative F C}
  {hWC : ∀ x, 0 < W.time x → x ∈ C} {P' : Perturbation F'} {Q' : (𝒟 →₀ ℝ) → Perturbation F'}
  (h' : (hF.ends W hWC).AreWindowTerms S φ b α β P' Q')
include h'

omit [T2Space M] [Finite κ] [I.Boundaryless] [J.Boundaryless] in
/-- The same terms on both bundles. -/
private theorem toFun_eq {A A' : M → FormSpace} (hA : F.IsConnection A) (hA' : F'.IsConnection A')
    (hAA' : EqOn A A' C) : P'.toFun A' = P.toFun A ∧ (Q' c).toFun A' = (Q c).toFun A :=
  ⟨(hF.toFun_eq_of_hasTerms hWC h.hasTerms h'.hasTerms hA' hA hAA').symm,
    (hF.toFun_eq_of_hasTerms hWC (h.hasTerms_window c) (h'.hasTerms_window c) hA' hA hAA').symm⟩

omit [Finite κ] in
/-- **Regular perturbations** are regular on both bundles. -/
private theorem isRegularBelow_of_isRelative (hα : {x | α ≤ W.time x} ⊆ C) {k : ℤ}
    (hk : ((P + Q c).family Unit).IsRegularBelow W C univ k) :
    ((P' + Q' c).family Unit).IsRegularBelow (hF.ends W hWC) C univ k :=
  (hk.carryFamily hF).congr ⟨h'.isWithin_add c hα, fun m => m.elim⟩ fun l => ⟨rfl, fun A hA => by
    obtain ⟨B, hB, hBA⟩ := hF.exists_eqOn hk.isClosed hA
    rw [hF.term_carryFamily hk.isClosed hk.isWithin hB hA hBA, Perturbation.family_term,
      Perturbation.family_term]
    exact congrArg₂ (· + ·) (h.toFun_eq c h' hB hA hBA).1 (h.toFun_eq c h' hB hA hBA).2⟩

omit [Finite κ] in
/-- The same problems on both bundles. -/
private theorem coincides (hC : IsClosed C) (hα : {x | α ≤ W.time x} ⊆ C) :
    ((h'.family hβ c 𝒮).problem fun _ _ => ()).Coincides
      ((hF.carryFamily hC (h.isWithin_family hβ c 𝒮 hα)).problem fun _ _ => ()) :=
  Family.coincides fun l => ⟨rfl, fun A hA => by
    obtain ⟨B, hB, hBA⟩ := hF.exists_eqOn hC hA
    rw [hF.term_carryFamily hC _ hB hA hBA, family_term, family_term,
      (h.toFun_eq c h' hB hA hBA).1, (h.toFun_eq c h' hB hA hBA).2]
    simp only [(h.toFun_eq _ h' hB hA hBA).2]⟩

/-- **Solutions for other coefficients** are solutions of the family of directions. -/
private theorem exists_mem_solutions [∀ k, ConnectedSpace (N k).Slice] (hS : IsLinearSystem S)
    (h1 : ∀ t, β ≤ t → φ t = 1 ∧ b t = 0) (hN : ∀ k, (N k).term.IsRegular) (hC : IsClosed C)
    (hα : {x | α ≤ W.time x} ⊆ C) {c' : 𝒟 →₀ ℝ} (hc' : c'.support ⊆ 𝒮) {A : M → FormSpace} {j : ℤ}
    (hA : A ∈ (hF.ends W hWC).solutionsUpTo (P' + Q' (c + c')) j) :
    ∃ x, ∃ d ≤ 𝒮.card + j, ((fun D => c' D.1), A) ∈
      ((hF.carryFamily hC (h.isWithin_family hβ c 𝒮 hα)).problem fun _ _ => ()).solutions
        ((hF.ends W hWC).ofDimension
          ((hF.carryFamily hC (h.isWithin_family hβ c 𝒮 hα)).problem fun _ _ => ()) x d) := by
  obtain ⟨x, d, hd, hA, hx, hAd⟩ := hA
  have h2 := ((hF.ends W hWC).isShift_late hβ).withLimits_eq x
  have h3 := h.coincides hβ c 𝒮 h' hC hα
  obtain ⟨hs, -, L, hL, hLd⟩ := (((h'.areDirections hβ).comp ((↑) : 𝒮 → 𝒟)).mem_solutions_iff
    (Q := P' + Q' c) (c := fun D => c' D.1) (fun A hA => by
      rw [h'.toFun_add hS c c' hA, Finsupp.sum_of_support_subset c' hc' _ (by simp),
        ← Finset.sum_coe_sort]) hN (h'.isCylindricalAfter hβ h1 c).isCylindrical.isAdapted).2
          ⟨hA, h2.superset hx, hAd⟩
  rw [Fintype.card_coe] at hLd
  exact ⟨x, _, by gcongr, h3.isSolution_iff.2 hs, hx, L,
    (h3.isLinearization_iff hs.isField).2 hL, hLd⟩

end

end AreWindowTerms

end QuaternionBundle.Ends

end

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M]
  [BorelSpace M] {κ : Type} [Finite κ] {ε : κ → ℝ} {η : Type} [Finite η]
  {N : η → κ → SliceDatum J} {T : η → MetricFrame I M 4} {F : ∀ p, QuaternionBundle (T p)}
  {W : ∀ p, (F p).Ends (N p) ε} {C : Set M} {𝒟 : Type} [Infinite 𝒟]
  {S : ∀ p, (𝒟 →₀ ℝ) → ∀ k, SliceTerm (N p k).bundle} {φ b : ℝ → ℝ} {α β : ℝ}

/-- **Regular perturbations in windows of the ends**, for all bundles which are one of finitely many
near `C`. -/
theorem exists_forall_isRegularBelow (hS : ∀ p, IsLinearSystem (S p)) (hφ : ContDiff ℝ ∞ φ)
    (hb : ContDiff ℝ ∞ b) (hα : 0 < α) (h0 : ∀ t ≤ α, φ t = 0 ∧ b t = 0)
    (h1 : ∀ t, β ≤ t → φ t = 1 ∧ b t = 0) (hN : ∀ p k, (N p k).IsMorse)
    (hNs : ∀ p k, (N p k).term.IsSmoothTerm)
    (hN' : ∀ p k s t, (((N p k).family Unit).problem fun _ _ => ()).IsRegularTo
      {z | z.2 ∈ (N p k).cylinder.between (fun _ => s) fun _ => t} 1)
    (hC : IsClosed C) (hWC : ∀ p x, 0 < (W p).time x → x ∈ C)
    (hCW : ∀ p U, IsClopenOnStrata I U → (U ∩ C).Nonempty → ∃ y ∈ U, 0 < (W p).time y)
    (hM : ∀ p U, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < (W p).time y) (hM' : IsSharp I M)
    (hν : HasIndexStep 2 I M) (hI : ∀ x : M, ¬IsClopenOnStrata I {x})
    (hI' : ∀ x : M, HasSignChart 4 I x) {s : (𝒟 →₀ ℝ) → Prop} {c₀ : 𝒟 →₀ ℝ} (hc₀ : s c₀)
    (hs : ∀ c, s c → ∀ 𝒮 : Finset 𝒟, ∃ δ > 0, ∀ c' : 𝒟 →₀ ℝ, c'.support ⊆ 𝒮 →
      (∀ D, |c' D| < δ) → s (c + c')) {j₀ : ℤ}
    (hd : ∀ p {T' : MetricFrame I M 4} {F' : QuaternionBundle T'} (h : F'.IsRelative (F p) C)
      {P : Perturbation F'} {Q : (𝒟 →₀ ℝ) → Perturbation F'},
        (h.ends (W p) (hWC p)).AreWindowTerms (S p) φ b α β P Q → ∀ c, s c →
          (h.ends (W p) (hWC p)).solutionsUpTo (P + Q c) j₀ = ∅ ∧
            ∀ A ∈ (h.ends (W p) (hWC p)).solutionsUpTo (P + Q c) 1,
              (P + Q c).IsOntoWith (range fun D => Q (Finsupp.single D 1)) A) :
    ∃ c, s c ∧ ∀ p (P : Perturbation (F p)) (Q : (𝒟 →₀ ℝ) → Perturbation (F p)),
      (W p).AreWindowTerms (S p) φ b α β P Q →
        ((P + Q c).family Unit).IsRegularBelow (W p) C univ 1 := by
  classical
  have hβ : 0 ≤ β := (hα.trans (lt_of_not_ge fun h =>
    zero_ne_one ((h0 α le_rfl).1.symm.trans (h1 α h).1))).le
  have hNc (p k) : ConnectedSpace (N p k).Slice := (hN p k).connectedSpace
  have hNr (p k) := (hN p k).isRegular
  have hαC (p) : {x | α ≤ (W p).time x} ⊆ C := fun x hx => hWC p x (hα.trans_le hx)
  -- one bundle of each kind, with its terms
  choose ι hι T' F' hF hF' hFF using fun p => (F p).exists_representatives hC
    ((W p).isEndSystem.isCompact_le 0) (fun x hx => not_lt.1 fun h => hx (hWC p x h)) (hαC p)
  choose P₀ Q₀ h₀ using fun p => (hS p).exists_areWindowTerms (W p) (hNs p) hφ hb hα h0 h1
  choose P Q hPQ using fun p i => (hS p).exists_areWindowTerms ((hF p i).ends (W p) (hWC p)) (hNs p)
    hφ hb hα h0 h1
  obtain ⟨S₀, hS₀⟩ := Infinite.exists_subset_card_eq 𝒟 j₀.natAbs
  obtain ⟨π, hπ, hreg⟩ := QuaternionBundle.Ends.AreDirections.exists_forall_isOntoWith_empty
    (ι := Σ p, ι p) (W := fun i => ((hF i.1 i.2).ends (W i.1) (hWC i.1)).late hβ)
    (Q := fun π i => P i.1 i.2 + Q i.1 i.2 (c₀ + π)) (p := fun π => s (c₀ + π)) (j₀ := j₀)
    (S₀ := S₀)
    (fun i => (hPQ i.1 i.2).areDirections hβ)
    (fun i D => ((hPQ i.1 i.2).hasSmoothBounds _).isSmoothTerm)
    (fun i D => (hPQ i.1 i.2).hasSmoothBounds _) (fun i => hN i.1) (fun i => hN' i.1)
    (fun i U hU hU' => QuaternionBundle.Ends.exists_pos_late _ hβ hU (hM i.1 U hU hU'))
    (fun π i => (hPQ i.1 i.2).isSmoothTerm.add ((hPQ i.1 i.2).hasSmoothBounds _).isSmoothTerm)
    (fun π i => (hPQ i.1 i.2).isCylindricalAfter hβ h1 _)
    (fun π c i A hA => by
      rw [← add_assoc]
      exact (hPQ i.1 i.2).toFun_add (hS i.1) _ _ hA)
    (by simpa using hc₀)
    (fun π hπ 𝒮 => by simpa only [add_assoc] using hs _ hπ 𝒮)
    (fun i => by
      rw [QuaternionBundle.Ends.solutionsUpTo_late]
      exact (hd i.1 (hF i.1 i.2) (hPQ i.1 i.2) _ (by simpa using hc₀)).1)
    (fun π hπ i => by
      rw [QuaternionBundle.Ends.solutionsUpTo_late]
      exact (hd i.1 (hF i.1 i.2) (hPQ i.1 i.2) _ hπ).2)
    (fun π hπ j hj₀ hj hreg 𝒮 h𝒮 => by
      have hk (p) : ((P₀ p + Q₀ p (c₀ + π)).family Unit).IsRegularBelow (W p) C univ (j - 1) :=
        (h₀ p).isRegularBelow hα hC (hWC p) (hF p) (hF' p) (hPQ p) fun i A hA =>
          hreg ⟨p, i⟩ A (by rwa [QuaternionBundle.Ends.solutionsUpTo_late])
      obtain ⟨m, hm⟩ : ∃ m : ℕ, 𝒮.card + min (j - 1 + 1) 0 = (m : ℤ) :=
        Int.eq_ofNat_of_zero_le (by have := Finset.card_le_card h𝒮; omega)
      refine ⟨⟨2 + m, by omega, fun i => ?_⟩, fun {τ} l ρ c i A hρ hc𝒮 hc hA => ?_⟩
      · have hi := hPQ i.1 i.2
        have h2 := hi.hasDimensionsBelow hβ (c₀ + π) 𝒮 h1 (hNr i.1) (hWC i.1) (hαC i.1)
          ((h₀ i.1).isRegularBelow_of_isRelative _ hi (hαC i.1) (hk i.1))
        rw [hm] at h2
        exact (h2.hasRegluedDimensions.hasInnerLimits hν (hi.isCylindrical_family hβ _ 𝒮 h1)
          (hNr i.1) hM' (hM i.1) (fun x hx =>
            ((hF i.1 i.2).ends (W i.1) (hWC i.1)).isEndSystem.hasOuterExtension_of_mem
              (fun U hU hx' => hCW i.1 U hU ⟨x, hx', hx⟩) fun k =>
                (((hF i.1 i.2).ends (W i.1) (hWC i.1)).endAt k).isIdentification)
          hI fun x _ => hI' x).late hβ
      · obtain ⟨p, hp⟩ : ∃ p, ∀ᶠ n in l, (i n).1 = p :=
          Ultrafilter.eventually_exists_iff.1 (.of_forall fun n => ⟨_, rfl⟩)
        have h2 (n : τ) : ∃ m, (∃ q, i m = ⟨p, q⟩) ∧ ((i n).1 = p → m = n) := by
          by_cases hn : (i n).1 = p
          · exact ⟨n, ⟨hn ▸ (i n).2, by subst hn; rfl⟩, fun _ => rfl⟩
          · obtain ⟨m, hm⟩ := hp.exists
            exact ⟨m, ⟨hm ▸ (i m).2, by subst hm; rfl⟩, fun h => absurd h hn⟩
        choose g hg hgn using h2
        choose q hq using hg
        have h3 (n : τ) := (h₀ p).exists_mem_solutions hβ (c₀ + π) 𝒮 (hPQ p (q n)) (hS p) h1 (hNr p)
          hC (hαC p) (hc𝒮 (g n)) (A := A (g n)) (j := j) (by
            have h4 := hA (g n)
            rw [hq n, QuaternionBundle.Ends.solutionsUpTo_late, ← add_assoc] at h4
            exact h4)
        choose x d hd hz using h3
        have h4 := (h₀ p).hasDimensionsBelow hβ (c₀ + π) 𝒮 h1 (hNr p) (hWC p) (hαC p) (hk p)
        rw [hm] at h4
        obtain ⟨m₀, hm₀⟩ := (Family.HasRegluedDimensions.eventually_areIsomorphicAlong hC (hWC p)
          subset_rfl (hCW p) hM' hI hI'
          (fun n => (h4.carryFamily (hF p (q n))).hasRegluedDimensions) hν
          ((h₀ p).isCylindrical_family hβ _ 𝒮 h1) (hM p) hα
          ((h₀ p).isWithin_family hβ _ 𝒮 subset_rfl) (hN p) hρ (mem_singleton 0)
          (tendsto_pi_nhds.2 fun D => (hc D.1).congr' (hp.mono fun n hn =>
            congrArg (fun m => c m D.1) (hgn n hn).symm))
          (fun n => by have := hd n; omega) hz).exists
        refine ⟨⟨p, q m₀⟩, ?_⟩
        filter_upwards [hp, hm₀] with n hn h5
        rw [hFF p _ _ h5, ← hq n, hgn n hn])
  refine ⟨c₀ + π, hπ, fun p P' Q' h' => h'.isRegularBelow hα hC (hWC p) (hF p) (hF' p) (hPQ p)
    fun i A hA => hreg ⟨p, i⟩ A ?_⟩
  rwa [QuaternionBundle.Ends.solutionsUpTo_late]

end FurtherProofs.Orbifold
