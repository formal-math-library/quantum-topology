/-
Regular perturbations in windows of the ends of a four-orbifold, for many bundles at once.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.IsomorphicProblems
import Canon.Lemmas.FurtherProofs.Orbifold.Window.Terms

/-!
# Regular perturbations in windows

Bundles over a four-orbifold which are the same on the ends carry the same perturbations in windows
of the ends.  If the solutions of small dimension are regular on one bundle of each kind, then they
are so on all of them.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsRelative.toFun_eq_of_hasTerms`
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreWindowTerms.isRegularBelow`
-/

open scoped RealInnerProductSpace
open Set MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {𝒟 : Type*}
  {S : (𝒟 →₀ ℝ) → ∀ k, SliceTerm (N k).bundle} {φ b : ℝ → ℝ} {α β : ℝ} {P : Perturbation F}
  {Q : (𝒟 →₀ ℝ) → Perturbation F} {C : Set M}

/-- Terms of the slices, with the same weight, on bundles which are the same near `C`. -/
theorem QuaternionBundle.IsRelative.toFun_eq_of_hasTerms {T' : MetricFrame I M 4}
    {F' : QuaternionBundle T'} (h : F'.IsRelative F C) (hWC : ∀ x, 0 < W.time x → x ∈ C)
    {R : ∀ k, SliceTerm (N k).bundle} {P' : Perturbation F'} (hP : W.HasTerms φ R P)
    (hP' : (h.ends W hWC).HasTerms φ R P') {A B : M → FormSpace} (hA : F'.IsConnection A)
    (hB : F.IsConnection B) (hBA : EqOn B A C) : P.toFun B = P'.toFun A := funext fun x => by
  rcases le_or_gt (W.time x) 0 with hx | hx
  · rw [hP.toFun_eq_zero hB hx, hP'.toFun_eq_zero hA hx]
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hx
    have h1 := ((W.endAt k).mem_source_map p).1 hp
    have h2 : (W.toEnd k).slice B p.1 = ((h.ends W hWC).toEnd k).slice A p.1 := funext fun y =>
      congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ)
        (hBA (hWC _ (h1.trans_eq (W.time_map k (p := (p.1, y)) h1).symm)))
    refine (hP.isWeightedTerm k B hB p.1 h1 p.2).trans (Eq.trans ?_
      (hP'.isWeightedTerm k A hA p.1 h1 p.2).symm)
    rw [h2]

variable [J.Boundaryless] [I.Boundaryless] [T2Space M] [Finite κ]

/-- Solutions of small dimension are regular if the linearised equation is onto there. -/
private theorem isRegularTo_of_isOntoWith (W : F.Ends N ε) {k : ℤ}
    (h : ∀ A ∈ W.solutionsUpTo P k, P.IsOntoWith ∅ A) (x : ∀ k, (N k).CriticalClass) :
    P.problem.IsRegularTo {z | z.2 ∈ W.withLimits x} k := by
  rintro ⟨⟨⟩, A⟩ ⟨hs, hx⟩ L hL hF hk
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hC := F.imaginaryForms.isEmbedded hC
  have h1 := Perturbation.linearization_apply hL hs.isField.1 hs.isField.2 hC
  have h2 : (P.sliceDeriv hs.isField.1 hs.isField.2 hC 0).IsFredholm :=
    (congrArg ContinuousLinearMap.IsFredholm (ContinuousLinearMap.ext fun K =>
      congrArg Prod.fst (h1 ((), K)))).mp (FloerAnalysis.isFredholm_equiv_comp hF
        (ContinuousLinearEquiv.uniqueProd ℝ _ Unit).symm
          (ContinuousLinearEquiv.prodUnique ℝ _ Unit)).1
  have h3 := h2.surjective_coprod (L := (0 : Unit →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume))
    fun p hp _ => h A ⟨x, _, hk, hs, hx, L, hL, hF, rfl⟩ hs.isField.1 hs.isField.2 hC p hp
      fun R hR => hR.elim
  intro y
  obtain ⟨⟨_, K⟩, hK⟩ := h3 y.1
  exact ⟨((), K), (h1 _).trans (Prod.ext (by simpa using hK) rfl)⟩

/-- **One bundle of each kind**: if the solutions of dimension at most `k` are regular there, then
they are so on all bundles which are the same near `C`. -/
theorem QuaternionBundle.Ends.AreWindowTerms.isRegularBelow (h : W.AreWindowTerms S φ b α β P Q)
    (hα : 0 < α) (hC : IsClosed C) (hWC : ∀ x, 0 < W.time x → x ∈ C) {ι : Type*}
    {T' : ι → MetricFrame I M 4} {F' : ∀ i, QuaternionBundle (T' i)}
    (hF : ∀ i, (F' i).IsRelative F C)
    (hF' : ∀ (T'' : MetricFrame I M 4) (F'' : QuaternionBundle T''), F''.IsRelative F C →
      ∃ i, F.AreIsomorphicAlong {x | α ≤ W.time x} F'' (F' i))
    {P' : ∀ i, Perturbation (F' i)} {Q' : ∀ i, (𝒟 →₀ ℝ) → Perturbation (F' i)}
    (h' : ∀ i, ((hF i).ends W hWC).AreWindowTerms S φ b α β (P' i) (Q' i)) {c : 𝒟 →₀ ℝ} {k : ℤ}
    (hk : ∀ i, ∀ A ∈ ((hF i).ends W hWC).solutionsUpTo (P' i + Q' i c) k,
      (P' i + Q' i c).IsOntoWith ∅ A) :
    ((P + Q c).family Unit).IsRegularBelow W C univ k := by
  have hR {D : Set M} (hD : {x | α ≤ W.time x} ⊆ D) : ((P + Q c).family Unit).IsWithin D :=
    have h2 := h.isWithin hD
    have h3 := h.isWithin_window c hD
    ⟨⟨union_subset h2.support_subset h3.support_subset, fun hfg x hx =>
      congrArg₂ (· + ·) (h2.eqOn hfg hx) (h3.eqOn hfg hx)⟩, Empty.rec⟩
  have hαC : {x | α ≤ W.time x} ⊆ C := fun x hx => hWC x (hα.trans_le hx)
  refine ⟨hC, hWC, hR hαC, fun {T'' F''} hF'' x => ?_⟩
  obtain ⟨i, hi⟩ := hF' T'' F'' hF''
  refine hi.isRegularTo hα hF'' (hF i) hC hWC (hR hαC) (hR subset_rfl) ?_
  -- the terms on the representative
  have h2 : (P' i + Q' i c).problem.Coincides
      (((hF i).carryFamily hC (hR hαC)).problem fun _ _ => ()) := by
    refine ⟨rfl, rfl, fun {A w} l hA hw => ?_⟩
    have h3 := hA.1.add (QuaternionBundle.isConnection_toForm hw)
    obtain ⟨B, hB, hBA⟩ := (hF i).exists_eqOn hC h3
    refine ((hF i).term_carryFamily hC (hR hαC) hB h3 hBA l).trans ?_
    rw [Perturbation.family_term]
    refine (congrArg₂ (· + ·) ((hF i).toFun_eq_of_hasTerms hWC h.hasTerms (h' i).hasTerms h3 hB hBA)
      ((hF i).toFun_eq_of_hasTerms hWC (h.hasTerms_window c) ((h' i).hasTerms_window c) h3 hB
        hBA)).trans (congrFun ((P' i + Q' i c).family_term l) _).symm
  exact h2.isRegularTo_iff.2 ((isRegularTo_of_isOntoWith _ (hk i) x).mono fun z hz => hz.1)

end FurtherProofs.Orbifold
