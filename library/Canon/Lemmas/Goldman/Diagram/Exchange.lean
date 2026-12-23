/-
Exchanging two curves of a diagram in height.
-/
import Canon.Lemmas.Goldman.Diagram.SwitchValue

/-!
# Exchanging two curves

Of two curves of a diagram let the first be above the second at all their common points in a
link `L` and below it at all of them in `L'`.  Changing the crossings one after the other gives
`[L] - [L'] = (A - A⁻¹) ∑ ([L₀] - [L∞])`, a sum over the common points, and the value of a class
function on the right is the sum of the values of the crossings.

## Main definitions and results

* `Goldman.IsDiagram.mixedPoints`: the common points of the two curves, by their parameters in
  `[0, 1)`.
* `Goldman.IsDiagram.crossValue`: the value of a common point.
* `Goldman.IsDiagram.exists_exchange`: the difference of the two links.
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace Goldman

open FundamentalGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H F] [IsManifold J ∞ F]
  {γ : Fin 2 → ℝ → F}

namespace IsDiagram

/-- The parameters in `[0, 1)²` of the common points of the two curves. -/
def mixedPoints (h : IsDiagram J γ) : Finset (ℝ × ℝ) :=
  (((h.finite_meetings 0 1 0 1).subset fun _ hp =>
    ⟨⟨Ico_subset_Icc_self hp.1.1, Ico_subset_Icc_self hp.1.2⟩, hp.2,
      fun hs => by simpa using congrArg Fin.val hs.1⟩) :
    {p : ℝ × ℝ | p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧ γ 0 p.1 = γ 1 p.2}.Finite).toFinset

/-- Membership among the common points. -/
theorem mem_mixedPoints (h : IsDiagram J γ) {p : ℝ × ℝ} :
    p ∈ h.mixedPoints ↔ p ∈ Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 ∧ γ 0 p.1 = γ 1 p.2 :=
  Set.Finite.mem_toFinset _

/-- The common point of a pair of parameters, by parameters in `[0, 1)`. -/
theorem fract_mem_mixedPoints (h : IsDiagram J γ) {t t' : ℝ} (heq : γ 0 t = γ 1 t') :
    (Int.fract t, Int.fract t') ∈ h.mixedPoints :=
  h.mem_mixedPoints.2 ⟨⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩,
    Int.fract_nonneg t', Int.fract_lt_one t'⟩,
    (h.fract_meeting heq fun hs => by simpa using congrArg Fin.val hs.1).1⟩

/-- Two common points in `[0, 1)²` with the same parameter on one of the curves are equal. -/
theorem mixedPoints_ext (h : IsDiagram J γ) {p q : ℝ × ℝ} (hp : p ∈ h.mixedPoints)
    (hq : q ∈ h.mixedPoints) (hs : SameParam (0 : Fin 2) p.1 0 q.1 ∨ SameParam (1 : Fin 2) p.2 1 q.2) :
    p = q := by
  obtain ⟨⟨hp1, hp2⟩, hpe⟩ := h.mem_mixedPoints.1 hp
  obtain ⟨⟨hq1, hq2⟩, hqe⟩ := h.mem_mixedPoints.1 hq
  have key : ∀ {s s' : ℝ} {i : Fin 2}, s ∈ Ico (0 : ℝ) 1 → s' ∈ Ico (0 : ℝ) 1 →
      SameParam i s i s' → s = s' := by
    rintro s s' i hs hs' ⟨-, k, hk⟩
    have h1 : (k : ℝ) < 1 := by linarith [hs'.2, hs.1]
    have h2 : (-1 : ℝ) < k := by linarith [hs'.1, hs.2]
    have h1' : k < 1 := by exact_mod_cast h1
    have h2' : -1 < k := by exact_mod_cast h2
    rw [show k = 0 by omega, Int.cast_zero, add_zero] at hk
    exact hk.symm
  have h01 : ∀ {s s' : ℝ}, ¬ SameParam (0 : Fin 2) s 1 s' := fun hs => by
    simpa using congrArg Fin.val hs.1
  rcases hs with hs | hs
  · rcases h.eq_or_eq 0 p.1 1 p.2 1 q.2 hpe (by rw [← hqe, h.apply_eq_of_sameParam hs]) h01 with
      h' | h'
    · exact absurd h' h01
    · exact Prod.ext (key hp1 hq1 hs) (key hp2 hq2 h')
  · rcases h.eq_or_eq 0 p.1 1 p.2 0 q.1 hpe
      (by rw [hqe, h.apply_eq_of_sameParam hs, ← hpe]) h01 with h' | h'
    · exact Prod.ext (key hp1 hq1 h') (key hp2 hq2 hs)
    · exact absurd h'.symm h01

open Classical in
/-- The value of a common point of the two curves: minus the sign of the crossing times
`G (α β) - G (α β⁻¹)`; it is zero for parameters of different points. -/
def crossValue [PathConnectedSpace F] (h : IsDiagram J γ) (o : Manifold.Orientation J F) {x : F}
    {S : Type*} [CommRing S] (G : FundamentalGroup F x → S) (p : ℝ × ℝ) : S :=
  if heq : γ 0 p.1 = γ 1 p.2 then
    (if 0 < crossSign o (γ 0 p.1) (pathVelocity J (γ 0) p.1) (pathVelocity J (γ 1) p.2) then (-1 : S)
      else 1) * h.pairValue G heq
  else 0

/-- **Exchanging two curves.**  If the first curve is above the second at all common points for
the heights `g` and below for `g'`, and each curve meets itself in the same order, then in every
skein module the difference of the links is `A - A⁻¹` times a sum of differences of smoothings,
on which a function given by the products of the values `-G` on shadows of components takes the
sum of the values of the common points. -/
theorem exists_exchange [PathConnectedSpace F] (h : IsDiagram J γ) (hE : finrank ℝ E = 2)
    (o : Manifold.Orientation J F) {g g' : Fin 2 → ℝ → ℝ} (hg : IsHeights γ g)
    (hg' : IsHeights γ g') (habove : ∀ t t', γ 0 t = γ 1 t' → g 1 t' < g 0 t)
    (hbelow : ∀ t t', γ 0 t = γ 1 t' → g' 0 t < g' 1 t')
    (hself : ∀ i t t', γ i t = γ i t' → ¬ SameParam i t i t' → g i t < g i t' → g' i t < g' i t')
    {r r' : ℝ} (hr : IsGap γ g r) (hr' : IsGap γ g' r')
    {L L' : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = Skein.bandSet (liftBands γ g r))
    (hL' : (L' : Set (F × ℝ)) = Skein.bandSet (liftBands γ g' r'))
    {x : F} {S : Type*} [CommRing S] {G : FundamentalGroup F x → S}
    (hconj : ∀ a g, G (a * g * a⁻¹) = G g) (hinv : ∀ g, G g⁻¹ = G g)
    (Ψ : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) → S)
    (hΨ : ∀ (k : ℕ) (L : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
      (c : Fin k → C(Circle, F × ℝ)), L.HasCores c → ∀ δ : Fin k → FundamentalGroup F x,
      (∀ i, RepresentsLoop (δ i) (ContinuousMap.fst.comp (c i))) → Ψ L = ∏ i, -G (δ i))
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ P : List (Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) ×
        Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
      Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A L -
          Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A L' =
        ((A : R) - ((A⁻¹ : Rˣ) : R)) •
          (P.map fun q => Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A q.1 -
            Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A q.2).sum ∧
      (P.map fun q => Ψ q.1 - Ψ q.2).sum = ∑ p ∈ h.mixedPoints, h.crossValue o G p := by
  classical
  have h01 : ∀ {s s' : ℝ}, ¬ SameParam (0 : Fin 2) s 1 s' := fun hs => by
    simpa using congrArg Fin.val hs.1
  have hper : ∀ {g : Fin 2 → ℝ → ℝ}, IsHeights γ g → ∀ i s, g i (Int.fract s) = g i s := by
    intro g hg i s
    rw [← Int.self_sub_floor]
    simpa using (hg.periodic i).sub_int_mul_eq (x := s) ⌊s⌋
  -- a system of heights ordered as `g` outside the set `T` of common points
  suffices key : ∀ T ⊆ h.mixedPoints, ∀ (f : Fin 2 → ℝ → ℝ), IsHeights γ f →
      (∀ p ∈ h.mixedPoints, (p ∈ T → f 0 p.1 < f 1 p.2) ∧ (p ∉ T → f 1 p.2 < f 0 p.1)) →
      (∀ i t t', γ i t = γ i t' → ¬ SameParam i t i t' → g i t < g i t' → f i t < f i t') →
      ∀ (ρ : ℝ), IsGap γ f ρ → ∀ M : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (M : Set (F × ℝ)) = Skein.bandSet (liftBands γ f ρ) →
      ∃ P : List (Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) ×
          Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
        Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A L -
            Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A M =
          ((A : R) - ((A⁻¹ : Rˣ) : R)) •
            (P.map fun q => Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A q.1 -
              Skein.SkeinModule.mk (o.prod Manifold3.realLine) R A q.2).sum ∧
        (P.map fun q => Ψ q.1 - Ψ q.2).sum = ∑ p ∈ T, h.crossValue o G p by
    exact key h.mixedPoints Finset.Subset.rfl g' hg'
      (fun p hp => ⟨fun _ => hbelow _ _ (h.mem_mixedPoints.1 hp).2, fun hn => absurd hp hn⟩)
      hself r' hr' L' hL'
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ f hf hord hselff ρ hρ M hM
    refine ⟨[], ?_, by simp⟩
    have hsame : SameOrder γ g f := by
      intro i t j t' heq hne hlt
      fin_cases i <;> fin_cases j
      · exact hselff 0 t t' heq hne hlt
      · exact absurd hlt (habove t t' heq).not_gt
      · have := (hord _ (h.fract_mem_mixedPoints heq.symm)).2 (Finset.notMem_empty _)
        rwa [hper hf, hper hf] at this
      · exact hselff 1 t t' heq hne hlt
    rw [Skein.SkeinModule.mk_eq_of_isotopic (o.prod Manifold3.realLine) R A
      (bandIsotopic_of_sameOrder h hg hf hr hρ hsame hL hM).isotopic]
    simp
  | insert p T hpT ih =>
    intro hsub f hf hord hselff ρ hρ M hM
    have hpS : p ∈ h.mixedPoints := hsub (Finset.mem_insert_self p T)
    obtain ⟨-, hpe⟩ := h.mem_mixedPoints.1 hpS
    obtain ⟨a₀, ha₀, hchart⟩ := h.exists_crossingChart o hE hpe h01
    obtain ⟨Γ, hΓ⟩ := hchart a₀ ha₀ le_rfl
    set σ := crossSign o (γ 0 p.1) (pathVelocity J (γ 0) p.1) (pathVelocity J (γ 1) p.2) with hσ
    set f' := crossHeights (crossWindows (0 : Fin 2) p.1 1 p.2 σ a₀) f 1 with hf'def
    have hf' : IsHeights γ f' := hΓ.isHeights_cross h hf one_ne_zero
    have hp' : f' 1 p.2 < f' 0 p.1 := by
      rcases hΓ.crossHeights_meeting h f 1 hpe h01 with ⟨-, -, hn, -⟩ | ⟨-, -, e1, e2⟩ |
        ⟨hs, -⟩
      · exact absurd (SameParam.refl 0 p.1) hn
      · rw [hf'def, e1, e2]; norm_num
      · exact absurd hs.symm h01
    have hkeep : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → ¬ SameParam 0 p.1 i t →
        ¬ SameParam 1 p.2 i t → f' i t = f i t ∧ f' j t' = f j t' := by
      intro i t j t' heq hne hn hn'
      rcases hΓ.crossHeights_meeting h f 1 heq hne with ⟨e1, e2, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
      · exact ⟨e1, e2⟩
      · exact absurd hs hn
      · exact absurd hs hn'
    obtain ⟨ρ', hρ'⟩ := hf'.exists_isGap h
    let M' : Skein.FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) :=
      ⟨_, 2, _, isBandFamily_liftBands h hf'.contDiff hf'.periodic hρ', rfl⟩
    obtain ⟨P, hP, hPv⟩ := ih (fun q hq => hsub (Finset.mem_insert_of_mem hq)) f' hf'
      (fun q hq => by
        rcases eq_or_ne q p with rfl | hqp
        · exact ⟨fun hqT => absurd hqT hpT, fun _ => hp'⟩
        · obtain ⟨e1, e2⟩ := hkeep 0 q.1 1 q.2 (h.mem_mixedPoints.1 hq).2 h01
            (fun hs => hqp (h.mixedPoints_ext hpS hq (Or.inl hs)).symm) (fun hs => h01 hs.symm)
          rw [e1, e2]
          exact ⟨fun hqT => (hord q hq).1 (Finset.mem_insert_of_mem hqT),
            fun hqT => (hord q hq).2 (by simp [hqT, hqp])⟩)
      (fun i t t' heq hne hlt => by
        rcases hΓ.crossHeights_meeting h f 1 heq hne with ⟨e1, e2, -⟩ | ⟨hs, hs', -⟩ | ⟨hs, hs', -⟩
        · rw [hf'def, e1, e2]
          exact hselff i t t' heq hne hlt
        · exact absurd (hs.1.trans hs'.1.symm) (by decide)
        · exact absurd (hs.1.trans hs'.1.symm) (by decide))
      ρ' hρ' M' rfl
    obtain ⟨L₀, Li, hmk, hval⟩ := hΓ.exists_switch_value h Fin.zero_ne_one
      (fun j => by fin_cases j <;> simp) hpe hf' hf hp'
      ((hord p hpS).1 (Finset.mem_insert_self p T))
      (fun i t j t' heq hne hn hn' hlt => by
        obtain ⟨e1, e2⟩ := hkeep i t j t' heq hne hn hn'
        rwa [e1, e2] at hlt)
      hρ' hρ (show (M' : Set (F × ℝ)) = Skein.bandSet (liftBands γ f' ρ') from rfl) hM hconj hinv Ψ
      hΨ
    refine ⟨(L₀, Li) :: P, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, smul_add, ← hP, ← hmk R A]
      abel
    · rw [List.map_cons, List.sum_cons, hPv, hval, Finset.sum_insert hpT, crossValue, dif_pos hpe]

end IsDiagram

end Goldman
