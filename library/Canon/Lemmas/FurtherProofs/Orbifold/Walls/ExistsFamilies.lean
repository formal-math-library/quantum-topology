/-
Complete families of equations between the links of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Faces.OtherEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CopiedSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.DetectingPairs
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.EarlySlices
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsCubeTerms

/-!
# Complete families between the links of a cube

The metrics of the families of equations between the links of a cube are those of clocks, and their
terms are given by perturbations of the pairs of links.  These are chosen one after the other: those
of the edges are given, and for all other pairs small perturbations, which act before the first and
after the last change, make the family complete.  Near infinity it is joined from smaller families,
which are complete.

## Main definition

* `FurtherProofs.Orbifold.Passage.IsSolved`: perturbations for which a family is complete.

## Main results

* `FurtherProofs.Orbifold.IsClockCube.exists_isSolved`: the perturbation of one pair.
* `FurtherProofs.Orbifold.IsClockCube.exists_families`: **the families of a cube**.
-/

open scoped Manifold ContDiff
open Set Manifold Filter
open FurtherProofs.InstantonKnot (Slab)
open SingularInstanton (differing endBump)

noncomputable section

namespace FurtherProofs.Orbifold

open SingularCube OrbifoldSpace Bordism

variable {n m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {S : (Fin n → Fin (m + 2)) → FloerSlice}
  {B : Set (Fin n → Fin (m + 2))} {K : ∀ v : B, Wall F (S v).datum r} {t : M → ℝ} {g : ℝ × ℝ → ℝ}
  {f : ℝ × ℝ × ℝ → ℝ} {q : (Fin n → Fin (m + 2)) → M → ℝ} {L : Slab r} {b R R' : ℝ} {O : Set M}
  {V : ∀ s : B, TermSpace (S s).datum} {v u : B}
  {d d' : (Fin n → Fin 2) → (Fin n → Fin 2) → PairTerm n}

/-- **The perturbations `d` solve the problem of a passage**: the perturbation of its two links
exists, and the family with the metrics `Q` and with these terms is complete. -/
structure Passage.IsSolved (p : Passage (K v) (K u))
    (Q : Times (changes v.1 u.1) → p.frame.Stretch) (O : Set M) (b R : ℝ)
    (V : ∀ s : B, TermSpace (S s).datum) (d : (Fin n → Fin 2) → (Fin n → Fin 2) → PairTerm n) :
    Prop where
  exists_isPairTerm : ∃ P, p.IsPairTerm V v u (d (resolution v.1) (resolution u.1)).before
    (d (resolution v.1) (resolution u.1)).after P
  exists_family : ∃ P : Family p.bundle (Times (changes v.1 u.1)), P.metric = Q ∧
    p.HasCubeTerms R V d P ∧ P.IsIn p.ends p.late (p.dataOff O) ∧ p.IsComplete P b

theorem Passage.IsSolved.congr {p : Passage (K v) (K u)}
    {Q : Times (changes v.1 u.1) → p.frame.Stretch} (h : p.IsSolved Q O b R V d)
    (huv : resolution u.1 < resolution v.1)
    (hd : ∀ s r, resolution u.1 ≤ r → r < s → s ≤ resolution v.1 → d' s r = d s r) :
    p.IsSolved Q O b R V d' := by
  obtain ⟨h1, P, h2, h3, h4⟩ := h
  exact ⟨by rwa [hd _ _ le_rfl huv le_rfl], P, h2, h3.congr hd, h4⟩

namespace IsClockCube

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- Functions of the times of the changes between two links, and paths near the ends, are a
perturbation of both links. -/
private theorem exists_isFor (h : IsClockCube t g q K) (huv : u < v)
    {β : Times (changes v.1 u.1) → ℝ} (hβ : ContDiff ℝ ∞ β) (hc : HasCompactSupport β)
    {β' α : ℝ → SumSpace} (hβ' : ContDiff ℝ ∞ β') (hα : ContDiff ℝ ∞ α)
    (hβs : ∀ a, β' a ≠ 0 → a ∈ Icc (5 / 16 : ℝ) (7 / 16))
    (hαs : ∀ a, α a ≠ 0 → a ∈ Icc (5 / 16 : ℝ) (7 / 16)) : ∃ R, PairTerm.IsFor
      ⟨fun τ => β (part (changes v.1 u.1) fun i => τ i.1), β', α⟩ R (resolution v.1)
        (resolution u.1) := by
  have hmem {i : Fin n} (hi : i ∈ differing (resolution v.1) (resolution u.1)) :
      (i, 0) ∈ changes v.1 u.1 := (h.mem_changes_iff huv).2 ⟨rfl, hi⟩
  obtain ⟨C, hC⟩ := hc.isCompact.isBounded.exists_norm_le
  refine ⟨2 * C, ⟨?_, hβ', hα, fun {τ τ' c} hτ => congrArg β (part_congr fun i hi => hτ i.1
    ((h.mem_changes_iff huv).1 hi).2), fun {τ} hτ i hi j hj => ?_, fun {a} ha => ?_,
    fun {a} ha => ?_⟩⟩
  · have h1 : ContDiff ℝ ∞ fun τ : Fin n → ℝ => part (changes v.1 u.1) fun i => τ i.1 :=
      ((part (changes v.1 u.1)).comp
        (LinearMap.funLeft ℝ ℝ Prod.fst)).toContinuousLinearMap.contDiff
    exact hβ.comp h1
  · have h0 : (part (changes v.1 u.1) fun i => τ i.1) ∈ tsupport β := subset_tsupport _ hτ
    have h1 := hC _ h0
    have h2 := abs_le.1 ((norm_le_pi_norm (part (changes v.1 u.1) _).1 (i, 0)).trans h1)
    have h3 := abs_le.1 ((norm_le_pi_norm (part (changes v.1 u.1) _).1 (j, 0)).trans h1)
    rw [part_apply_of_mem _ (hmem hi)] at h2
    rw [part_apply_of_mem _ (hmem hj)] at h3
    linarith [h2.1, h3.2]
  · obtain ⟨h1, h2⟩ := hβs a ha
    exact ⟨by linarith, by linarith, .inl h2⟩
  · obtain ⟨h1, h2⟩ := hαs a ha
    exact ⟨by linarith, by linarith, .inl h2⟩

section Step

variable (h : IsClockCube t g q K) (hf : L.IsNeckClock g f)
  (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hb : 3 ≤ b) (hr : b + 2 ≤ r) (hL : b ≤ L.lower)
  (hL' : L.upper + b ≤ 2 * r) (hO : ∀ x ∈ O, ∀ v : B, x ∉ (K v).core)
  {p : ∀ ⦃v u : B⦄, u < v → Passage (K v) (K u)}
  (a : ∀ ⦃v w u : B⦄ (h : u < w) (h' : w < v), (p (h.trans h')).Neck (p h') (p h))
  {Q : ∀ ⦃v u : B⦄ (h : u < v), Times (changes v.1 u.1) → (p h).frame.Stretch}
  (hQs : ∀ ⦃v u : B⦄ (h : u < v), MetricFrame.IsSmoothFamily (Q h))
  (hQ : ∀ ⦃v u : B⦄ (h : u < v) l, (p h).HasClock t (cubeClock t f q v u l) (Q h l))
  (hQ1 : ∀ ⦃v u : B⦄ (h : u < v) l (x : (p h).part),
    (∀ w, u < w → w < v → (x : M) ∉ (K w).core) → (Q h l).toFun x = 1)
  (hR : 1 ≤ R) (huv : u < v) (ih : ∀ ⦃s w : B⦄ (hws : w < s), u ≤ w → s ≤ v → ¬(s = v ∧ w = u) →
    (p hws).IsSolved (Q hws) O b R V d)
include h hf hM hb hr hL hL' hO a hQs hQ hQ1 hR ih

/-- **The family between two links** looks complete near infinity, if the smaller ones are
complete. -/
theorem exists_isCompleteAlong (hd : ∀ s r, r < s → (d' s r).IsFor R' s r)
    (hdd : ∀ s r, resolution u.1 ≤ r → r < s → s ≤ resolution v.1 →
      ¬(s = resolution v.1 ∧ r = resolution u.1) → d' s r = d s r)
    (h0 : ∃ P, (p huv).IsPairTerm V v u (d' (resolution v.1) (resolution u.1)).before
      (d' (resolution v.1) (resolution u.1)).after P) :
    ∃ P : Family (p huv).bundle (Times (changes v.1 u.1)), P.metric = Q huv ∧
      (p huv).HasCubeTerms R V d' P ∧ P.IsIn (p huv).ends (p huv).late ((p huv).dataOff O) ∧
      P.IsCylindricalAfter (p huv).ends b ∧ P.IsCompleteAlong (p huv).ends (cocompact _) := by
  have hr₀ : 0 < r := by linarith
  have ih' ⦃s w : B⦄ (hws : w < s) (hu : u ≤ w) (hv : s ≤ v) (hc : ¬(s = v ∧ w = u)) :
      (p hws).IsSolved (Q hws) O b R V d' :=
    (ih hws hu hv hc).congr (h.resolution_lt hws) fun s' r' h1 h2 h3 =>
      hdd s' r' ((resolution_mono hu).trans h1) h2 (h3.trans (resolution_mono hv)) fun h4 =>
        hc ⟨h.resolution_inj.1 ((resolution_mono hv).antisymm (h4.1 ▸ h3)),
          h.resolution_inj.1 ((h4.2 ▸ h1).antisymm (resolution_mono hu))⟩
  obtain ⟨P, h1, h2, h3, h4⟩ := h.exists_hasCubeTerms hb hr hO huv (p huv) (hQs huv)
    (fun l x => by
      obtain ⟨G, hG, hG'⟩ := hQ huv l
      exact (hG' x).symm ▸ hG.isStraight (mem_univ _)) (hQ1 huv) hR hd (V := V)
    fun s w hu hws hv => by
      by_cases hc : s = v ∧ w = u
      · obtain ⟨rfl, rfl⟩ := hc
        exact h0
      obtain ⟨D, hD⟩ := (ih' hws hu hv hc).exists_isPairTerm
      have h5 := hd _ _ (h.resolution_lt hws)
      exact h.exists_isPairTerm hr₀ hws le_rfl le_rfl hu hv (p hws) (p huv)
        (fun a ha => ⟨(h5.before_ne_zero ha).1, (h5.before_ne_zero ha).2.1⟩)
          (fun a ha => ⟨(h5.after_ne_zero ha).1, (h5.after_ne_zero ha).2.1⟩) hD
  refine ⟨P, h1, h2, h3, h4, isCompleteAlong_cocompact (a := a) (d := 2 * (r + 4) + 5 / 4)
    h.isLowerSet (fun v hv => h.le_one hv) hM (by linarith) hr hL hL' huv
      ⟨h3.toIsOver, fun l => WallPart.dataOff_subset (h3.mem l)⟩ fun z h₁ h₂ => ?_⟩
  obtain ⟨P', h5, h6, -, h7⟩ := (ih' h₂ h₁.le le_rfl fun h => h₁.ne' h.2).exists_family
  obtain ⟨P'', h8, h9, -, h10⟩ := (ih' h₁ le_rfl h₂.le fun h => h₂.ne h.1).exists_family
  obtain ⟨g₀, hg₀⟩ := exists_isFace_of_le_one (h.le_one v.2) h₁ h₂
  exact ⟨g₀, P', P'', hg₀, h7, h10, h2.isJoinedAlong h hf h₁ h₂ (a h₁ h₂) (fun l => h1 ▸ hQ huv l)
    (fun l => h5 ▸ hQ h₂ l) (fun l => h8 ▸ hQ h₁ l) le_rfl hr₀ hR hd h6 h9 hg₀⟩

/-- **The perturbation of two links** is chosen such that the family between them is complete. -/
theorem exists_isSolved (hd : ∀ s r, r < s → (d s r).IsFor R' s r)
    (h0 : d (resolution v.1) (resolution u.1) = 0) :
    ∃ (x : PairTerm n) (R'' : ℝ), x.IsFor R'' (resolution v.1) (resolution u.1) ∧ ∀ d' R₁,
      (∀ s r, r < s → (d' s r).IsFor R₁ s r) → d' (resolution v.1) (resolution u.1) = x →
      (∀ s r, resolution u.1 ≤ r → r < s → s ≤ resolution v.1 →
        ¬(s = resolution v.1 ∧ r = resolution u.1) → d' s r = d s r) →
      (p huv).IsSolved (Q huv) O b R V d' := by
  have hr₀ : 0 < r := by linarith
  -- the family without this perturbation
  obtain ⟨P₀, e1, e2, e3, -, e4⟩ := h.exists_isCompleteAlong hf hM hb hr hL hL' hO a hQs hQ hQ1 hR
    huv ih hd (fun _ _ _ _ _ _ => rfl) (by
      obtain ⟨P, hP⟩ := h.exists_isPairTerm_smul (V := V) hr₀ le_rfl huv le_rfl (p huv) (φ := 0)
        (ψ := 0) contDiff_const contDiff_const (by simp) (by simp) 0 0
      simp only [smul_zero] at hP
      exact ⟨P, h0 ▸ hP⟩)
  -- perturbations on earlier ends
  obtain ⟨W, hW⟩ := (p huv).exists_areEarlyEnds hr₀.le (b := 15 / 16) (by norm_num) (by norm_num)
  obtain ⟨D, hD, hD'⟩ := (p huv).exists_isDetecting hr₀ V hW
  have hM' (U : Set (p huv).part) (hU : IsClopen U) (hne : U.Nonempty) : ∃ y ∈ U, 0 < W.time y :=
    hW.1.exists_time_pos (p huv).exists_time_pos U (isClopenOnStrata hU) hne
  have hN : ∀ k, (slice (fun _ : Unit => S v) (fun _ : Unit => S u) k).IsMorse :=
    Sum.rec (fun _ => (S v).isMorse) fun _ => (S u).isMorse
  have := fun k => (hN k).finite
  have := sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) (p huv).part
  obtain ⟨β, hβ, w, hβc, hreg⟩ := e4.exists_isRegularTo_withTerms e3.isAdapted hW.1 hM'
    (fun k => (hN k).isRegular) (D := D) (Family.isUniversallyRegular_of_mem_continuationData
      (fun l _ => QuaternionBundle.Ends.layeredData_subset (by norm_num) hM'
        (e2.mem_layeredData h hr₀ huv hR hd hW (e1 ▸ hQ1 huv l)))
      (e3.isAdapted.of_isShift hW.1) (fun l _ => e2.hasSliceTerms h hr₀ huv hd hW l) hM'
        (fun k => (hN k).isRegular) hD (Sum.rec (fun _ => (V v).detects) fun _ => (V u).detects))
  obtain ⟨β', α', D', c1, c2, c3, c4, c5, c6⟩ := hD' (w ())
  -- the perturbation of both links
  obtain ⟨R'', hR''⟩ := h.exists_isFor huv (hβ ()) hβc c1 c2 c3 c4
  have hx (l : Times (changes v.1 u.1)) :
      β () (part (changes v.1 u.1) fun i => lastPieces l.1 i.1) = β () l :=
    congrArg (β ()) (h.part_lastPieces huv l)
  refine ⟨_, R'', hR'', fun d' R₁ hd' hdx hdd => ?_⟩
  -- the family with this perturbation
  have h5 : (p huv).IsPairTerm V v u (d' (resolution v.1) (resolution u.1)).before
      (d' (resolution v.1) (resolution u.1)).after D' := by rwa [hdx]
  obtain ⟨P, k1, k2, k3, k4, k5⟩ := h.exists_isCompleteAlong hf hM hb hr hL hL' hO a hQs hQ hQ1 hR
    huv ih hd' hdd ⟨D', h5⟩
  have key (l) : P.CoincidesAt l (P₀.withTerms D w hβ) l := by
    refine ⟨congrFun (k1.trans e1.symm) l, fun A hA =>
      (e2.term_eq_add h hr₀ huv k2 hdd h0 h5 l hA).trans ?_⟩
    rw [hdx, c6 A hA]
    refine (congrArg (P₀.term l A + · • (D.perturbation (w ())).toFun A) (hx l)).trans ?_
    exact ((P₀.addTerms_term (R := fun i => D.perturbation (w i)) _ _ _ hβ l A).trans
      (congrArg (P₀.term l A + ·) (Fintype.sum_unique _))).symm
  refine ⟨⟨D', h5⟩, P, k1, k2, k3, ⟨k3.toIsOver, fun l => WallPart.dataOff_subset (k3.mem l)⟩,
    k4, fun y z hz => ?_, k5.hasDimensionsAlong⟩
  exact Family.isRegularTo_of_eventually_coincidesAt (.of_forall key) ((hreg y).mono
    fun z' hz' => hz'.1) z ⟨hz.1, hz.2, rfl⟩

/-- **The given perturbation of an edge**, if the family between its links is regular. -/
theorem isSolved_of_card_eq_one (hc : (changes v.1 u.1).card = 1) (x y : SumSpace)
    (hreg : ∀ P : Family (p huv).bundle (Times (changes v.1 u.1)), P.metric = Q huv →
      (p huv).HasCubeTerms R V (fun _ _ => edgeTerm x y) P →
        P.IsIn (p huv).ends (p huv).late ((p huv).dataOff O) →
          P.IsCylindricalAfter (p huv).ends b → ∀ c,
            (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ (p huv).ends.withLimits c} 1) :
    (edgeTerm x y).IsFor 0 (resolution v.1) (resolution u.1) ∧ ∀ d' R₁,
      (∀ s r, r < s → (d' s r).IsFor R₁ s r) →
      d' (resolution v.1) (resolution u.1) = edgeTerm x y →
      (∀ s r, resolution u.1 ≤ r → r < s → s ≤ resolution v.1 →
        ¬(s = resolution v.1 ∧ r = resolution u.1) → d' s r = d s r) →
      (p huv).IsSolved (Q huv) O b R V d' := by
  obtain ⟨c, hc'⟩ := Finset.card_eq_one.1 hc
  have hi : differing (resolution v.1) (resolution u.1) = {c.1} := by
    ext i
    have h1 := h.mem_changes_iff huv (x := (i, 0))
    have h2 := h.mem_changes_iff huv (x := c)
    rw [hc', Finset.mem_singleton] at h1 h2
    rw [Finset.mem_singleton]
    exact ⟨fun hi => congrArg Prod.fst (h1.2 ⟨rfl, hi⟩), fun hi => hi ▸ (h2.1 rfl).2⟩
  refine ⟨isFor_edgeTerm hi le_rfl _ _, fun d' R₁ hd' hz hdd => ?_⟩
  have hs : tsupport endBump ⊆ Icc (1 / 4) (3 / 4) := closure_minimal
    (fun a ha => mem_Icc_of_endBump_ne_zero ha) isClosed_Icc
  obtain ⟨D, hD⟩ := h.exists_isPairTerm_smul (V := V) (by linarith) le_rfl huv le_rfl (p huv)
    contDiff_endBump contDiff_endBump hs hs x y
  have hD' : (p huv).IsPairTerm V v u (d' (resolution v.1) (resolution u.1)).before
    (d' (resolution v.1) (resolution u.1)).after D := hz ▸ hD
  obtain ⟨P, k1, k2, k3, k4, k5⟩ := h.exists_isCompleteAlong hf hM hb hr hL hL' hO a hQs hQ hQ1 hR
    huv ih hd' hdd ⟨D, hD'⟩
  refine ⟨⟨D, hD'⟩, P, k1, k2, k3, ⟨k3.toIsOver, fun l => WallPart.dataOff_subset (k3.mem l)⟩,
    k4, hreg P k1 (k2.congr fun s r' hr hrs hs => ?_) k3 k4, k5.hasDimensionsAlong⟩
  by_cases hn : s = resolution v.1 ∧ r' = resolution u.1
  · rw [hn.1, hn.2, hz]
  have h1 := card_differing_lt hr hrs.le hs hn
  rw [hi, Finset.card_singleton, Nat.lt_one_iff, Finset.card_eq_zero] at h1
  exact (hrs.ne (funext fun i => not_not.1 fun h2 =>
    Finset.notMem_empty i (h1 ▸ mem_differing.2 (Ne.symm h2)))).elim

end Step

/-- **The families of a cube.**  The perturbations `x` and `y` of the pairs of links with one change
are given, and the families with these terms are regular. -/
theorem exists_families (h : IsClockCube t g q K) (hf : L.IsNeckClock g f)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hb : 3 ≤ b) (hr : b + 2 ≤ r) (hL : b ≤ L.lower)
    (hL' : L.upper + b ≤ 2 * r) (hO : ∀ x ∈ O, ∀ v : B, x ∉ (K v).core)
    (p : ∀ ⦃v u : B⦄, u < v → Passage (K v) (K u))
    (a : ∀ ⦃v w u : B⦄ (h : u < w) (h' : w < v), (p (h.trans h')).Neck (p h') (p h))
    {Q : ∀ ⦃v u : B⦄ (h : u < v), Times (changes v.1 u.1) → (p h).frame.Stretch}
    (hQs : ∀ ⦃v u : B⦄ (h : u < v), MetricFrame.IsSmoothFamily (Q h))
    (hQ : ∀ ⦃v u : B⦄ (h : u < v) l, (p h).HasClock t (cubeClock t f q v u l) (Q h l))
    (hQ1 : ∀ ⦃v u : B⦄ (h : u < v) l (x : (p h).part),
      (∀ w, u < w → w < v → (x : M) ∉ (K w).core) → (Q h l).toFun x = 1)
    (V : ∀ s : B, TermSpace (S s).datum) (hR : 1 ≤ R) (x y : ∀ ⦃v u : B⦄, u < v → SumSpace)
    (hreg : ∀ ⦃v u : B⦄ (h : u < v), (changes v.1 u.1).card = 1 →
      ∀ P : Family (p h).bundle (Times (changes v.1 u.1)), P.metric = Q h →
        (p h).HasCubeTerms R V (fun _ _ => edgeTerm (x h) (y h)) P →
          P.IsIn (p h).ends (p h).late ((p h).dataOff O) → P.IsCylindricalAfter (p h).ends b →
            ∀ c, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ (p h).ends.withLimits c} 1) :
    ∃ d : (Fin n → Fin 2) → (Fin n → Fin 2) → PairTerm n,
      (∀ ⦃v u : B⦄ (h : u < v), (changes v.1 u.1).card = 1 →
        d (resolution v.1) (resolution u.1) = edgeTerm (x h) (y h)) ∧
      (∃ R', R ≤ R' ∧ ∀ s r, r < s → (d s r).IsFor R' s r) ∧
      ∃ P : ∀ ⦃v u : B⦄ (h : u < v), Family (p h).bundle (Times (changes v.1 u.1)),
        (∀ ⦃v u : B⦄ (h : u < v), (P h).metric = Q h ∧ (p h).HasCubeTerms R V d (P h) ∧
          (P h).IsIn (p h).ends (p h).late ((p h).dataOff O) ∧ (p h).IsComplete (P h) b) ∧
        ∀ ⦃v w u : B⦄ (h₁ : u < w) (h₂ : w < v), ∃ g₀,
          IsFace (changes v.1 w.1) (changes w.1 u.1) id (isCut_changes h₁ h₂).equiv g₀ ∧
            (a h₁ h₂).IsJoinedAlong L (P (h₁.trans h₂)) (P h₂) (P h₁) (isCut_changes h₁ h₂).equiv
              fun l => g₀ l + (2 * (r + 4) + 5 / 4) := by
  obtain ⟨d, R', hd, hΦ⟩ := exists_pairTerms (Φ := fun d v' u' => ∀ ⦃v u : B⦄ (huv : u < v),
    resolution v.1 = v' → resolution u.1 = u' → (p huv).IsSolved (Q huv) O b R V d ∧
      ((changes v.1 u.1).card = 1 → d v' u' = edgeTerm (x huv) (y huv)))
    (fun d d' v' u' huv' hdd hΦ v u huv hv hu => by
      subst hv hu
      obtain ⟨h1, h2⟩ := hΦ huv rfl rfl
      exact ⟨h1.congr huv' hdd, fun h3 => (hdd _ _ le_rfl huv' le_rfl).trans (h2 h3)⟩)
    fun d R' v' u' huv' hd h0 ih => by
      by_cases hc : ∃ v u : B, u < v ∧ resolution v.1 = v' ∧ resolution u.1 = u'
      swap
      · exact ⟨0, 0, PairTerm.isFor_zero 0 v' u', fun d' R₁ _ _ _ v u huv hv hu =>
          (hc ⟨v, u, huv, hv, hu⟩).elim⟩
      obtain ⟨v, u, huv, rfl, rfl⟩ := hc
      have ih' ⦃s w : B⦄ (hws : w < s) (hu : u ≤ w) (hv : s ≤ v) (hn : ¬(s = v ∧ w = u)) :
          (p hws).IsSolved (Q hws) O b R V d :=
        (ih _ _ (resolution_mono hu) (h.resolution_lt hws) (resolution_mono hv)
          (fun h1 => hn ⟨h.resolution_inj.1 h1.1, h.resolution_inj.1 h1.2⟩) hws rfl rfl).1
      obtain ⟨z, R'', h1, h2, h3⟩ : ∃ (z : PairTerm n) (R'' : ℝ),
          z.IsFor R'' (resolution v.1) (resolution u.1) ∧
            ((changes v.1 u.1).card = 1 → z = edgeTerm (x huv) (y huv)) ∧ ∀ d' R₁,
              (∀ s r, r < s → (d' s r).IsFor R₁ s r) → d' (resolution v.1) (resolution u.1) = z →
              (∀ s r, resolution u.1 ≤ r → r < s → s ≤ resolution v.1 →
                ¬(s = resolution v.1 ∧ r = resolution u.1) → d' s r = d s r) →
              (p huv).IsSolved (Q huv) O b R V d' := by
        by_cases hc : (changes v.1 u.1).card = 1
        · obtain ⟨h1, h2⟩ := h.isSolved_of_card_eq_one hf hM hb hr hL hL' hO a hQs hQ hQ1 hR huv ih'
            hc (x huv) (y huv) (hreg huv hc)
          exact ⟨_, 0, h1, fun _ => rfl, h2⟩
        · obtain ⟨z, R'', h1, h2⟩ := h.exists_isSolved hf hM hb hr hL hL' hO a hQs hQ hQ1 hR huv ih'
            hd h0
          exact ⟨z, R'', h1, fun h3 => (hc h3).elim, h2⟩
      refine ⟨z, R'', h1, fun d' R₁ hd' hz hdd v₁ u₁ hvu hv hu => ?_⟩
      obtain rfl := h.resolution_inj.1 hv
      obtain rfl := h.resolution_inj.1 hu
      exact ⟨h3 d' R₁ hd' hz hdd, fun h4 => hz.trans (h2 h4)⟩
  choose P hP using fun (v u : B) (huv : u < v) => (hΦ _ _ (h.resolution_lt huv) huv rfl
    rfl).1.exists_family
  refine ⟨d, fun v u huv hc => (hΦ _ _ (h.resolution_lt huv) huv rfl rfl).2 hc,
    ⟨max R R', le_max_left _ _, fun s r hrs => (hd s r hrs).mono (le_max_right _ _)⟩,
      fun v u huv => P v u huv, fun v u huv => hP v u huv, fun v w u h₁ h₂ => ?_⟩
  obtain ⟨g₀, hg₀⟩ := exists_isFace_of_le_one (h.le_one v.2) h₁ h₂
  exact ⟨g₀, hg₀, (hP v u (h₁.trans h₂)).2.1.isJoinedAlong h hf h₁ h₂ (a h₁ h₂)
    (fun l => (hP _ _ _).1 ▸ hQ _ l) (fun l => (hP _ _ _).1 ▸ hQ h₂ l)
      (fun l => (hP _ _ _).1 ▸ hQ h₁ l) le_rfl (by linarith) hR hd (hP _ _ h₂).2.1 (hP _ _ h₁).2.1
        hg₀⟩

end IsClockCube

end FurtherProofs.Orbifold
