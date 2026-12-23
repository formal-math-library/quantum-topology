/-
Words of discs on a link for structures near a given one.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Building
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.FamilySetting
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ConvergentStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.OntoWithVariations
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.FramedBuildings
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Sides

/-!
# Words of discs on a link for near structures

Discs on the link of a knot and a point, for structures that converge, tend to buildings of discs
for the limit.  The last puncture may be positive, at a chord from the knot to the point.  Read from
the small half discs to the large ones, the words of the discs are words of buildings.

## Main definitions

* `KnotContact.LinkCoordinates.endFraming`: framed chords in both directions.
* `KnotContact.LinkCoordinates.IsLinkClass`: the classes of the discs with given ends.

## Main result

* `KnotContact.StructureTendsto.eventually_isBuildingWord_link`
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

open Compactness LinkCoordinates

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p}

/-- The framed chords of the cylinders over the chords of a link, in both directions. -/
def LinkCoordinates.endFraming (F : LinkChord K p → S.FramedChord) (c : LinkChord K p × Bool) :
    S.FramedChord :=
  bif c.2 then (F c.1).reverse else F c.1

variable (S) in
/-- Some disc on the link for the structure `J`, with the cylinder over `c` at infinity and those
over the chords `e i` at its punctures, has the classes `A`. -/
def LinkCoordinates.IsLinkClass (J : Phase → Phase →L[ℝ] Phase) (F : LinkChord K p → S.FramedChord)
    (c : LinkChord K p × Bool) (k : ℕ) (e : Fin k → LinkChord K p × Bool)
    (A : Fin (k + 1) → Fin 3 → ℤ) : Prop :=
  ∃ (x : Fin k → ℝ) (u : ℂ → Phase),
    IsDisc (conormalCone K ∪ fibreCone p) J x u (c.1.cylinder c.2)
        (fun i => (e i).1.cylinder (e i).2) ∧
      S.HasClasses u x (fun i => endFraming F (e i)) (endFraming F c) A

/-- Words of buildings under other names. -/
theorem IsBuildingWord.comp {ι ι' W : Type*} [Monoid W] {κ : Multiplicative (Fin 3 → ℤ) →* W}
    {f : ι → ι'} {letter : ι' → W} {discs : ι → ∀ k, (Fin k → ι) → (Fin (k + 1) → Fin 3 → ℤ) → Prop}
    {discs' : ι' → ∀ k, (Fin k → ι') → (Fin (k + 1) → Fin 3 → ℤ) → Prop}
    (hd : ∀ c k e A, discs c k e A → discs' (f c) k (fun i => f (e i)) A) {c : ι} {w : W}
    (h : IsBuildingWord κ (fun c => letter (f c)) discs c w) :
    IsBuildingWord κ letter discs' (f c) w := by
  induction h with
  | letter c => exact .letter _
  | disc mem _ ih => exact .disc (hd _ _ _ _ mem) ih

theorem LinkCoordinates.isOver_endFraming {F : LinkChord K p → S.FramedChord}
    (hF : ∀ c, (F c).IsOver (c.cylinder false)) (c : LinkChord K p × Bool) :
    (endFraming F c).IsOver (c.1.cylinder c.2) := by
  obtain ⟨c, _ | _⟩ := c
  exacts [hF _, (hF _).reverse]

/-- Limits of targets of converging structures belong to the limit. -/
theorem StructureTendsto.mem_cylindricalTargets {R : ℝ}
    {J : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
    (hJ : StructureTendsto R J J₀) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {T : ℕ → Target}
    {T' : Target} (hT : ∀ n, T n ∈ cylindricalTargets (J (φ n))) (h : TendstoTarget T T') :
    T' ∈ cylindricalTargets J₀ := by
  have h1 {x : Phase} (hx : x ∈ punctured) : Tendsto (fun n => J n x) atTop (𝓝 (J₀ x)) :=
    ((continuousMultilinearCurryFin0 ℝ Phase _).continuous.tendsto _).comp
      ((hJ.tendsto 0 {x} isCompact_singleton (singleton_subset_iff.2 hx)).tendsto_at rfl)
  exact ⟨fun x hx => tendsto_nhds_unique
      (h.1.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
      (((h1 hx).comp hφ).congr fun n => ((hT n).1 hx).symm),
    fun x hx => tendsto_nhds_unique (h.2.tendstoLocallyUniformlyOn.tendsto_at ⟨hx, mem_univ x⟩)
      (tendsto_const_nhds.congr fun n => ((hT n).2 hx).symm)⟩

/-- Small half discs about the punctures of a disc carry their letters. -/
private theorem LinkCoordinates.IsFramedDisc.eventually_carries_letter {u : ℂ → Phase} {k : ℕ}
    {x : Fin k → ℝ} {e : Fin k → S.FramedChord} {c : S.FramedChord} (hx : StrictMono x)
    (hu : S.IsFramedDisc u x e c) {W : Type} [Monoid W] (κ : Multiplicative (Fin 3 → ℤ) →* W)
    (letter : Fin k → W) (i : Fin k) :
    ∃ ε > 0, ∀ s, 0 < s → s < ε → S.Carries κ u x e letter (x i) s (e i) (letter i) := by
  obtain ⟨η, hη, H⟩ := (e i).exists_carries
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhdsWithin_iff.1 ((hu.tendsto i).eventually_le_const hη)
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ j, j ≠ i → s < |x j - x i| := eventually_all.2 fun j =>
    eventually_all.2 fun hj => nhdsWithin_le_nhds (gt_mem_nhds
      (abs_pos.2 (sub_ne_zero.2 (hx.injective.ne hj))))
  obtain ⟨ε', hε'0, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  exact ⟨min ε ε', lt_min hε hε'0, fun s hs hsε => H κ u x e letter i (x i) s rfl
    (by simpa using hs) (h2 ⟨hs, hsε.trans_le (min_le_right _ _)⟩) hu.boundary fun z hz hzs hne =>
      hε' ⟨mem_ball_iff_norm.2 (hzs.trans_lt (hsε.trans_le (min_le_left _ _))), hz, hne⟩⟩

/-- At most one puncture is positive.  It is the last one, at a chord from the knot to the point,
and the others are at pure chords. -/
def HasLastHead {k : ℕ} (e : Fin k → LinkChord K p × Bool) : Prop :=
  ∀ i, (e i).2 = true → (e i).1.IsFromKnot ∧ ∀ j ≠ i, j < i ∧ (e j).2 = false ∧ (e j).1.IsPure

/-- The boundary is on the knot left of a positive puncture, and on the fibre right of it. -/
theorem mem_cone_of_hasLastHead {J : Phase → Phase →L[ℝ] Phase}
    {F : LinkChord K p → S.FramedChord} (hF : ∀ c, (F c).IsOver (c.cylinder false)) {k : ℕ}
    {x : Fin k → ℝ} {u : ℂ → Phase} {c : LinkChord K p × Bool} {e : Fin k → LinkChord K p × Bool}
    (he : HasLastHead e) (hu : IsDisc (conormalCone K ∪ fibreCone p) J x u (c.1.cylinder c.2)
      fun i => (e i).1.cylinder (e i).2) {i : Fin k} (hi : (e i).2 = true) {t : ℝ}
    (ht : ∀ j, t ≠ x j) :
    (x i < t → u t ∈ fibreCone p) ∧ (t < x i → u t ∈ conormalCone K) := by
  have h1 := hu.isFramedDisc (isOver_endFraming hF c) fun i => isOver_endFraming hF (e i)
  obtain ⟨h2, h3⟩ := he i hi
  have h4 : ((endFraming F (e i)).curve 0).1 = p ∧ ((endFraming F (e i)).curve Real.pi).1 ≠ p := by
    have h5 := (hF (e i).1).endAt_fst
    have h6 : endFraming F (e i) = (F (e i).1).reverse := by rw [endFraming, hi, cond_true]
    rw [h6]
    constructor
    · exact (congrArg (fun t => ((F (e i).1).curve t).1) (sub_zero _)).trans
        ((congrArg Prod.fst (h5 true)).trans h2.2.1)
    · intro h7
      obtain ⟨s, hs, -⟩ := h2.1
      refine S.ne s (hs.trans ((congrArg Prod.fst (h5 false)).symm.trans ?_))
      exact (congrArg (fun t => ((F (e i).1).curve t).1) (sub_self _)).symm.trans h7
  refine ⟨fun h5 => h1.mem_fibreCone (i := i) (fun j => ?_) h4.1 h5,
    fun h5 => h1.mem_conormalCone (i := i) (fun j => ?_) ht h5⟩
  · obtain rfl | hj := eq_or_ne j i
    exacts [le_rfl, (hu.strictMono (h3 j hj).1).le]
  · obtain rfl | hj := eq_or_ne j i
    · exact h4.2
    · have h6 : endFraming F (e j) = F (e j).1 := by rw [endFraming, (h3 j hj).2.1, cond_false]
      rw [h6]
      exact ((h3 j hj).2.2.fst_curve_ne (hF _)).2

/-- Discs with a last head have few punctures. -/
theorem exists_arity_le {𝒯 : Set Target} {R : ℝ}
    (h : IsSetting 𝒯 (conormalCone K ∪ fibreCone p) R
      (chordCylinders (conormalCone K ∪ fibreCone p))) :
    ∃ N : ℕ, ∀ T ∈ 𝒯, ∀ (k : ℕ) (x : Fin k → ℝ) (c : LinkChord K p × Bool)
      (e : Fin k → LinkChord K p × Bool)
      (e' : ℝ → Chord (conormalCone K ∪ fibreCone p) × Bool) (u : ℂ → Phase), StrictMono x →
      (∀ i, e' (x i) = (.ofLinkChord (e i).1, (e i).2)) → HasLastHead e →
      HasCylinderEnds T (conormalCone K ∪ fibreCone p) R (chordCylinders _) (Finset.univ.image x)
        (.ofLinkChord c.1, c.2) e' u → k ≤ N := by
  have hfin := h.finite
  obtain ⟨M, hM⟩ := (finite_range fun c : Chord (conormalCone K ∪ fibreCone p) × Bool =>
    c.1.length).bddAbove
  replace hM (c : LinkChord K p) : c.length ≤ M := hM
    (mem_range_self ((.ofLinkChord c, false) : Chord (conormalCone K ∪ fibreCone p) × Bool))
  obtain ⟨m, hm, hm0⟩ : ∃ m : ℝ, (∀ c : Chord (conormalCone K ∪ fibreCone p) × Bool,
      m < c.1.length) ∧ 0 < m :=
    ((eventually_all.2 fun c : Chord (conormalCone K ∪ fibreCone p) × Bool =>
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds c.1.length_pos)).and
        (self_mem_nhdsWithin (s := Ioi 0))).exists
  replace hm (c : LinkChord K p) : m ≤ c.length := (hm (.ofLinkChord c, false)).le
  refine ⟨⌊(m + 2 * M) / m⌋₊, fun T hT k x c e e' u hx he' he hu => Nat.le_floor ?_⟩
  have h1 := hu.sum_action_le h hT
  rw [Finset.sum_image hx.injective.injOn] at h1
  have h2 (c : LinkChord K p × Bool) : (chordCylinders (conormalCone K ∪ fibreCone p)).action
      (.ofLinkChord c.1, c.2) = bif c.2 then -c.1.length else c.1.length := rfl
  simp only [he', h2] at h1
  have h3 : ∑ i, (m - if (e i).2 = true then m + M else 0) ≤
      ∑ i, bif (e i).2 then -(e i).1.length else (e i).1.length :=
    Finset.sum_le_sum fun i _ => by
      cases (e i).2 <;> simp [hm, hM]
  have h4 : (bif c.2 then -c.1.length else c.1.length) ≤ M := by
    have := hM c.1
    have := c.1.length_pos
    cases c.2 <;> simp only [cond_true, cond_false] <;> linarith
  have hMm : 0 ≤ m + M := add_nonneg hm0.le (c.1.length_pos.le.trans (hM _))
  have h5 : ∑ i, (if (e i).2 = true then m + M else 0) ≤ m + M := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left hMm (Nat.cast_le_one.2 (Finset.card_le_one.2 fun i hi j hj => ?_))
    by_contra hij
    have h6 := ((he i (Finset.mem_filter.1 hi).2).2 j (Ne.symm hij)).2.1
    rw [(Finset.mem_filter.1 hj).2] at h6
    exact absurd h6 (by decide)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h3
  rw [le_div_iff₀ hm0]
  linarith

/-- **The words of discs on a link for near structures are words of buildings**, when the last
puncture may be positive. -/
theorem StructureTendsto.eventually_isBuildingWord_link {R : ℝ}
    {J : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}
    (hJ : StructureTendsto R J J₀) (hJn : ∀ n, IsCylindrical (J n)) (hJ₀ : IsCylindrical J₀)
    (hstd : ∀ x : Phase, x.2 ≠ 0 → R < ‖x.1‖ → ∀ v : Phase,
      J₀ x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1)))
    (hR : ∀ x ∈ conormalCone K ∪ fibreCone p, ‖x.1‖ ≤ R) (hK : HasMorseLinkChords K p)
    {F : LinkChord K p → S.FramedChord} (hF : ∀ c, (F c).IsOver (c.cylinder false)) {W : Type}
    [Monoid W] {κ : Multiplicative (Fin 3 → ℤ) →* W}
    (hκ : ∀ n : ℤ, κ (Multiplicative.ofAdd ![0, 0, n]) = 1) (letter : LinkChord K p × Bool → W) :
    ∀ᶠ n in atTop, ∀ (c : LinkChord K p × Bool) (k : ℕ) (e : Fin k → LinkChord K p × Bool)
      (A : Fin (k + 1) → Fin 3 → ℤ), HasLastHead e → S.IsLinkClass (J n) F c k e A →
        IsBuildingWord κ letter (S.IsLinkClass J₀ F) c (arcWord κ A fun i => letter (e i)) := by
  set L := conormalCone K ∪ fibreCone p with hL
  have hfin : Finite (LinkChord K p) := hK.finite_linkChord
  have hcone := isLagrangianCone_union hK.notMem
  have hnd := Chord.isNondegenerate_union hK
  have h := (hJ.isFamily hJn hJ₀).isSetting (by
    rintro T (hT | ⟨n, hT⟩)
    exacts [⟨hJ₀.congr hT.1, hT.2⟩, ⟨(hJn n).congr hT.1, hT.2⟩])
    ⟨⟨J₀, fun x => ‖x.2‖⁻¹⟩, .inl ⟨eqOn_refl _ _, eqOn_refl _ _⟩⟩ hcone hR
    (finite_chord_union hK) hnd
  let G (c : Chord L × Bool) : S.FramedChord := endFraming F (Chord.linkEquiv.symm c.1, c.2)
  have hG : IsFramedSetting _ L R (chordCylinders L) G := ⟨h, Subset.rfl, fun c _ hz h0 =>
    (isOver_endFraming hF (Chord.linkEquiv.symm c.1, c.2)).curve_eq hz h0⟩
  have h₀ : 0 ≤ R := by
    obtain ⟨v, hv⟩ := exists_ne (0 : Space)
    exact (norm_nonneg p).trans (hR (p, v) (.inr ⟨rfl, hv⟩))
  have hT n : (⟨J n, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets (J n) :=
    ⟨eqOn_refl _ _, eqOn_refl _ _⟩
  have hT' n : (⟨J n, fun x => ‖x.2‖⁻¹⟩ : Target) ∈
      {T | T ∈ cylindricalTargets J₀ ∨ ∃ n, T ∈ cylindricalTargets (J n)} := .inr ⟨n, hT n⟩
  have hends {n : ℕ} {c : LinkChord K p × Bool} {k : ℕ} {x : Fin k → ℝ}
      {e : Fin k → LinkChord K p × Bool} {u : ℂ → Phase}
      (hu : IsDisc L (J n) x u (c.1.cylinder c.2) fun i => (e i).1.cylinder (e i).2) :
      ∃ e' : ℝ → Chord L × Bool, (∀ i, e' (x i) = (.ofLinkChord (e i).1, (e i).2)) ∧
        HasCylinderEnds ⟨J n, fun x => ‖x.2‖⁻¹⟩ L R (chordCylinders L) (Finset.univ.image x)
          (.ofLinkChord c.1, c.2) e' u := by
    have he i : Function.extend x
        (fun i => ((.ofLinkChord (e i).1, (e i).2) : Chord L × Bool))
        (fun _ => (.ofLinkChord c.1, c.2)) (x i) = (.ofLinkChord (e i).1, (e i).2) :=
      hu.strictMono.injective.extend_apply _ _ i
    exact ⟨_, he, hasCylinderEnds_of_isDisc (hT n) hR h₀
      (fun y hy hyR v => by rw [hJ.far n y hy hyR.le, hstd y hy hyR])
      (c := (.ofLinkChord c.1, c.2)) (e := fun i => (.ofLinkChord (e i).1, (e i).2)) hu he⟩
  have key (c : LinkChord K p × Bool) (k : ℕ) (e : Fin k → LinkChord K p × Bool)
      (he : HasLastHead e) : ∀ᶠ n in atTop, ∀ A, S.IsLinkClass (J n) F c k e A →
        IsBuildingWord κ letter (S.IsLinkClass J₀ F) c (arcWord κ A fun i => letter (e i)) := by
    by_contra hcon
    obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    simp only [not_forall] at hbad
    choose A hA hbad using hbad
    choose x u hu hA using hA
    choose e' he' hu' using fun n => hends (hu n)
    have hfr n := (hu n).isFramedDisc (isOver_endFraming hF c) fun i => isOver_endFraming hF (e i)
    have hN (n : ℕ) : ∃ N : ℝ, (n + 1 : ℝ) ≤ N ∧
        (∀ r ≥ N, S.Carries κ (u n) (x n) (fun i => endFraming F (e i)) (fun i => letter (e i)) 0 r
          (endFraming F c) (arcWord κ (A n) fun i => letter (e i))) ∧
        ∀ i s, 0 < s → s ≤ N⁻¹ → S.Carries κ (u n) (x n) (fun i => endFraming F (e i))
          (fun i => letter (e i)) (x n i) s (endFraming F (e i)) (letter (e i)) := by
      choose ε hε hε' using fun i => (hfr n).eventually_carries_letter (hu n).strictMono κ
        (fun i => letter (e i)) i
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
        ((hA n).eventually_carries (hu n).strictMono (hfr n) κ fun i => letter (e i))
      obtain ⟨N, h1, h2, h3⟩ := ((eventually_ge_atTop (n + 1 : ℝ)).and ((eventually_ge_atTop N₁).and
        (eventually_all.2 fun i => tendsto_inv_atTop_zero.eventually_lt_const (hε i)))).exists
      exact ⟨N, h1, fun r hr => hN₁ r (h2.trans hr),
        fun i s hs hs' => hε' i s hs (hs'.trans_lt (h3 i))⟩
    choose N hN hN' using hN
    obtain ⟨ρ, r, hcl, hρ⟩ := IsCluster.of_isDisc_of_le (fun n => hT' (φ n))
      (fun n => (hu n).strictMono) he' hu' hN
    have hneg i (hi : (chordCylinders L).action (.ofLinkChord (e i).1, (e i).2) < 0) :
        (e i).2 = true := by
      by_contra h1
      rw [Bool.not_eq_true] at h1
      simp only [chordCylinders, h1, cond_false] at hi
      exact hi.not_gt (e i).1.length_pos
    have hsides : IsSided (chordCylinders L) u (fun _ => 0) ρ x r
        fun i => (.ofLinkChord (e i).1, (e i).2) := by
      refine ⟨fun i hi j hj => by_contra fun hij => ?_, fun i hi => ⟨_, _,
        isLagrangianCone_conormalCone K, isLagrangianCone_fibreCone p, disjoint_left.2 ?_,
        .of_forall fun n t _ ht => mem_cone_of_hasLastHead hF he (hu n) (hneg i hi) fun j hj => ?_⟩⟩
      · exact absurd ((hneg j hj).symm.trans ((he i (hneg i hi)).2 j (Ne.symm hij)).2.1) (by decide)
      · rintro y ⟨-, s, hs, -⟩ hy
        exact hK.notMem s (hs.trans hy.1)
      · have h1 := ht j
        rw [hj, sub_self, abs_zero] at h1
        exact (hcl.size_pos n j).not_ge h1
    obtain ⟨ψ, hψ, hb⟩ := hcl.exists_isBuilding_of_isSided h hsides
    obtain ⟨n, w, hw, hw'⟩ := (hG.eventually_carries
      (Q := fun n => cylindricalTargets (J (φ (ψ n)))) (𝒯' := cylindricalTargets J₀)
      (fun n T hT s hs => (isFamily_cylindricalTargets (hJn _)).scale_mem _ hT _ hs)
      (fun T T' hT hT' => hJ.mem_cylindricalTargets (hφ.comp hψ).tendsto_atTop hT hT')
      (κ := κ) (letter := fun c => letter (Chord.linkEquiv.symm c.1, c.2))
      (E := fun i => endFraming F (e i)) (letter' := fun i => letter (e i)) hb inferInstance
      (y := fun n => x (ψ n)) (fun n => hT _) (fun n => (hu (ψ n)).boundary)
      (.of_forall fun n j _ => ⟨j, by simpa using hcl.size_pos (ψ n) j⟩)
      fun i => .of_forall fun n => ⟨letter (e i), .letter _,
        (hN' (ψ n)).2 i _ (hcl.size_pos _ i) ((hρ _).2 i)⟩).exists
    refine hbad (ψ n) ?_
    rw [((hN' (ψ n)).1 _ (hρ _).1).eq (hcl.radius_pos _).le (hfr _)
      (fun n w => by rw [hκ n]; exact Commute.one_left w) (.inl hκ) hw']
    refine hw.comp (f := fun c : Chord L × Bool => (Chord.linkEquiv.symm c.1, c.2)) ?_
    rintro c k e A ⟨T, hT, b, w, hb, ⟨-, Z, e', hZ, he', hw⟩, hA⟩
    obtain rfl : Finset.univ.image b = Z := Finset.coe_injective (by simpa using hZ)
    have h1 := hw.isDisc hJ₀ hcone hnd hT hb
    rw [funext fun i => congrArg stripCylinder (he' i)] at h1
    exact ⟨b, w, h1, hA⟩
  obtain ⟨N, hN⟩ := exists_arity_le h
  have key' : ∀ᶠ n in atTop, ∀ (c : LinkChord K p × Bool), ∀ k ∈ Finset.range (N + 1),
      ∀ (e : Fin k → LinkChord K p × Bool), HasLastHead e → ∀ A, S.IsLinkClass (J n) F c k e A →
        IsBuildingWord κ letter (S.IsLinkClass J₀ F) c (arcWord κ A fun i => letter (e i)) :=
    eventually_all.2 fun c => (eventually_all_finset _).2 fun k _ => eventually_all.2 fun e =>
      eventually_imp_distrib_left.2 (key c k e)
  refine key'.mono fun n hn c k e A he hA => hn c k (Finset.mem_range_succ_iff.2 ?_) e he A hA
  obtain ⟨x, u, hu, -⟩ := hA
  obtain ⟨e', he', hu'⟩ := hends hu
  exact hN _ (hT' n) k x c e e' u hu.strictMono he' he hu'

end KnotContact

end
