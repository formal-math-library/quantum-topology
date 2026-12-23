/-
The non-characteristic deformation lemma in a range of degrees.
-/
import Canon.Lemmas.MicrolocalSheaf.Deformation

/-!
# Deformation in a range of degrees

Classes of low degree of a bounded below complex of flasque sheaves vanish on the members of an
increasing family of open sets, and on the sets where a continuous function is positive, if the
local cohomology at the boundary points vanishes.

## Main definitions

* `FurtherNotions.VanishingExt.RelAcyclicBelow`: no relative cohomology below a degree near a point.

## Main results

* `FurtherNotions.VanishingExt.isRelCoboundary_of_deformation`: all classes below degree `N - 1`.
* `FurtherNotions.VanishingExt.isRelCoboundary_res_of_deformation`: the classes below degree `N` that
  are defined on a larger set.
* `FurtherNotions.VanishingExt.isRelCoboundary_res_of_cutoff`: the classes supported in a sublevel set.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Set TopCat TopCat.SheafComplex

noncomputable section

namespace FurtherNotions.VanishingExt

/-! ### Increasing families of open sets

Let `U t` be a left continuous increasing family of open sets of a Hausdorff space, with compact
growth, and `F` a bounded below complex of flasque sheaves.  If the sections supported outside
`U t` have no cohomology below degree `N` at the points where the family grows, then the
cohomology of `F` relative to `U s` vanishes on `U t` below degree `N - 1`, and the classes of
degree `N - 1` that are defined on a larger set vanish there as well. -/

variable {R : Type u} [Ring R] {X : TopCat.{u}}
variable {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ} {n₀ k N : ℤ}
  {V W U' : Opens X}

/-- Near `x` every cocycle of degree less than `N` over `U'` relative to `V` is a relative
coboundary. -/
def RelAcyclicBelow (F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) X) ℤ) (N : ℤ)
    (V U' : Opens X) (x : X) : Prop :=
  ∀ k < N, ∀ A : Opens X, x ∈ A → ∀ c : sec F k (A ⊓ U'), IsRelCocycle V c →
    ∃ (B : Opens X) (h : B ≤ A), x ∈ B ∧
      IsRelCoboundary V (SheafComplex.res F (inf_le_inf_right U' h) c)

/-- If there is no relative cohomology below a degree, then there is none below a smaller one. -/
theorem RelAcyclicBelow.mono {M : ℤ} {x : X} (h : RelAcyclicBelow F N V U' x) (hM : M ≤ N) :
    RelAcyclicBelow F M V U' x :=
  fun k hk => h k (hk.trans_le hM)

/-- A relative cocycle of low degree inside `U'` has a primitive near a point. -/
theorem RelAcyclicBelow.exists_primitive {x : X} (h : RelAcyclicBelow F N V U' x) (hk : k < N)
    (hW : W ≤ U') (hx : x ∈ W) {c : sec F k W} (hc : IsRelCocycle V c) :
    ∃ (B : Opens X) (hB : B ≤ W), x ∈ B ∧ IsRelCoboundary V (SheafComplex.res F hB c) := by
  obtain ⟨B, hB, hxB, hb⟩ := h k hk W hx _ (hc.res (inf_le_left : W ⊓ U' ≤ W))
  refine ⟨B ⊓ U', inf_le_left.trans hB, ⟨hxB, hW hx⟩, ?_⟩
  simpa using hb

/-- At a point of `W` the relative cohomology over traces on `W` is the one over all open sets. -/
theorem RelAcyclicBelow.of_top {x : X} (h : RelAcyclicBelow F N V ⊤ x) (hx : x ∈ W) :
    RelAcyclicBelow F N V W x := by
  intro k hk A hxA c hc
  obtain ⟨B, hB, hxB, hb⟩ := h.exists_primitive hk le_top (show x ∈ A ⊓ W from ⟨hxA, hx⟩) hc
  refine ⟨B, hB.trans inf_le_left, hxB, ?_⟩
  simpa using hb.res (inf_le_left : B ⊓ W ≤ B)

/-- The relative cohomology near a point of `W` depends only on the part of `V` in `W`. -/
theorem RelAcyclicBelow.inf {x : X} (h : RelAcyclicBelow F N V ⊤ x) (hx : x ∈ W) :
    RelAcyclicBelow F N (W ⊓ V) ⊤ x := by
  intro k hk A hxA c hc
  have hAW : A ⊓ W ≤ A ⊓ ⊤ := inf_le_inf_left A le_top
  obtain ⟨B, hB, hxB, hb⟩ := h.exists_primitive hk le_top (show x ∈ A ⊓ W from ⟨hxA, hx⟩)
    (c := SheafComplex.res F hAW c) ⟨(hc.res hAW).1, by
      rw [IsRel, res_res]
      exact hc.2.res_eq_zero _ (le_inf (inf_le_left.trans inf_le_right) inf_le_right)⟩
  obtain ⟨b, hbV, hdb⟩ := hb.res (inf_le_left : B ⊓ ⊤ ≤ B)
  refine ⟨B, hB.trans inf_le_left, hxB, b, hbV.mono inf_le_right, ?_⟩
  rw [hdb, res_res, res_res]

/-- **From germs to a compact set**, below a degree. -/
theorem exists_isRelCoboundary_of_isCompact_of_lt [T2Space X] (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) :
    ∀ (k : ℤ), k < N → ∀ K : Set X, IsCompact K → (∀ x ∈ K, RelAcyclicBelow F N V U' x) →
      ∀ W : Opens X, K ⊆ W → ∀ c : sec F k (W ⊓ U'), IsRelCocycle V c →
        ∃ (W' : Opens X) (h : W' ≤ W), K ⊆ W' ∧
          IsRelCoboundary V (SheafComplex.res F (inf_le_inf_right U' h) c) := by
  refine forall_of_lt_of_step n₀ (fun k hk _ K _ _ W hKW c _ => ⟨W, le_rfl, hKW, ?_⟩)
    fun k ih hkN K hK hKx W hKW c hc => ?_
  · rw [eq_zero_of_isZero (hb k hk) (SheafComplex.res F _ c)]
    exact isRelCoboundary_zero
  choose A hA hxA hcA using fun x : K => hKx x x.2 k hkN W (hKW x.2) c hc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => (A x : Set X)) (fun x => (A x).isOpen)
    fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxA ⟨x, hx⟩⟩
  obtain ⟨L, hL, hLA, hKL⟩ := hK.finite_compact_cover t _ (fun x _ => (A x).isOpen) ht
  clear ht
  suffices ∀ s ⊆ t, ∃ (W' : Opens X) (h : W' ≤ W), ⋃ x ∈ s, L x ⊆ W' ∧
      IsRelCoboundary V (SheafComplex.res F (inf_le_inf_right U' h) c) by
    obtain ⟨W', h, hW', hcW'⟩ := this t subset_rfl
    exact ⟨W', h, hKL.subset.trans hW', hcW'⟩
  intro s hst
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨⊥, bot_le, by simp, SheafComplex.res F inf_le_left (0 : sec F (k - 1) ⊥),
      by simp [IsRel], ?_⟩
    exact eq_of_cover (Vs := fun a : Empty => (a.elim : Opens X)) (fun a => a.elim)
      (inf_le_left.trans bot_le) fun a => a.elim
  | insert a s _ ihs =>
    rw [Finset.insert_subset_iff] at hst
    obtain ⟨W₂, h₂, hsW₂, hc₂⟩ := ihs hst.2
    simp only [Finset.set_biUnion_insert]
    have hsK : IsCompact (⋃ x ∈ s, L x) := s.isCompact_biUnion fun i _ => hL i
    refine exists_isRelCoboundary_union hfl (hL a) hsK (fun V' hV' e he => ?_) (hA a) h₂
      (hLA a) hsW₂ (hcA a) hc₂
    exact ih (by omega) _ ((hL a).inter_right hsK.isClosed)
      (fun x hx => hKx x (hKL.symm.subset (Set.mem_biUnion hst.1 hx.1))) V' hV' e he

/-- Without cohomology supported outside `V` below degree `N + 1`, nor outside `W` at the points
that are not in `W`, the cohomology of `W` relative to `V` vanishes below degree `N`. -/
theorem RelAcyclicBelow.of_pair (hfl : ∀ i, (F.X i).IsFlasque) {x : X} (hVW : V ≤ W)
    (hV : RelAcyclicBelow F (N + 1) V ⊤ x) (hW : x ∉ W → RelAcyclicBelow F (N + 1) W ⊤ x) :
    RelAcyclicBelow F N V W x := by
  intro k hkN A hxA c hc
  by_cases hxW : x ∈ W
  · obtain ⟨B, hB, hxB, hb⟩ := hV.exists_primitive (by omega) le_top
      (show x ∈ A ⊓ W from ⟨hxA, hxW⟩) hc
    refine ⟨B, hB.trans inf_le_left, hxB, ?_⟩
    simpa using hb.res (inf_le_left : B ⊓ W ≤ B)
  have := hfl k
  obtain ⟨c', hc', rfl⟩ := hc.2.exists_extend (inf_le_left : A ⊓ W ≤ A)
  have hdc : IsRelCocycle W (diff F k (k + 1) A c') :=
    ⟨fun j => SheafComplex.diff_diff c', by rw [IsRel, res_diff]; exact hc.1 _⟩
  obtain ⟨B, hB, hxB, hbd⟩ := (hW hxW).exists_primitive (by omega) le_top hxA hdc
  obtain ⟨e, he, hde⟩ := hbd.exists_diff rfl
  have hz : IsRelCocycle V (SheafComplex.res F hB c' - e) := by
    refine ⟨fun j => ?_, (hc'.res hB).sub (he.mono hVW)⟩
    by_cases hj : k + 1 = j
    · obtain rfl := hj
      rw [map_sub, hde, ← res_diff, sub_self]
    · exact diff_of_ne hj _
  obtain ⟨B', hB', hxB', hb⟩ := hV.exists_primitive (by omega) le_top hxB hz
  refine ⟨B', hB'.trans hB, hxB', ?_⟩
  have := hb.res (inf_le_left : B' ⊓ W ≤ B')
  rw [res_res, map_sub, res_res, he.res_eq_zero (inf_le_left.trans hB') inf_le_right, sub_zero]
    at this
  simpa using this

/-- A relative class on the union of an increasing sequence of open sets that is trivial on every
term is trivial, if the relative cohomology of the terms vanishes one degree lower. -/
theorem isRelCoboundary_of_iSup (hfl : ∀ i, (F.X i).IsFlasque) {Vs : ℕ → Opens X}
    (hV : Monotone Vs) (hle : ∀ n, Vs n ≤ W) (hcov : W ≤ ⨆ n, Vs n)
    (ih : ∀ n, ∀ e : sec F (k - 1) (Vs n), IsRelCocycle V e → IsRelCoboundary V e) {c : sec F k W}
    (h : ∀ n, IsRelCoboundary V (SheafComplex.res F (hle n) c)) : IsRelCoboundary V c := by
  have := hfl (k - 1 - 1)
  let P := fun n => {b : sec F (k - 1) (Vs n) //
    IsRel V b ∧ diff F (k - 1) k (Vs n) b = SheafComplex.res F (hle n) c}
  have hstep : ∀ (n : ℕ) (b : P n),
      ∃ b' : P (n + 1), SheafComplex.res F (hV n.le_succ) b'.1 = b.1 := by
    rintro n ⟨b, hbV, hb⟩
    obtain ⟨b₁, hb₁V, hb₁⟩ := h (n + 1)
    obtain ⟨e, he, hze⟩ := ih n _ (isRelCocycle_sub (hb₁V.res (hV n.le_succ)) hbV
      (by rw [hb, ← res_diff, hb₁, res_res]))
    obtain ⟨e', he'V, he'⟩ := he.exists_extend (hV n.le_succ)
    refine ⟨⟨b₁ - diff F (k - 1 - 1) (k - 1) _ e', hb₁V.sub he'V.diff, ?_⟩, ?_⟩
    · rw [map_sub, SheafComplex.diff_diff, sub_zero, hb₁]
    · rw [map_sub, res_diff, he', hze, sub_sub_cancel]
  choose next hnext using hstep
  obtain ⟨b₀, hb₀V, hb₀⟩ := h 0
  let B : ∀ n, P n := fun n => Nat.rec ⟨b₀, hb₀V, hb₀⟩ (fun m b => next m b) n
  obtain ⟨t, ht⟩ := exists_glue_of_monotone hV hle hcov (fun n => (B n).1) fun n => hnext n (B n)
  refine ⟨t, ?_, eq_of_cover hle hcov fun n => ?_⟩
  · refine eq_of_cover (Vs := fun n => Vs n ⊓ V) (fun n => inf_le_inf_right V (hle n))
      ((inf_le_inf_right V hcov).trans (le_of_eq (iSup_inf_eq _ _))) fun n => ?_
    rw [res_res, ← res_res inf_le_left (hle n), ht n, map_zero]
    exact (B n).2.1
  · rw [res_diff, ht, (B n).2.2]

section Family

variable [T2Space X] {U : ℝ → Opens X}

/-- A relative cocycle, defined on a set that contains a later member of the family, is a relative
coboundary on a member soon after `s`. -/
theorem exists_isRelCoboundary_of_growth (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) (hU : Monotone U) {s t : ℝ} (hst : s < t) (hW : U t ≤ W)
    (hcpt : IsCompact (closure ((U t : Set X) \ U s)))
    (hloc : ∀ x, (∀ r > s, x ∈ closure ((U r : Set X) \ U s)) → RelAcyclicBelow F N (U s) W x)
    (hk : k < N) {c : sec F k W} (hc : IsRelCocycle (U s) c) :
    ∃ (q : ℝ) (h : q ≤ t), s < q ∧
      IsRelCoboundary (U s) (SheafComplex.res F ((hU h).trans hW) c) := by
  let a : ℕ → ℝ := fun n => s + (t - s) / (n + 1)
  have has : ∀ n, s < a n := fun n =>
    lt_add_of_pos_right _ (div_pos (sub_pos.2 hst) (by positivity))
  have hanti : Antitone a := fun m n hmn => by
    have : (0 : ℝ) ≤ t - s := (sub_pos.2 hst).le
    dsimp only [a]
    gcongr
  have ha₀ : a 0 = t := by simp [a]
  have hat : ∀ n, a n ≤ t := fun n => (hanti (Nat.zero_le n)).trans_eq ha₀
  let E : ℕ → Set X := fun n => closure ((U (a n) : Set X) \ U s)
  have hE : ∀ n, IsCompact (E n) := fun n => hcpt.of_isClosed_subset isClosed_closure
    (closure_mono (sdiff_subset_sdiff_left (hU (hat n))))
  have hEanti : Antitone E := fun m n hmn =>
    closure_mono (sdiff_subset_sdiff_left (hU (hanti hmn)))
  have hKZ : ∀ x ∈ ⋂ n, E n, ∀ r > s, x ∈ closure ((U r : Set X) \ U s) := by
    intro x hx r hr
    obtain ⟨n, hn⟩ := exists_nat_gt ((t - s) / (r - s))
    refine closure_mono (sdiff_subset_sdiff_left (hU ?_)) (mem_iInter.1 hx n)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ (sub_pos.2 hr)] at hn
    show s + (t - s) / (n + 1) ≤ r
    rw [← le_sub_iff_add_le', div_le_iff₀ hpos]
    nlinarith
  have hKc : IsCompact (⋂ n, E n) :=
    (hE 0).of_isClosed_subset (isClosed_iInter fun n => (hE n).isClosed) (iInter_subset E 0)
  obtain ⟨A, hA, hKA, b, hbrel, hdb⟩ := exists_isRelCoboundary_of_isCompact_of_lt hfl hb k hk
    (⋂ n, E n) hKc (fun x hx => hloc x (hKZ x hx)) ⊤ (subset_univ _)
    (SheafComplex.res F inf_le_right c) (hc.res _)
  have := hfl (k - 1)
  obtain ⟨b', hb', hbb'⟩ := hbrel.exists_extend (inf_le_right : A ⊓ W ≤ W)
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' hEanti.directed_ge hE
    (fun n => (hE n).isClosed) (fun x hx => A.isOpen.mem_nhds (hKA hx))
  refine ⟨a n, hat n, has n, SheafComplex.res F ((hU (hat n)).trans hW) b', hb'.res _, ?_⟩
  refine eq_of_cover₂ (V₁ := A ⊓ U (a n)) (V₂ := U (a n) ⊓ U s) inf_le_right inf_le_left
    (fun x hx => ?_) ?_ ?_
  · by_cases hxs : x ∈ U s
    · exact Or.inr ⟨hx, hxs⟩
    · exact Or.inl ⟨hn (subset_closure ⟨hx, hxs⟩), hx⟩
  · have h : A ⊓ U (a n) ≤ A ⊓ W := inf_le_inf_left A ((hU (hat n)).trans hW)
    have e := congrArg (SheafComplex.res F h) hdb
    rw [res_res, res_res, res_diff, ← hbb', res_res] at e
    rw [res_diff, res_res, res_res]
    exact e
  · rw [res_diff, res_res, res_res, ← res_diff,
      hb'.diff.res_eq_zero _ inf_le_right, hc.2.res_eq_zero _ inf_le_right]

/-- If the relative cohomology of the members vanishes one degree lower, then a relative cocycle on
a set that contains `U t` is a relative coboundary on `U t`. -/
theorem isRelCoboundary_res_of_lower (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) (hU : Monotone U) (hleft : ∀ t, U t ≤ ⨆ s : Iio t, U s)
    {s t : ℝ} (hst : s ≤ t) (hW : U t ≤ W) (hcpt : IsCompact (closure ((U t : Set X) \ U s)))
    (ih : ∀ r, s ≤ r → ∀ e : sec F (k - 1) (U r), IsRelCocycle (U s) e → IsRelCoboundary (U s) e)
    (hloc : ∀ r, s ≤ r → r < t → ∀ x, (∀ q > r, x ∈ closure ((U q : Set X) \ U r)) →
      RelAcyclicBelow F N (U r) W x)
    (hk : k < N) {c : sec F k W} (hc : IsRelCocycle (U s) c) :
    IsRelCoboundary (U s) (SheafComplex.res F hW c) := by
  let A : Set ℝ := {r | ∃ h : r ≤ t, s ≤ r ∧
    IsRelCoboundary (U s) (SheafComplex.res F ((hU h).trans hW) c)}
  have hAs : s ∈ A := ⟨hst, le_rfl, by
    rw [hc.2.res_eq_zero _ le_rfl]
    exact isRelCoboundary_zero⟩
  have hlub : IsLUB A (sSup A) := isLUB_csSup ⟨s, hAs⟩ ⟨t, fun r hr => hr.1⟩
  have hst' : sSup A ≤ t := hlub.2 fun r hr => hr.1
  have hmem : sSup A ∈ A := by
    by_contra hnot
    obtain ⟨a, ha, -, hlim, haA⟩ := hlub.exists_seq_strictMono_tendsto_of_notMem hnot ⟨s, hAs⟩
    refine hnot ⟨hst', hlub.1 hAs, isRelCoboundary_of_iSup hfl (hU.comp ha.monotone)
      (fun n => hU (hlub.1 (haA n))) (le_iSup_of_leftContinuous hU hleft fun q hq =>
        ((hlim.eventually (eventually_gt_nhds hq)).exists).imp fun n hn => hn.le)
      (fun n => ih (a n) (haA n).2.1) fun n => ?_⟩
    rw [res_res]
    exact (haA n).2.2
  obtain ⟨hrt, hsr, b, hbs, hdb⟩ := hmem
  rcases hrt.eq_or_lt with heq | hlt
  · refine ⟨SheafComplex.res F (hU heq.ge) b, hbs.res _, ?_⟩
    rw [← res_diff, hdb, res_res]
  · exfalso
    have := hfl (k - 1)
    obtain ⟨b', hb's, rfl⟩ := hbs.exists_extend ((hU hrt).trans hW)
    have hrel : IsRelCocycle (U (sSup A)) (c - diff F (k - 1) k _ b') := by
      refine ⟨fun j => by rw [map_sub, hc.1, SheafComplex.diff_diff, sub_zero], ?_⟩
      rw [IsRel, ← res_res (V₂ := U (sSup A)) inf_le_right ((hU hrt).trans hW), map_sub, res_diff,
        hdb, sub_self, map_zero]
    obtain ⟨q, hq, hlt₁, b₁, hb₁, hdb₁⟩ := exists_isRelCoboundary_of_growth hfl hb hU hlt hW
      (hcpt.of_isClosed_subset isClosed_closure
        (closure_mono (sdiff_subset_sdiff_right (hU hsr)))) (hloc _ hsr hlt) hk hrel
    refine hlt₁.not_ge (hlub.1 ⟨hq, hsr.trans hlt₁.le,
      b₁ + SheafComplex.res F ((hU hq).trans hW) b', (hb₁.mono (hU hsr)).add (hb's.res _), ?_⟩)
    rw [map_add, hdb₁, ← res_diff, ← map_add, sub_add_cancel]

/-- **Non-characteristic deformation below a degree.**  If there is no cohomology supported outside
`U t` below degree `N + 1` where the family grows, then the cohomology of `U t` relative to `U s`
vanishes below degree `N`. -/
theorem isRelCoboundary_of_deformation (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) (hU : Monotone U) (hleft : ∀ t, U t ≤ ⨆ s : Iio t, U s)
    (hcpt : ∀ s t, s ≤ t → IsCompact (closure ((U t : Set X) \ U s)))
    (hloc : ∀ s t, s ≤ t → ∀ x, (∀ r > s, x ∈ closure ((U r : Set X) \ U s)) → x ∉ U t →
      RelAcyclicBelow F (N + 1) (U t) ⊤ x) :
    ∀ k : ℤ, k < N → ∀ s t, s ≤ t → ∀ c : sec F k (U t), IsRelCocycle (U s) c →
      IsRelCoboundary (U s) c := by
  refine forall_of_lt_of_step n₀ (fun k hk _ s t _ c _ => ?_) fun k ih hkN s t hst c hc => ?_
  · rw [eq_zero_of_isZero (hb k hk) c]
    exact isRelCoboundary_zero
  have hmem : ∀ {r : ℝ} {x}, (∀ q > r, x ∈ closure ((U q : Set X) \ U r)) → x ∉ U r := by
    intro r x hx hxr
    obtain ⟨y, hyr, hy⟩ := mem_closure_iff.1 (hx (r + 1) (by simp)) _ (U r).isOpen hxr
    exact hy.2 hyr
  have h := isRelCoboundary_res_of_lower (N := N) hfl hb hU hleft hst le_rfl (hcpt s t hst)
    (fun r hr => ih (by omega) s r hr) (fun r _ hrt x hx =>
      RelAcyclicBelow.of_pair hfl (hU hrt.le) (hloc r r le_rfl x hx (hmem hx))
        (hloc r t hrt.le x hx)) hkN hc
  rwa [res_self] at h

/-- **Non-characteristic deformation of classes that are defined on a larger set.**  If there is no
cohomology supported outside `U t` below degree `N` where the family grows, and the family grows
inside an open set `W`, then a cocycle on `W` of degree less than `N` relative to `U s` is a
relative coboundary on `U t`. -/
theorem isRelCoboundary_res_of_deformation (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) (hU : Monotone U) (hleft : ∀ t, U t ≤ ⨆ s : Iio t, U s)
    (hcpt : ∀ s t, s ≤ t → IsCompact (closure ((U t : Set X) \ U s)))
    (hloc : ∀ s t, s ≤ t → ∀ x, (∀ r > s, x ∈ closure ((U r : Set X) \ U s)) → x ∉ U t →
      RelAcyclicBelow F N (U t) ⊤ x)
    (hW : ∀ s t, s ≤ t → closure ((U t : Set X) \ U s) ⊆ W)
    (hk : k < N) {s t : ℝ} (hst : s ≤ t) (hUW : U t ≤ W) {c : sec F k W}
    (hc : IsRelCocycle (U s) c) : IsRelCoboundary (U s) (SheafComplex.res F hUW c) := by
  have hmem : ∀ {r : ℝ} {x}, (∀ q > r, x ∈ closure ((U q : Set X) \ U r)) → x ∉ U r := by
    intro r x hx hxr
    obtain ⟨y, hyr, hy⟩ := mem_closure_iff.1 (hx (r + 1) (by simp)) _ (U r).isOpen hxr
    exact hy.2 hyr
  exact isRelCoboundary_res_of_lower hfl hb hU hleft hst hUW (hcpt s t hst)
    (fun r hr => isRelCoboundary_of_deformation (N := N - 1) hfl hb hU hleft hcpt
      (by simpa using hloc) (k - 1) (by omega) s r hr)
    (fun r _ _ x hx => (hloc r r le_rfl x hx (hmem hx)).of_top
      (hW r (r + 1) (by simp) (hx (r + 1) (by simp)))) hk hc

end Family

/-! ### Pushing the support of a class off an open set

Let `τ` and `χ ≥ 0` be continuous functions, where `χ` has compact support in `W`.  If no set
`{τ + s χ ≤ 0}`, `0 ≤ s ≤ 1`, supports cohomology below degree `N` at its boundary points in the
support of `χ`, then a class on `W` of degree less than `N` with support in `{τ ≤ 0}` vanishes on
every open set on which `τ + χ` is positive. -/

/-- The open set where a continuous function is positive. -/
def positiveSet {h : X → ℝ} (hh : Continuous h) : Opens X :=
  ⟨{x | 0 < h x}, isOpen_lt continuous_const hh⟩

/-- **Pushing off the support.** -/
theorem isRelCoboundary_res_of_cutoff [T2Space X] (hfl : ∀ i, (F.X i).IsFlasque)
    (hb : ∀ i < n₀, IsZero (F.X i)) {τ χ : X → ℝ} (hτ : Continuous τ) (hχ : Continuous χ)
    (h0 : ∀ x, 0 ≤ χ x) {W O : Opens X} (hχc : HasCompactSupport χ) (hχW : tsupport χ ⊆ W)
    (hloc : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ x ∈ tsupport χ, τ x + s * χ x = 0 →
      RelAcyclicBelow F N (positiveSet (hτ.add (hχ.const_mul s))) ⊤ x)
    (hk : k < N) (hOW : O ≤ W) (hO : ∀ x ∈ O, 0 < τ x + χ x) {c : sec F k W}
    (hc : IsRelCocycle (positiveSet hτ) c) :
    IsRelCoboundary (positiveSet hτ) (SheafComplex.res F hOW c) := by
  let p : ℝ → ℝ := fun s => max 0 (min s 1)
  have hp : Continuous p := by fun_prop
  have hpm : Monotone p := fun s t h => max_le_max le_rfl (min_le_min_right 1 h)
  have hp0 : ∀ s, 0 ≤ p s := fun s => le_max_left _ _
  have hp1 : ∀ s, p s ≤ 1 := fun s => max_le zero_le_one (min_le_right _ _)
  have hpp : ∀ s t, s ≤ t → p t ≤ p s + (t - s) := by
    intro s t h
    simp only [p]
    rcases le_total t 1 with h1 | h1 <;> rcases le_total s 1 with h2 | h2 <;>
      rcases le_total 0 t with h3 | h3 <;> rcases le_total 0 s with h4 | h4 <;>
      simp [*] <;> linarith
  let U : ℝ → Opens X := fun s => W ⊓ positiveSet (hτ.add (hχ.const_mul (p s)))
  have hUmem : ∀ s x, x ∈ U s ↔ x ∈ W ∧ 0 < τ x + p s * χ x := fun s x => Iff.rfl
  have hU : Monotone U := fun s t h x hx =>
    ⟨hx.1, ((hUmem s x).1 hx).2.trans_le
      (by simpa using mul_le_mul_of_nonneg_right (hpm h) (h0 x))⟩
  have hleft : ∀ t, U t ≤ ⨆ s : Iio t, U s := by
    intro t x hx
    have hc : ContinuousAt (fun s => τ x + p s * χ x) t := by fun_prop
    obtain ⟨s, hs, hst⟩ := ((hc.eventually (lt_mem_nhds ((hUmem t x).1 hx).2)).filter_mono
      nhdsWithin_le_nhds |>.and self_mem_nhdsWithin : ∀ᶠ s in nhdsWithin t (Iio t), _ ∧ _).exists
    exact Opens.mem_iSup.2 ⟨⟨s, hst⟩, hx.1, hs⟩
  have hsub : ∀ s t, (U t : Set X) \ U s ⊆ tsupport χ := by
    intro s t x hx
    refine subset_tsupport _ fun h => hx.2 ⟨hx.1.1, ?_⟩
    have := ((hUmem t x).1 hx.1).2
    show 0 < τ x + p s * χ x
    rw [h] at this ⊢
    simpa using this
  have hcl : ∀ s t, closure ((U t : Set X) \ U s) ⊆ tsupport χ := fun s t =>
    closure_minimal (hsub s t) (isClosed_tsupport χ)
  have hz : ∀ s x, (∀ r > s, x ∈ closure ((U r : Set X) \ U s)) → 0 ≤ τ x + p s * χ x := by
    intro s x hx
    by_contra! hneg
    have hχx : 0 < χ x + 1 := by linarith [h0 x]
    have hδ : 0 < -(τ x + p s * χ x) / 2 / (χ x + 1) := by
      have : 0 < -(τ x + p s * χ x) := neg_pos.2 hneg
      positivity
    have h₁ : ∀ᶠ y in nhds x, τ y + p s * χ y < (τ x + p s * χ x) / 2 :=
      (hτ.add (hχ.const_mul (p s))).continuousAt.eventually (gt_mem_nhds
        (show τ x + p s * χ x < _ by linarith))
    have h₂ : ∀ᶠ y in nhds x, χ y < χ x + 1 := hχ.continuousAt.eventually (gt_mem_nhds (by simp))
    obtain ⟨y, ⟨hy₁, hy₂⟩, hyr, hys⟩ := mem_closure_iff_nhds.1
      (hx (s + -(τ x + p s * χ x) / 2 / (χ x + 1)) (by simpa using hδ)) _ (h₁.and h₂)
    have h₃ := ((hUmem _ y).1 hyr).2
    have h₄ := mul_le_mul_of_nonneg_right
      (hpp s (s + -(τ x + p s * χ x) / 2 / (χ x + 1)) (by simpa using hδ.le)) (h0 y)
    have h₅ := mul_le_mul_of_nonneg_left hy₂.le hδ.le
    rw [div_mul_cancel₀ _ hχx.ne'] at h₅
    rw [add_sub_cancel_left, add_mul] at h₄
    linarith
  have hp00 : p 0 = 0 := by simp [p]
  have hp11 : p 1 = 1 := by simp [p]
  have h := isRelCoboundary_res_of_deformation (N := N) hfl hb hU hleft
    (fun s t _ => hχc.isCompact.of_isClosed_subset isClosed_closure (hcl s t))
    (fun s t hst x hx hxt => by
      have hxχ := hcl _ _ (hx (s + 1) (by simp))
      refine (hloc (p t) (hp0 t) (hp1 t) x hxχ (le_antisymm (not_lt.1 fun h => hxt ⟨hχW hxχ, h⟩)
        ((hz s x hx).trans ?_))).inf (hχW hxχ)
      simpa using mul_le_mul_of_nonneg_right (hpm hst) (h0 x))
    (fun s t _ => (hcl s t).trans hχW) hk (zero_le_one : (0 : ℝ) ≤ 1) inf_le_left
    (c := c) ⟨hc.1, hc.2.mono fun x hx => by
      have := ((hUmem 0 x).1 hx).2
      rwa [hp00, zero_mul, add_zero] at this⟩
  have hOU : O ≤ U 1 := fun x hx => (hUmem 1 x).2 ⟨hOW hx, by rw [hp11, one_mul]; exact hO x hx⟩
  obtain ⟨b, hbU, hdb⟩ := h.res hOU
  refine ⟨b, hbU.res_eq_zero _ fun x hx => (hUmem 0 x).2 ⟨hOW hx.1, ?_⟩, by rw [hdb, res_res]⟩
  rw [hp00, zero_mul, add_zero]
  exact hx.2

end FurtherNotions.VanishingExt

end
