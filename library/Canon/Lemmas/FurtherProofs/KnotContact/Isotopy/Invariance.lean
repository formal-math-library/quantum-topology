/-
Invariance under isotopy from invariance under small changes.
-/
import Canon.KnotContact.LinkChord
import Canon.Lemmas.KnotContact.MorseChords
import Canon.Lemmas.KnotContact.StandardRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Convergence
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.SmallSteps

/-!
# Invariance under isotopy

Two knots with points off them are joined by a generic isotopy, and two admissible structures by a
path.  Objects made from such data that do not change under small changes of the data do not change
along the isotopy.

## Main definitions

* `KnotContact.IsGenericIsotopy F P`: a smooth isotopy `F` of knots with points `P` that is generic
  at most times.
* `KnotContact.IsStructurePath R S`: a smooth path `S` of admissible structures.

## Main results

* `KnotContact.rel_of_isGenericIsotopy`: invariance under isotopy.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- A smooth isotopy of knots with points: at all times but finitely many the chords are
nondegenerate and no three points lie on one line. -/
structure IsGenericIsotopy (F : ℝ → SpaceKnot) (P : ℝ → Space) : Prop where
  /-- The knots depend smoothly on the time. -/
  contDiff : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2
  /-- The points depend continuously on the time. -/
  continuous_point : Continuous P
  /-- At most times the knot and the point are generic. -/
  generic : {t ∈ Icc (0 : ℝ) 1 | ¬ (HasMorseLinkChords (F t) (P t) ∧
    HasSimpleLines (unitConormal (F t) ∪ unitFibre (P t)))}.Finite

/-- A smooth path of admissible structures, constant over the points of length at least `R`. -/
structure IsStructurePath (R : ℝ) (S : ℝ → Phase → Phase →L[ℝ] Phase) : Prop where
  /-- The path is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ (fun z : ℝ × Phase => S z.1 z.2) (univ ×ˢ {x | x.2 ≠ 0})
  /-- The structures are admissible. -/
  admissible : ∀ t ∈ Icc (0 : ℝ) 1, IsAdmissible (S t)
  /-- Far away the path is constant. -/
  far : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → S t x = S 0 x

theorem IsStructurePath.mono {R R' : ℝ} (h : R ≤ R') {S : ℝ → Phase → Phase →L[ℝ] Phase}
    (hS : IsStructurePath R S) : IsStructurePath R' S :=
  ⟨hS.contDiffOn, hS.admissible, fun t ht x hx hR => hS.far t ht x hx (h.trans hR)⟩

/-- The field `J'` is close to `J`: within `1 / (n + 1)` with `n` derivatives on a region that grows
with `n`, and equal to it over the points of length at least `R`. -/
def IsStructureClose (R : ℝ) (n : ℕ) (J J' : Phase → Phase →L[ℝ] Phase) : Prop :=
  (∀ m ≤ n, ∀ x : Phase, ‖x.1‖ ≤ n → (n + 1 : ℝ)⁻¹ ≤ ‖x.2‖ → ‖x.2‖ ≤ n + 1 →
    ‖iteratedFDerivWithin ℝ m J' {x | x.2 ≠ 0} x - iteratedFDerivWithin ℝ m J {x | x.2 ≠ 0} x‖ ≤
      (n + 1 : ℝ)⁻¹) ∧
  ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → J' x = J x

theorem IsStructureClose.mono {R : ℝ} {n m : ℕ} (hnm : n ≤ m) {J J' : Phase → Phase →L[ℝ] Phase}
    (h : IsStructureClose R m J J') : IsStructureClose R n J J' := by
  have h1 : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have h2 : (m + 1 : ℝ)⁻¹ ≤ (n + 1 : ℝ)⁻¹ := by gcongr
  exact ⟨fun k hk x hx1 hx2 hx3 => (h.1 k (hk.trans hnm) x (hx1.trans h1) (h2.trans hx2)
    (hx3.trans (by linarith))).trans h2, h.2⟩

theorem isStructureClose_of_eqOn (R : ℝ) (n : ℕ) {J J' : Phase → Phase →L[ℝ] Phase}
    (h : EqOn J' J {x | x.2 ≠ 0}) : IsStructureClose R n J J' := by
  refine ⟨fun m _ x _ hx _ => ?_, fun x hx _ => h hx⟩
  have hx0 : x ∈ {x : Phase | x.2 ≠ 0} := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hx)
  rw [iteratedFDerivWithin_congr h hx0, sub_self, norm_zero]
  positivity

/-- A sequence comes close to its limit. -/
theorem StructureTendsto.eventually_isStructureClose {R : ℝ} {J : ℕ → Phase → Phase →L[ℝ] Phase}
    {J₀ : Phase → Phase →L[ℝ] Phase} (h : StructureTendsto R J J₀) (n : ℕ) :
    ∀ᶠ k in atTop, IsStructureClose R n J₀ (J k) := by
  let C : Set Phase := {x | ‖x.1‖ ≤ n ∧ (n + 1 : ℝ)⁻¹ ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ n + 1}
  have hC : IsCompact C := by
    refine ((isCompact_closedBall (0 : Space) n).prod
      (isCompact_closedBall (0 : Space) (n + 1))).of_isClosed_subset ?_ fun x hx => ?_
    · exact (isClosed_le continuous_fst.norm continuous_const).inter
        ((isClosed_le continuous_const continuous_snd.norm).inter
          (isClosed_le continuous_snd.norm continuous_const))
    · simpa using ⟨hx.1, hx.2.2⟩
  have hC0 : C ⊆ {x | x.2 ≠ 0} := fun x hx => norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hx.2.1)
  have h1 : ∀ᶠ k in atTop, ∀ m ∈ Finset.range (n + 1), ∀ x ∈ C,
      dist (iteratedFDerivWithin ℝ m J₀ {x | x.2 ≠ 0} x)
        (iteratedFDerivWithin ℝ m (J k) {x | x.2 ≠ 0} x) < (n + 1 : ℝ)⁻¹ :=
    (Filter.eventually_all_finset _).2 fun m _ =>
      (Metric.tendstoUniformlyOn_iff.1 (h.tendsto m C hC hC0)) _ (by positivity)
  filter_upwards [h1] with k hk
  refine ⟨fun m hm x h2 h3 h4 => ?_, h.far k⟩
  have := hk m (Finset.mem_range.2 (Nat.lt_succ_of_le hm)) x ⟨h2, h3, h4⟩
  rw [dist_comm, dist_eq_norm] at this
  exact this.le

/-- Fields close to those of a convergent sequence converge. -/
theorem StructureTendsto.of_isStructureClose {R : ℝ} {S J : ℕ → Phase → Phase →L[ℝ] Phase}
    {J₀ : Phase → Phase →L[ℝ] Phase} (h : StructureTendsto R S J₀)
    (hJ : ∀ n, IsStructureClose R n (S n) (J n)) : StructureTendsto R J J₀ where
  tendsto m C hC hC0 := by
    have h1 := h.tendsto m C hC hC0
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ C, ‖x.1‖ ≤ N ∧ (N + 1 : ℝ)⁻¹ ≤ ‖x.2‖ ∧ ‖x.2‖ ≤ N + 1 := by
      obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn
        (f := fun x : Phase => (‖x.1‖, ‖x.2‖, ‖x.2‖⁻¹)) (continuous_fst.norm.continuousOn.prodMk
          (continuous_snd.norm.continuousOn.prodMk (continuous_snd.norm.continuousOn.inv₀
            fun x hx => norm_ne_zero_iff.2 (hC0 hx))))
      obtain ⟨N, hN⟩ := exists_nat_ge B
      refine ⟨N, fun x hx => ?_⟩
      have h2 := (hB x hx).trans hN
      simp only [Prod.norm_def, sup_le_iff, norm_norm, norm_inv] at h2
      refine ⟨h2.1, ?_, by linarith⟩
      rw [inv_le_comm₀ (by positivity) (norm_pos_iff.2 (hC0 hx))]
      linarith
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt (half_pos hε)
    filter_upwards [h1 _ (half_pos hε), eventually_ge_atTop N, eventually_ge_atTop M,
      eventually_ge_atTop m] with n hn hnN hnM hnm x hx
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast hnN
    have h3 : (M : ℝ) ≤ n := by exact_mod_cast hnM
    have h4 : (n + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ := by gcongr
    have h5 : (n + 1 : ℝ)⁻¹ ≤ 1 / (M + 1) := by rw [one_div]; gcongr
    obtain ⟨h6, h7, h8⟩ := hN x hx
    have h9 := (hJ n).1 m hnm x (h6.trans h2) (h4.trans h7) (h8.trans (by linarith))
    rw [← dist_eq_norm, dist_comm] at h9
    calc _ ≤ _ := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le (hn x hx) (h9.trans (h5.trans hM.le))
      _ = ε := add_halves ε
  far n x hx hR := by rw [(hJ n).2 x hx hR, h.far n x hx hR]

/-- Fields close to those of a path, at times that converge, converge. -/
theorem IsStructurePath.structureTendsto {R : ℝ} {S : ℝ → Phase → Phase →L[ℝ] Phase}
    (hS : IsStructurePath R S) {t : ℕ → ℝ} {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀))
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (ht' : ∀ n, t n ∈ Icc (0 : ℝ) 1) {J : ℕ → Phase → Phase →L[ℝ] Phase}
    (hJ : ∀ n, IsStructureClose R n (S (t n)) (J n)) : StructureTendsto R J (S t₀) := by
  refine StructureTendsto.of_isStructureClose ⟨fun m C hC hC0 => ?_, fun n x hx hR => ?_⟩ hJ
  · have hopen : IsOpen {x : Phase | x.2 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    have h1 := FloerAnalysis.tendstoUniformlyOn_iteratedFDerivWithin_section (U := univ) isOpen_univ
      hopen.uniqueDiffOn hS.contDiffOn m (mem_univ t₀) hC hC0
    rw [nhdsWithin_univ] at h1
    exact fun U hU => ht.eventually (h1 U hU)
  · rw [hS.far _ (ht' n) x hx hR, hS.far _ ht₀ x hx hR]

/-- **Invariance under isotopy.** Objects of a type `D` are made from a knot, a point and a
structure, `IsDatum x K p J` saying that `x` is one for `K`, `p` and `J`.  If generic data with
objects are dense, and at each time of a generic isotopy the objects of close data are equivalent,
then so are the objects at its two ends. -/
theorem rel_of_isGenericIsotopy {D : Type*} {rel : D → D → Prop}
    (symm : ∀ {x y}, rel x y → rel y x) (trans : ∀ {x y z}, rel x y → rel y z → rel x z)
    {IsDatum : D → SpaceKnot → Space → (Phase → Phase →L[ℝ] Phase) → Prop} {R : ℝ}
    (hdense : ∀ (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase),
      HasMorseLinkChords K p → HasSimpleLines (unitConormal K ∪ unitFibre p) →
      IsAdmissible J → (∀ s, ‖K 0 s‖ < R) → ‖p‖ < R → ∃ J' : ℕ → Phase → Phase →L[ℝ] Phase,
        (∀ n, ∃ x, IsDatum x K p (J' n)) ∧ StructureTendsto R J' J)
    {F : ℝ → SpaceKnot} {P : ℝ → Space} (hF : IsGenericIsotopy F P)
    (hlocal : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ J₀ : Phase → Phase →L[ℝ] Phase, IsAdmissible J₀ →
      ∀ (K K' : ℕ → SpaceKnot) (p p' : ℕ → Space) (J J' : ℕ → Phase → Phase →L[ℝ] Phase)
        (x x' : ℕ → D), KnotTendsto K (F t₀) → KnotTendsto K' (F t₀) →
        Tendsto p atTop (𝓝 (P t₀)) → Tendsto p' atTop (𝓝 (P t₀)) → StructureTendsto R J J₀ →
        StructureTendsto R J' J₀ → (∀ n, IsDatum (x n) (K n) (p n) (J n)) →
        (∀ n, IsDatum (x' n) (K' n) (p' n) (J' n)) → ∃ n, rel (x n) (x' n))
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, (∀ s, ‖F t 0 s‖ < R) ∧ ‖P t‖ < R)
    {S : ℝ → Phase → Phase →L[ℝ] Phase} (hS : IsStructurePath R S)
    {J J' : Phase → Phase →L[ℝ] Phase} (h0 : EqOn J (S 0) {x | x.2 ≠ 0})
    (h1 : EqOn J' (S 1) {x | x.2 ≠ 0}) {x x' : D} (hx : IsDatum x (F 0) (P 0) J)
    (hx' : IsDatum x' (F 1) (P 1) J') : rel x x' := by
  let A (t : ℝ) (n : ℕ) : Set D := {x | ∃ J, IsDatum x (F t) (P t) J ∧ IsStructureClose R n (S t) J}
  suffices h : ∃ n, ∀ x ∈ A 0 n, ∀ x' ∈ A 1 n, rel x x' by
    obtain ⟨n, hn⟩ := h
    exact hn x ⟨J, hx, isStructureClose_of_eqOn R n h0⟩ x'
      ⟨J', hx', isStructureClose_of_eqOn R n h1⟩
  refine rel_of_small_steps (rel := rel) (A := A) symm trans (fun t n m hnm x hx => ?_)
    (fun t₀ ht₀ ε hε => ?_) fun t₀ ht₀ t t' x x' ht ht' hx hx' => ?_
  · exact hx.imp fun J hJ => ⟨hJ.1, hJ.2.mono hnm⟩
  · have h2 : max 0 (t₀ - ε) < min 1 (t₀ + ε) := by
      rw [lt_min_iff, max_lt_iff, max_lt_iff]
      exact ⟨⟨one_pos, by linarith [ht₀.2]⟩, by linarith [ht₀.1], by linarith⟩
    obtain ⟨t, ht, hg⟩ := (Ioo_infinite h2).exists_notMem_finite hF.generic
    rw [mem_Ioo, max_lt_iff, lt_min_iff] at ht
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.1.le, ht.2.1.le⟩
    have hg' : HasMorseLinkChords (F t) (P t) ∧
        HasSimpleLines (unitConormal (F t) ∪ unitFibre (P t)) := by
      by_contra hc
      exact hg ⟨htI, hc⟩
    refine ⟨t, htI, abs_lt.2 ⟨by linarith, by linarith⟩, fun n => ?_⟩
    obtain ⟨J', hJ', hlim⟩ := hdense (F t) (P t) (S t) hg'.1 hg'.2 (hS.admissible t htI)
      (hR t htI).1 (hR t htI).2
    obtain ⟨k, hk⟩ := (hlim.eventually_isStructureClose n).exists
    obtain ⟨x, hx⟩ := hJ' k
    exact ⟨x, J' k, hx, hk⟩
  · choose h2 J hJ hJS using hx
    choose h3 J' hJ' hJS' using hx'
    exact hlocal t₀ ht₀ (S t₀) (hS.admissible t₀ ht₀) (fun n => F (t n)) (fun n => F (t' n))
      (fun n => P (t n)) (fun n => P (t' n)) J J' x x'
      (knotTendsto_of_family hF.contDiff ht) (knotTendsto_of_family hF.contDiff ht')
      ((hF.continuous_point.tendsto t₀).comp ht) ((hF.continuous_point.tendsto t₀).comp ht')
      (hS.structureTendsto ht ht₀ h2 hJS) (hS.structureTendsto ht' ht₀ h3 hJS') hJ hJ'

end KnotContact

end
