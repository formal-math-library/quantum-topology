/-
Solutions up to given times on some ends of a four-manifold, with regular local limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularLimits

/-!
# Regular limits of solutions up to later and later times

Half of a four-manifold with a long neck is a part of a manifold with ends.  There the solutions on
the whole are solutions up to a time on the ends which belong to the neck.  These times tend to
infinity with the length of the neck.  If there are no such ends, then these are the solutions on
one manifold.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.beforeOn W Z t`: the part before the time `t`
  of the ends in `Z`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsQuietBefore W Z t A S e`: outside of the
  windows in `S` there is little energy before the time `t`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasLimitsBefore W l P Z b K`: sequences of
  solutions up to the times `b i` have regular limits near each point.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.HasRegularLimits.hasLimitsBefore`: solutions
  on one manifold.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Properties which hold frequently hold along a sequence. -/
theorem exists_seq_of_frequently {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {p : ℕ → ι → Prop} (h : ∀ n, ∃ᶠ i in l, p n i) :
    ∃ i : ℕ → ι, Tendsto i (hyperfilter ℕ) l ∧ ∀ n, p n (i n) := by
  obtain ⟨V, hV⟩ := l.exists_antitone_basis
  choose i hi hiV using fun n => ((h n).and_eventually (hV.mem n)).exists
  exact ⟨i, (hV.tendsto hiV).mono_left Nat.hyperfilter_le_atTop, hi⟩

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
  {Z : Set κ} {t : ℝ}

/-- The part of the manifold before the time `t` of the ends in `Z`. -/
def beforeOn (Z : Set κ) (t : ℝ) : Set M := {x | ∀ k ∈ Z, x ∉ W.piece k (Ici t)}

@[simp]
theorem beforeOn_empty : W.beforeOn ∅ t = univ := eq_univ_of_forall fun _ _ h => h.elim

theorem beforeOn_mono {t' : ℝ} (h : t ≤ t') : W.beforeOn Z t ⊆ W.beforeOn Z t' :=
  fun _ hx k hk hxk => hx k hk ⟨hxk.1, h.trans hxk.2⟩

theorem mem_beforeOn_of_lt {x : M} (h : W.time x < t) : x ∈ W.beforeOn Z t :=
  fun _ _ hx => h.not_ge hx.2

theorem isOpen_beforeOn [Finite κ] (ht : 3 < t) : IsOpen (W.beforeOn Z t) := by
  have h1 : W.beforeOn Z t = ⋂ k, ⋂ _ : k ∈ Z, (W.piece k (Ici t))ᶜ := by
    ext x
    simp [beforeOn]
  exact h1 ▸ isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
    (isClosed_piece ht).isOpen_compl

theorem piece_subset_beforeOn {k : κ} {s : Set ℝ} (h : k ∈ Z → ∀ a ∈ s, a < t) :
    W.piece k s ⊆ W.beforeOn Z t := fun x hx l hl hxl => by
  obtain rfl : l = k := by
    by_contra h1
    exact disjoint_left.1 (W.isEndSystem.disjoint h1) hxl.1 hx.1
  exact (h hl _ hx.2).not_ge hxl.2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]

/-- On the windows of length one which are not in `S` the connection `A` has energy at most `e`
before the time `t` of the ends in `Z`. -/
def IsQuietBefore (Z : Set κ) (t : ℝ) (A : M → FormSpace) (S : Finset (κ × ℕ)) (e : ℝ≥0∞) : Prop :=
  ∀ k (j : ℕ), (k, j) ∉ S →
    ∫⁻ x in W.piece k (Ico j (j + 1)) ∩ W.beforeOn Z t, F.endDensity W.time A x ∂T.volume ≤ e

variable {W} in
/-- Earlier times. -/
theorem IsQuietBefore.mono {t' : ℝ} {A : M → FormSpace} {S : Finset (κ × ℕ)} {e : ℝ≥0∞}
    (h : W.IsQuietBefore Z t A S e) (ht : t' ≤ t) : W.IsQuietBefore Z t' A S e :=
  fun k j hj =>
    (lintegral_mono_set (inter_subset_inter_right _ (W.beforeOn_mono ht))).trans (h k j hj)

variable [J.Boundaryless] {P : Perturbation F}

/-- The members of `K i` are solutions before the time `b i` of the ends in `Z`, with one bound for
their energies there.  Along the hyperfilter each sequence of them, for indices which tend to `l`,
has a regular limit on the compact sets of the manifold, and also near times which tend to infinity
on an end, far before the times `b i` if the end is in `Z`. -/
structure HasLimitsBefore {ι : Type*} (l : Filter ι) (P : Perturbation F) (Z : Set κ) (b : ι → ℝ)
    (K : ι → Set (M → FormSpace)) : Prop where
  tendsto : Tendsto b l atTop
  isConnection {i : ι} {A : M → FormSpace} : A ∈ K i → F.IsConnection A
  equation_eq_zero {i : ι} {A : M → FormSpace} : A ∈ K i → ∀ x ∈ W.beforeOn Z (b i),
    P.equation A x = 0
  exists_lintegral_le : ∃ C : ℝ≥0, ∀ᶠ i in l, ∀ A ∈ K i,
    ∫⁻ x in W.beforeOn Z (b i), F.endDensity W.time A x ∂T.volume ≤ C
  exists_limit {i : ℕ → ι} {A : ℕ → M → FormSpace} : Tendsto i (hyperfilter ℕ) l →
    (∀ n, A n ∈ K (i n)) →
    ∃ B, P.IsOntoAt B ∧ ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in hyperfilter ℕ, ∃ g ∈ F.gaugeGroup,
      ∀ x, W.time x ≤ R → ‖F.gaugeTransform g (A n) x - B x‖ ≤ δ
  exists_limit_far {i : ℕ → ι} {A : ℕ → M → FormSpace} {k : κ} {t : ℕ → ℝ} :
    Tendsto i (hyperfilter ℕ) l → (∀ n, A n ∈ K (i n)) → Tendsto t (hyperfilter ℕ) atTop →
    (k ∈ Z → Tendsto (fun n => b (i n) - t n) (hyperfilter ℕ) atTop) →
    ∃ B, (N k).perturbation.IsOntoAt B ∧ ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in hyperfilter ℕ,
      ∃ g ∈ (N k).bundle.cylinder.gaugeGroup, ∀ p, |p.1| ≤ R →
        ‖(N k).bundle.cylinder.gaugeTransform g
          (fun p => A n ((W.endAt k).map (p.1 + ε k * t n, p.2))) p - B p‖ ≤ δ

variable {W}

omit [J.Boundaryless] in
/-- Connections which are quiet on whole ends. -/
theorem IsQuietOff.isQuietBefore {A : M → FormSpace} {S : Finset (κ × ℕ)} {e : ℝ≥0∞}
    (h : W.IsQuietOff A S e) : W.IsQuietBefore Z t A S e :=
  fun k j hj => (lintegral_mono_set inter_subset_left).trans (h k j hj)

/-- **Solutions on one manifold** are solutions up to all times. -/
theorem HasRegularLimits.hasLimitsBefore {K : Set (M → FormSpace)} (hK : W.HasRegularLimits P K) :
    W.HasLimitsBefore atTop P ∅ (Nat.cast : ℕ → ℝ) fun _ => K where
  tendsto := tendsto_natCast_atTop_atTop
  isConnection h := (hK.isSolution h).isConnection
  equation_eq_zero h x _ := congrFun (Perturbation.isSolution_iff.1 (hK.isSolution h)).2 x
  exists_lintegral_le := hK.exists_lintegral_le.imp fun C hC => .of_forall fun _ => by
    simpa using hC
  exists_limit _ hA := hK.exists_limit hA
  exists_limit_far _ hA ht _ := hK.exists_limit_far hA ht

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
