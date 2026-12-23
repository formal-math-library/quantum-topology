/-
Spin-c structures which are exactly those of given data on the ends.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Model
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Prescribed

/-!
# Exact ends

Let a spin-c structure on a four-manifold be isomorphic to those of given data on the ends.  Then
there is an isomorphic one which is equal to those of the data from a given time on.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_forall_isIdentification`: structures which are
  prescribed along disjoint pieces.
* `FurtherProofs.MonopoleKnot.Ends.exists_isIso`: exact ends.
* `FurtherProofs.MonopoleKnot.Bordism.exists_cobordism`,
  `FurtherProofs.MonopoleKnot.Bordism.Structure.exists_model`: structures on bordisms.
-/

open scoped Manifold ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {T : MetricFrame I M 4} {S : SpincBundle T}
  {κ : Type*} [Finite κ]

/-- **Spin-c structures which are prescribed along disjoint pieces.** -/
theorem SpincBundle.exists_forall_isIdentification [SigmaCompactSpace M] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : κ → Type*}
    [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace H' (N k)] [∀ k, IsManifold I' ∞ (N k)]
    {T' : ∀ k, MetricFrame I' (N k) 4} {S' : ∀ k, SpincBundle (T' k)}
    {j : ∀ k, OpenPartialHomeomorph (N k) M} {g : ∀ k, N k → ℂ}
    (h : ∀ k, (S' k).IsIso S (j k) (g k)) (hd : Pairwise (onFun Disjoint fun k => (j k).target))
    {C : κ → Set M} (hC : ∀ k, IsClosed (C k)) (hCj : ∀ k, C k ⊆ (j k).target) :
    ∃ (S₁ : SpincBundle T) (f : M → ℂ), S₁.IsIso S (.refl M) f ∧
      ∀ k, ∃ (s : Set (N k)) (hs : IsOpen s), C k ⊆ ((j k).restrOpen s hs).target ∧
        (∀ x ∈ ((j k).restrOpen s hs).source, f (j k x) = g k x) ∧
        (S' k).plus.IsIdentification S₁.plus ((j k).restrOpen s hs) ∧
          (S' k).minus.IsIdentification S₁.minus ((j k).restrOpen s hs) := by
  classical
  have := Fintype.ofFinite κ
  suffices H : ∀ A : Finset κ, ∃ (S₁ : SpincBundle T) (f : M → ℂ), S₁.IsIso S (.refl M) f ∧
      ∀ k ∈ A, ∃ (s : Set (N k)) (hs : IsOpen s), C k ⊆ ((j k).restrOpen s hs).target ∧
        (∀ x ∈ ((j k).restrOpen s hs).source, f (j k x) = g k x) ∧
        (S' k).plus.IsIdentification S₁.plus ((j k).restrOpen s hs) ∧
          (S' k).minus.IsIdentification S₁.minus ((j k).restrOpen s hs) by
    obtain ⟨S₁, f, h1, h2⟩ := H Finset.univ
    exact ⟨S₁, f, h1, fun k => h2 k (Finset.mem_univ k)⟩
  intro A
  induction A using Finset.cons_induction with
  | empty =>
    exact ⟨S, 1, .of_isIdentification (S.plus.isIdentification_ofSet isOpen_univ),
      fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | cons l A hl ih =>
    obtain ⟨S₀, f₀, hf₀, hA⟩ := ih
    have hl₀ := (h l).trans hf₀.symm
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at hl₀
    obtain ⟨S₁, f, s, hs, D, hD, hCs, hDj, hf, hfs, hfD, hp, hm, hp', hm'⟩ :=
      hl₀.exists_isIdentification (hC l) (hCj l)
    refine ⟨S₁, _, OpenPartialHomeomorph.refl_trans (.refl M) ▸ hf.trans hf₀, fun k hk => ?_⟩
    rcases Finset.mem_cons.1 hk with rfl | hk
    · exact ⟨s, hs, hCs, fun x hx => (congrArg (· * f₀ (j k x)) (hfs x hx)).trans
        (inv_mul_cancel_right₀ (hf₀.ne_zero trivial) _), hp, hm⟩
    · obtain ⟨s', hs', hCs', hfs', hp'', hm''⟩ := hA k hk
      have hkl : k ≠ l := fun h => hl (h ▸ hk)
      have ho := hs'.inter ((j k).isOpen_inter_preimage hD)
      have he : (j k).restrOpen _ ho ≈ ((j k).restrOpen s' hs').trans (.ofSet D hD) :=
        ⟨by
          ext x
          exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.1.1, h.2⟩⟩,
          fun x _ => rfl⟩
      refine ⟨_, ho, fun y hy => ⟨hCj k hy, (hCs' hy).2, (j k).map_target (hCj k hy), ?_⟩,
        fun x hx => (congrArg (· * f₀ (j k x)) (hfD _ hx.2.2.2)).trans ((one_mul _).trans
          (hfs' x ⟨hx.1, hx.2.1⟩)), (hp''.trans hp').of_eqOnSource he,
            (hm''.trans hm').of_eqOnSource he⟩
      rw [mem_preimage, (j k).right_inv (hCj k hy)]
      exact hDj fun hy' => disjoint_left.1 (hd hkl) (hCj k hy) hy'

omit [FiniteDimensional ℝ E] [T2Space M] [Finite κ] in
/-- Manifolds with ends are countable unions of compact sets. -/
theorem Ends.sigmaCompactSpace {N : κ → SliceDatum} {ε : κ → ℝ} (W : Ends T N ε) :
    SigmaCompactSpace M :=
  ⟨fun n : ℕ => {x | W.time x ≤ n}, fun n => W.isEndSystem.isCompact_le n,
    iUnion_eq_univ_iff.2 fun x => exists_nat_ge (W.time x)⟩

/-- **Exact ends.**  A spin-c structure which is isomorphic to those of the data on the ends is
isomorphic to one which is equal to those of the data from the time `r` on. -/
theorem Ends.exists_isIso {N : κ → SliceDatum} {ε : κ → ℝ} (W : Ends T N ε)
    {g : ∀ k, ℝ × (N k).Slice → ℂ} (h : ∀ k, (N k).spinc.IsIso S (W.map k) (g k)) {r : ℝ}
    (hr : 0 < r) : ∃ (S₁ : SpincBundle T) (f : M → ℂ) (W₁ : S₁.Ends N ε), S₁.IsIso S (.refl M) f ∧
      (∀ k p, r ≤ ε k * p.1 → f (W.map k p) = g k p) ∧
      ∀ k p, 0 < ε k * p.1 → W₁.map k p = W.map k (p.1 + ε k * r, p.2) := by
  have hW := W.isEndSystem
  have := W.sigmaCompactSpace
  have hC (k : κ) : IsClosed ((W.map k).target ∩ {x | r ≤ W.time x}) := by
    have h1 : (W.map k).target ∩ {x | r ≤ W.time x} =
        {x | r ≤ W.time x} ∩ (⋃ l : {l // l ≠ k}, (W.map l).target)ᶜ := by
      ext x
      simp only [mem_inter_iff, mem_compl_iff, mem_iUnion, not_exists, mem_ofPred_eq]
      refine ⟨fun hx => ⟨hx.2, fun l hl => disjoint_left.1 (hW.disjoint l.2) hl hx.1⟩, fun hx => ?_⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hW.iUnion_target.symm ▸ hr.trans_le hx.1 :
        x ∈ ⋃ l, (W.map l).target)
      obtain rfl : l = k := by_contra fun h => hx.2 ⟨l, h⟩ hl
      exact ⟨hl, hx.1⟩
    rw [h1]
    exact (isClosed_le continuous_const hW.contMDiff.continuous).inter
      (isOpen_iUnion fun l : {l // l ≠ k} => (W.map l).open_target).isClosed_compl
  obtain ⟨S₁, f, hf, hS⟩ := SpincBundle.exists_forall_isIdentification h hW.disjoint hC
    fun k => inter_subset_left
  choose s hs hCs hfs hp hm using hS
  let m (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M :=
    ((translate (N k).Slice (ε k * r)).trans ((W.map k).restrOpen (s k) (hs k))).restrOpen
      {p | 0 < ε k * p.1} (isOpen_lt continuous_const (continuous_const.mul continuous_fst))
  have hε (k : κ) (t : ℝ) : ε k * (t + ε k * r) = ε k * t + r := by
    rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]
  have hW1 {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
      (p.1 + ε k * r, p.2) ∈ (W.map k).source :=
    (W.mem_source_map k _).2 ((add_pos hp hr).trans_eq (hε k p.1).symm)
  have hW2 {k : κ} {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) : W.time (m k p) = ε k * p.1 + r :=
    (hW.apply_map k _ (hW1 hp)).trans (hε k p.1)
  have hsr {k : κ} {p : ℝ × (N k).Slice} (hp : r ≤ ε k * p.1) :
      p ∈ ((W.map k).restrOpen (s k) (hs k)).source := by
    have h1 := (W.mem_source_map k p).2 (hr.trans_le hp)
    have h2 := (hCs k ⟨(W.map k).map_source h1, hp.trans_eq (hW.apply_map k p h1).symm⟩).2
    rw [mem_preimage, (W.map k).left_inv h1] at h2
    exact ⟨h1, h2⟩
  have hms (k : κ) (p : ℝ × (N k).Slice) : p ∈ (m k).source ↔ 0 < ε k * p.1 :=
    ⟨fun h => h.2, fun h => ⟨⟨mem_univ p, hsr ((by linarith : r ≤ ε k * p.1 + r).trans_eq
      (hε k p.1).symm)⟩, h⟩⟩
  have hmp (k : κ) : (N k).spinc.plus.IsIdentification S₁.plus (m k) :=
    (((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate _).trans (hp k)).restrOpen _
  have hmm (k : κ) : (N k).spinc.minus.IsIdentification S₁.minus (m k) :=
    (((sliceSpinors (N k).isLocalFrameOn (N k).contMDiff_field
      (N k).field_ne_zero).toMetricBundle.isIdentification_translate _).trans (hm k)).restrOpen _
  refine ⟨S₁, f, ⟨⟨W.sign_mul_self, m, hms, fun k => (hmp k).toIsIdentification,
    fun x => W.time x - r, hW.contMDiff.sub contMDiff_const, fun R => ?_, fun k p hp => ?_, ?_,
    fun k l hkl => ?_⟩, hmp, hmm⟩, hf, fun k p hp => hfs k p (hsr hp), fun k p _ => rfl⟩
  · simpa only [sub_le_iff_le_add] using hW.isCompact_le (R + r)
  · exact sub_eq_of_eq_add (hW2 ((hms k p).1 hp))
  · ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hx⟩
      obtain ⟨p, hp, rfl⟩ := (m k).image_source_eq_target.symm ▸ hx
      have h1 := (hms k p).1 hp
      exact sub_pos.2 ((lt_add_of_pos_left r h1).trans_eq (hW2 h1).symm)
    · intro hx
      have hx : r < W.time x := sub_pos.1 hx
      obtain ⟨k, p, hp, rfl⟩ := hW.exists_map_eq (hr.trans hx)
      have h1 : W.time (W.map k p) = ε k * p.1 := hW.apply_map k p hp
      have h2 : 0 < ε k * (p.1 - ε k * r) := by
        have h3 := hε k (p.1 - ε k * r)
        rw [sub_add_cancel] at h3
        linarith
      refine ⟨k, ?_⟩
      have h3 := (m k).map_source ((hms k (p.1 - ε k * r, p.2)).2 h2)
      rwa [show m k _ = W.map k (p.1 - ε k * r + ε k * r, p.2) from rfl, sub_add_cancel] at h3
  · exact (hW.disjoint hkl).mono (fun _ hx => hx.1.1.1) fun _ hx => hx.1.1.1

end

namespace Bordism

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X : Bordism Y Y'}

/-- **Exact ends** of spin-c structures on bordisms.  The isomorphisms at the ends may be given. -/
theorem exists_cobordism (S : SpincStructure X.frame) {N : ∀ i, (Y i).Datum}
    {N' : ∀ i, (Y' i).Datum} {g : ∀ i, ℝ × (Y i).Slice → ℂ} {g' : ∀ i, ℝ × (Y' i).Slice → ℂ}
    (hg : ∀ i, (N i).toSliceDatum.spinc.IsIso S.bundle (X.incoming i).map (g i))
    (hg' : ∀ i, (N' i).toSliceDatum.spinc.IsIso S.bundle (X.outgoing i).map (g' i)) {r : ℝ}
    (hr : 0 < r) : ∃ (S₁ : SpincBundle S.frame) (f : X.Space → ℂ)
      (W : S₁.Cobordism (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum),
      S₁.IsIso S.bundle (.refl X.Space) f ∧
        (∀ i t y, r ≤ t → f ((X.incoming i).map (-t, y)) = g i (-t, y)) ∧
        (∀ i t y, r ≤ t → f ((X.outgoing i).map (t, y)) = g' i (t, y)) ∧
        (∀ i p, p.1 < 0 → W.map (.inl i) p = (X.incoming i).map (p.1 - r, p.2)) ∧
          ∀ i p, 0 < p.1 → W.map (.inr i) p = (X.outgoing i).map (p.1 + r, p.2) := by
  have hX := X.isEndSystem
  let W : Ends S.frame (Sum.elim (fun i => (N i).toSliceDatum) fun i => (N' i).toSliceDatum)
      (Sum.elim (fun _ => -1) fun _ => 1) :=
    { sign_mul_self := by rintro (i | i) <;> norm_num
      map
        | .inl i => (X.incoming i).map
        | .inr i => (X.outgoing i).map
      mem_source_map
        | .inl i => (X.incoming i).mem_source_map
        | .inr i => (X.outgoing i).mem_source_map
      isIdentification
        | .inl i => (hg i).toIsIdentification
        | .inr i => (hg' i).toIsIdentification
      time := X.time
      isEndSystem :=
        { contMDiff := hX.contMDiff
          isCompact_le := hX.isCompact_le
          apply_map
            | .inl i => hX.apply_map (.inl i)
            | .inr i => hX.apply_map (.inr i)
          iUnion_target := by
            rw [← hX.iUnion_target, iUnion_sum, iUnion_sum]
            rfl
          disjoint := by
            rintro (i | i) (j | j) h
            exacts [hX.disjoint h, hX.disjoint h, hX.disjoint h, hX.disjoint h] } }
  obtain ⟨S₁, f, W₁, h1, h2, h3⟩ := W.exists_isIso (S := S.bundle)
    (g := Sum.rec g g') (Sum.rec hg hg') hr
  refine ⟨S₁, f, W₁, h1, fun i t y ht => h2 (.inl i) (-t, y) (ht.trans_eq (neg_mul_neg 1 t ▸
    (one_mul t).symm)), fun i t y ht => h2 (.inr i) (t, y) (ht.trans_eq (one_mul t).symm),
      fun i p hp => ?_, fun i p hp => ?_⟩
  · refine (h3 (.inl i) p ((neg_pos.2 hp).trans_eq (neg_one_mul p.1).symm)).trans ?_
    exact congrArg (fun t => (X.incoming i).map (p.1 + t, p.2)) (neg_one_mul r)
  · refine (h3 (.inr i) p (hp.trans_eq (one_mul p.1).symm)).trans ?_
    exact congrArg (fun t => (X.outgoing i).map (p.1 + t, p.2)) (one_mul r)

/-- **Exact ends**: the spin-c structures of bordisms for which monopoles are counted. -/
theorem Structure.exists_model {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData}
    (S : X.Structure N N') :
    ∃ (M : X.Model N N') (g : X.Space → ℂ), M.bundle.IsIso S.bundle (.refl X.Space) g := by
  choose _ _ g hg using S.incoming
  choose _ _ g' hg' using S.outgoing
  obtain ⟨S₁, f, W, h1, -, -, h2, h3⟩ := exists_cobordism S.toSpincStructure
    (N := fun i => (N i).toDatum) (N' := fun i => (N' i).toDatum) hg hg' one_pos
  exact ⟨⟨⟨S.frame, S.isIdentification, S₁⟩, W, h2, h3⟩, f, h1⟩

end Bordism

end FurtherProofs.MonopoleKnot
