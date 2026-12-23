/-
The numbers of solutions modulo automorphisms on cylinders over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.TimeShift
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Disjoint
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.SerialDegree
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CompositeCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.ConstantCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CylinderUnions
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitTensors
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.TimedForms

/-!
# Numbers of solutions on cylinders

A bordism which consists of cylinders, with a two-form which does not depend on the time, induces
the identity: its numbers of solutions modulo automorphisms are the unit matrix up to a boundary.

On one cylinder the equation may be the same at all times.  Several cylinders are a composite of
those with smaller ranks and the last one, without slices in the middle.

## Main definition

* `FurtherProofs.Orbifold.Bordism.AreCylinders X j`: bordisms which consist of cylinders.

## Main result

* `FurtherProofs.Orbifold.Bordism.AreCylinders.sub_mem_range_boundary`
-/

open scoped Manifold ContDiff Quaternion
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

/-- The differential for another numbering of the factors. -/
private theorem signedSum_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι]
    [DecidableEq ι'] {A : ι → Type*} [∀ i, Fintype (A i)] {D : ∀ i, Matrix (A i) (A i) ℤ}
    {d : ∀ i, A i → ZMod 2} {r : ι → ℕ} (e : ι' ≃ ι) (f : (∀ i, A (e i)) → ℤ) (s : ∀ i, A i) :
    signedSum D (fun s => f fun i => s (e i)) s r d =
      signedSum (fun i => D (e i)) f (fun i => s (e i)) (r ∘ e) fun i => d (e i) := by
  rw [signedSum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (fun q z => degreeSign q * z) ?_
    (Finset.sum_congr rfl fun y _ => congrArg (D (e i) (s (e i)) y * f ·)
      (update_comp_eq_of_injective' s e.injective i y))
  rw [Finset.sum_filter, Finset.sum_filter, ← e.sum_comp]
  rfl

/-- Boundaries for another numbering of the ends. -/
private theorem OrbitEntries.equiv_mem_range_boundary {ι ι' : Type} [Fintype ι] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] {N : ι → FloerSlice} {S : ∀ i, (N i).Symmetry} {r : ι → ℕ}
    (e : ι' ≃ ι) {c : OrbitEntries (fun i => S (e i)) fun i => S (e i)}
    (hc : c ∈ (boundary (r ∘ e) (r ∘ e)).range) :
    (fun s t => c (fun i => s (e i)) fun i => t (e i) : OrbitEntries S S) ∈
      (boundary r r).range := by
  obtain ⟨b, rfl⟩ := hc
  refine ⟨fun s t => b (fun i => s (e i)) fun i => t (e i), funext₂ fun s t => ?_⟩
  have h1 := signedSum_equiv (D := fun i => (S i).differential) (d := fun i => (S i).degree)
    (r := r) e (fun s => b s fun i => t (e i)) s
  have h2 := signedSum_equiv (D := fun i => (S i).differential.transpose)
    (d := fun i => (S i).degree) (r := r) e (b fun i => s (e i)) t
  exact congrArg₂ (· + ·) h1 h2

namespace Bordism

private theorem isPart_self {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
    (Y : Bordism N N') :
    Y.IsPart Y.bundle univ (fun i => Y.incoming i) (fun k => Y.outgoing k)
      (fun _ _ => .refl ℝ ℍ[ℝ]) (fun _ _ => .refl ℝ ℍ[ℝ]) (.refl Y.Space) fun _ => .refl ℝ ℍ[ℝ] :=
  IsEmbedded.isPart_refl ⟨rfl, rfl, .refl _, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem isFrom_self {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {S : ∀ i, (N i).Symmetry} {S' : ∀ k, (N' k).Symmetry} {Y : Bordism N N'}
    (w : Y.OrientingForm S S') : w.IsFrom Y.frame (.refl Y.Space) w.toFun := fun x _ =>
  (MetricBundle.trivial Y.frame ℝ).isIdentification_refl.toIsIdentification.isPulledBackAt
    (mem_univ x)

/-- The numbers of solutions on the bordisms which consist of cylinders numbered by `κ` are the unit
matrix up to a boundary. -/
private def InducesUnit (κ : Type) [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ {N : κ → FloerSlice} {S : ∀ i, (N i).Symmetry} {Y : Bordism N N} {w : Y.OrientingForm S S}
    {a : ∀ i, OpenPartialHomeomorph (tube (N i)).Space Y.Space} {r : κ → ℕ} {c : OrbitEntries S S},
    AreTubes Y w a → Y.IsOrbitCount r r w c →
      (c - fun s t => if s = t then 1 else 0) ∈ (OrbitEntries.boundary r r).range

section Reindex

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']

/-- The unit matrix for another numbering of the ends. -/
private theorem sub_mem_of_reindex {N : ι → FloerSlice} {S : ∀ i, (N i).Symmetry} {r : ι → ℕ}
    {Y : Bordism N N} {w : Y.OrientingForm S S} (e : ι' ≃ ι)
    (h : ∀ {c}, (Y.reindex e e).IsOrbitCount (r ∘ e) (r ∘ e) (reindexForm w e) c →
      (c - fun s t => if s = t then 1 else 0) ∈ (OrbitEntries.boundary (r ∘ e) (r ∘ e)).range)
    {c : OrbitEntries S S} (hc : Y.IsOrbitCount r r w c) :
    (c - fun s t => if s = t then 1 else 0) ∈ (OrbitEntries.boundary r r).range := by
  obtain ⟨c', hc'⟩ := exists_isOrbitCount (reindexForm w e) (hc.1.comp e.injective)
    (hc.1.comp e.injective)
  have h1 := Y.isIsomorphism_refl.sub_mem_range_boundary (fun x _ => isFrom_self w x trivial)
    (hc'.of_reindex (a := w) rfl) hc
  have h2 := OrbitEntries.equiv_mem_range_boundary e (h hc')
  have h3 : (fun s t : ∀ i, (S i).Orbit => c' (fun i => s (e i)) (fun i => t (e i)) -
      if (fun i => s (e i)) = fun i => t (e i) then 1 else 0) =
        (fun s t => c' (fun i => s (e i)) fun i => t (e i)) - fun s t => if s = t then 1 else 0 :=
    funext₂ fun s t => congrArg (_ - ·) (if_congr
      ⟨fun h => funext (e.surjective.forall.2 (congrFun h)), fun h => h ▸ rfl⟩ rfl rfl)
  exact (congrArg (· ∈ (OrbitEntries.boundary r r).range) (sub_add_sub_cancel _ _ _)).mp
    (add_mem h1 (mem_of_eq_of_mem h3.symm h2))

private theorem InducesUnit.of_equiv (h : InducesUnit ι') (e : ι' ≃ ι) : InducesUnit ι :=
  fun hY hc => sub_mem_of_reindex e (fun hc' => h (hY.reindex e) hc') hc

end Reindex

/-- **One cylinder**: the equation may be the same at all times. -/
private theorem inducesUnit_unit : InducesUnit Unit := by
  intro N S Y w a r c h hc
  obtain ⟨N₀, rfl⟩ : ∃ N₀, N = fun _ => N₀ := ⟨N (), rfl⟩
  obtain ⟨S₀, rfl⟩ : ∃ S₀ : N₀.Symmetry, S = fun _ => S₀ := ⟨S (), rfl⟩
  obtain ⟨V, hV⟩ := h.exists_isPiece ()
  have hI : (tube N₀).IsIsomorphism Y (a ()) V :=
    hV.isIsomorphism ((iUnion_const (a ()).target).symm.trans h.iUnion_eq)
  -- the two-form on the line
  have h0 := isPart_self Y
  have hp : (tube N₀).IsPart Y.bundle univ (fun _ p => a () ((tube N₀).incoming () p))
      (fun _ p => a () ((tube N₀).outgoing () p)) (fun _ p => V ((tube N₀).incoming () p))
      (fun _ p => V ((tube N₀).outgoing () p)) (a ()) V :=
    ⟨hI.source_eq, hI.target_eq, hI.isPositive, hI.map_mul, hI.isCovered, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  obtain ⟨w₀, hw₀⟩ := hp.exists_orientingForm (S := fun _ => S₀) (S' := fun _ => S₀)
    w.isOrientingForm (fun _ => by
      obtain ⟨r, hr⟩ := (isFrom_self w).isFormNear_incoming h0 ()
      obtain ⟨r', hr'⟩ := hV.exists_incoming ()
      have h1 {t : ℝ} (ht : t < -max r r') : t < -r ∧ t < -r' :=
        ⟨ht.trans_le (neg_le_neg (le_max_left r r')), ht.trans_le (neg_le_neg (le_max_right r r'))⟩
      refine ⟨max r r', fun p hp => (hr p (h1 hp).1).congr ?_⟩
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
        using (hr' q (h1 hq).2).1.symm) fun _ => by
      obtain ⟨r, hr⟩ := (isFrom_self w).isFormNear_outgoing h0 ()
      obtain ⟨r', hr'⟩ := hV.exists_outgoing ()
      refine ⟨max r r', fun p hp => (hr p (max_lt_iff.1 hp).1).congr ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp] with q hq
        using (hr' q (max_lt_iff.1 hq).2).1.symm
  obtain ⟨v, hv, -⟩ := w₀.exists_isPartOf (SliceType.lineModel N₀ N₀.isLocallyDouble.hasIndexStep)
  have hv' : v.toFun = fun p => S₀.signs.unitForm.toFun p.2 := funext fun p => by
    obtain ⟨b, hb, h1⟩ := hv p trivial
    obtain ⟨b', hb', -, h2⟩ := h.isFormAt () p
    have h3 := hb.trans (hw₀ p (hV.source_eq.ge trivial))
    rw [OpenPartialHomeomorph.refl_trans] at h3
    exact h3.eq_of_norm_eq_one hb' hI.isPositive w.isOrientingForm (v.norm_eq_one p)
      (S₀.signs.unitForm.norm_eq_one _) h1 h2
  obtain ⟨P, o, h1, h2, h3, h4⟩ := S₀.exists_isFormFamily r r hv'
  obtain ⟨m, w', P', o', hw', h1', h2', h3', rfl⟩ := hc.exists_isFormFamily
  have h5 := hI.orbitNumber_sub_mem_range hc.1 hc.1 hw₀ hv hw' h1 h2 h3 h1' h2' h3'
  rwa [h4] at h5

/-- The slices of the empty family. -/
private abbrev noSymmetry (i : Empty) : (noSlice i : FloerSlice).Symmetry := i.elim

/-- The numbers of solutions on a part which consists of cylinders. -/
private theorem AreTubes.exists_isOrbitCount {κ : Type} [Fintype κ] [DecidableEq κ]
    {N : κ → FloerSlice} {S : ∀ k, (N k).Symmetry}
    {L : Bordism (Sum.elim N noSlice) (Sum.elim N noSlice)}
    {w : L.OrientingForm (Sum.rec S noSymmetry) (Sum.rec S noSymmetry)}
    {a : ∀ k, OpenPartialHomeomorph (tube (Sum.elim N noSlice k)).Space L.Space}
    (h : AreTubes L w a) (hκ : InducesUnit κ) {r : κ → ℕ} (hr : Injective r) :
    ∃ n : OrbitEntries S S, (n - fun s t => if s = t then 1 else 0) ∈
        (OrbitEntries.boundary r r).range ∧ n.differentialRight r = n.differentialLeft r ∧
      (∀ s t, n s t ≠ 0 → ∑ k, (S k).degree (s k) = ∑ k, (S k).degree (t k)) ∧
      L.IsOrbitCount (Sum.elim r isEmptyElim) (Sum.elim r isEmptyElim) w
        fun s t => n (fun k => s (.inl k)) fun k => t (.inl k) := by
  obtain ⟨n, hn⟩ := Bordism.exists_isOrbitCount (reindexForm w (Equiv.sumEmpty κ Empty).symm) hr hr
  exact ⟨n, hκ (h.reindex _) hn, hn.differentialRight_eq, fun _ _ => hn.sum_degree_eq,
    IsOrbitCount.of_reindex (a := w) (r := Sum.elim r isEmptyElim) (r' := Sum.elim r isEmptyElim)
      rfl hn⟩

/-- **Two sets of cylinders**, such that those in the second one have larger ranks. -/
private theorem AreTubes.sub_mem_of_sum {ι₁ ι₂ : Type} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁]
    [DecidableEq ι₂] [Nonempty ι₁] [Nonempty ι₂] (h₁ : InducesUnit ι₁) (h₂ : InducesUnit ι₂)
    {N : ι₁ ⊕ ι₂ → FloerSlice} {S : ∀ i, (N i).Symmetry} {Y : Bordism N N}
    {w : Y.OrientingForm S S} {a : ∀ i, OpenPartialHomeomorph (tube (N i)).Space Y.Space}
    {r : ι₁ ⊕ ι₂ → ℕ} (hr : ∀ i k, r (.inl i) < r (.inr k)) {c : OrbitEntries S S}
    (h : AreTubes Y w a) (hc : Y.IsOrbitCount r r w c) :
    (c - fun s t => if s = t then 1 else 0) ∈ (OrbitEntries.boundary r r).range := by
  obtain ⟨N₁, N₂, rfl⟩ : ∃ N₁ N₂, N = Sum.elim N₁ N₂ := ⟨_, _, (Sum.elim_comp_inl_inr N).symm⟩
  obtain ⟨S₁, S₂, rfl⟩ : ∃ (S₁ : ∀ i, (N₁ i).Symmetry) (S₂ : ∀ i, (N₂ i).Symmetry),
      S = Sum.rec S₁ S₂ := ⟨fun i => S (.inl i), fun i => S (.inr i),
        funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  have hne (i) : (a i).target.Nonempty := by
    obtain ⟨y⟩ : Nonempty (Sum.elim N₁ N₂ i).Space := inferInstance
    exact ⟨_, (h.exists_isPiece i).choose_spec.mem_target (0, y)⟩
  obtain ⟨i₁⟩ := ‹Nonempty ι₁›
  obtain ⟨i₂⟩ := ‹Nonempty ι₂›
  obtain ⟨X, L, R, k, k', b, b₁, b₂, V, V₁, V₂, hX, hXp, hLp, hRp⟩ := Y.exists_isComposite
    (U := ⋃ i, (a (.inl i)).target) (V := ⋃ i, (a (.inr i)).target)
    (isOpen_iUnion fun i => (a _).open_target) (isOpen_iUnion fun i => (a _).open_target)
    (disjoint_iUnion_left.2 fun i => disjoint_iUnion_right.2 fun k => h.disjoint Sum.inl_ne_inr)
    ((iUnion_sum (s := fun i => (a i).target)).symm.trans h.iUnion_eq)
    ((hne _).mono (subset_iUnion (fun i => (a (.inl i)).target) i₁))
    ((hne _).mono (subset_iUnion (fun i => (a (.inr i)).target) i₂))
    (fun i => (h.target_subset _).1.trans (subset_iUnion (fun i => (a (.inl i)).target) i))
    (fun i => (h.target_subset _).1.trans (subset_iUnion (fun i => (a (.inr i)).target) i))
    (fun i => (h.target_subset _).2.trans (subset_iUnion (fun i => (a (.inl i)).target) i))
    (fun i => (h.target_subset _).2.trans (subset_iUnion (fun i => (a (.inr i)).target) i))
  -- two-forms on the parts
  have h0 := isPart_self Y
  have hw := isFrom_self w
  obtain ⟨wX, hwX⟩ := hXp.exists_orientingForm (S := Sum.rec S₁ S₂) (S' := Sum.rec S₁ S₂)
    w.isOrientingForm (hw.isFormNear_incoming h0) (hw.isFormNear_outgoing h0)
  obtain ⟨wL, hwL⟩ := hLp.exists_orientingForm (S := Sum.rec S₁ noSymmetry)
    (S' := Sum.rec S₁ noSymmetry) w.isOrientingForm
    (Sum.rec (fun i => hw.isFormNear_incoming h0 (.inl i)) fun k => k.elim)
    (Sum.rec (fun i => hw.isFormNear_outgoing h0 (.inl i)) fun k => k.elim)
  obtain ⟨wR, hwR⟩ := hRp.exists_orientingForm (S := Sum.rec S₂ noSymmetry)
    (S' := Sum.rec S₂ noSymmetry) w.isOrientingForm
    (Sum.rec (fun i => hw.isFormNear_incoming h0 (.inr i)) fun k => k.elim)
    (Sum.rec (fun i => hw.isFormNear_outgoing h0 (.inr i)) fun k => k.elim)
  -- the numbers on the parts
  have hL := h.of_isPart Sum.inl_injective hLp hwL
  have hR := h.of_isPart Sum.inr_injective hRp hwR
  obtain ⟨n, h1, -, hn, hnL⟩ := hL.exists_isOrbitCount h₁ (hc.1.comp Sum.inl_injective)
  obtain ⟨n', h2, hn', hd, hnR⟩ := hR.exists_isOrbitCount h₂ (hc.1.comp Sum.inr_injective)
  have : Nonempty L.Space := by
    obtain ⟨y⟩ : Nonempty (N₁ i₁).Space := inferInstance
    exact ⟨L.incoming (.inl i₁) (0, y)⟩
  have : Nonempty R.Space := by
    obtain ⟨y⟩ : Nonempty (N₂ i₂).Space := inferInstance
    exact ⟨R.incoming (.inl i₂) (0, y)⟩
  have hq := LongNeck.isFormDegree_order (η := Empty) (κ := ι₁ ⊕ ι₁) (κ' := ι₂ ⊕ ι₂)
    (ε := endSign ι₁ ι₁) (ε' := endSign ι₂ ι₂)
    (r₁ := Sum.elim isEmptyElim (Sum.elim (fun i => r (.inl i)) fun i => r (.inl i)))
    (r₂ := Sum.elim isEmptyElim (Sum.elim (fun i => r (.inr i)) fun i => r (.inr i)))
    (r := Sum.elim (Sum.elim (fun i => r (.inl i)) fun i => r (.inl i))
      (Sum.elim (fun i => r (.inr i)) fun i => r (.inr i)))
    (fun k => k.elim) (fun _ _ => .rfl) (fun _ _ => .rfl)
    (Sum.rec (fun _ => .inr rfl) fun _ => .inl rfl) (Sum.rec (fun _ => .inr rfl) fun _ => .inl rfl)
    (fun i k _ => by rcases i with i | i <;> rcases k with k | k <;> exact hr i k)
    (fun _ _ k => k.elim) fun _ _ k => k.elim
  have h3 : X.IsOrbitCount r r wX fun s t => n (fun i => s (.inl i)) (fun i => t (.inl i)) *
      n' (fun k => s (.inr k)) fun k => t (.inr k) := by
    refine (congrArg (X.IsOrbitCount r r wX) (funext₂ fun s t => ?_)).mp (hX.isOrbitCount
      (hwL.isPullback hwX w.isOrientingForm hX.agreesAlong_left.isPositive hXp.isPositive
        fun x hx => ⟨hx.1, hXp.source_eq.ge trivial, b.right_inv hx.2⟩)
      (hwR.isPullback hwX w.isOrientingForm hX.agreesAlong_right.isPositive hXp.isPositive
        fun x hx => ⟨hx.1, hXp.source_eq.ge trivial, b.right_inv hx.2⟩)
      (fun _ _ k => k.elim) (fun _ _ => ⟨1, one_mem _, fun k => k.elim⟩) hc.1 hc.1 hq hnL hnR)
    refine (Fintype.sum_unique _).trans ?_
    by_cases h6 : n (fun i => s (.inl i)) (fun i => t (.inl i)) = 0
    · exact (mul_eq_zero_of_right _ (mul_eq_zero_of_left h6 _)).trans
        (mul_eq_zero_of_left h6 _).symm
    · rw [Fintype.sum_sum_type (f := Sum.elim (fun i => (S₁ i).degree (s (.inl i))) _)]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Sum.elim_inl, Sum.elim_inr, hn _ _ h6,
        CharTwo.add_self_eq_zero, zero_mul, add_zero, ZMod.val_zero, pow_zero, one_mul]
  have h4 := h0.sub_mem_range_boundary hXp w.isOrientingForm hw hwX hc h3
  have h5 := OrbitEntries.mul_sub_mem_range_boundary hr h1 h2 hn' hd
  exact (congrArg (· ∈ (OrbitEntries.boundary r r).range) (sub_sub_sub_cancel_left _ _ _)).mp
    (sub_mem h5 h4)

private theorem inducesUnit (n : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    Fintype.card ι = n + 1 → InducesUnit ι := by
  induction n with
  | zero =>
    intro ι _ _ hι
    obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hι
    exact inducesUnit_unit.of_equiv (Equiv.ofUnique Unit ι)
  | succ n ih =>
    intro ι _ _ hι N S Y w a r c h hc
    have : Nonempty ι := Fintype.card_pos_iff.1 (hι ▸ Nat.succ_pos _)
    -- the last cylinder
    obtain ⟨i, hi⟩ := Finite.exists_max r
    have : Unique {j // ¬j ≠ i} := ⟨⟨⟨i, fun h => h rfl⟩⟩, fun j => Subtype.ext (not_not.1 j.2)⟩
    have h1 : Fintype.card {j // j ≠ i} = n + 1 := by
      rw [Fintype.card_subtype_compl, hι, Fintype.card_subtype_eq, Nat.add_sub_cancel]
    have : Nonempty {j // j ≠ i} := Fintype.card_pos_iff.1 (h1 ▸ Nat.succ_pos _)
    let e := Equiv.sumCompl (· ≠ i)
    refine sub_mem_of_reindex e (fun hc' => AreTubes.sub_mem_of_sum (ih _ h1)
      (inducesUnit_unit.of_equiv (Equiv.ofUnique Unit _)) (fun j k => ?_) (h.reindex e) hc') hc
    have h2 : k.1 = i := not_not.1 k.2
    exact (hi j).lt_of_ne (hc.1.ne j.2) |>.trans_eq (congrArg r h2.symm)

/-- The bordism consists of the cylinders over the slices `N`, by the maps `j`. -/
structure AreCylinders {𝒮 : Type*} [SliceType 𝒮] {ι : Type} {N : ι → 𝒮} (X : Bordism N N)
    (j : ∀ i, OpenPartialHomeomorph (ℝ × (SliceType.datum (N i)).Slice) X.Space) : Prop where
  source_eq (i : ι) : (j i).source = univ
  disjoint : Pairwise (onFun Disjoint fun i => (j i).target)
  iUnion_eq : ⋃ i, (j i).target = univ
  agreesAlong (i : ι) :
    (SliceType.datum (N i)).bundle.cylinder.AgreesAlong X.bundle.toMetricBundle (j i)
  exists_incoming (i : ι) : ∃ r, ∀ p : ℝ × (SliceType.datum (N i)).Slice, p.1 < -r →
    X.incoming i p = j i p
  exists_outgoing (i : ι) : ∃ r, ∀ p : ℝ × (SliceType.datum (N i)).Slice, r < p.1 →
    X.outgoing i p = j i p

variable {ι : Type} {N : ι → FloerSlice} {X : Bordism N N} {S : ∀ i, (N i).Symmetry} {j}

/-- The time can be changed such that the cylinders are products with standard ends. -/
private theorem AreCylinders.exists_areTubes (h : X.AreCylinders j) {a : X.OrientingForm S S}
    (ha : ∀ i p, (S i).IsFormAt X.frame (j i) a.toFun p) : ∃ b, AreTubes X a b := by
  obtain ⟨τ, hτs, hτt, hm, hτ, hτ', h1, h2⟩ := InstantonKnot.exists_timeChange
  have h0 (t) (ht : t ∈ τ.source) : 0 < deriv τ t :=
    InstantonKnot.deriv_pos_of_strictMonoOn (hm.strictMonoOn _) hτ.contDiffOn hτ'.contDiffOn ht
  have h3 (i) := ((MetricBundle.AgreesAlong.refl (N i).datum.bundle.toMetricBundle).prod
    hτ.contDiffOn hτ'.contDiffOn h0).trans (h.agreesAlong i)
  refine ⟨fun i => (τ.prod (.refl _)).trans (j i), fun i => ⟨fun _ => .refl ℝ ℍ[ℝ], ?_,
    (h3 i).isPositive, fun _ _ _ => rfl, (h3 i).isCovered, fun _ => ?_, fun _ => ?_⟩, ?_, ?_,
      fun i p => ?_⟩
  · exact eq_univ_of_forall fun p => ⟨⟨hτs.ge trivial, trivial⟩, (h.source_eq i).ge trivial⟩
  · obtain ⟨r, hr⟩ := h.exists_incoming i
    refine ⟨max r 1, fun p hp => ⟨?_, rfl⟩⟩
    have hp' := max_lt_iff.1 (lt_neg.1 hp)
    have h4 : τ (p.1 + -1) = p.1 := by
      rw [h1 _ (by linarith), neg_add_cancel_right]
    exact (congrArg (fun t => j i (t, p.2)) h4).trans (hr p (lt_neg.1 hp'.1)).symm
  · obtain ⟨r, hr⟩ := h.exists_outgoing i
    refine ⟨max r 1, fun p hp => ⟨?_, rfl⟩⟩
    have hp' := max_lt_iff.1 hp
    have h4 : τ (p.1 + 1) = p.1 := by
      rw [h2 _ (by linarith), add_sub_cancel_right]
    exact (congrArg (fun t => j i (t, p.2)) h4).trans (hr p hp'.1).symm
  · exact fun i k hik => (h.disjoint hik).mono inter_subset_left inter_subset_left
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h.iUnion_eq.ge (mem_univ x))
    exact mem_iUnion.2 ⟨i, hi, hτt.ge trivial, trivial⟩
  · have h5 : (S i).IsFormNear X.frame (j i) a.toFun (τ p.1, p.2) := fun j' hp hj' _ =>
      let ⟨b, hb, h⟩ := ha i (τ p.1, p.2)
      ⟨b, hb.congr hp hj', h⟩
    exact h5.comp_time a.isOrientingForm hτ.contDiffOn hτ'.contDiffOn h0 (hτs.ge trivial) _
      ⟨⟨hτs.ge trivial, trivial⟩, (h.source_eq i).ge trivial⟩ .rfl (h3 i).isPositive

/-- **The numbers of solutions on cylinders** modulo automorphisms are the unit matrix, up to a
boundary, if the two-form does not depend on the time. -/
theorem AreCylinders.sub_mem_range_boundary [Fintype ι] [DecidableEq ι] [Nonempty ι] {r : ι → ℕ}
    (h : X.AreCylinders j) {a : X.OrientingForm S S}
    (ha : ∀ i p, (S i).IsFormAt X.frame (j i) a.toFun p) {c : OrbitEntries S S}
    (hc : X.IsOrbitCount r r a c) :
    (c - fun s t => if s = t then 1 else 0) ∈ (OrbitEntries.boundary r r).range := by
  obtain ⟨b, hb⟩ := h.exists_areTubes ha
  exact inducesUnit _ ι (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm hb hc

end Bordism

end FurtherProofs.Orbifold
