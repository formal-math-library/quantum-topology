/-
Seifert invariants as the indices of a section off finitely many fibres.
-/
import Canon.Lemmas.Manifold3.SeifertInvariants.Neg
import Canon.Lemmas.Manifold3.SeifertIsotopy.Turn

/-!
# Seifert invariants and sections

A section of the fibres of a closed oriented Seifert fibred 3-manifold off finitely many points of
the base has an index at each of these points.  The negatives of the indices at the exceptional
fibres, and the sum `b` of those at the regular fibres, are Seifert invariants, and all Seifert
invariants arise in this way.  Two sections differ by turns round the exceptional fibres, so that
the invariants of one fibration are the tuples with the same `β` modulo `α` and the same rational
number `b + ∑ β / α`.

## Main results

* `Manifold3.SeifertFibration.hasInvariants_of_isSectionOn`: the invariants of a section.
* `Manifold3.SeifertFibration.HasInvariants.exists_isSectionOn`: the section of given invariants.
* `Manifold3.SeifertFibration.HasInvariants.iff`: all invariants of one fibration.
* `Manifold3.SeifertFibration.HasInvariants.exists_mem_pairs`: the pair of an exceptional fibre.
* `Manifold3.SeifertFibration.HasInvariants.neg_sub`: the reversed orientation.
-/

open Set Filter Topology Metric
open scoped Manifold

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M} {r : ℕ}
  {V : Fin (r + 1) → S.FibredTube} {F F' : Set (Quotient S.fibres)} {s s' : Quotient S.fibres → M}

/-- Near the centre of a positive tube a section that is the model curve of degrees `(a, c)` has
index `c`. -/
theorem IsTubeChart.hasIndex_of_model {p a c : ℤ} {q : ℕ} {φ : ℂ × Circle → M}
    {j : ℂ → Quotient S.fibres} (h : S.IsTubeChart p q φ j) (hpos : IsPositiveAt o φ (0, 1))
    (hac : a * q - c * p = 1)
    (hs : ∀ᶠ v in 𝓝[≠] (0 : ℂ), s (j v) = φ (tubeSectionPoint q a c v)) :
    S.HasIndex o s (j 0) c := by
  obtain ⟨δ, hδ, hδs⟩ := nhds_basis_closedBall.mem_iff.1 (mem_nhdsWithin_iff_eventually.1 hs)
  have hd : ContinuousOn (fun v : ℂ => Jordan.dir v) (sphere 0 δ) :=
    Jordan.continuousOn_dir.mono fun v hv => ne_of_mem_sphere hv hδ.ne'
  refine ⟨p, q, φ, j, δ, tubeSectionPoint q a c, h, hpos, rfl, hδ,
    continuousOn_tubeSectionPoint.mono fun v hv => hv.2, fun v hv =>
      ⟨tubeProj_tubeSectionPoint h.isTube.ne_zero hac hv.2, (hδs hv.1 hv.2).symm⟩, ?_⟩
  have := Circle.winding_mul_zpow (g := fun _ => (1 : Circle)) hδ.le continuousOn_const hd c
  simp only [one_mul] at this
  show Circle.winding (fun v => Jordan.dir v ^ c) 0 δ = _
  rw [this, Circle.winding_eq_zero hδ.le continuousOn_const,
    show (fun v : ℂ => Jordan.dir v) = fun v => Jordan.dir (v - 0) by simp,
    Circle.winding_dir_sub_of_mem_ball (mem_ball_self hδ)]
  ring

/-- The index of a section at the centre of a positive tube of type `(p, α)` solves
`a α - d p = 1`. -/
theorem FibredTube.exists_det_sectionIndex [T2Space M] (W : S.FibredTube) (hW : W.IsPositive o)
    (hs : S.IsSectionOn univ F s) :
    ∃ a : ℤ, a * W.α - S.sectionIndex o s (S.fibreMk W.centre) * W.p = 1 := by
  obtain ⟨j, hj, hj0⟩ := W.exists_isTubeChart
  obtain ⟨d, hd⟩ := exists_hasIndex o hs (j 0)
  rw [← hj0, hd.sectionIndex_eq]
  exact hj.exists_det_index (W.isPositiveAt_openTube_iff.2 hW) hs hd

/-- **Sections with given indices.** Integers `c i` for which the type `(p, α)` of the `i`-th
exceptional fibre has a solution of `a α - c p = 1` are the indices at the exceptional fibres of a
section whose only other singular point is the centre of the regular tube. -/
theorem IsTubeSystem.exists_isSectionOn_hasIndex [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hV : S.IsTubeSystem V) (hpos : ∀ i, (V i).IsPositive o) {c : Fin r → ℤ}
    (hc : ∀ i, ∃ a : ℤ, a * (V i.succ).α - c i * (V i.succ).p = 1) :
    ∃ s, S.IsSectionOn univ (range fun i => S.fibreMk (V i).centre) s ∧
      ∀ i, S.HasIndex o s (S.fibreMk (V i.succ).centre) (c i) := by
  have := S.t2Space_fibreSpace
  have hM : TopManifold.boundary 3 M = ∅ := TopManifold.boundary_eq_empty_of_chartedSpace
  obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace hM
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  choose j hj hj0 using fun i : Fin r => (V i.succ).exists_isTubeChart
  choose a hac using hc
  have hcen := hV.injective_centre
  obtain ⟨F, s, hs, hF, hmodel⟩ := S.exists_isSectionOn_univ hM
    (fun E hE => by
      rw [compl_eq_univ_sdiff]
      exact SurfaceHomogeneous.isPreconnected_diff_finite isOpen_univ isPreconnected_univ hE)
    (fun i => (hj i).isTube) (fun i => (hj i).isOpenEmbedding) (fun i => (hj i).fibreMk_eq)
    (fun i i' h => Fin.succ_injective _ (hcen (by simpa only [hj0] using h))) hac
    (fun b hb => by
      rw [hV.mem_regularPart_iff] at hb
      push Not at hb
      obtain ⟨i, hi⟩ := hb
      exact ⟨i, (hj0 i).trans hi.symm⟩)
    (x₀ := S.fibreMk (V 0).centre) fun i => by
      rw [hj0]
      exact fun h => Fin.succ_ne_zero i (hcen h)
  have hsub : F ⊆ range fun i => S.fibreMk (V i).centre := hF.trans (by
    rintro b (⟨i, rfl⟩ | rfl)
    exacts [⟨i.succ, (hj0 i).symm⟩, ⟨0, rfl⟩])
  refine ⟨s, ⟨finite_range _, hs.continuousOn.mono (sdiff_subset_sdiff_right hsub), fun b hb =>
    hs.fibreMk_eq b ⟨hb.1, fun h => hb.2 (hsub h)⟩⟩, fun i => hj0 i ▸ (hj i).hasIndex_of_model
      ((V i.succ).isPositiveAt_openTube_iff.2 (hpos _)) (hac i) (hmodel i)⟩

/-- **Invariants from any section.** For a section off finitely many points the negatives of the
indices at the exceptional fibres, with `b` the sum of those at the regular ones, are Seifert
invariants. -/
theorem IsTubeSystem.hasInvariants_of_isSectionOn [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hV : S.IsTubeSystem V) (hpos : ∀ i, (V i).IsPositive o) (hs : S.IsSectionOn univ F s)
    {ε : Bool} {g : ℕ} (hB : if ε then Surface.IsOfType (Quotient S.fibres) g 0 0
      else Surface.IsNonorientableOfGenus (Quotient S.fibres) g) :
    S.HasInvariants o ⟨-∑ᶠ b ∈ S.regularPart, S.sectionIndex o s b, ε, g,
      Finset.univ.val.map fun i : Fin r =>
        ((V i.succ).α, -S.sectionIndex o s (S.fibreMk (V i.succ).centre))⟩ := by
  have hidx : ∀ i : Fin r, S.HasIndex o s (S.fibreMk (V i.succ).centre)
      (S.sectionIndex o s (S.fibreMk (V i.succ).centre)) := fun i => by
    obtain ⟨d, hd⟩ := exists_hasIndex o hs (S.fibreMk (V i.succ).centre)
    rwa [hd.sectionIndex_eq]
  obtain ⟨s₁, hs₁, hidx₁⟩ := hV.exists_isSectionOn_hasIndex hpos
    (c := fun i => S.sectionIndex o s (S.fibreMk (V i.succ).centre)) fun i =>
      (V i.succ).exists_det_sectionIndex (hpos _) hs
  obtain ⟨σ, β, hσ, hβ, hβs⟩ := exists_isSectionOff_of_isSectionOn hV.1 hpos hs₁ subset_rfl
  refine ⟨hB, r, V, σ, β, hV, hpos, hσ, hβ, ?_, ?_⟩
  · rw [neg_eq_iff_eq_neg, ← hV.finsum_sectionIndex hs₁ (hβs 0)]
    refine finsum_sectionIndex_eq hs hs₁ fun b hb => ?_
    rw [hV.mem_regularPart_iff] at hb
    push Not at hb
    obtain ⟨i, rfl⟩ := hb
    rw [(hidx₁ i).sectionIndex_eq]
  · simp only [fun i : Fin r => ((hβs i.succ).unique (hidx₁ i)).symm, neg_neg]

/-- **Invariants from a section and the exceptional fibres.** With `E` the set of the exceptional
fibres and `m` their multiplicities, the negatives of the indices of a section off finitely many
points are Seifert invariants. -/
theorem hasInvariants_of_isSectionOn [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {E : Finset (Quotient S.fibres)} (hE : ∀ b, b ∈ S.regularPart ↔ b ∉ E)
    {m : Quotient S.fibres → ℕ} (hm : ∀ b ∈ E, ∃ (p : ℤ) (φ : ℂ × Circle → M)
      (j : ℂ → Quotient S.fibres), S.IsTubeChart p (m b) φ j ∧ j 0 = b)
    (hs : S.IsSectionOn univ F s) {ε : Bool} {g : ℕ}
    (hB : if ε then Surface.IsOfType (Quotient S.fibres) g 0 0
      else Surface.IsNonorientableOfGenus (Quotient S.fibres) g) :
    S.HasInvariants o ⟨-∑ᶠ b ∈ S.regularPart, S.sectionIndex o s b, ε, g,
      E.val.map fun b => (m b, -S.sectionIndex o s b)⟩ := by
  obtain ⟨r, V, hV, hpos⟩ := S.exists_tubeSystem o
  let c : Fin r ↪ Quotient S.fibres :=
    ⟨fun i => S.fibreMk (V i.succ).centre, hV.injective_centre.comp (Fin.succ_injective r)⟩
  have hc : Finset.univ.map c = E := by
    ext b
    rw [← not_iff_not, ← hE, hV.mem_regularPart_iff]
    simp [c, eq_comm]
  convert hV.hasInvariants_of_isSectionOn hpos hs hB using 3
  rw [← hc, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => Prod.ext ?_ rfl
  obtain ⟨p, φ, j, hj, hj0⟩ := hm (c i) (hc ▸ Finset.mem_map_of_mem c (Finset.mem_univ i))
  obtain ⟨k, hk, hk0⟩ := (V i.succ).exists_isTubeChart
  exact hj.multiplicity_eq hk (hj0.trans hk0.symm)

/-- **Turning a section several times.** A section is turned `m.count i` times around the `i`-th
exceptional fibre: the index there goes up by that many times the multiplicity, and the sum of the
indices at the regular fibres down by the number of turns. -/
theorem IsTubeSystem.exists_turns [T2Space M] (hV : S.IsTubeSystem V)
    (hs : S.IsSectionOn univ F s) (m : Multiset (Fin r)) :
    ∃ F' s', S.IsSectionOn univ F' s' ∧
      (∀ i : Fin r, S.sectionIndex o s' (S.fibreMk (V i.succ).centre) =
        S.sectionIndex o s (S.fibreMk (V i.succ).centre) + m.count i * (V i.succ).α) ∧
      ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s' b =
        (∑ᶠ b ∈ S.regularPart, S.sectionIndex o s b) - m.card := by
  have hexc : ∀ i : Fin r, S.fibreMk (V i.succ).centre ∉ S.regularPart := fun i hi =>
    hV.mem_regularPart_iff.1 hi i rfl
  induction m using Multiset.induction with
  | empty => exact ⟨F, s, hs, by simp, by simp⟩
  | cons i m ih =>
    obtain ⟨F₁, s₁, hs₁, h1, h2⟩ := ih
    obtain ⟨p, q, φ, j, hφ, hpos, hj0⟩ := S.exists_positive_chart o (S.fibreMk (V i.succ).centre)
    obtain ⟨k, hk, hk0⟩ := (V i.succ).exists_isTubeChart
    obtain rfl : q = (V i.succ).α := hφ.multiplicity_eq hk (hj0.trans hk0.symm)
    obtain ⟨d, hd⟩ := exists_hasIndex o hs₁ (j 0)
    obtain ⟨F₂, s₂, hs₂, h3, h4, h5⟩ := hφ.exists_turn hpos (hj0 ▸ hexc i) hs₁ hd
    refine ⟨F₂, s₂, hs₂, fun i' => ?_, by rw [h5, h2, Multiset.card_cons]; push_cast; ring⟩
    rcases eq_or_ne i' i with rfl | hne
    · rw [← hj0, h3.sectionIndex_eq, ← hd.sectionIndex_eq, hj0, h1, Multiset.count_cons_self]
      push_cast
      ring
    · rw [h4 _ (hexc i') (hj0.symm ▸ fun h => hne (Fin.succ_injective _ (hV.injective_centre h))),
        h1, Multiset.count_cons_of_ne hne]

/-- **Two sections of one fibration.** The indices of two sections at an exceptional fibre differ
by a multiple `k i` of its multiplicity, and the sums of the indices at the regular fibres by the
negative of the sum of the `k i`. -/
theorem IsTubeSystem.exists_sectionIndex_eq_add [T2Space M] [CompactSpace M]
    (hV : S.IsTubeSystem V) (hpos : ∀ i, (V i).IsPositive o) (hs : S.IsSectionOn univ F s)
    (hs' : S.IsSectionOn univ F' s') :
    ∃ k : Fin r → ℤ, (∀ i : Fin r, S.sectionIndex o s' (S.fibreMk (V i.succ).centre) =
        S.sectionIndex o s (S.fibreMk (V i.succ).centre) + k i * (V i.succ).α) ∧
      ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s' b =
        (∑ᶠ b ∈ S.regularPart, S.sectionIndex o s b) - ∑ i, k i := by
  have hk : ∀ i : Fin r, ∃ k : ℤ, S.sectionIndex o s' (S.fibreMk (V i.succ).centre) =
      S.sectionIndex o s (S.fibreMk (V i.succ).centre) + k * (V i.succ).α := fun i => by
    obtain ⟨a, ha⟩ := (V i.succ).exists_det_sectionIndex (hpos _) hs
    obtain ⟨a', ha'⟩ := (V i.succ).exists_det_sectionIndex (hpos _) hs'
    obtain ⟨k, hk⟩ : ((V i.succ).α : ℤ) ∣ S.sectionIndex o s' (S.fibreMk (V i.succ).centre) -
        S.sectionIndex o s (S.fibreMk (V i.succ).centre) :=
      (V i.succ).isCoprime.symm.dvd_of_dvd_mul_right ⟨a' - a, by linear_combination ha - ha'⟩
    exact ⟨k, by linear_combination hk⟩
  choose k hk using hk
  obtain ⟨F₁, s₁, hs₁, h1, h2⟩ := hV.exists_turns (o := o) hs
    (∑ i, Multiset.replicate (k i).toNat i)
  obtain ⟨F₂, s₂, hs₂, h3, h4⟩ := hV.exists_turns (o := o) hs'
    (∑ i, Multiset.replicate (-k i).toNat i)
  have hcount : ∀ (n : Fin r → ℕ) (i : Fin r),
      (∑ i, Multiset.replicate (n i) i).count i = n i := fun n i => by
    simp [Multiset.count_sum', Multiset.count_replicate]
  have hcard : ∀ n : Fin r → ℕ, (∑ i, Multiset.replicate (n i) i).card = ∑ i, n i := fun n => by
    simp [Multiset.card_sum]
  refine ⟨k, hk, ?_⟩
  have hsum : ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s₁ b =
      ∑ᶠ b ∈ S.regularPart, S.sectionIndex o s₂ b := finsum_sectionIndex_eq hs₁ hs₂ fun b hb => by
    rw [hV.mem_regularPart_iff] at hb
    push Not at hb
    obtain ⟨i, rfl⟩ := hb
    rw [h1, h3, hk, hcount, hcount]
    linear_combination (V i.succ).α * Int.toNat_sub_toNat_neg (k i)
  rw [h2, h4, hcard, hcard] at hsum
  have := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => Int.toNat_sub_toNat_neg (k i)
  rw [Finset.sum_sub_distrib] at this
  push_cast at hsum
  linarith

/-- **The section of a tuple of invariants.** Seifert invariants are the negatives of the indices of
a section off finitely many points, `b` being their sum over the regular fibres, whatever tubes are
chosen. -/
theorem HasInvariants.exists_isSectionOn [T2Space M] [CompactSpace M] {I : SeifertSymbol}
    (h : S.HasInvariants o I) (hV : S.IsTubeSystem V) :
    ∃ F s, S.IsSectionOn univ F s ∧ I.b = -∑ᶠ b ∈ S.regularPart, S.sectionIndex o s b ∧
      I.pairs = Finset.univ.val.map fun i : Fin r =>
        ((V i.succ).α, -S.sectionIndex o s (S.fibreMk (V i.succ).centre)) := by
  obtain ⟨-, r', V', σ, β, hV', hpos, hσ, hβ, hb, hpairs⟩ := h
  obtain ⟨s, hs, hidx⟩ := exists_isSectionOn_of_isSectionOff hV'.1 hpos hσ hβ
  refine ⟨_, s, hs, by rw [hV'.finsum_sectionIndex hs (hidx 0), neg_neg, hb], hpairs.trans ?_⟩
  have hsame : ∀ i : Fin r', ∃ i' : Fin r,
      S.fibreMk (V i'.succ).centre = S.fibreMk (V' i.succ).centre := fun i => by
    by_contra hne
    push Not at hne
    exact hV'.mem_regularPart_iff.1 (hV.mem_regularPart_iff.2 fun i' h => hne i' h.symm) i rfl
  choose π hπ using hsame
  have hπbij : Function.Bijective π := by
    refine ⟨fun i i' h => Fin.succ_injective _ (hV'.injective_centre ?_), fun i' => ?_⟩
    · simp only [← hπ, h]
    · by_contra hne
      push Not at hne
      refine hV.mem_regularPart_iff.1 (hV'.mem_regularPart_iff.2 fun i h => hne i ?_) i' rfl
      exact Fin.succ_injective _ (hV.injective_centre ((hπ i).trans h.symm))
  rw [← Multiset.map_univ_val_equiv (Equiv.ofBijective π hπbij), Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  obtain ⟨j, hj, hj0⟩ := (V' i.succ).exists_isTubeChart
  obtain ⟨j', hj', hj0'⟩ := (V (π i).succ).exists_isTubeChart
  refine Prod.ext (hj.multiplicity_eq hj' (by rw [hj0, hj0', hπ])) ?_
  show β i.succ = -S.sectionIndex o s (S.fibreMk (V (π i).succ).centre)
  rw [hπ, (hidx i.succ).sectionIndex_eq, neg_neg]

/-- A multiset whose image is a family indexed by `Fin r` is itself such a family. -/
theorem exists_eq_map_univ {α β : Type*} {f : α → β} {m : Multiset α} {F : Fin r → β}
    (h : m.map f = Finset.univ.val.map F) :
    ∃ x : Fin r → α, m = Finset.univ.val.map x ∧ ∀ i, f (x i) = F i := by
  induction m using Quotient.inductionOn with
  | h l =>
    have h' : (List.ofFn F).Perm (l.map f) := by
      simpa [Fin.univ_val_map, Multiset.coe_eq_coe] using h.symm
    obtain ⟨l', h1, h2⟩ := (congrFun₂ (List.eq_map_comp_perm f) _ _).mpr h'
    obtain rfl : l'.length = r := by simpa using (congrArg List.length h1).symm
    refine ⟨l'.get, ?_, fun i => ?_⟩
    · rw [Fin.univ_val_map, List.ofFn_get]
      exact Quot.sound h2.symm
    · have := congrArg (fun l => l[(i : ℕ)]?) h1
      simpa using this.symm

/-- **The invariants of one fibration.** If `I` is a Seifert invariant of a fibration, so are
exactly the tuples with the same base, the same pairs `(α, β)` with `β` taken modulo `α`, and the
same rational number `b + ∑ β / α`. -/
theorem HasInvariants.iff [T2Space M] [CompactSpace M] [ConnectedSpace M] {I I' : SeifertSymbol}
    (h : S.HasInvariants o I) :
    S.HasInvariants o I' ↔ I'.orientableBase = I.orientableBase ∧ I'.genus = I.genus ∧
      I'.pairs.map (fun x => (x.1, x.2 % (x.1 : ℤ))) =
        I.pairs.map (fun x => (x.1, x.2 % (x.1 : ℤ))) ∧
      I'.b + (I'.pairs.map fun x => (x.2 / x.1 : ℚ)).sum =
        I.b + (I.pairs.map fun x => (x.2 / x.1 : ℚ)).sum := by
  obtain ⟨-, r, V, -, -, hV, hpos, -⟩ := id h
  obtain ⟨F, s, hs, hb, hp⟩ := h.exists_isSectionOn hV
  have hα : ∀ i : Fin r, ((V i.succ).α : ℚ) ≠ 0 := fun i => by exact_mod_cast (V i.succ).α_pos.ne'
  have hsum : ∀ c : Fin r → ℤ, ((Finset.univ.val.map fun i : Fin r => ((V i.succ).α, c i)).map
      fun x => (x.2 / x.1 : ℚ)).sum = ∑ i : Fin r, (c i : ℚ) / (V i.succ).α := fun c => by
    rw [Multiset.map_map]
    rfl
  constructor
  · intro h'
    obtain ⟨F', s', hs', hb', hp'⟩ := h'.exists_isSectionOn hV
    obtain ⟨k, hk, hk'⟩ := hV.exists_sectionIndex_eq_add hpos hs hs'
    obtain ⟨hε, hg⟩ := Surface.closedType_unique h'.1 h.1
    refine ⟨hε, hg, ?_, ?_⟩
    · rw [hp, hp', Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ => by
        simp only [Function.comp_apply, hk, neg_add, ← neg_mul, Int.add_mul_emod_self_right]
    · rw [hp, hp', hsum, hsum, hb, hb', hk']
      have : ∀ i : Fin r, ((-S.sectionIndex o s' (S.fibreMk (V i.succ).centre) : ℤ) : ℚ) /
          (V i.succ).α = (-S.sectionIndex o s (S.fibreMk (V i.succ).centre) : ℤ) / (V i.succ).α -
            k i := fun i => by
        rw [hk]
        push_cast
        field_simp [hα i]
        ring
      simp only [this, Finset.sum_sub_distrib]
      push_cast
      ring
  · rintro ⟨hε, hg, hmod, he⟩
    rw [hp, Multiset.map_map] at hmod
    obtain ⟨x, hx, hxi⟩ := exists_eq_map_univ hmod
    have h1 : ∀ i, (x i).1 = (V i.succ).α := fun i => congrArg Prod.fst (hxi i)
    have h2 : ∀ i : Fin r, ∃ k : ℤ, (x i).2 =
        -S.sectionIndex o s (S.fibreMk (V i.succ).centre) + k * (V i.succ).α := fun i => by
      have e := congrArg Prod.snd (hxi i)
      simp only [Function.comp_apply, h1] at e
      obtain ⟨k, hk⟩ := Int.ModEq.dvd e.symm
      exact ⟨k, by linear_combination hk⟩
    choose k hk using h2
    obtain ⟨s', hs', hidx⟩ := hV.exists_isSectionOn_hasIndex hpos (c := fun i => -(x i).2)
      fun i => by
        obtain ⟨a, ha⟩ := (V i.succ).exists_det_sectionIndex (hpos _) hs
        refine ⟨a - k i * (V i.succ).p, ?_⟩
        rw [hk]
        linear_combination ha
    obtain ⟨k', hk', hsum'⟩ := hV.exists_sectionIndex_eq_add hpos hs hs'
    have h3 : ∀ i, k' i = -k i := fun i => by
      have := hk' i
      rw [(hidx i).sectionIndex_eq, hk, neg_add, neg_neg, ← neg_mul] at this
      exact (mul_right_cancel₀ (by exact_mod_cast (V i.succ).α_pos.ne') (add_left_cancel this)).symm
    have hx' : x = fun i => ((V i.succ).α, (x i).2) := funext fun i => Prod.ext (h1 i) rfl
    have hinv := hV.hasInvariants_of_isSectionOn hpos hs' h.1
    convert hinv using 1
    refine SeifertSymbol.ext ?_ hε hg ?_
    · rw [hx, hx', hp, hsum, hsum, hb] at he
      have e : ∀ i : Fin r, ((x i).2 : ℚ) / (V i.succ).α =
          (-S.sectionIndex o s (S.fibreMk (V i.succ).centre) : ℤ) / (V i.succ).α + k i := by
        intro i
        rw [hk]
        push_cast
        field_simp [hα i]
      simp only [e, Finset.sum_add_distrib] at he
      rw [hsum', ← Int.cast_inj (α := ℚ)]
      simp only [h3, Finset.sum_neg_distrib]
      push_cast at he ⊢
      linarith
    · simp only [fun i => (hidx i).sectionIndex_eq, neg_neg]
      rw [hx]
      exact congrArg (fun x => Multiset.map x _) hx'

/-- **The exceptional fibres.** The pairs `(α, β)` of Seifert invariants are coprime, with
`α ≥ 2`. -/
theorem HasInvariants.two_le_and_isCoprime [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {I : SeifertSymbol} (h : S.HasInvariants o I) {x : ℕ × ℤ} (hx : x ∈ I.pairs) :
    2 ≤ x.1 ∧ IsCoprime (x.1 : ℤ) x.2 := by
  obtain ⟨r, V, hV, hpos⟩ := S.exists_tubeSystem o
  obtain ⟨F, s, hs, -, hp⟩ := h.exists_isSectionOn hV
  rw [hp, Multiset.mem_map] at hx
  obtain ⟨i, -, rfl⟩ := hx
  obtain ⟨a, ha⟩ := (V i.succ).exists_det_sectionIndex (hpos _) hs
  exact ⟨hV.2.2.1 i, a, (V i.succ).p, by linear_combination ha⟩

/-- **The local model of an exceptional fibre.** A positive tube of type `(p, α)`, `α ≥ 2`, gives a
pair `(α, β)` with `β p ≡ 1` modulo `α`. -/
theorem HasInvariants.exists_mem_pairs [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {I : SeifertSymbol} (h : S.HasInvariants o I) {W : S.FibredTube} (hW : W.IsPositive o)
    (hα : 2 ≤ W.α) : ∃ β, (W.α, β) ∈ I.pairs ∧ β * W.p ≡ 1 [ZMOD W.α] := by
  obtain ⟨r, V, hV, hpos⟩ := S.exists_tubeSystem o
  obtain ⟨F, s, hs, -, hp⟩ := h.exists_isSectionOn hV
  obtain ⟨j, hj, hj0⟩ := W.exists_isTubeChart
  obtain ⟨i, hi⟩ : ∃ i : Fin r, S.fibreMk W.centre = S.fibreMk (V i.succ).centre := by
    by_contra hne
    push Not at hne
    obtain ⟨ψ, k, hk, hk0, -⟩ := S.exists_isRegularDisc (hV.mem_regularPart_iff.2 hne)
      (univ_mem (f := 𝓝 _))
    have := hj.multiplicity_eq ⟨hk.isTube, hk.isOpenEmbedding, fun a => by
      simp [tubeProj, hk.fibreMk_eq]⟩ (hj0.trans hk0.symm)
    omega
  obtain ⟨k, hk, hk0⟩ := (V i.succ).exists_isTubeChart
  have hαi : W.α = (V i.succ).α := hj.multiplicity_eq hk (hj0.trans (hi.trans hk0.symm))
  obtain ⟨a, ha⟩ := W.exists_det_sectionIndex hW hs
  refine ⟨-S.sectionIndex o s (S.fibreMk W.centre), ?_, Int.modEq_iff_dvd.2
    ⟨a, by linear_combination -ha⟩⟩
  rw [hp, Multiset.mem_map]
  exact ⟨i, Finset.mem_univ_val i, by rw [hαi, hi]⟩

/-- **Reversing the orientation**, with the range `0 < β < α` kept: `b` becomes `-b - r` for `r`
exceptional fibres, and `β` becomes `α - β`. -/
theorem HasInvariants.neg_sub [T2Space M] [CompactSpace M] [ConnectedSpace M] {I : SeifertSymbol}
    (h : S.HasInvariants o I) : S.HasInvariants (-o)
      ⟨-I.b - I.pairs.card, I.orientableBase, I.genus, I.pairs.map fun x => (x.1, x.1 - x.2)⟩ := by
  refine h.neg.iff.2 ⟨rfl, rfl, ?_, ?_⟩
  · simp only [Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => by simp [sub_eq_add_neg]
  · have : ∀ x ∈ I.pairs, ((x.1 - x.2 : ℤ) : ℚ) / x.1 = 1 + ((-x.2 : ℤ) : ℚ) / x.1 := by
      intro x hx
      have hx0 : (x.1 : ℚ) ≠ 0 := by exact_mod_cast (by
        have := (h.two_le_and_isCoprime hx).1
        omega : x.1 ≠ 0)
      push_cast
      field_simp
      ring
    simp only [Multiset.map_map, Function.comp_def]
    rw [Multiset.map_congr rfl this, Multiset.sum_map_add, Multiset.map_const',
      Multiset.sum_replicate]
    push_cast
    simp
    ring

end Manifold3.SeifertFibration
