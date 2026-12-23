/-
A closed curve through two crossings of a drawn diagram that splits there.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.RegionAgree
import Canon.Lemmas.Diagram.Raw.Drawing.SameDarts
import Canon.Lemmas.FurtherNotions.TwistCurve.Crossing
import Canon.Lemmas.FurtherNotions.TwistCurve.Splitting
import Canon.Lemmas.FurtherNotions.TwistCurve.TouchingCurve

/-!
# A closed curve through two crossings

The arcs of a connected drawn diagram split in two classes at two crossings with two common regions.
Then a smooth simple closed curve passes between the two classes and meets the drawing at the two
crossings only.

## Main result

* `FurtherNotions.TwistCurve.exists_curve_of_sameCycle`
-/

open Set Filter Topology ComplexCurve Diagram Diagram.RawPD.ComplexDrawing
open FurtherProofs.HaydenSundberg
open scoped ContDiff

noncomputable section

namespace FurtherNotions.TwistCurve

/-- Two compact sets with a connected union have at most two common points.  Then one of them
contains a connected set with both points. -/
theorem exists_isPreconnected_of_union {F G : Set ℂ} (hF : IsCompact F) (hG : IsCompact G)
    (h : IsPreconnected (F ∪ G)) {p p' : ℂ} (hFG : F ∩ G ⊆ {p, p'}) (hpF : p ∈ F) (hpG : p ∈ G)
    (hpF' : p' ∈ F) (hpG' : p' ∈ G) :
    (∃ K ⊆ F, IsPreconnected K ∧ p ∈ K ∧ p' ∈ K) ∨ ∃ K ⊆ G, IsPreconnected K ∧ p ∈ K ∧ p' ∈ K := by
  have key : ∀ {F : Set ℂ}, IsCompact F → p ∈ F → p' ∈ F →
      (∃ K ⊆ F, IsPreconnected K ∧ p ∈ K ∧ p' ∈ K) ∨
        ∃ F₀ F₁, IsClosed F₀ ∧ IsClosed F₁ ∧ F₀ ∪ F₁ = F ∧ Disjoint F₀ F₁ ∧ p ∈ F₀ ∧ p' ∈ F₁ := by
    intro F hF hp hp'
    by_cases h1 : p' ∈ connectedComponentIn F p
    · exact .inl ⟨_, connectedComponentIn_subset _ _, isPreconnected_connectedComponentIn,
        mem_connectedComponentIn hp, h1⟩
    have := isCompact_iff_compactSpace.1 hF
    rw [connectedComponentIn_eq_image hp, connectedComponent_eq_iInter_isClopen] at h1
    have h2 : (⟨p', hp'⟩ : F) ∉
        ⋂ s : { s : Set F // IsClopen s ∧ (⟨p, hp⟩ : F) ∈ s }, (s : Set F) :=
      fun h2 => h1 ⟨_, h2, rfl⟩
    rw [mem_iInter] at h2
    push Not at h2
    obtain ⟨⟨s, hs, hps⟩, hps'⟩ := h2
    refine .inr ⟨(↑) '' s, (↑) '' sᶜ, hF.isClosed.isClosedMap_subtype_val _ hs.1,
      hF.isClosed.isClosedMap_subtype_val _ hs.compl.1, ?_, ?_, ⟨_, hps, rfl⟩, ⟨_, hps', rfl⟩⟩
    · rw [← image_union, union_compl_self, image_univ, Subtype.range_coe]
    · exact (disjoint_image_iff Subtype.val_injective).2 disjoint_compl_right
  refine (key hF hpF hpF').imp id fun ⟨F₀, F₁, h1, h2, h3, h4, h5, h6⟩ => ?_
  refine (key hG hpG hpG').resolve_right fun ⟨G₀, G₁, h1', h2', h3', h4', h5', h6'⟩ => ?_
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 h (F₀ ∪ G₀) (F₁ ∪ G₁) (h1.union h1')
    (h2.union h2') (by rw [← h3, ← h3', union_union_union_comm]) ⟨p, .inl hpF, .inl h5⟩
    ⟨p', .inl hpF', .inl h6⟩
  have hF := disjoint_left.1 h4
  have hG := disjoint_left.1 h4'
  rcases hz with hz | hz <;> rcases hz' with hz' | hz'
  · exact hF hz hz'
  · rcases hFG ⟨h3.subset (.inl hz), h3'.subset (.inr hz')⟩ with rfl | rfl
    exacts [hG h5' hz', hF hz h6]
  · rcases hFG ⟨h3.subset (.inr hz'), h3'.subset (.inl hz)⟩ with rfl | rfl
    exacts [hF h5 hz', hG hz h6']
  · exact hG hz hz'

variable {P : RawPD} {o : P.Orientation} {k : ℕ} {A : P.ComplexDrawing o k}

/-- **A path from one crossing to another through a common region**, with given directions at its
ends. -/
theorem exists_path {e e' : P.Dart} {q : ℂ}
    (h : A.IsRightOf (connectedComponentIn A.supportᶜ q) (P.rot e))
    (h' : A.IsRightOf (connectedComponentIn A.supportᶜ q) (P.rot e'))
    (hne : A.point e ≠ A.point e') {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') {L L' : ℂ →L[ℝ] ℝ} (hL : 0 < L (a * A.dir e + b * A.dir (P.rot e)))
    (hL' : 0 < L' (a' * A.dir e' + b' * A.dir (P.rot e'))) :
    ∃ K, IsCompact K ∧ IsPreconnected K ∧ A.point e ∈ K ∧ A.point e' ∈ K ∧
      K ∩ A.support ⊆ {A.point e, A.point e'} ∧
      (∀ᶠ z in 𝓝 (A.point e), z ∈ K → z ≠ A.point e → 0 < L (z - A.point e)) ∧
      ∀ᶠ z in 𝓝 (A.point e'), z ∈ K → z ≠ A.point e' → 0 < L' (z - A.point e') := by
  set C := connectedComponentIn A.supportᶜ q
  have hCs : C ⊆ A.supportᶜ := connectedComponentIn_subset _ _
  -- the two ends
  have key : ∀ {e : P.Dart}, A.IsRightOf C (P.rot e) → ∀ {a b : ℝ}, 0 < a → 0 < b →
      ∀ {L : ℂ →L[ℝ] ℝ}, 0 < L (a * A.dir e + b * A.dir (P.rot e)) →
      ∃ S : Set ℂ, IsCompact S ∧ IsPreconnected S ∧ A.point e ∈ S ∧
        (∀ z ∈ S, z ≠ A.point e → z ∈ C ∧ 0 < L (z - A.point e)) ∧ ∃ z ∈ S, z ≠ A.point e := by
    intro e h a b ha hb L hL
    obtain ⟨η, hη, h1⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (eventually_mem_sector h ha hb)
    set w := (a * A.dir e + b * A.dir (P.rot e) : ℂ)
    have hw : w ≠ 0 := fun h0 => by simp [h0] at hL
    have hmem : ∀ ε ∈ Icc 0 (η / 2), A.point e + ε * w ≠ A.point e → ε ∈ Ioo 0 η := fun ε hε hne =>
      ⟨hε.1.lt_of_ne fun h0 => hne (by simp [← h0]), hε.2.trans_lt (half_lt_self hη)⟩
    refine ⟨(fun ε : ℝ => A.point e + ε * w) '' Icc 0 (η / 2), isCompact_Icc.image (by fun_prop),
      isPreconnected_Icc.image _ (by fun_prop), ⟨0, ⟨le_rfl, (half_pos hη).le⟩, by simp⟩, ?_,
      _, ⟨η / 2, ⟨(half_pos hη).le, le_rfl⟩, rfl⟩, ?_⟩
    · rintro _ ⟨ε, hε, rfl⟩ hne
      refine ⟨h1 (hmem ε hε hne), ?_⟩
      rw [add_sub_cancel_left, ← Complex.real_smul, map_smul]
      exact mul_pos (hmem ε hε hne).1 hL
    · have h2 : ((η / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (half_pos hη).ne'
      simpa using ⟨by simpa using h2, hw⟩
  obtain ⟨S, hS, hSc, hp, hSC, z, hz, hzp⟩ := key h ha hb hL
  obtain ⟨S', hS', hSc', hp', hSC', z', hz', hzp'⟩ := key h' ha' hb' hL'
  have hC : IsConnected C := ⟨⟨z, (hSC z hz hzp).1⟩, isPreconnected_connectedComponentIn⟩
  have hCo : IsOpen C := (isCompact_support A).isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨g, hg⟩ := (hCo.isConnected_iff_isPathConnected.1 hC).joinedIn z (hSC z hz hzp).1 z'
    (hSC' z' hz' hzp').1
  have hgC : range g ⊆ C := range_subset_iff.2 hg
  have hgc : IsCompact (range g) := isCompact_range g.continuous
  have hsub : ∀ y ∈ S ∪ range g ∪ S', y ∈ A.support → y = A.point e ∨ y = A.point e' := by
    rintro y ((hy | hy) | hy) hys
    · exact .inl (by_contra fun h0 => hCs (hSC y hy h0).1 hys)
    · exact absurd hys (hCs (hgC hy))
    · exact .inr (by_contra fun h0 => hCs (hSC' y hy h0).1 hys)
  refine ⟨S ∪ range g ∪ S', (hS.union hgc).union hS', ?_, .inl (.inl hp), .inr hp',
    fun y hy => hsub y hy.1 hy.2, ?_, ?_⟩
  · exact .union z' (.inr ⟨1, g.target⟩) hz'
      (.union z hz ⟨0, g.source⟩ hSc (isPreconnected_range g.continuous)) hSc'
  · have h1 : A.point e ∉ range g ∪ S' := by
      rintro (h0 | h0)
      · exact hCs (hgC h0) (A.point_mem_support e)
      · exact hCs (hSC' _ h0 hne).1 (A.point_mem_support e)
    filter_upwards [(hgc.union hS').isClosed.isOpen_compl.mem_nhds h1] with y hy hyK hye
    rw [union_assoc] at hyK
    exact (hSC y (hyK.resolve_right hy) hye).2
  · have h1 : A.point e' ∉ S ∪ range g := by
      rintro (h0 | h0)
      · exact hCs (hSC _ h0 hne.symm).1 (A.point_mem_support e')
      · exact hCs (hgC h0) (A.point_mem_support e')
    filter_upwards [(hS.union hgc).isClosed.isOpen_compl.mem_nhds h1] with y hy hyK hye
    exact (hSC' y (hyK.resolve_left hy) hye).2

/-- One region is on the right of two darts of a face. -/
theorem exists_region_of_sameCycle {d d' : P.Dart} (h : (P.rotPerm * P.edgePerm).SameCycle d d') :
    ∃ q, A.IsRightOf (connectedComponentIn A.supportᶜ q) d ∧
      A.IsRightOf (connectedComponentIn A.supportᶜ q) d' := by
  obtain ⟨C, hC, hCs, h1, h2⟩ := A.exists_isRightOf_of_sameCycle h
  obtain ⟨θ, hθ, w, hw⟩ := exists_cross_neg (A := A) d
  obtain ⟨ε, h3⟩ := (h1 _ hθ _ hw).exists
  have h4 := hC.subset_connectedComponentIn h3 hCs
  exact ⟨_, fun θ hθ w hw => (h1 θ hθ w hw).mono fun ε hε => h4 hε,
    fun θ hθ w hw => (h2 θ hθ w hw).mono fun ε hε => h4 hε⟩

/-- The linear function that vanishes in a direction and is positive on its right. -/
def side (w : ℂ) : ℂ →L[ℝ] ℝ := w.im • Complex.reCLM - w.re • Complex.imCLM

theorem side_apply (w z : ℂ) : side w z = cross z w := by
  simp [side, cross, mul_comm]

/-- The darts on the two sides of a line through a crossing. -/
theorem side_dir (x : P.Crossing) (i s : ZMod 4) :
    (s = i ∨ s = i + 1 → side (A.dir (x, i - 1) + A.dir (x, i)) (A.dir (x, s)) < 0) ∧
      (¬ (s = i ∨ s = i + 1) → 0 < side (A.dir (x, i - 1) + A.dir (x, i)) (A.dir (x, s))) := by
  have hrot : P.rot (x, i - 1) = (x, i) := Prod.ext rfl (sub_add_cancel i 1)
  have hΔ := A.cross_dir_pos (x, i - 1)
  rw [hrot] at hΔ
  have h1 : A.dir (x, i + 1) = -A.dir (x, i - 1) := by
    rw [← A.dir_opp]
    exact congrArg A.dir (Prod.ext rfl (by change i + 1 = i - 1 + 2; ring))
  have h2 : A.dir (x, i + 2) = -A.dir (x, i) := A.dir_opp (x, i)
  have h3 : ¬ (s = i ∨ s = i + 1) → s = i + 2 ∨ s = i - 1 := by
    clear * -
    revert s i
    decide
  simp only [side_apply]
  constructor
  · rintro (rfl | rfl)
    · rw [cross_add_right, cross_self, add_zero, cross_swap]
      exact neg_lt_zero.2 hΔ
    · rw [h1, cross_neg_left, cross_add_right, cross_self, zero_add]
      exact neg_lt_zero.2 hΔ
  · intro h
    rcases h3 h with rfl | rfl
    · rw [h2, cross_neg_left, cross_add_right, cross_self, add_zero, cross_swap, neg_neg]
      exact hΔ
    · rw [cross_add_right, cross_self, zero_add]
      exact hΔ

/-- A connected drawing without free components is made up of its arcs. -/
theorem support_eq_pieceSet (hP : P.IsPieceMap fun _ => ()) [Nonempty P.Crossing]
    (hA : ∀ i, ∃ d, A.comp d = i) : A.support = A.pieceSet (fun _ => ()) () := by
  let M : A.PartData Unit 0 := ⟨(fun _ => (), Fin.elim0), hP,
    fun _ => ⟨Classical.arbitrary _, rfl⟩, fun i => i.elim0, fun _ i => i.elim0, fun i => i.elim0⟩
  refine Subset.antisymm ?_ (M.partSet_subset_support (.inl ()))
  rintro _ ⟨i, t, rfl⟩
  obtain ⟨p | p, hp⟩ := M.curve_mem_partSet (fun i => .inl (hA i)) i t
  exacts [hp, p.elim0]

/-- The arcs of a class and those outside it make up the drawing. -/
theorem classSet_union_not (hP : P.IsPieceMap fun _ => ()) [Nonempty P.Crossing]
    (hA : ∀ i, ∃ d, A.comp d = i) (ε : P.Dart → Prop) :
    classSet A ε ∪ classSet A (fun d => ¬ ε d) = A.support := by
  have h1 : ∀ ε : P.Dart → Prop, classSet A ε ⊆ A.support := fun ε => by
    refine iUnion₂_subset fun d _ => ?_
    rintro _ ⟨θ, -, rfl⟩
    exact A.curve_mem_support _ _
  refine Subset.antisymm (union_subset (h1 _) (h1 _)) ?_
  rw [support_eq_pieceSet hP hA]
  refine iUnion₂_subset fun d hd => ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [uIcc_of_le (le_add_of_nonneg_right (A.step_pos d hd.1).le)] at hu
  have hmem : A.curve (A.comp d) u ∈ A.edgeSet d := by
    refine ⟨u - A.par d, ⟨sub_nonneg.2 hu.1, ?_⟩, ?_⟩
    · rw [len, if_pos hd.1]
      linarith [hu.2]
    · rw [arcPoint, o.sgn_of_out hd.1, one_mul, add_sub_cancel]
  by_cases hε : ε d
  · exact .inl (mem_iUnion₂.2 ⟨d, hε, hmem⟩)
  · exact .inr (mem_iUnion₂.2 ⟨d, hε, hmem⟩)

/-- The arcs of a class meet those outside it at the two crossings only. -/
theorem classSet_inter_not {ε : P.Dart → Prop} {c c' : P.Crossing} {i j : ZMod 4}
    (h : IsSplitting ε c c' i j) :
    classSet A ε ∩ classSet A (fun d => ¬ ε d) ⊆ {A.point (c, 0), A.point (c', 0)} := by
  rintro z ⟨hz, hz'⟩
  obtain ⟨d, hd, θ, hθ, rfl⟩ := mem_iUnion₂.1 hz
  obtain ⟨d', hd', θ', hθ', he⟩ := mem_iUnion₂.1 hz'
  -- a common point is an end of both arcs
  have key : ∀ {ε : P.Dart → Prop}, (∀ d, ε (P.edge d) ↔ ε d) → ∀ {d d' : P.Dart} {θ θ' : ℝ},
      ε d → ¬ ε d' → θ ∈ Icc 0 (A.len d) → θ' ∈ Icc 0 (A.len d') →
      A.arcPoint d' θ' = A.arcPoint d θ → ∃ f, ε f ∧ A.arcPoint d θ = A.point f := by
    intro ε hε d d' θ θ' hd hd' hθ hθ' he
    rcases hθ.1.eq_or_lt with rfl | h0
    · exact ⟨d, hd, A.arcPoint_zero d⟩
    rcases hθ.2.eq_or_lt with rfl | h1
    · exact ⟨P.edge d, (hε d).2 hd, A.arcPoint_len d⟩
    rcases eq_or_eq_edge ⟨h0, h1⟩ hθ' he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [absurd hd hd', absurd ((hε d).2 hd) hd']
  obtain ⟨f, hf, hfp⟩ := key h.edge hd hd' hθ hθ' he
  obtain ⟨f', hf', hfp'⟩ := key h.not.edge hd' (not_not.2 hd) hθ' hθ he.symm
  have hff := fst_eq_of_point_eq (hfp.symm.trans (he.symm.trans hfp'))
  rw [hfp, show A.point f = A.point (f.1, 0) from A.point_eq f.1 f.2]
  by_contra hne
  rw [mem_insert_iff, mem_singleton_iff, not_or] at hne
  refine hf' ?_
  rw [show f' = (f.1, f'.2) from Prod.ext hff.symm rfl]
  exact (h.other f.1 (fun e => hne.1 (by rw [e])) (fun e => hne.2 (by rw [e])) _ _).1 hf

/-- **A closed curve between the two classes of a splitting**, when one of the classes contains a
connected set with both crossings. -/
theorem exists_curve_of_isSplitting (hP : P.IsPieceMap fun _ => ()) (hA : ∀ i, ∃ d, A.comp d = i)
    {c c' : P.Crossing} (hc : c ≠ c') {i j : ZMod 4} {ε : P.Dart → Prop}
    (h : IsSplitting ε c c' i j) (hs : (P.rotPerm * P.edgePerm).SameCycle (c, i) (c', j))
    {K : Set ℂ} (hK : IsPreconnected K) (hKF : K ⊆ classSet A ε) (hp : A.point (c, 0) ∈ K)
    (hp' : A.point (c', 0) ∈ K) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      (∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z) ∧
      A.support ∩ range γ = {A.point (c, 0), A.point (c', 0)} ∧
      ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ (∀ z ∈ range γ, f z = 0) ∧
        ∀ s, fderiv ℝ f (A.point (c, 0)) (A.dir (c, s)) ≠ 0 ∧
          fderiv ℝ f (A.point (c', 0)) (A.dir (c', s)) ≠ 0 := by
  have : Nonempty P.Crossing := ⟨c⟩
  have hne : A.point (c, 0) ≠ A.point (c', 0) := fun e => hc (fst_eq_of_point_eq e)
  have hrot : ∀ (x : P.Crossing) (i : ZMod 4), P.rot (x, i - 1) = (x, i) := fun x i =>
    Prod.ext rfl (sub_add_cancel i 1)
  have hΔ : ∀ (x : P.Crossing) (i : ZMod 4), 0 < cross (A.dir (x, i - 1)) (A.dir (x, i)) :=
    fun x i => by
      have := A.cross_dir_pos (x, i - 1)
      rwa [hrot] at this
  -- the lines of the curve at the two crossings
  set L := side (A.dir (c, i - 1) + A.dir (c, i)) with hLdef
  set L' := side (A.dir (c', j + 2 - 1) + A.dir (c', j + 2)) with hLdef'
  have hL : ∀ s, (ε (c, s) → L (A.dir (c, s)) < 0) ∧ (¬ ε (c, s) → 0 < L (A.dir (c, s))) :=
    fun s => by
      rw [h.left]
      exact side_dir c i s
  have hL' : ∀ s, (ε (c', s) → L' (A.dir (c', s)) < 0) ∧ (¬ ε (c', s) → 0 < L' (A.dir (c', s))) :=
    fun s => by
      rw [h.right]
      exact side_dir c' (j + 2) s
  -- a path through the common region
  have hpt := A.point_eq c (i - 1)
  have hpt' := A.point_eq c' (j - 1)
  obtain ⟨q, hq, hq'⟩ := exists_region_of_sameCycle (A := A) hs
  obtain ⟨Z, hZ, hZc, hpZ, hpZ', hZs, hZL, hZL'⟩ := exists_path (A := A) (e := (c, i - 1))
    (e' := (c', j - 1)) (by rwa [hrot]) (by rwa [hrot]) (by rwa [hpt, hpt'])
    (a := 2) (b := 1) (a' := 1) (b' := 2) two_pos one_pos one_pos two_pos (L := L) (L' := L')
    (by
      have h1 := hΔ c i
      rw [hrot, hLdef, side_apply]
      simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im] at h1 ⊢
      linarith)
    (by
      have h1 := hΔ c' j
      have h2 : A.dir (c', j + 2 - 1) = -A.dir (c', j - 1) := by
        rw [← A.dir_opp]
        exact congrArg A.dir (Prod.ext rfl (by change j + 2 - 1 = j - 1 + 2; ring))
      have h3 : A.dir (c', j + 2) = -A.dir (c', j) := A.dir_opp (c', j)
      rw [hrot, hLdef', side_apply, h2, h3]
      simp only [cross, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im] at h1 ⊢
      linarith)
  rw [hpt] at hpZ hZL
  rw [hpt'] at hpZ' hZL'
  rw [hpt, hpt'] at hZs
  have hsupp := classSet_union_not hP hA ε
  have hr : range ![A.point (c, 0), A.point (c', 0)] = {A.point (c, 0), A.point (c', 0)} :=
    Matrix.range_cons_cons_empty _ _ _
  have hne0 : ∀ {L : ℂ →L[ℝ] ℝ} {x : P.Crossing}, (∀ s, (ε (x, s) → L (A.dir (x, s)) < 0) ∧
      (¬ ε (x, s) → 0 < L (A.dir (x, s)))) → ∀ s, L (A.dir (x, s)) ≠ 0 := fun {L x} hL s => by
    by_cases hs : ε (x, s)
    exacts [((hL s).1 hs).ne, ((hL s).2 hs).ne']
  have hpos : ∀ {L : ℂ →L[ℝ] ℝ} {x : P.Crossing}, (∀ s, (ε (x, s) → L (A.dir (x, s)) < 0) ∧
      (¬ ε (x, s) → 0 < L (A.dir (x, s)))) →
      (∀ᶠ z in 𝓝 (A.point (x, 0)), z ∈ Z → z ≠ A.point (x, 0) → 0 < L (z - A.point (x, 0))) →
      ∀ᶠ z in 𝓝 (A.point (x, 0)), z ∈ classSet A (fun d => ¬ ε d) ∪ Z → z ≠ A.point (x, 0) →
        0 < L (z - A.point (x, 0)) := fun {L x} hL hZL => by
    filter_upwards [hZL, eventually_side_of_mem_classSet (A := A) (ε := fun d => ¬ ε d) h.not.edge x
      (L := -L) fun s hs => neg_lt_zero.2 ((hL s).2 hs)] with z h1 h2 hz hne
    exact hz.elim (fun hz => neg_lt_zero.1 (h2 hz hne)) fun hz => h1 hz hne
  obtain ⟨γ, hγ, hinj, hγr, hmeet, f, hf, hf0, hfd⟩ := exists_curve_through
    (isCompact_classSet ε) ((isCompact_classSet fun d => ¬ ε d).union hZ)
    (p := ![A.point (c, 0), A.point (c', 0)]) (L := ![L, L']) hne (by
      rw [hr]
      rintro z ⟨hz, hz' | hz'⟩
      exacts [classSet_inter_not h ⟨hz, hz'⟩, hZs ⟨hz', hsupp ▸ .inl hz⟩])
    (Fin.forall_fin_two.2 ⟨fun h0 => hne0 hL 0 (by rw [show L = 0 from h0]; rfl),
      fun h0 => hne0 hL' 0 (by rw [show L' = 0 from h0]; rfl)⟩)
    (Fin.forall_fin_two.2 ⟨eventually_side_of_mem_classSet h.edge c fun s => (hL s).1,
      eventually_side_of_mem_classSet h.edge c' fun s => (hL' s).1⟩)
    (Fin.forall_fin_two.2 ⟨hpos hL hZL, hpos hL' hZL'⟩) hK hKF (Fin.forall_fin_two.2 ⟨hp, hp'⟩)
    hZc subset_union_right (Fin.forall_fin_two.2 ⟨hpZ, hpZ'⟩)
  rw [← union_assoc, hsupp, hr] at hmeet
  refine ⟨γ, hγ, hinj, hγr, Subset.antisymm (fun z hz => hmeet.subset ⟨.inl hz.1, hz.2⟩) ?_,
    f, hf, hf0, fun s => ⟨?_, ?_⟩⟩
  · rintro z hz
    refine ⟨?_, (hmeet.superset hz).2⟩
    rcases hz with rfl | rfl
    exacts [A.point_mem_support _, A.point_mem_support _]
  · exact (hfd 0).symm ▸ hne0 hL s
  · exact (hfd 1).symm ▸ hne0 hL' s

/-- **A closed curve through two crossings with two common regions.** -/
theorem exists_curve_of_sameCycle (hP : P.IsPieceMap fun _ => ()) (hA : ∀ i, ∃ d, A.comp d = i)
    {c c' : P.Crossing} (hc : c ≠ c') {i j : ZMod 4}
    (h1 : (P.rotPerm * P.edgePerm).SameCycle (c, i) (c', j))
    (h2 : (P.rotPerm * P.edgePerm).SameCycle (c, i + 2) (c', j + 2)) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      (∀ z ∈ range γ, PlaneCurve.IsCurveAt (range γ) z) ∧
      A.support ∩ range γ = {A.point (c, 0), A.point (c', 0)} ∧
      ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ (∀ z ∈ range γ, f z = 0) ∧
        ∀ s, fderiv ℝ f (A.point (c, 0)) (A.dir (c, s)) ≠ 0 ∧
          fderiv ℝ f (A.point (c', 0)) (A.dir (c', s)) ≠ 0 := by
  have : Nonempty P.Crossing := ⟨c⟩
  obtain ⟨l, ε, h, h3, h4⟩ := exists_isSplitting A hP hc h1 h2
  have hmem : ∀ {ε : P.Dart → Prop} {x : P.Crossing} {s : ZMod 4}, ε (x, s) →
      A.point (x, 0) ∈ classSet A ε := fun {ε x s} hs => by
    rw [← A.point_eq x s, ← A.arcPoint_zero]
    exact mem_iUnion₂.2 ⟨(x, s), hs, 0, ⟨le_rfl, (A.len_pos _).le⟩, rfl⟩
  have hconn : IsPreconnected (classSet A ε ∪ classSet A fun d => ¬ ε d) := by
    rw [classSet_union_not hP hA, support_eq_pieceSet hP hA]
    exact (isConnected_pieceSet hP c).isPreconnected
  obtain ⟨K, hKF, hK, hp, hp'⟩ | ⟨K, hKF, hK, hp, hp'⟩ := exists_isPreconnected_of_union
    (isCompact_classSet ε) (isCompact_classSet fun d => ¬ ε d) hconn (classSet_inter_not h)
    (hmem ((h.left i).2 (.inl rfl))) (hmem ((h.not.left (i + 2)).2 (.inl rfl)))
    (hmem ((h.right (l + 2)).2 (.inl rfl))) (hmem ((h.not.right (l + 2 + 2)).2 (.inl rfl)))
  · exact exists_curve_of_isSplitting hP hA hc h h3 hK hKF hp hp'
  · exact exists_curve_of_isSplitting hP hA hc h.not h4 hK hKF hp hp'

end FurtherNotions.TwistCurve
