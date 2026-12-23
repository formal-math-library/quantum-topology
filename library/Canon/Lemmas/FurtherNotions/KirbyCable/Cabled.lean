/-
One ribbon of the colour of two strands, made into two parallel strands.
-/
import Canon.Lemmas.FurtherNotions.KirbyCable.CouponContents
import Canon.Lemmas.FurtherNotions.KirbyValue.SplitFoot

/-!
# One ribbon replaced by two parallel strands

A closed path in a ribbon diagram runs through coupons, and its ribbons have the colour of two
strands.  Two parallel strands may take its place, and the value stays the same.  The theorem
`FurtherNotions.KirbyCable.exists_presentedVal_eq_of_cabled` is about the same two diagrams; there the
one with the two strands is given, here it is made from the other one.

## Main results

* `FurtherNotions.KirbyCable.exists_split_all`: ribbons in boxes are split into parallel strands.
* `FurtherNotions.KirbyCable.exists_diagram_cabled`: a path of ribbons is replaced by two strands.
-/

open CategoryTheory Set RibbonGraphB
open FurtherNotions.KirbyPlug FurtherNotions.CubeReplace FurtherNotions.RelativeHandlebody
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbyCable

section Figures

variable {C : Type*} [Category* C] {K L : Set (ℝ × ℝ × ℝ)} {T U : Figure C}

/-- The part in a set of the union of two figures is the union of their parts in the set. -/
theorem inside_sup : inside K (T ⊔ U) = inside K T ⊔ inside K U :=
  Prod.ext (Set.ext fun _ => or_and_right) (Set.ext fun _ => or_and_right)

/-- The part in a set of a union of figures is the union of their parts in the set. -/
theorem inside_iSup {ι : Sort*} (K : Set (ℝ × ℝ × ℝ)) (T : ι → Figure C) :
    inside K (⨆ i, T i) = ⨆ i, inside K (T i) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp [inside, Prod.fst_iSup]
  · ext w
    simp [inside, Prod.snd_iSup]

/-- The part of a figure in one set and outside another one. -/
theorem inside_outside : inside K (outside L T) = outside L (inside K T) :=
  Prod.ext (Set.ext fun _ => and_right_comm) (Set.ext fun _ => and_right_comm)

/-- A figure in a set is its own part in this set, and nothing of it lies outside. -/
theorem inside_and_outside_of_subset (h : (∀ z ∈ T.1, z.1 ∈ K) ∧ ∀ w ∈ T.2, range w.1 ⊆ K) :
    inside K T = T ∧ outside K T = ⊥ := by
  have h1 : ∀ w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C, (range w.1).Nonempty := fun w =>
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩, rfl⟩
  refine ⟨Prod.ext (Set.ext fun z => ⟨fun hz => hz.1, fun hz => ⟨hz, h.1 z hz⟩⟩)
    (Set.ext fun w => ⟨fun hw => hw.1, fun hw => ⟨hw, ?_⟩⟩),
    Prod.ext (eq_empty_of_forall_notMem fun z hz => hz.2 (h.1 z hz.1))
      (eq_empty_of_forall_notMem fun w hw => ?_)⟩
  · rw [inter_eq_left.2 (h.2 w hw)]
    exact h1 w
  · exact (h1 w).ne_empty (disjoint_self.1 (hw.2.mono_right (h.2 w hw.1)))

/-- A figure outside a set has no part in it. -/
theorem inside_eq_bot (h : (∀ z ∈ T.1, z.1 ∉ K) ∧ ∀ w ∈ T.2, Disjoint (range w.1) K) :
    inside K T = ⊥ :=
  Prod.ext (eq_empty_of_forall_notMem fun z hz => h.1 z hz.1 hz.2)
    (eq_empty_of_forall_notMem fun w hw => hw.2.ne_empty (h.2 w hw.1).inter_eq)

end Figures

attribute [local instance] KirbyValue.rightRigidCategory

variable {N : ℕ}

/-- The two strands in the middle of a box lie outside the ends of the box. -/
theorem armMiddle_subset : (∀ z ∈ (armMiddle N).1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧
    ∀ e, z.1 ∉ endPart e) ∧ (armMiddle N).2 = ∅ := by
  constructor
  · intro z hz
    rw [armMiddle, Prod.fst_iSup, iSup_eq_iUnion, mem_iUnion] at hz
    obtain ⟨i, h, hh, -, -, -, -, -, rfl⟩ := hz
    constructor
    · fin_cases i <;> refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> norm_num <;> linarith [hh.1, hh.2]
    · rintro (_ | _) ⟨-, h1⟩ <;> simp [outward, level] at h1 <;> linarith [hh.1, hh.2]
  · rw [armMiddle, Prod.snd_iSup]
    exact iSup_eq_bot.2 fun i => rfl

variable {A B : Boundary (KirbyFeet N)} (hA : A.IsCentred) (hB : B.IsCentred) {ι κ : Type*}
  [Finite ι] [Finite κ] {Φ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {Ψ : κ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

include hA hB

/-- **Ribbons split into parallel strands**, in finitely many boxes. -/
theorem exists_split_all {n : ℕ} (hΨ : IsCubes Ψ) (R : Diagram A B) (up up' : κ → Bool)
    {x l r : ℝ × ℝ} (hx : 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1) (hl : 0 < l.1 ∧ l.1 < l.2)
    (hlr : l.2 < r.1) (hr : r.1 < r.2 ∧ r.2 < 1) {p : ℝ} (hp : p ∈ Ioo x.1 x.2) (d : Bool)
    {q : Fin n → ℝ} (hq : ∀ i, q i ∈ Ioo x.1 x.2) (hq' : Function.Injective q) (b : Fin n → Bool)
    (hup : ∀ k, ∀ w ∈ ({couponBox (up k) x l, couponBox (up' k) x r} :
      Set (unitSquare → ℝ × ℝ × ℝ)), ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, Differentiable ℝ f ∧
        Ψ k ∘ w = unitSquare.domRestrict f ∧ ∀ q ∈ unitSquare, 0 < (fderiv ℝ f q (0, 1)).2.2)
    (hin : ∀ k, MeetsIn R.figure (Ψ k) (lineFigure p (KirbyPlug.strands n : KirbyFeet N) d
      (Icc 0 1))) :
    ∃ R' : Diagram A B, R'.figure = outside (⋃ k, Ψ k '' Icc 0 1) R.figure ⊔
        ⨆ k, (splitArc (up k) (up' k) x l r p d q b).map (Ψ k) ∧
      R'.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
        R.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  choose Λ X Y hX hY E F h1 h2 h3 h4 h5 h6 h7 using fun k =>
    isJoinable (N := N) (b := b) (up k) (up' k) hx hl hlr hr hp d hq hq'
  have hd := fun k => (h1 k).differentiable (by simp)
  have hd' := fun k => (hΨ.contDiff k).differentiable (by simp)
  have hsub : ∀ k, Ψ k ∘ Λ k '' Icc 0 1 ⊆ Ψ k '' Icc 0 1 := by
    rintro k _ ⟨q, hq, rfl⟩
    exact ⟨_, h3 k q hq, rfl⟩
  have hE : ∀ k, (E k).figure.map (Ψ k ∘ Λ k) =
      (splitArc (up k) (up' k) x l r p d q b).map (Ψ k) := fun k => by
    rw [← Figure.map_map (hd k) (hd' k), h5]
  have hF : ∀ k, (F k).figure.map (Ψ k ∘ Λ k) = (lineFigure p (KirbyPlug.strands n) d
      (Icc 0 1)).map (Ψ k) := fun k => by
    rw [← Figure.map_map (hd k) (hd' k), h6]
  have hw : ∀ w ∈ R.figure.2, ∀ k, Disjoint (range w.1) (Ψ k '' Icc 0 1) := fun w hw k => by
    by_contra h
    obtain ⟨_, h8, -⟩ := (hin k).2.le ⟨hw, not_disjoint_iff_nonempty_inter.1 h⟩
    exact h8
  obtain ⟨R', hR', hv⟩ := exists_replaced_all
    (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) (Φ := fun k => Ψ k ∘ Λ k)
    (fun k => (hΨ.contDiff k).comp (h1 k)) (fun k => (hΨ.injOn k).comp (h2 k) (h3 k))
    (fun k q hq => hΨ.mem_openCube k _ (h3 k q hq))
    (fun k q hq => Pushdown.det3_fderiv_comp_pos (hd' k) (hd k) q (h4 k q hq)
      (hΨ.det_pos k _ (h3 k q hq)))
    (fun i j hij => (hΨ.disjoint hij).mono (hsub i) (hsub j)) hA hB hX hY R F E
    (fun k => by
      have h8 := map_subset (F k) (Ψ k ∘ Λ k)
      rw [hF k] at h8
      rw [MeetsIn, hF k]
      refine ⟨Set.ext fun z => ⟨fun hz => (hin k).1.le ⟨hz.1, hsub k hz.2⟩,
        fun hz => ⟨((hin k).1.ge hz).1, h8.1 z hz⟩⟩, Set.ext fun w => ⟨fun hw' =>
          (hw'.2.ne_empty ((hw w hw'.1 k).mono_right (hsub k)).inter_eq).elim, ?_⟩⟩
      rintro ⟨_, h9, -⟩
      exact h9.elim)
    (fun k c q hq => fderiv_comp_plaque_pos ((hd' k).comp (hd k)) (fun w hw => by
      rw [hE k] at hw
      obtain ⟨w, hw, rfl⟩ := hw
      have h8 : w.1 ∈ ({couponBox (up k) x l, couponBox (up' k) x r} :
          Set (unitSquare → ℝ × ℝ × ℝ)) := by
        rcases hw with ((hw | hw) | hw) | hw | hw
        · exact hw.elim
        · exact hw.elim
        · rw [Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion] at hw
          exact hw.elim fun _ h => h.elim
        · exact Or.inl (congrArg Prod.fst hw)
        · exact Or.inr (congrArg Prod.fst hw)
      exact hup k _ h8) c hq) fun k => (h7 k).symm
  refine ⟨R', hR'.trans ?_, hv⟩
  simp only [hE]
  refine congrArg (· ⊔ _) (Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_))
  · refine and_congr_right fun hz => not_congr ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨k, hsub k hk⟩
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      have h8 := map_subset (F k) (Ψ k ∘ Λ k)
      rw [hF k] at h8
      exact mem_iUnion.2 ⟨k, h8.1 z ((hin k).1.le ⟨hz, hk⟩)⟩
  · refine and_congr_right fun hz => iff_of_true ?_ ?_
    · exact disjoint_iUnion_right.2 fun k => (hw w hz k).mono_right (hsub k)
    · exact disjoint_iUnion_right.2 (hw w hz)

/-- **One ribbon has the value of two parallel strands.** -/
theorem exists_diagram_cabled (R : Diagram A B) (hΦ : IsCubes Φ)
    {X : ι → Boundary (KirbyFeet N)} (hX : ∀ i, (X i).IsCentred) (E F : ∀ i, Diagram (X i) (X i))
    (hup : ∀ i c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Φ i ((E i).plaque c q)) q (0, 1)).2.2)
    (hEF : ∀ i, (E i).presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist)
      (hX i) (hX i) = (F i).presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist)
      (hX i) (hX i))
    (hΨ : IsCubes Ψ) (cube : κ × Bool → ι) (up : κ → Bool → Bool)
    (hupΨ : ∀ k e, ∃ f : ℝ × ℝ → ℝ × ℝ × ℝ, Differentiable ℝ f ∧
      Ψ k ∘ couponBox (up k e) (1 / 8, 7 / 8) (if e then (4 / 5, 14 / 15) else (1 / 15, 1 / 5)) =
        unitSquare.domRestrict f ∧ ∀ q ∈ unitSquare, 0 < (fderiv ℝ f q (0, 1)).2.2)
    (hR : ∀ k, MeetsIn R.figure (Ψ k)
      (lineFigure (3 / 4) (KirbyPlug.strands 2 : KirbyFeet N) true (Icc 0 1)))
    (hend : ∀ k e, Ψ k '' endPart e ⊆ Φ (cube (k, e)) '' Icc 0 1)
    (hmid : ∀ k i, ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Ψ k q ∈ Φ i '' Icc 0 1 →
      ∃ e, q ∈ endPart e ∧ cube (k, e) = i)
    (hF : ∀ i, (F i).figure.map (Φ i) = outside (⋃ k, Ψ k '' Icc 0 1) (inside (Φ i '' Icc 0 1)
      R.figure) ⊔ ⨆ x ∈ cube ⁻¹' {i}, (armEnd N x.2 (up x.1 x.2)).map (Ψ x.1)) :
    ∃ R' : Diagram A B, R'.figure =
        outside ((⋃ i, Φ i '' Icc 0 1) ∪ ⋃ k, Ψ k '' Icc 0 1) R.figure ⊔
          (⨆ k, (armMiddle N).map (Ψ k)) ⊔ ⨆ i, (E i).figure.map (Φ i) ∧
      R'.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
        R.presentedVal (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  have h0 : ∀ i : Fin 2, (![1 / 4, 3 / 4] i : ℝ) ∈ Ioo (1 / 8 : ℝ) (7 / 8) := by
    intro i
    fin_cases i <;> norm_num
  obtain ⟨R₁, hR₁, hv₁⟩ := exists_split_all hA hB hΨ R (fun k => up k false) (fun k => up k true)
    (x := (1 / 8, 7 / 8)) (l := (1 / 15, 1 / 5)) (r := (4 / 5, 14 / 15)) (p := 3 / 4)
    (q := ![1 / 4, 3 / 4]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    true h0 (by simp [Function.Injective, Fin.forall_fin_two]; norm_num) ![false, true]
    (fun k w hw => by
      rcases hw with rfl | rfl
      exacts [hupΨ k false, hupΨ k true]) hR
  have h₁ : R₁.figure = outside (⋃ k, Ψ k '' Icc 0 1) R.figure ⊔ ((⨆ k, (armMiddle N).map (Ψ k)) ⊔
      ⨆ x : κ × Bool, (armEnd N x.2 (up x.1 x.2)).map (Ψ x.1)) := by
    rw [hR₁, iSup_prod, ← iSup_sup_eq]
    refine congrArg _ (iSup_congr fun k => ?_)
    refine (congrArg (Figure.map (Ψ k)) (arm_eq (up k))).trans ?_
    rw [Figure.map_sup, Figure.map_iSup]
  have hm : ∀ k i, (∀ z ∈ ((armMiddle N).map (Ψ k)).1, z.1 ∉ Φ i '' Icc 0 1) ∧
      ∀ w ∈ ((armMiddle N).map (Ψ k)).2, Disjoint (range w.1) (Φ i '' Icc 0 1) := by
    refine fun k i => ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ h2
      obtain ⟨h3, h4⟩ := armMiddle_subset.1 z hz
      obtain ⟨e, h5, -⟩ := hmid k i _ h3 h2
      exact h4 e h5
    · rintro _ ⟨w, hw, rfl⟩
      rw [armMiddle_subset.2] at hw
      exact hw.elim
  have he : ∀ x : κ × Bool, (∀ z ∈ ((armEnd N x.2 (up x.1 x.2)).map (Ψ x.1)).1,
      z.1 ∈ Φ (cube x) '' Icc 0 1) ∧ ∀ w ∈ ((armEnd N x.2 (up x.1 x.2)).map (Ψ x.1)).2,
        range w.1 ⊆ Φ (cube x) '' Icc 0 1 := by
    refine fun x => ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hend _ _ ⟨_, (armEnd_subset _ _).1 z hz, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨q, rfl⟩
      exact hend _ _ ⟨_, (armEnd_subset _ _).2 w hw ⟨q, rfl⟩, rfl⟩
  obtain ⟨R₂, hR₂, hv₂⟩ := exists_replaced_all
    (Enlargement.isRibbon_twistIso _ KirbyValue.isRibbon_twist) hΦ.contDiff hΦ.injOn
    hΦ.mem_openCube hΦ.det_pos hΦ.disjoint hA hB hX hX R₁ F E (fun i => by
      have h2 : inside (Φ i '' Icc 0 1) R₁.figure = (F i).figure.map (Φ i) := by
        rw [h₁, hF, inside_sup, inside_sup, inside_outside, inside_iSup, inside_iSup]
        simp only [fun k => inside_eq_bot (hm k i), iSup_bot, bot_sup_eq]
        refine congrArg _ (iSup_congr fun x => ?_)
        by_cases hx : cube x = i
        · rw [iSup_pos (show x ∈ cube ⁻¹' {i} from hx), ← hx]
          exact (inside_and_outside_of_subset (he x)).1
        · rw [iSup_neg (show x ∉ cube ⁻¹' {i} from hx)]
          have h3 := hΦ.disjoint hx
          exact inside_eq_bot ⟨fun z hz => disjoint_left.1 h3 ((he x).1 z hz),
            fun w hw => h3.mono_left ((he x).2 w hw)⟩
      exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩) hup fun i => (hEF i).symm
  refine ⟨R₂, hR₂.trans (congrArg (· ⊔ _) ?_), hv₂.trans hv₁⟩
  rw [h₁, outside_sup, outside_sup, outside_outside, outside_iSup, outside_iSup]
  refine (congrArg₂ _ rfl (Eq.trans (congrArg₂ _ (iSup_congr fun k => outside_eq_self ?_ ?_)
    (iSup_eq_bot.2 fun x => ?_)) (sup_bot_eq _)))
  · exact fun z hz h => (mem_iUnion.1 h).elim fun i => (hm k i).1 z hz
  · exact fun w hw => disjoint_iUnion_right.2 fun i => (hm k i).2 w hw
  · have h2 := subset_iUnion (fun i => Φ i '' Icc 0 1) (cube x)
    exact (inside_and_outside_of_subset ⟨fun z hz => h2 ((he x).1 z hz),
      fun w hw => ((he x).2 w hw).trans h2⟩).2

end FurtherNotions.KirbyCable

end
