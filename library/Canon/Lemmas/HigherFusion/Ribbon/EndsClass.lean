import Canon.Lemmas.HigherFusion.Ribbon.Straightening
import Canon.Lemmas.HigherFusion.Ribbon.CurveClassMod

/-!
# The class of a family with straightened ends

A family in the box that is, next to both faces, the vertical lines over two configurations has,
for straightenings of these, a class of framed tangles in each member: that of the member with the
straightenings as collars.  Its words are those of the straightenings, it is constant along the
family, and the collars may be read along any functions of the height that do the same.

## Main definitions

* `HigherFusion.Ribbon.IsEnded`: families that are vertical lines next to the faces.
* `HigherFusion.Ribbon.IsEndsClass`: the class of a member.

## Main results

* `HigherFusion.Ribbon.IsEnded.exists_isEndsClass`, `HigherFusion.Ribbon.IsEndsClass.unique`,
  `HigherFusion.Ribbon.IsEndsClass.of_family`, `HigherFusion.Ribbon.IsEndsClass.congr_mod`,
  `HigherFusion.Ribbon.IsEndsClass.change_collars`.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {m n : ℕ} {P₀ : PointConfig m} {P₁ : PointConfig n}
  {M M' : Set (EuclideanThree × ℝ)} {v ν v' ν' : EuclideanThree × ℝ → EuclideanThree}

/-- A family in the box that is, next to both faces, the vertical lines over two configurations. -/
structure IsEnded (M : Set (EuclideanThree × ℝ)) (v ν : EuclideanThree × ℝ → EuclideanThree)
    (P₀ : PointConfig m) (P₁ : PointConfig n) : Prop extends IsRawFamily M v ν where
  along₀ : P₀.IsAlong (Ioo (-1) (1 / 4)) M v ν
  along₁ : P₁.IsAlong (Ioo (3 / 4) 2) M v ν

/-- The family does not depend on the parameter. -/
structure IsStill (M : Set (EuclideanThree × ℝ)) (v ν : EuclideanThree × ℝ → EuclideanThree) :
    Prop where
  mem_iff : ∀ x u u', (x, u) ∈ M ↔ (x, u') ∈ M
  tangent_eq : ∀ x u u', (x, u) ∈ M → v (x, u) = v (x, u')
  framing_eq : ∀ x u u', (x, u) ∈ M → ν (x, u) = ν (x, u')

/-- Functions of the height that make bottom collars. -/
def IsBottomFn (τ : ℝ × ℝ → ℝ) : Prop :=
  (∀ h ∈ Ioo (1 / 9 : ℝ) (1 / 4), ∀ u, 1 ≤ τ (h, u)) ∧ ∀ u, τ (0, u) ≤ 0

/-- Functions of the height that make top collars. -/
def IsTopFn (τ : ℝ × ℝ → ℝ) : Prop :=
  (∀ h ∈ Ioo (3 / 4 : ℝ) (8 / 9), ∀ u, 1 ≤ τ (h, u)) ∧ ∀ u, τ (1, u) ≤ 0

/-- Where the function stays at least one the collar is the vertical lines. -/
theorem Straightening.field_fixed (S : Straightening P₀) {τ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    {J : Set ℝ} (hJ : IsOpen J) (h1 : ∀ h ∈ J, ∀ u, 1 ≤ τ (h, u))
    {y : EuclideanThree × ℝ} (hy : height y.1 ∈ J) (i : Fin m) :
    (S.moves.comap τ hτ).lift i (height y.1, y.2) = (P₀.above i (height y.1), y.2) ∧
      (y.1 = P₀.above i (height y.1) →
        (S.moves.comap τ hτ).field (S.moves.comap τ hτ).velocity y =
            P₀.speed i • toBox.symm (0, 0, 1) ∧
          (S.moves.comap τ hτ).field (S.moves.comap τ hτ).normalVector y =
            toBox.symm ((P₀.frame i).1, (P₀.frame i).2, 0)) := by
  have hfix := S.comap_fixed hτ i (h1 _ hy y.2)
  have hl : (S.moves.comap τ hτ).lift i (height y.1, y.2) = (P₀.above i (height y.1), y.2) := by
    simp [EndMoves.lift, hfix.1, PointConfig.above]
  refine ⟨hl, fun hi => ?_⟩
  have hy' : y = (S.moves.comap τ hτ).lift i (height y.1, y.2) := hl.symm ▸ Prod.ext hi rfl
  have hd : fderiv ℝ ((S.moves.comap τ hτ).point i) (height y.1, y.2) = 0 := by
    refine (HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_const (P₀.point i) _) ?_).fderiv
    have ho : IsOpen (Prod.fst ⁻¹' J : Set (ℝ × ℝ)) := hJ.preimage continuous_fst
    filter_upwards [ho.mem_nhds (show (height y.1, y.2) ∈ Prod.fst ⁻¹' J from hy)] with q hq
    exact (S.comap_fixed hτ i (h1 _ hq q.2)).1
  constructor
  · conv_lhs => rw [hy', EndMoves.field_lift]
    simp [EndMoves.velocity, hd, show (S.moves.comap τ hτ).speed = S.moves.speed from rfl,
      S.speed_eq]
  · conv_lhs => rw [hy', EndMoves.field_lift]
    simp [EndMoves.normalVector, hfix.2]

/-- Where the function stays at least one, a family that is the vertical lines over the
configuration agrees with the collar. -/
theorem PointConfig.IsAlong.agree {J : Set ℝ} (hP : P₀.IsAlong J M v ν) (S : Straightening P₀)
    {τ : ℝ × ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ) {a b : ℝ} (hsub : Ioo a b ⊆ J)
    (h1 : ∀ h ∈ Ioo a b, ∀ u, 1 ≤ τ (h, u)) :
    M ∩ {y | height y.1 ∈ Ioo a b} = (S.moves.comap τ hτ).graphSet (Ioo a b) ∧
      ∀ y ∈ M, height y.1 ∈ Ioo a b →
        (S.moves.comap τ hτ).field (S.moves.comap τ hτ).velocity y = v y ∧
          (S.moves.comap τ hτ).field (S.moves.comap τ hτ).normalVector y = ν y := by
  refine ⟨Set.ext fun y => ⟨fun ⟨hy, hh⟩ => ?_, fun ⟨hh, i, hi⟩ => ?_⟩, fun y hy hh => ?_⟩
  · obtain ⟨i, hi⟩ := (hP.1 y (hsub hh)).1 hy
    exact ⟨hh, i, (S.field_fixed hτ isOpen_Ioo h1 hh i).1.symm ▸ Prod.ext hi rfl⟩
  · rw [(S.field_fixed hτ isOpen_Ioo h1 hh i).1] at hi
    exact ⟨(hP.1 y (hsub hh)).2 ⟨i, congrArg Prod.fst hi⟩, hh⟩
  · obtain ⟨i, hi⟩ := (hP.1 y (hsub hh)).1 hy
    obtain ⟨e1, e2⟩ := (S.field_fixed hτ isOpen_Ioo h1 hh i).2 hi
    obtain ⟨f1, f2⟩ := hP.2 y hy (hsub hh) i hi
    exact ⟨e1.trans f1.symm, e2.trans f2.symm⟩

variable {S₀ : Straightening P₀} {S₁ : Straightening P₁} {τ₀ τ₁ : ℝ × ℝ → ℝ}

namespace IsEnded

variable (hM : IsEnded M v ν P₀ P₁)
include hM

/-- With collars along such functions the family has standard faces. -/
theorem isCollared (hτ₀ : ContDiff ℝ ∞ τ₀) (hb : IsBottomFn τ₀) (hτ₁ : ContDiff ℝ ∞ τ₁)
    (ht : IsTopFn τ₁) (S₀ : Straightening P₀) (S₁ : Straightening P₁) :
    IsCollared M v ν (S₀.moves.comap τ₀ hτ₀) (S₁.moves.comap τ₁ hτ₁) := by
  obtain ⟨a₀, b₀⟩ := hM.along₀.agree S₀ hτ₀ (Ioo_subset_Ioo (by norm_num) le_rfl) hb.1
  obtain ⟨a₁, b₁⟩ := hM.along₁.agree S₁ hτ₁ (Ioo_subset_Ioo le_rfl (by norm_num)) ht.1
  refine hM.toIsRawFamily.isCollared a₀ a₁ b₀ b₁ (fun i u => ?_) fun i u => ?_
  · obtain ⟨e1, e2⟩ := S₀.comap_standard hτ₀ i (hb.2 u)
    exact ⟨by rw [e1], e2⟩
  · obtain ⟨e1, e2⟩ := S₁.comap_standard hτ₁ i (ht.2 u)
    exact ⟨by rw [e1], e2⟩

end IsEnded

/-- The function of the standard bottom collar. -/
theorem isBottomFn_standard : IsBottomFn fun q : ℝ × ℝ => 18 * q.1 - 1 :=
  ⟨fun h hh _ => by simp only; linarith [hh.1], fun _ => by norm_num⟩

/-- The function of the standard top collar. -/
theorem isTopFn_standard : IsTopFn fun q : ℝ × ℝ => 18 * (1 - q.1) - 1 :=
  ⟨fun h hh _ => by simp only; linarith [hh.2], fun _ => by norm_num⟩

/-- The class of the member over `u` of a family with straightened ends. -/
def IsEndsClass (M : Set (EuclideanThree × ℝ)) (v ν : EuclideanThree × ℝ → EuclideanThree)
    (S₀ : Straightening P₀) (S₁ : Straightening P₁) (u : ℝ)
    (f : FramedHom S₀.word S₁.word) : Prop :=
  IsEnded M v ν P₀ P₁ ∧ IsCurveClass (slice (collared M S₀.bottom S₁.top) u) 1 1
    (fun x => collaredField S₀.bottom S₁.top v S₀.bottom.velocity S₁.top.velocity (x, u))
    (fun x => collaredField S₀.bottom S₁.top ν S₀.bottom.normalVector S₁.top.normalVector (x, u))
    f

namespace IsEnded

variable (hM : IsEnded M v ν P₀ P₁)
include hM

/-- The words of a member with collars along such functions. -/
theorem faceSigns_eq (hτ₀ : ContDiff ℝ ∞ τ₀) (hb : IsBottomFn τ₀) (hτ₁ : ContDiff ℝ ∞ τ₁)
    (ht : IsTopFn τ₁) (S₀ : Straightening P₀) (S₁ : Straightening P₁) (u : ℝ) :
    let w := fun x => collaredField (S₀.moves.comap τ₀ hτ₀) (S₁.moves.comap τ₁ hτ₁) v
      (S₀.moves.comap τ₀ hτ₀).velocity (S₁.moves.comap τ₁ hτ₁).velocity (x, u)
    faceSigns (slice (collared M (S₀.moves.comap τ₀ hτ₀) (S₁.moves.comap τ₁ hτ₁)) u) w 0 = S₀.word ∧
      faceSigns (slice (collared M (S₀.moves.comap τ₀ hτ₀) (S₁.moves.comap τ₁ hτ₁)) u) w 1 =
        S₁.word := by
  intro w
  have hC := hM.isCollared hτ₀ hb hτ₁ ht S₀ S₁
  constructor
  · refine S₀.faceSigns_graph hτ₀ (u := u) (hb.2 u) (fun x hx => ⟨fun h => ?_, ?_⟩) fun i => ?_
    · rcases hC.local_part h with ⟨⟨-, i, hi⟩, -, -⟩ | ⟨-, hh, -⟩ | ⟨-, hh, -⟩
      · exact ⟨i, by simpa [hx] using hi⟩
      · exact absurd hh.1 (by simp only [hx]; norm_num)
      · exact absurd hh.1 (by simp only [hx]; norm_num)
    · rintro ⟨i, hi⟩
      exact Or.inr (Or.inl ⟨by simp only [hx]; norm_num, i, by simpa [hx] using hi⟩)
    · show collaredField _ _ _ _ _ (_, u) = _
      have hh := EndMoves.height_lift (S₀.moves.comap τ₀ hτ₀) i (0, u)
      rw [collaredField, if_pos (by simp [hh])]
      exact EndMoves.field_lift _ _ i (0, u)
  · refine S₁.faceSigns_graph hτ₁ (u := u) (ht.2 u) (fun x hx => ⟨fun h => ?_, ?_⟩) fun i => ?_
    · rcases hC.local_part h with ⟨-, hh, -⟩ | ⟨⟨-, i, hi⟩, -, -⟩ | ⟨-, hh, -⟩
      · exact absurd hh.2 (by simp only [hx]; norm_num)
      · exact ⟨i, by simpa [hx] using hi⟩
      · exact absurd hh.2 (by simp only [hx]; norm_num)
    · rintro ⟨i, hi⟩
      exact Or.inr (Or.inr ⟨by simp only [hx]; norm_num, i, by simpa [hx] using hi⟩)
    · show collaredField _ _ _ _ _ (_, u) = _
      have hh := EndMoves.height_lift (S₁.moves.comap τ₁ hτ₁) i (1, u)
      rw [collaredField, if_neg (by simp [hh]; norm_num), if_pos (by simp [hh]; norm_num)]
      exact EndMoves.field_lift _ _ i (1, u)

/-- Every member over `[0, 1]` has a class. -/
theorem exists_isEndsClass (S₀ : Straightening P₀) (S₁ : Straightening P₁) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : ∃ f, IsEndsClass M v ν S₀ S₁ u f := by
  have hC : IsCollared M v ν S₀.bottom S₁.top :=
    hM.isCollared _ isBottomFn_standard _ isTopFn_standard S₀ S₁
  have hw : faceSigns (slice (collared M S₀.bottom S₁.top) u)
        (fun x => collaredField S₀.bottom S₁.top v S₀.bottom.velocity S₁.top.velocity (x, u)) 0 =
        S₀.word ∧
      faceSigns (slice (collared M S₀.bottom S₁.top) u)
        (fun x => collaredField S₀.bottom S₁.top v S₀.bottom.velocity S₁.top.velocity (x, u)) 1 =
        S₁.word :=
    hM.faceSigns_eq _ isBottomFn_standard _ isTopFn_standard S₀ S₁ u
  obtain ⟨f, hf⟩ := exists_isCurveClass hC.isBoxFamily hC.isFibreField hC.isFramingField hu
  revert f
  rw [hw.1, hw.2]
  exact fun f hf => ⟨f, hM, hf⟩

end IsEnded

/-- A class of a collared member is that of another collared member with the same collars and the
same middle, modulo tangents. -/
theorem IsCollared.class_congr_mod {Γ₀ Γ₀' : EndMoves m} {Γ₁ Γ₁' : EndMoves n}
    (hC : IsCollared M v ν Γ₀ Γ₁) {u u' : ℝ} {a b : List Bool} {f : FramedHom a b}
    (hf : IsCurveClass (slice (collared M Γ₀ Γ₁) u) 1 1
      (fun x => collaredField Γ₀ Γ₁ v Γ₀.velocity Γ₁.velocity (x, u))
      (fun x => collaredField Γ₀ Γ₁ ν Γ₀.normalVector Γ₁.normalVector (x, u)) f)
    (h₀ : ∀ i h, Γ₀.point i (h, u) = Γ₀'.point i (h, u') ∧
      Γ₀.velocity i (h, u) = Γ₀'.velocity i (h, u') ∧
      Γ₀.normalVector i (h, u) = Γ₀'.normalVector i (h, u'))
    (h₁ : ∀ i h, Γ₁.point i (h, u) = Γ₁'.point i (h, u') ∧
      Γ₁.velocity i (h, u) = Γ₁'.velocity i (h, u') ∧
      Γ₁.normalVector i (h, u) = Γ₁'.normalVector i (h, u'))
    (hmem : ∀ x, height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) → ((x, u) ∈ M ↔ (x, u') ∈ M'))
    (hc : ∀ x, (x, u) ∈ M → height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) →
      ∃ c : ℝ, 0 < c ∧ v' (x, u') = c • v (x, u))
    (hs : ∀ x, (x, u) ∈ M → height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) →
      ∃ s : ℝ, ν' (x, u') = ν (x, u) + s • v (x, u)) :
    IsCurveClass (slice (collared M' Γ₀' Γ₁') u') 1 1
      (fun x => collaredField Γ₀' Γ₁' v' Γ₀'.velocity Γ₁'.velocity (x, u'))
      (fun x => collaredField Γ₀' Γ₁' ν' Γ₀'.normalVector Γ₁'.normalVector (x, u')) f := by
  have hlift : ∀ {m : ℕ} (Γ Γ' : EndMoves m), (∀ i h, Γ.point i (h, u) = Γ'.point i (h, u')) →
      ∀ (x : EuclideanThree) i h, (x, u) = Γ.lift i (h, u) ↔ (x, u') = Γ'.lift i (h, u') := by
    intro m Γ Γ' hp x i h
    simp [EndMoves.lift, hp i h]
  have l₀ := hlift Γ₀ Γ₀' fun i h => (h₀ i h).1
  have l₁ := hlift Γ₁ Γ₁' fun i h => (h₁ i h).1
  have hS : slice (collared M Γ₀ Γ₁) u = slice (collared M' Γ₀' Γ₁') u' := by
    ext x
    refine or_congr ⟨fun h => ⟨(hmem x h.2).1 h.1, h.2⟩, fun h => ⟨(hmem x h.2).2 h.1, h.2⟩⟩
      (or_congr (and_congr_right fun _ => exists_congr fun i => l₀ x i _)
        (and_congr_right fun _ => exists_congr fun i => l₁ x i _))
  have hfield : ∀ x, (x, u) ∈ collared M Γ₀ Γ₁ →
      (height x ≤ 1 / 6 → ∃ i, (x, u) = Γ₀.lift i (height x, u)) ∧
      (5 / 6 ≤ height x → ∃ i, (x, u) = Γ₁.lift i (height x, u)) ∧
      (height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) → (x, u) ∈ M) := by
    intro x hx
    have hp := hC.local_part hx
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases hp with ⟨⟨-, hi⟩, -, -⟩ | ⟨-, hh, -⟩ | ⟨-, hh, -⟩
      exacts [hi, absurd hh.1 (by simp only; linarith), absurd hh.1 (by simp only; linarith)]
    · rcases hp with ⟨-, hh, -⟩ | ⟨⟨-, hi⟩, -, -⟩ | ⟨-, hh, -⟩
      exacts [absurd hh.2 (by simp only; linarith), hi, absurd hh.2 (by simp only; linarith)]
    · rcases hx with hx | hx | hx
      · exact hx.1
      · exact (hC.agree₀.symm.subset ⟨⟨by linarith [h.1], hx.1.2⟩, hx.2⟩).1
      · exact (hC.agree₁.symm.subset ⟨⟨hx.1.1, by linarith [h.2]⟩, hx.2⟩).1
  have hval : ∀ (w w' : EuclideanThree × ℝ → EuclideanThree)
      (f₀ g₀ : Fin m → ℝ × ℝ → EuclideanThree) (f₁ g₁ : Fin n → ℝ × ℝ → EuclideanThree),
      (∀ i h, f₀ i (h, u) = g₀ i (h, u')) → (∀ i h, f₁ i (h, u) = g₁ i (h, u')) →
      ∀ x, (x, u) ∈ collared M Γ₀ Γ₁ →
      (height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) ∧ collaredField Γ₀ Γ₁ w f₀ f₁ (x, u) = w (x, u) ∧
          collaredField Γ₀' Γ₁' w' g₀ g₁ (x, u') = w' (x, u')) ∨
        (height x ∉ Ioo (1 / 6 : ℝ) (5 / 6) ∧
          collaredField Γ₀' Γ₁' w' g₀ g₁ (x, u') =
            collaredField Γ₀ Γ₁ w f₀ f₁ (x, u)) := by
    intro w w' f₀ g₀ f₁ g₁ e₀ e₁ x hx
    rcases le_or_gt (height x) (1 / 6) with h | h
    · obtain ⟨i, hi⟩ := (hfield x hx).1 h
      refine .inr ⟨fun hh => absurd hh.1 (not_lt.2 h), ?_⟩
      simp only [collaredField, h, if_true]
      conv_rhs => rw [hi, EndMoves.field_lift]
      conv_lhs => rw [(l₀ x i _).1 hi, EndMoves.field_lift]
      exact (e₀ i _).symm
    rcases le_or_gt (5 / 6) (height x) with h' | h'
    · obtain ⟨i, hi⟩ := (hfield x hx).2.1 h'
      refine .inr ⟨fun hh => absurd hh.2 (not_lt.2 h'), ?_⟩
      simp only [collaredField, h.not_ge, if_false, h', if_true]
      conv_rhs => rw [hi, EndMoves.field_lift]
      conv_lhs => rw [(l₁ x i _).1 hi, EndMoves.field_lift]
      exact (e₁ i _).symm
    · refine .inl ⟨⟨h, h'⟩, ?_, ?_⟩ <;> simp only [collaredField, h.not_ge, h'.not_ge, if_false]
  refine hf.congr_mod ((hC.isBoxFamily.toIsCurveFamily).isTangentField_slice hC.isFibreField u)
    (by rw [hS]) (fun x hx _ => ?_) fun x hx _ => ?_
  · rcases hval v v' _ _ _ _ (fun i h => (h₀ i h).2.1) (fun i h => (h₁ i h).2.1) x hx with
      ⟨h, e, e'⟩ | ⟨-, e⟩
    · rw [e, e']
      exact hc x ((hfield x hx).2.2 h) h
    · exact ⟨1, one_pos, by rw [e, one_smul]⟩
  · rcases hval ν ν' _ _ _ _ (fun i h => (h₀ i h).2.2) (fun i h => (h₁ i h).2.2) x hx with
      ⟨h, e, e'⟩ | ⟨-, e⟩
    · obtain ⟨s, hs'⟩ := hs x ((hfield x hx).2.2 h) h
      refine ⟨s, ?_⟩
      rw [e, e', hs']
      simp only [collaredField, h.1.not_ge, h.2.not_ge, if_false]
    · exact ⟨0, by rw [e, zero_smul, add_zero]⟩

namespace IsEndsClass

variable {f f' : FramedHom S₀.word S₁.word} {u u' : ℝ}

/-- A member has one class. -/
theorem unique (hf : IsEndsClass M v ν S₀ S₁ u f) (hf' : IsEndsClass M v ν S₀ S₁ u f') : f = f' :=
  have hC : IsCollared M v ν S₀.bottom S₁.top :=
    hf.1.isCollared _ isBottomFn_standard _ isTopFn_standard S₀ S₁
  hf.2.unique (hC.isBoxFamily.isFramedCurve hC.isFibreField hC.isFramingField u) hf'.2

/-- **The class is constant along the family.** -/
theorem of_family (hf : IsEndsClass M v ν S₀ S₁ 0 f) : IsEndsClass M v ν S₀ S₁ 1 f :=
  have hC : IsCollared M v ν S₀.bottom S₁.top :=
    hf.1.isCollared _ isBottomFn_standard _ isTopFn_standard S₀ S₁
  ⟨hf.1, IsCurveClass.of_family hC.isBoxFamily hC.isFibreField hC.isFramingField hf.2⟩

/-- The class depends on the member between the collars only, with its fields modulo tangents. -/
theorem congr_mod (hf : IsEndsClass M v ν S₀ S₁ u f) (hM' : IsEnded M' v' ν' P₀ P₁)
    (hmem : ∀ x, height x ∈ Ioo (1 / 9 : ℝ) (8 / 9) → ((x, u) ∈ M ↔ (x, u') ∈ M'))
    (hc : ∀ x, (x, u) ∈ M → height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) →
      ∃ c : ℝ, 0 < c ∧ v' (x, u') = c • v (x, u))
    (hs : ∀ x, (x, u) ∈ M → height x ∈ Ioo (1 / 6 : ℝ) (5 / 6) →
      ∃ s : ℝ, ν' (x, u') = ν (x, u) + s • v (x, u)) :
    IsEndsClass M' v' ν' S₀ S₁ u' f :=
  have hC : IsCollared M v ν S₀.bottom S₁.top :=
    hf.1.isCollared _ isBottomFn_standard _ isTopFn_standard S₀ S₁
  ⟨hM', hC.class_congr_mod hf.2
    (fun i h => S₀.comap_congr (τ := fun q => 18 * q.1 - 1) (τ' := fun q => 18 * q.1 - 1)
      (u := u) (u' := u') _ _ (fun _ => rfl) i h)
    (fun i h => S₁.comap_congr (τ := fun q => 18 * (1 - q.1) - 1)
      (τ' := fun q => 18 * (1 - q.1) - 1) (u := u) (u' := u') _ _ (fun _ => rfl) i h) hmem hc hs⟩

/-- **Changing the collars.**  For a family that does not depend on the parameter the collars may be
read along any functions of the height that make collars. -/
theorem change_collars (hf : IsEndsClass M v ν S₀ S₁ u f) (hst : IsStill M v ν)
    (hτ₀ : ContDiff ℝ ∞ τ₀) (hb : IsBottomFn τ₀) (hτ₁ : ContDiff ℝ ∞ τ₁) (ht : IsTopFn τ₁) :
    IsCurveClass (slice (collared M (S₀.moves.comap τ₀ hτ₀) (S₁.moves.comap τ₁ hτ₁)) u') 1 1
      (fun x => collaredField (S₀.moves.comap τ₀ hτ₀) (S₁.moves.comap τ₁ hτ₁) v
        (S₀.moves.comap τ₀ hτ₀).velocity (S₁.moves.comap τ₁ hτ₁).velocity (x, u'))
      (fun x => collaredField (S₀.moves.comap τ₀ hτ₀) (S₁.moves.comap τ₁ hτ₁) ν
        (S₀.moves.comap τ₀ hτ₀).normalVector (S₁.moves.comap τ₁ hτ₁).normalVector (x, u'))
      f := by
  set st := Real.smoothTransition
  have hst' : ContDiff ℝ ∞ st := Real.smoothTransition.contDiff
  let σ₀ : ℝ × ℝ → ℝ := fun q => (1 - st q.2) * (18 * q.1 - 1) + st q.2 * τ₀ (q.1, u')
  let σ₁ : ℝ × ℝ → ℝ := fun q => (1 - st q.2) * (18 * (1 - q.1) - 1) + st q.2 * τ₁ (q.1, u')
  have hσ₀ : ContDiff ℝ ∞ σ₀ := ((contDiff_const.sub (hst'.comp contDiff_snd)).mul
    ((contDiff_const.mul contDiff_fst).sub contDiff_const)).add
    ((hst'.comp contDiff_snd).mul (hτ₀.comp (contDiff_fst.prodMk contDiff_const)))
  have hσ₁ : ContDiff ℝ ∞ σ₁ := ((contDiff_const.sub (hst'.comp contDiff_snd)).mul
    ((contDiff_const.mul (contDiff_const.sub contDiff_fst)).sub contDiff_const)).add
    ((hst'.comp contDiff_snd).mul (hτ₁.comp (contDiff_fst.prodMk contDiff_const)))
  have hw : ∀ s : ℝ, 0 ≤ st s ∧ 0 ≤ 1 - st s := fun s =>
    ⟨Real.smoothTransition.nonneg s, sub_nonneg.2 (Real.smoothTransition.le_one s)⟩
  have hb' : IsBottomFn σ₀ := by
    refine ⟨fun h hh s => ?_, fun s => ?_⟩
    · have := hb.1 h hh u'
      have := isBottomFn_standard.1 h hh s
      simp only [σ₀] at *
      nlinarith [hw s]
    · have := hb.2 u'
      simp only [σ₀]
      nlinarith [hw s]
  have ht' : IsTopFn σ₁ := by
    refine ⟨fun h hh s => ?_, fun s => ?_⟩
    · have := ht.1 h hh u'
      have := isTopFn_standard.1 h hh s
      simp only [σ₁] at *
      nlinarith [hw s]
    · have := ht.2 u'
      simp only [σ₁]
      nlinarith [hw s]
  have hC : IsCollared M v ν S₀.bottom S₁.top :=
    hf.1.isCollared _ isBottomFn_standard _ isTopFn_standard S₀ S₁
  have hC' : IsCollared M v ν (S₀.moves.comap σ₀ hσ₀) (S₁.moves.comap σ₁ hσ₁) :=
    hf.1.isCollared hσ₀ hb' hσ₁ ht' S₀ S₁
  have hv : ∀ {w w' : ℝ} (x : EuclideanThree), (x, w) ∈ M →
      (∃ c : ℝ, 0 < c ∧ v (x, w') = c • v (x, w)) ∧ ∃ s : ℝ, ν (x, w') = ν (x, w) + s • v (x, w) :=
    fun {w w'} x hx => ⟨⟨1, one_pos, by rw [one_smul, hst.tangent_eq x w w' hx]⟩,
      0, by rw [zero_smul, add_zero, hst.framing_eq x w w' hx]⟩
  have h0 := hC.class_congr_mod (Γ₀' := S₀.moves.comap σ₀ hσ₀) (Γ₁' := S₁.moves.comap σ₁ hσ₁)
    (u' := 0) hf.2 (fun i h => S₀.comap_congr _ _ (fun h => by simp [σ₀, st]) i h)
    (fun i h => S₁.comap_congr _ _ (fun h => by simp [σ₁, st]) i h)
    (fun x _ => hst.mem_iff x u 0) (fun x hx _ => (hv x hx).1) fun x hx _ => (hv x hx).2
  have h1 := IsCurveClass.of_family hC'.isBoxFamily hC'.isFibreField hC'.isFramingField h0
  exact hC'.class_congr_mod h1 (fun i h => S₀.comap_congr _ _ (fun h => by simp [σ₀, st]) i h)
    (fun i h => S₁.comap_congr _ _ (fun h => by simp [σ₁, st]) i h)
    (fun x _ => hst.mem_iff x 1 u') (fun x hx _ => (hv x hx).1) fun x hx _ => (hv x hx).2

end IsEndsClass

end HigherFusion.Ribbon
