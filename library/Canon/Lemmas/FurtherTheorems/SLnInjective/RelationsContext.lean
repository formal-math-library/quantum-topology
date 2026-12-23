/-
Framed tangles beside strands, between two given framed tangles.
-/
import Canon.Tangle.FramedMonoidal
import Canon.Lemmas.Tangle.FramedStacking

/-!
# Framed tangles placed in a larger framed tangle

Several framed tangles in one box with the same end points are placed beside the same vertical
strands, above the same framed tangle and below the same framed tangle.  The results are members
of the composites of the classes, and they differ only in the copies of the given framed tangles.

## Main definitions

* `FurtherTheorems.SLnInjective.IsPlain`: framed tangles with straight vertical ends and the
  blackboard framing near them.
* `FurtherTheorems.SLnInjective.SameEnds`: framed tangles in the same box with the same end points.

## Main results

* `FurtherTheorems.SLnInjective.exists_placed_slab`, `exists_placed`: the members of the composites.
-/

open Set CategoryTheory MonoidalCategory TangleB

namespace FurtherTheorems.SLnInjective

variable {a c a' c' a₁ c₁ a₂ c₂ : ℕ}

/-- The ends of the framed tangle are straight and vertical, and its framing is the blackboard
framing near them. -/
structure IsPlain (T : FramedTangleB a c) : Prop where
  straight : T.toTangleB.HasStraightEnds
  vertical : T.toTangleB.HasVerticalEnds
  blackboard : T.HasBlackboardEnds

/-- The framed tangles are in the same box and have the same end points, with the same
directions. -/
structure SameEnds (T : FramedTangleB a c) (T' : FramedTangleB a' c') : Prop where
  width : T.width = T'.width
  height : T.height = T'.height
  bot : ∀ x v, ((x, 0, 0), v) ∈ T.orientedCarrier ↔ ((x, 0, 0), v) ∈ T'.orientedCarrier
  top : ∀ x v, ((x, 0, T.height), v) ∈ T.orientedCarrier ↔
    ((x, 0, T'.height), v) ∈ T'.orientedCarrier

/-- The vertical strands have plain ends. -/
theorem isPlain_strands (w : List Bool) : IsPlain (FramedTangleB.strands w) where
  straight := TangleB.strands_hasStraightEnds _
  vertical := TangleB.strands_hasVerticalEnds _
  blackboard := FramedTangleB.IsBlackboard.hasBlackboardEnds ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- Two framed tangles with plain ends side by side have plain ends. -/
theorem IsPlain.tensor {T : FramedTangleB a c} {T' : FramedTangleB a' c'} (hT : IsPlain T)
    (hT' : IsPlain T') (h : T.height = T'.height) : IsPlain (T.tensor T' h) := by
  have h₁ : ∀ i, (T.tensor T' h).arc (Fin.castAdd a' i) = T.arc i :=
    TangleB.tensor_arc_castAdd T.toTangleB T'.toTangleB h
  have h₂ : ∀ i, (T.tensor T' h).arc (Fin.natAdd a i) = fun t => T'.arc i t + (T.width, 0, 0) :=
    TangleB.tensor_arc_natAdd T.toTangleB T'.toTangleB h
  have hd : ∀ i t, deriv ((T.tensor T' h).arc (Fin.natAdd a i)) t = deriv (T'.arc i) t :=
    fun i t => by rw [h₂, deriv_add_const]
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [h₁]
      exact hT.straight i
    | right i =>
      obtain ⟨⟨ε, hε, h3⟩, h4⟩ := hT'.straight i
      rw [hd, hd, h₂]
      refine ⟨⟨ε, hε, fun t ht => ?_⟩, h4⟩
      dsimp only
      rw [(h3 t ht).1, (h3 t ht).2]
      exact ⟨by abel, by abel⟩
  · induction i using Fin.addCases with
    | left i =>
      rw [h₁]
      exact hT.vertical i
    | right i =>
      simp only [hd]
      exact hT'.vertical i
  · induction i using Fin.addCases with
    | left i =>
      rw [FramedTangleB.tensor_arcFrame_castAdd]
      exact hT.blackboard i
    | right i =>
      rw [FramedTangleB.tensor_arcFrame_natAdd]
      exact hT'.blackboard i

/-- The directions of a framed tangle with plain ends at the two faces are vertical. -/
theorem IsPlain.vertical_of_mem {T : FramedTangleB a c} (hT : IsPlain T) {q v : ℝ × ℝ × ℝ}
    (hz : q.2.2 = 0 ∨ q.2.2 = T.height) (h : (q, v) ∈ T.orientedCarrier) :
    v.1 = 0 ∧ v.2.1 = 0 := by
  obtain ⟨i, t, ht, -, k, -, rfl⟩ := (T.toTangleB.mem_orientedCarrier_face_iff hz).1 h
  have h' := hT.vertical.deriv_ends i
  rcases ht with rfl | rfl
  · simp [h'.1.1, h'.1.2]
  · simp [h'.2.1, h'.2.2]

/-- A product of framed tangles with plain ends has plain ends, once they are straight and the
framing is the blackboard framing near them. -/
theorem IsPlain.of_isProduct {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂}
    {T : FramedTangleB a c} (h₁ : IsPlain T₁) (h₂ : IsPlain T₂) (h : T₁.IsProduct T₂ T)
    (hs : T.toTangleB.HasStraightEnds) (hb : T.HasBlackboardEnds) : IsPlain T := by
  have key : ∀ q v, q ∈ TangleB.endLines T.width T.height → (q, v) ∈ T.orientedCarrier →
      v.1 = 0 ∧ v.2.1 = 0 := by
    rintro ⟨x, y, z⟩ v ⟨-, -, hy, hz⟩ hq
    obtain rfl : y = 0 := hy
    rcases hz with hz | hz
    · obtain rfl : z = 0 := hz
      exact h₂.vertical_of_mem (Or.inl rfl) ((h.1.bottom_iff x v).1 hq)
    · obtain rfl : z = T.height := hz
      exact h₁.vertical_of_mem (Or.inr rfl) ((h.1.top_iff x v).1 hq)
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t, deriv (T.arc i) t) ∈ T.orientedCarrier :=
    fun i t ht => by simpa using T.toTangleB.mem_orientedCarrier_arc i ht one_pos
  exact ⟨hs, hs.hasVerticalEnds fun i => ⟨key _ _ (T.arc_zero_mem i) (hmem i 0 (by simp)),
    key _ _ (T.arc_one_mem i) (hmem i 1 (by simp))⟩, hb⟩

/-- Framed tangles with the same end points have the same end points beside another one. -/
theorem SameEnds.tensor (S : FramedTangleB a₁ c₁) {T : FramedTangleB a c} {T' : FramedTangleB a' c'}
    (hT : SameEnds T T') (h : S.height = T.height) (h' : S.height = T'.height) :
    SameEnds (S.tensor T h) (S.tensor T' h') := by
  have e := (FramedTangleB.isTensor_tensor S T h).1.2.2.2
  have e' := (FramedTangleB.isTensor_tensor S T' h').1.2.2.2
  have key : ∀ x z : ℝ, ∀ v, (∀ y, ((y, 0, z), v) ∈ T.orientedCarrier ↔
      ((y, 0, z), v) ∈ T'.orientedCarrier) → (((x, 0, z), v) ∈ (S.tensor T h).orientedCarrier ↔
        ((x, 0, z), v) ∈ (S.tensor T' h').orientedCarrier) := by
    intro x z v hv
    have hadd : ∀ {A : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}, ((x, 0, z), v) ∈
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (S.width, 0, 0), q.2)) '' A ↔
          ((x - S.width, 0, z), v) ∈ A := by
      intro A
      constructor
      · rintro ⟨⟨⟨x', y', z'⟩, v'⟩, hq, hq'⟩
        simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at hq'
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := hq'
        simpa using hq
      · exact fun hq => ⟨_, hq, by simp⟩
    rw [e, e', mem_union, mem_union, hadd, hadd, hv]
  refine ⟨congrArg (S.width + ·) hT.width, rfl, fun x v => key x 0 v fun y => hT.bot y v,
    fun x v => key x S.height v fun y => ?_⟩
  have := hT.top y v
  rwa [← h, ← h'] at this

/-- The union of translated sets. -/
theorem union_translates (A D E F : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) (r h : ℝ) :
    A ∪ (fun q => (q.1 + (0, 0, h), q.2)) '' (D ∪ (fun q => (q.1 + (r, 0, 0), q.2)) '' E ∪
      (fun q => (q.1 + (0, 0, 1), q.2)) '' F) =
    A ∪ (fun q => (q.1 + (0, 0, h), q.2)) '' (D ∪ (fun q => (q.1 + (0, 0, 1), q.2)) '' F) ∪
      (fun q => (q.1 + (r, 0, h), q.2)) '' E := by
  have e : (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (r, 0, h), q.2)) '' E =
      (fun q => (q.1 + (0, 0, h), q.2)) '' ((fun q => (q.1 + (r, 0, 0), q.2)) '' E) := by
    simp [image_image, add_assoc]
  rw [e]
  simp only [image_union]
  ac_rfl

/-- A product of members of two classes is a member of their composite. -/
theorem isMember_comp {u v w : List Bool} {f : FT.of u ⟶ FT.of v} {g : FT.of v ⟶ FT.of w}
    {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c}
    (hS : FT.IsMember f S) (hT : FT.IsMember g T) (h : T.IsProduct S U) :
    FT.IsMember (f ≫ g) U := by
  obtain ⟨hS, rfl⟩ := hS
  obtain ⟨hT, rfl⟩ := hT
  exact ⟨h.hasEnds hS hT, FramedHom.comp_mk hS hT h (h.hasEnds hS hT)⟩

/-- **Framed tangles placed in a larger framed tangle.**  Framed tangles `C i` of height `1` in the
same box, with the same plain ends, are members of the classes `t i`.  Beside the strands on `p`,
above `f` and below `g` these classes have members `T i` in one box with the same plain ends, which
consist of a fixed part and of `C i` moved by a fixed vector, the fixed part being outside the moved
open box.  At the levels of this box, the fixed part consists of the strands on `p`. -/
theorem exists_placed_slab {ι : Type*} [Nonempty ι] {n m : ι → ℕ}
    {C : ∀ i, FramedTangleB (n i) (m i)}
    {p x y v w : List Bool} {t : ι → (FT.of x ⟶ FT.of y)} (hC : ∀ i, FT.IsMember (t i) (C i))
    (hh : ∀ i, (C i).height = 1) (hp : ∀ i, IsPlain (C i)) (he : ∀ i j, SameEnds (C i) (C j))
    (f : FT.of v ⟶ FT.of p ⊗ FT.of x) (g : FT.of p ⊗ FT.of y ⟶ FT.of w) :
    ∃ (N M : ι → ℕ) (T : ∀ i, FramedTangleB (N i) (M i)) (u : ℝ × ℝ × ℝ)
      (A B : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))),
      (∀ i, FT.IsMember (f ≫ FT.of p ◁ t i ≫ g) (T i)) ∧ (∀ i, IsPlain (T i)) ∧
      (∀ i j, SameEnds (T i) (T j)) ∧
      (∀ i, (T i).orientedCarrier = A ∪ (fun q => (q.1 + u, q.2)) '' (C i).orientedCarrier) ∧
      (∀ i, (T i).framing = B ∪ (fun q => (q.1 + u, q.2)) '' (C i).framing) ∧
      (∀ i, ∀ z ∈ openBox (C i).width (C i).height, z + u ∈ openBox (T i).width (T i).height ∧
        z + u ∉ Prod.fst '' A ∧ z + u ∉ Prod.fst '' B) ∧
      u.1 = (FramedTangleB.strands p).width ∧ u.2.1 = 0 ∧ 0 < u.2.2 ∧
      (∀ i, (T i).width = u.1 + (C i).width ∧ u.2.2 + 1 < (T i).height) ∧
      ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), u.2.2 < q.1.2.2 → q.1.2.2 < u.2.2 + 1 →
        (q ∈ A ↔ (q.1 - (0, 0, u.2.2), q.2) ∈ (FramedTangleB.strands p).orientedCarrier) ∧
        (q ∈ B ↔ (q.1 - (0, 0, u.2.2), q.2) ∈ (FramedTangleB.strands p).framing) := by
  obtain ⟨_, _, F, hF⟩ := FramedHom.exists_isClassOf f
  obtain ⟨_, _, G, hG⟩ := FramedHom.exists_isClassOf g
  have i₀ : ι := Classical.arbitrary ι
  -- the tangles beside the strands
  have hS (i : ι) : (FramedTangleB.strands p).height = (C i).height := (hh i).symm
  let M (i : ι) := (FramedTangleB.strands p).tensor (C i) (hS i)
  have hM (i : ι) : (FramedTangleB.strands p).IsTensor (C i) (M i) :=
    FramedTangleB.isTensor_tensor _ _ (hS i)
  have hMe (i : ι) : (M i).HasEnds (p ++ x) (p ++ y) :=
    (hM i).hasEnds (FramedTangleB.strands_hasEnds p) (hC i).1
  have hMc (i : ι) : FramedHom.IsClassOf (FT.of p ◁ t i) (M i) := by
    obtain ⟨h1, h2⟩ := hC i
    refine ⟨hMe i, ?_⟩
    have := FramedHom.tensor_mk (FramedTangleB.strands_hasEnds p) h1 (hM i) (hMe i)
    rw [← this, ← h2]
    rfl
  have hMp (i : ι) : IsPlain (M i) := (isPlain_strands p).tensor (hp i) (hS i)
  have hMs (i j : ι) : SameEnds (M i) (M j) := (he i j).tensor _ (hS i) (hS j)
  -- the part above
  obtain ⟨S₁, _, _, _, iS₁, -, hS₁, hP₁, -, -⟩ := FramedTangleB.exists_isotopic_isProduct_upper
    (T₁ := G) (T₂ := M i₀) (hG.1.1.trans (hMe i₀).2.symm) (hMp i₀).straight (hMp i₀).vertical
    (hMp i₀).blackboard
  have hG₁ : FramedHom.IsClassOf g S₁ := hG.of_freeEndIsotopic iS₁.freeEndIsotopic
  have hS₁' : IsPlain S₁ := ⟨hS₁.1, hS₁.2.1, hS₁.2.2⟩
  choose N₁ M₁ U hUs hUb hU using fun i => FramedTangleB.exists_isProduct (T₁ := S₁) (T₂ := M i)
    (hP₁.1.width_eq.trans (hMs i₀ i).width) (fun x v => (hP₁.1.ends_iff x v).trans
      ((hMs i₀ i).top x v)) hS₁.1 (hMp i).straight hS₁.2.2 (hMp i).blackboard
  have hUp (i : ι) : IsPlain (U i) := hS₁'.of_isProduct (hMp i) (hU i) (hUs i) (hUb i)
  -- the part below
  obtain ⟨S₂, _, _, _, iS₂, -, hS₂, hP₂, -, -⟩ := FramedTangleB.exists_isotopic_isProduct_lower
    (T₁ := M i₀) (T₂ := F) ((hMe i₀).1.trans hF.1.2.symm) (hMp i₀).straight (hMp i₀).vertical
    (hMp i₀).blackboard
  have hF₂ : FramedHom.IsClassOf f S₂ := hF.of_freeEndIsotopic iS₂.freeEndIsotopic
  have hS₂' : IsPlain S₂ := ⟨hS₂.1, hS₂.2.1, hS₂.2.2⟩
  choose N₂ M₂ T hTs hTb hT using fun i => FramedTangleB.exists_isProduct (T₁ := U i) (T₂ := S₂)
    ((hU i).1.width_right.trans ((hMs i i₀).width.trans hP₂.1.width_eq))
    (fun x v => ((hU i).1.bottom_iff x v).trans
      (((hMs i i₀).bot x v).trans (hP₂.1.ends_iff x v))) (hUs i) hS₂.1 (hUb i) hS₂.2.2
  have hTp (i : ι) : IsPlain (T i) := (hUp i).of_isProduct hS₂' (hT i) (hTs i) (hTb i)
  have hTw (i : ι) : (T i).width = (FramedTangleB.strands p).width + (C i).width :=
    (hT i).1.width_left.trans (hU i).1.width_right
  have hTh (i : ι) : (T i).height = S₁.height + 1 + S₂.height :=
    (hT i).1.height_eq.trans (congrArg (· + S₂.height) (hU i).1.height_eq)
  have hb : ∀ {k l : ℕ} (X : TangleB k l) {q : ℝ × ℝ × ℝ}, q ∈ X.carrier →
      q.1 < X.width ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ X.height := by
    intro k l X q hq
    rw [← X.image_fst_orientedCarrier] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    exact ⟨(X.fst_mem_Ioo_of_mem_orientedCarrier hq).2,
      (X.snd_snd_mem_Icc_of_mem_orientedCarrier hq).1,
      (X.snd_snd_mem_Icc_of_mem_orientedCarrier hq).2⟩
  have ho : ∀ {k l : ℕ} (X : TangleB k l), ∀ q ∈ X.orientedCarrier, q.1 ∈ X.carrier :=
    fun X q hq => X.image_fst_orientedCarrier ▸ mem_image_of_mem _ hq
  refine ⟨N₂, M₂, T, ((FramedTangleB.strands p).width, 0, S₂.height),
    S₂.orientedCarrier ∪ (fun q => (q.1 + (0, 0, S₂.height), q.2)) ''
      ((FramedTangleB.strands p).orientedCarrier ∪
        (fun q => (q.1 + (0, 0, 1), q.2)) '' S₁.orientedCarrier),
    S₂.framing ∪ (fun q => (q.1 + (0, 0, S₂.height), q.2)) ''
      ((FramedTangleB.strands p).framing ∪ (fun q => (q.1 + (0, 0, 1), q.2)) '' S₁.framing),
    fun i => ?_, hTp, fun i j => ⟨?_, (hTh i).trans (hTh j).symm, fun x v => ?_, fun x v => ?_⟩,
    fun i => ?_, fun i => ?_, fun i z hz => ?_, rfl, rfl, S₂.height_pos,
    fun i => ⟨hTw i, (hTh i).symm ▸ by linarith [S₁.height_pos]⟩, fun q hq hq' => ?_⟩
  · have h1 : FT.IsMember (FT.of p ◁ t i ≫ g) (U i) := isMember_comp (hMc i) hG₁ (hU i)
    exact isMember_comp hF₂ h1 (hT i)
  · rw [hTw, hTw, (he i j).width]
  · exact ((hT i).1.bottom_iff x v).trans ((hT j).1.bottom_iff x v).symm
  · exact (((hT i).1.top_iff x v).trans ((hU i).1.top_iff x v)).trans
      (((hT j).1.top_iff x v).trans ((hU j).1.top_iff x v)).symm
  · rw [(hT i).1.orientedCarrier_eq_union, (hU i).1.orientedCarrier_eq_union, (hM i).1.2.2.2]
    exact union_translates _ _ _ _ _ _
  · rw [(hT i).2, (hU i).2, (hM i).2]
    exact union_translates _ _ _ _ _ _
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
    rw [hh] at h6
    have hw := (FramedTangleB.strands p).width_pos
    have hS₁h := S₁.height_pos
    have hS₂h := S₂.height_pos
    have key : ∀ K₁ K₂ K₃ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)), (∀ q ∈ K₁, q.1 ∈ S₂.carrier) →
        (∀ q ∈ K₂, q.1 ∈ (FramedTangleB.strands p).carrier) → (∀ q ∈ K₃, q.1 ∈ S₁.carrier) →
        z + ((FramedTangleB.strands p).width, 0, S₂.height) ∉ Prod.fst ''
          (K₁ ∪ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, S₂.height), q.2)) ''
            (K₂ ∪ (fun q => (q.1 + (0, 0, 1), q.2)) '' K₃)) := by
      rintro K₁ K₂ K₃ hK₁ hK₂ hK₃ ⟨_, hq | ⟨_, hq | ⟨q, hq, rfl⟩, rfl⟩, e⟩
      · have h7 := (hb _ (hK₁ _ hq)).2.2
        rw [e] at h7
        simp only [Prod.snd_add] at h7
        linarith
      · have h7 := (hb _ (hK₂ _ hq)).1
        have h8 := congrArg Prod.fst e
        simp only [Prod.fst_add, add_zero] at h8
        linarith
      · have h7 := (hb _ (hK₃ _ hq)).2.1
        have h8 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e
        simp only [Prod.snd_add] at h8
        linarith
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · show 0 < z.1 + _
      linarith
    · show z.1 + _ < (T i).width
      rw [hTw]
      linarith
    · show -1 < z.2.1 + 0
      linarith
    · show z.2.1 + 0 < 1
      linarith
    · show 0 < z.2.2 + S₂.height
      linarith
    · show z.2.2 + S₂.height < (T i).height
      rw [hTh]
      linarith
    · exact key _ _ _ (ho _) (ho _) (ho _)
    · exact key _ _ _ (fun _ => S₂.fst_mem_carrier_of_mem_framing)
        (fun _ => (FramedTangleB.strands p).fst_mem_carrier_of_mem_framing)
        fun _ => S₁.fst_mem_carrier_of_mem_framing
  · have key : ∀ K₁ K₂ K₃ : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)), (∀ q ∈ K₁, q.1 ∈ S₂.carrier) →
        (∀ q ∈ K₃, q.1 ∈ S₁.carrier) →
        (q ∈ K₁ ∪ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, S₂.height), q.2)) ''
          (K₂ ∪ (fun q => (q.1 + (0, 0, 1), q.2)) '' K₃) ↔
            (q.1 - (0, 0, S₂.height), q.2) ∈ K₂) := by
      intro K₁ K₂ K₃ hK₁ hK₃
      constructor
      · rintro (h | ⟨_, h | ⟨r, hr, rfl⟩, rfl⟩)
        · exact absurd (hb _ (hK₁ _ h)).2.2 (not_le.2 hq)
        · simpa using h
        · have h7 := (hb _ (hK₃ _ hr)).2.1
          simp only [Prod.snd_add] at hq'
          linarith
      · exact fun h => Or.inr ⟨_, Or.inl h, by simp⟩
    exact ⟨key _ _ _ (ho _) (ho _), key _ _ _ (fun _ => S₂.fst_mem_carrier_of_mem_framing)
      fun _ => S₁.fst_mem_carrier_of_mem_framing⟩

/-- **Framed tangles placed in a larger framed tangle.**  Framed tangles `C i` of height `1` in the
same box, with the same plain ends, are members of the classes `t i`.  Beside the strands on `p`,
above `f` and below `g` these classes have members `T i` in one box with the same plain ends, which
consist of a fixed part and of `C i` moved by a fixed vector, the fixed part being outside the moved
open box. -/
theorem exists_placed {ι : Type*} [Nonempty ι] {n m : ι → ℕ} {C : ∀ i, FramedTangleB (n i) (m i)}
    {p x y v w : List Bool} {t : ι → (FT.of x ⟶ FT.of y)} (hC : ∀ i, FT.IsMember (t i) (C i))
    (hh : ∀ i, (C i).height = 1) (hp : ∀ i, IsPlain (C i)) (he : ∀ i j, SameEnds (C i) (C j))
    (f : FT.of v ⟶ FT.of p ⊗ FT.of x) (g : FT.of p ⊗ FT.of y ⟶ FT.of w) :
    ∃ (N M : ι → ℕ) (T : ∀ i, FramedTangleB (N i) (M i)) (u : ℝ × ℝ × ℝ)
      (A B : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))),
      (∀ i, FT.IsMember (f ≫ FT.of p ◁ t i ≫ g) (T i)) ∧ (∀ i, IsPlain (T i)) ∧
      (∀ i j, SameEnds (T i) (T j)) ∧
      (∀ i, (T i).orientedCarrier = A ∪ (fun q => (q.1 + u, q.2)) '' (C i).orientedCarrier) ∧
      (∀ i, (T i).framing = B ∪ (fun q => (q.1 + u, q.2)) '' (C i).framing) ∧
      ∀ i, ∀ z ∈ openBox (C i).width (C i).height, z + u ∈ openBox (T i).width (T i).height ∧
        z + u ∉ Prod.fst '' A ∧ z + u ∉ Prod.fst '' B := by
  obtain ⟨N, M, T, u, A, B, h1, h2, h3, h4, h5, h6, -⟩ := exists_placed_slab hC hh hp he f g
  exact ⟨N, M, T, u, A, B, h1, h2, h3, h4, h5, h6⟩

end FurtherTheorems.SLnInjective
