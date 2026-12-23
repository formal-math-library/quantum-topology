/-
Complete families on a part between walls, which are given near the faces of their parameters.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Corners
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Faces
import Canon.Lemmas.FurtherProofs.SingularCube.FaceCorners

/-!
# Complete families with given faces

The parameters of the equations on a part between walls tend to infinity along finitely many faces.
If families are given near the faces and coincide at the corners, then they are parts of one
complete family.

## Main definition

* `FurtherProofs.Orbifold.WallPart.HasFace X c f p`: near a face families satisfy `p`.

## Main results

* `FurtherProofs.Orbifold.WallPart.Neck.Joins.congr`: data which coincide with joined data.
* `FurtherProofs.Orbifold.WallPart.Neck.hasFace`: the faces at necks.
* `FurtherProofs.Orbifold.WallPart.Neck.IsJoinedAlong.hasDimensionsAlong_comap`: the dimensions
  there.
* `FurtherProofs.Orbifold.WallPart.exists_isComplete_of_hasFace`: **complete families with given
  faces**.
* `FurtherProofs.Orbifold.WallPart.Neck.exists_coincidesAt_of_isFace`: corners, if the parameters
  are times of events.
-/

open scoped Manifold ContDiff
open Manifold Filter
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.SingularCube (IsCut IsFace contDiff_faceTime faceMap faceMap_add_const faceTime
  faceTime_add_const faceTime_faceMap part_apply_of_mem)

namespace FurtherProofs.Orbifold.WallPart

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c c' : ℝ} {S : Slab r}

section Faces

variable {κ κ₁ κ₂ κ' κ'' : Type} {N : κ → SliceDatum (𝓡 3)} {N₁ : κ₁ → SliceDatum (𝓡 3)}
  {N₂ : κ₂ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r} {w₁ : ∀ k, Wall F (N₁ k) r}
  {w₂ : ∀ k, Wall F (N₂ k) r} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {X : WallPart w ε}
  {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂} {K : SliceDatum (𝓡 3)} {u : Wall F K r}
  {N' : κ' → SliceDatum (𝓡 3)} {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {ε'' : κ'' → ℝ}
  {i : κ' ⊕ κ'' ≃ κ} {i₁ : Unit ⊕ κ' ≃ κ₁} {i₂ : Unit ⊕ κ'' ≃ κ₂} {Λ Λ' Λ'' : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']

/-- Data which coincide with joined data are joined. -/
theorem Neck.Joins.congr {n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂} {t : ℝ} {P : Family X.bundle Λ}
    {l : Λ} {P' : Family Y.bundle Λ'} {l' : Λ'} {P'' : Family Z.bundle Λ''} {l'' : Λ''}
    (h : n.Joins S t P l P' l' P'' l'') {Λ₁ : Type} [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁]
    {Q : Family X.bundle Λ₁} {m : Λ₁} (hQ : Q.CoincidesAt m P l) :
    n.Joins S t Q m P' l' P'' l'' := by
  obtain ⟨q, h1, h2, h3⟩ := h
  refine ⟨q, h1, (congrArg n.metric.relative hQ.1).trans h2, fun A hA => ?_⟩
  rw [← h3 A hA, ← n.metric.components_components_inv A, Family.term_stretch, Family.term_stretch,
    hQ.2 _ ((QuaternionBundle.isConnection_components _ _).1
      ((n.metric.components_components_inv A).symm ▸ hA))]

/-- A change far away from the face does no harm. -/
theorem Neck.IsJoinedAlong.congr {n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂} {P Q : Family X.bundle Λ}
    {P' : Family Y.bundle Λ'} {P'' : Family Z.bundle Λ''} {e : ((Λ' × Λ'') × ℝ) ≃L[ℝ] Λ}
    {g : Λ' × Λ'' → ℝ} (h : n.IsJoinedAlong S P P' P'' e g)
    (hQ : ∃ a, ∀ l, a ≤ faceTime e g l → Q.CoincidesAt l P l) :
    n.IsJoinedAlong S Q P' P'' e g := by
  obtain ⟨t₀, h⟩ := h
  obtain ⟨a, hQ⟩ := hQ
  exact ⟨max t₀ a, fun t ht l' l'' => Joins.congr (n := n) (h t ((le_max_left _ _).trans ht) l' l'')
    (hQ _ (((le_max_right _ _).trans ht).trans_eq (faceTime_faceMap e _).symm))⟩

variable [Finite κ]

omit [T2Space M] in
/-- Complete families are cylindrical at all later times. -/
theorem IsComplete.mono {P : Family X.bundle Λ} (h : X.IsComplete P c) (hc : c ≤ c') :
    X.IsComplete P c' :=
  ⟨h.isIn, h.isCylindricalAfter.mono hc, h.isComplete⟩

/-- **A face** of the families on a part, near which the function `f` is large.  There they satisfy
the condition `p`, and they look complete. -/
structure HasFace (X : WallPart w ε) (c : ℝ) (f : Λ → ℝ) (p : Family X.bundle Λ → Prop) :
    Prop where
  continuous : Continuous f
  exists_family : ∃ P, P.IsIn X.ends X.late X.data ∧ P.IsCylindricalAfter X.ends c ∧
    P.IsCompleteAlong X.ends (comap f atTop) ∧ p P
  congr {P P' : Family X.bundle Λ} : p P → (∃ a, ∀ l, a ≤ f l → P'.CoincidesAt l P l) → p P'

/-- **The face at a neck** between two smaller parts with complete families. -/
theorem Neck.hasFace [Finite κ₁] [Finite κ₂] [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Λ'']
    (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (hK : K.IsMorse) (hN : ∀ k, (N k).IsMorse) (hc : 2 ≤ c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower)
    (hS' : S.upper + c ≤ 2 * r) {P' : Family Y.bundle Λ'} (hP' : Y.IsComplete P' c)
    {P'' : Family Z.bundle Λ''} (hP'' : Z.IsComplete P'' c) (e : ((Λ' × Λ'') × ℝ) ≃L[ℝ] Λ)
    {g : Λ' × Λ'' → ℝ} (hg : ContDiff ℝ ∞ g) :
    X.HasFace (c + 5) (faceTime e g) fun P => n.IsJoinedAlong S P P' P'' e g := by
  have hX (k : κ) : (X.ends.toEnd k).IsSliceTermAfter X.late.toFun c :=
    fun A hA t y ht => X.isSliceTermAfter k A hA t y (hc.trans_lt ht)
  obtain ⟨P, h1, h2, h3⟩ := n.exists_isJoinedAlong S hK (by linarith) hr hS hS' hX hP'.isIn
    hP'.isCylindricalAfter hP''.isIn hP''.isCylindricalAfter e hg
  exact ⟨(contDiff_faceTime e hg).continuous, ⟨P, h1, h2, h3.isCompleteAlong hM hK hN (by linarith)
    hr hS hS' hX h1.toIsOver hg hP' hP'', h3⟩, fun h hP => h.congr hP⟩

/-- **The dimensions near a face** at a neck are larger by one than those on one side, if the family
on the other side is complete. -/
theorem Neck.IsJoinedAlong.hasDimensionsAlong_comap [Finite κ₁] [Finite κ₂] [FiniteDimensional ℝ Λ']
    [FiniteDimensional ℝ Λ''] {n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂} {P : Family X.bundle Λ}
    {P' : Family Y.bundle Λ'} {P'' : Family Z.bundle Λ''} {e : ((Λ' × Λ'') × ℝ) ≃L[ℝ] Λ}
    {g : Λ' × Λ'' → ℝ} (h : n.IsJoinedAlong S P P' P'' e g)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hK : K.IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hN₂ : ∀ k, (N₂ k).IsMorse) (hc : 2 ≤ c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower)
    (hS' : S.upper + c ≤ 2 * r) (hg : ContDiff ℝ ∞ g) (hP : P.IsOver X.ends X.late)
    (hP' : Y.IsComplete P' c) {m : ℤ} (hm : P'.HasDimensionsAlong Y.ends ⊤ m)
    (hP'' : Z.IsComplete P'' c) :
    P.HasDimensionsAlong X.ends (comap (faceTime e g) atTop) (m + 1) := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) Z.part
  have h1 := h.hasDimensionsAlong hM hK hN (by linarith) hr hS hS'
    (fun k A hA t y ht => X.isSliceTermAfter k A hA t y (hc.trans_lt ht)) hP hg hP'.isIn
    hP'.isCylindricalAfter hP''.isIn hP''.isCylindricalAfter hm
    (hP''.isComplete.hasDimensionsAlong_top (hM.hasIndexStep.openPart _) hN₂
      hP''.isIn.toIsCylindrical Z.exists_time_pos)
  simpa [prod_top] using h1

/-- **Complete families with given faces.**  The parameters tend to infinity along finitely many
faces, and where two of them meet, the families near both coincide. -/
theorem exists_isComplete_of_hasFace [FiniteDimensional ℝ Λ] (hN : ∀ k, (N k).IsMorse)
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣) (hc : 2 ≤ c)
    {β : Type} [Finite β] {f : β → Λ → ℝ} {p : β → Family X.bundle Λ → Prop}
    (h : ∀ b, X.HasFace c (f b) (p b)) (hΛ : cocompact Λ ≤ ⨆ b, comap (f b) atTop)
    (hp : ∀ b b' P P', b ≠ b' → p b P → p b' P' →
      ∃ a, ∀ l, a ≤ f b l → a ≤ f b' l → P.CoincidesAt l P' l) :
    ∃ P, X.IsComplete P (c + 2) ∧ ∀ b, p b P := by
  choose P h1 h2 h3 h4 using fun b => (h b).exists_family
  have h5 : ∀ᶠ a in atTop, ∀ b b' l, a ≤ f b l → a ≤ f b' l → (P b).CoincidesAt l (P b') l :=
    eventually_all.2 fun b => eventually_all.2 fun b' => by
      rcases eq_or_ne b b' with rfl | hb
      · exact .of_forall fun a l _ _ => ⟨rfl, fun _ _ => rfl⟩
      · obtain ⟨a, ha⟩ := hp b b' _ _ hb (h4 b) (h4 b')
        filter_upwards [eventually_ge_atTop a] with a' ha' l hl hl' using
          ha l (ha'.trans hl) (ha'.trans hl')
  obtain ⟨a, h5⟩ := h5.exists
  obtain ⟨Q, hQ, a', hQ'⟩ := exists_isComplete (by linarith)
    (fun k A hA t y ht => X.isSliceTermAfter k A hA t y (hc.trans_lt ht)) hN h𝓣 h1 h2
    (fun b => (h b).continuous) hΛ h3 h5
  exact ⟨Q, hQ, fun b => (h b).congr (h4 b) ⟨a', hQ' b⟩⟩

end Faces

section Corners

variable {κ κ₁₂ κ₂₃ κ₁ κ₂ κ₃ : Type} {N : κ → SliceDatum (𝓡 3)}
  {N₁₂ : κ₁₂ → SliceDatum (𝓡 3)} {N₂₃ : κ₂₃ → SliceDatum (𝓡 3)} {N₁ : κ₁ → SliceDatum (𝓡 3)}
  {N₂ : κ₂ → SliceDatum (𝓡 3)} {N₃ : κ₃ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
  {w₁₂ : ∀ k, Wall F (N₁₂ k) r} {w₂₃ : ∀ k, Wall F (N₂₃ k) r} {w₁ : ∀ k, Wall F (N₁ k) r}
  {w₂ : ∀ k, Wall F (N₂ k) r} {w₃ : ∀ k, Wall F (N₃ k) r} {ε : κ → ℝ} {ε₁₂ : κ₁₂ → ℝ}
  {ε₂₃ : κ₂₃ → ℝ} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {ε₃ : κ₃ → ℝ} {X : WallPart w ε}
  {X₁₂ : WallPart w₁₂ ε₁₂} {X₂₃ : WallPart w₂₃ ε₂₃} {X₁ : WallPart w₁ ε₁} {X₂ : WallPart w₂ ε₂}
  {X₃ : WallPart w₃ ε₃} {K K' : SliceDatum (𝓡 3)} {u : Wall F K r} {v : Wall F K' r}
  {η₁ η₂ η₃ η₄ η₅ η₆ η₇ η₈ : Type} {L₁ : η₁ → SliceDatum (𝓡 3)} {L₂ : η₂ → SliceDatum (𝓡 3)}
  {L₃ : η₃ → SliceDatum (𝓡 3)} {L₄ : η₄ → SliceDatum (𝓡 3)} {L₅ : η₅ → SliceDatum (𝓡 3)}
  {L₆ : η₆ → SliceDatum (𝓡 3)} {L₇ : η₇ → SliceDatum (𝓡 3)} {L₈ : η₈ → SliceDatum (𝓡 3)}
  {δ₁ : η₁ → ℝ} {δ₂ : η₂ → ℝ} {δ₃ : η₃ → ℝ} {δ₄ : η₄ → ℝ} {δ₅ : η₅ → ℝ} {δ₆ : η₆ → ℝ} {δ₇ : η₇ → ℝ}
  {δ₈ : η₈ → ℝ} {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃} {E : Type} [Fintype E] [DecidableEq E]
  {α α' β β' γ : Finset E} {R R₁₂ R₂₃ R₁ R₂ R₃ : Submodule ℝ (E → ℝ)} {P P' : Family X.bundle R}
  {P₁₂ : Family X₁₂.bundle R₁₂} {P₂₃ : Family X₂₃.bundle R₂₃} {P₁ : Family X₁.bundle R₁}
  {P₂ : Family X₂.bundle R₂} {P₃ : Family X₃.bundle R₃}

/-- **Corners between two walls which follow each other**, if the parameters are times of events
and the necks are shorter than the gaps by a constant. -/
theorem Neck.exists_coincidesAt_of_isFace {A : X.Neck X₁₂ X₃ v L₁ L₂ δ₁ δ₂ a₁ a₂ a₃}
    {B : X₁₂.Neck X₁ X₂ u L₃ L₄ δ₃ δ₄ b₁ b₂ b₃} {C : X.Neck X₁ X₂₃ u L₅ L₆ δ₅ δ₆ c₁ c₂ c₃}
    {D : X₂₃.Neck X₂ X₃ v L₇ L₈ δ₇ δ₈ d₁ d₂ d₃} (huv : u.AreApart v 1 1)
    {e : ((R₁ × R₂₃) × ℝ) ≃L[ℝ] R} {g : R₁ × R₂₃ → ℝ} {d : ℝ} (hd : 0 ≤ d)
    (h : C.IsJoinedAlong S P P₁ P₂₃ e fun l => g l + d)
    {e₂₃ : ((R₂ × R₃) × ℝ) ≃L[ℝ] R₂₃} {g₂₃ : R₂ × R₃ → ℝ}
    (h₂₃ : D.IsJoinedAlong S P₂₃ P₂ P₃ e₂₃ fun l => g₂₃ l + d) {e' : ((R₁₂ × R₃) × ℝ) ≃L[ℝ] R}
    {g' : R₁₂ × R₃ → ℝ} (h' : A.IsJoinedAlong S P' P₁₂ P₃ e' fun l => g' l + d)
    {e₁₂ : ((R₁ × R₂) × ℝ) ≃L[ℝ] R₁₂} {g₁₂ : R₁ × R₂ → ℝ}
    (h₁₂ : B.IsJoinedAlong S P₁₂ P₁ P₂ e₁₂ fun l => g₁₂ l + d) (hc : 0 ≤ c) (hcr : c < r)
    (hP₂ : P₂.IsCylindricalAfter X₂.ends c) (k : IsFace α β' id e g) (k₂₃ : IsFace β γ id e₂₃ g₂₃)
    (k' : IsFace α' γ id e' g') (k₁₂ : IsFace α β id e₁₂ g₁₂) (hα : IsCut α β α')
    (hγ : IsCut β γ β') :
    ∃ a, ∀ l, a ≤ faceTime e (fun l => g l + d) l → a ≤ faceTime e' (fun l => g' l + d) l →
      P.CoincidesAt l P' l :=
  exists_coincidesAt_of_row huv h h₂₃ h' h₁₂ hc hcr hP₂ (a := 2) fun _ ht ht' => by
    rw [faceTime_add_const] at ht ht'
    simp only [faceTime_add_const, faceMap_add_const]
    exact k.exists_corner k' k₁₂ k₂₃ hα.nonempty_left hα.nonempty_right hγ.nonempty_right
      hα.union_eq hγ.union_eq (by linarith) (by linarith)
      ⟨_, fun _ hi => (part_apply_of_mem _ hi).trans (sub_eq_add_neg _ _)⟩
      ⟨_, fun _ hi => (part_apply_of_mem _ hi).trans (sub_eq_add_neg _ _)⟩

end Corners

end FurtherProofs.Orbifold.WallPart
