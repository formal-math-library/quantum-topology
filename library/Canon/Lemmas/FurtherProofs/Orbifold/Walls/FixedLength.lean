/-
Families on a part between walls which have a neck of fixed length.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Lines

/-!
# Necks of fixed length

A wall inside of a part between walls is a neck, which is long but does not become longer.  Families
of equations on both sides are parts of one family.  If one of them has another neck which becomes
longer and longer along some parameters, then the joined family has it, too.

## Main results

* `FurtherProofs.Orbifold.WallPart.Neck.eventually_exists_joins`: joined families.
* `FurtherProofs.Orbifold.WallPart.Neck.eventually_joins_of_row`: two walls which follow each
  other.
* `FurtherProofs.Orbifold.WallPart.Neck.eventually_exists_end`: families over the line.
-/

open scoped Manifold ContDiff
open Manifold Filter Set Module
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.SingularCube (contDiff_faceMap faceMap faceTime)

noncomputable section

namespace FurtherProofs.Orbifold.WallPart

open QuaternionBundle.Ends

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r c t : ℝ} {S : Slab r}

section Long

variable {κ κ₁ κ₂ κ' κ'' : Type} [Finite κ] {N : κ → SliceDatum (𝓡 3)}
  {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)} {w : ∀ k, Wall F (N k) r}
  {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ}
  {ε₂ : κ₂ → ℝ} {X : WallPart w ε} {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂} {K : SliceDatum (𝓡 3)}
  {u : Wall F K r} {N' : κ' → SliceDatum (𝓡 3)} {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ}
  {ε'' : κ'' → ℝ} {i : κ' ⊕ κ'' ≃ κ} {i₁ : Unit ⊕ κ' ≃ κ₁} {i₂ : Unit ⊕ κ'' ≃ κ₂}
  (n : X.Neck Y Z u N' N'' ε' ε'' i i₁ i₂) {Λ : Type} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {P' : Family Y.bundle Λ} {P'' : Family Z.bundle Unit}

/-- **A neck of fixed length.**  If it is long, almost complete families on its halves are parts of
one family, whose solutions are regular up to the dimension zero.  Those of this dimension lie over
those of the first half. -/
theorem Neck.eventually_exists_joins [Finite κ₁] [Finite κ₂] [FiniteDimensional ℝ Λ]
    (S : Slab r) (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (hK : K.IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hc : 2 ≤ c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower) (hS' : S.upper + c ≤ 2 * r)
    (hP' : Y.IsAlmostComplete P' c) (hP'' : Z.IsAlmostComplete P'' c) {U : Set Λ}
    (hU : P'.IsRegularOver Y.ends (fun _ _ => ()) U 0)
    (hU' : P'.HasDimensionsAlong Y.ends (𝓟 Uᶜ) 1) :
    ∀ᶠ t in atTop, ∃ P : Family X.bundle Λ, P.IsIn X.ends X.late X.data ∧
      P.IsCylindricalAfter X.ends (c + 5) ∧ (∀ l, n.Joins S t P l P' l P'' ()) ∧
      (∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ X.ends.withLimits x} 0) ∧
      ∀ l ∉ U, P.HasDimensionsFrom X.ends {l} 1 := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) Z.part
  have (k : κ) := (hN k).connectedSpace
  have := hK.connectedSpace
  have : Finite (κ' ⊕ κ'') := .of_equiv _ i.symm
  have : Finite κ' := .sum_left κ''
  have : Finite κ'' := .sum_right κ'
  have hN' (k) : (Sum.elim N' N'' k).IsMorse := n.isReindexed_outerEnds.slice_eq k ▸ hN _
  have hl := n.isReindexed_leftEnds
  have hr' := n.isReindexed_rightEnds
  have hX (k : κ) : (X.ends.toEnd k).IsSliceTermAfter X.late.toFun c :=
    fun A hA t y ht => X.isSliceTermAfter k A hA t y (hc.trans_lt ht)
  obtain ⟨P, hP, hPc, t₀, h⟩ := n.exists_isJoinedAlong S hK (by linarith) hr hS hS' hX hP'.isIn
    hP'.isCylindricalAfter hP''.isIn hP''.isCylindricalAfter (.refl ℝ _) (g := fun _ => 0)
    contDiff_const
  have h0 (t) : ContDiff ℝ ∞ fun l : Λ =>
      faceMap (.refl ℝ ((Λ × Unit) × ℝ)) (fun _ => 0) t (l, ()) :=
    (contDiff_faceMap _ contDiff_const t).comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨U'', hU''₀, hU'', g2⟩ := (hr'.isAlmostComplete hP''.isAlmostComplete).exists_isRegularOver
    (hM.hasIndexStep.openPart _) (Sum.rec (fun _ => hK) fun k => hN' (.inr k))
    (hr'.isCylindrical hP''.isIn.toIsCylindrical) (by rw [hr'.time_eq]; exact Z.exists_time_pos)
    isCompact_univ
  have h1 := n.joinsEnds.eventually_isRegularTo contDiff_const (fun _ => hK) (fun k => hN' (.inl k))
    (fun k => hN' (.inr k)) (hM.hasIndexStep.openPart _) (hM.hasIndexStep.openPart _)
    (by rw [hl.time_eq]; exact Y.exists_time_pos) (by rw [hr'.time_eq]; exact Z.exists_time_pos)
    n.canBeJoined
    (fun l x hx => eq_one_of_mem_layeredData (hP'.isIn.mem l).1 (hl.time_eq ▸ hx))
    (fun l x hx => eq_one_of_mem_layeredData (hP''.isIn.mem l).1 (hr'.time_eq ▸ hx)) one_pos
    n.hasOuterEnds n.isReindexed_outerEnds hN X.isLateTerm.le_time X.isLateTerm.isLocalOver hX
    hP.toIsOver
    (hl.isCylindrical hP'.isIn.toIsCylindrical) (hl.isAlmostComplete hP'.isAlmostComplete)
    (hr'.isCylindrical hP''.isIn.toIsCylindrical) (hr'.isAlmostComplete hP''.isAlmostComplete)
    (a := t₀) (fun t ht hat l' l'' => (h t hat l' l'').isJoinedAt_lengthened ht (by linarith) hr hS
      hS' (hl.isCylindricalAfter hP'.isCylindricalAfter)
      (hr'.isCylindricalAfter hP''.isCylindricalAfter)) (hl.isRegularOver hU) hU''
      (hl.hasDimensionsAlong hU') g2
  filter_upwards [eventually_ge_atTop t₀, h1] with t ht h1
  have hPt := hP.comp (h0 t)
  refine ⟨P.comp (h0 t), hPt, ⟨fun l => hPc.isStraight _, hPc.time_le, hPc.isSliceTermAfter,
    hPc.isLocalOver, hPc.isLocalOver_localTerm⟩, fun l => h t ht l (), fun x z hz => ?_,
      fun l hl => Family.hasDimensionsFrom_of_single hN ⟨fun _ => hPt.isStraight l,
        hPt.isAdapted, hPt.exists_isLocalOver⟩ ?_⟩
  · have h2 := Family.isRegularTo_of_comp (fun k => (hN k).isRegular) (P := P.comp (h0 t))
      hPt.toIsCylindrical (contDiff_fst (E := Λ) (F := Unit)) (l := (z.1, ())) (x := x)
      (k := 0) ((h1.1 x).mono fun z hz => hz.1) z ⟨hz.1, hz.2, rfl⟩
    refine fun L hL hF hd => h2 L hL hF (hd.trans_eq ?_)
    rw [finrank_prod, finrank_zero_of_subsingleton (M := Unit), add_zero, zero_add, sub_self]
  · have h2 := h1.2 (l, ()) fun h => hl h.1
    rwa [finrank_prod, finrank_zero_of_subsingleton (M := Unit), add_zero] at h2

end Long

variable {κ κ₁₂ κ₂₃ κ₁ κ₂ κ₃ : Type} [Finite κ] {N : κ → SliceDatum (𝓡 3)}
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
  {δ₈ : η₈ → ℝ} {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃} {Λ Λ₁₂ : Type} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ₁₂] [NormedSpace ℝ Λ₁₂] {P : Family X.bundle Λ}
  {P₁ : Family X₁.bundle Unit} {P₂ : Family X₂.bundle Unit} {P₃ : Family X₃.bundle Unit}
  {P₁₂ : Family X₁₂.bundle Λ₁₂} {P₂₃ : Family X₂₃.bundle Unit}

/-- **A neck of fixed length after a wall** along which the families are joined. -/
theorem Neck.eventually_joins_of_row [Finite κ₁] [Finite κ₂₃]
    {A : X.Neck X₁₂ X₃ v L₁ L₂ δ₁ δ₂ a₁ a₂ a₃}
    {B : X₁₂.Neck X₁ X₂ u L₃ L₄ δ₃ δ₄ b₁ b₂ b₃} {C : X.Neck X₁ X₂₃ u L₅ L₆ δ₅ δ₆ c₁ c₂ c₃}
    {D : X₂₃.Neck X₂ X₃ v L₇ L₈ δ₇ δ₈ d₁ d₂ d₃} (huv : u.AreApart v 1 1) (hK : K.IsMorse)
    (hc : 2 ≤ c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower) (hS' : S.upper + c ≤ 2 * r)
    (hP₁ : X₁.IsAlmostComplete P₁ c) (hP₂ : P₂.IsCylindricalAfter X₂.ends c)
    (hP₂₃ : X₂₃.IsAlmostComplete P₂₃ c) {m : ℝ → Λ} {m' : ℝ → Λ₁₂}
    (h₁₂ : ∀ᶠ s in atTop, B.Joins S s P₁₂ (m' s) P₁ () P₂ ()) (ht : 0 ≤ t)
    (h : ∀ s, A.Joins S t P (m s) P₁₂ (m' s) P₃ ()) (h₂₃ : D.Joins S t P₂₃ () P₂ () P₃ ()) :
    ∀ᶠ s in atTop, C.Joins S s P (m s) P₁ () P₂₃ () := by
  obtain ⟨P', -, -, t₀, hj⟩ := C.exists_isJoinedAlong S hK (by linarith) hr hS hS'
    (fun k A hA t y ht => X.isSliceTermAfter k A hA t y (hc.trans_lt ht)) hP₁.isIn
    hP₁.isCylindricalAfter hP₂₃.isIn hP₂₃.isCylindricalAfter
    (.refl ℝ ((Unit × Unit) × ℝ)) (g := fun _ => 0) contDiff_const
  filter_upwards [h₁₂, eventually_ge_atTop 0, eventually_ge_atTop t₀] with s h1 hs hs'
  have h2 := hj s hs' () ()
  exact Joins.congr (n := C) h2
    (A.coincidesAt_of_row B C D huv hs ht h2 h₂₃ (h s) h1 (by linarith) (by linarith) hP₂).symm

/-- **A neck of fixed length after a long neck.**  The family `P₁₂` has a long neck at the wall `u`
for parameters in one direction of the line, and `P` is joined from it at the wall `v`.  Then `P`
has a long neck at `u` for the same parameters. -/
theorem Neck.eventually_exists_end [Finite κ₁] [Finite κ₂] [Finite κ₃] [Finite κ₂₃]
    {A : X.Neck X₁₂ X₃ v L₁ L₂ δ₁ δ₂ a₁ a₂ a₃}
    {B : X₁₂.Neck X₁ X₂ u L₃ L₄ δ₃ δ₄ b₁ b₂ b₃} {C : X.Neck X₁ X₂₃ u L₅ L₆ δ₅ δ₆ c₁ c₂ c₃}
    (D : X₂₃.Neck X₂ X₃ v L₇ L₈ δ₇ δ₈ d₁ d₂ d₃) (huv : u.AreApart v 1 1) (hK : K.IsMorse)
    (hK' : K'.IsMorse) (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hN : ∀ k, (N k).IsMorse)
    (hN₂ : ∀ k, (N₂ k).IsMorse) (hN₂₃ : ∀ k, (N₂₃ k).IsMorse)
    (hc : 2 ≤ c) (hr : c + 7 ≤ r) (hS : c + 5 ≤ S.lower) (hS' : S.upper + (c + 5) ≤ 2 * r)
    (hP₁ : X₁.IsAlmostComplete P₁ c) (hP₁d : P₁.HasDimensionsAlong X₁.ends ⊤ 1)
    (hP₂ : X₂.IsAlmostComplete P₂ c) (hP₃ : X₃.IsAlmostComplete P₃ c) {P₁₂ : Family X₁₂.bundle ℝ}
    (e : ℝ ≃L[ℝ] ℝ) (h₁₂ : ∀ᶠ s in atTop, B.Joins S s P₁₂ (e s) P₁ () P₂ ()) :
    ∀ᶠ t in atTop, ∀ P : Family X.bundle ℝ, P.IsOver X.ends X.late →
      (∀ l, A.Joins S t P l P₁₂ l P₃ ()) →
        (∃ P₂₃, X₂₃.IsAlmostComplete P₂₃ (c + 5) ∧
          ∀ᶠ s in atTop, C.Joins S s P (e s) P₁ () P₂₃ ()) ∧
            P.HasDimensionsAlong X.ends (map e atTop) 1 := by
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) X₂.part
  have := OrbifoldSpace.sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) X₂₃.part
  obtain ⟨U, hU₀, hU, hU'⟩ := hP₂.isAlmostComplete.exists_isRegularOver
    (hM.hasIndexStep.openPart _) hN₂ hP₂.isIn.toIsCylindrical X₂.exists_time_pos isCompact_univ
  filter_upwards [D.eventually_exists_joins S hM hK' hN₂₃ hc (by linarith) (by linarith)
    (by linarith) hP₂ hP₃ hU hU', eventually_ge_atTop 0] with t h1 ht P hP hj
  obtain ⟨P₂₃, h2, h3, h4, h5, -⟩ := h1
  have hP₂₃ : X₂₃.IsAlmostComplete P₂₃ (c + 5) := ⟨h2, h3, h5, fun ι l z hz => by
    rw [cocompact_eq_bot] at hz
    exact (l.neBot.ne (map_eq_bot_iff.1 (le_bot_iff.1 hz))).elim⟩
  have h6 := eventually_joins_of_row (C := C) huv hK (c := c + 5) (by linarith) (by linarith) hS hS'
    (hP₁.mono (by linarith)) (hP₂.isCylindricalAfter.mono (by linarith)) hP₂₃ h₁₂ ht
    (fun s => hj (e s)) (h4 ())
  refine ⟨⟨P₂₃, hP₂₃, h6⟩, ?_⟩
  obtain ⟨a, ha⟩ := eventually_atTop.1 h6
  let _ : Unique (Unit × Unit) := ⟨⟨((), ())⟩, fun _ => rfl⟩
  let e' : ((Unit × Unit) × ℝ) ≃L[ℝ] ℝ :=
    (ContinuousLinearEquiv.uniqueProd ℝ ℝ (Unit × Unit)).trans e
  have h7 : C.IsJoinedAlong S P P₁ P₂₃ e' fun _ => 0 := ⟨a, fun t ht l' l'' => by
    have h8 : faceMap e' (fun _ => 0) t (l', l'') = e t := by
      simp [faceMap, e']
    rw [h8]
    exact ha t ht⟩
  have h8 := h7.hasDimensionsAlong hM hK hN (c := c + 5) (by linarith) (by linarith) hS hS'
    (fun k A hA t y ht => X.isSliceTermAfter k A hA t y (by linarith)) hP contDiff_const hP₁.isIn
    (hP₁.isCylindricalAfter.mono (by linarith)) h2 h3 hP₁d
    (hP₂₃.isAlmostComplete.hasDimensionsAlong_top (hM.hasIndexStep.openPart _) hN₂₃
      h2.toIsCylindrical X₂₃.exists_time_pos)
  refine h8.mono (le_inf (tendsto_iff_comap.1 ?_) ?_) (by norm_num)
  · refine tendsto_map'_iff.2 (tendsto_id.congr fun t => ?_)
    simp [faceTime, e']
  · simp [prod_top]

end FurtherProofs.Orbifold.WallPart
