/-
Sweeps of parts between walls in two four-orbifolds which correspond to each other.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CopiedParts

/-!
# Sweeps with the same numbers

Parts between walls in two four-orbifolds correspond to each other, up to a compact set.  They are
cut along two other walls, and the compact set lies outside of these.  If the data inside of the two
walls are copies of each other, then there are sweeps of both parts with the same numbers of
solutions.

## Main result

* `FurtherProofs.Orbifold.WallPart.exists_isSweep_number_eq`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Filter
open FurtherProofs.InstantonKnot (Slab)

namespace FurtherProofs.Orbifold

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {M' : Type}
  [TopologicalSpace M'] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M']
  {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4} {F' : QuaternionBundle T'} {r c : ℝ} {S : Slab r}
  {i : OpenPartialHomeomorph M' M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Set M'} {G : T'.Stretch}

/-- Walls which correspond, for slices which are equal. -/
private theorem Wall.IsReplica.of_heq {N N' : SliceDatum (𝓡 3)} (hN : N = N') {w : Wall F N r}
    {u : Wall F N' r} {w' : Wall F' N r} {u' : Wall F' N' r} (h : u'.IsReplica u i C) (hw : HEq w u)
    (hw' : HEq w' u') : w'.IsReplica w i C := by
  subst hN
  cases hw
  cases hw'
  exact h

/-- Points behind a wall which are far away from it. -/
private theorem Wall.IsReplica.lt_place {N : SliceDatum (𝓡 3)} {u : Wall F N r} {u' : Wall F' N r}
    (hu : u'.IsReplica u i C) (hr : 0 ≤ r) {x : M'} (hx : x ∈ C) (hxi : x ∈ i.source)
    (h : r + 3 ≤ u'.place x) : i x ∉ u.core ∧ r + 3 < u.place (i x) := by
  have h1 : x ∉ u'.core := disjoint_left.1 hu.disjoint_core hx
  have h2 : ¬|u'.place x| < r + 4 := fun h => h1 (u'.target_subset (u'.mem_target_iff.2 h))
  rw [abs_of_nonneg (by linarith), not_lt] at h2
  have h3 := hu.min_place hxi
  rw [min_eq_right h2] at h3
  exact ⟨fun h => h1 ((hu.mem_core_iff hxi).1 h), by linarith [min_le_left (u.place (i x)) (r + 4)]⟩

namespace WallPart

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace M'] [BorelSpace M']
  {κ κ₁ κ₂ κ' κ'' : Type} {N : κ → SliceDatum (𝓡 3)} {N₁ : κ₁ → SliceDatum (𝓡 3)}
  {N₂ : κ₂ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {w : ∀ k, Wall F (N k) r}
  {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {w' : ∀ k, Wall F' (N k) r}
  {w₁' : ∀ k, Wall F' (N₁ k) r} {w₂' : ∀ k, Wall F' (N₂ k) r} {X : WallPart w ε}
  {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂} {X' : WallPart w' ε} {Y' : WallPart w₁' ε₁}
  {Z' : WallPart w₂' ε₂} {K : SliceDatum (𝓡 3)} {u : Wall F K r} {u' : Wall F' K r}
  {N' : κ' → SliceDatum (𝓡 3)} {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {ε'' : κ'' → ℝ}
  {a : κ' ⊕ κ'' ≃ κ} {a₁ : Unit ⊕ κ' ≃ κ₁} {a₂ : Unit ⊕ κ'' ≃ κ₂}

/-- **The parts before a neck** correspond. -/
theorem Neck.isReplica_left (n : X.Neck Y Z u N' N'' ε' ε'' a a₁ a₂)
    (n' : X'.Neck Y' Z' u' N' N'' ε' ε'' a a₁ a₂) (hX : X'.IsReplica X i C)
    (hu : u'.IsReplica u i C) : Y'.IsReplica Y i C where
  isReplica k := by
    obtain ⟨k | k, rfl⟩ := a₁.surjective k
    · exact hu.of_heq (n.isReindexed_leftEnds.slice_eq (.inl ())).symm n.heq_left n'.heq_left
    · exact (hX.isReplica _).of_heq ((n.isReindexed_leftEnds.slice_eq (.inr k)).symm.trans
        (n.isReindexed_outerEnds.slice_eq (.inl k))) (n.heq_left_inr k) (n'.heq_left_inr k)
  mem_source x := hX.mem_source ⟨x, (n'.mem_left_iff.1 x.2).1⟩
  mem_target x := hX.mem_target ⟨x, (n.mem_left_iff.1 x.2).1⟩

/-- **The parts after a neck** correspond. -/
theorem Neck.isReplica_right (n : X.Neck Y Z u N' N'' ε' ε'' a a₁ a₂)
    (n' : X'.Neck Y' Z' u' N' N'' ε' ε'' a a₁ a₂) (hX : X'.IsReplica X i C)
    (hu : u'.IsReplica u i C) : Z'.IsReplica Z i C where
  isReplica k := by
    obtain ⟨k | k, rfl⟩ := a₂.surjective k
    · exact hu.of_heq (n.isReindexed_rightEnds.slice_eq (.inl ())).symm n.heq_right n'.heq_right
    · exact (hX.isReplica _).of_heq ((n.isReindexed_rightEnds.slice_eq (.inr k)).symm.trans
        (n.isReindexed_outerEnds.slice_eq (.inr k))) (n.heq_right_inr k) (n'.heq_right_inr k)
  mem_source x := hX.mem_source ⟨x, (n'.mem_right_iff.1 x.2).1⟩
  mem_target x := hX.mem_target ⟨x, (n.mem_right_iff.1 x.2).1⟩

variable [T2Space M] [T2Space M'] [Finite κ] [Finite κ₁] [Finite κ₂] {O : Set M}

/-- **One end of a copy of a sweep.** -/
theorem Neck.isJoinedAlong_line {n : X.Neck Y Z u N' N'' ε' ε'' a a₁ a₂}
    {n' : X'.Neck Y' Z' u' N' N'' ε' ε'' a a₁ a₂} (hX : X'.IsReplica X i C)
    (hF : F'.IsReplica F i U C G) (hu : u'.IsReplica u i C)
    (hM' : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M') (hK : K.IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hc : 2 ≤ c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower) (hS' : S.upper + c ≤ 2 * r)
    (hCO : ∀ x ∈ C, x ∈ X'.part → i x ∈ O) (hY : ∀ x ∈ O, x ∉ Y.part)
    (hCY : ∀ x ∈ C, x ∉ Y'.part) {P : Family X.bundle ℝ} {P' : Family X'.bundle ℝ}
    (hPP' : ∀ {j : X'.part → X.part}, (∀ x, (j x : M) = i x) →
      ∀ l, P'.IsCopyAt l P l j {x | (x : M) ∉ O} fun x => G.toFun x)
    {V : Family Y.bundle Unit} {V' : Family Y'.bundle Unit} (hV : Y'.IsComplete V' c)
    (hVV' : IsCopy i V' V) {Q : Family Z.bundle Unit} {Q' : Family Z'.bundle Unit}
    (hQ : Z'.IsComplete Q' c) (hQQ' : ∀ {j : Z'.part → Z.part}, (∀ x, (j x : M) = i x) →
      ∀ l, Q'.IsCopyAt l Q l j {x | (x : M) ∉ O} fun x => G.toFun x) {σ : ℝ ≃L[ℝ] ℝ}
    (h : ∀ᶠ t in atTop, n.Joins S t P (σ t) V () Q ()) :
    n'.IsJoinedAlong S P' V' Q' (line σ) fun _ => 0 := by
  obtain ⟨R, -, -, -, h1⟩ := (n'.hasFace hM' hK hN hc hr hS hS' hV hQ (line σ)
    contDiff_const).exists_family
  have hr₀ : 0 ≤ r := by linarith
  obtain ⟨j, G', h2, hj, -⟩ := X'.exists_isEquivalence X hF hX.isReplica hX.mem_source
    hX.mem_target hr₀
  have hZ := n.isReplica_right n' hX hu
  obtain ⟨jZ, -, -, hjZ, -⟩ := Z'.exists_isEquivalence Z hF hZ.isReplica hZ.mem_source
    hZ.mem_target hr₀
  obtain ⟨jY, hjY, h3⟩ := hVV'
  have h4 : V'.IsCopyAt () V () jY {x | (x : M) ∉ O} fun x => G.toFun x := by
    have h4 : (fun x : Y'.part => G.toFun x) = fun _ => 1 := funext fun x =>
      hF.metric_eq_one fun hx => hCY x hx x.2
    rw [h4, show {x : Y.part | (x : M) ∉ O} = univ from eq_univ_of_forall fun x hx => hY x hx x.2]
    exact h3
  refine h1.congr ?_
  obtain ⟨t₀, h5⟩ := eventually_atTop.1 (h.and (isJoinedAlong_line_iff.1 h1))
  refine ⟨max t₀ 0, fun l hl => ?_⟩
  rw [faceTime_line] at hl
  obtain ⟨h6, h7⟩ := h5 _ ((le_max_left _ _).trans hl)
  rw [σ.apply_symm_apply] at h6 h7
  exact h2.coincidesAt_of_isCopyAt (fun x hx => not_not.2 ((hj x).symm ▸ hCO x hx x.2)) (hPP' hj l)
    (h6.isCopyAt h7 (by linarith) ((le_max_right _ _).trans hl) hu
      (fun x => ⟨hX.mem_source x, hj x⟩) hjY hjZ (C := Oᶜ) (fun x hx => hF.metric_eq_one hx) h4
      (hQQ' hjZ ()))

variable {κ₃ κ₄ η η' : Type} [Finite κ₃] [Finite κ₄] {N₃ : κ₃ → SliceDatum (𝓡 3)}
  {N₄ : κ₄ → SliceDatum (𝓡 3)} {ε₃ : κ₃ → ℝ} {ε₄ : κ₄ → ℝ} {w₃ : ∀ k, Wall F (N₃ k) r}
  {w₄ : ∀ k, Wall F (N₄ k) r} {w₃' : ∀ k, Wall F' (N₃ k) r} {w₄' : ∀ k, Wall F' (N₄ k) r}
  {A : WallPart w₃ ε₃} {B : WallPart w₄ ε₄} {A' : WallPart w₃' ε₃} {B' : WallPart w₄' ε₄}
  {L : SliceDatum (𝓡 3)} {v : Wall F L r} {v' : Wall F' L r} {L' : η → SliceDatum (𝓡 3)}
  {L'' : η' → SliceDatum (𝓡 3)} {δ' : η → ℝ} {δ'' : η' → ℝ} {b : η ⊕ η' ≃ κ} {b₁ : Unit ⊕ η ≃ κ₃}
  {b₂ : Unit ⊕ η' ≃ κ₄}

/-- **Sweeps with the same numbers.**  Two parts between walls correspond, up to a set outside of
two walls in them.  The data inside of these walls are copies of each other.  Then there are sweeps
of both parts with the same numbers of solutions, up to one sign. -/
theorem exists_isSweep_number_eq (n : X.Neck Y Z u N' N'' ε' ε'' a a₁ a₂)
    (n' : X'.Neck Y' Z' u' N' N'' ε' ε'' a a₁ a₂) (m : X.Neck A B v L' L'' δ' δ'' b b₁ b₂)
    (m' : X'.Neck A' B' v' L' L'' δ' δ'' b b₁ b₂) (hX : X'.IsReplica X i C)
    (hF : F'.IsReplica F i U C G) (hu : u'.IsReplica u i C) (hv : v'.IsReplica v i C)
    (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M) (hM' : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M')
    (hN : ∀ k, (N k).IsMorse) (hK : K.IsMorse) (hL : L.IsMorse)
    (h𝓣 : ∀ k, ∃ 𝓣 : Set (SliceTerm (N k).bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (h𝓣K : ∃ 𝓣 : Set (SliceTerm K.bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (h𝓣L : ∃ 𝓣 : Set (SliceTerm L.bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣)
    (hc : 4 ≤ c) (hr : c + 2 ≤ r) (hS : c ≤ S.lower) (hS' : S.upper + c ≤ 2 * r)
    (hCY : ∀ x ∈ C, x ∉ Y'.part) (hCA : ∀ x ∈ C, x ∉ A'.part)
    {V : Family Y.bundle Unit} (hV : Y.IsComplete V c) {V' : Family Y'.bundle Unit}
    (hV' : Y'.IsComplete V' c) (hVV' : IsCopy i V' V) {W : Family A.bundle Unit}
    (hW : A.IsComplete W c) {W' : Family A'.bundle Unit} (hW' : A'.IsComplete W' c)
    (hWW' : IsCopy i W' W) :
    ∃ (P : Family X.bundle ℝ) (hP : IsSweep n m S V W P (c + 7)) (P' : Family X'.bundle ℝ)
      (hP' : IsSweep n' m' S V' W' P' (c + 7)), ∀ {ρ d o} (σ : X.ends.SignSystem X.late ρ d o)
        (σ' : X'.ends.SignSystem X'.late ρ d o), ∃ e : ℤˣ, ∀ x,
          σ'.number hP'.isAlmostComplete.isIn.toIsOver univ x =
            e * σ.number hP.isAlmostComplete.isIn.toIsOver univ x := by
  let O : Set M := {x | (∀ k, x ∉ (w k).core) ∧ (x ∉ u.core ∧ r + 3 < u.place x) ∧
    x ∉ v.core ∧ r + 3 < v.place x}
  have hO : IsOpen O := by
    have h1 : IsOpen {x | ∀ k, x ∉ (w k).core} := by
      rw [ofPred_forall]
      exact isOpen_iInter_of_finite fun k => (w k).isCompact_core.isClosed.isOpen_compl
    exact h1.inter ((u.isCompact_core.isClosed.isOpen_compl.inter
      (isOpen_lt continuous_const u.continuous_place)).inter
        (v.isCompact_core.isClosed.isOpen_compl.inter
          (isOpen_lt continuous_const v.continuous_place)))
  have hr₀ : 0 ≤ r := by linarith
  have hCO (x) (hx : x ∈ C) (hxX : x ∈ X'.part) : i x ∈ O := by
    have hxi := hX.mem_source ⟨x, hxX⟩
    refine ⟨fun k hk => disjoint_left.1 (hX.isReplica k).disjoint_core hx
      (((hX.isReplica k).mem_core_iff hxi).1 hk), hu.lt_place hr₀ hx hxi (not_lt.1 fun h =>
        hCY x hx (n'.mem_left_iff.2 ⟨hxX, h⟩)), hv.lt_place hr₀ hx hxi (not_lt.1 fun h =>
          hCA x hx (m'.mem_left_iff.2 ⟨hxX, h⟩))⟩
  have hOY (x) (hx : x ∈ O) (h : x ∈ Y.part) : False := (n.mem_left_iff.1 h).2.not_gt hx.2.1.2
  have hOA (x) (hx : x ∈ O) (h : x ∈ A.part) : False := (m.mem_left_iff.1 h).2.not_gt hx.2.2.2
  obtain ⟨P, Q, R, hP, hQ, hR, hPO, hQO, hRO, h1, h2⟩ := exists_isSweep_dataOff n m hM hN hK hL h𝓣
    h𝓣K h𝓣L hc hr hS hS' (O := O) (fun x hx => hx.1) (fun x hx => hx.2.1.1) (fun x hx => hx.2.2.1)
    hOY hOA hV hW
  -- the copies
  obtain ⟨P', hP', hPc', hPP'⟩ := hX.exists_isCopyAt hF hr₀ hO hCO (fun x hx => hx.1) (by linarith)
    ⟨hP.isIn.toIsOver, hPO⟩ hP.isCylindricalAfter
  obtain ⟨Q', hQ', -, hQQ'⟩ := (n.isReplica_right n' hX hu).exists_isComplete hF hM'
    (n.forall_right hN hK) hr₀ hO (fun x hx h => hCO x hx (n'.mem_right_iff.1 h).1)
    (fun x hx k hk => (n.mem_core_of_right hk).elim hx.2.1.1 fun ⟨k, hk⟩ => hx.1 k hk)
    (by linarith) hQ hQO
  obtain ⟨R', hR', -, hRR'⟩ := (m.isReplica_right m' hX hv).exists_isComplete hF hM'
    (m.forall_right hN hL) hr₀ hO (fun x hx h => hCO x hx (m'.mem_right_iff.1 h).1)
    (fun x hx k hk => (m.mem_core_of_right hk).elim hx.2.2.1 fun ⟨k, hk⟩ => hx.1 k hk)
    (by linarith) hR hRO
  have k₁ := Neck.isJoinedAlong_line (n := n) (n' := n') (σ := .refl ℝ ℝ) hX hF hu hM' hK hN
    (by linarith) hr hS hS' hCO hOY hCY hPP' hV' hVV' hQ' hQQ' h1
  have k₂ := Neck.isJoinedAlong_line (n := m) (n' := m') (σ := .neg ℝ) hX hF hv hM' hL hN
    (by linarith) hr hS hS' hCO hOA hCA hPP' hW' hWW' hR' hRR' h2
  -- the copies are complete
  have h3 (k : κ) : (X'.ends.toEnd k).IsSliceTermAfter X'.late.toFun c :=
    fun A hA t y ht => X'.isSliceTermAfter k A hA t y (by linarith)
  have h4 := (k₁.isCompleteAlong hM' hK hN (by linarith) hr hS hS' h3 hP'.toIsOver contDiff_const
    hV' hQ').hasDimensionsAlong
  have h5 := (k₂.isCompleteAlong hM' hL hN (by linarith) hr hS hS' h3 hP'.toIsOver contDiff_const
    hW' hR').hasDimensionsAlong
  rw [faceTime_line] at h4 h5
  let ℱ (b : Bool) : Filter ℝ := comap (b.rec (fun t => -t) id) atTop
  have hℱ : cocompact ℝ ≤ ⨆ b, ℱ b := cocompact_le_iSup_comap
  obtain ⟨j, h, h6, -, hj⟩ := hX.exists_isImage hF hr₀ hO hCO hPO hPP'
  have h7 : X'.IsComplete P' (c + 7) := ⟨hP', hPc', fun x =>
    (h6.isRegularTo_iff P.continuous_metric P'.continuous_metric hj).2
      (hP.isComplete.isRegularTo x),
    (Family.HasDimensionsAlong.iSup (ℱ := ℱ) (Bool.rec h5 h4)).mono hℱ le_rfl⟩
  refine ⟨P, ⟨hP.isAlmostComplete, ⟨Q, (hQ.mono (by linarith)).isAlmostComplete, h1⟩,
    R, (hR.mono (by linarith)).isAlmostComplete, h2⟩, P', ⟨h7.isAlmostComplete,
      ⟨Q', (hQ'.mono (by linarith)).isAlmostComplete, Neck.isJoinedAlong_line_iff.1 k₁⟩,
        R', (hR'.mono (by linarith)).isAlmostComplete, Neck.isJoinedAlong_line_iff.1 k₂⟩,
          fun σ σ' => ?_⟩
  obtain ⟨e, he⟩ := hX.exists_number_eq hF hr₀ hO hCO hPO hPP' hN σ σ' hP.isIn.toIsOver
    hP'.toIsOver
  exact ⟨e, he univ⟩

end WallPart

end FurtherProofs.Orbifold
