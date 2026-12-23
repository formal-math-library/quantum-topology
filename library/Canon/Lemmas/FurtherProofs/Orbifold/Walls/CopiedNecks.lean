/-
The signs of the necks in copies of the parts between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.LateTermFamily
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.CarriedNecks
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LengthenedJoined
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CopiedSweeps
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.JoinedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PassageSigns

/-!
# The signs of necks between copies

Two four-orbifolds are the same up to a compact set.  A part between walls is cut at another wall,
and the part of the other orbifold which corresponds to it is cut there, too.  If the signs of the
linearised equations on the three parts correspond to each other, up to one sign for each part, then
the signs of both necks are the same, up to the product of these signs.

## Main result

* `FurtherProofs.Orbifold.Passage.Neck.IsSign.of_areCarried`: **the signs of the copy of a neck**.
-/

open scoped Manifold ContDiff NNReal Quaternion
open Set Manifold Filter
open FurtherProofs.InstantonKnot (ImaginaryForm Orientation Pieces Slab imaginaryMap
  imaginaryMap_one)
open FurtherProofs.SingularCube (contDiff_faceMap faceMap)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism QuaternionBundle.Ends

/-- Only the signs of late necks matter. -/
private theorem isGlued_congr {ι : Type*} {E F Z : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, TopologicalSpace (Z i)] {D : ∀ i, Z i → E i →L[ℝ] F i} {E₁ F₁ Z₁ E₂ F₂ Z₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [TopologicalSpace Z₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup F₂]
    [NormedSpace ℝ F₂] [TopologicalSpace Z₂] {D₁ : Z₁ → E₁ →L[ℝ] F₁} {D₂ : Z₂ → E₂ →L[ℝ] F₂}
    {l : Filter ι} {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)} {χ χ₁ : ι → ℤ}
    {o : ∀ i, Orientation (D i)} {o₁ : Orientation D₁} {o₂ : Orientation D₂}
    (h : Orientation.IsGlued l P (fun i _ _ => χ i) o o₁ o₂) (hχ : χ =ᶠ[l] χ₁) :
    Orientation.IsGlued l P (fun i _ _ => χ₁ i) o o₁ o₂ :=
  fun z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂ =>
    (h z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂).imp fun _ h1 => ⟨h1.1, by
      filter_upwards [h1.2, hχ] with i h2 h3
      exact h3 ▸ h2⟩

variable {M : Type} [TopologicalSpace M] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M]
  {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4} {F : QuaternionBundle T} {M' : Type}
  [TopologicalSpace M'] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M']
  {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4} {F' : QuaternionBundle T'} {r : ℝ} {S : Slab r}
  {i : OpenPartialHomeomorph M' M} {U : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Set M'} {G : T'.Stretch}
  {A B : M' → ImaginaryForm 4 →L[ℝ] ImaginaryForm 4}

/-- Ends which correspond do so in another order. -/
private theorem map_eq_of_isReindexed {κ κ' : Type} {N : κ → SliceDatum (𝓡 3)}
    {N' : κ' → SliceDatum (𝓡 3)} {ε : κ → ℝ} {ε' : κ' → ℝ} {W : F.Ends N ε} {W' : F'.Ends N ε}
    {V : F.Ends N' ε'} {V' : F'.Ends N' ε'} {e : κ' ≃ κ} (h : V.IsReindexed W e)
    (h' : V'.IsReindexed W' e) {φ : M' → M}
    (hφ : ∀ k t y, 0 < ε k * t → φ ((W'.endAt k).map (t, y)) = (W.endAt k).map (t, y)) (k : κ')
    {p : ℝ × (N' k).Slice} (hp : 0 < ε' k * p.1) :
    φ ((V'.endAt k).map p) = (V.endAt k).map p := by
  obtain rfl : N' = fun k => N (e k) := funext h.slice_eq
  obtain rfl : ε' = fun k => ε (e k) := funext h.sign_eq
  obtain rfl := h.unique (W.isReindexed_comp e)
  obtain rfl := h'.unique (W'.isReindexed_comp e)
  exact hφ (e k) p.1 p.2 hp

/-- The points near a wall lie in its core. -/
private theorem mem_core {K : SliceDatum (𝓡 3)} {u : Wall F K r} {x : M}
    (h : -(r + 4) < u.place x) (h' : u.place x < r + 4) : x ∈ u.core :=
  u.target_subset (u.mem_target_iff.2 (abs_lt.2 ⟨h, h'⟩))

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace M'] [BorelSpace M']

section Copies

variable {κ κ₁ κ₂ κ' κ'' : Type} {N : κ → SliceDatum (𝓡 3)} {N₁ : κ₁ → SliceDatum (𝓡 3)}
  {N₂ : κ₂ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {w : ∀ k, Wall F (N k) r}
  {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r} {w' : ∀ k, Wall F' (N k) r}
  {w₁' : ∀ k, Wall F' (N₁ k) r} {w₂' : ∀ k, Wall F' (N₂ k) r} {X : WallPart w ε}
  {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂} {X' : WallPart w' ε} {Y' : WallPart w₁' ε₁}
  {Z' : WallPart w₂' ε₂} {K : SliceDatum (𝓡 3)} {u : Wall F K r} {u' : Wall F' K r}
  {N' : κ' → SliceDatum (𝓡 3)} {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {ε'' : κ'' → ℝ}
  {a : κ' ⊕ κ'' ≃ κ} {a₁ : Unit ⊕ κ' ≃ κ₁} {a₂ : Unit ⊕ κ'' ≃ κ₂}
  {n : X.Neck Y Z u N' N'' ε' ε'' a a₁ a₂} {n' : X'.Neck Y' Z' u' N' N'' ε' ε'' a a₁ a₂}
  {jX : X'.part → X.part} {jY : Y'.part → Y.part} {jZ : Z'.part → Z.part}

/-- Necks at walls which correspond are copies. -/
private theorem areCopies (hu : u'.IsReplica u i C)
    (hX : ∀ x : X'.part, (x : M') ∈ i.source ∧ (jX x : M) = i x) (hY : ∀ x, (jY x : M) = i x)
    (hY' : ∀ k t y, 0 < ε₁ k * t → jY ((Y'.ends.endAt k).map (t, y)) = (Y.ends.endAt k).map (t, y))
    (hZ : ∀ x, (jZ x : M) = i x)
    (hZ' : ∀ k t y, 0 < ε₂ k * t → jZ ((Z'.ends.endAt k).map (t, y)) = (Z.ends.endAt k).map (t, y))
    (hA : ∀ x ∈ i.source, x ∉ C → A x = .id ℝ _ ∧ B x = .id ℝ _) :
    LongNeck.AreCopies n'.joinsEnds n.joinsEnds jX jY jZ (fun x => A x) (fun x => B x)
      (fun x => A x) (fun x => B x) (fun x => A x) fun x => B x := by
  obtain ⟨h1, h2, h3, h4⟩ := n.halves_eq n' hu hX hY hZ
  have h5 {x : M'} (hx : x ∈ X'.part) (h : x ∈ u'.core) : A x = .id ℝ _ ∧ B x = .id ℝ _ :=
    hA x (hX ⟨x, hx⟩).1 fun h' => disjoint_left.1 hu.disjoint_core h' h
  have h6 {p : ℝ} (hp : 0 < placeTime r p) : -(r + 3) < p := not_le.1 fun h =>
    absurd (hp.trans_eq (placeTime_of_le h)) (by norm_num)
  exact {
    time_left := h1
    time_right := h2
    apply_left := fun {x} hx => ⟨h3 x hx, by rw [n'.coe_left x hx], by rw [n'.coe_left x hx]⟩
    apply_right := fun {x} hx => ⟨h4 x hx, by rw [n'.coe_right x hx], by rw [n'.coe_right x hx]⟩
    map_left := fun k p hp => map_eq_of_isReindexed n.isReindexed_leftEnds n'.isReindexed_leftEnds
      hY' (.inl ()) (hp.trans_eq (one_mul _).symm)
    map_right := fun k p hp => map_eq_of_isReindexed n.isReindexed_rightEnds
      n'.isReindexed_rightEnds hZ' (.inl ()) ((neg_pos.2 hp).trans_eq (neg_one_mul _).symm)
    eq_id_left := fun {x} hx => h5 (n'.mem_left_iff.1 x.2).1
      (mem_core (by linarith [h6 hx]) (by linarith [(n'.mem_left_iff.1 x.2).2]))
    eq_id_right := fun {x} hx => h5 (n'.mem_right_iff.1 x.2).1
      (mem_core (by linarith [(n'.mem_right_iff.1 x.2).2]) (by linarith [h6 hx])) }

end Copies

variable [T2Space M] [T2Space M'] {N N' N'' : FloerSlice} {w : Wall F N.datum r}
  {w' : Wall F N'.datum r} {w'' : Wall F N''.datum r} {p : Passage w w''} {a : Passage w w'}
  {b : Passage w' w''} {n : p.Neck a b} {v : Wall F' N.datum r} {v' : Wall F' N'.datum r}
  {v'' : Wall F' N''.datum r} {q : Passage v v''} {c : Passage v v'} {d : Passage v' v''}
  {m : q.Neck c d} {χ : ℝ≥0 → ℤˣ} {Λ Λ₁ Λ₂ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂] {ρ : ℝ}

/-- The signs of a neck in frames which belong to the given order of the ends. -/
private theorem exists_isInFrames (h : n.IsSign S χ) :
    ∃ (V : p.bundle.Ends (Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => N''.datum)
        (Sum.elim (fun _ => -1) fun _ => 1)) (hV : V.IsReindexed p.ends (Equiv.refl _))
      (hG : ∀ x, 0 < V.time x → n.metric.toFun x = 1)
      (hX : n.neck.HasOuterEnds n.leftEnds n.rightEnds (V.inFrames hG))
      (τ : (V.inFrames hG).SignSystem (p.late.inFrames V hG) _ _ _),
        τ.IsInFrames hG (incomingFirst p.signs hV) ∧
          LongNeck.IsNeckSign n.joinsEnds hX S atTop (fun t : ℝ≥0 => t.2) τ
            (outgoingFirst a.signs n.isReindexed_leftEnds)
              (incomingFirst b.signs n.isReindexed_rightEnds) fun t => χ t := by
  obtain ⟨V, hV⟩ := p.ends.exists_isReindexed (Equiv.refl _)
    (N' := Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => N''.datum)
    (ε' := Sum.elim (fun _ => -1) fun _ => 1) (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) fun _ => rfl)
  have hG (x) (hx : 0 < V.time x) : n.metric.toFun x = 1 := n.metric_eq_one x (hV.time_eq ▸ hx)
  obtain ⟨_, hX, σ, hσ, hχ⟩ := h.exists_isNeckSign n.isReindexed_leftEnds n.isReindexed_rightEnds
    (hV.inFrames hG)
  obtain ⟨τ, hτ, hχ⟩ := hV.exists_isInFrames hG (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => .rfl) fun _ => .rfl) (Sum.rec (fun _ => .rfl) fun _ => .rfl) hσ
    (motive := fun _ τ => LongNeck.IsNeckSign n.joinsEnds hX S atTop (fun t : ℝ≥0 => t.2) τ
      (outgoingFirst a.signs n.isReindexed_leftEnds)
        (incomingFirst b.signs n.isReindexed_rightEnds) fun t => χ t) hχ
  exact ⟨V, hV, hG, hX, τ, hτ, hχ⟩

/-- Families which are joined along a face, in the frames of the neck. -/
private theorem isJoinedAt_faceMap (n : p.Neck a b) {V : p.bundle.Ends _ _}
    (hV : V.IsReindexed p.ends (Equiv.refl _)) {hG : ∀ x, 0 < V.time x → n.metric.toFun x = 1}
    (hX : n.neck.HasOuterEnds n.leftEnds n.rightEnds (V.inFrames hG)) (hρ : 0 < ρ) (hr : ρ + 2 ≤ r)
    (hS : ρ ≤ S.lower) (hS' : S.upper + ρ ≤ 2 * r) {P : Family p.bundle Λ}
    (hP : P.IsOver p.ends p.late) {P₁ : Family a.bundle Λ₁} (hP₁ : P₁.IsIn a.ends a.late a.data)
    (hc₁ : P₁.IsCylindricalAfter a.ends ρ) {P₂ : Family b.bundle Λ₂}
    (hP₂ : P₂.IsIn b.ends b.late b.data) (hc₂ : P₂.IsCylindricalAfter b.ends ρ)
    {e : ((Λ₁ × Λ₂) × ℝ) ≃L[ℝ] Λ} {g : Λ₁ × Λ₂ → ℝ} (hg : ContDiff ℝ ∞ g) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ l₁ l₂, n.Joins S t P (faceMap e g t (l₁, l₂)) P₁ l₁ P₂ l₂) :
    (((P.comp (contDiff_faceMap e hg t)).inFrames V hG).IsOver (V.inFrames hG)
      (p.late.inFrames V hG) ∧ (P.comp (contDiff_faceMap e hg t)).IsStraightFrom n.metric) ∧
      ∀ {s : ℝ} (hs : 0 ≤ s), t = s → ∀ l₁ l₂, (n.joinsEnds.lengthened S hs).IsJoinedAt
        (n.joinsEnds.longerFrames hX S hs ((P.comp (contDiff_faceMap e hg t)).inFrames V hG))
          (l₁, l₂) P₁ l₁ P₂ l₂ := by
  have h1 (l : Λ₁ × Λ₂) (x) := (h l.1 l.2).isStraight ht (hP₁.mem l.1).2 (hP₂.mem l.2).2
    (hP.isStraight _ x)
  refine ⟨⟨(hV.isOver_iff.2 (hP.comp _)).inFrames_of_isStraight hG (fun l x => (h1 l x).1) one_pos
    (hV.isLateTerm p.isLateTerm).le_time, fun l x => (h1 l x).2⟩, fun {s} hs hts l₁ l₂ => ?_⟩
  subst hts
  have hK (_ : Unit) : ConnectedSpace N'.datum.Slice := N'.isMorse.connectedSpace
  obtain ⟨c, hc, hcr, h3, h4⟩ := LongNeck.IsJoinedTimes.isJoinedAt_lengthened (hX := n.joinsEnds)
    (hW := hX) ht (h l₁ l₂) hρ hr hS hS' (n.isReindexed_leftEnds.isCylindricalAfter hc₁)
      (n.isReindexed_rightEnds.isCylindricalAfter hc₂)
  exact ⟨c, hc, hcr, ⟨h3.metric_eq, h3.term_eq⟩, ⟨h4.metric_eq, h4.term_eq⟩⟩

variable [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ Λ₁] [FiniteDimensional ℝ Λ₂]

/-- **The signs of the copy of a neck** are those of the neck, up to the signs of the three parts.
Families which are joined in the neck and their copies have the signs `e₀`, `e₁` and `e₂`. -/
theorem Passage.Neck.IsSign.of_areCarried (h : n.IsSign S χ) (hF : F'.IsReplica F i U C G)
    (hX : q.IsReplica p.toWallPart i C) (hu : v'.IsReplica w' i C)
    (hA : ∀ x ∈ i.source, x ∉ C → A x = .id ℝ _ ∧ B x = .id ℝ _) (hρ : 0 < ρ)
    (hr : ρ + 2 ≤ r) (hS : ρ ≤ S.lower) (hS' : S.upper + ρ ≤ 2 * r)
    {P : Family p.bundle Λ} (hP : P.IsOver p.ends p.late) {P₁ : Family a.bundle Λ₁}
    (hP₁ : P₁.IsIn a.ends a.late a.data) (hc₁ : P₁.IsCylindricalAfter a.ends ρ)
    {P₂ : Family b.bundle Λ₂} (hP₂ : P₂.IsIn b.ends b.late b.data)
    (hc₂ : P₂.IsCylindricalAfter b.ends ρ) {Q : Family q.bundle Λ} (hQ : Q.IsOver q.ends q.late)
    {Q₁ : Family c.bundle Λ₁} (hQ₁ : Q₁.IsIn c.ends c.late c.data)
    (hc₁' : Q₁.IsCylindricalAfter c.ends ρ) {Q₂ : Family d.bundle Λ₂}
    (hQ₂ : Q₂.IsIn d.ends d.late d.data) (hc₂' : Q₂.IsCylindricalAfter d.ends ρ)
    {e : ((Λ₁ × Λ₂) × ℝ) ≃L[ℝ] Λ} {g : Λ₁ × Λ₂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hj : n.IsJoinedAlong S P P₁ P₂ e g) (hj' : m.IsJoinedAlong S Q Q₁ Q₂ e g) {e₀ e₁ e₂ : ℤˣ}
    (h₀ : ∀ {j : q.part → p.part}, (∀ x, (j x : M) = i x) →
      q.signs.AreCarried hQ p.signs hP j (fun x => A x) (fun x => B x) e₀)
    (h₁ : ∀ {j : c.part → a.part}, (∀ x, (j x : M) = i x) →
      c.signs.AreCarried hQ₁.toIsOver a.signs hP₁.toIsOver j (fun x => A x) (fun x => B x) e₁)
    (h₂ : ∀ {j : d.part → b.part}, (∀ x, (j x : M) = i x) →
      d.signs.AreCarried hQ₂.toIsOver b.signs hP₂.toIsOver j (fun x => A x) (fun x => B x) e₂) :
    m.IsSign S fun t => e₀ * e₁ * e₂ * χ t := by
  obtain ⟨χ', σ', hσ', hχ'⟩ := m.exists_isSign S
  have hr₀ : 0 ≤ r := by linarith
  -- the parts
  have hY := n.isReplica_left m hX hu
  have hZ := n.isReplica_right m hX hu
  obtain ⟨jX, -, -, hjX, -⟩ := q.exists_isEquivalence p.toWallPart hF hX.isReplica hX.mem_source
    hX.mem_target hr₀
  obtain ⟨jY, -, -, hjY, -, -, hjY'⟩ := c.exists_isEquivalence a.toWallPart hF hY.isReplica
    hY.mem_source hY.mem_target hr₀
  obtain ⟨jZ, -, -, hjZ, -, -, hjZ'⟩ := d.exists_isEquivalence b.toWallPart hF hZ.isReplica
    hZ.mem_source hZ.mem_target hr₀
  have hφ := areCopies (n := n) (n' := m) hu (fun x => ⟨hX.mem_source x, hjX x⟩) hjY hjY' hjZ
    hjZ' hA
  -- the signs
  obtain ⟨V, hV, hG, hW, τ, hτ, hχ⟩ := exists_isInFrames h
  obtain ⟨V', hV', hG', hW', τ', hτ', hχ''⟩ := exists_isInFrames ⟨σ', hσ', hχ'⟩
  have hφG (x : q.part) (u) : imaginaryMap (m.metric.toFun x) (A x u) =
      A x (imaginaryMap (n.metric.toFun (jX x)) u) := by
    have h1 : n.metric.toFun (jX x) = m.metric.toFun x := by
      rw [n.metric_eq, m.metric_eq, hjX, hu.metric_eq (hX.mem_source x)]
    rw [h1]
    by_cases hx : (x : M') ∈ C
    · rw [m.metric_eq, v'.metric_eq_one (disjoint_left.1 hu.disjoint_core hx),
        imaginaryMap_one]
      rfl
    · rw [(hA x (hX.mem_source x) hx).1]
      rfl
  -- the families
  obtain ⟨t₀, ht₀⟩ := hj
  obtain ⟨t₁, ht₁⟩ := hj'
  let s (t : ℝ≥0) : ℝ := max t (max t₀ t₁)
  have hs (t) : 0 ≤ s t := t.2.trans (le_max_left _ _)
  have hs' : ∀ᶠ t : ℝ≥0 in atTop, s t = t := (NNReal.tendsto_coe_atTop.2 tendsto_id
    |>.eventually_ge_atTop (max t₀ t₁)).mono fun t ht => max_eq_left ht
  have f₀ (t) := isJoinedAt_faceMap n hV hW hρ hr hS hS' hP hP₁ hc₁ hP₂ hc₂ hg (hs t)
    (ht₀ _ ((le_max_left _ _).trans (le_max_right _ _)))
  have f₁ (t) := isJoinedAt_faceMap m hV' hW' hρ hr hS hS' hQ hQ₁ hc₁' hQ₂ hc₂' hg (hs t)
    (ht₁ _ ((le_max_right _ _).trans (le_max_right _ _)))
  have key {B₁ : ∀ k, {B // (Sum.elim (fun _ : Unit => N'.datum) (fun _ : Unit => N.datum)
      k).term.IsCritical B}} {B₂ : ∀ k, {B // (Sum.elim (fun _ : Unit => N'.datum)
        (fun _ : Unit => N''.datum) k).term.IsCritical B}} (hB : ∀ k, B₁ (.inl k) = B₂ (.inl k)) :
      (fun t => (χ' t : ℤ)) =ᶠ[atTop] fun t => e₀ * e₁ * e₂ * χ t :=
    hφ.eventuallyEq (NNReal.tendsto_coe_atTop.2 tendsto_id) hφG hτ hτ' hχ hχ''
      (fun l x hx => eq_one_of_mem_layeredData (hP₁.mem l).1 (n.isReindexed_leftEnds.time_eq ▸ hx))
      (fun l x hx => eq_one_of_mem_layeredData (hP₂.mem l).1 (n.isReindexed_rightEnds.time_eq ▸ hx))
      (fun l x hx => eq_one_of_mem_layeredData (hQ₁.mem l).1 (m.isReindexed_leftEnds.time_eq ▸ hx))
      (fun l x hx => eq_one_of_mem_layeredData (hQ₂.mem l).1 (m.isReindexed_rightEnds.time_eq ▸ hx))
      (fun t => (f₀ t).1) (fun t => (f₁ t).1)
      (hs'.mono fun t ht => (f₀ t).2 t.2 ht) (hs'.mono fun t ht => (f₁ t).2 t.2 ht)
      (fun t => ((h₀ hjX).comp (contDiff_faceMap e hg (s t))).reindex hV hV')
      ((h₁ hjY).reindex n.isReindexed_leftEnds m.isReindexed_leftEnds)
      ((h₂ hjZ).reindex n.isReindexed_rightEnds m.isReindexed_rightEnds)
      one_pos (hV'.isLateTerm q.isLateTerm).le_time (hV'.isLateTerm q.isLateTerm).isLocalOver
      (hV'.isSliceTermAfter_iff.2 q.isSliceTermAfter) (fun _ => N'.isRegular)
      (fun _ => N.isRegular) (fun _ => N''.isRegular) hB
  refine ⟨σ', hσ', fun {Λ' Λ'' _ _ _ _ _ _ R₁ R₂} hR₁ hR₂ m₁ m₂ {R} hR hRj l₁ l₂ B₁ B₂ hB => ?_⟩
  obtain ⟨U₁, hU₁, U₂, hU₂, h3⟩ := hχ' hR₁ hR₂ m₁ m₂ hR hRj l₁ l₂ B₁ B₂ hB
  exact ⟨U₁, hU₁, U₂, hU₂, isGlued_congr h3 (key hB)⟩

end FurtherProofs.Orbifold
