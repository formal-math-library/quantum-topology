/-
Discs seen from their last puncture.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.Turn
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Products
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Counted
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.LastLetter
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Turn

/-!
# Discs turned about

The map `z ↦ b' - z⁻¹` of the half plane carries infinity to the last puncture `b'` of a disc and
zero to infinity.  In this coordinate what was at infinity is the first puncture.

## Main results

* `KnotContact.Compactness.IsEndDisc.turn_last`: the disc.
* `KnotContact.LinkCoordinates.HasClasses.of_turn`: its classes.
* `KnotContact.exists_isNearBoundary_of_infty`: points near infinity in such a coordinate.
* `KnotContact.DiscKind.IsRealised.exists_index_turn`: the counted disc.
-/

open UpperHalfPlane
open Multiplicative (ofAdd)
open scoped MatrixGroups OnePoint

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {k : ℕ} {b : Fin k → ℝ}
  {b' : ℝ} {w : ℂ → Phase}

/-- The punctures of a disc turned about. -/
abbrev lastTurned (b : Fin k → ℝ) (b' : ℝ) : Fin (k + 1) → ℝ :=
  Fin.cons 0 fun i => (b' - b i)⁻¹

/-- They are in order. -/
theorem strictMono_lastTurned (hb : StrictMono (Fin.snoc b b' : Fin (k + 1) → ℝ)) :
    StrictMono (lastTurned b b') := by
  have h0 (i : Fin k) : 0 < b' - b i := by
    simpa using hb i.castSucc_lt_last
  intro i j hij
  induction j using Fin.cases with
  | zero => exact absurd hij (Fin.zero_le i).not_gt
  | succ j =>
    induction i using Fin.cases with
    | zero => simpa [lastTurned] using h0 j
    | succ i =>
      have h1 := hb (Fin.castSucc_lt_castSucc_iff.2 (Fin.succ_lt_succ_iff.1 hij))
      simp only [Fin.snoc_castSucc] at h1
      simpa [lastTurned] using inv_strictAnti₀ (h0 j) (sub_lt_sub_left h1 b')

/-- **A disc turned about**, with the last puncture at infinity. -/
theorem Compactness.IsEndDisc.turn_last {𝒯 : Set Target} {T : Target} {L : Set Phase} {R : ℝ}
    {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι} {c f : ι} {e : Fin k → ι}
    (h : IsSetting 𝒯 L R V) (hf : IsFlip V F flip) (hT : T ∈ 𝒯) (hw : IsEndDisc T L R V
      (Fin.snoc b b' : Fin (k + 1) → ℝ) c (Fin.snoc e f : Fin (k + 1) → ι) w) :
    IsEndDisc T L R V (lastTurned b b') (flip f) (Fin.cons (flip c) e : Fin (k + 1) → ι)
      fun z => w (b' - z⁻¹) := by
  let ψ : Fin (k + 1) → Fin (k + 1) := Fin.cons (Fin.last k) Fin.castSucc
  have hψ : Function.Bijective ψ := Finite.injective_iff_bijective.1
    (Fin.cons_injective_of_injective (by simp) (Fin.castSucc_injective k))
  have h1 := (hw.turn h hf.map_flip hf.action_flip hT (Fin.last k)).comp_equiv (.ofBijective ψ hψ)
  simp only [Fin.snoc_last] at h1
  convert h1 using 1
  all_goals exact funext (Fin.cases (by simp [ψ]) fun i => by simp [ψ])

/-- **The classes of a disc** are those of the disc turned about, with the first one at the end. -/
theorem LinkCoordinates.HasClasses.of_turn {A : Fin (k + 1 + 1) → Fin 3 → ℤ} {c f : S.FramedChord}
    {e : Fin k → S.FramedChord} (hb : ∀ i, b i ≠ b')
    (h : S.HasClasses (fun z => w (b' - z⁻¹)) (lastTurned b b')
      (Fin.cons c e : Fin (k + 1) → S.FramedChord) f A) :
    S.HasClasses w (Fin.snoc b b' : Fin (k + 1) → ℝ)
      (Fin.snoc e f.reverse : Fin (k + 1) → S.FramedChord) c.reverse
      (Fin.snoc (fun j => A j.succ) (A 0)) := by
  have h1 := h.turn fun i => by simpa [lastTurned, sub_eq_zero] using (hb i).symm
  simp only [lastTurned, Fin.cons_zero, Fin.cons_succ] at h1
  refine (S.hasClasses_affine (s := b') one_pos one_pos).1 ?_
  convert h1 using 1
  · funext z
    simp [scaleFibre, inv_neg, add_comm]
  · exact funext (Fin.lastCases (by simp) fun i => by simp)

/-- The matrix of `z ↦ b' - z⁻¹`. -/
def turnMatrix (b' : ℝ) : SL(2, ℝ) :=
  ⟨!![b', -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩

theorem coe_turnMatrix_smul (b' : ℝ) (z : ℍ) : ((turnMatrix b' • z : ℍ) : ℂ) = b' - (z : ℂ)⁻¹ := by
  rw [coe_specialLinearGroup_apply, eq_sub_iff_add_eq]
  have := z.ne_zero
  simp [turnMatrix]
  field_simp
  ring

/-- A Möbius transformation that moves infinity carries points near it to points near its image. -/
theorem exists_isNearBoundary_of_infty {g : SL(2, ℝ)} (hg : g 1 0 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z : ℍ, IsNearBoundary δ z ∞ →
      IsNearBoundary ε (g • z) ((g 0 0 / g 1 0 : ℝ) : OnePoint ℝ) := by
  have hc : 0 < |g 1 0| := abs_pos.2 hg
  refine ⟨|g 1 0| / ((|g 1 0| * ε)⁻¹ + |g 1 1|), by positivity, fun z hz => ?_⟩
  have h1 : ((|g 1 0| * ε)⁻¹ + |g 1 1|) / |g 1 0| < ‖(z : ℂ)‖ := by
    rw [← inv_div]
    exact hz
  rw [div_lt_iff₀ hc] at h1
  have h2 : (|g 1 0| * ε)⁻¹ < ‖(g 1 0 : ℂ) * z + g 1 1‖ := by
    have h3 := norm_sub_le ((g 1 0 : ℂ) * z + g 1 1) (g 1 1)
    rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Complex.norm_real] at h3
    simp only [Real.norm_eq_abs] at h3
    linarith
  have h3 : (g 1 0 : ℂ) * z + g 1 1 ≠ 0 := norm_pos_iff.1 (h2.trans' (by positivity))
  have h4 : (g 1 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hg
  have hdet : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  have h5 : ((g • z : ℍ) : ℂ) - (g 0 0 / g 1 0 : ℝ) = -1 / (g 1 0 * (g 1 0 * z + g 1 1)) := by
    rw [coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_div]
    rw [div_sub_div _ _ h3 h4, div_eq_div_iff (mul_ne_zero h3 h4) (mul_ne_zero h4 h3)]
    linear_combination -(g 1 0 * (g 1 0 * z + g 1 1) : ℂ) * hdet
  change ‖((g • z : ℍ) : ℂ) - (g 0 0 / g 1 0 : ℝ)‖ < ε
  rw [h5, norm_div, norm_neg, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    div_lt_iff₀ (mul_pos hc (norm_pos_iff.2 h3))]
  rw [inv_lt_iff_one_lt_mul₀ (by positivity)] at h2
  linarith

/-- The first letter of a list, and the word after it. -/
private theorem exists_first {Y : Type} {m : ℕ} {q : Fin m → ℝ} {c : Fin m → Y}
    {β : Fin (m + 1) → Multiplicative (ℤ × ℤ)} {q' : Fin (k + 1) → ℝ} {c₀ : Y} {c' : Fin k → Y}
    {β' : Fin (k + 1 + 1) → Multiplicative (ℤ × ℤ)}
    (h : (⟨m, q, c, β⟩ : BoundaryList Y) = ⟨k + 1, q', Fin.cons c₀ c', β'⟩) :
    ∃ j : Fin m, (j : ℕ) = 0 ∧ c j = c₀ ∧ q j = q' 0 ∧
      Monoid.Coprod.inl (β j.succ) * ((List.ofFn fun i =>
        chordLetter (c i) * Monoid.Coprod.inl (β i.succ)).drop (j + 1)).prod =
          alternatingWord (fun i => β' i.succ) c' := by
  cases h
  exact ⟨0, rfl, rfl, rfl, by simp [alternatingWord, List.ofFn_succ, chordLetter]⟩

/-- **The counted disc of a disc turned about.**  A rigid disc with the only positive end at its
last puncture is, seen from there, in every count.  Infinity is seen at its first letter, and the
word after this letter is that of the disc before its last puncture. -/
theorem DiscKind.IsRealised.exists_index_turn {𝒯 : Set Target} {T T' : Target} {L : Set Phase}
    {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι} {X Y : Type}
    {𝒟 : DiscKind X Y} {x : X → ι} {y : Y → ι} {a : X} {back : HalfMap → HalfMap}
    (h𝒟 : 𝒟.IsRealised back T L R V F 0 x y) (h : IsFramedSetting 𝒯 L R V F) (hT : T ∈ 𝒯)
    (hf : IsFlip V F flip) {degX : X → ℤ} {deg : Y → ℤ} {d : ℤ}
    (hd : ∀ D, 𝒟.IsRigid D ↔ degX (𝒟.top D) = ∑ i, deg (𝒟.chord D i) + d) (C : 𝒟.Count)
    (hT' : T' ∈ 𝒯) {r : ℝ} (hr : 0 < r) (hTT' : T'.IsSame (T.scale r)) {P : Fin (k + 1) → Prop}
    [DecidablePred P] (hP : P (Fin.last k)) {N : ℕ} (σ : Fin N ≃o {j // P j}) {b : Fin N → ℝ}
    (hb : StrictMono b) {c : Y} {e : Fin k → Y}
    (hdeg : degX a = deg c + ∑ j with P j.castSucc, deg (e j) + d)
    (hw : IsEndDisc T' L R V b (flip (y c))
      (fun i => (Fin.snoc (fun j => y (e j)) (flip (x a)) : Fin (k + 1) → ι) (σ i)) w) :
    ∃ (i : C.index a) (j : Fin (𝒟.arity (C.disc i))) (g : SL(2, ℝ)) (s : ℝˣ)
      (A : Fin (N + 1) → Fin 3 → ℤ), (s ∈ 𝒟.scalings ∧ g 1 0 ≠ 0 ∧
        ∀ z : ℍ, back (𝒟.map (C.disc i)) z = scaleFibre (s * r) (w (g • z : ℍ))) ∧
      ((j : ℕ) = 0 ∧ 𝒟.chord (C.disc i) j = c ∧ 𝒟.puncture (C.disc i) j = -g 1 1 / g 1 0) ∧
      C.fibre i = 0 ∧ S.HasClasses w b
        (fun i => F ((Fin.snoc (fun j => y (e j)) (flip (x a)) : Fin (k + 1) → ι) (σ i)))
        (F (flip (y c))) A ∧
      ∀ v, readWord Y (alternatingWord (fun j => ofAdd (A j 0, A j 1)) fun i =>
        (Fin.snoc (fun j => some (e j)) none : Fin (k + 1) → Option Y) (σ i)) v =
          C.toDiscCount.wordAfter i j := by
  -- the last puncture
  obtain ⟨i₀, hi₀⟩ := σ.surjective ⟨Fin.last k, hP⟩
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Fin.pos i₀).ne'
  have hlast : σ (Fin.last Q) = ⟨Fin.last k, hP⟩ :=
    le_antisymm (Fin.le_last _) (hi₀ ▸ σ.monotone (Fin.le_last i₀))
  have hcast (i : Fin Q) : ∃ j : Fin k, j.castSucc = σ i.castSucc :=
    Fin.exists_castSucc_eq.2 fun h1 => i.castSucc_lt_last.ne
      (σ.injective (Subtype.ext (h1.trans (congrArg Subtype.val hlast).symm)))
  choose ρ hρ using hcast
  have hsnoc {α : Type} (f : Fin k → α) (z : α) :
      (fun i => (Fin.snoc f z : Fin (k + 1) → α) (σ i)) = Fin.snoc (fun i => f (ρ i)) z :=
    funext (Fin.lastCases (by simp [hlast]) fun i => by simp [← hρ])
  have hsum : ∑ j with P j.castSucc, deg (e j) = ∑ i, deg (e (ρ i)) := by
    refine (Finset.sum_nbij ρ (fun i _ => ?_) (fun i _ i' _ h1 => ?_) (fun j hj => ?_)
      fun _ _ => rfl).symm
    · simpa [hρ] using (σ i.castSucc).2
    · exact Fin.castSucc_injective _ (σ.injective (Subtype.ext (by rw [← hρ, ← hρ, h1])))
    · obtain ⟨i, hi⟩ := σ.surjective ⟨j.castSucc, by simpa using hj⟩
      induction i using Fin.lastCases with
      | last => exact absurd (congrArg Subtype.val (hi.symm.trans hlast)) j.castSucc_lt_last.ne
      | cast i => exact ⟨i, Finset.mem_coe.2 (Finset.mem_univ i),
          Fin.castSucc_injective _ ((hρ i).trans (congrArg Subtype.val hi))⟩
  obtain ⟨q, q', rfl⟩ : ∃ (q : Fin Q → ℝ) (q' : ℝ), b = Fin.snoc q q' :=
    ⟨_, _, (Fin.snoc_init_self b).symm⟩
  -- the disc turned about
  rw [hsnoc] at hw
  have hW := hw.turn_last h.toIsSetting hf hT'
  rw [hf.involutive, hf.involutive] at hW
  have hcons {α : Type _} (f : Y → α) : (Fin.cons (f c) (fun i => f (e (ρ i))) : Fin (Q + 1) → α) =
      fun i => f ((Fin.cons c (fun i => e (ρ i)) : Fin (Q + 1) → Y) i) :=
    funext (Fin.cases rfl fun i => rfl)
  rw [hcons y] at hW
  obtain ⟨A, hA⟩ := (h.isFramedDisc hW).exists_hasClasses (strictMono_lastTurned hb)
  obtain ⟨i, g, s, hs, hg, hfib, hlist, hmap⟩ := h𝒟.exists_index h hT hd C hT' hr hTT'
    (strictMono_lastTurned hb) (by rw [hdeg, hsum, Fin.sum_univ_succ]; simp) hW hA
  obtain ⟨j, hj, hjc, hjq, hjw⟩ := exists_first hlist
  have hdet : g 0 0 * g 1 1 = 1 := by
    have := g.2
    rwa [Matrix.det_fin_two, hg, mul_zero, sub_zero] at this
  have hg0 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hdet
  have h1 (j : Fin 2) : (turnMatrix q' * g) 1 j = g 0 j := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    simp [turnMatrix]
  refine ⟨i, j, turnMatrix q' * g, s, Fin.snoc (fun j => A j.succ) (A 0),
    ⟨hs, (h1 0).trans_ne hg0, fun z => ?_⟩, ⟨hj, hjc, ?_⟩, by simpa using hfib, ?_, fun v => ?_⟩
  · rw [hmap, mul_smul, coe_turnMatrix_smul]
  · rw [hjq, h1, h1, lastTurned, Fin.cons_zero]
    field_simp
    ring
  · have h2 := hA
    rw [← hcons fun y' => F (y y')] at h2
    have h3 := h2.of_turn fun i => by simpa using (hb i.castSucc_lt_last).ne
    rw [← hf.framing_flip _ (h𝒟.action_pos.1 a), ← hf.framing_flip _ (h𝒟.action_pos.2 c)] at h3
    convert h3 using 1
    exact (congrArg (F ∘ ·) (hsnoc _ _)).trans (Fin.comp_snoc F _ _)
  · rw [hsnoc, readWord_alternatingWord]
    simp only [Fin.snoc_castSucc]
    exact hjw.symm

end KnotContact
