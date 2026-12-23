/-
The values of the section of a neck on one piece of a sheet as sums of transports.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SheetTurn

/-!
# The section on one piece

Products of sums of transports with words in the holonomies of loops at the base point are sums of
transports.  So the combination of words on a piece of a sheet, times the transport and times a
smooth function, is a sum of transports.

## Main definitions

* `FurtherProofs.PropertyP.IsLoopWord`: words in holonomies of loops.
* `FurtherProofs.PropertyP.IsWordSum`: sums of such words with smooth weights.

## Main result

* `FurtherProofs.PropertyP.IsSheet.exists_isTransportFunction`: the values on one piece as a sum
  of transports.
-/

open scoped ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Words

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] (e : ι → (x : M) → TangentSpace I x)
  {G : Type*} [Group G] [MulAction G M] (q : G → ℍ[ℝ]) (x₀ : M)

/-- The function `X` of the connections is a word in holonomies of loops at `x₀`: products of
transport functions with it are transport functions. -/
def IsLoopWord (X : (ι → M → ℍ[ℝ]) → ℍ[ℝ]) : Prop :=
  ∀ s, IsTransportFunction e q x₀ s → IsTransportFunction e q x₀ fun A x => s A x * X A

namespace IsLoopWord

variable {e q x₀} {X Y : (ι → M → ℍ[ℝ]) → ℍ[ℝ]}

theorem one : IsLoopWord e q x₀ fun _ => 1 := fun s hs => by simpa using hs

theorem mul (hX : IsLoopWord e q x₀ X) (hY : IsLoopWord e q x₀ Y) :
    IsLoopWord e q x₀ fun A => X A * Y A := fun s hs => by
  simpa only [mul_assoc] using hY _ (hX s hs)

theorem pow (hX : IsLoopWord e q x₀ X) (n : ℕ) : IsLoopWord e q x₀ fun A => X A ^ n := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa only [pow_succ] using ih.mul hX

end IsLoopWord

/-- The function `X` of the connections and of a point of the plane is a sum of words in holonomies
of loops at `x₀` with smooth weights. -/
def IsWordSum (X : (ι → M → ℍ[ℝ]) → ℂ → ℍ[ℝ]) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (f : κ → ℂ → ℝ) (W : κ → (ι → M → ℍ[ℝ]) → ℍ[ℝ]),
    (∀ k, ContDiff ℝ ∞ (f k)) ∧ (∀ k, IsLoopWord e q x₀ (W k)) ∧ ∀ A z, X A z = ∑ k, f k z • W k A

namespace IsWordSum

variable {e q x₀} {X Y : (ι → M → ℍ[ℝ]) → ℂ → ℍ[ℝ]} {U V J : (ι → M → ℍ[ℝ]) → ℍ[ℝ]} {f : ℂ → ℝ}

theorem smul (hU : IsLoopWord e q x₀ U) (hf : ContDiff ℝ ∞ f) :
    IsWordSum e q x₀ fun A z => f z • U A :=
  ⟨Unit, inferInstance, fun _ => f, fun _ => U, fun _ => hf, fun _ => hU, fun A z => by simp⟩

theorem add (hX : IsWordSum e q x₀ X) (hY : IsWordSum e q x₀ Y) :
    IsWordSum e q x₀ fun A z => X A z + Y A z := by
  obtain ⟨κ, _, f, W, hf, hW, h⟩ := hX
  obtain ⟨κ', _, f', W', hf', hW', h'⟩ := hY
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim f f', Sum.elim W W', ?_, ?_, fun A z => by simp [h, h']⟩
  · rintro (k | k)
    exacts [hf k, hf' k]
  · rintro (k | k)
    exacts [hW k, hW' k]

theorem mul (hX : IsWordSum e q x₀ X) (hY : IsWordSum e q x₀ Y) :
    IsWordSum e q x₀ fun A z => X A z * Y A z := by
  obtain ⟨κ, _, f, W, hf, hW, h⟩ := hX
  obtain ⟨κ', _, f', W', hf', hW', h'⟩ := hY
  refine ⟨κ × κ', inferInstance, fun k z => f k.1 z * f' k.2 z, fun k A => W k.1 A * W' k.2 A,
    fun k => (hf k.1).mul (hf' k.2), fun k => (hW k.1).mul (hW' k.2), fun A z => ?_⟩
  simp only [h, h', Finset.sum_mul_sum, Fintype.sum_prod_type, smul_mul_smul_comm]

/-- The paths from `1` to a word and to its negative. -/
theorem step (hU : IsLoopWord e q x₀ U) (σ : ℤˣ) (i : Fin 2) (hf : ContDiff ℝ ∞ f) :
    IsWordSum e q x₀ fun A z => stepTo (σ • U A) i (f z) := by
  have h := (contDiff_pieceStep i).comp hf
  have h1 : (fun A z => stepTo (σ • U A) i (f z)) =
      fun A z => (1 - pieceStep i (f z)) • 1 + (pieceStep i (f z) * (σ : ℤ)) • U A := by
    funext A z
    rw [stepTo, mul_smul, ← Quaternion.coe_one, Quaternion.smul_coe, mul_one,
      Int.cast_smul_eq_zsmul]
    rfl
  rw [h1]
  exact (smul .one (contDiff_const.sub h)).add (smul hU (h.mul contDiff_const))

theorem stepWord (hU : IsLoopWord e q x₀ U) (hV : IsLoopWord e q x₀ V) (hJ : IsLoopWord e q x₀ J)
    (σ : ℤˣ) : IsWordSum e q x₀ fun A z => PropertyP.stepWord (σ • U A) (σ • V A) (J A) z := by
  have h := fun i => (step hU σ i Complex.reCLM.contDiff).mul (step hV σ i Complex.imCLM.contDiff)
  have hJ' := smul hJ (f := fun _ => 1) contDiff_const
  simp only [one_smul] at hJ'
  exact (h 0).add ((h 1).mul hJ')

theorem signWord (hU : IsLoopWord e q x₀ U) (hV : IsLoopWord e q x₀ V) (hJ : IsLoopWord e q x₀ J)
    (σ : ℤˣ) : IsWordSum e q x₀ fun A z => PropertyP.signWord σ (U A) (V A) (J A) z := by
  have h : ContDiff ℝ ∞ fun z : ℂ => Real.pi * (signAngle σ * (turns z.re + turns z.im)) :=
    contDiff_const.mul (contDiff_const.mul ((contDiff_turns.comp Complex.reCLM.contDiff).add
      (contDiff_turns.comp Complex.imCLM.contDiff)))
  exact (stepWord hU hV hJ σ).mul ((smul .one h.cos).add (smul hJ h.sin))

end IsWordSum

end Words

theorem isOpen_sheetPiece (i j : Fin 2) : IsOpen (sheetPiece i j) := by
  have h1 : ∀ l : Fin 2, IsOpen (pieceInterval l) := fun l => by
    fin_cases l
    exacts [isOpen_Ioo, isOpen_Ioo]
  have h2 : sheetPiece i j = {x | |x.1| < 1 / 10} ∩ ((fun x : ℝ × ℂ => x.2.re) ⁻¹' pieceInterval i ∩
      ((fun x : ℝ × ℂ => x.2.im) ⁻¹' pieceInterval j ∩ {x | 1 / 18 <
        ‖(x.2.re : UnitAddCircle)‖ ^ 2 + ‖(x.2.im : UnitAddCircle)‖ ^ 2})) := by
    ext x
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    simp only [mem_ofPred_eq, UnitAddCircle.norm_eq, Complex.normSq_apply, Complex.sub_re,
      Complex.sub_im, ← sq]
    refine ⟨fun h => by simpa using h (round x.2.re) (round x.2.im), fun h m n => h.trans_le ?_⟩
    exact add_le_add (sq_le_sq.2 (by simpa using round_le x.2.re m))
      (sq_le_sq.2 (by simpa using round_le x.2.im n))
  rw [h2]
  have hre : Continuous fun x : ℝ × ℂ => x.2.re := Complex.continuous_re.comp continuous_snd
  have him : Continuous fun x : ℝ × ℂ => x.2.im := Complex.continuous_im.comp continuous_snd
  refine (isOpen_lt continuous_fst.abs continuous_const).inter (((h1 i).preimage hre).inter
    (((h1 j).preimage him).inter (isOpen_lt continuous_const (.add (.pow ?_ 2) (.pow ?_ 2)))))
  · exact continuous_norm.comp ((AddCircle.continuous_mk' 1).comp hre)
  · exact continuous_norm.comp ((AddCircle.continuous_mk' 1).comp him)

section Sheet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {G : Type*} [Group G] [MulAction G N]
  {q : G → ℍ[ℝ]} {d : Fin 3 → G} {p : ℝ × ℂ → N} {x : ℝ × ℂ} {g : G}

/-- Segments in a sheet which are loops. -/
theorem IsSheet.isLoopWord (hp : IsSheet I d p) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hc : segment ℝ (0, ringPoint) x ⊆ sheet) (hx : p x = g • p (0, ringPoint)) :
    IsLoopWord e q (p (0, ringPoint)) fun A => (q g)⁻¹ * baseTransport (formPullback he p A) x := by
  obtain ⟨δ, hδ⟩ := exists_holonomy_eq (q := q) he isOpen_sheet hp.contMDiffOn hc hx
  intro s hs
  have h := hs.mul_holonomy ht δ
  simp only [hδ] at h
  exact h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ N] [BoundarylessManifold I N] in
/-- A sheet is injective on its pieces. -/
theorem IsSheet.injOn_sheetPiece (hp : IsSheet I d p) (i j : Fin 2) : InjOn p (sheetPiece i j) := by
  intro x hx y hy hxy
  have hs : ∀ {x : ℝ × ℂ}, x ∈ sheetPiece i j → x ∈ sheet := fun hx =>
    coreSheet_subset ((sheetPiece_subset i j).trans
      (union_subset coreHorizontal_subset coreVertical_subset) hx)
  obtain ⟨m, n, k, h⟩ := hp.exists_eq_add 1 x y (hs hx) (hs hy) (by rw [one_smul, hxy])
  have h0 : ∀ {l : ℤ}, |(l : ℝ)| < 1 → l = 0 := fun {l} hl => by
    have h1 : |l| < 1 := by exact_mod_cast hl
    exact Int.abs_lt_one_iff.1 h1
  have h1 : ∀ {l : Fin 2} {r r' : ℝ}, r ∈ pieceInterval l → r' ∈ pieceInterval l → |r' - r| < 1 :=
    fun {l r r'} hr hr' => by
      fin_cases l
      · exact abs_lt.2 ⟨by linarith [hr.2, hr'.1], by linarith [hr.1, hr'.2]⟩
      · exact abs_lt.2 ⟨by linarith [hr.2, hr'.1], by linarith [hr.1, hr'.2]⟩
  have hm : m = 0 := h0 (by
    rw [show (m : ℝ) = y.1 - x.1 by rw [h]; simp [latticeVector]]
    exact (abs_sub _ _).trans_lt (by linarith [hx.1, hy.1]))
  have hn : n = 0 := h0 (by
    rw [show (n : ℝ) = y.2.re - x.2.re by rw [h]; simp [latticeVector]]
    exact h1 hx.2.1 hy.2.1)
  have hk : k = 0 := h0 (by
    rw [show (k : ℝ) = y.2.im - x.2.im by rw [h]; simp [latticeVector]]
    exact h1 hx.2.2.1 hy.2.2.1)
  rw [h, hm, hn, hk, latticeVector_eq]
  simp

/-- **The values of one piece as a sum of transports.** -/
theorem IsSheet.exists_isTransportFunction (hp : IsSheet I d p) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) {X : (ι → N → ℍ[ℝ]) → ℂ → ℍ[ℝ]} (hX : IsWordSum e q (p (0, ringPoint)) X)
    (i j : Fin 2) {ρ : N → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ)
    (hρK : tsupport ρ ⊆ p '' sheetPiece i j) :
    ∃ s, IsTransportFunction e q (p (0, ringPoint)) s ∧ ∀ A, IsConnection I q A →
      (∀ x ∈ sheetPiece i j, s A (p x) = ρ (p x) •
        (baseTransport (formPullback he p A) x * X A x.2)) ∧
          ∀ y ∉ p '' sheetPiece i j, s A y = 0 := by
  have hc : ∀ x ∈ sheetPiece i j, segment ℝ (0, ringPoint) x ⊆ sheet := fun x hx => by
    rcases sheetPiece_subset i j hx with h | h
    · exact (convex_coreHorizontal.segment_subset (ringPoint_mem_coreHorizontal 0) h).trans
        (coreHorizontal_subset.trans coreSheet_subset)
    · exact (convex_coreVertical.segment_subset (ringPoint_mem_coreVertical 0) h).trans
        (coreVertical_subset.trans coreSheet_subset)
  obtain ⟨κ, _, f, W, hf, hW, h⟩ := hX
  choose s hs hs' using fun k => exists_isTransportFunction_segment he ht
    isOpen_sheet hp.isLocalDiffeomorphAt (isOpen_sheetPiece i j) (hp.injOn_sheetPiece i j) hc hρ hρK
    (f := fun x : ℝ × ℂ => f k x.2) ((hf k).comp contDiff_snd).contDiffOn
  refine ⟨fun A x => ∑ k, s k A x * W k A, .sum _ fun k _ => hW k _ (hs k), fun A hA =>
    ⟨fun x hx => ?_, fun y hy => Finset.sum_eq_zero fun k _ => ?_⟩⟩
  · rw [h, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hs' k A hA).1 x hx, mul_smul_comm, smul_smul, smul_mul_assoc]
    rfl
  · rw [(hs' k A hA).2 y hy, zero_mul]

end Sheet

end FurtherProofs.PropertyP
