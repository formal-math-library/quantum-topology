/-
Data for different lengths of two necks are linked.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.HoledPieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowFrames

/-!
# Linked lengths

Three pieces are joined in two necks.  The solutions on the pieces have no negative dimensions.  Let
one of the necks become a little longer, in a hole of the perturbation.  If both necks are long,
then all solutions on the way have positive dimensions.  So the data for all large lengths of the
necks are linked.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsJoinedRow`: data which are joined in two necks.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.exists_forall_areLinked`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- More parameters on which the data do not depend. -/
private theorem Family.HasDimensionsFrom.of_comp {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
    {ε : κ → ℝ} {W : F.Ends N ε} (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hN : ∀ k, (N k).IsMorse) (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    {Λ Λ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [FiniteDimensional ℝ Λ'] {P : Family F Λ}
    {Q : Perturbation F} (hP : P.IsOver W Q) {f : Λ' → Λ} {hf : ContDiff ℝ ∞ f} {U : Set Λ}
    {U' : Set Λ'} (hU : U ⊆ f '' U') (hΛ : finrank ℝ Λ' = finrank ℝ Λ) {m : ℤ}
    (h : (P.comp hf).HasDimensionsFrom W U' m) : P.HasDimensionsFrom W U m := by
  intro x d z hz hzU
  obtain ⟨l, hl, hlz⟩ := hU hzU
  have h1 : (P.comp hf).HasDimensionsFrom W {l} m := fun x d z hz hzl => h z hz (hzl ▸ hl)
  have h2 := h1.of_coincidesAt hE hE' hN hW (hP.comp hf).toIsCylindrical
    hP.toIsCylindrical (P.agreesAt_comp hf l).coincidesAt.symm
  rw [hΛ, add_sub_cancel_right] at h2
  exact h2 z hz hlz.symm

namespace LongNeck

variable
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M'] [MeasurableSpace M']
  [BorelSpace M'] [T2Space M'] [SigmaCompactSpace M']
  {L₁ : Type*} [TopologicalSpace L₁] [ChartedSpace H L₁] [IsManifold I ∞ L₁] [MeasurableSpace L₁]
  [BorelSpace L₁] [T2Space L₁] [SigmaCompactSpace L₁]
  {L₂ : Type*} [TopologicalSpace L₂] [ChartedSpace H L₂] [IsManifold I ∞ L₂] [MeasurableSpace L₂]
  [BorelSpace L₂] [T2Space L₂] [SigmaCompactSpace L₂]
  {L₃ : Type*} [TopologicalSpace L₃] [ChartedSpace H L₃] [IsManifold I ∞ L₃] [MeasurableSpace L₃]
  [BorelSpace L₃] [T2Space L₃] [SigmaCompactSpace L₃]
  {T' : MetricFrame I M' 4} {T₁ : MetricFrame I L₁ 4} {T₂ : MetricFrame I L₂ 4}
  {T₃ : MetricFrame I L₃ 4} {F' : QuaternionBundle T'} {F₁ : QuaternionBundle T₁}
  {F₂ : QuaternionBundle T₂} {F₃ : QuaternionBundle T₃} {s' : M' → ℝ} {s₁ : L₁ → ℝ} {s₂ : L₂ → ℝ}
  {s₃ : L₃ → ℝ} {r r' c e a b : ℝ} {X : LongNeck T₁ s₁ T' s' T r} {Y : LongNeck T₂ s₂ T₃ s₃ T' r'}
  {η η' κ κ' : Type*} {K : η → SliceDatum J} {K' : η' → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
  {W' : F'.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {P₁ : Family F₁ Unit} {P₂ : Family F₂ Unit}
  {P₃ : Family F₃ Unit}

/-- **Data on three pieces** which are joined in two necks.  If the first neck is longer by `a` and
the second one by `b`, the datum `p` is joined from `P₁`, `P₂` and `P₃`, and `x` is the datum on the
last two pieces. -/
structure IsJoinedRow (hX : X.JoinsEnds F W₁ W') (hY : Y.JoinsEnds F' W₂ W₃) (S : Slab r)
    (S' : Slab r') (ha : 0 ≤ a) (hb : 0 ≤ b) (c : ℝ) (P₁ : Family F₁ Unit) (P₂ : Family F₂ Unit)
    (P₃ : Family F₃ Unit) (x : Family F' Unit) (p : Family F Unit) : Prop where
  left {C : Set M} (hC : IsCompact C) (hG : ∀ y ∉ C, (X.longer S a).toFun y = 1) :
    (hX.lengthened S ha).IsHalfAt c (p.stretch hC hG) () P₁ ()
  right {C : Set M} (hC : IsCompact C) (hG : ∀ y ∉ C, (X.longer S a).toFun y = 1) :
    (hX.lengthened S ha).swap.IsHalfAt c (p.stretch hC hG) () x ()
  right_left {C : Set M'} (hC : IsCompact C) (hG : ∀ y ∉ C, (Y.longer S' b).toFun y = 1) :
    (hY.lengthened S' hb).IsHalfAt c (x.stretch hC hG) () P₂ ()
  right_right {C : Set M'} (hC : IsCompact C) (hG : ∀ y ∉ C, (Y.longer S' b).toFun y = 1) :
    (hY.lengthened S' hb).swap.IsHalfAt c (x.stretch hC hG) () P₃ ()

variable [Finite η] [Finite η'] [Finite κ] [Finite κ']
  (hX : X.JoinsEnds F W₁ W') (hX' : X.HasOuterEnds W₁ W' W) (hY : Y.JoinsEnds F' W₂ W₃)
  (hY' : Y.HasOuterEnds W₂ W₃ W') {S : Slab r} {S' : Slab r'} {G : ℝ → T.Stretch}
  (hG : ∀ b ≥ 0, X.IsStretchedRight (G b) (Y.longer S' b))
  (hG1 : ∀ b ≥ 0, ∀ y, 0 < W.time y → (G b).toFun y = 1) (hE : finrank ℝ E = 4)
  (hE' : finrank ℝ E' = 3) (hK : ∀ k, (K k).IsMorse) (hK' : ∀ k, (K' k).IsMorse)
  (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hL₁ : ∀ U : Set L₁, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₁.time y)
  (hL₂ : ∀ U : Set L₂, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₂.time y)
  (hL₃ : ∀ U : Set L₃, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₃.time y) (hce : c ≤ e) (her : e < r)
  {Q : Perturbation F} {ρ d ℓ : ℝ → ℝ}
include hX' hY' hG hG1 hE hE' hK hK' hN hN' hM hL₁ hL₂ hL₃ hce her

section Holes

variable {ι : Type*} {l : Filter ι} {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
  (hal : Tendsto a l atTop) (hbl : Tendsto b l atTop) {x : ι → Family F' Unit}
  {p : ι → Family F Unit}
  (hp : ∀ i, IsJoinedRow hX hY S S' (ha i) (hb i) c P₁ P₂ P₃ (x i) (p i)) {R : ι → Family F ℝ}
include hal hbl hp

/-- **A hole in the first neck.** -/
private theorem eventually_hasDimensionsFrom_left (hS : S.IsHole e ρ d ℓ)
    (h₁ : P₁.HasHole W₁ X.isNeckTime_left S ρ d ℓ 1) (h₂ : P₂.IsCylindrical W₂)
    (h₃ : P₃.IsCylindrical W₃) (hm₂ : P₂.HasDimensionsFrom W₂ univ 0)
    (hm₃ : P₃.HasDimensionsFrom W₃ univ 0) (hR : ∀ i, (R i).IsOver W Q)
    (hR' : ∀ i t, (R i).IsChangedAt t (p i) ()
      ((hX.lengthened S (ha i)).longer (S.lengthened (ha i)) (ℓ t)).toFun fun y =>
        1 - d t * ρ ((hX.lengthened S (ha i)).time y + (r + a i / 2))) :
    ∀ᶠ i in l, (R i).HasDimensionsFrom W (Icc 0 1) 1 := by
  obtain ⟨Q₁, h1, h2, h3⟩ := h₁
  have he : 0 ≤ e := S.nonneg.trans (S.lt.le.trans hS.upper_le)
  have h4 : ContDiff ℝ ∞ fun q : ℝ × Unit × Unit => q.1 := contDiff_fst
  have h5 : ContDiff ℝ ∞ fun _ : Unit × Unit => () := contDiff_const
  have hC := W.isEndSystem.isCompact_le 0
  have hC1 (i) (y) (hy : y ∉ {y | W.time y ≤ 0}) : (X.longer S (a i)).toFun y = 1 :=
    hX.longer_eq_one_of_time_pos S (ha i) hX' y (not_le.1 hy)
  have hC' := W'.isEndSystem.isCompact_le 0
  have hC1' (i) (y) (hy : y ∉ {y | W'.time y ≤ 0}) : (Y.longer S' (b i)).toFun y = 1 :=
    hY.longer_eq_one_of_time_pos S' (hb i) hY' y (not_le.1 hy)
  have h6 := eventually_hasDimensionsFrom_lengthened (l := l) (P := fun i => (R i).comp h4)
    (P' := fun i => (x i).comp h5) hX hX' hY hY' S S' ha hb hal hbl (fun i => hG _ (hb i))
    (fun i => hG1 _ (hb i)) hE hE' hK hK' hN hN' hL₁ hL₂ hL₃ h1 h₂ h₃ he her hC hC1 hC' hC1'
    (fun i q => (((hp i).left hC (hC1 i)).hole hce he ((hR' i q.1).stretch hC (hC1 i))
      (h2 q.1)).congr_whole ⟨rfl, fun _ _ => rfl⟩)
    (fun i q => ((((hp i).right hC (hC1 i)).hole_swap hce (hS.lengthened (ha i))
      ((hR' i q.1).stretch hC (hC1 i))).congr ((x i).agreesAt_comp h5 q.2).coincidesAt.symm
        ).congr_whole ⟨rfl, fun _ _ => rfl⟩)
    (fun i q => (((hp i).right_left hC' (hC1' i)).mono hce).congr_whole ⟨rfl, fun _ _ => rfl⟩)
    (fun i q => (((hp i).right_right hC' (hC1' i)).mono hce).congr_whole ⟨rfl, fun _ _ => rfl⟩)
    isCompact_Icc isCompact_univ isCompact_univ h3 hm₂ hm₃
  filter_upwards [h6] with i h7
  refine h7.of_comp hE hE' (Sum.rec hN hN') hM (hR i) (fun t ht => ?_) ?_
  · exact ⟨(t, (), ()), ⟨ht, trivial, trivial⟩, rfl⟩
  · simp [finrank_zero_of_subsingleton]

/-- **A hole in the second neck.** -/
private theorem eventually_hasDimensionsFrom_right (hS : S'.IsHole e ρ d ℓ)
    (h₁ : P₁.IsCylindrical W₁) (h₂ : P₂.HasHole W₂ Y.isNeckTime_left S' ρ d ℓ 1)
    (h₃ : P₃.IsCylindrical W₃) (hm₁ : P₁.HasDimensionsFrom W₁ univ 0)
    (hm₃ : P₃.HasDimensionsFrom W₃ univ 0) (hR : ∀ i, (R i).IsOver W Q)
    {g : ι → ℝ → M → Matrix (Fin 4) (Fin 4) ℝ} {f : ι → ℝ → M → ℝ}
    (hR' : ∀ i t, (R i).IsChangedAt t (p i) () (g i t) (f i t)) {R' : ι → Family F' ℝ}
    (hR'' : ∀ i t, (R' i).IsChangedAt t (x i) ()
      ((hY.lengthened S' (hb i)).longer (S'.lengthened (hb i)) (ℓ t)).toFun fun y =>
        1 - d t * ρ ((hY.lengthened S' (hb i)).time y + (r' + b i / 2)))
    (hg : ∀ i t y, s₁ y < 2 * (r + a i / 2) → g i t ((hX.lengthened S (ha i)).left y) = 1 ∧
      f i t ((hX.lengthened S (ha i)).left y) = 1)
    (hg' : ∀ i t y, s' y < 2 * (r + a i / 2) → g i t ((hX.lengthened S (ha i)).right y) =
        ((hY.lengthened S' (hb i)).longer (S'.lengthened (hb i)) (ℓ t)).toFun y ∧
      f i t ((hX.lengthened S (ha i)).right y) =
        1 - d t * ρ ((hY.lengthened S' (hb i)).time y + (r' + b i / 2))) :
    ∀ᶠ i in l, (R i).HasDimensionsFrom W (Icc 0 1) 1 := by
  obtain ⟨Q₂, h1, h2, h3⟩ := h₂
  have he : 0 ≤ e := S'.nonneg.trans (S'.lt.le.trans hS.upper_le)
  have h4 : ContDiff ℝ ∞ fun q : Unit × ℝ × Unit => q.2.1 := contDiff_fst.comp contDiff_snd
  have h5 : ContDiff ℝ ∞ fun q : ℝ × Unit => q.1 := contDiff_fst
  have hC := W.isEndSystem.isCompact_le 0
  have hC1 (i) (y) (hy : y ∉ {y | W.time y ≤ 0}) : (X.longer S (a i)).toFun y = 1 :=
    hX.longer_eq_one_of_time_pos S (ha i) hX' y (not_le.1 hy)
  have hC' := W'.isEndSystem.isCompact_le 0
  have hC1' (i) (y) (hy : y ∉ {y | W'.time y ≤ 0}) : (Y.longer S' (b i)).toFun y = 1 :=
    hY.longer_eq_one_of_time_pos S' (hb i) hY' y (not_le.1 hy)
  have h6 := eventually_hasDimensionsFrom_lengthened (l := l) (P := fun i => (R i).comp h4)
    (P' := fun i => (R' i).comp h5) hX hX' hY hY' S S' ha hb hal hbl (fun i => hG _ (hb i))
    (fun i => hG1 _ (hb i)) hE hE' hK hK' hN hN' hL₁ hL₂ hL₃ h₁ h1 h₃ he her hC hC1 hC' hC1'
    (fun i q => (((hp i).left hC (hC1 i)).change ((hR' i q.2.1).stretch hC (hC1 i))
      (P₁.isChangedAt_refl ()) hce fun y hy => hg i q.2.1 y (by linarith)).congr_whole
        ⟨rfl, fun _ _ => rfl⟩)
    (fun i q => ((((hp i).right hC (hC1 i)).change ((hR' i q.2.1).stretch hC (hC1 i))
      (hR'' i q.2.1) hce fun y hy => hg' i q.2.1 y (by linarith)).congr
        ((R' i).agreesAt_comp h5 q.2).coincidesAt.symm).congr_whole ⟨rfl, fun _ _ => rfl⟩)
    (fun i q => (((hp i).right_left hC' (hC1' i)).hole hce he ((hR'' i q.1).stretch hC' (hC1' i))
      (h2 q.1)).congr_whole ⟨rfl, fun _ _ => rfl⟩)
    (fun i q => (((hp i).right_right hC' (hC1' i)).hole_swap hce (hS.lengthened (hb i))
      ((hR'' i q.1).stretch hC' (hC1' i))).congr_whole ⟨rfl, fun _ _ => rfl⟩) isCompact_univ
    isCompact_Icc isCompact_univ hm₁ h3 hm₃
  filter_upwards [h6] with i h7
  refine h7.of_comp hE hE' (Sum.rec hN hN') hM (hR i) (fun t ht => ?_) ?_
  · exact ⟨((), t, ()), ⟨trivial, ht, trivial⟩, rfl⟩
  · simp [finrank_zero_of_subsingleton]

end Holes

section Lengths

variable {D : ℝ → ℝ → Family F Unit} {x : ℝ → Family F' Unit}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  (hD : ∀ {a b} (ha : 0 ≤ a) (hb : 0 ≤ b), IsJoinedRow hX hY S S' ha hb c P₁ P₂ P₃ (x b) (D a b))
  (hDI : ∀ a ≥ 0, ∀ b ≥ 0, (D a b).IsIn W Q 𝒟) (hQ : ∀ y ∈ Q.support, 0 < W.time y)
  (h𝒟 : ∀ {G τ τ'} {f : M → ℝ}, (G, τ) ∈ 𝒟 →
    (∀ A, F.IsConnection A → ∀ x, τ' A x = f x • τ A x) → (G, τ') ∈ 𝒟)
include hD hDI hQ h𝒟

/-- **The first neck becomes longer.** -/
private theorem eventually_areLinked_left (h₁ : P₁.IsStretchable W₁ X.isNeckTime_left S e 1)
    (h₂ : P₂.IsCylindrical W₂) (h₃ : P₃.IsCylindrical W₃) (hm₂ : P₂.HasDimensionsFrom W₂ univ 0)
    (hm₃ : P₃.HasDimensionsFrom W₃ univ 0) {G' : ℝ → T.Stretch}
    {τ : (M → FormSpace) → M → FormSpace}
    (hDX : ∀ b ≥ 0, ∀ a ≥ 0, X.IsLengthOf S (G' b) τ a (D a b)) :
    ∃ δ > 0, ∀ u > 0, u ≤ δ → ∀ {a b : ℕ × ℕ → ℝ}, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      Tendsto a atTop atTop → Tendsto b atTop atTop →
        ∀ᶠ i in atTop, Family.AreLinked W Q 𝒟 (D (a i) (b i)) (D (a i + u) (b i)) := by
  obtain ⟨δ, hδ, h⟩ := h₁
  refine ⟨δ, hδ, fun u hu huδ {a b} ha hb hal hbl => ?_⟩
  obtain ⟨ρ, d, ℓ, rfl, hS, h1, hS', h1'⟩ := h u hu huδ
  have ha' (i) : 0 ≤ a i + ℓ 1 := add_nonneg (ha i) hu.le
  have hal' : Tendsto (fun i => a i + ℓ 1) atTop atTop := tendsto_atTop_add_const_right _ _ hal
  have her' : e ≤ 2 * r := by linarith [X.pos]
  choose R hR hR' using fun i => hX.exists_isHoled hX' (fun a ha => hDI a ha (b i) (hb i))
    (hDX (b i) (hb i)) hQ h𝒟 (ha i) hS her'
  choose R₁ hR₁ hR₁' using fun i => hX.exists_isHoled hX' (fun a ha => hDI a ha (b i) (hb i))
    (hDX (b i) (hb i)) hQ h𝒟 (ha' i) hS' her'
  have h2 := eventually_hasDimensionsFrom_left hX hX' hY hY' hG hG1 hE hE' hK hK' hN hN' hM hL₁ hL₂
    hL₃ hce her ha hb hal hbl (fun i => hD (ha i) (hb i)) hS h1 h₂ h₃ hm₂ hm₃
    (fun i => (hR i).toIsOver) fun i => (hR' i).isChangedAt hX (hDX _ (hb i) _ (ha i)) (ha i)
      hS.length_nonneg
  have h3 := eventually_hasDimensionsFrom_left hX hX' hY hY' hG hG1 hE hE' hK hK' hN hN' hM hL₁ hL₂
    hL₃ hce her ha' hb hal' hbl (fun i => hD (ha' i) (hb i)) hS' h1' h₂ h₃ hm₂ hm₃
    (fun i => (hR₁ i).toIsOver) fun i => (hR₁' i).isChangedAt hX (hDX _ (hb i) _ (ha' i)) (ha' i)
      hS'.length_nonneg
  filter_upwards [h2, h3] with i h4 h5
  exact (hR' i).areLinked hE hE' (Sum.rec hN hN') hM (fun h h' => h𝒟 (f := fun _ => 1) h
    fun A hA x => by rw [h' A hA, one_smul]) hS (hR₁' i) (hR i) (hR₁ i) h4 h5
    (hDX _ (hb i) _ (ha i)) (hDX _ (hb i) _ (ha' i))

omit hDI hQ in
/-- **The second neck becomes longer.** -/
private theorem eventually_areLinked_right (h₁ : P₁.IsCylindrical W₁)
    (h₂ : P₂.IsStretchable W₂ Y.isNeckTime_left S' e 1) (h₃ : P₃.IsCylindrical W₃)
    (hm₁ : P₁.HasDimensionsFrom W₁ univ 0) (hm₃ : P₃.HasDimensionsFrom W₃ univ 0)
    (her' : e ≤ 2 * r') {M₁₂ : Type*} [TopologicalSpace M₁₂] [ChartedSpace H M₁₂]
    [IsManifold I ∞ M₁₂]
    {T₁₂ : MetricFrame I M₁₂ 4} {F₁₂ : QuaternionBundle T₁₂} {v : M₁₂ → ℝ}
    {A : LongNeck T₁₂ v T₃ s₃ T r'} {W₁₂ : F₁₂.Ends (Sum.elim K' N) (Sum.elim (fun _ => 1) ε)}
    (hA : A.JoinsEnds F W₁₂ W₃) (hA' : A.HasOuterEnds W₁₂ W₃ W)
    (hAl : ∀ y ∈ X.left.source, A.time (X.left y) + r' ≤ 0)
    (hAr : ∀ y ∈ X.right.source, A.time (X.right y) = Y.time y) {G' : ℝ → T.Stretch}
    {τ : (M → FormSpace) → M → FormSpace} (hDI : ∀ a ≥ 0, ∀ b ≥ 0, (D a b).IsIn W Q 𝒟)
    (hQ : ∀ y ∈ Q.support, 0 < W.time y)
    (hDA : ∀ a ≥ 0, ∀ b ≥ 0, A.IsLengthOf S' (G' a) τ b (D a b)) {Q' : Perturbation F'}
    {G₁ : T'.Stretch} {τ₁ : (M' → FormSpace) → M' → FormSpace} (hxI : ∀ b ≥ 0, (x b).IsOver W' Q')
    (hQ' : ∀ y ∈ Q'.support, 0 < W'.time y) (hxY : ∀ b ≥ 0, Y.IsLengthOf S' G₁ τ₁ b (x b)) :
    ∃ δ > 0, ∀ u > 0, u ≤ δ → ∀ {a b : ℕ × ℕ → ℝ}, (∀ i, 0 ≤ a i) → (∀ i, 0 ≤ b i) →
      Tendsto a atTop atTop → Tendsto b atTop atTop →
        ∀ᶠ i in atTop, Family.AreLinked W Q 𝒟 (D (a i) (b i)) (D (a i) (b i + u)) := by
  obtain ⟨δ, hδ, h⟩ := h₂
  refine ⟨δ, hδ, fun u hu huδ {a b} ha hb hal hbl => ?_⟩
  obtain ⟨ρ, d, ℓ, rfl, hS, h1, hS', h1'⟩ := h u hu huδ
  have key {b : ℕ × ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) (hbl : Tendsto b atTop atTop) {ρ d ℓ : ℝ → ℝ}
      (hS : S'.IsHole e ρ d ℓ) (h1 : P₂.HasHole W₂ Y.isNeckTime_left S' ρ d ℓ 1)
      {R : ℕ × ℕ → Family F ℝ} (hR : ∀ i, (R i).IsIn W Q 𝒟)
      (hR' : ∀ i, A.IsHoled S' (G' (a i)) τ (b i) ρ d ℓ (R i)) :
      ∀ᶠ i in atTop, (R i).HasDimensionsFrom W (Icc 0 1) 1 := by
    choose R₁ hR₁ hR₁' using fun i => hY.exists_isHoled hY' (𝒟 := univ)
      (fun b hb => ⟨hxI b hb, fun _ => trivial⟩) hxY hQ' (fun _ _ => trivial) (hb i) hS her'
    refine eventually_hasDimensionsFrom_right hX hX' hY hY' hG hG1 hE hE' hK hK' hN hN' hM hL₁ hL₂
      hL₃ hce her ha hb hal hbl (fun i => hD (ha i) (hb i)) hS h₁ h1 h₃ hm₁ hm₃
      (fun i => (hR i).toIsOver) (fun i => (hR' i).isChangedAt hA (hDA _ (ha i) _ (hb i)) (hb i)
        hS.length_nonneg) (fun i => (hR₁' i).isChangedAt hY (hxY _ (hb i)) (hb i)
          hS.length_nonneg) (fun i t y hy => ?_) fun i t y hy => ?_
    · have h2 : y ∈ (hX.lengthened S (ha i)).left.source :=
        (hX.lengthened S (ha i)).isNeckHalf_left.source_eq.ge hy
      have h3 : A.time ((hX.lengthened S (ha i)).left y) + r' ≤ 0 := hAl _ h2.2
      have h3 : (hA.lengthened S' (hb i)).time ((hX.lengthened S (ha i)).left y) + (r' + b i / 2) ≤
          0 := by
        refine (sub_add_cancel _ _).trans_le ?_
        rwa [S'.flow_of_le (h3.trans S'.nonneg)]
      refine ⟨(hA.lengthened S' (hb i)).longer_eq_one _ (hS.length_nonneg t) fun h4 =>
        (S'.nonneg.trans_lt h4.1).not_ge h3, ?_⟩
      rw [hS.place_of_nonpos h3, mul_zero, sub_zero]
    · have h2 : y ∈ (hX.lengthened S (ha i)).right.source :=
        (hX.lengthened S (ha i)).isNeckHalf_right.source_eq.ge hy
      have h3 : A.time ((hX.lengthened S (ha i)).right y) = Y.time y := (hAr _ h2.2).trans
        (apply_moveEnds_of_const W'.disjoint_inl _ (fun k z hz =>
          eq_sub_of_add_eq (hY.time_of_mem_left hY' hz)) y)
      have h4 : (hA.lengthened S' (hb i)).time ((hX.lengthened S (ha i)).right y) =
          (hY.lengthened S' (hb i)).time y :=
        congrArg (fun t => S'.flow (b i) (t + r') - (r' + b i / 2)) h3
      rw [(hA.joinsEnds_lengthened S' (hb i)).longer_eq _ (hS.length_nonneg t),
        (hY.joinsEnds_lengthened S' (hb i)).longer_eq _ (hS.length_nonneg t), h4]
      exact ⟨rfl, rfl⟩
  have hb' (i) : 0 ≤ b i + ℓ 1 := add_nonneg (hb i) hu.le
  choose R hR hR' using fun i => hA.exists_isHoled hA' (hDI (a i) (ha i)) (hDA (a i) (ha i)) hQ h𝒟
    (hb i) hS her'
  choose R₁ hR₁ hR₁' using fun i => hA.exists_isHoled hA' (hDI (a i) (ha i)) (hDA (a i) (ha i)) hQ
    h𝒟 (hb' i) hS' her'
  filter_upwards [key hb hbl hS h1 hR hR', key hb' (tendsto_atTop_add_const_right _ _ hbl) hS' h1'
    hR₁ hR₁'] with i h4 h5
  exact (hR' i).areLinked hE hE' (Sum.rec hN hN') hM (fun h h' => h𝒟 (f := fun _ => 1) h
    fun A hA x => by rw [h' A hA, one_smul]) hS (hR₁' i) (hR i) (hR₁ i) h4 h5
    (hDA _ (ha i) _ (hb i)) (hDA _ (ha i) _ (hb' i))

/-- **All large lengths of the necks** are linked. -/
theorem exists_forall_areLinked (h₁ : P₁.IsStretchable W₁ X.isNeckTime_left S e 1)
    (h₂ : P₂.IsStretchable W₂ Y.isNeckTime_left S' e 1) (h₁' : P₁.IsCylindrical W₁)
    (h₂' : P₂.IsCylindrical W₂) (h₃ : P₃.IsCylindrical W₃) (hm₁ : P₁.HasDimensionsFrom W₁ univ 0)
    (hm₂ : P₂.HasDimensionsFrom W₂ univ 0) (hm₃ : P₃.HasDimensionsFrom W₃ univ 0)
    (her' : e ≤ 2 * r') {M₁₂ : Type*} [TopologicalSpace M₁₂] [ChartedSpace H M₁₂]
    [IsManifold I ∞ M₁₂] {T₁₂ : MetricFrame I M₁₂ 4} {F₁₂ : QuaternionBundle T₁₂} {v : M₁₂ → ℝ}
    {A : LongNeck T₁₂ v T₃ s₃ T r'} {W₁₂ : F₁₂.Ends (Sum.elim K' N) (Sum.elim (fun _ => 1) ε)}
    (hA : A.JoinsEnds F W₁₂ W₃) (hA' : A.HasOuterEnds W₁₂ W₃ W)
    (hAl : ∀ y ∈ X.left.source, A.time (X.left y) + r' ≤ 0)
    (hAr : ∀ y ∈ X.right.source, A.time (X.right y) = Y.time y) {G₁ G₂ : ℝ → T.Stretch}
    {τ : (M → FormSpace) → M → FormSpace}
    (hDX : ∀ b ≥ 0, ∀ a ≥ 0, X.IsLengthOf S (G₁ b) τ a (D a b))
    (hDA : ∀ a ≥ 0, ∀ b ≥ 0, A.IsLengthOf S' (G₂ a) τ b (D a b)) {Q' : Perturbation F'}
    {G₃ : T'.Stretch} {τ' : (M' → FormSpace) → M' → FormSpace} (hxI : ∀ b ≥ 0, (x b).IsOver W' Q')
    (hQ' : ∀ y ∈ Q'.support, 0 < W'.time y) (hxY : ∀ b ≥ 0, Y.IsLengthOf S' G₃ τ' b (x b)) :
    ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, ∀ m' ≥ k, ∀ n' ≥ k,
      Family.AreLinked W Q 𝒟 (D (m : ℕ) (n : ℕ)) (D (m' : ℕ) (n' : ℕ)) := by
  obtain ⟨δ, hδ, h1⟩ := eventually_areLinked_left hX hX' hY hY' hG hG1 hE hE' hK hK' hN hN' hM hL₁
    hL₂ hL₃ hce her hD hDI hQ h𝒟 h₁ h₂' h₃ hm₂ hm₃ hDX
  obtain ⟨δ', hδ', h2⟩ := eventually_areLinked_right hX hX' hY hY' hG hG1 hE hE' hK hK' hN hN' hM
    hL₁ hL₂ hL₃ hce her hD h𝒟 h₁' h₂ h₃ hm₁ hm₃ her' hA hA' hAl hAr hDI hQ hDA hxI hQ' hxY
  have hNN : ∀ k, (Sum.elim N N' k).IsMorse := Sum.rec hN hN'
  have hc {G τ τ'} (h : (G, τ) ∈ 𝒟) (h' : ∀ A, F.IsConnection A → τ' A = τ A) : (G, τ') ∈ 𝒟 :=
    h𝒟 (f := fun _ => 1) h fun A hA x => by rw [h' A hA, one_smul]
  -- a short step
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min hδ hδ')
  set u : ℝ := 1 / (k + 1) with hu
  have hu0 : 0 < u := Nat.one_div_pos_of_nat
  -- steps of length one
  have h3 {f : ℝ → Family F Unit} {t : ℝ}
      (h : ∀ j ∈ Finset.range (k + 1), Family.AreLinked W Q 𝒟 (f (t + j * u)) (f (t + j * u + u))) :
      Family.AreLinked W Q 𝒟 (f t) (f (t + 1)) := by
    have h4 (j : ℕ) (hj : j ≤ k) : Family.AreLinked W Q 𝒟 (f t) (f (t + (j + 1 : ℕ) * u)) := by
      induction j with
      | zero => simpa using h 0 (by simp)
      | succ j ih =>
        have h5 := h (j + 1) (Finset.mem_range.2 (by omega))
        rw [show t + (j + 1 : ℕ) * u + u = t + (j + 1 + 1 : ℕ) * u by push_cast; ring] at h5
        exact (ih (by omega)).trans hE hE' hNN hM hc h5
    have h5 : ((k + 1 : ℕ) : ℝ) * u = 1 := by
      rw [hu]
      push_cast
      field_simp
    exact h5 ▸ h4 k le_rfl
  have h4 {c : ℕ × ℕ → ℕ} (hc : Tendsto c atTop atTop) (j : ℕ) :
      Tendsto (fun i => (c i : ℝ) + j * u) atTop (atTop : Filter ℝ) :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hc)
  have h5 : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_fst.mono_left (prod_atTop_atTop_eq (α := ℕ) (β := ℕ)).ge
  have h6 : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop :=
    tendsto_snd.mono_left (prod_atTop_atTop_eq (α := ℕ) (β := ℕ)).ge
  have h7 : ∀ᶠ i : ℕ × ℕ in atTop,
      Family.AreLinked W Q 𝒟 (D (i.1 : ℕ) (i.2 : ℕ)) (D ((i.1 : ℕ) + 1) (i.2 : ℕ)) := by
    have h8 := (Finset.range (k + 1)).eventually_all.2 fun j _ =>
      h1 u hu0 (hk.le.trans (min_le_left _ _)) (a := fun i => i.1 + j * u) (b := fun i => i.2)
        (fun i => by positivity) (fun i => by positivity) (h4 h5 j) (by simpa using h4 h6 0)
    exact h8.mono fun i => h3 (f := fun t => D t i.2)
  have h8 : ∀ᶠ i : ℕ × ℕ in atTop,
      Family.AreLinked W Q 𝒟 (D (i.1 : ℕ) (i.2 : ℕ)) (D (i.1 : ℕ) ((i.2 : ℕ) + 1)) := by
    have h9 := (Finset.range (k + 1)).eventually_all.2 fun j _ =>
      h2 u hu0 (hk.le.trans (min_le_right _ _)) (a := fun i => i.1) (b := fun i => i.2 + j * u)
        (fun i => by positivity) (fun i => by positivity) (by simpa using h4 h5 0) (h4 h6 j)
    exact h9.mono fun i => h3 (f := fun t => D i.1 t)
  obtain ⟨i, hi⟩ := eventually_atTop.1 (h7.and h8)
  set l := max i.1 i.2
  have h9 {m n : ℕ} (hm : l ≤ m) (hn : l ≤ n) : (m, n) ≥ i :=
    ⟨(le_max_left _ _).trans hm, (le_max_right _ _).trans hn⟩
  have h10 (m : ℕ) (hm : l ≤ m) :
      Family.AreLinked W Q 𝒟 (D (l : ℕ) (l : ℕ)) (D (m : ℕ) (l : ℕ)) := by
    induction m, hm using Nat.le_induction with
    | base =>
      have h10 := (hi _ (h9 le_rfl le_rfl)).1
      exact h10.trans hE hE' hNN hM hc (h10.symm hE hE' hNN hM)
    | succ m hm ih => exact_mod_cast ih.trans hE hE' hNN hM hc (hi _ (h9 hm le_rfl)).1
  have h11 (m : ℕ) (hm : l ≤ m) (n : ℕ) (hn : l ≤ n) :
      Family.AreLinked W Q 𝒟 (D (l : ℕ) (l : ℕ)) (D (m : ℕ) (n : ℕ)) := by
    induction n, hn using Nat.le_induction with
    | base => exact h10 m hm
    | succ n hn ih => exact_mod_cast ih.trans hE hE' hNN hM hc (hi _ (h9 hm hn)).2
  exact ⟨l, fun m hm n hn m' hm' n' hn' =>
    ((h11 m hm n hn).symm hE hE' hNN hM).trans hE hE' hNN hM hc (h11 m' hm' n' hn')⟩

end Lengths

end LongNeck

end FurtherProofs.InstantonKnot
