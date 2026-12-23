/-
The signs of a neck of an orbifold in the frames of other metrics.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Reframed
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.UniqueNeckSign
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FrameOrientations

/-!
# The signs of necks of orbifolds in other frames

A four-orbifold has a neck, for one metric and for another one which differs from it on one half
only.  The signs of longer and longer necks are the same for both, if the signs of the orbifold and
of the half are given in the frames of both metrics.  All metrics are joined by straight lines.

## Main results

* `FurtherProofs.Orbifold.LongNeck.IsNeckSign.eventuallyEq_left`,
  `FurtherProofs.Orbifold.LongNeck.IsNeckSign.eventuallyEq_right`: **the signs of a neck do
  not depend on the frames** of the whole and of one half.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Straight

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- The segment from a matrix to `1`. -/
private theorem IsStraight.line_one (h : IsStraight A) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsStraight ((1 - c) • A + c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have h1 := h.shrink (c := 1 - c) ⟨sub_nonneg.2 hc.2, sub_le_self _ hc.1⟩
  rwa [sub_sub_cancel, add_comm] at h1

private theorem IsStraight.inv (h : IsStraight A) : IsStraight A⁻¹ := fun c hc => by
  have h1 := (h.line_one hc).det_pos
  have h2 : (1 - c) • (1 : Matrix (Fin n) (Fin n) ℝ) + c • A⁻¹ = ((1 - c) • A + c • 1) * A⁻¹ := by
    rw [add_mul, smul_mul_assoc, smul_mul_assoc, Matrix.mul_nonsing_inv _ h.det_pos.ne'.isUnit,
      one_mul]
  rw [h2, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_pos h1 (inv_pos.2 h.det_pos)

/-- Determinants of matrices which differ in one row. -/
private theorem det_line {A B : Matrix (Fin 4) (Fin 4) ℝ} (h : ∀ i ≠ 0, A i = B i) (c : ℝ) :
    ((1 - c) • A + c • B).det = (1 - c) • A.det + c • B.det := by
  have h1 : B = A.updateRow 0 (B 0) := funext fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Matrix.updateRow_self]
    · rw [Matrix.updateRow_ne hi, h i hi]
  have h2 : (1 - c) • A + c • B = A.updateRow 0 ((1 - c) • A 0 + c • B 0) := funext fun i => by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [Matrix.updateRow_self]
      rfl
    · rw [Matrix.updateRow_ne hi]
      show (1 - c) • A i + c • B i = A i
      rw [← h i hi, ← add_smul, sub_add_cancel, one_smul]
  rw [h2, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self, ← h1]
  rfl

/-- The segment between two matrices, if the first vector of the frame is changed. -/
private theorem isStraight_line {A : Matrix (Fin 4) (Fin 4) ℝ} {p : ℝ} (h : IsStraight A)
    (h' : IsStraight ((1 + p • Matrix.single 0 0 1) * A)) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsStraight ((1 - c) • A + c • ((1 + p • Matrix.single 0 0 1) * A)) := fun b hb => by
  have h1 (B : Matrix (Fin 4) (Fin 4) ℝ) : (1 - b) • (1 : Matrix (Fin 4) (Fin 4) ℝ) +
      b • ((1 - c) • A + c • B) = (1 - c) • ((1 - b) • 1 + b • A) + c • ((1 - b) • 1 + b • B) := by
    module
  rw [h1, det_line fun i hi => ?_]
  · exact convex_Ioi (0 : ℝ) (h b hb) (h' b hb) (sub_nonneg.2 hc.2) hc.1 (sub_add_cancel 1 c)
  · refine congrArg (fun v => (1 - b) • (1 : Matrix (Fin 4) (Fin 4) ℝ) i + b • v)
      (funext fun j => ?_)
    rw [add_mul, one_mul]
    simp [hi]

end Straight

namespace LongNeck

open InstantonKnot (ImaginaryForm Orientation Slab TimeChange)
open QuaternionBundle QuaternionBundle.Ends

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {L : Type*}
  [TopologicalSpace L] [OrbifoldSpace I L] {T : MetricFrame I L 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {δ : η → ℝ} {ε : κ → ℝ} {W : F.Ends (Sum.elim K N) (Sum.elim δ ε)}

omit [I.Boundaryless] in
/-- Metrics which change on the neck, in frames which change off the neck. -/
private theorem isStraight_mul_mul {s : L → ℝ}
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) {x : L}
    {P G G₁ B : Matrix (Fin 4) (Fin 4) ℝ} (hP : IsStraight P) (hP₁ : s x = -1 → P = 1)
    (hG : IsUnit G.det) (hB : G₁ * G⁻¹ = B) (hB' : IsStraight B⁻¹) (hB₁ : 0 < W.time x → B = 1)
    (hPG : ∀ c ∈ Icc (0 : ℝ) 1, IsStraight ((1 - c) • G + c • (P * G)))
    (hG₁ : ∀ c ∈ Icc (0 : ℝ) 1, IsStraight ((1 - c) • G₁ + c • G)) :
    IsStraight (P * G * G₁⁻¹) ∧ ∀ c ∈ Icc (0 : ℝ) 1, IsStraight ((1 - c) • G₁ + c • (P * G)) := by
  have h1 : G * G₁⁻¹ = B⁻¹ := by
    rw [← hB, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hG]
  rw [mul_assoc, h1]
  by_cases h2 : 0 < W.time x
  · have h3 : G₁ = G := by
      rw [← Matrix.nonsing_inv_mul_cancel_right _ G₁ hG, hB, hB₁ h2, one_mul]
    rw [hB₁ h2, inv_one, mul_one, h3]
    exact ⟨hP, hPG⟩
  · rw [hP₁, one_mul, one_mul]
    · exact ⟨hB', hG₁⟩
    refine hs.eq_neg_one x fun h => h2 ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact W.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨.inl k, hk⟩)

/-- The ends are moved in the same way in other frames. -/
private theorem moveEnds_inFrames {G : T.Stretch} (hG : ∀ x, 0 < W.time x → G.toFun x = 1)
    (c : TimeChange) (x : L) : moveEnds (fun k => ((W.inFrames hG).toEnd (.inl k)).toEnd) c x =
      moveEnds (fun k => (W.toEnd (.inl k)).toEnd) c x := by
  by_cases hx : x ∈ ⋃ k, (W.toEnd (.inl k)).toEnd.map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, rfl⟩ := (W.toEnd (.inl k)).toEnd.map.image_source_eq_target.superset hk
    have h0 (p : ℝ × (K k).Slice) : ((W.inFrames hG).toEnd (.inl k)).toEnd.map p =
        (W.toEnd (.inl k)).toEnd.map p :=
      (W.stretch_map le_rfl hG (.inl k) p).trans (by rw [mul_zero, add_zero]; rfl)
    rw [moveEnds_map W.disjoint_inl c k hp]
    refine (congrArg _ (h0 p).symm).trans ((moveEnds_map (W.inFrames hG).disjoint_inl c k
      ((((W.inFrames hG).endAt (.inl k)).mem_source_map p).2
        (((W.endAt (.inl k)).mem_source_map p).1 hp))).trans (h0 _))
  · rw [moveEnds_of_notMem hx, moveEnds_of_notMem fun h => hx ?_]
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨k, ((W.target_stretch le_rfl hG (.inl k)).subset hk).1⟩

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] [MeasurableSpace L] [BorelSpace L] [T2Space L] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] [MeasurableSpace E₂]
  [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] {T : MetricFrame I M 4} {T' T₁' : MetricFrame I₁ L 4}
  {T'' T₁'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {F₁' : QuaternionBundle T₁'}
  {F₁'' : QuaternionBundle T₁''} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W₁' : F₁'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₁'' : F₁''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Q : Perturbation F} {Q' : Perturbation F'}
  {Q'' : Perturbation F''} {Q₁' : Perturbation F₁'} {Q₁'' : Perturbation F₁''} {q : κ ⊕ κ' → ℕ}
  {q' : η ⊕ κ → ℕ} {q'' : η ⊕ κ' → ℕ}
  {d : ∀ k, (Sum.elim N N' k).CriticalClass → ZMod 2}
  {d' : ∀ k, (Sum.elim K N k).CriticalClass → ZMod 2}
  {d'' : ∀ k, (Sum.elim K N' k).CriticalClass → ZMod 2} {o : ∀ k, (Sum.elim N N' k).Signs}
  {o' : ∀ k, (Sum.elim K N k).Signs} {o'' : ∀ k, (Sum.elim K N' k).Signs}
  {σ : W.SignSystem Q q d o} {σ' : W'.SignSystem Q' q' d' o'} {σ'' : W''.SignSystem Q'' q'' d'' o''}
  {σ₁' : W₁'.SignSystem Q₁' q' d' o'} {σ₁'' : W₁''.SignSystem Q₁'' q'' d'' o''}
  {G G₁ : T.Stretch} {hG : ∀ x, 0 < W.time x → G.toFun x = 1}
  {hG₁ : ∀ x, 0 < W.time x → G₁.toFun x = 1}
  {σ₀ : (W.inFrames hG).SignSystem (Q.inFrames W hG) q d o}
  {σ₁ : (W.inFrames hG₁).SignSystem (Q.inFrames W hG₁) q d o}
  {X : LongNeck T' s T'' s' (T.stretch G) r} {Y : LongNeck T₁' s T₁'' s' (T.stretch G₁) r}
  {S : Slab r} {ι : Type*} {l : Filter ι} {a : ι → ℝ} {ha : ∀ i, 0 ≤ a i} {χ : ι → ℤ}
  {hX : X.JoinsEnds (F.stretch G) W' W''} {hXW : X.HasOuterEnds W' W'' (W.inFrames hG)}
  {hY : Y.JoinsEnds (F.stretch G₁) W₁' W₁''} {hYW : Y.HasOuterEnds W₁' W₁'' (W.inFrames hG₁)}
  {Λ' Λ'' : Type} [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ'']
  [NormedSpace ℝ Λ''] {P' : Family F' Λ'} {P₁' : Family F₁' Λ'} {P'' : Family F'' Λ''}
  {P₁'' : Family F₁'' Λ''}

/-- The signs of a neck for families which are given in other frames, too. -/
private theorem IsNeckSignFor.of_isReframed [Finite κ] [Finite κ'] [FiniteDimensional ℝ Λ']
    [FiniteDimensional ℝ Λ''] {hP' : P'.IsOver W' Q'} {hP₁' : P₁'.IsOver W₁' Q₁'}
    {hP'' : P''.IsOver W'' Q''} {hP₁'' : P₁''.IsOver W₁'' Q₁''}
    (h : IsNeckSignFor hY hYW S l ha σ₁ σ₁' σ₁'' hP₁' hP₁'' χ) (hl : Tendsto a l atTop)
    (hσ₀ : σ₀.IsInFrames hG σ) (hσ₁ : σ₁.IsInFrames hG₁ σ)
    -- the halves
    {B' : L → Matrix (Fin 4) (Fin 4) ℝ} {B'' : R → Matrix (Fin 4) (Fin 4) ℝ}
    {a' : F'.imaginaryForms.jets ≃L[ℝ] F₁'.imaginaryForms.jets}
    {b' : Lp (ImaginaryForm 4) 2 T'.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T₁'.volume}
    {a'' : F''.imaginaryForms.jets ≃L[ℝ] F₁''.imaginaryForms.jets}
    {b'' : Lp (ImaginaryForm 4) 2 T''.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T₁''.volume}
    (h' : P'.IsReframed P₁' B' a' b') (h'' : P''.IsReframed P₁'' B'' a'' b'')
    (hσ' : ∀ U B, (W'.nearSigns (σ'.signs hP') U B).IsCarried
      (W₁'.nearSigns (σ₁'.signs hP₁') U B) a' b')
    (hσ'' : ∀ U B, (W''.nearSigns (σ''.signs hP'') U B).IsCarried
      (W₁''.nearSigns (σ₁''.signs hP₁'') U B) a'' b'')
    (hleft : ∀ i x, (hY.lengthened S (ha i)).left x = (hX.lengthened S (ha i)).left x)
    (hright : ∀ i x, (hY.lengthened S (ha i)).right x = (hX.lengthened S (ha i)).right x)
    -- the families in the given frames
    (hE : ∀ i {P : Family (F.stretch G) (Λ' × Λ'')}, P.IsOver (W.inFrames hG) (Q.inFrames W hG) →
      (∀ l' l'', (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hXW S (ha i) P) (l', l'')
        P' l' P'' l'') → ∃ P₀ : Family F (Λ' × Λ''), P₀.IsOver W Q ∧
          (P₀.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG) ∧
          (P₀.inFrames W hG₁).IsOver (W.inFrames hG₁) (Q.inFrames W hG₁) ∧
          (P₀.IsStraightFrom G ∧ P₀.IsStraightFrom G₁) ∧
          ∀ l, P.CoincidesAt l (P₀.inFrames W hG) l) :
    IsNeckSignFor hX hXW S l ha σ₀ σ' σ'' hP' hP'' χ := by
  intro P hP hj l' l'' B B' hB
  rcases l.eq_or_neBot with rfl | hl0
  · exact ⟨univ, univ_mem, univ, univ_mem, fun _ _ _ _ _ _ _ _ _ _ _ _ =>
      ⟨1, one_pos, eventually_bot⟩⟩
  classical
  obtain ⟨i₀, hi₀⟩ := hj.exists
  obtain ⟨R₀, hR₀, -, hR₁, -⟩ := hE i₀ (hP i₀) hi₀
  have h1 (i : ι) : ∃ P₀ : Family F (Λ' × Λ''), P₀.IsOver W Q ∧
      (P₀.inFrames W hG₁).IsOver (W.inFrames hG₁) (Q.inFrames W hG₁) ∧
      ((∀ l' l'', (hX.lengthened S (ha i)).IsJoinedAt (hX.longerFrames hXW S (ha i) (P i)) (l', l'')
        P' l' P'' l'') → (P₀.inFrames W hG).IsOver (W.inFrames hG) (Q.inFrames W hG) ∧
          (P₀.IsStraightFrom G ∧ P₀.IsStraightFrom G₁) ∧
          ∀ l, (P i).CoincidesAt l (P₀.inFrames W hG) l) := by
    by_cases hi : ∀ l' l'', (hX.lengthened S (ha i)).IsJoinedAt
      (hX.longerFrames hXW S (ha i) (P i)) (l', l'') P' l' P'' l''
    · obtain ⟨P₀, h1, h2, h3, h4⟩ := hE i (hP i) hi
      exact ⟨P₀, h1, h3, fun _ => ⟨h2, h4⟩⟩
    · exact ⟨R₀, hR₀, hR₁, fun h => (hi h).elim⟩
  choose P₀ h2 h3 h4 using h1
  have h5 : ∀ᶠ i in l, ∃ B a b, (hX.longerFrames hXW S (ha i) (P i)).IsReframed
      (hY.longerFrames hYW S (ha i) ((P₀ i).inFrames W hG₁)) B a b ∧
        ∀ U B, ((hX.longerEnds hXW S (ha i)).nearSigns (hX.longerSigns hXW S (ha i) σ₀ (hP i)) U
          B).IsCarried ((hY.longerEnds hYW S (ha i)).nearSigns
            (hY.longerSigns hYW S (ha i) σ₁ (h3 i)) U B) a b := by
    filter_upwards [hj] with i hi
    obtain ⟨h6, ⟨k0, k1⟩, h7⟩ := h4 i hi
    refine ⟨_, _, _, ((P i).isReframed_stretch _ _).symm.trans
      ((((P₀ i).isReframed_stretch _ _).symm.trans (((P₀ i).isReframed_stretch _ _).trans
        (((P₀ i).inFrames W hG₁).isReframed_stretch _ _))).congr_left h7), fun U B => ?_⟩
    refine (σ₀.isCarried_stretch_symm (hP i) _ _ _ U B).trans (Orientation.IsCarried.of_sameAt
      ((hσ₀.isCarried_symm (h2 i) h6 k0 U B).trans ((hσ₁.isCarried (h2 i) (h3 i) k1 U B).trans
        (σ₁.isCarried_stretch (h3 i) _ _ _ U B))) fun z => ?_)
    obtain ⟨C, hC⟩ := (W.inFrames hG).isEndSystem.exists_isSobolevPiece_univ
    exact ⟨⟨(z.1.1, z.1.2), z.2⟩, (h7 _).operator_eq ((F.stretch G).imaginaryForms.isEmbedded hC) _,
      fun _ _ _ hS hi => σ₀.sign_eq_of_coincidesAt (hP i) h6 (h7 _)
        ((W.inFrames hG).near_subset B z.2.2) hS hi⟩
  have h6 : ∀ᶠ i in l, ∀ l' l'', (hY.lengthened S (ha i)).IsJoinedAt
      (hY.longerFrames hYW S (ha i) ((P₀ i).inFrames W hG₁)) (l', l'') P₁' l' P₁'' l'' := by
    filter_upwards [hj, h5] with i hi ⟨B, a, b, h6, _⟩ l' l''
    exact (hi l' l'').reframe h6 h' h'' (hleft i) (hright i)
  obtain ⟨U', hU', U'', hU'', h7⟩ := h h3 h6 l' l'' B B' hB
  refine ⟨U', hU', U'', hU'', h7.of_isCarried (hX.isExhausting_longerPieces S ha hl).swap
    (hY.isExhausting_longerPieces S ha hl).swap (hσ'' U'' B') (hσ' U' B) ?_⟩
  filter_upwards [h5] with i ⟨B, a, b, h8, h9⟩
  exact ⟨a, b, (isCarried_pieces_reframe h8 h' h'' (hleft i) (hright i)).swap, h9 _ _⟩

omit [I.Boundaryless] [T2Space M] [I₁.Boundaryless] [T2Space L] [I₂.Boundaryless] [T2Space R] in
/-- The metrics of data which are joined from those with the metric one. -/
private theorem IsJoinedAt.metric_eq_one_of_forall {r : ℝ} {X : LongNeck T' s T'' s' T r}
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {l : Λ} {l' : Λ'}
    {l'' : Λ''} (h : X.IsJoinedAt P l P' l' P'' l'') (h1' : ∀ x, (P'.metric l').toFun x = 1)
    (h1'' : ∀ x, (P''.metric l'').toFun x = 1) (y : M) : (P.metric l).toFun y = 1 := by
  obtain ⟨c, -, hc, h2, h3⟩ := h
  rcases le_total (X.time y) 0 with h4 | h4
  · obtain ⟨h5, h6⟩ := X.apply_left_symm (h4.trans_lt X.pos)
    rw [← X.left.right_inv h5, h2.metric_eq (by linarith), h1']
  · have h0 : X.swap.time y ≤ 0 := neg_nonpos.2 h4
    obtain ⟨h5, h6⟩ := X.swap.apply_left_symm (h0.trans_lt X.pos)
    rw [← X.swap.left.right_inv h5, h3.metric_eq (by linarith), h1'']

/-- The signs of a neck if both halves have other frames. -/
private theorem IsNeckSign.eventuallyEq_of_isReframed [Finite η] [Finite κ] [Finite κ']
    [∀ k, ConnectedSpace (K k).Slice] {χ₁ : ι → ℤ} {P₁' : Family F₁' Unit} {P₁'' : Family F₁'' Unit}
    {hP₁' : P₁'.IsOver W₁' Q₁'} {hP₁'' : P₁''.IsOver W₁'' Q₁''}
    (h : IsNeckSign hX hXW S l ha σ₀ σ' σ'' χ)
    (h₁ : IsNeckSignFor hY hYW S l ha σ₁ σ₁' σ₁'' hP₁' hP₁'' χ₁) (hl : Tendsto a l atTop)
    (hσ₀ : σ₀.IsInFrames hG σ) (hσ₁ : σ₁.IsInFrames hG₁ σ)
    (hl₀ : ∀ x, Y.left x = X.left x) (hr₀ : ∀ x, Y.right x = X.right x)
    (hm' : ∀ c x, moveEnds (fun k => (W₁'.toEnd (.inl k)).toEnd) c x =
      moveEnds (fun k => (W'.toEnd (.inl k)).toEnd) c x)
    (hm'' : ∀ c x, moveEnds (fun k => (W₁''.toEnd (.inl k)).toEnd) c x =
      moveEnds (fun k => (W''.toEnd (.inl k)).toEnd) c x)
    -- the halves
    (hP' : (Q'.family Unit).IsOver W' Q') (hP'' : (Q''.family Unit).IsOver W'' Q'')
    {B' : L → Matrix (Fin 4) (Fin 4) ℝ} {B'' : R → Matrix (Fin 4) (Fin 4) ℝ}
    {a' : F'.imaginaryForms.jets ≃L[ℝ] F₁'.imaginaryForms.jets}
    {b' : Lp (ImaginaryForm 4) 2 T'.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T₁'.volume}
    {a'' : F''.imaginaryForms.jets ≃L[ℝ] F₁''.imaginaryForms.jets}
    {b'' : Lp (ImaginaryForm 4) 2 T''.volume ≃L[ℝ] Lp (ImaginaryForm 4) 2 T₁''.volume}
    (h' : (Q'.family Unit).IsReframed P₁' B' a' b')
    (h'' : (Q''.family Unit).IsReframed P₁'' B'' a'' b'')
    (hσ' : ∀ U B, (W'.nearSigns (σ'.signs hP') U B).IsCarried
      (W₁'.nearSigns (σ₁'.signs hP₁') U B) a' b')
    (hσ'' : ∀ U B, (W''.nearSigns (σ''.signs hP'') U B).IsCarried
      (W₁''.nearSigns (σ₁''.signs hP₁'') U B) a'' b'')
    (hB' : ∀ x, IsStraight (B' x)⁻¹ ∧ (0 < W'.time x → B' x = 1))
    (hB'' : ∀ x, IsStraight (B'' x)⁻¹ ∧ (0 < W''.time x → B'' x = 1))
    -- the metrics and the perturbations
    (hd : ∀ i x, IsStraight ((X.longer S (a i)).toFun x * G.toFun x))
    (hd₁ : ∀ x, ∀ c ∈ Icc (0 : ℝ) 1, IsStraight ((1 - c) • G₁.toFun x + c • G.toFun x))
    {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀)
    (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁) (hK : ∀ k, (K k).term.IsRegular)
    (hN : ∀ k, (N k).term.IsRegular) (hN' : ∀ k, (N' k).term.IsRegular)
    {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
    {B₁ : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} (hB : ∀ k, B (.inl k) = B₁ (.inl k)) :
    χ =ᶠ[l] χ₁ := by
  have ht : (W.inFrames hG).time = W.time := funext fun x => sub_zero _
  have hu (x : M) : IsUnit (G.toFun x).det := (G.det_pos x).ne'.isUnit
  have h2 : IsNeckSignFor hX hXW S l ha σ₀ σ' σ'' hP' hP'' χ₁ := by
    refine h₁.of_isReframed hl hσ₀ hσ₁ h' h'' hσ' hσ''
      (fun i x => (hl₀ _).trans (congrArg X.left (hm' _ x)))
      (fun i x => (hr₀ _).trans (congrArg X.right (hm'' _ x))) fun i P hP hj => ?_
    have h3 (l : Unit × Unit) (x : M) : (P.metric l).toFun x = (X.longer S (a i)).toFun x := by
      have h4 := (hj l.1 l.2).metric_eq_one_of_forall (fun _ => rfl) (fun _ => rfl) x
      have h5 := Matrix.nonsing_inv_mul_cancel_right (A := (X.longer S (a i)).toFun x)
        ((P.metric l).toFun x) ((X.longer S (a i)).det_pos x).ne'.isUnit
      exact h5.symm.trans ((congrArg (· * (X.longer S (a i)).toFun x) h4).trans (one_mul _))
    obtain ⟨P₀, h4, h5, h6, h7⟩ := hP.exists_former (fun l x => h3 l x ▸ hd i x) (fun l x hx =>
      (h3 l x).trans (hX.longer_eq_one_of_time_pos S (ha i) hXW x (ht ▸ hx))) hρ₀ hQ hQl hQ₁
    have hd₂ (x : M) (c) (hc : c ∈ Icc (0 : ℝ) 1) : IsStraight ((1 - c) • G.toFun x +
        c • ((X.longer S (a i)).toFun x * G.toFun x)) := by
      have h8 := hd₁ x 1 (right_mem_Icc.2 zero_le_one)
      rw [sub_self, zero_smul, zero_add, one_smul] at h8
      have h9 := hd i x
      rw [hX.longer_eq S (ha i)] at h9 ⊢
      exact isStraight_line h8 h9 hc
    have h8 := ((Q.family Unit).isReframed_stretch (W.isEndSystem.isCompact_le 0) fun x hx =>
      hG x (not_le.1 hx)).symm.trans ((Q.family Unit).isReframed_stretch
        (W.isEndSystem.isCompact_le 0) fun x hx => hG₁ x (not_le.1 hx))
    have h9 (x : M) : IsStraight ((X.longer S (a i)).toFun x * G.toFun x * (G₁.toFun x)⁻¹) ∧
        ∀ c ∈ Icc (0 : ℝ) 1, IsStraight ((1 - c) • G₁.toFun x +
          c • ((X.longer S (a i)).toFun x * G.toFun x)) := by
      have h9 := hP.isStraight ((), ()) x
      rw [h3] at h9
      rcases lt_or_ge (X.time x) r with hx | hx
      · obtain ⟨h10, h11⟩ := X.apply_left_symm hx
        have h12 := matrix_left h8 h' hl₀ (x := X.left.symm x) (by linarith)
        rw [X.left.right_inv h10] at h12
        refine isStraight_mul_mul hX.isEndTime_left (x := X.left.symm x) h9 (fun h13 => ?_) (hu x)
          h12 (hB' _).1 (hB' _).2 (hd₂ x) (hd₁ x)
        exact X.longer_eq_one S (ha i) fun h => by linarith [h.1, S.nonneg]
      · obtain ⟨h10, h11⟩ := X.swap.apply_left_symm (y := x)
          (show -X.time x < r by linarith [X.pos])
        have h11' : s' (X.right.symm x) = -X.time x + r := h11
        have h12 := matrix_left (X := X.swap) (Y := Y.swap) h8 h'' hr₀ (x := X.right.symm x)
          (show s' (X.right.symm x) < 2 * r by linarith [X.pos])
        have h13 : X.swap.left (X.right.symm x) = x := X.right.right_inv h10
        rw [h13] at h12
        refine isStraight_mul_mul hX.isEndTime_right (x := X.right.symm x) h9 (fun h14 => ?_) (hu x)
          h12 (hB'' _).1 (hB'' _).2 (hd₂ x) (hd₁ x)
        exact X.longer_eq_one S (ha i) fun h => by linarith [h.2, S.le]
    refine ⟨P₀, h4, h5, h4.inFrames_of_isStraight hG₁ (fun l x => ?_) hρ₀ hQ,
      ⟨fun l x c hc => ?_, fun l x c hc => ?_⟩, h7⟩
    · rw [h6, h3]
      exact (h9 x).1
    · rw [h6, h3]
      exact hd₂ x c hc
    · rw [h6, h3]
      exact (h9 x).2 c hc
  refine IsNeckSignFor.eventuallyEq hl hρ₀ (ρ₁ := max (ρ₁ - 0) 0) (fun x hx => ?_) ?_ (fun k => ?_)
    hK hN hN' (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (h hP' hP'' (fun _ _ _ => rfl) fun _ _ _ => rfl) h2 hB
  · rw [ht]
    exact hQ x hx
  · rw [ht]
    exact hQl.stretch _ _
  · exact Perturbation.isSliceTermAfter_inFrames hG (hQ₁ k)

section

variable [Finite η] [Finite κ] [Finite κ'] [∀ k, ConnectedSpace (K k).Slice] {χ₁ : ι → ℤ}
  {ρ₀ ρ₁ : ℝ}

/-- **The signs of a neck do not depend on the frames** of the whole and of the left half. -/
theorem IsNeckSign.eventuallyEq_left {G' : T'.Stretch}
    {hG' : ∀ x, 0 < W'.time x → G'.toFun x = 1}
    {σ₁' : (W'.inFrames hG').SignSystem (Q'.inFrames W' hG') q' d' o'}
    {Y : LongNeck (T'.stretch G') s T'' s' (T.stretch G₁) r}
    {hY : Y.JoinsEnds (F.stretch G₁) (W'.inFrames hG') W''}
    {hYW : Y.HasOuterEnds (W'.inFrames hG') W'' (W.inFrames hG₁)}
    (hχ : IsNeckSign hX hXW S l ha σ₀ σ' σ'' χ) (hχ₁ : IsNeckSign hY hYW S l ha σ₁ σ₁' σ'' χ₁)
    (hl₀ : Y.left = X.left) (hr₀ : Y.right = X.right) (hσ₀ : σ₀.IsInFrames hG σ)
    (hσ₁ : σ₁.IsInFrames hG₁ σ) (hσ' : σ₁'.IsInFrames hG' σ') (hl : Tendsto a l atTop)
    -- the metrics
    (hd : ∀ i x, IsStraight ((X.longer S (a i)).toFun x * G.toFun x))
    (hd₁ : ∀ x, ∀ c ∈ Icc (0 : ℝ) 1, IsStraight ((1 - c) • G₁.toFun x + c • G.toFun x))
    (hd' : ∀ x, IsStraight (G'.toFun x))
    -- the perturbations
    (hρ₀ : 0 < ρ₀) (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁)
    (hQ' : ∀ x ∈ Q'.support, ρ₀ ≤ W'.time x) (hP' : P'.IsOver W' Q') (hP'' : P''.IsOver W'' Q'')
    (hK : ∀ k, (K k).term.IsRegular) (hN : ∀ k, (N k).term.IsRegular)
    (hN' : ∀ k, (N' k).term.IsRegular) {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
    {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} (hB : ∀ k, B (.inl k) = B' (.inl k)) :
    χ =ᶠ[l] χ₁ := by
  have h1 : (Q'.family Unit).IsOver W' Q' := hP'.family
  have h2 : (Q''.family Unit).IsOver W'' Q'' := hP''.family
  have h3 := h1.inFrames_of_isStraight hG'
    (fun _ x => (one_mul (G'.toFun x)⁻¹).symm ▸ (hd' x).inv) hρ₀ hQ'
  refine hχ.eventuallyEq_of_isReframed (hχ₁ h3 h2 (fun _ x hx => ?_) fun _ _ _ => rfl) hl hσ₀ hσ₁
    (fun x => by rw [hl₀]) (fun x => by rw [hr₀]) (moveEnds_inFrames hG') (fun _ _ => rfl) h1 h2
    (Family.isReframed_stretch _ _ _) (Family.isReframed_refl _)
    (hσ'.isCarried h1 h3 fun _ x _ hc => (hd' x).line_one hc)
    (fun U B => Orientation.isCarried_refl _) (fun x => ⟨(hd' x).inv, hG' x⟩)
    (fun x => ⟨by rw [inv_one]; exact .one, fun _ => rfl⟩) hd hd₁ hρ₀ hQ hQl hQ₁ hK hN hN' hB
  show 1 * (G'.toFun x)⁻¹ = 1
  rw [hG' x (sub_zero (W'.time x) ▸ hx), inv_one, mul_one]

/-- **The signs of a neck do not depend on the frames** of the whole and of the right half. -/
theorem IsNeckSign.eventuallyEq_right {G'' : T''.Stretch}
    {hG'' : ∀ x, 0 < W''.time x → G''.toFun x = 1}
    {σ₁'' : (W''.inFrames hG'').SignSystem (Q''.inFrames W'' hG'') q'' d'' o''}
    {Y : LongNeck T' s (T''.stretch G'') s' (T.stretch G₁) r}
    {hY : Y.JoinsEnds (F.stretch G₁) W' (W''.inFrames hG'')}
    {hYW : Y.HasOuterEnds W' (W''.inFrames hG'') (W.inFrames hG₁)}
    (hχ : IsNeckSign hX hXW S l ha σ₀ σ' σ'' χ) (hχ₁ : IsNeckSign hY hYW S l ha σ₁ σ' σ₁'' χ₁)
    (hl₀ : Y.left = X.left) (hr₀ : Y.right = X.right) (hσ₀ : σ₀.IsInFrames hG σ)
    (hσ₁ : σ₁.IsInFrames hG₁ σ) (hσ'' : σ₁''.IsInFrames hG'' σ'') (hl : Tendsto a l atTop)
    -- the metrics
    (hd : ∀ i x, IsStraight ((X.longer S (a i)).toFun x * G.toFun x))
    (hd₁ : ∀ x, ∀ c ∈ Icc (0 : ℝ) 1, IsStraight ((1 - c) • G₁.toFun x + c • G.toFun x))
    (hd'' : ∀ x, IsStraight (G''.toFun x))
    -- the perturbations
    (hρ₀ : 0 < ρ₀) (hQ : ∀ x ∈ Q.support, ρ₀ ≤ W.time x) (hQl : Q.IsLocalOver W.time)
    (hQ₁ : ∀ k, (W.toEnd k).IsSliceTermAfter Q.toFun ρ₁)
    (hQ'' : ∀ x ∈ Q''.support, ρ₀ ≤ W''.time x) (hP' : P'.IsOver W' Q') (hP'' : P''.IsOver W'' Q'')
    (hK : ∀ k, (K k).term.IsRegular) (hN : ∀ k, (N k).term.IsRegular)
    (hN' : ∀ k, (N' k).term.IsRegular) {B : ∀ k, {B // (Sum.elim K N k).term.IsCritical B}}
    {B' : ∀ k, {B // (Sum.elim K N' k).term.IsCritical B}} (hB : ∀ k, B (.inl k) = B' (.inl k)) :
    χ =ᶠ[l] χ₁ := by
  have h1 : (Q'.family Unit).IsOver W' Q' := hP'.family
  have h2 : (Q''.family Unit).IsOver W'' Q'' := hP''.family
  have h3 := h2.inFrames_of_isStraight hG''
    (fun _ x => (one_mul (G''.toFun x)⁻¹).symm ▸ (hd'' x).inv) hρ₀ hQ''
  refine hχ.eventuallyEq_of_isReframed (hχ₁ h1 h3 (fun _ _ _ => rfl) fun _ x hx => ?_) hl hσ₀ hσ₁
    (fun x => by rw [hl₀]) (fun x => by rw [hr₀]) (fun _ _ => rfl) (moveEnds_inFrames hG'') h1 h2
    (Family.isReframed_refl _) (Family.isReframed_stretch _ _ _)
    (fun U B => Orientation.isCarried_refl _)
    (hσ''.isCarried h2 h3 fun _ x _ hc => (hd'' x).line_one hc)
    (fun x => ⟨by rw [inv_one]; exact .one, fun _ => rfl⟩) (fun x => ⟨(hd'' x).inv, hG'' x⟩) hd hd₁
    hρ₀ hQ hQl hQ₁ hK hN hN' hB
  show 1 * (G''.toFun x)⁻¹ = 1
  rw [hG'' x (sub_zero (W''.time x) ▸ hx), inv_one, mul_one]

end

end LongNeck

end FurtherProofs.Orbifold
