/-
Perturbations on the outer ends of a four-orbifold with a long neck, and of its halves.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SharedWeight
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.JoinedWithin

/-!
# Weights on long necks

The outer ends of a four-orbifold with a long neck are ends of its halves.  So a perturbation which
lives on the outer ends and depends on the slices of the connection gives such perturbations of the
equations on the halves.  Data on the halves which are joined in the neck stay joined if multiples
of these perturbations are added.

## Main results

* `FurtherProofs.Orbifold.LongNeck.exists_isWeight_halves`: the perturbations on the halves.
* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.IsJoinedAt.add_weight`: joined data.
-/

open scoped Quaternion
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.Orbifold.LongNeck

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
  [BorelSpace R] [T2Space R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

omit [I.Boundaryless] [T2Space M] [I₁.Boundaryless] [T2Space L] [MeasurableSpace E₂] [BorelSpace E₂]
  [I₂.Boundaryless] [MeasurableSpace R] [BorelSpace R] [T2Space R] in
/-- **The terms of a weight on a half** of the neck `Y`.  The metric on the neck may be another one:
the connection `A` has the components `B` in the frames in which the weight is given. -/
private theorem apply_left_eq {T₁ : MetricFrame I M 4} {Y : LongNeck T' s T'' s' T₁ r}
    {κ κ₀ η : Type*} {S : κ₀ → SliceDatum J} {σ : κ₀ → ℝ} {K : η → SliceDatum J} {δ : η → ℝ}
    {f : κ → κ₀} {W : F.Ends S σ}
    {W' : F'.Ends (Sum.elim K fun k => S (f k)) (Sum.elim δ fun k => σ (f k))}
    {τ : ∀ k, ℝ → ((S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →
      (S k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {q : Perturbation F} {q' : Perturbation F'}
    {R₁ R₂ : ℝ} (hq : W.IsWeight τ q R₁ R₂)
    (hq' : W'.IsWeight (Sum.rec (fun _ _ _ => 0) fun k => τ (f k)) q' R₁ R₂)
    (hf : ∀ k (p : ℝ × (S (f k)).Slice), 0 < σ (f k) * p.1 →
      (W.endAt (f k)).map p = Y.left ((W'.endAt (.inr k)).map p))
    (hs : ∀ k (p : ℝ × (S (f k)).Slice), 0 < σ (f k) * p.1 → s ((W'.endAt (.inr k)).map p) = -1)
    (hW : ∀ z, 0 < W.time z → Y.time z < r →
      ∃ k, ∃ p : ℝ × (S (f k)).Slice, 0 < σ (f k) * p.1 ∧ (W.endAt (f k)).map p = z)
    {A B : M → FormSpace} (hB : F.IsConnection B) (hAB : ∀ z, 0 < W.time z → A z = B z)
    {A' : L → FormSpace} (hA' : F'.IsConnection A') {c : ℝ} (hc : 0 ≤ c) {x : L}
    (hx : s x < 2 * r - c) (h : ∀ y, max c (s y) = max c (s x) → A (Y.left y) = A' y) :
    q.toFun B (Y.left x) = q'.toFun A' x := by
  by_cases hxk : ∃ k, ∃ p : ℝ × (S (f k)).Slice, 0 < σ (f k) * p.1 ∧ (W'.endAt (.inr k)).map p = x
  · obtain ⟨k, ⟨t, y⟩, ht, rfl⟩ := hxk
    have ht' : 0 < σ (f k) * t := ht
    refine (congrArg (q.toFun B) (hf k _ ht).symm).trans ((hq.apply_map hB (f k) ht' y).trans
      (Eq.trans ?_ (hq'.apply_map hA' (.inr k) ht' y).symm))
    refine congrArg (fun a => liftForm (τ (f k) t a y)) (funext fun z => ?_)
    refine congrArg (fun a : FormSpace => WithLp.toLp 2 fun i : Fin 3 => a i.succ) ?_
    have h1 := h ((W'.endAt (.inr k)).map (t, z))
      (congrArg (max c) ((hs k (t, z) ht').trans (hs k _ ht).symm))
    refine (hAB _ ((W.time_map (f k) (p := (t, z)) ht').trans_gt ht')).symm.trans ?_
    exact (congrArg A (hf k (t, z) ht')).trans h1
  · have hr : s x < 2 * r := by linarith
    have hxY : x ∈ Y.left.source := Y.isNeckHalf_left.source_eq.superset hr
    have h1 : q.toFun B (Y.left x) = 0 := q.eq_zero fun h1 => by
      obtain ⟨k, p, hp, hpx⟩ := hW _ (hq.pos.trans_le (hq.mem_Icc h1).1)
        (Y.isNeckHalf_left.target_eq.subset (Y.left.map_source hxY))
      refine hxk ⟨k, p, hp, Y.left.injOn ?_ hxY ((hf k p hp).symm.trans hpx)⟩
      refine Y.isNeckHalf_left.source_eq.superset ?_
      show s _ < _
      rw [hs k p hp]
      linarith [Y.pos]
    rw [h1]
    by_contra h2
    have h3 := hq'.mem_Icc (x := x) (Not.imp_symm q'.eq_zero (Ne.symm h2))
    obtain ⟨k | k, p, hp, rfl⟩ := W'.isEndSystem.exists_map_eq (hq'.pos.trans_le h3.1)
    · exact h2 ((hq'.apply_map hA' (.inl k) (((W'.endAt (.inl k)).mem_source_map p).1 hp) p.2).trans
        (PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i)).symm
    · exact hxk ⟨k, p, ((W'.endAt (.inr k)).mem_source_map p).1 hp, rfl⟩

variable {κ κ' : Type} {K : SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {X : LongNeck T' s T'' s' T r}
  {W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Q' : Family F' Unit} {Q'' : Family F'' Unit}
  {τ : ∀ k, ℝ → ((Sum.elim N N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →
    (Sum.elim N N' k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {q : Perturbation F}
  {q' : Perturbation F'} {q'' : Perturbation F''} {R₁ R₂ : ℝ}

/-- **Weights on the halves** of a neck, with the same functions of the slices at the other ends. -/
theorem exists_isWeight_halves (hq : W.IsWeight τ q R₁ R₂)
    (W' : F'.Ends (Sum.elim (fun _ : Fin 1 => K) N) (Sum.elim (fun _ => 1) ε))
    (W'' : F''.Ends (Sum.elim (fun _ : Fin 1 => K) N') (Sum.elim (fun _ => -1) ε')) :
    (∃ q', W'.IsWeight (Sum.rec (fun _ _ _ => 0) fun k => τ (.inl k)) q' R₁ R₂) ∧
      ∃ q'', W''.IsWeight (Sum.rec (fun _ _ _ => 0) fun k => τ (.inr k)) q'' R₁ R₂ :=
  ⟨hq.exists_isWeight Sum.inl_injective W', hq.exists_isWeight Sum.inr_injective W''⟩

variable [J.Boundaryless] {hX : X.JoinsEnds F W' W''} {hW : X.HasOuterEnds W' W'' W} {S : Slab r}

omit [T2Space L] [T2Space R] in
/-- **Joined data with weights**: if multiples of a weight are added to data which are joined, then
the sums are joined. -/
theorem JoinsEnds.IsJoinedAt.add_weight {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']
    {a : ℝ} {ha : 0 ≤ a} {P : Family F Unit} (hP : hX.IsJoinedAt hW S ha P () Q' () Q'' ())
    (hq : W.IsWeight τ q R₁ R₂)
    (hq' : W'.IsWeight (Sum.rec (fun _ _ _ => 0) fun k => τ (.inl k)) q' R₁ R₂)
    (hq'' : W''.IsWeight (Sum.rec (fun _ _ _ => 0) fun k => τ (.inr k)) q'' R₁ R₂) (c : ℝ)
    {P₁ : Family F Λ} {l : Λ} {P₁' : Family F' Λ'} {l' : Λ'} {P₁'' : Family F'' Λ''} {l'' : Λ''}
    (h : P₁.metric l = P.metric ()) (h' : P₁'.metric l' = Q'.metric ())
    (h'' : P₁''.metric l'' = Q''.metric ())
    (ht : ∀ A, F.IsConnection A → P₁.term l A = P.term () A + c • q.toFun A)
    (ht' : ∀ A, F'.IsConnection A → P₁'.term l' A = Q'.term () A + c • q'.toFun A)
    (ht'' : ∀ A, F''.IsConnection A → P₁''.term l'' A = Q''.term () A + c • q''.toFun A) :
    hX.IsJoinedAt hW S ha P₁ l P₁' l' P₁'' l'' := by
  have hl (k) (p : ℝ × (N k).Slice) (hp : 0 < ε k * p.1) :
      (W.endAt (.inl k)).map p = (hX.lengthened S ha).left ((W'.endAt (.inr k)).map p) :=
    (hW.apply_left k p hp).trans
      (congrArg X.left (moveEnds_of_notMem (W'.map_inr_notMem k hp)).symm)
  have hr (k) (p : ℝ × (N' k).Slice) (hp : 0 < ε' k * p.1) :
      (W.endAt (.inr k)).map p = (hX.lengthened S ha).right ((W''.endAt (.inr k)).map p) :=
    (hW.apply_right k p hp).trans
      (congrArg X.right (moveEnds_of_notMem (W''.map_inr_notMem k hp)).symm)
  have h0 := (hX.lengthened S ha).pos
  have key {A} (hA : (F.stretch (X.longer S a)).IsConnection A) : ∃ B, F.IsConnection B ∧
      (∀ z, 0 < W.time z → A z = B z) ∧ (hX.longerFrames hW S ha P₁).term l A =
        (hX.longerFrames hW S ha P).term () A + c • q.toFun B := by
    obtain ⟨B, rfl⟩ : ∃ B, (X.longer S a).components B = A :=
      ⟨_, (X.longer S a).components_components_inv A⟩
    have hB := (F.isConnection_components (X.longer S a)).1 hA
    exact ⟨B, hB, fun z hz => (X.longer S a).components_of_eq_one B
      (hX.longer_eq_one_of_time_pos S ha hW z hz), (P₁.term_stretch _ _ l B).trans
        ((ht B hB).trans (congrArg (· + _) (P.term_stretch _ _ () B).symm))⟩
  obtain ⟨b, hb, hbr, h1, h2⟩ := hP
  refine ⟨b, hb, hbr, ⟨fun {x} hx => ?_, fun {A A' x} hA hA' hx hAA' => ?_⟩,
    ⟨fun {x} hx => ?_, fun {A A' x} hA hA' hx hAA' => ?_⟩⟩
  · rw [h']
    exact (congrArg (fun m => ((X.longer S a).relative m).toFun _) h).trans (h1.metric_eq hx)
  · obtain ⟨B, hB, hAB, h3⟩ := key hA
    refine (congrFun h3 _).trans ((congrArg₂ (fun a b => a + c • b)
      (h1.term_eq hA hA' hx hAA') (apply_left_eq (f := Sum.inl) hq hq' hl
        (fun k p hp => hX.isEndTime_left.apply_inr k hp) (fun z hz hzr => ?_) hB hAB hA' hb hx
          hAA')).trans (congrFun (ht' _ hA') _).symm)
    obtain ⟨k | k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hz
    · exact ⟨k, p, ((W.endAt (.inl k)).mem_source_map p).1 hp, rfl⟩
    · have hp' := ((W.endAt (.inr k)).mem_source_map p).1 hp
      have h4 := hX.isEndTime_right.apply_inr k hp'
      have h5 := (hX.lengthened S ha).isNeckHalf_right.apply_eq _
        (show s' ((W''.endAt (.inr k)).map p) < _ by linarith)
      rw [← hr k p hp', h4] at h5
      linarith [show (hX.lengthened S ha).time ((W.endAt (.inr k)).map p) < _ from hzr]
  · rw [h'']
    exact (congrArg (fun m => ((X.longer S a).relative m).toFun _) h).trans (h2.metric_eq hx)
  · obtain ⟨B, hB, hAB, h3⟩ := key hA
    refine (congrFun h3 _).trans ((congrArg₂ (fun a b => a + c • b)
      (h2.term_eq hA hA' hx hAA') (apply_left_eq (Y := (hX.lengthened S ha).swap) (f := Sum.inr)
        hq hq'' hr (fun k p hp => hX.isEndTime_right.apply_inr k hp) (fun z hz hzr => ?_) hB hAB
          hA' hb hx hAA')).trans (congrFun (ht'' _ hA') _).symm)
    obtain ⟨k | k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hz
    · have hp' := ((W.endAt (.inl k)).mem_source_map p).1 hp
      have h4 := hX.isEndTime_left.apply_inr k hp'
      have h5 := (hX.lengthened S ha).isNeckHalf_left.apply_eq _
        (show s ((W'.endAt (.inr k)).map p) < _ by linarith)
      rw [← hl k p hp', h4] at h5
      linarith [show -(hX.lengthened S ha).time ((W.endAt (.inl k)).map p) < _ from hzr]
    · exact ⟨k, p, ((W.endAt (.inr k)).mem_source_map p).1 hp, rfl⟩

end FurtherProofs.Orbifold.LongNeck
