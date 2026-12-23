/-
Sweeps from a slice without flat connections whose numbers of solutions form an invertible matrix.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.EmptySlice
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Distortion
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.EmptyWall
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsNeck
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.LongPath
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.LowestSweep
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.SmallerParts

/-!
# Invertible sweeps

The part between two equal slices has a path of metrics and perturbations whose solutions of low
energy are known: there is one of them from each class to its image under a permutation.  Near the
beginning and the end of the path there are none, not even if a neck becomes long there.  The path
ends near a slice without flat connections.  So the numbers of solutions of all sweeps which begin
before this slice and end at the other neck form invertible matrices.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsLowestPath`: paths whose solutions of low energy
  are known.
* `FurtherProofs.Orbifold.Passage.HasUnitSweeps`: all sweeps which begin before a wall are
  invertible.

## Main result

* `FurtherProofs.Orbifold.Passage.exists_hasUnitSweeps`
-/

open scoped Manifold NNReal Topology
open Set Function Filter
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace Bordism

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {N : FloerSlice}

/-- **Paths whose solutions of low energy are known.**  There is one solution of the energy `e` from
each class to its image under `s`.  Outside of the times from `-1/2` to `1/2` the path is one of two
metrics without solutions of low energy.  For the data which are near these metrics on `C i` there
are no solutions of low energy either. -/
structure QuaternionBundle.Ends.IsLowestPath
    (W : F.Ends (slice (fun _ : Unit => N) fun _ : Unit => N) (endSign Unit Unit))
    (Q : Perturbation F) (P : Family F ℝ) (s : Equiv.Perm N.Generator) (C Z : Fin 2 → Set M)
    (b c δ e : ℝ) : Prop where
  isIn : P.IsIn W Q (W.continuationData 1)
  hasLowest : W.HasLowest (P.problem fun _ _ => ()) e
    {x | ∃ t, x = limits (fun _ => t) fun _ => s t}
  agreesAt_neg_one {t : ℝ} : t ≤ -1 / 2 → P.AgreesAt t P (-1)
  agreesAt_one {t : ℝ} : t ≥ 1 / 2 → P.AgreesAt t P 1
  term_eq (i : Fin 2) : P.term (2 * (i : ℕ) - 1) = Q.toFun
  distortion_le {i : Fin 2} {x : M} : x ∈ C i → ∀ a ∈ Icc (0 : ℝ) 1, ∀ G : T.Stretch, G.toFun x =
    (1 - a) • 1 + a • (P.metric (2 * (i : ℕ) - 1)).toFun x → G.distortion x ≤ b
  nearData_subset (i : Fin 2) :
    F.nearData (P.metric (2 * (i : ℕ) - 1)) (C i) (Z i) c δ ⊆ W.highData e

namespace Passage

/-- The part between two walls and outside of a third one. -/
abbrev Outside {H N' : FloerSlice} (J : Wall F H.datum r) (K : Wall F N.datum r)
    (K' : Wall F N'.datum r) : Type _ :=
  WallPart (N := Sum.elim (fun _ : Unit => H.datum) (slice (fun _ : Unit => N) fun _ : Unit => N'))
    (Sum.rec (fun _ => J) (Sum.rec (fun _ => K) fun _ => K'))
    (Sum.elim (fun _ => -1) (endSign Unit Unit))

/-- The neck at a wall inside of a passage. -/
abbrev WallNeck {H N' : FloerSlice} {J : Wall F H.datum r} {K : Wall F N.datum r}
    {K' : Wall F N'.datum r} (X : Passage K K') (I : WallPart (fun _ : Unit => J) fun _ => 1)
    (O : Outside J K K') : Type _ :=
  X.toWallPart.Neck I O J Empty.elim (slice (fun _ : Unit => N) fun _ : Unit => N') Empty.elim
    (endSign Unit Unit) (Equiv.emptySum _ _) (Equiv.sumEmpty _ _) (Equiv.refl _)

/-- **All sweeps to the data `V'` are invertible** which begin at a wall before `v`. -/
def HasUnitSweeps {H' : FloerSlice} {J' : Wall F H'.datum r} {K K' : Wall F N.datum r}
    {X : Passage K K'} {I' : WallPart (fun _ : Unit => J') fun _ => 1} {O' : Outside J' K K'}
    (n' : X.WallNeck I' O') {L : SliceDatum (𝓡 3)} (v : Wall F L r) (S : Slab r) (a : ℝ)
    (V' : Family I'.bundle Unit) : Prop :=
  ∀ ⦃H : FloerSlice⦄ ⦃J : Wall F H.datum r⦄ ⦃I : WallPart (fun _ : Unit => J) fun _ => 1⦄
    ⦃O : Outside J K K'⦄ (n : X.WallNeck I O), J.AreApart v 1 1 →
    ∀ ⦃V : Family I.bundle Unit⦄ ⦃P : Family X.bundle ℝ⦄, I.IsComplete V a →
      V.HasDimensionsAlong I.ends ⊤ 1 → ∀ hP : WallPart.IsSweep n n' S V V' P a,
        IsUnit (Matrix.of fun x y => X.signs.number hP.isAlmostComplete.isIn.toIsOver univ
          (limits (fun _ => x) fun _ => y))

variable {K K' : Wall F N.datum r} {X : Passage K K'} {s : Equiv.Perm N.Generator}
  {C Z : Fin 2 → Set X.part} {b c δ e : ℝ} {P : Family X.bundle ℝ}

/-- The path goes on to data with a long neck. -/
private theorem exists_joins (h : X.ends.IsLowestPath X.late P s C Z b c δ e) (i : Fin 2)
    {κ₁ κ₂ κ' κ'' : Type} [Finite κ₁] [Finite κ₂]
    {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)} {w₁ : ∀ k, Wall F (N₁ k) r}
    {w₂ : ∀ k, Wall F (N₂ k) r} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ} {Y : WallPart w₁ ε₁}
    {Y' : WallPart w₂ ε₂} {L : SliceDatum (𝓡 3)} {u : Wall F L r}
    {N' : κ' → SliceDatum (𝓡 3)} {N'' : κ'' → SliceDatum (𝓡 3)} {ε' : κ' → ℝ} {ε'' : κ'' → ℝ}
    {j j₁ j₂}
    (n : X.toWallPart.Neck Y Y' u N' N'' ε' ε'' j j₁ j₂) (S : Slab r)
    (hr : 6 ≤ r) (hS : 4 ≤ S.lower) (hS' : S.upper + 4 ≤ 2 * r) (hL : L.IsMorse)
    (hM₁ : ∀ k, (N₁ k).IsMorse) (hM₂ : ∀ k, (N₂ k).IsMorse) (hN : N.datum.term = 0)
    (hC : IsCompact (C i)) (hCu : {x : X.part | (x : M) ∈ u.core ∨
      ((x : M) ∈ K.core ∨ (x : M) ∈ K'.core) ∧ X.ends.time x ≤ 1} ⊆ interior (C i))
    (hCt : ∀ x, X.ends.time x ∈ Icc (1 : ℝ) 4 → x ∈ C i)
    (hZ : ∀ x : X.part, (x : M) ∈ u.core → x ∈ Z i) {c' : ℝ}
    (hc' : ∀ x ∈ C i, ∀ a ∈ Icc (0 : ℝ) 1, ∀ G : X.frame.Stretch, G.toFun x =
      (1 - a) • 1 + a • n.metric.toFun x → G.distortion x ≤ c') (hbc : b ≤ c) (hbc' : c' ≤ c)
    {η : ℝ} (hη : 0 < η) (hηδ : 12 * η ≤ δ)
    (hηD : (2 * η) ^ 2 * (X.frame.stretch n.metric).volume.real (C i) ≤ δ) (hLη : L.term.bound ≤ η)
    (hYη : ∀ A, Y.bundle.IsConnection A → ∀ x, ‖Y.late.toFun A x‖ ≤ η)
    (hYη' : ∀ A, Y'.bundle.IsConnection A → ∀ x, ‖Y'.late.toFun A x‖ ≤ η) :
    ∃ (V : Family Y.bundle Unit) (R : Family Y'.bundle Unit) (P' : Family X.bundle ℝ),
      Y.IsComplete V 4 ∧ Y'.IsComplete R 4 ∧
      P'.IsIn X.ends X.late (X.ends.continuationData 1 ∩ X.ends.highData e) ∧
      (∀ t ≤ 0, P'.AgreesAt t P (2 * (i : ℕ) - 1)) ∧
      ∃ a, ∀ᶠ t in atTop, n.Joins S t P' (t + a) V () R () := by
  obtain ⟨⟨q, hq, hq', hGq⟩, -⟩ := h.isIn.mem (2 * (i : ℕ) - 1)
  have hw (k : Unit ⊕ Unit) : (Sum.rec (fun _ => K) (fun _ => K') k : Wall F
      (slice (fun _ : Unit => N) (fun _ : Unit => N) k) r).core ⊆ K.core ∪ K'.core := by
    rcases k with k | k
    exacts [subset_union_left, subset_union_right]
  have hb (x) (hx : x ∈ C i) (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (G : X.frame.Stretch)
      (hG : G.toFun x = (1 - a) • 1 + a • (P.metric (2 * (i : ℕ) - 1)).toFun x ∨
        G.toFun x = (1 - a) • 1 + a • n.metric.toFun x) : G.distortion x ≤ c :=
    hG.elim (fun hG => (h.distortion_le hx a ha G hG).trans hbc)
      fun hG => (hc' x hx a ha G hG).trans hbc'
  obtain ⟨V, R, P', h1, h2, h3, h4, a, t₀, h5⟩ := n.exists_longPath S hr hS hS' hL
    (Sum.rec (fun _ => N.isMorse) fun _ => N.isMorse) hM₁ hM₂
    (fun k => have := (hM₁ k).connectedSpace; (N₁ k).exists_detects)
    (fun k => have := (hM₂ k).connectedSpace; (N₂ k).exists_detects)
    (Sum.rec (fun _ => hN) fun _ => hN) (h.isIn.isStraight _) P.isCompact_core
    (fun x hx => P.metric_eq_one _ hx) hq hq' hGq hC
    (fun x hx => hCu (hx.imp_right (And.imp_left fun ⟨k, hk⟩ => hw k hk))) hCt hb hη hηδ hηD hLη
    hYη hYη'
  refine ⟨V, R, P', h1, h2, ⟨h3.toIsOver, fun t => ⟨(h3.mem t).1, ?_⟩⟩, fun t ht => ?_, t₀, ?_⟩
  · refine h.nearData_subset i (QuaternionBundle.nearData_mono (fun x hx => hZ x ?_) le_rfl
      (h3.mem t).2)
    obtain ⟨h6, h7⟩ := abs_lt.1 (show |n.neck.time x| < r from hx)
    replace h6 := (n.neg_time_lt_iff x).1 (by linarith)
    replace h7 := (n.time_lt_iff x).1 h7
    exact u.target_subset (u.mem_target_iff.2 (abs_lt.2 ⟨by linarith, by linarith⟩))
  · exact ⟨(h4 t ht).1, (h4 t ht).2.trans (h.term_eq i).symm⟩
  · filter_upwards [eventually_ge_atTop (a - t₀)] with t ht
    have h6 := h5 (t + t₀) (by linarith)
    rwa [add_sub_cancel_right] at h6

/-- The passage is cut along a wall. -/
private theorem exists_neck (X : Passage K K') (hr : 0 < r) {L : SliceDatum (𝓡 3)}
    [Nonempty L.Slice] {v : Wall F L r} (hKv : K.AreApart v 1 1) (hvK' : v.AreApart K' 1 1) :
    ∃ (X₁ : WallPart (N := Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => L)
        (Sum.rec (fun _ => K) fun _ => v) (endSign Unit Unit))
      (X₂ : WallPart (N := Sum.elim (fun _ : Unit => L) fun _ : Unit => N.datum)
        (Sum.rec (fun _ => v) fun _ => K') (endSign Unit Unit)),
      Nonempty (X.toWallPart.Neck X₁ X₂ v (fun _ : Unit => N.datum) (fun _ : Unit => N.datum)
        (fun _ => -1) (fun _ => 1) (Equiv.refl _) (Equiv.sumComm Unit Unit) (Equiv.refl _)) := by
  have := N.connectedSpace.toNonempty
  obtain ⟨X₁⟩ : Nonempty (WallPart (N := Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => L)
      (Sum.rec (fun _ => K) fun _ => v) (endSign Unit Unit)) := by
    have h0 (k) : Nonempty (Sum.elim (fun _ : Unit => N.datum) (fun _ : Unit => L) k).Slice := by
      rcases k with k | k <;> assumption
    refine X.toWallPart.nonempty_of_place _ hr.le (Sum.rec (fun _ => by norm_num [endSign])
      fun _ => by norm_num [endSign]) ?_ ?_ ?_
    · rintro (_ | _) (_ | _) h
      exacts [(h rfl).elim, hKv.disjoint_core, hKv.disjoint_core.symm, (h rfl).elim]
    · rintro (_ | _) (_ | _) x h hx
      exacts [(h rfl).elim, hKv.place_le_of_mem_core hx, hKv.symm.place_le_of_mem_core hx,
        (h rfl).elim]
    · rintro (_ | _)
      · exact ⟨.inl (), fun x _ => .inr rfl⟩
      · exact ⟨.inr (), fun x hx => .inl (hvK'.place_le hx.le)⟩
  obtain ⟨X₂⟩ : Nonempty (WallPart (N := Sum.elim (fun _ : Unit => L) fun _ : Unit => N.datum)
      (Sum.rec (fun _ => v) fun _ => K') (endSign Unit Unit)) := by
    have h0 (k) : Nonempty (Sum.elim (fun _ : Unit => L) (fun _ : Unit => N.datum) k).Slice := by
      rcases k with k | k <;> assumption
    refine X.toWallPart.nonempty_of_place _ hr.le (Sum.rec (fun _ => by norm_num [endSign])
      fun _ => by norm_num [endSign]) ?_ ?_ ?_
    · rintro (_ | _) (_ | _) h
      exacts [(h rfl).elim, hvK'.disjoint_core, hvK'.disjoint_core.symm, (h rfl).elim]
    · rintro (_ | _) (_ | _) x h hx
      exacts [(h rfl).elim, hvK'.place_le_of_mem_core hx, hvK'.symm.place_le_of_mem_core hx,
        (h rfl).elim]
    · rintro (_ | _)
      · exact ⟨.inl (), fun x hx => .inl (hKv.symm.place_le hx.le)⟩
      · exact ⟨.inr (), fun x _ => .inr rfl⟩
  exact ⟨X₁, X₂, X.toWallPart.nonempty_neck X₁ X₂ hr (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) fun _ => rfl) .rfl (fun _ => .rfl) .rfl (fun _ => .rfl)
    (fun _ => hKv.symm) fun _ => hvK'⟩

/-- The parts of a passage along two walls, the first of which has an inside. -/
private theorem exists_necks (hr : 0 < r) {L : SliceDatum (𝓡 3)} [Nonempty L.Slice] {v : Wall F L r}
    (hKv : K.AreApart v 1 1) (hvK' : v.AreApart K' 1 1)
    (X₁ : WallPart (N := Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => L)
      (Sum.rec (fun _ => K) fun _ => v) (endSign Unit Unit))
    (X₂ : WallPart (N := Sum.elim (fun _ : Unit => L) fun _ : Unit => N.datum)
      (Sum.rec (fun _ => v) fun _ => K') (endSign Unit Unit)) {H : FloerSlice}
    {J : Wall F H.datum r} (I : WallPart (fun _ : Unit => J) fun _ => 1) (O : Outside J K K')
    (hJK : J.AreApart K 1 (-1)) (hJv : J.AreApart v 1 1) :
    ∃ X₃ : WallPart (N := Sum.elim (fun _ : Unit => H.datum)
        (Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => L))
        (Sum.rec (fun _ => J) (Sum.rec (fun _ => K) fun _ => v))
        (Sum.elim (fun _ => -1) (endSign Unit Unit)),
      Nonempty (X₁.Neck I X₃ J Empty.elim (Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => L)
        Empty.elim (endSign Unit Unit) (Equiv.emptySum _ _) (Equiv.sumEmpty _ _) (Equiv.refl _)) ∧
      Nonempty (O.Neck X₃ X₂ v (Sum.elim (fun _ : Unit => H.datum) fun _ : Unit => N.datum)
        (fun _ : Unit => N.datum) (Sum.elim (fun _ => -1) fun _ => -1) (fun _ => 1)
        (Equiv.sumAssoc _ _ _) ((Equiv.sumComm _ _).trans (Equiv.sumAssoc _ _ _))
        (Equiv.refl _)) := by
  have := H.connectedSpace.toNonempty
  have := N.connectedSpace.toNonempty
  obtain ⟨X₃⟩ : Nonempty (WallPart (N := Sum.elim (fun _ : Unit => H.datum)
      (Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => L))
      (Sum.rec (fun _ => J) (Sum.rec (fun _ => K) fun _ => v))
      (Sum.elim (fun _ => -1) (endSign Unit Unit))) := by
    have h0 (k) : Nonempty (Sum.elim (fun _ : Unit => H.datum)
        (Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => L) k).Slice := by
      rcases k with k | k | k <;> assumption
    refine X₁.nonempty_of_place _ hr.le (Sum.rec (fun _ => by norm_num)
      (Sum.rec (fun _ => by norm_num [endSign]) fun _ => by norm_num [endSign])) ?_ ?_
      fun k => ⟨.inr k, fun x _ => .inr ?_⟩
    · rintro (_ | _ | _) (_ | _ | _) h
      exacts [(h rfl).elim, hJK.disjoint_core, hJv.disjoint_core, hJK.disjoint_core.symm,
        (h rfl).elim, hKv.disjoint_core, hJv.disjoint_core.symm, hKv.disjoint_core.symm,
        (h rfl).elim]
    · rintro (_ | _ | _) (_ | _ | _) x h hx
      exacts [(h rfl).elim, hJK.place_le_of_mem_core hx, hJv.place_le_of_mem_core hx,
        hJK.symm.place_le_of_mem_core hx, (h rfl).elim, hKv.place_le_of_mem_core hx,
        hJv.symm.place_le_of_mem_core hx, hKv.symm.place_le_of_mem_core hx, (h rfl).elim]
    · rcases k with k | k <;> rfl
  exact ⟨X₃, WallPart.nonempty_neck _ _ _ hr (Sum.rec (fun k => k.elim) fun _ => rfl)
    (Sum.rec (fun k => k.elim) fun _ => rfl) (Sum.rec (fun _ => rfl) fun k => k.elim)
    (Sum.rec (fun _ => rfl) fun k => k.elim) (Sum.rec (fun _ => rfl) fun _ => rfl)
    (Sum.rec (fun _ => rfl) fun _ => rfl) .rfl (fun k => k.elim) .rfl (fun _ => .rfl)
    (fun k => k.elim) (Sum.rec (fun _ => hJK) fun _ => hJv),
    WallPart.nonempty_neck _ _ _ hr (Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl)
      (Sum.rec (Sum.rec (fun _ => rfl) fun _ => rfl) fun _ => rfl)
      (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl))
      (Sum.rec (fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl))
      (Sum.rec (fun _ => rfl) fun _ => rfl) (Sum.rec (fun _ => rfl) fun _ => rfl) .rfl
      (Sum.rec (fun _ => .rfl) fun _ => .rfl) .rfl (fun _ => .rfl)
      (Sum.rec (fun _ => hJv.symm) fun _ => hKv.symm) fun _ => hvK'⟩

/-- **Invertible sweeps.**  The path begins near the metric of the wall `J'`, which is `g`, and ends
near the wall `v` without critical connections.  If the term of the slice at `J'` is small and all
indices inside of `J'` are odd, then there are data inside of `J'` to which all sweeps are
invertible. -/
theorem exists_hasUnitSweeps (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    (hN : N.datum.term = 0) (hd : ∀ x y, N.differential x y = 0) (hC : ∀ i, IsCompact (C i))
    (hCt : ∀ i x, X.ends.time x ∈ Icc (1 : ℝ) 4 → x ∈ C i)
    (hP : ∃ b, ∀ c, ∃ δ > 0, ∃ s P, X.ends.IsLowestPath X.late P s C Z b c δ e)
    -- the wall without critical connections
    {L : SliceDatum (𝓡 3)} [IsEmpty L.CriticalClass] [ConnectedSpace L.Slice] (hL : L.term = 0)
    {v : Wall F L r} (hKv : K.AreApart v 1 1) (hvK' : v.AreApart K' 1 1)
    (hCv : {x : X.part | (x : M) ∈ v.core ∨
      ((x : M) ∈ K.core ∨ (x : M) ∈ K'.core) ∧ X.ends.time x ≤ 1} ⊆ interior (C 1))
    (hZv : ∀ x : X.part, (x : M) ∈ v.core → x ∈ Z 1)
    -- the metric of the wall `J'`
    {g : T.Stretch} {D : Set M} (hCD : {x : X.part | (x : M) ∈ D ∨
      ((x : M) ∈ K.core ∨ (x : M) ∈ K'.core) ∧ X.ends.time x ≤ 1} ⊆ interior (C 0))
    (hZD : ∀ x : X.part, (x : M) ∈ D → x ∈ Z 0)
    {S : Slab r} {a : ℝ} (ha : 11 ≤ a) (hr : a + 9 ≤ r) (hS : a + 7 ≤ S.lower)
    (hS' : S.upper + (a + 7) ≤ 2 * r) :
    ∃ η > 0, ∀ {H' : FloerSlice} {J' : Wall F H'.datum r}, J'.metric = g → J'.core = D →
      H'.datum.term.bound ≤ η → ∀ {I' : WallPart (fun _ : Unit => J') fun _ => 1}
        {O' : Outside J' K K'} (n' : X.WallNeck I' O'),
        (∀ V' : Family I'.bundle Unit, I'.IsComplete V' 4 → V'.HasDimensionsAlong I'.ends ⊤ 1) →
          ∃ V', I'.IsComplete V' 4 ∧ HasUnitSweeps n' v S a V' := by
  have hr0 : 0 < r := by linarith
  obtain ⟨X₁, X₂, ⟨A⟩⟩ := X.exists_neck hr0 hKv hvK'
  -- the metrics of the walls
  obtain ⟨b, hb⟩ := hP
  obtain ⟨b₁, hb₁⟩ := MetricFrame.Stretch.exists_distortion_le
    (fun x => (A.metric_eq x).symm ▸ v.isStraight x) (hC 1)
  by_cases hg : ∃ G : X.frame.Stretch, ∀ x, G.toFun x = g.toFun x ∧ IsStraight (G.toFun x)
  swap
  · refine ⟨1, one_pos, fun {H' J'} hJ _ _ {I' O'} n' _ => (hg ⟨n'.metric, fun x => ⟨?_, ?_⟩⟩).elim⟩
    · exact hJ ▸ n'.metric_eq x
    · exact (n'.metric_eq x).symm ▸ J'.isStraight x
  obtain ⟨G, hG⟩ := hg
  obtain ⟨b₀, hb₀⟩ := MetricFrame.Stretch.exists_distortion_le (fun x => (hG x).2) (hC 0)
  obtain ⟨δ, hδ, s, P, hP⟩ := hb (max b (max b₀ b₁))
  obtain ⟨η, hη, h12, hη₀, hη₁⟩ : ∃ η : ℝ, 0 < η ∧ 12 * η ≤ δ ∧
      (2 * η) ^ 2 * (X.frame.stretch G).volume.real (C 0) ≤ δ ∧
        (2 * η) ^ 2 * (X.frame.stretch A.metric).volume.real (C 1) ≤ δ := by
    have h1 {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) : ∀ᶠ η in 𝓝[>] 0, f η ≤ δ :=
      ((hf.tendsto' 0 0 h0).mono_left nhdsWithin_le_nhds).eventually_le_const hδ
    have h2 (v : ℝ) : ∀ᶠ η in 𝓝[>] 0, (2 * η) ^ 2 * v ≤ δ := h1 (by fun_prop) (by simp)
    exact (eventually_mem_nhdsWithin.and ((h1 (by fun_prop) (by simp)).and
      ((h2 _).and (h2 _)))).exists
  lift η to ℝ≥0 using hη.le
  refine ⟨η, NNReal.coe_pos.1 hη, fun {H' J'} hJ hJD hJη {I' O'} n' hodd => ?_⟩
  have hn' : n'.metric = G := MetricFrame.Stretch.ext <| funext fun x =>
    (n'.metric_eq x).trans ((congrArg (fun g : T.Stretch => g.toFun x) hJ).trans (hG x).1.symm)
  have hL' : L.IsMorse := SliceDatum.isMorse_of_isEmpty
  have h0 (B y) : ‖N.datum.term.toFun B y‖ ≤ η := by
    rw [hN]
    exact norm_zero.trans_le hη.le
  have h0' (B y) : ‖L.term.toFun B y‖ ≤ η := by
    rw [hL]
    exact norm_zero.trans_le hη.le
  have hL0 : (L.term.bound : ℝ) ≤ η := by
    rw [hL, show (0 : SliceTerm L.bundle).bound = 0 from add_zero 0, NNReal.coe_zero]
    exact hη.le
  have h1 (B) (hB : H'.datum.bundle.IsConnection B) (y) : ‖H'.datum.term.toFun B y‖ ≤ η :=
    le_trans (enorm_le_coe.1 (H'.datum.term.enorm_le y hB)) hJη
  obtain ⟨V', R', P', hV', hR', hP', hP0', hn₁⟩ := exists_joins hP 0 n' S (by linarith)
    (by linarith) (by linarith) H'.isMorse (fun _ => H'.isMorse)
    (Sum.rec (fun _ => H'.isMorse) (Sum.rec (fun _ => N.isMorse) fun _ => N.isMorse)) hN (hC 0)
    (hJD ▸ hCD) (hCt 0) (hJD ▸ hZD) (hn' ▸ hb₀) (le_max_left _ _)
    ((le_max_left _ _).trans (le_max_right _ _)) hη h12 (hn' ▸ hη₀) hJη
    (I'.norm_late_le hη.le fun _ => h1)
    (O'.norm_late_le hη.le (Sum.rec (fun _ => h1) (Sum.rec (fun _ B _ => h0 B) fun _ B _ => h0 B)))
  obtain ⟨V₀, R₀, P₀, hV₀, hR₀, hP₀, hP0, hn₀⟩ := exists_joins hP 1 A S (by linarith)
    (by linarith) (by linarith) hL' (Sum.rec (fun _ => N.isMorse) fun _ => hL')
    (Sum.rec (fun _ => hL') fun _ => N.isMorse) hN (hC 1) hCv (hCt 1) hZv hb₁ (le_max_left _ _)
    ((le_max_right _ _).trans (le_max_right _ _)) hη h12 hη₁ hL0
    (X₁.norm_late_le hη.le (Sum.rec (fun _ B _ => h0 B) fun _ B _ => h0' B))
    (X₂.norm_late_le hη.le (Sum.rec (fun _ B _ => h0' B) fun _ B _ => h0 B))
  refine ⟨V', hV', fun H J I O n hJv V P₁ hV hVd hP₁ => ?_⟩
  obtain ⟨P₂, hP₂, hu⟩ := exists_isSweep_isUnit_of_hasLowest (n := A) (n' := n') hM hL' H'.isMorse
    (c := 4) (by norm_num) (by linarith) (by linarith) (by linarith) hV₀ hR₀ hV' hR' hd hP.isIn s
    hP.hasLowest (fun t => hP.agreesAt_neg_one) (fun t => hP.agreesAt_one) hP₀
    (by norm_num at hP0; exact hP0) hn₀ hP' (by norm_num at hP0'; exact hP0') hn₁
  obtain ⟨X₃, ⟨B⟩, ⟨D'⟩⟩ := exists_necks hr0 hKv hvK' X₁ X₂ I O (n.areApart_right (.inl ())) hJv
  have hD (L : SliceDatum (𝓡 3)) (h : L.IsMorse) :
      ∃ 𝓣 : Set (SliceTerm L.bundle), 𝓣.Countable ∧ SliceTerm.Detects 𝓣 :=
    have := h.connectedSpace
    L.exists_detects
  have h3 (k) : (Sum.elim (fun _ : Unit => H.datum)
      (Sum.elim (fun _ : Unit => N.datum) fun _ : Unit => L) k).IsMorse := by
    rcases k with k | k | k
    exacts [H.isMorse, N.isMorse, hL']
  have h11 : (4 : ℝ) + 7 ≤ a := by linarith
  have hP₂' : WallPart.IsSweep A n' S V₀ V' P₂ a := ⟨hP₂.isAlmostComplete.mono h11,
    hP₂.exists_joins.imp fun Q h => ⟨h.1.mono h11, h.2⟩,
    hP₂.exists_joins_neg.imp fun Q h => ⟨h.1.mono h11, h.2⟩⟩
  obtain ⟨m, hm⟩ := exists_sub_eq_of_isEmpty A B n D' n' hJv hM H.isMorse hL' H'.isMorse h3
    (Sum.rec (fun _ => hL') fun _ => N.isMorse) (Sum.rec (fun _ => N.isMorse) fun _ => hL')
    (Sum.rec (fun _ => H.isMorse) (Sum.rec (fun _ => N.isMorse) fun _ => N.isMorse))
    (Sum.rec (fun _ => H'.isMorse) (Sum.rec (fun _ => N.isMorse) fun _ => N.isMorse))
    (fun k => hD _ (h3 k)) (Sum.rec (fun _ => hD _ N.isMorse) fun _ => hD _ hL')
    (Sum.rec (fun _ => hD _ H.isMorse) (Sum.rec (fun _ => hD _ N.isMorse) fun _ => hD _ N.isMorse))
    (Sum.rec (fun _ => hD _ H'.isMorse) (Sum.rec (fun _ => hD _ N.isMorse) fun _ => hD _ N.isMorse))
    (by linarith) hr hS hS' hV hVd (hV₀.mono (by linarith)) (hV'.mono (by linarith)) (hodd V' hV')
    hP₁ hP₂'
  convert hu using 4 with x y
  have h4 := hm x y
  simp only [hd, zero_mul, mul_zero, Finset.sum_const_zero, sub_zero] at h4
  exact sub_eq_zero.1 h4

end Passage

end FurtherProofs.Orbifold
