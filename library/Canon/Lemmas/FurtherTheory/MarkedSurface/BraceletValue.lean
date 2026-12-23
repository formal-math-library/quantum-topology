/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.TropicalSemifield
import Canon.Lemmas.FurtherTheory.MarkedSurface.BandPower
import Canon.Lemmas.MarkedSurface.BandGraph.EssentialLoopElement
import Canon.Lemmas.MarkedSurface.BandGraph.LoopElementUnique
import Canon.Lemmas.MarkedSurface.BandGraph.LoopPathExists

/-!
# The element of a loop run through several times

The deck transformation of a loop run through `k` times is the `k`-th power of that of the loop,
so its lifted triangles are those of the loop, `k` times over, and its band graph has the value of
the repeated band.  Hence its element is, up to a coefficient, the `k`-th Dickson polynomial of
the first kind in the element of the loop, and for principal coefficients exactly that polynomial
with the product of the coefficients of the crossed arcs as parameter: Proposition `x_Brac_k =
T_k(x)` of Musiker, Schiffler and Williams, here from traces and without skein relations.

## Main results

* `FurtherTheory.not_nullhomotopic_pow`: the loop run through `k` times does not contract.
* `FurtherTheory.exists_isLoopElement_pow`: the element of the loop run through `k` times.
-/

open Set Filter Topology FareySet FareySet.IdealTriangulation Cluster ClusterAlgebra MarkedSurface
open Cluster.Farey (turns)
open scoped Manifold

noncomputable section

namespace FurtherTheory

/-- A period `k` times as fast moves a lift by the `k`-th power. -/
theorem isLoopDeck_pow {X G E : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace E]
    [MulAction G E] {p : E → X} {f : ℝ → X} {g : G} (h : IsLoopDeck p f g) (k : ℕ) :
    IsLoopDeck p (fun t => f (k * t)) (g ^ k) := by
  obtain ⟨K, hK, hKp, hKg⟩ := h
  refine ⟨fun t => K (k * t), hK.comp (continuous_const.mul continuous_id), fun t => hKp _,
    fun t => ?_⟩
  have key : ∀ (j : ℕ) (u : ℝ), K (u + j) = g ^ j • K u := by
    intro j
    induction j with
    | zero => intro u; simp
    | succ j ih =>
      intro u
      rw [Nat.cast_succ, ← add_assoc, hKg, ih, ← mul_smul, ← pow_succ']
  simpa [mul_add] using key k (k * t)

section Chains

variable {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] {label : Sym2 C → Option ι}

/-- Corners `(u j, v j, w j)` turned by a list and closed up by `g`, with start `(u₀, v₀, w₀)`. -/
def IsTurnChain (label : Sym2 C → Option ι) (g : G) (l : List Bool) (a : ℕ → C × C × C)
    (start : C × C × C) : Prop :=
  a 0 = start ∧ (∀ j ≤ l.length, IsCorner label (a j).1 (a j).2.1 (a j).2.2) ∧
    (∀ (j : ℕ) (hj : j < l.length), if l[j] = true then
        (a (j + 1)).1 = (a j).1 ∧ (a (j + 1)).2.1 = (a j).2.2
      else (a (j + 1)).1 = (a j).2.2 ∧ (a (j + 1)).2.1 = (a j).2.1) ∧
    a l.length = g • start

/-- Chains from one start follow each other, the second translated by the first. -/
theorem IsTurnChain.append (hl : ∀ (g : G) (s : Sym2 C), label (Sym2.map (g • ·) s) = label s)
    [IsFareyAction G C] {g g' : G} {l l' : List Bool} {a a' : ℕ → C × C × C}
    {start : C × C × C} (h : IsTurnChain label g l a start) (h' : IsTurnChain label g' l' a'
        start) :
    IsTurnChain label (g * g') (l ++ l')
      (fun j => if j < l.length then a j else g • a' (j - l.length)) start := by
  obtain ⟨h0, hc, hn, he⟩ := h
  obtain ⟨h0', hc', hn', he'⟩ := h'
  have hglue : ∀ j ≤ l.length,
      (if j < l.length then a j else g • a' (j - l.length)) = a j := fun j hj => by
    rcases lt_or_eq_of_le hj with h | h
    · exact if_pos h
    · rw [if_neg (by omega), h, Nat.sub_self, h0', he]
  have hlate : ∀ i, (if l.length + i < l.length then a (l.length + i)
      else g • a' (l.length + i - l.length)) = g • a' i := fun i => by
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  refine ⟨(hglue 0 (Nat.zero_le _)).trans h0, fun j hj => ?_, fun j hj => ?_, ?_⟩ <;> dsimp only
  · rcases le_or_gt j l.length with h | h
    · rw [hglue j h]
      exact hc j h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h.le
      rw [hlate]
      exact isCorner_smul hl g (hc' i (by simpa using hj))
  · rw [List.length_append] at hj
    rcases lt_or_ge j l.length with h | h
    · simp only [List.getElem_append_left h, hglue j h.le, hglue (j + 1) h]
      exact hn j h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      simp only [List.getElem_append_right h, Nat.add_sub_cancel_left, add_assoc]
      rw [if_neg (show ¬ l.length + i < l.length by omega),
        if_neg (show ¬ l.length + (i + 1) < l.length by omega)]
      have := hn' i (by omega)
      split_ifs at this ⊢ <;>
        exact ⟨congrArg (g • ·) this.1, congrArg (g • ·) this.2⟩
  · simp only [List.length_append, hlate, he', mul_smul]

/-- A closed chain followed `k` times. -/
theorem IsTurnChain.exists_repeated (hl : ∀ (g : G) (s : Sym2 C), label (Sym2.map (g • ·) s) =
    label s)
    [IsFareyAction G C] {g : G} {l : List Bool} {a : ℕ → C × C × C} {start : C × C × C}
    (h : IsTurnChain label g l a start) (k : ℕ) :
    ∃ a', IsTurnChain label (g ^ k) (BandPower.repeated k l) a' start := by
  induction k with
  | zero =>
    refine ⟨fun _ => start, rfl, fun j hj => ?_, fun j hj => absurd hj (by simp
        [BandPower.repeated]), ?_⟩
    · rw [← h.1]
      exact h.2.1 0 (Nat.zero_le _)
    · rw [pow_zero, one_smul]
  | succ k ih =>
    obtain ⟨a', ha'⟩ := ih
    rw [BandPower.repeated_succ, pow_succ']
    exact ⟨_, h.append hl ha'⟩

end Chains

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}
  {R : Realisation o T}

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] in
/-- The closing chain of corners of a lifted closed path. -/
theorem exists_isTurnChain {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C]
    [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
    {L : FareySet.IdealTriangulation G p cusp (ι ⊕ Fin R.segmentCount)}
    {π : C × C × C → Fin R.faceCount × Fin 3} {d : ℕ} {c : CrossingPath R.triangulation.side d}
    (hc : c.IsClosed) (hd : 0 < d) {cl : ℕ → Fin 3 → C} {g : G}
    (hcl : ∀ i (hi : i < d + 1), L.IsLiftedFace π (c.face ⟨i, hi⟩) (cl i))
    (hlink : ∀ i (hi : i < d), cl (i + 1) (c.entry ⟨i, hi⟩) = cl i (c.exit ⟨i, hi⟩ + 1) ∧
      cl (i + 1) (c.entry ⟨i, hi⟩ + 1) = cl i (c.exit ⟨i, hi⟩))
    (hg : ∀ k, cl d k = g • cl 0 k) :
    ∃ a start, IsTurnChain L.label g (c.loopTurns hd) a start ∧
      π start = c.entryDart ⟨0, hd⟩ := by
  have := L.isFareyAction
  let e₀ := c.entry ⟨0, hd⟩
  let start : C × C × C := (cl 1 e₀, cl 1 (e₀ + 1), cl 1 (e₀ + 2))
  let a : ℕ → C × C × C := fun j =>
    if h : j < d then (cl (j + 1) (c.entry ⟨j, h⟩), cl (j + 1) (c.entry ⟨j, h⟩ + 1),
      cl (j + 1) (c.entry ⟨j, h⟩ + 2)) else g • start
  have hlen : (c.loopTurns hd).length = d := by simp [CrossingPath.turnBits]; omega
  have hlast : a d = g • start := dif_neg (lt_irrefl d)
  refine ⟨a, start, ⟨dif_pos hd, fun j hj => ?_, fun j hj => ?_, by rw [hlen, hlast]⟩,
    (hcl 1 (by omega) _).2⟩
  · rcases lt_or_ge j d with h | h
    · simp only [a, dif_pos h]
      exact (hcl (j + 1) (by omega) _).1
    · obtain rfl : j = d := by omega
      rw [hlast]
      exact isCorner_smul L.label_smul g (hcl 1 (by omega) _).1
  · have f0 : ∀ b : Fin 3, b + 1 + 1 = b + 2 ∧ b + 2 + 1 = b := by decide
    have hj' : j < d := hlen ▸ hj
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj') with h | h
    · have hget : (c.loopTurns hd)[j] =
          decide (c.exit ⟨j + 1, h⟩ ≠ c.entry ⟨j, by omega⟩ + 1) := by
        rw [List.getElem_append_left (by simp [CrossingPath.turnBits]; omega)]
        simp [CrossingPath.turnBits]
      have hx := c.exit_succ_eq j h
      simp only [hget, a, dif_pos hj', dif_pos h, (hlink (j + 1) h).1, (hlink (j + 1) h).2]
      generalize decide (c.exit ⟨j + 1, h⟩ ≠ c.entry ⟨j, by omega⟩ + 1) = b at hx ⊢
      rw [hx]
      cases b <;> simp [f0]
    · have hget : (c.loopTurns hd)[j] = c.closingTurn hd := by
        rw [List.getElem_append_right (by simp [CrossingPath.turnBits]; omega)]
        simp
      have hx := c.exit_zero_eq hc hd
      have hjd : (⟨j, hj'⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext (show j = d - 1 by omega)
      have hjd' : j + 1 = d := h
      have haj : a j = (cl d (c.entry ⟨d - 1, by omega⟩), cl d (c.entry ⟨d - 1, by omega⟩ + 1),
          cl d (c.entry ⟨d - 1, by omega⟩ + 2)) := by
        simp only [a, dif_pos hj', hjd, hjd']
      simp only [hget, hjd', hlast, haj, start, Prod.smul_mk, e₀, (hlink 0 hd).1, (hlink 0 hd).2,
        ← hg]
      generalize c.closingTurn hd = b at hx ⊢
      rw [hx]
      cases b <;> simp [f0]

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] in
/-- The turns of a closed path lead from its first crossed dart back to it. -/
theorem stripEnd_loopTurns {d : ℕ} (c : CrossingPath R.triangulation.side d) (hc : c.IsClosed)
    (hd : 0 < d) {glue : Fin R.faceCount × Fin 3 → Fin R.faceCount × Fin 3}
    (hglue : ∀ j, glue (c.exitDart j) = c.entryDart j) :
    Farey.stripEnd (fun a => (a.1, a.2 + 1)) glue (c.entryDart ⟨0, hd⟩) (c.loopTurns hd) =
      c.entryDart ⟨0, hd⟩ := by
  have happ : ∀ (l : List Bool) b e, Farey.stripEnd (fun a : Fin R.faceCount × Fin 3 =>
      (a.1, a.2 + 1)) glue e (l ++ [b]) =
      Farey.stripNext (fun a => (a.1, a.2 + 1)) glue (Farey.stripEnd (fun a => (a.1, a.2 + 1))
          glue e l) b := by
    intro l b
    induction l with
    | nil => intro e; rfl
    | cons b' l ih => intro e; exact ih _
  have h := c.stripEnd_turnBits hglue (d - 1) 0 hd (by omega)
  rw [List.drop_zero] at h
  rw [CrossingPath.loopTurns, happ, h, Farey.stripNext]
  have hx := c.exit_zero_eq hc hd
  have hface : c.face (⟨d - 1, by omega⟩ : Fin d).succ = c.face 0 := by
    rw [show (⟨d - 1, by omega⟩ : Fin d).succ = Fin.last d from Fin.ext (by simp; omega), hc.2.1]
  conv_rhs => rw [← hglue]
  congr 1
  simp only [CrossingPath.exitDart, CrossingPath.entryDart, hface]
  cases hb : c.closingTurn hd <;> rw [hb] at hx <;> simp only [cond_true, cond_false] at hx ⊢ <;>
    simp [hx, add_assoc]

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S] [T2Space S]
  [CompactSpace S] [ConnectedSpace S] in
/-- The deck transformation of a loop run through `k` times is the `k`-th power. -/
theorem isLoopDeck_loopCurve_pow {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E]
    {p : E → {x : S // x ∉ (↑M : Set S)}} {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} {g : G}
    (hg : IsLoopDeck p (CrossingPath.loopCurve ζ) g) (k : ℕ) :
    IsLoopDeck p (CrossingPath.loopCurve (ζ.comp ⟨fun u => u ^ k, continuous_pow k⟩)) (g ^ k) := by
  convert isLoopDeck_pow hg k using 1
  funext t
  simp only [CrossingPath.loopCurve, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    ← Circle.exp_nsmul, nsmul_eq_mul]
  ring_nf

/-- A loop that does not contract does not contract when it is run through several times. -/
theorem not_nullhomotopic_pow (R : Realisation o T) {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})}
    (hζ : ¬ ζ.Nullhomotopic) {k : ℕ} (hk : k ≠ 0) :
    ¬ (ζ.comp ⟨fun u => u ^ k, continuous_pow k⟩).Nullhomotopic := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, -⟩ := R.exists_lift_arcsAt
  have := L.isQuotientCoveringMap.toContinuousConstSMul
  have hpc : Continuous p := L.isQuotientCoveringMap.isCoveringMap.continuous
  have hsmul : ∀ (a : G) z, p (a • z) = p z := fun a z => L.isQuotientCoveringMap.map_smul a
  obtain ⟨g, hg⟩ := L.exists_isLoopDeck (CrossingPath.continuous_loopCurve ζ.continuous)
    (CrossingPath.periodic_loopCurve ζ)
  have hne : g ≠ 1 := by
    rintro rfl
    obtain ⟨K, hK, hKp, hKg⟩ := hg
    exact hζ (Circle.nullhomotopic_of_lift hpc hsmul (g := (1 : G))
      (fun z => one_smul G z) hK (by simpa using hKg 0) ζ fun t _ => hKp t)
  rintro ⟨y, ⟨F'⟩⟩
  let K : ℝ × ℝ → {x : S // x ∉ (↑M : Set S)} := fun q =>
    F' (projIcc 0 1 zero_le_one q.2, Circle.exp (2 * Real.pi * q.1))
  have hK : Continuous K := F'.continuous.comp ((continuous_projIcc.comp continuous_snd).prodMk
    (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)))
  obtain ⟨g', hg'⟩ := L.exists_isLoopDeck_homotopy hK fun u v => by
    simp [K, mul_add, Circle.exp_add]
  have h0 : (fun t => K (t, 0)) =
      CrossingPath.loopCurve (ζ.comp ⟨fun u => u ^ k, continuous_pow k⟩) :=
    funext fun t => by simp [K, CrossingPath.loopCurve]
  have h1 : (fun t => K (t, 1)) = fun _ => y := funext fun t => by simp [K]
  have hcst : IsLoopDeck p (fun _ : ℝ => y) (1 : G) := by
    obtain ⟨K', hK', hKp', -⟩ := h1 ▸ hg' 1
    exact ⟨fun _ => K' 0, continuous_const, fun _ => hKp' 0, fun _ => (one_smul G _).symm⟩
  obtain ⟨c', hc'⟩ := L.exists_eq_conj hcst (h1 ▸ hg' 1)
  obtain ⟨c'', hc''⟩ := L.exists_eq_conj (h0 ▸ hg' 0) (isLoopDeck_loopCurve_pow hg k)
  rw [hc', mul_one, mul_inv_cancel, mul_one, mul_inv_cancel] at hc''
  exact hne (L.eq_one_of_pow_eq_one g k hk hc'')

variable {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]

/-- In a tropical semifield `1` absorbs itself and the generators. -/
theorem one_add_eq_one_of_isTropicalSemifield {J : Type*} {gen : J → P}
    (h : IsTropicalSemifield gen) : 1 + 1 = (1 : P) ∧ ∀ j, 1 + gen j = 1 := by
  obtain ⟨ε, hgen, hadd⟩ := h
  refine ⟨ε.injective (Multiplicative.toAdd.injective ?_), fun j =>
    ε.injective (Multiplicative.toAdd.injective ?_)⟩
  · rw [hadd, inf_idem]
  · rw [hadd, hgen, map_one, toAdd_one, toAdd_ofAdd]
    exact inf_eq_left.2 (Finsupp.single_nonneg.2 zero_le_one)

open Polynomial in
open scoped Classical in
/-- **The element of an essential loop run through `k` times.** With `c₀` a closed path of the
loop, `x` its element, and `s` its auxiliary sum, it is a coefficient `a k` times the `k`-th
Dickson polynomial of the first kind in `x` with parameter `∏ y / s²`, the product over the arcs
crossed. If `1` absorbs the coefficients `y`, as principal coefficients and `y = 1` in a tropical
semifield, then `s` and every `a k` are one. -/
theorem exists_isLoopElement_pow (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (S₀ : SemifieldSeed P F ι) {ℓ : EssentialLoop (𝓡∂ 2) M} {d₀ : ℕ}
    {c₀ : CrossingPath R.triangulation.side d₀} (hc₀ : c₀.RunsAround ℓ) :
    ∃ (x : F) (s : P) (a : ℕ → P), a 1 = 1 ∧
      (1 + 1 = (1 : P) → (∀ i, 1 + S₀.y i = 1) → s = 1 ∧ ∀ k, a k = 1) ∧
      ∀ ζ, ℓ.IsParametrisation ζ → IsLoopElement R S₀ ζ 0 x ∧ ∀ k, 1 ≤ k →
        IsLoopElement R S₀ (ζ.comp ⟨fun u => u ^ k, continuous_pow k⟩) 0
          (SemifieldSeed.coeff (a k) *
            (dickson 1 (SemifieldSeed.coeff ((∏ j, S₀.y (c₀.label j)) / s ^ 2)) k).eval x) := by
  classical
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -, -⟩ := R.exists_lift_arcsAt
  have := L.isFareyAction
  let T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin R.faceCount)
      (ι ⊕ Fin R.segmentCount) := R.triangulation
  have : ConnectedSpace {x : S // x ∉ (↑M : Set S)} := connectedSpace_notMem M
  have : Finite (ι ⊕ Fin R.segmentCount) := T₀.finite_edges
  have : Finite ι := Finite.sum_left (β := Fin R.segmentCount)
  let _ : Fintype ι := Fintype.ofFinite ι
  have hs : Surface.SideLeTwo T₀.side := T₀.side_le_two
  let edge : ι ⊕ Fin R.segmentCount → Option ι := Sum.elim some fun _ => none
  obtain ⟨Mod⟩ := Farey.exists_cuspModel hs edge
    (FareySet.IdealTriangulation.reflTransGen_faceLinked_of_connectedSpace T₀)
    (⟨L.label_smul, L.exists_smul_eq, L.label_eq_none_of_isDiag, L.not_crosses, L.finite_crosses,
      L.exists_crosses, L.exists_three⟩ : FareySet.IdealTriangulation.IsLabelling G L.label) hπ
  let Ev : (Farey.sideChart hs edge).Evaluation P F := Farey.Chart.Evaluation.ofCluster
    FareySet.Development.next (Farey.partner T₀.side) FareySet.Development.next_next_next
    (Farey.partner_partner hs) (fun a => edge (T₀.side a.1 a.2))
    (fun a => congrArg edge (Farey.side_partner a)) S₀.y S₀.algebraicIndependent
  let H := Farey.sideChart hs edge
  have hxv : ∀ e, Ev.toF (H.x e) =
      Sum.elim S₀.x (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    have hn : Ev.normalized (H.x e) = Sum.elim S₀.x (fun _ => 1) (T₀.side e.1 e.2) := by
      rcases h : T₀.side e.1 e.2 with i | i
      · exact Farey.Chart.Evaluation.normalized_x_ofCluster _ _ _ _ _ _ _ _
          (show edge (T₀.side e.1 e.2) = some i by rw [h]; rfl)
      · exact Farey.Chart.Evaluation.normalized_x_ofCluster_of_none _ _ _ _ _ _ _ _
          (show edge (T₀.side e.1 e.2) = none by rw [h]; rfl)
    refine Eq.trans ?_ hn
    rw [Farey.Chart.Evaluation.normalized, Ev.toP_x, map_one, div_one]
  have hyv : ∀ e, Ev.toP (H.y e) =
      Sum.elim S₀.y (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    refine (Farey.Chart.Evaluation.toP_y_ofCluster _ _ _ _ _ _ _ _ _).trans ?_
    show (edge (T₀.side e.1 e.2)).elim 1 S₀.y = Sum.elim S₀.y (fun _ => 1) (T₀.side e.1 e.2)
    rcases T₀.side e.1 e.2 with i | i <;> rfl
  have hglue : ∀ {d : ℕ} (c : CrossingPath R.triangulation.side d) j,
      H.glue (c.exitDart j) = c.entryDart j := fun c j =>
    Farey.partner_eq_of_glued hs
      ⟨(c.side_exit j).trans (c.side_entry j).symm, c.exit_ne_entry j⟩
  -- the chain of the given path
  obtain ⟨f₀, g₀, cl₀, hf₀, hfp₀, hfi₀, hr₀, hdeck₀, hcl₀, hlink₀, hg₀⟩ :=
    hc₀.exists_isLoopDeck hπ hL
  have hd₀ : 0 < d₀ := hc₀.1.1
  set e := c₀.entryDart ⟨0, hd₀⟩ with he_def
  set l := c₀.loopTurns hd₀ with hl_def
  have hclose : Farey.stripEnd H.rot H.glue e l = e :=
    stripEnd_loopTurns c₀ hc₀.1 hd₀ (hglue c₀)
  obtain ⟨u₀, start, hchain, hstart⟩ := exists_isTurnChain hc₀.1 hd₀ hcl₀ hlink₀ hg₀
  let A : ℕ → _ := fun k => BandPower.bandValue H e (BandPower.repeated k l)
  let s₁ : P := Ev.toP (BandPower.bandValue H e l)
  have hweight : Ev.toP (H.weight e (turns l)) = ∏ j, S₀.y (c₀.label j) := by
    rw [BandPower.toP_weight_turns Ev hclose]
    refine (CrossingPath.prod_stripDarts_take (c := c₀) (fun a => Ev.toP (H.y a)) (hglue c₀)
        hd₀).trans
      (Finset.prod_congr rfl fun j _ => ?_)
    rw [hyv]
    show Sum.elim _ _ (R.triangulation.side (c₀.face j.succ) (c₀.entry j)) = _
    rw [c₀.side_entry j]
    rfl
  have hnorm : ∀ k, Ev.normalized (A k) = Ev.coeff (s₁ ^ k / Ev.toP (A k)) *
      (dickson 1 (Ev.coeff ((∏ j, S₀.y (c₀.label j)) / s₁ ^ 2)) k).eval
        (Ev.normalized (BandPower.bandValue H e l)) := fun k => by
    rw [Farey.Chart.Evaluation.normalized, BandPower.toF_bandValue Ev hclose k, hweight]
    simp only [s₁, _root_.map_div, map_pow]
    ring
  refine ⟨Ev.normalized (BandPower.bandValue H e l), s₁, fun k => s₁ ^ k / Ev.toP (A k),
    by simp [A, s₁, BandPower.repeated], fun h11 hy => ?_, ?_⟩
  · have h1 : ∀ (e' : Fin R.faceCount × Fin 3) (l' : List Bool),
        Ev.toP (BandPower.bandValue H e' l') = 1 := by
      refine BandPower.toP_bandValue_eq_one Ev (fun r => 1 + r = 1) h11 (fun a b ha hb => ?_)
        (fun a b ha hb => by rw [← add_assoc, ha, hb]) (fun a ha => ha) fun a => ?_
      · have h := CoefficientSemifield.add_mul 1 b a
        rw [hb, one_mul, mul_comm b] at h
        rw [← ha, add_assoc, ← h]
      · rw [hyv]
        rcases R.triangulation.side a.1 a.2 with i | i
        exacts [hy i, h11]
    exact ⟨h1 _ _, fun k => by simp [A, s₁, h1]⟩
  -- the paths of the turned loops
  have key : ∀ ζ, ℓ.IsParametrisation ζ → ∀ k, 1 ≤ k →
      IsLoopElement R S₀ (ζ.comp ⟨fun u => u ^ k, continuous_pow k⟩) 0 (Ev.normalized (A k)) := by
    intro ζ hζ k hk
    obtain ⟨g, hg⟩ := L.exists_isLoopDeck (CrossingPath.continuous_loopCurve ζ.continuous)
      (CrossingPath.periodic_loopCurve ζ)
    obtain ⟨b, hb⟩ : ∃ b : G, g = b * g₀ * b⁻¹ ∨ g = b * g₀⁻¹ * b⁻¹ := by
      refine EssentialLoop.exists_deck_conj L hf₀ hfp₀ hfi₀
        (CrossingPath.continuous_loopCurve ζ.continuous) (CrossingPath.periodic_loopCurve ζ)
        (CrossingPath.eq_add_int_of_loopCurve_eq hζ.1) hr₀ ?_ hdeck₀ hg
      convert hζ.2 using 1
      ext y
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨z, rfl⟩
        refine ⟨Complex.arg (z : ℂ) / (2 * Real.pi), ?_⟩
        simp [CrossingPath.loopCurve, mul_div_cancel₀, Real.pi_ne_zero, Circle.exp_arg]
    have hgk := isLoopDeck_loopCurve_pow hg k
    have hnull := not_nullhomotopic_pow R hζ.not_nullhomotopic (k := k) (by omega)
    obtain ⟨d', c', η, hη, hc'⟩ := R.exists_followsLoop_of_not_nullhomotopic hnull
    obtain ⟨g', cl', hdeck', hcl', hlink', hg'⟩ := hc'.exists_isLoopDeck hη hπ hL
    obtain ⟨b', hb'⟩ := L.exists_eq_conj hgk hdeck'
    obtain ⟨h', hh'⟩ : ∃ h : G, g' = h * g₀ ^ k * h⁻¹ ∨ g' = h * (g₀ ^ k)⁻¹ * h⁻¹ := by
      refine ⟨b' * b, ?_⟩
      rcases hb with rfl | rfl <;> rw [hb', conj_pow]
      · exact Or.inl (by group)
      · exact Or.inr (by rw [inv_pow]; group)
    have hd' : 0 < d' := hc'.1.1
    obtain ⟨γ', hγ'⟩ := Mod.exists_deck_word g'
    obtain ⟨γ₀, hγ₀⟩ := Mod.exists_deck_word (g₀ ^ k)
    obtain ⟨uk, hk0, hkc, hkn, hke⟩ := hchain.exists_repeated L.label_smul k
    obtain ⟨ε₀, hε₀, m₀, hm₀, E₀⟩ := Farey.CuspModel.IsDeckWord.exists_wordTrace_eq
      (hkc 0 (Nat.zero_le _)) (hγ₀ : Mod.IsDeckWord (g₀ ^ k) γ₀) (hγ' : Mod.IsDeckWord g' γ') hh'
    obtain ⟨ε₁, hε₁, m₁, hm₁, E₁⟩ := Farey.CuspModel.IsDeckWord.exists_wordTrace_chain
      (hγ₀ : Mod.IsDeckWord (g₀ ^ k) γ₀) (BandPower.repeated k l)
      (u := fun j => (uk j).1) (v := fun j => (uk j).2.1) (w := fun j => (uk j).2.2) hkc hkn
      ⟨congrArg Prod.fst (hke.trans (congrArg (g₀ ^ k • ·) hk0.symm)),
        congrArg (fun q => q.2.1) (hke.trans (congrArg (g₀ ^ k • ·) hk0.symm))⟩
    obtain ⟨ε₂, hε₂, m₂, hm₂, E₂⟩ :=
      c'.exists_wordTrace_eq_loopTurns Mod hc'.1 hd' hcl' hlink' hg' hγ'
    rw [show π ((uk 0).1, (uk 0).2.1, (uk 0).2.2) = e from
      (congrArg π hk0).trans hstart] at E₁
    have hB : BandPower.bandValue H (c'.entryDart ⟨0, hd'⟩) (c'.loopTurns hd') =
        Farey.bandSum H.rot H.glue H.x H.y (c'.entryDart ⟨0, hd'⟩) (c'.loopTurns hd') /
          ∏ j, H.x (c'.entryDart j) := by
      rw [BandPower.bandValue, BandPower.crossed]
      congr 1
      exact c'.prod_stripDarts_take H.x (hglue c') hd'
    rw [E₂, E₁, BandPower.wordTrace_turns, BandPower.wordTrace_turns] at E₀
    have hval : c'.loopVar Ev hd' = Ev.normalized (A k) := by
      rw [CrossingPath.loopVar, ← hB]
      have hm0 : m₂ ≠ 0 := H.mono_ne_zero hm₂
      have hunit : ∀ {z : ℤ}, z = 1 ∨ z = -1 →
          (z : _) * (z : Cluster.Farey.RationalFunctions (ι ⊕ ι)) = 1 := by
        rintro z (rfl | rfl) <;> simp
      refine Ev.normalized_eq_of_eq_mul (BandPower.bandValue_mem _ _) (BandPower.bandValue_mem _ _)
        (ε := ε₂ * (-1) ^ (c'.loopTurns hd').length * ε₀ * ε₁ *
          (-1) ^ (BandPower.repeated k l).length)
        (m := m₂⁻¹ * m₀ * m₁) (H.mono.mul_mem (H.mono.mul_mem (H.mono_inv hm₂) hm₀) hm₁) ?_ ?_
      · rcases hε₂ with rfl | rfl <;> rcases hε₀ with rfl | rfl <;> rcases hε₁ with rfl | rfl <;>
          rcases neg_one_pow_eq_or ℤ (c'.loopTurns hd').length with e1 | e1 <;>
          rcases neg_one_pow_eq_or ℤ (BandPower.repeated k l).length with e2 | e2 <;>
          rw [e1, e2] <;> simp
      · push_cast
        field_simp
        have hp := hunit (neg_one_pow_eq_or ℤ (c'.loopTurns hd').length)
        push_cast at hp
        generalize (-1 : Cluster.Farey.RationalFunctions (ι ⊕ ι)) ^ (c'.loopTurns hd').length = q
          at hp E₀ ⊢
        generalize BandPower.bandValue H (c'.entryDart ⟨0, hd'⟩) (c'.loopTurns hd') = Y at E₀ ⊢
        linear_combination ((ε₂ : _) * q) * E₀ - (m₂ * Y * q * q) * hunit hε₂ - (m₂ * Y) * hp
    obtain ⟨Pmin, hP, -⟩ := c'.existsUnique_isMinimalMatching hd'
    choose! J hJ using fun Q (hQ : Q ∈ c'.goodMatchings) =>
      (c'.existsUnique_isHeightSet hP (show c'.IsPerfectMatching Q by
        simpa [CrossingPath.perfectMatchings] using (Finset.mem_filter.1 hQ).1)).exists
    obtain ⟨s, hs', hsum⟩ :=
      c'.exists_sum_eq_mul_loopVar Ev hc'.1 hd' rfl (hglue c') hxv hyv hP J hJ
    rw [hval] at hsum
    exact ⟨hbd, Or.inr ⟨d', c', Pmin, J, s, ⟨⟨η, hη, hc'⟩, fun _ _ ⟨η', hη', h⟩ =>
      (hc'.length_eq h (hη.symm.trans hη')).le⟩, hP, hJ, hs', by rw [pow_zero, one_mul]; exact
          hsum⟩⟩
  intro ζ hζ
  refine ⟨?_, fun k hk => hnorm k ▸ key ζ hζ k hk⟩
  have h := key ζ hζ 1 le_rfl
  have h1 : A 1 = BandPower.bandValue H e l := by simp [A, BandPower.repeated]
  rw [h1] at h
  convert h using 1
  ext u
  simp

end FurtherTheory

end
