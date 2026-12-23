/-
Discs near a branch are near the row of its discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.ChainSizes
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.MovedVelocities
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RowLevels

/-!
# The row of a branch

The discs of a branch without side branches form a row: each hangs at the last puncture of the one
before.  Discs that come nearer and nearer to the branch are near this row.

## Main definitions

* `KnotContact.branchSource`: the puncture of a disc of the row from which a puncture comes.

## Main results

* `KnotContact.Gluing.IsBranch.branchSource_lt`, `KnotContact.Gluing.IsBranch.range_branchSource`:
  the order of the punctures of a branch, and those that remain.
* `KnotContact.Gluing.IsBranch.exists_isNearRow`: discs near a branch are near the row.
-/

open Set Filter Topology UpperHalfPlane

noncomputable section

namespace KnotContact

open Compactness Gluing

variable {ν : Type} {m K : ℕ} {W : Fin (m + 1 + 1) → RowDisc ν} {p₀ : Fin (W 0).arity}
  {p : Fin m → Fin (W 1).arity} {𝒯 : Set Target} {L : Set Phase} {R σ : ℝ} {V : Cylinders ν}
  {N : Phase → Phase} {T : Target} {F : FramedTarget} {S : Subgroup ℝˣ}

/-- The puncture of a disc of a row from which a puncture of a branch comes. -/
def branchSource (p₀ : Fin (W 0).arity) (p : Fin m → Fin (W 1).arity) :
    BranchIndex p₀ p (fun i => (W i.succ.succ).arity) → Σ i, Fin (W i).arity :=
  Sum.elim (fun j => ⟨0, j⟩) (Sum.elim (fun j => ⟨1, j⟩) fun z => ⟨z.1.succ.succ, z.2⟩)

section

variable (h : IsBranch 𝒯 L R V N (W 0).disc (W 1).disc (fun i : Fin m => (W i.succ.succ).disc) p₀ p
    (W 0).top (W 0).ends (W 1).ends (fun i => (W i.succ.succ).ends) σ T)
  (J : Fin K ≃ BranchIndex p₀ p (fun i => (W i.succ.succ).arity))
  (hJ : ∀ x y, x < y → branchLevel p₀ p _ (J x) < branchLevel p₀ p _ (J y) ∨
    branchLevel p₀ p _ (J x) = branchLevel p₀ p _ (J y) ∧
      branchPoint (W 0).disc (W 1).disc (fun i : Fin m => (W i.succ.succ).disc) p₀ p (J x) <
        branchPoint (W 0).disc (W 1).disc (fun i : Fin m => (W i.succ.succ).disc) p₀ p (J y))

/-- The number of a disc of a branch. -/
theorem val_branchSource_fst (hm : m ≤ 1) (y) :
    ((branchSource (W := W) p₀ p y).1 : ℕ) = branchLevel p₀ p _ y := by
  rcases y with y | y | ⟨i, y⟩
  · rfl
  · rfl
  · simp [branchSource, branchLevel]
    lia

/-- The place of a puncture on its disc. -/
theorem branchPoint_eq (y) :
    branchPoint (W 0).disc (W 1).disc (fun i : Fin m => (W i.succ.succ).disc) p₀ p y =
      (W (branchSource p₀ p y).1).disc.point (branchSource p₀ p y).2 := by
  rcases y with y | y | y <;> rfl

include h

theorem Gluing.IsBranch.le_one : m ≤ 1 := by
  have := h.subsingleton
  rw [← Fintype.card_fin m]
  exact Fintype.card_le_one_iff_subsingleton.2 this

theorem Gluing.IsBranch.strictMono_row (i) : StrictMono (W i).disc.point :=
  Fin.cases h.strictMono.1 (Fin.cases h.strictMono.2.1 h.strictMono.2.2) i

include hJ in
/-- The order of the punctures. -/
theorem Gluing.IsBranch.branchSource_lt (l l' : Fin K) (hl : l < l') :
    (branchSource p₀ p (J l)).1 < (branchSource p₀ p (J l')).1 ∨
      (branchSource p₀ p (J l)).1 = (branchSource p₀ p (J l')).1 ∧
        ((branchSource p₀ p (J l)).2 : ℕ) < (branchSource p₀ p (J l')).2 := by
  have h1 := hJ l l' hl
  simp only [← val_branchSource_fst h.le_one, Fin.val_inj, Fin.val_fin_lt, branchPoint_eq] at h1
  refine h1.imp_right fun ⟨h2, h3⟩ => ⟨h2, ?_⟩
  generalize branchSource p₀ p (J l) = a at *
  generalize branchSource p₀ p (J l') = b at *
  obtain ⟨i, a⟩ := a
  obtain ⟨i', b⟩ := b
  obtain rfl : i = i' := h2
  exact (h.strictMono_row i).lt_iff_lt.1 h3

/-- The punctures that remain. -/
theorem Gluing.IsBranch.range_branchSource : range (fun l => branchSource p₀ p (J l)) =
    {x | x.1 = Fin.last _ ∨ (x.2 : ℕ) + 1 < (W x.1).arity} := by
  have hm := h.le_one
  have hlt {k : ℕ} {a b : Fin k} (hb : ∀ j, j ≤ b) : (a : ℕ) + 1 < k ↔ a ≠ b := by
    refine ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
    · have h3 := Fin.le_def.1 (hb ⟨a + 1, h1⟩)
      simp [h2] at h3
    · have h3 := Fin.lt_def.1 ((hb a).lt_of_ne h1)
      have := b.isLt
      lia
  refine (J.surjective.range_comp (branchSource p₀ p)).trans (ext fun x => ⟨?_, fun hx => ?_⟩)
  · rintro ⟨j | j | ⟨i, j⟩, rfl⟩
    · exact .inr ((hlt h.last.1).2 j.2)
    · by_cases h1 : m = 0
      · subst h1
        exact .inl rfl
      · let i : Fin m := ⟨0, Nat.pos_of_ne_zero h1⟩
        exact .inr ((hlt (h.last.2 i)).2 fun h2 => j.2 ⟨i, h2.symm⟩)
    · refine .inl (Fin.ext ?_)
      simp [branchSource]
      lia
  · obtain ⟨i, a⟩ := x
    induction i using Fin.cases with
    | zero => exact ⟨.inl ⟨a, (hlt h.last.1).1 (hx.resolve_left (Fin.last_pos).ne)⟩, rfl⟩
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        refine ⟨.inr (.inl ⟨a, fun ⟨i, hi⟩ => ?_⟩), rfl⟩
        refine (hlt (h.last.2 i)).1 (hx.resolve_left fun h1 => ?_) hi.symm
        have h2 := congrArg Fin.val h1
        simp at h2
        exact (Fin.pos i).ne' h2
      | succ i => exact ⟨.inr (.inr ⟨i, a⟩), rfl⟩

/-- The punctures where discs hang. -/
theorem Gluing.IsBranch.exists_joints : ∃ z : ∀ i : Fin (m + 1), Fin (W i.castSucc).arity,
    (∀ i, (z i : ℕ) + 1 = (W i.castSucc).arity) ∧
      ∀ {α : Type} (f : ∀ i, Fin (W i).arity → α),
        branchJoint (Equiv.refl (Fin m)) p₀ p (f 0) (f 1) = fun i => f _ (z i) := by
  have hlast {k : ℕ} {b : Fin k} (hb : ∀ j, j ≤ b) : (b : ℕ) + 1 = k := by
    have h1 := Fin.le_def.1 (hb ⟨k - 1, by have := b.isLt; lia⟩)
    have := b.isLt
    simp at h1
    lia
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le_one
  · refine ⟨Fin.cons (α := fun i : Fin 1 => Fin (W i.castSucc).arity) p₀ fun i => i.elim0,
      Fin.cases (hlast h.last.1) fun i => i.elim0, fun f => funext (Fin.cases rfl fun i => i.elim0)⟩
  · refine ⟨Fin.cons (α := fun i : Fin 2 => Fin (W i.castSucc).arity) p₀
      (Fin.cons (α := fun i : Fin 1 => Fin (W i.succ.castSucc).arity) (p 0) fun i => i.elim0),
      Fin.cases (hlast h.last.1) (Fin.cases (hlast (h.last.2 0)) fun i => i.elim0),
      fun f => funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))⟩

variable {x : ℕ → Fin K → ℝ} {u : ℕ → ℂ → Phase} {v : ℕ → HalfMap} {ρ : ℝ} {ε r c a₁ b₁ : ℕ → ℝ}
  {a' b' : ℕ → Fin m → ℝ}

include hJ in
/-- **Discs nearer and nearer to a branch are near the row of its discs.** -/
theorem Gluing.IsBranch.exists_isNearRow (hV : IsSetting 𝒯 L R V) (hF : EqOn T.acs F.acs punctured)
    (hS : S = ⊥ ∨ ∀ s : ℝ, 0 < s → (T.scale s).IsSame T) (hx : ∀ n, StrictMono (x n))
    (hu : ∀ n, IsEndDisc T L R V (x n) (W 0).top (fun a =>
      (W (branchSource p₀ p (J a)).1).ends (branchSource p₀ p (J a)).2) (u n))
    (huv : ∀ n (z : ℍ), v n z = u n z) (hε : Tendsto ε atTop (𝓝[>] 0))
    (hv : ∀ n, HasBranchAt N ρ (W 0).disc (W 1).disc (fun i : Fin m => (W i.succ.succ).disc) p₀ p S
      σ (ε n) (v n) (r n) (c n) 0 0 (a₁ n) (b₁ n) (a' n) (b' n))
    (hm : ∀ i ≠ 1, ∀ s > 0, (S = ⊥ → s = 1) → ∀ y : Phase, y.2 ≠ 0 → F.MatchesAt L (W i).target s y)
    (hm' : (∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → F.MatchesAt L (W 1).target s y) ∨
      S = ⊥ ∧ σ = 1 ∧ (∀ j ∉ range p, 0 < V.action ((W 1).ends j)) ∧
        ∃ M > 0, ∀ s > 0, ∀ y : Phase, y.2 ≠ 0 → ‖y.2‖ < M → F.MatchesAt L (W 1).target s y) :
    let t n := branchRow (Equiv.refl (Fin m)) 1 (Real.exp (a₁ n)) fun i => Real.exp (a' n i)
    ∃ b, IsNearRow T L R V W (fun a => branchSource p₀ p (J a)) F x u
      (fun n => branchRow (Equiv.refl (Fin m)) (Real.exp (c n)) (Real.exp (c n + σ * r n)) fun _ =>
        Real.exp (c n)) (fun n => branchRow (Equiv.refl (Fin m)) 0 (b₁ n) (b' n)) t
      (chainRadius t) b := by
  intro t
  obtain ⟨hr, hD₀, hD₁, hE, ha, hb, hab⟩ := tendsto_of_hasBranchAt hε hv
  obtain ⟨z, hz, hjoint⟩ := h.exists_joints
  have hconv {k n : ℕ} {D : MarkedDisc k n} {a b c : ℕ → ℝ}
      (hD : TendstoLocallyUniformlyOn (fun m => (v m).moved (a m) (b m) (c m)) D.map atTop
        {z | 0 < z.im}) : TendstoLocallyUniformlyOn (fun m z => scaleFibre (Real.exp (c m))
          (u m (b m + Real.exp (a m) * z))) D.map atTop {z | 0 < z.im} :=
    hD.congr fun n z hz => HalfMap.moved_eq (huv n) _ _ _ hz
  have hc := h.isDiscChain (c' := c) h.le_one (Equiv.refl _) J (e := fun a =>
    (W (branchSource p₀ p (J a)).1).ends (branchSource p₀ p (J a)).2) (fun a => by
      rcases J a with j | j | j <;> rfl) hu (fun n l l' hl => ?_) hr
    (hS.imp_left fun hS n => (hv n).eq_zero hS) (hconv hD₀) (hconv hD₁) (fun i => hconv (hE i)) ha
    hb hab
  · have hc' : IsDiscChain 𝒯 L R V (fun a => (branchSource p₀ p (J a)).1) (fun _ => T) x u (W 0).top
        (fun a => (W (branchSource p₀ p (J a)).1).ends (branchSource p₀ p (J a)).2)
        (fun i => (W i).disc.target)
        (fun a => (W (branchSource p₀ p (J a)).1).disc.point (branchSource p₀ p (J a)).2)
        (fun i => (W i.castSucc).disc.point (z i)) (fun i => (W i.castSucc).ends (z i))
        (fun i => (W i).disc.map) (fun n => branchRow (Equiv.refl (Fin m)) 0 (b₁ n) (b' n)) t
        (fun n => branchRow (Equiv.refl (Fin m)) (Real.exp (c n)) (Real.exp (c n + σ * r n))
          fun _ => Real.exp (c n)) := by
      rw [← hjoint fun i => (W i).disc.point, ← hjoint fun i => (W i).ends]
      simp only [Real.exp_zero] at hc
      convert hc using 1
      · funext a
        rcases J a with j | j | j <;> rfl
      · exact funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
      · exact funext fun a => (branchPoint_eq _).symm
      · exact funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))
    have hne (n) {ζ : ℂ} (hζ : ζ ∈ upperHalf) (hζ' : ∀ a, ζ ≠ x n a) : (u n ζ).2 ≠ 0 :=
      (hu n).isBoundedCurve.toIsCurve.mapsTo ⟨hζ', hζ⟩
    have hother (n i) (hi : i ≠ 1) {ζ : ℂ} (hζ : ζ ∈ upperHalf) (hζ' : ∀ a, ζ ≠ x n a) :
        F.MatchesAt L (W i).target (Real.exp (c n)) (u n ζ) :=
      hm i hi _ (Real.exp_pos _) (fun h0 => by rw [(hv n).eq_zero h0, Real.exp_zero]) _
        (hne n hζ hζ')
    refine hc'.exists_isNearRow hV (h.branchSource_lt J hJ) (h.range_branchSource J) hz hF hx
      (fun n => ⟨rfl, rfl⟩) (Fin.cases (.of_forall fun n ζ hζ hζ' _ _ =>
        hother n 0 (by simp) hζ hζ') (Fin.cases ?_ fun i => .of_forall fun n ζ hζ hζ' _ _ =>
          hother n i.succ.succ (by simp [Fin.ext_iff]) hζ hζ'))
    obtain hm' | ⟨hS, rfl, hfree, M, hM, hm'⟩ := hm'
    · exact .of_forall fun n ζ hζ hζ' _ _ => hm' _ (Real.exp_pos _) _ (hne n hζ hζ')
    · have hc₀ (n) : Real.exp (c n) = 1 := by rw [(hv n).eq_zero hS, Real.exp_zero]
      have hj := congrFun (hjoint fun i => (W i).ends)
      refine (hc'.eventually_norm_lt hV (i := 0) ?_ one_pos (fun n => Fin.cases
        (fun _ => (hc₀ n).ge) (Fin.cases (fun h0 => (h0 rfl).elim) fun i _ => (hc₀ n).ge)) ?_
        (fun a ha => ?_) (fun l hl => ?_) one_le_two hM).mono fun n hn ζ hζ hζ' h2 h3 =>
          hm' _ (Real.exp_pos _) _ (hne n hζ hζ') (hn ζ hζ hζ' (h2 0 rfl) h3)
      · exact Real.tendsto_exp_atTop.comp (hr.congr fun n => by
          rw [(hv n).eq_zero hS, one_mul, zero_add])
      · rw [← hj 0]
        simpa [branchJoint] using h.action_pos.2.1
      · generalize J a = b at *
        rcases b with j | j | j
        · simp [branchSource] at ha
        · exact hfree j j.2
        · simp [branchSource, Fin.ext_iff] at ha
      · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 fun h1 : l = 0 => by simp [h1] at hl
        rw [← hj l.succ]
        simpa [branchJoint] using h.action_pos.2.2 l
  · refine hx n (lt_of_not_ge fun h1 => ?_)
    rcases h1.eq_or_lt with rfl | h1
    · exact hl.elim (lt_irrefl _) fun h => lt_irrefl _ h.2
    · rcases hJ _ _ h1 with h2 | h2 <;> rcases hl with h3 | h3
      exacts [h2.asymm h3, h2.ne' h3.1, h3.ne' h2.1, h2.2.asymm h3.2]

end

end KnotContact

end
