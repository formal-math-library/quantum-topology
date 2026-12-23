/-
Free circles in words in Morse position.
-/
import Canon.Lemmas.Khovanov.CableBound.WordMoves

/-!
# Free circles

An arc that follows itself and enters no crossing is a circle in every state.  Deleting it bounds
the rank by two copies of the smaller one, two steps up and two down.  In a word such a circle
is a maximum followed at the same place by a minimum.

## Main results

* `KhovanovB.PermCube.rank_le_withoutPt`: deleting a free arc.
* `KhovanovB.PlatWord.exists_free_circle`: deleting a circle from a word.
-/

namespace KhovanovB

open Function Equiv CubeCommutes ReidemeisterII CubeFace

namespace PermCube

variable {n : ℕ} (C : PermCube n) {w : C.Pt} (hw : ∀ d, C.mark d ≠ w) (hfix : C.flow w = w)

include hfix in
theorem flow_ne_iff (x : C.Pt) : C.flow x ≠ w ↔ x ≠ w := by
  conv_lhs => rw [← hfix]
  exact C.flow.injective.ne_iff

/-- The cube without a free arc. -/
noncomputable abbrev withoutPt : PermCube n where
  Pt := {x : C.Pt // x ≠ w}
  decidableEqPt := Classical.decEq _
  flow := C.flow.subtypePerm (C.flow_ne_iff hfix)
  mark d := ⟨C.mark d, hw d⟩
  mark_injective _ _ h := C.mark_injective (congrArg Subtype.val h)

theorem val_step_withoutPt (s : Fin n → Bool) (x : {x : C.Pt // x ≠ w}) :
    ((C.withoutPt hw hfix).step s x).1 = C.step s x.1 := by
  by_cases hx : ∃ d, C.mark d = x.1
  · obtain ⟨⟨c, b⟩, hd⟩ := hx
    obtain rfl : x = ⟨C.mark (c, b), hw _⟩ := Subtype.ext hd.symm
    exact (congrArg Subtype.val ((C.withoutPt hw hfix).step_mark s c b)).trans
      (C.step_mark s c b).symm
  · rw [C.step_of_forall_ne s fun d hd => hx ⟨d, hd⟩]
    exact congrArg Subtype.val ((C.withoutPt hw hfix).step_of_forall_ne s (x := x)
      fun d hd => hx ⟨d, congrArg Subtype.val hd⟩)

theorem isFace_withoutPt :
    IsFace (C.withoutPt hw hfix).circ (C.withoutPt hw hfix).fst (C.withoutPt hw hfix).snd C.circ
      C.fst C.snd id id Subtype.val {w} where
  surj := (C.withoutPt hw hfix).circ_surjective
  surj' := C.circ_surjective
  inj := injective_id
  ext_apply _ _ := rfl
  ext_update _ _ _ := rfl
  ext_off _ _ c h := absurd rfl (h c)
  iff s x y := by
    have key : ∀ i : ℕ, (((C.withoutPt hw hfix).step s ^ i) x).1 = (C.step s ^ i) x.1 := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply,
          C.val_step_withoutPt hw hfix, ih]
    refine C.circ_eq_iff.trans (Iff.trans ?_ (C.withoutPt hw hfix).circ_eq_iff.symm)
    constructor
    · intro h
      obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
      exact ⟨(i : ℤ), Subtype.ext (by rw [zpow_natCast, key]; exact hi)⟩
    · intro h
      obtain ⟨i, hi⟩ := h.exists_nat_pow_eq
      exact ⟨(i : ℤ), by
        show (C.step s ^ (i : ℤ)) x.1 = y.1
        rw [zpow_natCast, ← key, hi]⟩
  cover s x hx := ⟨⟨x, hx⟩, rfl⟩
  spect s u hu y := by
    rw [Set.mem_singleton_iff.1 hu, Set.mem_singleton_iff, C.circ_eq_iff]
    refine ⟨fun h => ?_, fun h => h ▸ Perm.SameCycle.refl _ _⟩
    obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Perm.mul_apply, ih]
      exact (C.step_of_forall_ne s hw).trans hfix
  notMem x := x.2
  marked _ _ := Or.inl ⟨rfl, rfl⟩

include hw hfix in
/-- **Deleting a free arc** leaves two copies of the rank. -/
theorem rank_le_withoutPt (i k : ℤ) :
    C.rank i k ≤ (C.withoutPt hw hfix).rank i (k - 2) + (C.withoutPt hw hfix).rank i (k + 2) := by
  classical
  set D := C.withoutPt hw hfix
  have hF := C.isFace_withoutPt hw hfix
  choose f hf using fun (ℓ : Bool) (x : D.Gen) => exists_lift hF x ℓ
  let g : D.Gen ⊕ D.Gen → C.Gen := Sum.elim (f false) (f true)
  have hbij : Bijective g := by
    refine ⟨?_, fun x' => ?_⟩
    · rintro (x | x) (y | y) hxy <;> simp only [g, Sum.elim_inl, Sum.elim_inr] at hxy
      · exact congrArg _ (Lift.unique_left hF (hf false x) (hxy ▸ hf false y))
      · exact Bool.noConfusion
          (Lift.label_eq (Set.singleton_nonempty w) (hf false x) (hxy ▸ hf true y))
      · exact Bool.noConfusion
          (Lift.label_eq (Set.singleton_nonempty w) (hf true x) (hxy ▸ hf false y))
      · exact congrArg _ (Lift.unique_left hF (hf true x) (hxy ▸ hf true y))
    · obtain ⟨x, ℓ, -, hx⟩ := exists_lift_of_state hF x' x'.1 rfl
      cases ℓ
      · exact ⟨Sum.inl x, Lift.unique_right hF (hf false x) hx⟩
      · exact ⟨Sum.inr x, Lift.unique_right hF (hf true x) hx⟩
  have hblock : ∀ ℓ x y, C.mat (f ℓ x) (f ℓ y) = D.mat x y := fun ℓ x y =>
    inc_lift hF D.isCubeIncidence C.isCubeIncidence mul₂_comm comul₂_comm (fun _ _ _ => rfl)
      (fun _ _ h => D.mergeOrSplit h) (fun _ _ h => C.mergeOrSplit h) (hf ℓ x) (hf ℓ y)
  have hdeg : ∀ ℓ x, C.deg (f ℓ x) = ((D.deg x).1, (D.deg x).2 + 2 * weight ℓ) := fun ℓ x => by
    have h2 := (sum_lift hF (hf ℓ x)).2 (Set.singleton_nonempty w)
    have h1 : height (f ℓ x).1 = height x.1 := by rw [(hf ℓ x).1]; rfl
    refine Prod.ext ?_ ?_
    · simp only [deg, h1]
    · simp only [deg, h1, h2]
      ring
  refine (MatrixRank.rank_le_add C.mat C.mat_mul_self C.deg C.raises (Equiv.ofBijective g hbij)
    D.mat D.mat (fun x y => (hblock false x y).symm) (fun x y => (hblock true x y).symm)
    (fun x y => inc_lift_of_ne hF C.isCubeIncidence (by decide) (Set.mem_singleton w) (hf true x)
      (hf false y)) i k).trans (add_le_add (le_of_eq ?_) (le_of_eq ?_))
  · show MatrixRank.rank D.mat (fun x => C.deg (f false x)) i k = _
    rw [MatrixRank.rank_eq_of_equiv D.mat (fun x => C.deg (f false x)) D.mat D.deg (Equiv.refl _)
      (fun _ _ => rfl) 0 2 (fun x => by simp [hdeg, weight])]
    simp [rank]
  · show MatrixRank.rank D.mat (fun x => C.deg (f true x)) i k = _
    rw [MatrixRank.rank_eq_of_equiv D.mat (fun x => C.deg (f true x)) D.mat D.deg (Equiv.refl _)
      (fun _ _ => rfl) 0 (-2) (fun x => by simp [hdeg, weight])]
    simp [rank]

end PermCube

namespace PlatWord

open PermCube

variable {α : Type*}

/-- A word that starts on no strands and names nothing is empty. -/
theorem Reads.eq_nil_of_nil : ∀ {o : Bool} {w : List Piece} {C : Multiset (Quad α)} {m : List α},
    Reads o w [] [] C m → w = []
  | _, [], _, _, _ => rfl
  | o, p :: w, C, m, ⟨N₁, C₁, k, N₂, C₂, hp, _, hN, _⟩ => by
    obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 hN.symm
    exfalso
    cases p with
    | cross i v =>
      rcases i with _ | i
      · obtain ⟨a, b, c, d, B, h, -⟩ := step_cross_zero.1 hp; simp at h
      · simp [Step] at hp
    | peak i =>
      rcases i with _ | i
      · obtain ⟨x, h, -⟩ := step_peak_zero.1 hp; simp at h
      · simp [Step] at hp
    | valley i =>
      rcases i with _ | i
      · obtain ⟨x, -, -, h⟩ := step_valley_zero.1 hp; simp at h
      · simp [Step] at hp

theorem reads_circle {o : Bool} {l N : List α} {C : Multiset (Quad α)} {m : List α} :
    Reads o [.peak 0, .valley 0] l N C m ↔ ∃ x, N = [x] ∧ C = 0 ∧ m = l := by
  simp only [Reads, step_peak_zero, step_valley_zero]
  constructor
  · rintro ⟨_, _, _, _, _, ⟨x, rfl, rfl, rfl⟩, ⟨_, _, _, _, _, ⟨y, rfl, rfl, h⟩,
      ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    simp only [List.cons.injEq] at h
    exact ⟨x, rfl, by simp, h.2.2.symm⟩
  · rintro ⟨x, rfl, rfl, rfl⟩
    exact ⟨[x], _, _, [], 0, ⟨x, rfl, rfl, rfl⟩, ⟨[], 0, _, [], 0, ⟨x, rfl, rfl, rfl⟩,
      ⟨rfl, rfl, rfl⟩, rfl, by simp⟩, rfl, by simp⟩

/-- **A circle leaves a word.** -/
theorem exists_free_circle {i : ℕ} {w₁ w₂ : List Piece} {n : ℕ} {C : PermCube n}
    (hC : C.Draws (w₁ ++ [.peak i, .valley i] ++ w₂)) :
    ∃ D : PermCube n, D.Draws (w₁ ++ w₂) ∧
      ∀ i' k', C.rank i' k' ≤ D.rank i' (k' - 2) + D.rank i' (k' + 2) := by
  classical
  obtain ⟨N, hN, hmem, huniv⟩ := hC.exists_reading
  obtain ⟨N₁₀, C₁₀, k, N₂, C₂, h10, h2, rfl, hcode⟩ := reads_append.1 hN
  obtain ⟨N₁, C₁, l, N₀, C₀, h1, h0, rfl, rfl⟩ := reads_append.1 h10
  rw [show [Piece.peak i, Piece.valley i] =
    [Piece.peak 0, Piece.valley 0].map (Piece.shift i) from rfl] at h0
  obtain ⟨A, l', k', hA, rfl, rfl, hloc⟩ := h0.exists_local
  obtain ⟨w, rfl, rfl, rfl⟩ := reads_circle.1 hloc
  -- renaming the circle alone shows that it is nowhere else
  have hr : Reads false [Piece.peak i, Piece.valley i] ((A ++ k').map some)
      [(none : Option C.Pt)] 0 ((A ++ k').map some) := by
    rw [List.map_append]
    exact reads_of_local (p := [.peak 0, .valley 0]) (by simpa using hA)
      (reads_circle.2 ⟨none, rfl, rfl, rfl⟩)
  have hfull := reads_append.2 ⟨_, _, _, _, _, reads_append.2
    ⟨_, _, _, _, _, h1.map some, hr, rfl, rfl⟩, h2.map some, rfl, rfl⟩
  obtain ⟨f, hf⟩ := huniv (Option C.Pt) _ _ hfull
  have hcodef : C.code.map (Quad.map f) = C.code.map (Quad.map some) := by
    have h := hN.map f
    rw [hf] at h
    rw [(h.unique hfull).1, hcode]
    simp
  rw [List.map_append, List.map_append] at hf
  obtain ⟨hf', hf2⟩ := List.append_inj hf (by simp)
  obtain ⟨hf1, hf0⟩ := List.append_inj hf' (by simp)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hf0
  have hne : ∀ x, x ∈ N₁ ∨ x ∈ N₂ → x ≠ w := by
    rintro x hx rfl
    rcases hx with hx | hx
    · have h := List.mem_map_of_mem (f := f) hx
      rw [hf1, hf0] at h
      simp at h
    · have h := List.mem_map_of_mem (f := f) hx
      rw [hf2, hf0] at h
      simp at h
  have hw : ∀ d, C.mark d ≠ w := by
    rintro ⟨c, b⟩ hd
    have h : Quad.map f (C.quad c) ∈ C.code.map (Quad.map some) :=
      hcodef ▸ Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (Finset.mem_univ c))
    obtain ⟨q, -, hq⟩ := Multiset.mem_map.1 h
    induction q using Sym2.ind with
    | h e e' =>
      rw [quad, Quad.map_mk, Quad.map_mk] at hq
      rcases Sym2.eq_iff.1 hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        cases b <;> simp_all [Prod.map, fst, snd]
  have hfix : C.flow w = w := hC.fixed w hw
  refine ⟨C.withoutPt hw hfix, ?_, C.rank_le_withoutPt hw hfix⟩
  rcases isEmpty_or_nonempty {x : C.Pt // x ≠ w} with hE | ⟨⟨x₀⟩⟩
  · have hnil : ∀ L : List C.Pt, (∀ x ∈ L, x ≠ w) → L = [] := fun L hL =>
      List.eq_nil_iff_forall_not_mem.2 fun x hx => hE.false ⟨x, hL x hx⟩
    have e1 : N₁ = [] := hnil _ fun x hx => hne x (Or.inl hx)
    have e2 : N₂ = [] := hnil _ fun x hx => hne x (Or.inr hx)
    subst e1 e2
    obtain rfl : w₁ = [] := h1.eq_nil_of_nil
    obtain ⟨-, rfl, hAk⟩ := h1
    rw [← hAk] at h2
    obtain rfl : w₂ = [] := h2.eq_nil_of_nil
    obtain ⟨-, rfl, -⟩ := h2
    refine ⟨fun x _ => Subsingleton.elim _ _, [], ⟨rfl, ?_, rfl⟩, fun x => (hE.false x).elim,
      fun β N' C' h => ⟨fun x => (hE.false x).elim, ?_⟩⟩
    · refine Multiset.eq_zero_of_forall_notMem fun q hq => ?_
      obtain ⟨c, -, -⟩ := Multiset.mem_map.1 hq
      exact hE.false ((C.withoutPt hw hfix).fst c)
    · obtain ⟨rfl, -, -⟩ := h
      rfl
  · let r : C.Pt → {x : C.Pt // x ≠ w} := fun x => if hx : x = w then x₀ else ⟨x, hx⟩
    have hr' : ∀ x, x ≠ w → (r x).1 = x := fun x hx => by simp [r, hx]
    have hD : (C.withoutPt hw hfix).code = C.code.map (Quad.map r) := by
      rw [PermCube.code, PermCube.code, Multiset.map_map]
      refine Multiset.map_congr rfl fun c _ => ?_
      have key : ∀ x, x ≠ w → C.flow x ≠ w := fun x hx => (C.flow_ne_iff hfix x).2 hx
      refine congrArg₂ (fun e e' => s(e, e')) (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;>
        refine Subtype.ext (Eq.symm ?_)
      exacts [hr' _ (hw _), hr' _ (key _ (hw _)), hr' _ (hw _), hr' _ (key _ (hw _))]
    refine ⟨fun x hx => Subtype.ext (hC.fixed x.1 fun d hd => hx d (Subtype.ext hd)),
      N₁.map r ++ N₂.map r, reads_append.2 ⟨_, _, _, _, _, h1.map r, h2.map r, rfl, ?_⟩,
      fun x => ?_, fun β M C' hM => ?_⟩
    · rw [hD, hcode]
      simp
    · have hx : r x.1 = x := Subtype.ext (hr' _ x.2)
      rcases List.mem_append.1 (hmem x.1) with h | h
      · rcases List.mem_append.1 h with h | h
        · exact List.mem_append_left _ (hx ▸ List.mem_map_of_mem h)
        · exact absurd (List.mem_singleton.1 h) x.2
      · exact List.mem_append_right _ (hx ▸ List.mem_map_of_mem h)
    · obtain ⟨M₁, D₁, L, M₂, D₂, g1, g2, rfl, -⟩ := reads_append.1 hM
      obtain ⟨el1, el⟩ := h1.lengths g1 rfl
      obtain ⟨A', T, hA', rfl⟩ : ∃ A' T, A'.length = i ∧ L = A' ++ T :=
        ⟨L.take i, L.drop i, by simp [← el, hA], (List.take_append_drop i L).symm⟩
      have hr2 : Reads false [Piece.peak i, Piece.valley i] ((A' ++ T).map some)
          [(none : Option β)] 0 ((A' ++ T).map some) := by
        rw [List.map_append]
        exact reads_of_local (p := [.peak 0, .valley 0]) (by simpa using hA')
          (reads_circle.2 ⟨none, rfl, rfl, rfl⟩)
      obtain ⟨φ, hφ⟩ := huniv (Option β) _ _ (reads_append.2 ⟨_, _, _, _, _, reads_append.2
        ⟨_, _, _, _, _, g1.map some, hr2, rfl, rfl⟩, g2.map some, rfl, rfl⟩)
      rw [List.map_append, List.map_append] at hφ
      obtain ⟨hφ', hφ2⟩ := List.append_inj hφ (by simp [el1])
      obtain ⟨hφ1, -⟩ := List.append_inj hφ' (by simp [el1])
      have hs : ∀ x : {x : C.Pt // x ≠ w}, ∃ y, φ x.1 = some y := fun x => by
        rcases List.mem_append.1 (hmem x.1) with h | h
        · rcases List.mem_append.1 h with h | h
          · have h' := List.mem_map_of_mem (f := φ) h
            rw [hφ1] at h'
            obtain ⟨y, -, hy⟩ := List.mem_map.1 h'
            exact ⟨y, hy.symm⟩
          · exact absurd (List.mem_singleton.1 h) x.2
        · have h' := List.mem_map_of_mem (f := φ) h
          rw [hφ2] at h'
          obtain ⟨y, -, hy⟩ := List.mem_map.1 h'
          exact ⟨y, hy.symm⟩
      choose φ' hφ'' using hs
      refine ⟨φ', (List.map_injective_iff.2 (Option.some_injective β)) ?_⟩
      rw [List.map_append, List.map_append, List.map_append, List.map_map, List.map_map,
        List.map_map, List.map_map, ← hφ1, ← hφ2]
      congr 1 <;> refine List.map_congr_left fun x hx => ?_
      · simp [← hφ'' (r x), hr' x (hne x (Or.inl hx))]
      · simp [← hφ'' (r x), hr' x (hne x (Or.inr hx))]

end PlatWord

end KhovanovB
