import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingCore
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Rank
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate

/-!
# Chains of adjacent integers

In the nerve of the integers, the chains that meet at most two consecutive integers form a
simplicial subset of dimension one, and its inclusion is inner anodyne: the other strictly
increasing chains pair by inserting or removing the successor of their first term.  A diagram on
the integers is so determined by its objects and the edges between consecutive ones, up to
equivalence.

## Main definitions and results

* `InfinityCat.RightCompleteness.adjacentChains`: the simplicial subset.
* `InfinityCat.RightCompleteness.innerAnodyne_adjacentChains`: its inclusion is inner anodyne.
-/

universe w

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat.RightCompleteness

/-- The integers, in a universe. -/
abbrev Level : Type w := ULift.{w} ℤ

/-- The chains of integers whose terms differ by at most one. -/
def adjacentChains : (nerve Level.{w}).Subcomplex where
  obj n := {x | ((x : ComposableArrows Level n.unop.len).obj (Fin.last _)).down ≤
    ((x : ComposableArrows Level n.unop.len).obj 0).down + 1}
  map {n m} f x hx := by
    have h₀ := ULift.down_le.2 ((x : ComposableArrows Level n.unop.len).monotone
      (Fin.zero_le (f.unop.toOrderHom 0)))
    have h₁ := ULift.down_le.2 ((x : ComposableArrows Level n.unop.len).monotone
      (Fin.le_last (f.unop.toOrderHom (Fin.last _))))
    exact h₁.trans (hx.trans (Int.add_le_add_right h₀ 1))

/-- The successor of the first term of a chain. -/
def secondLevel {d : ℕ} (x : ComposableArrows Level.{w} d) : Level.{w} :=
  ⟨(x.obj 0).down + 1⟩

/-- A strictly increasing chain outside the adjacent ones through the successor of its first
term. -/
structure SpreadCell : Type w where
  /-- One less than the dimension of the paired face. -/
  n : ℕ
  /-- The chain. -/
  chain : ComposableArrows Level.{w} (n + 2)
  /-- The place of the successor, less one. -/
  t : Fin (n + 1)
  strictMono : StrictMono chain.obj
  spread : (chain.obj 0).down + 1 < (chain.obj (Fin.last _)).down
  obj_t : chain.obj t.succ.castSucc = secondLevel chain

namespace SpreadCell

variable (s : SpreadCell.{w})

/-- The face that omits the successor of the first term. -/
def face : ComposableArrows Level.{w} (s.n + 1) :=
  (nerve Level.{w}).δ s.t.succ.castSucc (s.chain : (nerve Level.{w}) _⦋s.n + 2⦌)

theorem face_obj (i : Fin (s.n + 2)) :
    s.face.obj i = s.chain.obj (s.t.succ.castSucc.succAbove i) :=
  rfl

theorem face_obj_zero : s.face.obj 0 = s.chain.obj 0 := by
  rw [face_obj, Fin.succAbove_ne_zero_zero]
  exact fun h ↦ Nat.succ_ne_zero _ (congrArg Fin.val h)

theorem face_obj_last : s.face.obj (Fin.last _) = s.chain.obj (Fin.last _) := by
  rw [face_obj, Fin.succAbove_ne_last_last]
  exact (Fin.castSucc_lt_last _).ne

theorem secondLevel_face : secondLevel s.face = secondLevel s.chain :=
  congrArg (fun a : Level.{w} ↦ (⟨a.down + 1⟩ : Level.{w})) s.face_obj_zero

theorem face_strictMono : StrictMono s.face.obj := fun _ _ h ↦
  s.strictMono (s.t.succ.castSucc.strictMono_succAbove h)

theorem face_ne (i : Fin (s.n + 2)) : s.face.obj i ≠ secondLevel s.face := by
  rw [secondLevel_face, ← s.obj_t, face_obj]
  exact fun h ↦ Fin.succAbove_ne _ _ (s.strictMono.injective h)

theorem face_spread : (s.face.obj 0).down + 1 < (s.face.obj (Fin.last _)).down := by
  rw [face_obj_zero, face_obj_last]
  exact s.spread

/-- Cells with one chain are equal. -/
theorem eq_of_chain {s s' : SpreadCell.{w}}
    (h : (S.mk (s.chain : (nerve Level.{w}) _⦋s.n + 2⦌) : (nerve Level.{w}).S) =
      S.mk (s'.chain : (nerve Level.{w}) _⦋s'.n + 2⦌)) : s = s' := by
  obtain ⟨n, x, t, h₁, h₂, h₃⟩ := s
  obtain ⟨n', x', t', h₁', h₂', h₃'⟩ := s'
  obtain rfl : n = n' := Nat.add_right_cancel (congrArg S.dim h)
  obtain rfl : x = x' := eq_of_heq (congr_arg_heq S.simplex h)
  obtain rfl : t = t' :=
    Fin.succ_injective _ (Fin.castSucc_injective _ (h₁.injective (h₃.trans h₃'.symm)))
  rfl

/-- Cells with one face are equal. -/
theorem eq_of_face {s s' : SpreadCell.{w}}
    (h : (S.mk (s.face : (nerve Level.{w}) _⦋s.n + 1⦌) : (nerve Level.{w}).S) =
      S.mk (s'.face : (nerve Level.{w}) _⦋s'.n + 1⦌)) : s = s' := by
  obtain ⟨n, x, t, h₁, h₂, h₃⟩ := s
  obtain ⟨n', x', t', h₁', h₂', h₃'⟩ := s'
  obtain rfl : n = n' := Nat.add_right_cancel (congrArg S.dim h)
  let s : SpreadCell.{w} := ⟨n, x, t, h₁, h₂, h₃⟩
  let s' : SpreadCell.{w} := ⟨n, x', t', h₁', h₂', h₃'⟩
  have hf : s.face = s'.face := eq_of_heq (congr_arg_heq S.simplex h)
  have hsec : secondLevel x = secondLevel x' :=
    s.secondLevel_face.symm.trans ((congrArg secondLevel hf).trans s'.secondLevel_face)
  have hrange : ∀ (r : SpreadCell.{w}), Set.range r.chain.obj =
      insert (secondLevel r.chain) (Set.range r.face.obj) := fun r ↦ by
    rw [← r.obj_t]
    ext a
    constructor
    · rintro ⟨i, rfl⟩
      rcases Fin.eq_self_or_eq_succAbove r.t.succ.castSucc i with rfl | ⟨j, rfl⟩
      exacts [.inl rfl, .inr ⟨j, rfl⟩]
    · rintro (rfl | ⟨j, rfl⟩)
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
  obtain rfl : x = x' := nerve.ext_of_isThin (n := op ⦋n + 2⦌) ((StrictMono.range_inj h₁ h₁').1
    (by rw [show x = s.chain from rfl, show x' = s'.chain from rfl, hrange, hrange, hf]; exact
      congrArg (insert · _) hsec))
  exact eq_of_chain rfl

/-- No cell is the face of a cell. -/
theorem chain_ne_face (s s' : SpreadCell.{w}) :
    (S.mk (s.chain : (nerve Level.{w}) _⦋s.n + 2⦌) : (nerve Level.{w}).S) ≠
      S.mk (s'.face : (nerve Level.{w}) _⦋s'.n + 1⦌) := by
  intro h
  obtain ⟨n, x, t, h₁, h₂, h₃⟩ := s
  obtain ⟨n', x', t', h₁', h₂', h₃'⟩ := s'
  obtain rfl : n' = n + 1 := (Nat.succ_injective (congrArg S.dim h)).symm
  let s' : SpreadCell.{w} := ⟨n + 1, x', t', h₁', h₂', h₃'⟩
  obtain rfl : x = s'.face := eq_of_heq (congr_arg_heq S.simplex h)
  exact s'.face_ne _ h₃

/-- A strictly increasing chain outside the adjacent ones is a cell or the face of one. -/
theorem exists_cell {d : ℕ} (x : ComposableArrows Level.{w} d) (hx : StrictMono x.obj)
    (hn : (x.obj 0).down + 1 < (x.obj (Fin.last _)).down) :
    ∃ s : SpreadCell.{w}, (S.mk (x : (nerve Level.{w}) _⦋d⦌) : (nerve Level.{w}).S) =
        S.mk (s.chain : (nerve Level.{w}) _⦋s.n + 2⦌) ∨
      (S.mk (x : (nerve Level.{w}) _⦋d⦌) : (nerve Level.{w}).S) =
        S.mk (s.face : (nerve Level.{w}) _⦋s.n + 1⦌) := by
  obtain _ | d := d
  · exact absurd hn (by rw [show (Fin.last 0 : Fin 1) = 0 from rfl]; omega)
  have hpos : ∀ i, i ≠ 0 → (x.obj 0).down + 1 ≤ (x.obj i).down := fun i hi ↦
    ULift.down_lt.2 (hx (Fin.pos_iff_ne_zero.2 hi))
  by_cases hc : x.obj 1 = secondLevel x
  · have h1 : (1 : Fin (d + 2)) ≠ Fin.last _ := fun h ↦ by
      rw [h] at hc
      exact hn.ne' (congrArg ULift.down hc)
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by
      rcases d with _ | d
      · exact absurd rfl h1
      · omega⟩
    exact ⟨⟨n, x, 0, hx, hn, hc⟩, .inl rfl⟩
  · have hlt : ∀ i, i ≠ 0 → secondLevel x < x.obj i := fun i hi ↦ by
      refine lt_of_lt_of_le (lt_of_le_of_ne (ULift.down_le.1 (hpos 1 (by simp))) (Ne.symm hc))
        (x.monotone ?_)
      exact Fin.one_le_of_ne_zero hi
    let f : Fin (d + 3) → Level.{w} := Fin.insertNth 1 (secondLevel x) x.obj
    have hf : StrictMono f := by
      intro a b hab
      rcases Fin.eq_self_or_eq_succAbove 1 a with rfl | ⟨a, rfl⟩ <;>
        rcases Fin.eq_self_or_eq_succAbove 1 b with hb | ⟨b, rfl⟩
      · exact absurd hb hab.ne'
      · simp only [f, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        refine hlt b fun hb ↦ ?_
        subst hb
        rw [Fin.succAbove_ne_zero_zero (by simp)] at hab
        exact Fin.not_lt_zero _ hab
      · subst hb
        simp only [f, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        obtain rfl : a = 0 := by
          by_contra ha
          exact absurd hab (not_lt.2 (Fin.one_le_of_ne_zero (Fin.succAbove_ne_zero (by simp) ha)))
        exact ULift.down_lt.1 (show (x.obj 0).down < (x.obj 0).down + 1 by omega)
      · simp only [f, Fin.insertNth_apply_succAbove]
        exact hx (Fin.succAbove_lt_succAbove_iff.1 hab)
    let y : ComposableArrows Level.{w} (d + 2) := hf.monotone.functor
    have hy : ∀ i, y.obj ((1 : Fin (d + 3)).succAbove i) = x.obj i := fun i ↦
      Fin.insertNth_apply_succAbove (α := fun _ ↦ Level.{w}) 1 (secondLevel x) x.obj i
    have hy0 : y.obj 0 = x.obj 0 := by
      rw [← hy 0, Fin.succAbove_ne_zero_zero (by simp)]
    have hyl : y.obj (Fin.last _) = x.obj (Fin.last _) := by
      rw [← hy (Fin.last _), Fin.succAbove_ne_last_last (by simp [Fin.ext_iff])]
    let s : SpreadCell.{w} :=
      { n := d
        chain := y
        t := 0
        strictMono := hf
        spread := by rwa [hy0, hyl]
        obj_t := by
          refine (Fin.insertNth_apply_same (α := fun _ ↦ Level.{w}) 1 (secondLevel x) x.obj).trans ?_
          exact congrArg (fun a : Level.{w} ↦ (⟨a.down + 1⟩ : Level.{w})) hy0.symm }
    refine ⟨s, .inr (congrArg S.mk (nerve.ext_of_isThin (n := op ⦋d + 1⦌) ?_))⟩
    funext i
    exact ((s.face_obj i).trans (hy i)).symm

/-- The pairing of the chains outside the adjacent ones. -/
noncomputable def pairingCore : adjacentChains.{w}.PairingCore where
  ι := SpreadCell.{w}
  dim s := s.n + 1
  simplex s := s.chain
  index s := s.t.succ.castSucc
  nonDegenerate₁ s := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 s.strictMono
  nonDegenerate₂ s := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 s.face_strictMono
  notMem₁ s := not_le.2 s.spread
  notMem₂ s := not_le.2 s.face_spread
  injective_type₁' h := eq_of_chain h
  injective_type₂' h := eq_of_face h
  type₁_ne_type₂' s t := chain_ne_face s t
  surjective' z := by
    obtain ⟨d, x, hnd, hx, rfl⟩ := z.mk_surjective
    exact exists_cell x ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).1 hnd)
      (not_le.1 hx)

instance : pairingCore.{w}.IsInner where
  ne_zero _ h := Nat.succ_ne_zero _ (congrArg Fin.val h)
  ne_last _ := (Fin.castSucc_lt_last _).ne

/-- Along the ancestrality relation the cells of one dimension get shorter from below. -/
noncomputable def weakRankFunction : pairingCore.{w}.WeakRankFunction ℕ where
  rank := fun (c : SpreadCell.{w}) ↦
    ((c.chain.obj (Fin.last _)).down - (c.chain.obj 0).down).toNat
  lt := fun {c c'} hss hdim => by
    obtain ⟨n, x, t, h₁, h₂, h₃⟩ := c
    obtain ⟨n', x', t', h₁', h₂', h₃'⟩ := c'
    obtain rfl : n = n' := Nat.succ_injective hdim
    let s : SpreadCell.{w} := ⟨n, x, t, h₁, h₂, h₃⟩
    obtain ⟨f, hf, hfe⟩ := SSet.N.le_iff_exists_mono.1 hss.2.le
    let f' : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ := f
    have : Mono f' := hf
    obtain ⟨j, hj⟩ := SimplexCategory.eq_δ_of_mono f'
    change (nerve Level.{w}).map f'.op (x' : (nerve Level.{w}) _⦋n + 2⦌) = s.face at hfe
    rw [hj] at hfe
    have hobj : ∀ i, x'.obj (j.succAbove i) = s.face.obj i := fun i ↦
      congrArg (fun y : ComposableArrows Level.{w} (n + 1) ↦ y.obj i) hfe
    have hjt : j ≠ t'.succ.castSucc := by
      rintro rfl
      exact hss.1 (eq_of_face (congrArg S.mk hfe.symm))
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjt.symm
    -- the face of `s` omits the successor of its first term, so it omits the first term of `s'`
    have hj0 : j = 0 := by
      by_contra h0
      refine s.face_ne i ?_
      rw [secondLevel, ← hobj, ← hobj, hi, Fin.succAbove_ne_zero_zero h0]
      exact h₃'
    subst hj0
    have h0 := hobj 0
    have hl := hobj (Fin.last _)
    rw [Fin.succAbove_ne_last_last (by simp [Fin.ext_iff]), s.face_obj_last] at hl
    rw [s.face_obj_zero] at h0
    have hlt : (x'.obj 0).down < (x.obj 0).down := by
      rw [show x.obj 0 = x'.obj (Fin.succ 0) from h0.symm.trans rfl]
      exact ULift.down_lt.2 (h₁' (Fin.succ_pos _))
    change ((x.obj (Fin.last (n + 2))).down - (x.obj 0).down).toNat <
      ((x'.obj (Fin.last (n + 2))).down - (x'.obj 0).down).toNat
    have hl' : (x'.obj (Fin.last (n + 2))).down = (x.obj (Fin.last (n + 2))).down :=
      congrArg ULift.down hl
    rw [hl']
    exact (Int.toNat_lt_toNat (sub_pos.2 (hlt.trans (by omega)))).2 (sub_lt_sub_left hlt _)

end SpreadCell

/-- The inclusion of the chains of adjacent integers is inner anodyne. -/
theorem innerAnodyne_adjacentChains : innerAnodyneExtensions adjacentChains.{w}.ι := by
  have := SpreadCell.weakRankFunction.{w}.isRegular
  exact SpreadCell.pairingCore.pairing.innerAnodyneExtensions

end InfinityCat.RightCompleteness
