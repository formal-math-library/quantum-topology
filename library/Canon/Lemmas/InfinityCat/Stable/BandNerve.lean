import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Rank
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PairingCore
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import Mathlib.Order.Lattice.Nat

/-!
# The nerve of the band around the diagonal of `ℕ × ℕ`

The band consists of the pairs of natural numbers that differ by at most one. It is a chain of
commutative squares `[n, n + 1]²`, consecutive ones meeting in a point of the diagonal, and every
point of the diagonal is comparable with every element of the band. The simplices lying in one of
the squares form a simplicial subset of the nerve, whose inclusion is inner anodyne: a chain
outside is paired by inserting or deleting the first point of the diagonal above its start.

## Main definitions and results

* `InfinityCat.Band`: the band, as a partially ordered type.
* `InfinityCat.Band.squares`: the chains lying in one square.
* `InfinityCat.Band.innerAnodyne_squares`: their inclusion is inner anodyne.
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

/-- The pairs of natural numbers at distance at most one from the diagonal, ordered
componentwise. -/
abbrev Band : Type u := ULift.{u} {p : ℕ × ℕ // p.1 ≤ p.2 + 1 ∧ p.2 ≤ p.1 + 1}

namespace Band

/-- The point `(k, k)` of the diagonal. -/
def diag (k : ℕ) : Band.{u} := ⟨⟨(k, k), Nat.le_succ k, Nat.le_succ k⟩⟩

/-- The index of the last point of the diagonal below an element of the band. -/
def low (p : Band.{u}) : ℕ := min p.down.1.1 p.down.1.2

theorem le_iff (p q : Band.{u}) :
    p ≤ q ↔ p.down.1.1 ≤ q.down.1.1 ∧ p.down.1.2 ≤ q.down.1.2 :=
  Iff.rfl

theorem low_mono : Monotone (low : Band.{u} → ℕ) :=
  fun _ _ h ↦ min_le_min h.1 h.2

theorem le_diag_or_diag_le (p : Band.{u}) (k : ℕ) : p ≤ diag k ∨ diag k ≤ p := by
  obtain ⟨⟨⟨a, b⟩, h⟩⟩ := p
  simp only [le_iff, diag]
  omega

theorem diag_low_le (p : Band.{u}) : diag (low p) ≤ p :=
  ⟨min_le_left _ _, min_le_right _ _⟩

theorem le_diag_low_succ (p : Band.{u}) : p ≤ diag (low p + 1) := by
  obtain ⟨⟨⟨a, b⟩, h⟩⟩ := p
  simp only [le_iff, diag, low]
  omega

theorem low_diag (k : ℕ) : low (diag.{u} k) = k := min_self k

theorem ne_diag_low_succ (p : Band.{u}) : p ≠ diag (low p + 1) := fun h ↦ by
  have := (congrArg low h).trans (low_diag _)
  omega

/-- The chains lying in one of the squares: those whose last element is at most the first point
of the diagonal above the first. -/
def squares : (nerve Band.{u}).Subcomplex where
  obj n := {x | (x : ComposableArrows Band n.unop.len).obj (Fin.last _) ≤
    diag (low ((x : ComposableArrows Band n.unop.len).obj 0) + 1)}
  map {n m} f x hx :=
    ((x : ComposableArrows Band n.unop.len).monotone (Fin.le_last _)).trans <| hx.trans <| by
      have := low_mono ((x : ComposableArrows Band n.unop.len).monotone
        (Fin.zero_le (f.unop.toOrderHom 0)))
      exact ⟨Nat.succ_le_succ this, Nat.succ_le_succ this⟩

/-- A chain lies in `squares` exactly when it lies in some square. -/
theorem mem_squares_iff {d : ℕ} (x : ComposableArrows Band.{u} d) :
    (x : (nerve Band.{u}) _⦋d⦌) ∈ squares.obj (op ⦋d⦌) ↔
      ∃ n, diag n ≤ x.obj 0 ∧ x.obj (Fin.last d) ≤ diag (n + 1) := by
  refine ⟨fun h ↦ ⟨low (x.obj 0), diag_low_le _, h⟩, fun ⟨n, h₀, h₁⟩ ↦ h₁.trans ?_⟩
  have := (low_diag.{u} n).symm.le.trans (low_mono h₀)
  exact ⟨Nat.succ_le_succ this, Nat.succ_le_succ this⟩

/-- A nondegenerate chain outside `squares` through the first point of the diagonal above its
start, at an inner position. -/
structure Cell : Type u where
  /-- One less than the dimension of the paired face. -/
  n : ℕ
  /-- The chain. -/
  chain : ComposableArrows Band.{u} (n + 2)
  /-- The position of the point of the diagonal, less one. -/
  t : Fin (n + 1)
  strictMono : StrictMono chain.obj
  notMem : ¬ chain.obj (Fin.last _) ≤ diag (low (chain.obj 0) + 1)
  obj_t : chain.obj t.succ.castSucc = diag (low (chain.obj 0) + 1)

namespace Cell

variable (s : Cell.{u})

/-- The face of a cell opposite to the point of the diagonal. -/
def face : ComposableArrows Band.{u} (s.n + 1) :=
  (nerve Band.{u}).δ s.t.succ.castSucc (s.chain : (nerve Band.{u}) _⦋s.n + 2⦌)

theorem face_obj (i : Fin (s.n + 2)) : s.face.obj i = s.chain.obj (s.t.succ.castSucc.succAbove i) :=
  rfl

theorem face_obj_zero : s.face.obj 0 = s.chain.obj 0 := by
  rw [face_obj, Fin.succAbove_ne_zero_zero]
  exact fun h ↦ Nat.succ_ne_zero _ (congrArg Fin.val h)

theorem face_obj_last : s.face.obj (Fin.last _) = s.chain.obj (Fin.last _) := by
  rw [face_obj, Fin.succAbove_ne_last_last]
  exact (Fin.castSucc_lt_last _).ne

theorem face_strictMono : StrictMono s.face.obj := fun _ _ h ↦
  s.strictMono (s.t.succ.castSucc.strictMono_succAbove h)

theorem face_ne (i : Fin (s.n + 2)) : s.face.obj i ≠ diag (low (s.face.obj 0) + 1) := by
  rw [face_obj_zero, ← s.obj_t, face_obj]
  exact fun h ↦ Fin.succAbove_ne _ _ (s.strictMono.injective h)

theorem face_notMem : ¬ s.face.obj (Fin.last _) ≤ diag (low (s.face.obj 0) + 1) := by
  rw [face_obj_zero, face_obj_last]
  exact s.notMem

end Cell

/-- Cells with the same chain are equal. -/
theorem Cell.eq_of_chain {s s' : Cell.{u}}
    (h : (S.mk (s.chain : (nerve Band.{u}) _⦋s.n + 2⦌) : (nerve Band.{u}).S) =
      S.mk (s'.chain : (nerve Band.{u}) _⦋s'.n + 2⦌)) : s = s' := by
  obtain ⟨n, x, t, h₁, h₂, h₃⟩ := s
  obtain ⟨n', x', t', h₁', h₂', h₃'⟩ := s'
  obtain rfl : n = n' := Nat.add_right_cancel (congrArg S.dim h)
  obtain rfl : x = x' := eq_of_heq (congr_arg_heq S.simplex h)
  obtain rfl : t = t' :=
    Fin.succ_injective _ (Fin.castSucc_injective _ (h₁.injective (h₃.trans h₃'.symm)))
  rfl

/-- Cells with the same paired face are equal. -/
theorem Cell.eq_of_face {s s' : Cell.{u}}
    (h : (S.mk (s.face : (nerve Band.{u}) _⦋s.n + 1⦌) : (nerve Band.{u}).S) =
      S.mk (s'.face : (nerve Band.{u}) _⦋s'.n + 1⦌)) : s = s' := by
  obtain ⟨n, x, t, h₁, h₂, h₃⟩ := s
  obtain ⟨n', x', t', h₁', h₂', h₃'⟩ := s'
  obtain rfl : n = n' := Nat.add_right_cancel (congrArg S.dim h)
  let s : Cell.{u} := ⟨n, x, t, h₁, h₂, h₃⟩
  let s' : Cell.{u} := ⟨n, x', t', h₁', h₂', h₃'⟩
  have hf : s.face = s'.face := eq_of_heq (congr_arg_heq S.simplex h)
  have h0 : x.obj 0 = x'.obj 0 :=
    (s.face_obj_zero.symm.trans (congrArg (fun y ↦ y.obj 0) hf)).trans s'.face_obj_zero
  have hobj : ∀ (a b : Cell.{u}) (hn : a.n = b.n)
      (_ : ∀ i, a.face.obj i = b.face.obj (i.cast (by rw [hn])))
      (_ : a.chain.obj 0 = b.chain.obj 0), Set.range a.chain.obj ⊆ Set.range b.chain.obj := by
    rintro a b hn hab h0 _ ⟨i, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove a.t.succ.castSucc i with rfl | ⟨j, rfl⟩
    · exact ⟨_, b.obj_t.trans ((congrArg (fun p ↦ diag (low p + 1)) h0.symm).trans a.obj_t.symm)⟩
    · exact ⟨_, (hab j).symm⟩
  obtain rfl : x = x' := by
    have hr : Set.range x.obj = Set.range x'.obj :=
      Set.Subset.antisymm (hobj s s' rfl (fun i ↦ congrArg (fun y ↦ y.obj i) hf) h0)
        (hobj s' s rfl (fun i ↦ congrArg (fun y ↦ y.obj i) hf.symm) h0.symm)
    exact nerve.ext_of_isThin (n := op ⦋n + 2⦌) ((StrictMono.range_inj h₁ h₁').1 hr)
  exact Cell.eq_of_chain rfl

/-- No cell is the paired face of a cell. -/
theorem Cell.ne_face (s s' : Cell.{u}) :
    (S.mk (s.chain : (nerve Band.{u}) _⦋s.n + 2⦌) : (nerve Band.{u}).S) ≠
      S.mk (s'.face : (nerve Band.{u}) _⦋s'.n + 1⦌) := by
  intro h
  obtain ⟨n, x, t, h₁, h₂, h₃⟩ := s
  obtain ⟨n', x', t', h₁', h₂', h₃'⟩ := s'
  obtain rfl : n' = n + 1 := (Nat.succ_injective (congrArg S.dim h)).symm
  let s' : Cell.{u} := ⟨n + 1, x', t', h₁', h₂', h₃'⟩
  obtain rfl : x = s'.face := eq_of_heq (congr_arg_heq S.simplex h)
  exact s'.face_ne _ h₃

/-- A nondegenerate chain outside `squares` is a cell or the paired face of one. -/
theorem exists_cell {d : ℕ} (x : ComposableArrows Band.{u} d) (hx : StrictMono x.obj)
    (hn : ¬ x.obj (Fin.last _) ≤ diag (low (x.obj 0) + 1)) :
    ∃ s : Cell.{u}, (S.mk (x : (nerve Band.{u}) _⦋d⦌) : (nerve Band.{u}).S) =
        S.mk (s.chain : (nerve Band.{u}) _⦋s.n + 2⦌) ∨
      (S.mk (x : (nerve Band.{u}) _⦋d⦌) : (nerve Band.{u}).S) =
        S.mk (s.face : (nerve Band.{u}) _⦋s.n + 1⦌) := by
  obtain _ | d := d
  · exact absurd (le_diag_low_succ (x.obj 0)) hn
  let c : Band.{u} := diag (low (x.obj 0) + 1)
  by_cases hc : ∃ i, x.obj i = c
  · obtain ⟨i, hi⟩ := hc
    have h0 : i ≠ 0 := by
      rintro rfl
      exact ne_diag_low_succ _ hi
    have hl : i ≠ Fin.last _ := by
      rintro rfl
      exact hn hi.le
    have hd : 1 ≤ d := by
      have h1 : (i : ℕ) ≠ 0 := fun h ↦ h0 (Fin.ext h)
      have h2 : (i : ℕ) ≠ d + 1 := fun h ↦ hl (Fin.ext h)
      have := i.isLt
      omega
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hl
    obtain ⟨t, rfl⟩ := Fin.exists_succ_eq.2 fun h : j = 0 ↦ h0 (h ▸ rfl)
    exact ⟨⟨n, x, t, hx, hn, hi⟩, Or.inl rfl⟩
  · push Not at hc
    have hcl : c < x.obj (Fin.last _) :=
      lt_of_le_not_ge ((le_diag_or_diag_le _ _).resolve_left hn) hn
    classical
    have hex : ∃ i, c < x.obj i := ⟨_, hcl⟩
    let j : Fin (d + 2) := Finset.min' {i | c < x.obj i} ⟨Fin.last _, by simpa using hcl⟩
    have hj : c < x.obj j := by
      simpa [j] using Finset.min'_mem ({i | c < x.obj i} : Finset (Fin (d + 2))) _
    have hjmin : ∀ i, c < x.obj i → j ≤ i := fun i hi ↦
      Finset.min'_le _ i (by simpa using hi)
    have hlt : ∀ i, i < j → x.obj i < c := fun i hi ↦ by
      rcases le_diag_or_diag_le (x.obj i) (low (x.obj 0) + 1) with h | h
      · exact h.lt_of_ne (hc i)
      · exact absurd (hjmin i (h.lt_of_ne (hc i).symm)) hi.not_ge
    have hj0 : j ≠ 0 := by
      intro h
      rw [h] at hj
      exact hj.not_ge (le_diag_low_succ _)
    obtain ⟨t, ht⟩ := Fin.exists_succ_eq.2 hj0
    let f : Fin (d + 3) → Band.{u} := j.castSucc.insertNth c x.obj
    have hf : StrictMono f := by
      intro a b hab
      rcases Fin.eq_self_or_eq_succAbove j.castSucc a with rfl | ⟨a, rfl⟩ <;>
        rcases Fin.eq_self_or_eq_succAbove j.castSucc b with hb | ⟨b, rfl⟩
      · exact absurd hb hab.ne'
      · simp only [f, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        exact hj.trans_le (x.monotone
          (Fin.castSucc_le_castSucc_iff.1 ((Fin.lt_succAbove_iff_le_castSucc _ _).1 hab)))
      · subst hb
        simp only [f, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        exact hlt a (Fin.castSucc_lt_castSucc_iff.1
          ((Fin.succAbove_lt_iff_castSucc_lt _ _).1 hab))
      · simp only [f, Fin.insertNth_apply_succAbove]
        exact hx (Fin.succAbove_lt_succAbove_iff.1 hab)
    let y : ComposableArrows Band.{u} (d + 2) := hf.monotone.functor
    have hy : ∀ i, y.obj (j.castSucc.succAbove i) = x.obj i := fun i ↦
      Fin.insertNth_apply_succAbove (α := fun _ ↦ Band.{u}) j.castSucc c x.obj i
    have hy0 : y.obj 0 = x.obj 0 := by
      rw [← hy 0, Fin.succAbove_ne_zero_zero]
      exact fun h ↦ hj0 (Fin.ext (congrArg Fin.val h :))
    have hyl : y.obj (Fin.last _) = x.obj (Fin.last _) := by
      rw [← hy (Fin.last _), Fin.succAbove_ne_last_last]
      exact (Fin.castSucc_lt_last _).ne
    let s : Cell.{u} :=
      { n := d
        chain := y
        t := t
        strictMono := hf
        notMem := by rwa [hy0, hyl]
        obj_t := by
          rw [hy0, ht]
          exact Fin.insertNth_apply_same (α := fun _ ↦ Band.{u}) j.castSucc c x.obj }
    refine ⟨s, Or.inr (congrArg S.mk (nerve.ext_of_isThin (n := op ⦋d + 1⦌) ?_))⟩
    funext i
    rw [s.face_obj]
    change x.obj i = y.obj (t.succ.castSucc.succAbove i)
    rw [ht, hy]

/-- The pairing of the chains outside `squares`. -/
noncomputable def pairingCore : squares.{u}.PairingCore where
  ι := Cell.{u}
  dim s := s.n + 1
  simplex s := s.chain
  index s := s.t.succ.castSucc
  nonDegenerate₁ s := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 s.strictMono
  nonDegenerate₂ s := (PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).2 s.face_strictMono
  notMem₁ s := s.notMem
  notMem₂ s := s.face_notMem
  injective_type₁' h := Cell.eq_of_chain h
  injective_type₂' h := Cell.eq_of_face h
  type₁_ne_type₂' s t := Cell.ne_face s t
  surjective' z := by
    obtain ⟨d, x, hnd, hx, rfl⟩ := z.mk_surjective
    exact exists_cell x ((PartialOrder.mem_nerve_nonDegenerate_iff_strictMono _).1 hnd) hx

instance : pairingCore.{u}.IsInner where
  ne_zero _ h := Nat.succ_ne_zero _ (congrArg Fin.val h)
  ne_last _ := (Fin.castSucc_lt_last _).ne

/-- Along the ancestrality relation the cells of one dimension get shorter from below. -/
noncomputable def weakRankFunction : pairingCore.{u}.WeakRankFunction ℕ where
  rank := fun (c : Cell.{u}) ↦ low (c.chain.obj (Fin.last _)) - low (c.chain.obj 0)
  lt := fun {c c'} hss hdim => by
    obtain ⟨n, x, t, h₁, h₂, h₃⟩ := c
    obtain ⟨n', x', t', h₁', h₂', h₃'⟩ := c'
    obtain rfl : n = n' := Nat.succ_injective hdim
    let s : Cell.{u} := ⟨n, x, t, h₁, h₂, h₃⟩
    obtain ⟨f, hf, hfe⟩ := SSet.N.le_iff_exists_mono.1 hss.2.le
    let f' : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ := f
    have : Mono f' := hf
    obtain ⟨j, hj⟩ := SimplexCategory.eq_δ_of_mono f'
    change (nerve Band.{u}).map f'.op (x' : (nerve Band.{u}) _⦋n + 2⦌) = s.face at hfe
    rw [hj] at hfe
    have hobj : ∀ i, x'.obj (j.succAbove i) = s.face.obj i := fun i ↦
      congrArg (fun y : ComposableArrows Band.{u} (n + 1) ↦ y.obj i) hfe
    have hjt : j ≠ t'.succ.castSucc := by
      rintro rfl
      exact hss.1 (Cell.eq_of_face (congrArg S.mk hfe.symm))
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjt.symm
    -- the face keeps the point of the diagonal of `s'`
    have hj0 : j = 0 := by
      by_contra h0
      refine s.face_ne i ?_
      rw [← hobj, ← hobj, hi, Fin.succAbove_ne_zero_zero h0]
      exact h₃'
    subst hj0
    have hlast : x'.obj (Fin.last _) = x.obj (Fin.last _) := by
      rw [← Cell.face_obj_last s, ← hobj, Fin.succAbove_ne_last_last]
      exact fun h ↦ Nat.succ_ne_zero _ (congrArg Fin.val h.symm)
    have hne : low (x'.obj 0) ≠ low (x.obj 0) := by
      intro h
      refine s.face_ne i ?_
      rw [← hobj, hi, Cell.face_obj_zero s]
      exact h₃'.trans (congrArg (fun k ↦ diag (k + 1)) h)
    have hle : low (x'.obj 0) ≤ low (x.obj 0) := by
      rw [← Cell.face_obj_zero s, ← hobj]
      exact low_mono (x'.monotone (Fin.zero_le _))
    have := low_mono (x.monotone (Fin.zero_le (Fin.last _)))
    change low (x.obj (Fin.last (n + 2))) - low (x.obj 0) <
      low (x'.obj (Fin.last (n + 2))) - low (x'.obj 0)
    rw [hlast]
    omega

/-- The inclusion of the squares of the band in its nerve is inner anodyne. -/
theorem innerAnodyne_squares : innerAnodyneExtensions squares.{u}.ι := by
  have := weakRankFunction.{u}.isRegular
  exact pairingCore.pairing.innerAnodyneExtensions

end Band

end InfinityCat
