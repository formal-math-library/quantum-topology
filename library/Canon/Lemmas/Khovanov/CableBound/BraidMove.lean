/-
The braid relation in words in Morse position.
-/
import Canon.Lemmas.Khovanov.CableBound.Triangle
import Canon.Lemmas.Khovanov.CableBound.WordMoves

/-!
# The braid relation in words

Three crossings of three neighbouring strands may be replaced as in the braid relation, all
with the smoothing `0` vertical.

## Main results

* `KhovanovB.PlatWord.moves_braid`, `KhovanovB.PlatWord.moves_braid'`
-/

namespace KhovanovB

open Function PermCube

namespace PermCube

variable {n : ℕ} {C : PermCube n}

/-- Three named crossings of a cube. -/
theorem exists_crossings₃ {q₁ q₂ q₃ : PlatWord.Quad C.Pt}
    {R : Multiset (PlatWord.Quad C.Pt)} (h : C.code = q₁ ::ₘ q₂ ::ₘ q₃ ::ₘ R) :
    ∃ κ₁ κ₂ κ₃ : Fin n, κ₁ ≠ κ₂ ∧ κ₁ ≠ κ₃ ∧ κ₂ ≠ κ₃ ∧ C.quad κ₁ = q₁ ∧ C.quad κ₂ = q₂ ∧
      C.quad κ₃ = q₃ ∧ (((Finset.univ.erase κ₁).erase κ₂).erase κ₃).val.map C.quad = R := by
  have step : ∀ (S : Finset (Fin n)) (q : PlatWord.Quad C.Pt) (T : Multiset (PlatWord.Quad C.Pt)),
      S.val.map C.quad = q ::ₘ T → ∃ κ ∈ S, C.quad κ = q ∧ (S.erase κ).val.map C.quad = T := by
    intro S q T hS
    obtain ⟨κ, hκ, rfl⟩ := Multiset.mem_map.1 (hS ▸ Multiset.mem_cons_self q T :
      q ∈ S.val.map C.quad)
    refine ⟨κ, hκ, rfl, ?_⟩
    rw [← Finset.insert_erase (Finset.mem_def.2 hκ),
      Finset.insert_val_of_notMem (Finset.notMem_erase κ _), Multiset.map_cons] at hS
    exact (Multiset.cons_inj_right _).1 hS
  obtain ⟨κ₁, -, h1, e1⟩ := step _ _ _ h
  obtain ⟨κ₂, m2, h2, e2⟩ := step _ _ _ e1
  obtain ⟨κ₃, m3, h3, e3⟩ := step _ _ _ e2
  simp only [Finset.mem_erase] at m2 m3
  exact ⟨κ₁, κ₂, κ₃, m2.1.symm, m3.2.1.symm, m3.1.symm, h1, h2, h3, e3⟩

/-- The crossings after three of them are changed. -/
theorem code_eq_of_crossings₃ {D : PermCube n} (g : C.Pt → D.Pt) {κ₁ κ₂ κ₃ : Fin n}
    (h₁₂ : κ₁ ≠ κ₂) (h₁₃ : κ₁ ≠ κ₃) (h₂₃ : κ₂ ≠ κ₃)
    (h : ∀ κ, κ ≠ κ₁ → κ ≠ κ₂ → κ ≠ κ₃ → D.quad κ = PlatWord.Quad.map g (C.quad κ)) :
    D.code = D.quad κ₁ ::ₘ D.quad κ₂ ::ₘ D.quad κ₃ ::ₘ
      ((((Finset.univ.erase κ₁).erase κ₂).erase κ₃).val.map C.quad).map (PlatWord.Quad.map g) := by
  rw [code, ← Finset.insert_erase (Finset.mem_univ κ₁),
    Finset.insert_val_of_notMem (Finset.notMem_erase κ₁ _), Multiset.map_cons,
    Finset.insert_erase (Finset.mem_univ κ₁)]
  congr 1
  have hm : κ₂ ∈ Finset.univ.erase κ₁ := by simp [h₁₂.symm]
  rw [← Finset.insert_erase hm, Finset.insert_val_of_notMem (Finset.notMem_erase κ₂ _),
    Multiset.map_cons, Finset.insert_erase hm]
  congr 1
  have hm : κ₃ ∈ (Finset.univ.erase κ₁).erase κ₂ := by simp [h₁₃.symm, h₂₃.symm]
  rw [← Finset.insert_erase hm, Finset.insert_val_of_notMem (Finset.notMem_erase κ₃ _),
    Multiset.map_cons, Finset.insert_erase hm, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun κ hκ => ?_
  simp only [Finset.mem_val, Finset.mem_erase] at hκ
  exact h κ hκ.2.2.1 hκ.2.1 hκ.1

end PermCube

namespace PlatWord

variable {α : Type*}

theorem reads_braid_left {o : Bool} {l N : List α} {C : Multiset (Quad α)} {m : List α} :
    Reads o [.cross 0 true, .cross 1 true, .cross 0 true] l N C m ↔
      ∃ a b c p q r d e f B, l = a :: b :: c :: B ∧ N = [p, q, r, f, d, e] ∧
        C = quadOf o true a b p q ::ₘ quadOf (!o) true q c r f ::ₘ {quadOf o true p r d e} ∧
        m = d :: e :: f :: B := by
  simp only [Reads, step_succ o (.cross 0 true),
    show Piece.cross 1 true = (Piece.cross 0 true).shift 1 from rfl, step_cross_zero]
  constructor
  · rintro ⟨_, _, _, _, _, ⟨a, b, p, q, B, rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
      ⟨p', l', m', h1, rfl, q', c, r, f, B', rfl, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
      ⟨p'', r', d, e, B'', h2, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    simp only [List.cons.injEq] at h1 h2
    obtain ⟨rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl, rfl⟩ := h2
    exact ⟨a, b, c, _, _, _, d, e, f, _, rfl, rfl, by
      simp only [← Multiset.singleton_add]; abel, rfl⟩
  · rintro ⟨a, b, c, p, q, r, d, e, f, B, rfl, rfl, rfl, rfl⟩
    exact ⟨[p, q], _, _, [r, f, d, e], _, ⟨a, b, p, q, c :: B, rfl, rfl, rfl, rfl⟩,
      ⟨[r, f], _, _, [d, e], _, ⟨p, q :: c :: B, r :: f :: B, rfl, rfl, q, c, r, f, B, rfl, rfl,
        rfl, rfl⟩, ⟨[d, e], _, _, [], 0, ⟨p, r, d, e, f :: B, rfl, rfl, rfl, rfl⟩,
          ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, rfl, by
          simp only [← Multiset.singleton_add]; abel⟩

theorem reads_braid_right {o : Bool} {l N : List α} {C : Multiset (Quad α)} {m : List α} :
    Reads o [.cross 1 true, .cross 0 true, .cross 1 true] l N C m ↔
      ∃ a b c x y z d e f B, l = a :: b :: c :: B ∧ N = [x, y, d, z, e, f] ∧
        C = quadOf (!o) true b c x y ::ₘ quadOf o true a x d z ::ₘ {quadOf (!o) true z y e f} ∧
        m = d :: e :: f :: B := by
  simp only [Reads, step_succ o (.cross 0 true),
    show Piece.cross 1 true = (Piece.cross 0 true).shift 1 from rfl, step_cross_zero]
  constructor
  · rintro ⟨_, _, _, _, _, ⟨a, l', m', rfl, rfl, b, c, x, y, B, rfl, rfl, rfl, rfl⟩,
      ⟨_, _, _, _, _, ⟨a', x', d, z, B', h1, rfl, rfl, rfl⟩, ⟨_, _, _, _, _,
      ⟨d', l'', m'', h2, rfl, z', y', e, f, B'', rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩,
      rfl, rfl⟩, rfl, rfl⟩
    simp only [List.cons.injEq] at h1 h2
    obtain ⟨rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl, h2, rfl⟩ := h2
    exact ⟨a, b, c, _, _, _, _, e, f, _, rfl, rfl, by
      simp only [← Multiset.singleton_add]; abel, rfl⟩
  · rintro ⟨a, b, c, x, y, z, d, e, f, B, rfl, rfl, rfl, rfl⟩
    exact ⟨[x, y], _, _, [d, z, e, f], _,
      ⟨a, b :: c :: B, x :: y :: B, rfl, rfl, b, c, x, y, B, rfl, rfl, rfl, rfl⟩,
      ⟨[d, z], _, _, [e, f], _, ⟨a, x, d, z, y :: B, rfl, rfl, rfl, rfl⟩,
        ⟨[e, f], _, _, [], 0, ⟨d, z :: y :: B, e :: f :: B, rfl, rfl, z, y, e, f, B, rfl, rfl,
          rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩, rfl, by
          simp only [← Multiset.singleton_add]; abel⟩

theorem exists_eq_append_three {β : Type*} {i : ℕ} {A B : List α} {a b c : α} {L : List β}
    (hA : A.length = i) (hl : L.length = (A ++ a :: b :: c :: B).length) :
    ∃ A' a' b' c' B', A'.length = i ∧ L = A' ++ a' :: b' :: c' :: B' := by
  obtain ⟨A', a', b', B', hA', rfl⟩ := exists_eq_append_two hA hl
  rcases B' with _ | ⟨c', B'⟩
  · simp [hA, hA'] at hl
  · exact ⟨A', a', b', c', B', hA', rfl⟩

/-- **The braid relation.** -/
theorem moves_braid (i : ℕ) :
    Moves [.cross i true, .cross (i + 1) true, .cross i true]
      [.cross (i + 1) true, .cross i true, .cross (i + 1) true] 0 := by
  intro w₁ w₂ n C hC
  obtain ⟨l, N₀, C₀, k, R, h0, hcode, hcut⟩ := hC.cut
  rw [show [Piece.cross i true, Piece.cross (i + 1) true, Piece.cross i true] =
    [Piece.cross 0 true, Piece.cross 1 true, Piece.cross 0 true].map (Piece.shift i) from rfl]
    at h0
  obtain ⟨A, l', k', hA, rfl, rfl, hloc⟩ := h0.exists_local
  obtain ⟨a, b, c, p, q, r, d, e, f, B, rfl, rfl, rfl, rfl⟩ := reads_braid_left.1 hloc
  obtain ⟨κ₁, κ₂, κ₃, h12, h13, h23, hk1, hk2, hk3, hR⟩ := exists_crossings₃
    (q₁ := quadOf i.bodd true a b p q) (q₂ := quadOf (!i.bodd) true q c r f)
    (q₃ := quadOf i.bodd true p r d e) (R := R) (by rw [hcode]; simp)
  suffices h : ∃ (D : PermCube n) (g : C.Pt ≃ D.Pt),
      D.code = Quad.map g (quadOf (!i.bodd) true b c q p) ::ₘ
        Quad.map g (quadOf i.bodd true a q d r) ::ₘ
        Quad.map g (quadOf (!i.bodd) true r p e f) ::ₘ R.map (Quad.map g) ∧
      (∀ x, (∀ d, D.mark d ≠ x) → D.flow x = x) ∧ ∀ i k, C.rank i k = D.rank i k by
    obtain ⟨D, g, hD, hfix, hrank⟩ := h
    refine ⟨n, D, hcut D g _ [g q, g p, g d, g r, g e, g f]
      (quadOf (!i.bodd) true (g b) (g c) (g q) (g p) ::ₘ quadOf i.bodd true (g a) (g q) (g d) (g r)
        ::ₘ {quadOf (!i.bodd) true (g r) (g p) (g e) (g f)}) ?_ ?_ hfix ?_
      (fun y => Or.inl (g.surjective y)) ?_, fun i' k' => by simpa using hrank i' k'⟩
    · refine (show [Piece.cross (i + 1) true, Piece.cross i true, Piece.cross (i + 1) true] =
        [Piece.cross 1 true, Piece.cross 0 true, Piece.cross 1 true].map (Piece.shift i) from rfl) ▸
        ?_
      simp only [List.map_append, List.map_cons]
      exact reads_of_local (by simpa using hA) (reads_braid_right.2
        ⟨g a, g b, g c, g q, g p, g r, g d, g e, g f, _, rfl, rfl, rfl, rfl⟩)
    · rw [hD]
      simp [map_quadOf]
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · intro β L M D' K hl hM
      rw [show [Piece.cross (i + 1) true, Piece.cross i true, Piece.cross (i + 1) true] =
        [Piece.cross 1 true, Piece.cross 0 true, Piece.cross 1 true].map (Piece.shift i) from rfl]
        at hM
      obtain ⟨A', L', K', hA', rfl, rfl, hloc'⟩ := hM.exists_local
      obtain ⟨a', b', c', x, y, z, d', e', f', B', rfl, rfl, rfl, rfl⟩ :=
        reads_braid_right.1 hloc'
      refine ⟨[y, x, z, f', d', e'], _, reads_of_local hA' (reads_braid_left.2
        ⟨a', b', c', y, x, z, d', e', f', B', rfl, rfl, rfl, rfl⟩), fun φ _ hN => ?_⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hN
      exact ⟨φ ∘ g.symm, fun x => by simp, by simp [hN]⟩
  cases ho : i.bodd
  · rw [ho] at hk1 hk2 hk3
    simp only [quadOf, Bool.not_false, cond_true, cond_false] at hk1 hk2 hk3 ⊢
    obtain ⟨D, g, d1, d2, d3, hother, hfix, hrank⟩ :=
      exists_flip hC.fixed h12 h13 h23 hk1 hk2 hk3
    refine ⟨D, g, ?_, hfix, hrank⟩
    rw [code_eq_of_crossings₃ g h12 h13 h23 hother, hR, d1, d2, d3]
    simp only [← Multiset.singleton_add]
    abel
  · rw [ho] at hk1 hk2 hk3
    simp only [quadOf, Bool.not_true, cond_true, cond_false] at hk1 hk2 hk3 ⊢
    rw [Sym2.eq_swap] at hk1 hk2 hk3
    obtain ⟨D, g, d1, d2, d3, hother, hfix, hrank⟩ :=
      exists_flip hC.fixed h23.symm h13.symm h12.symm hk3 hk2 hk1
    refine ⟨D, g, ?_, hfix, hrank⟩
    rw [code_eq_of_crossings₃ g h12 h13 h23 (fun κ u v w => hother κ w v u), hR,
      d1.trans (congrArg _ Sym2.eq_swap), d2.trans (congrArg _ Sym2.eq_swap),
      d3.trans (congrArg _ Sym2.eq_swap)]
    simp only [← Multiset.singleton_add]
    abel

/-- **The braid relation, reversed.** -/
theorem moves_braid' (i : ℕ) :
    Moves [.cross (i + 1) true, .cross i true, .cross (i + 1) true]
      [.cross i true, .cross (i + 1) true, .cross i true] 0 := by
  intro w₁ w₂ n C hC
  obtain ⟨l, N₀, C₀, k, R, h0, hcode, hcut⟩ := hC.cut
  rw [show [Piece.cross (i + 1) true, Piece.cross i true, Piece.cross (i + 1) true] =
    [Piece.cross 1 true, Piece.cross 0 true, Piece.cross 1 true].map (Piece.shift i) from rfl]
    at h0
  obtain ⟨A, l', k', hA, rfl, rfl, hloc⟩ := h0.exists_local
  obtain ⟨a, b, c, x, y, z, d, e, f, B, rfl, rfl, rfl, rfl⟩ := reads_braid_right.1 hloc
  obtain ⟨κ₁, κ₂, κ₃, h12, h13, h23, hk1, hk2, hk3, hR⟩ := exists_crossings₃
    (q₁ := quadOf (!i.bodd) true b c x y) (q₂ := quadOf i.bodd true a x d z)
    (q₃ := quadOf (!i.bodd) true z y e f) (R := R) (by rw [hcode]; simp)
  suffices h : ∃ (D : PermCube n) (g : C.Pt ≃ D.Pt),
      D.code = Quad.map g (quadOf i.bodd true a b y x) ::ₘ
        Quad.map g (quadOf (!i.bodd) true x c z f) ::ₘ
        Quad.map g (quadOf i.bodd true y z d e) ::ₘ R.map (Quad.map g) ∧
      (∀ x, (∀ d, D.mark d ≠ x) → D.flow x = x) ∧ ∀ i k, C.rank i k = D.rank i k by
    obtain ⟨D, g, hD, hfix, hrank⟩ := h
    refine ⟨n, D, hcut D g _ [g y, g x, g z, g f, g d, g e]
      (quadOf i.bodd true (g a) (g b) (g y) (g x) ::ₘ quadOf (!i.bodd) true (g x) (g c) (g z) (g f)
        ::ₘ {quadOf i.bodd true (g y) (g z) (g d) (g e)}) ?_ ?_ hfix ?_
      (fun y => Or.inl (g.surjective y)) ?_, fun i' k' => by simpa using hrank i' k'⟩
    · refine (show [Piece.cross i true, Piece.cross (i + 1) true, Piece.cross i true] =
        [Piece.cross 0 true, Piece.cross 1 true, Piece.cross 0 true].map (Piece.shift i) from rfl) ▸
        ?_
      simp only [List.map_append, List.map_cons]
      exact reads_of_local (by simpa using hA) (reads_braid_left.2
        ⟨g a, g b, g c, g y, g x, g z, g d, g e, g f, _, rfl, rfl, rfl, rfl⟩)
    · rw [hD]
      simp [map_quadOf]
    · intro u hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · intro β L M D' K hl hM
      rw [show [Piece.cross i true, Piece.cross (i + 1) true, Piece.cross i true] =
        [Piece.cross 0 true, Piece.cross 1 true, Piece.cross 0 true].map (Piece.shift i) from rfl]
        at hM
      obtain ⟨A', L', K', hA', rfl, rfl, hloc'⟩ := hM.exists_local
      obtain ⟨a', b', c', p, q, r, d', e', f', B', rfl, rfl, rfl, rfl⟩ :=
        reads_braid_left.1 hloc'
      refine ⟨[q, p, d', r, e', f'], _, reads_of_local hA' (reads_braid_right.2
        ⟨a', b', c', q, p, r, d', e', f', B', rfl, rfl, rfl, rfl⟩), fun φ _ hN => ?_⟩
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hN
      exact ⟨φ ∘ g.symm, fun x => by simp, by simp [hN]⟩
  cases ho : i.bodd
  · rw [ho] at hk1 hk2 hk3
    simp only [quadOf, Bool.not_false, cond_true, cond_false] at hk1 hk2 hk3 ⊢
    obtain ⟨D, g, d1, d2, d3, hother, hfix, hrank⟩ :=
      exists_flip hC.fixed h12 h13 h23 hk1 hk2 hk3
    refine ⟨D, g, ?_, hfix, hrank⟩
    rw [code_eq_of_crossings₃ g h12 h13 h23 hother, hR, d1, d2, d3]
    simp only [← Multiset.singleton_add]
    abel
  · rw [ho] at hk1 hk2 hk3
    simp only [quadOf, Bool.not_true, cond_true, cond_false] at hk1 hk2 hk3 ⊢
    rw [Sym2.eq_swap] at hk1 hk2 hk3
    obtain ⟨D, g, d1, d2, d3, hother, hfix, hrank⟩ :=
      exists_flip hC.fixed h23.symm h13.symm h12.symm hk3 hk2 hk1
    refine ⟨D, g, ?_, hfix, hrank⟩
    rw [code_eq_of_crossings₃ g h12 h13 h23 (fun κ u v w => hother κ w v u), hR,
      d1.trans (congrArg _ Sym2.eq_swap), d2.trans (congrArg _ Sym2.eq_swap),
      d3.trans (congrArg _ Sym2.eq_swap)]
    simp only [← Multiset.singleton_add]
    abel

end PlatWord

end KhovanovB
