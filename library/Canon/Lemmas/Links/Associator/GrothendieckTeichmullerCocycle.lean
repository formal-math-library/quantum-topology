import Canon.Lemmas.Algebra.Lie.FreeGraded
import Canon.Lemmas.ChordDiagram.DrinfeldKohno
import Canon.Published.Associator.GrothendieckTeichmuller

/-!
# The cocycle of an element of the Grothendieck–Teichmüller Lie algebra

For a Lie polynomial `ψ` in two variables let
`G(a, b) = ⁅a, ψ(-a - b, a)⁆ + ⁅b, ψ(-a - b, b)⁆`. If `ψ` satisfies the two-cycle, hexagon and
pentagon relations of the Grothendieck–Teichmüller Lie algebra, then
`G(a + b, c) + G(a, b) = G(a, b + c) + G(b, c)` for the generators `a`, `b`, `c` of the
Drinfeld–Kohno Lie algebra on four strands that belong to the last strand.

## Main statements

* `Published.Links.GrothendieckTeichmuller.side_cocycle`.
-/

open ChordDiagram.DrinfeldKohnoLieAlgebra Published.Associator

namespace Published.Links.GrothendieckTeichmuller

variable {R : Type*} [CommRing R] {L M : Type*} [LieRing L] [LieAlgebra R L] [LieRing M]
  [LieAlgebra R M]

/-! ### Values of Lie polynomials -/

/-- A homomorphism of Lie algebras carries the value at a pair to the value at the images. -/
theorem map_lieValue (φ : L →ₗ⁅R⁆ M) (a b : L) (ψ : FreeLieAlgebra R (Fin 2)) :
    φ (lieValue R a b ψ) = lieValue R (φ a) (φ b) ψ := by
  have h : φ.comp (FreeLieAlgebra.lift R ![a, b]) = FreeLieAlgebra.lift R ![φ a, φ b] :=
    FreeLieAlgebra.hom_ext fun i => by fin_cases i <;> simp
  exact DFunLike.congr_fun h ψ

/-- An element that commutes with two elements commutes with the values at them. -/
theorem lie_lieValue_eq_zero {a b c : L} (ha : ⁅c, a⁆ = 0) (hb : ⁅c, b⁆ = 0)
    (ψ : FreeLieAlgebra R (Fin 2)) : ⁅c, lieValue R a b ψ⁆ = 0 := by
  let S : LieSubalgebra R (FreeLieAlgebra R (Fin 2)) :=
    { LinearMap.ker ((LieAlgebra.ad R L c).comp (lieValue R a b)) with
      lie_mem' := fun {u v} hu hv => by
        change ⁅c, FreeLieAlgebra.lift R ![a, b] u⁆ = 0 at hu
        change ⁅c, FreeLieAlgebra.lift R ![a, b] v⁆ = 0 at hv
        change ⁅c, FreeLieAlgebra.lift R ![a, b] ⁅u, v⁆⁆ = 0
        rw [LieHom.map_lie, leibniz_lie, hu, hv, zero_lie, lie_zero, add_zero] }
  have hS : S = ⊤ := FreeLieAlgebra.eq_top_of_forall_of_mem fun i => by
    change ⁅c, FreeLieAlgebra.lift R ![a, b] (FreeLieAlgebra.of R i)⁆ = 0
    fin_cases i <;> simp [ha, hb]
  have hψ : ψ ∈ S := hS ▸ LieSubalgebra.mem_top ψ
  exact hψ

/-- Multiples of an element that commutes with both arguments can be added to them without a change
of the value, in degree at least two. -/
theorem lieValue_add_smul {a b c : L} (ha : ⁅c, a⁆ = 0) (hb : ⁅c, b⁆ = 0) (r s : R) {n : ℕ}
    (hn : 2 ≤ n) {ψ : FreeLieAlgebra R (Fin 2)} (hψ : ψ ∈ FreeLieAlgebra.gradedPart R (Fin 2) n) :
    lieValue R (a + r • c) (b + s • c) ψ = lieValue R a b ψ := by
  have key : ∀ m : FreeMagma (Fin 2), ∃ q : R, (2 ≤ m.length → q = 0) ∧
      lieValue R (a + r • c) (b + s • c) (FreeLieAlgebra.monomial R (Fin 2) m) =
        lieValue R a b (FreeLieAlgebra.monomial R (Fin 2) m) + q • c := by
    intro m
    induction m using FreeMagma.recOnMul with
    | ih1 i =>
      refine ⟨![r, s] i, fun h => absurd h (Nat.not_succ_le_self 1), ?_⟩
      change FreeLieAlgebra.lift R _ (FreeLieAlgebra.of R i) =
        FreeLieAlgebra.lift R _ (FreeLieAlgebra.of R i) + _
      fin_cases i <;> simp
    | ih2 u v hu hv =>
      obtain ⟨q, -, hq⟩ := hu
      obtain ⟨q', -, hq'⟩ := hv
      refine ⟨0, fun _ => rfl, ?_⟩
      have h1 := lie_lieValue_eq_zero ha hb (FreeLieAlgebra.monomial R (Fin 2) u)
      have h2 := lie_lieValue_eq_zero ha hb (FreeLieAlgebra.monomial R (Fin 2) v)
      have h1' : ⁅lieValue R a b (FreeLieAlgebra.monomial R (Fin 2) u), c⁆ = 0 := by
        rw [← lie_skew, h1, neg_zero]
      rw [FreeLieAlgebra.monomial_mul]
      change FreeLieAlgebra.lift R _ _ = FreeLieAlgebra.lift R _ _ + _
      rw [LieHom.map_lie, LieHom.map_lie]
      change ⁅lieValue R _ _ _, lieValue R _ _ _⁆ = ⁅lieValue R _ _ _, lieValue R _ _ _⁆ + _
      rw [hq, hq']
      simp [h1', h2]
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    obtain ⟨q, h0, hq⟩ := key m
    rw [hq, h0 (hn.trans_eq hm.symm), zero_smul, add_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul q x _ hx => rw [map_smul, map_smul, hx]

/-! ### The two sides of the bracket relation -/

/-- The combination `⁅a, ψ(-a - b, a)⁆ + ⁅b, ψ(-a - b, b)⁆`. -/
noncomputable def side (ψ : FreeLieAlgebra R (Fin 2)) (a b : L) : L :=
  ⁅a, lieValue R (-a - b) a ψ⁆ + ⁅b, lieValue R (-a - b) b ψ⁆

/-- A homomorphism of Lie algebras carries the combination to the one of the images. -/
theorem map_side (φ : L →ₗ⁅R⁆ M) (ψ : FreeLieAlgebra R (Fin 2)) (a b : L) :
    φ (side ψ a b) = side ψ (φ a) (φ b) := by
  simp only [side, map_add, LieHom.map_lie, map_lieValue, map_sub, map_neg]

variable {n : ℕ} (hn : 2 ≤ n) {ψ : FreeLieAlgebra R (Fin 2)}

include hn in
/-- In degree at least two, `-a - b` can be replaced by an element whose sum with `a` and `b`
commutes with them. -/
theorem side_eq (hψ : ψ ∈ FreeLieAlgebra.gradedPart R (Fin 2) n) {a b w : L}
    (ha : ⁅w + a + b, a⁆ = 0) (hb : ⁅w + a + b, b⁆ = 0) :
    side ψ a b = ⁅a, lieValue R w a ψ⁆ + ⁅b, lieValue R w b ψ⁆ := by
  have hw : ⁅w + a + b, w⁆ = 0 := by
    have h := lie_self (w + a + b)
    rwa [lie_add, lie_add, ha, hb, add_zero, add_zero] at h
  have e : -a - b = w + (-1 : R) • (w + a + b) := by module
  have h1 := lieValue_add_smul hw ha (-1 : R) 0 hn hψ
  have h2 := lieValue_add_smul hw hb (-1 : R) 0 hn hψ
  rw [zero_smul, add_zero, ← e] at h1 h2
  rw [side, h1, h2]

/-! ### The cocycle equation -/

/-- The pentagon relation at any ordering of the four strands. -/
theorem pentagon_of_mem (hψ : ψ ∈ grtPart R n) (i j l m : Fin 4)
    (h : Function.Injective ![i, j, l, m]) :
    lieValue R (genFamily R i j) (genFamily R j l + genFamily R j m) ψ +
        lieValue R (genFamily R i l + genFamily R j l) (genFamily R l m) ψ =
      lieValue R (genFamily R j l) (genFamily R l m) ψ +
        lieValue R (genFamily R i j + genFamily R i l) (genFamily R j m + genFamily R l m) ψ +
        lieValue R (genFamily R i j) (genFamily R j l) ψ := by
  obtain ⟨φ, hφ⟩ := exists_lieHom R (n := 4)
    (fun a b => genFamily R (![i, j, l, m] a) (![i, j, l, m] b))
    (fun a b _ => genFamily_comm R _ _)
    (fun a b c d h1 h2 h3 h4 h5 h6 => lie_genFamily_of_disjoint R _ _ _ _ (h.ne h1) (h.ne h2)
      (h.ne h3) (h.ne h4) (h.ne h5) (h.ne h6))
    (fun a b c h1 h2 h3 => lie_genFamily_add R _ _ _ (h.ne h1) (h.ne h2) (h.ne h3))
  have e := congrArg φ (LinearMap.mem_eqLocus.1 hψ.2)
  simp only [LinearMap.add_apply, map_add, map_lieValue, hφ] at e
  exact e

/-- The two-cycle relation at any pair. -/
theorem lieValue_swap (hψ : ψ ∈ grtPart R n) (a b : L) :
    lieValue R b a ψ = -lieValue R a b ψ := by
  have e := congrArg (FreeLieAlgebra.lift R ![a, b]) (LinearMap.mem_eqLocus.1 hψ.1.1.2)
  simp only [LinearMap.neg_apply, map_neg, map_lieValue, FreeLieAlgebra.lift_of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] at e
  rw [e, neg_neg]

include hn in
/-- The hexagon relation at three elements whose sum commutes with them. -/
theorem lieValue_hexagon (hψ : ψ ∈ grtPart R n) {a b c : L} (ha : ⁅a + b + c, a⁆ = 0)
    (hb : ⁅a + b + c, b⁆ = 0) :
    lieValue R a b ψ + lieValue R b c ψ + lieValue R c a ψ = 0 := by
  have e := congrArg (FreeLieAlgebra.lift R ![a, b]) (LinearMap.mem_ker.1 hψ.1.2)
  simp only [LinearMap.add_apply, map_add, map_sub, map_neg, map_zero, map_lieValue,
    FreeLieAlgebra.lift_of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e
  have hc : ⁅a + b + c, c⁆ = 0 := by
    have h := lie_self (a + b + c)
    rwa [lie_add, lie_add, ha, hb, zero_add, zero_add] at h
  have hs : -a - b = c + (-1 : R) • (a + b + c) := by module
  have h1 := lieValue_add_smul hb hc 0 (-1 : R) hn hψ.1.1.1
  have h2 := lieValue_add_smul hc ha (-1 : R) 0 hn hψ.1.1.1
  rw [zero_smul, add_zero, ← hs] at h1 h2
  rwa [h1, h2] at e

include hn in
/-- **The cocycle equation** `G(a + b, c) + G(a, b) = G(a, b + c) + G(b, c)` for the generators
that belong to the last of four strands. -/
theorem side_cocycle (hψ : ψ ∈ grtPart R n) :
    side ψ (genFamily R (0 : Fin 4) 3 + genFamily R 1 3) (genFamily R 2 3) +
        side ψ (genFamily R (0 : Fin 4) 3) (genFamily R 1 3) =
      side ψ (genFamily R (0 : Fin 4) 3) (genFamily R 1 3 + genFamily R 2 3) +
        side ψ (genFamily R (1 : Fin 4) 3) (genFamily R 2 3) := by
  have hmem := hψ.1.1.1
  have p₁ := pentagon_of_mem hψ 0 1 2 3 (by decide)
  have p₂ := pentagon_of_mem hψ 2 1 0 3 (by decide)
  have p₃ := pentagon_of_mem hψ 0 2 1 3 (by decide)
  have p₄ := pentagon_of_mem hψ 2 0 1 3 (by decide)
  -- the brackets of the generators of three strands, and of two disjoint pairs
  have r : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
      ⁅genFamily R i j, genFamily R j l⁆ = -⁅genFamily R i j, genFamily R i l⁆ ∧
        ⁅genFamily R i l, genFamily R j l⁆ = ⁅genFamily R i j, genFamily R i l⁆ :=
    fun i j l h1 h2 h3 => by
      have e1 := lie_genFamily_add R i j l h1 h2 h3
      have e2 := lie_genFamily_add R i l j h2 h1 h3.symm
      rw [lie_add] at e1 e2
      rw [genFamily_comm R l j, ← lie_skew (genFamily R i l) (genFamily R i j)] at e2
      exact ⟨eq_neg_of_add_eq_zero_right e1, (neg_add_eq_zero.1 e2).symm⟩
  obtain ⟨r₁, r₁'⟩ := r 0 1 2 (by decide) (by decide) (by decide)
  obtain ⟨r₂, r₂'⟩ := r 0 1 3 (by decide) (by decide) (by decide)
  obtain ⟨r₃, r₃'⟩ := r 0 2 3 (by decide) (by decide) (by decide)
  obtain ⟨r₄, r₄'⟩ := r 1 2 3 (by decide) (by decide) (by decide)
  have q₁ := lie_genFamily_of_disjoint R (0 : Fin 4) 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have q₂ := lie_genFamily_of_disjoint R (0 : Fin 4) 2 1 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have q₃ := lie_genFamily_of_disjoint R (1 : Fin 4) 2 0 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [genFamily_comm R 2 1, genFamily_comm R 1 0, genFamily_comm R 2 0] at p₂
  rw [genFamily_comm R 2 1] at p₃
  rw [genFamily_comm R 2 0, genFamily_comm R 2 1] at p₄
  generalize genFamily R (0 : Fin 4) 1 = a at *
  generalize genFamily R (0 : Fin 4) 2 = b at *
  generalize genFamily R (1 : Fin 4) 2 = c at *
  generalize genFamily R (0 : Fin 4) 3 = x at *
  generalize genFamily R (1 : Fin 4) 3 = y at *
  generalize genFamily R (2 : Fin 4) 3 = z at *
  -- the elements that commute
  have sk : ∀ u v : ChordDiagram.DrinfeldKohnoLieAlgebra R 4, ⁅v, u⁆ = -⁅u, v⁆ :=
    fun u v => (lie_skew v u).symm
  have h : (⁅b + c + (x + y) + z, x + y⁆ = 0 ∧ ⁅b + c + (x + y) + z, z⁆ = 0) ∧
      (⁅a + x + y, x⁆ = 0 ∧ ⁅a + x + y, y⁆ = 0) ∧
      (⁅a + b + x + (y + z), x⁆ = 0 ∧ ⁅a + b + x + (y + z), y + z⁆ = 0) ∧
      (⁅c + y + z, y⁆ = 0 ∧ ⁅c + y + z, z⁆ = 0) ∧ (⁅a + c + b, a⁆ = 0 ∧ ⁅a + c + b, c⁆ = 0) ∧
      (⁅x + y + z, a⁆ = 0 ∧ ⁅x + y + z, c⁆ = 0) ∧ (⁅z, a⁆ = 0 ∧ ⁅z, c + y⁆ = 0) ∧
      (⁅x, c⁆ = 0 ∧ ⁅x, a + y⁆ = 0) ∧ ⁅y, b⁆ = 0 ∧ ⁅y, c + z⁆ = 0 ∧ ⁅y, a + x⁆ = 0 := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
      ?_, ?_, ?_⟩ <;>
    · simp only [lie_add, add_lie, lie_self, r₁, r₁', r₂, r₂', r₃, r₃', r₄, r₄', q₁, q₂, q₃,
        sk a b, sk a c, sk a x, sk a y, sk a z, sk b y, sk c x, sk c y, sk c z, sk x y, sk x z,
        sk y z]
      abel
  obtain ⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩, ⟨h₃, h₃'⟩, ⟨h₄, h₄'⟩, ⟨h₅, h₅'⟩, ⟨h₆, h₆'⟩, ⟨h₇, h₇'⟩, ⟨h₈, h₈'⟩,
    h₉, h₉', h₉''⟩ := h
  rw [side_eq hn hmem h₁ h₁', side_eq hn hmem h₂ h₂', side_eq hn hmem h₃ h₃',
    side_eq hn hmem h₄ h₄']
  -- the pentagons and the hexagon, bracketed with the generators of the last strand
  have e₁ := congrArg (⁅z, ·⁆) p₁
  have e₂ := congrArg (⁅x, ·⁆) p₂
  have e₃ := congrArg (⁅y, ·⁆) p₃
  have e₄ := congrArg (⁅y, ·⁆) p₄
  have e₅ := congrArg (⁅y, ·⁆) (lieValue_hexagon hn hψ h₅ h₅')
  have k₁ := lie_lieValue_eq_zero h₇ h₇' ψ
  have k₂ := lie_lieValue_eq_zero h₈ h₈' ψ
  have k₃ := lie_lieValue_eq_zero h₉ h₉' ψ
  have k₄ := lie_lieValue_eq_zero h₉ h₉'' ψ
  have k₅ := lie_lieValue_eq_zero h₆ h₆' ψ
  rw [lieValue_swap hψ a c] at e₂
  rw [lieValue_swap hψ b c] at e₅
  simp only [add_comm b a, add_comm c b, add_comm y x, add_comm z y, add_comm c a, lie_add,
    add_lie, lie_neg, lie_zero] at e₁ e₂ e₃ e₄ e₅ k₅ ⊢
  linear_combination (norm := module) e₁ - k₁ - e₂ + k₂ + e₃ - e₄ - k₃ + k₄ - e₅ + k₅

end Published.Links.GrothendieckTeichmuller
