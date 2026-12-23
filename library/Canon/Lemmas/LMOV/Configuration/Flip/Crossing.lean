/-
The crossing of the first letter of a word as a slot of two bundles.
-/
import Canon.Lemmas.Braid.CableRev
import Canon.Lemmas.LMOV.Cable.Moves
import Canon.Lemmas.LMOV.Congruence.BlockExpectation

/-!
# The first crossing of a word

The braid of a letter between two bundles is the crossing of the two bundles on the strands from
the first strand of the left one on.  Between two
single strands the positive and the negative letter differ by `z`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

namespace LMOV.Configuration.Flip

open HeckeAlgebraB Braid Braid.BraidGroup Congruence Cable

section Slot

variable {R : Type*} [CommRing R] (a b : R) {l N o : ℕ}

/-- A slot as an algebra map. -/
def slotHom (h : o + l ≤ N) : HeckeAlgebraB R a b l →ₐ[R] HeckeAlgebraB R a b N :=
  (incl a b h).comp (shift a b o)

/-- A slot in range is the algebra map. -/
theorem slotHom_apply (h : o + l ≤ N) (x : HeckeAlgebraB R a b l) :
    slotHom a b h x = slot a b N o x :=
  (slot_of_le a b h x).symm

/-- A slot inside a slot. -/
theorem slot_slot {l' q : ℕ} (h : o + l ≤ N) (h' : q + l' ≤ l) (x : HeckeAlgebraB R a b l') :
    slot a b N o (slot a b l q x) = slot a b N (o + q) x := by
  rw [← slotHom_apply a b h, ← slotHom_apply a b h',
    ← slotHom_apply a b (show o + q + l' ≤ N by omega)]
  refine DFunLike.congr_fun (algHom_ext a b
    (f := (slotHom a b h).comp (slotHom a b h')) fun i => ?_) x
  simp only [AlgHom.comp_apply, slotHom, shift_T, incl_T]
  exact congrArg (T a b) (Fin.ext (by simp [Nat.add_assoc]))

/-- Slots are multiplicative. -/
theorem slot_mul (h : o + l ≤ N) (x y : HeckeAlgebraB R a b l) :
    slot a b N o (x * y) = slot a b N o x * slot a b N o y := by
  rw [slot_of_le a b h, slot_of_le a b h, slot_of_le a b h, map_mul, map_mul]

end Slot

variable {R : Type*} [CommRing R] (s : Rˣ) {l N o : ℕ}

/-- A homomorphism maps the crossing of two cables to the crossing of the images. -/
theorem map_blockProd {G H : Type*} [Group G] [Group H] (f : G →* H) (u : ℕ → G) :
    ∀ m n, f (ArtinFamily.blockProd u m n) = ArtinFamily.blockProd (fun i => f (u i)) m n
  | 0, _ => map_one f
  | m + 1, n => by
    rw [ArtinFamily.blockProd_succ_left, ArtinFamily.blockProd_succ_left, map_mul,
      map_blockProd f u m n]
    congr 1
    induction n with
    | zero => exact map_one f
    | succ n ih =>
      rw [ArtinFamily.descProd_succ, ArtinFamily.descProd_succ, map_mul, ih]
      rfl

/-- The slot of the crossing of two bundles is the crossing further up. -/
theorem crossHom_blockProd_shift {a b : ℕ} (h : o + (a + b) ≤ N) :
    (crossHom s N (ArtinFamily.blockProd (ArtinFamily.shift o (σNat N)) a b) : Hk s N) =
      slot _ _ N o (bundleCross s (a + b) a b : Hk s (a + b)) ∧
    (((crossHom s N (ArtinFamily.blockProd (ArtinFamily.shift o (σNat N)) a b))⁻¹ :
        (Hk s N)ˣ) : Hk s N) =
      slot _ _ N o (((bundleCross s (a + b) a b)⁻¹ : (Hk s (a + b))ˣ) : Hk s (a + b)) := by
  let φ : (Hk s (a + b))ˣ →* (Hk s N)ˣ :=
    Units.map ((slotHom _ _ h : Hk s (a + b) →ₐ[R] Hk s N) : Hk s (a + b) →* Hk s N)
  have hφ : ∀ u : (Hk s (a + b))ˣ, (φ u : Hk s N) = slot _ _ N o (u : Hk s (a + b)) :=
    fun u => slotHom_apply _ _ h _
  have key : φ (bundleCross s (a + b) a b) =
      crossHom s N (ArtinFamily.blockProd (ArtinFamily.shift o (σNat N)) a b) := by
    rw [bundleCross, map_blockProd, map_blockProd, map_blockProd]
    refine ArtinFamily.blockProd_congr fun i hi => Units.ext ?_
    rw [hφ, crossHom_σNat s (show i < a + b - 1 by omega), ArtinFamily.shift_apply,
      crossHom_σNat s (show o + i < N - 1 by omega), ← slotHom_apply _ _ h, map_smul,
      slotHom_apply, slot_T _ _ h]
  exact ⟨by rw [← key, hφ], by rw [← key, ← map_inv, hφ]⟩

/-- The elements on `m` strands of the two signs of a crossing of a bundle of `a` strands with one
of `b` strands. -/
def crossPair (m a b : ℕ) : Bool → Hk s m
  | true => (bundleCross s m b a : Hk s m)
  | false => ((bundleCross s m a b)⁻¹ : (Hk s m)ˣ)

/-- The braid of a letter is a crossing of two bundles. -/
theorem crossHom_letterBraid {sz : ℕ → ℕ} {i m : ℕ} (hm : sz i + sz (i + 1) = m) (σ : Bool)
    (h : offset sz i + m ≤ N) :
    (crossHom s N (letterBraid N sz (i, σ)) : Hk s N) =
      slot _ _ N (offset sz i) (crossPair s m (sz i) (sz (i + 1)) σ) := by
  subst hm
  cases σ
  · rw [letterBraid, cond_false, map_inv]
    exact (crossHom_blockProd_shift s h).2
  · rw [letterBraid, cond_true]
    have h' : offset sz i + (sz (i + 1) + sz i) ≤ N := by omega
    rw [(crossHom_blockProd_shift s h').1, Nat.add_comm (sz (i + 1)) (sz i)]
    rfl

/-- Between two single strands the two signs differ by `z`. -/
theorem crossPair_one_sub :
    crossPair s (1 + 1) 1 1 true - crossPair s (1 + 1) 1 1 false = skeinZ s • 1 := by
  have hb : ArtinFamily.blockProd (σNat (1 + 1)) 1 1 = σNat (1 + 1) 0 := by
    rw [ArtinFamily.blockProd_succ_left, ArtinFamily.blockProd_zero_left, one_mul,
      ArtinFamily.descProd_succ, ArtinFamily.descProd_zero, mul_one, ArtinFamily.shift_apply]
  simp only [crossPair, bundleCross, hb]
  rw [crossHom_σNat_inv s (show 0 < 1 + 1 - 1 by omega), sub_sub_cancel]

end LMOV.Configuration.Flip
