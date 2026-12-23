import Canon.Lemmas.FoamCategories.KRSS.BlockInvariance

/-!
# Transport of the reduced homology at a block

The reduced homology at the block of the first `r` variables is carried along an injective linear
map that respects its ingredients; in particular it moves with the shifts of the two degrees.

## Main results

* `FoamCat.reducedBlockHomologyEquivOfInjective`: transport along an injective linear map.
* `FoamCat.reducedBlockHomologyShiftEquiv`: shifts.
-/

noncomputable section

namespace FoamCat

open Soergel Soergel.BimoduleComplex Soergel.TwistedAction KnotsQuivers

variable {k : Type} [CommRing k]

section Injective

variable {n m : ℕ} {M : BimoduleComplex k n} {N : BimoduleComplex k m} {r s : ℕ}
  {a j b a' j' b' : ℤ}

/-- An injective linear map that carries the invariants of a tridegree, all invariants and the
multiples of the first variable onto the corresponding submodules, and the differential to a unit
multiple of the differential, identifies the reduced block homologies. -/
def reducedBlockHomologyEquivOfInjective
    (Φ : M.HochschildTotal (outsideBlock n r) →ₗ[k] N.HochschildTotal (outsideBlock m s))
    (hΦ : Function.Injective Φ) (u : kˣ)
    (hd : ∀ x, N.hochschildDifferential (outsideBlock m s) (Φ x) =
      (u : k) • Φ (M.hochschildDifferential (outsideBlock n r) x))
    (hpiece : (M.hochschildPiece (outsideBlock n r) a j b ⊓ blockInvariants M r).map Φ =
      N.hochschildPiece (outsideBlock m s) a' j' b' ⊓ blockInvariants N s)
    (hinv : (blockInvariants M r).map Φ = blockInvariants N s)
    (hmul : (blockMultiples M r).map Φ = blockMultiples N s) :
    ReducedBlockHomology M r a j b ≃ₗ[k] ReducedBlockHomology N s a' j' b' :=
  have hC : (blockCycles M r a j b).map Φ = blockCycles N s a' j' b' := by
    have hiff : ∀ x, N.hochschildDifferential (outsideBlock m s) (Φ x) ∈ blockMultiples N s ↔
        M.hochschildDifferential (outsideBlock n r) x ∈ blockMultiples M r := fun x => by
      rw [hd, Submodule.smul_mem_iff_of_isUnit _ u.isUnit, ← hmul, Submodule.mem_map]
      exact ⟨fun ⟨y, hy, h⟩ => hΦ h ▸ hy, fun h => ⟨_, h, rfl⟩⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hpiece ▸ Submodule.mem_map_of_mem hx.1, (hiff x).mpr hx.2⟩
    · rintro ⟨hy, hdy⟩
      rw [← hpiece] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, ⟨hx, (hiff x).mp hdy⟩, rfl⟩
  have hB : (blockBoundaries M r).map Φ = blockBoundaries N s := by
    rw [blockBoundaries, blockBoundaries, Submodule.map_sup, hmul, ← hinv]
    congr 1
    ext y
    simp only [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨Φ (((u⁻¹ : kˣ) : k) • x), ⟨_, Submodule.smul_mem _ _ hx, rfl⟩, ?_⟩
      rw [hd, map_smul, map_smul, smul_smul, Units.mul_inv, one_smul]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨_, ⟨(u : k) • x, Submodule.smul_mem _ _ hx, rfl⟩, ?_⟩
      rw [map_smul, map_smul, hd]
  Submodule.Quotient.equiv _ _
    ((Submodule.equivMapOfInjective Φ hΦ (blockCycles M r a j b)).trans (LinearEquiv.ofEq _ _ hC))
    (by
      ext ⟨y, hy⟩
      simp only [Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply,
        Submodule.mem_map, ← hB]
      constructor
      · rintro ⟨x, hx, h⟩
        exact ⟨x.1, hx, congrArg Subtype.val h⟩
      · rintro ⟨x, hx, h⟩
        obtain ⟨x', hx', h'⟩ := hC ▸ hy
        obtain rfl := hΦ (h.trans h'.symm)
        exact ⟨⟨x, hx'⟩, hx, Subtype.ext h⟩)

end Injective

variable {n : ℕ}

/-- The reduced block homologies of homotopy equivalent complexes are isomorphic. -/
theorem nonempty_reducedBlockHomology_equiv {M N : BimoduleComplex k n} (h : HtpyEquiv M N)
    (r : ℕ) (a j b : ℤ) :
    Nonempty (ReducedBlockHomology M r a j b ≃ₗ[k] ReducedBlockHomology N r a j b) :=
  h.map fun e => reducedBlockHomologyEquiv r e a j b

variable (r : ℕ) (S : Finset (Fin n))

/-- The classes of a tridegree of a shift are those of the tridegree moved back. -/
theorem hochschildPiece_shift (M : BimoduleComplex k n) (p q a j b : ℤ)
    (z : M.HochschildTotal S) :
    z ∈ (M.shift p q).hochschildPiece S a j b ↔ z ∈ M.hochschildPiece S (a - p) j (b - q) := by
  constructor <;> rintro ⟨v, hv, rfl⟩ <;>
    refine ⟨v, (mem_koszulPiece _ _).mpr fun I => ?_, rfl⟩ <;>
    obtain ⟨h, h'⟩ := (mem_koszulPiece _ _).mp hv I <;> refine ⟨?_, h'⟩
  · change v.1 I ∈ M.piece (a + 2 * j - p) (b - q) at h
    rwa [show a - p + 2 * j = a + 2 * j - p by ring]
  · change v.1 I ∈ M.piece (a + 2 * j - p) (b - q)
    rwa [show a + 2 * j - p = a - p + 2 * j by ring]

/-- The reduced block homology of a shift is that of the complex, with the degrees moved back. -/
def reducedBlockHomologyShiftEquiv (M : BimoduleComplex k n) (p q a j b : ℤ) :
    ReducedBlockHomology (M.shift p q) r a j b ≃ₗ[k]
      ReducedBlockHomology M r (a - p) j (b - q) :=
  reducedBlockHomologyEquivOfInjective
    (M := M.shift p q) (N := M)
    (LinearEquiv.refl k (M.HochschildTotal (outsideBlock n r))).toLinearMap Function.injective_id
    (Units.map (Int.castRingHom k).toMonoidHom q.negOnePow)
    (fun x => by
      change M.hochschildDifferential (outsideBlock n r) x = (((q.negOnePow : ℤˣ) : ℤ) : k) •
        (M.shift p q).hochschildDifferential (outsideBlock n r) x
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ x
      change _ = (((q.negOnePow : ℤˣ) : ℤ) : k) • (((q.negOnePow : ℤˣ) : ℤ) : k) •
        M.hochschildDifferential (outsideBlock n r) (Submodule.Quotient.mk v)
      rw [smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
        Int.cast_one, one_smul]
      rfl)
    (by
      ext z
      exact Iff.intro
        (fun h => by
          obtain ⟨y, ⟨hy, hy'⟩, rfl⟩ := h
          exact ⟨(hochschildPiece_shift _ _ p q a j b _).mp hy, hy'⟩)
        fun h => ⟨z, ⟨(hochschildPiece_shift _ _ p q a j b _).mpr h.1, h.2⟩, rfl⟩)
    (Submodule.map_id _) (Submodule.map_id _)

end FoamCat
