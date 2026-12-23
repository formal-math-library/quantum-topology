/-
The parameter of the curl in the value of a cabled knot of writhe zero.
-/
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.QuantumInvariant.TypeACabling.CableCommute

/-!
# The framing parameter in the value of a cable

The value of a closed braid in the framed HOMFLY skein at the parameters `x, v, s` is `x` to the
exponent sum times a function of `v` and `s`.  In the element of Aiston and Morton the powers of
`x` in the coefficients cancel those of the braids, and the cable of a word of writhe zero has
exponent sum zero, so the value of such a cable with these elements does not depend on `x`.

## Main results

* `Homfly.SymColour.toAdd_exponentSum_cableBraid`: the exponent sum of an equal cable;
* `Homfly.SymColour.skeinTrace_cable_eq_one`: the value of a cable is that at `x = 1`.
-/

noncomputable section

namespace Homfly.SymColour

open Braid Braid.BraidGroup QuantumInvariant ArtinFamily

variable {N : ℕ}

/-- The exponent sum of a braid as an integer. -/
def braidExp (β : BraidGroup N) : ℤ :=
  Multiplicative.toAdd (exponentSum N β)

/-- The exponent sum of a product. -/
theorem braidExp_mul (a b : BraidGroup N) : braidExp (a * b) = braidExp a + braidExp b := by
  rw [braidExp, map_mul, toAdd_mul]
  rfl

/-- The exponent sum of the trivial braid. -/
theorem braidExp_one : braidExp (1 : BraidGroup N) = 0 := by
  rw [braidExp, map_one]
  rfl

/-- The exponent sum of an inverse. -/
theorem braidExp_inv (a : BraidGroup N) : braidExp a⁻¹ = -braidExp a := by
  rw [braidExp, map_inv, toAdd_inv]
  rfl

/-- The exponent sum of a generator. -/
theorem braidExp_σ (i : Fin (N - 1)) : braidExp (σ i) = 1 := by
  rw [braidExp, exponentSum, lift_σ]
  rfl

/-- The exponent sum of a product of a list. -/
theorem braidExp_prod_map {α : Type*} (w : List α) (f : α → BraidGroup N) (c : ℤ)
    (h : ∀ a ∈ w, braidExp (f a) = c) : braidExp (w.map f).prod = w.length * c := by
  induction w with
  | nil => simp [braidExp_one]
  | cons a w ih =>
    rw [List.map_cons, List.prod_cons, braidExp_mul, h a List.mem_cons_self,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb), List.length_cons]
    push_cast
    ring

/-- The exponent sum of the positive braid of a permutation is the number of inversions. -/
theorem braidExp_positivePermBraid (π : Equiv.Perm (Fin N)) :
    braidExp (Hecke.positivePermBraid π) = Garside.Perm.invCount π := by
  match N, π with
  | 0, π =>
    rw [Hecke.positivePermBraid, braidExp_one, show Garside.Perm.invCount π = 0 from
      Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _), Nat.cast_zero]
  | m + 1, π =>
    rw [Hecke.positivePermBraid, Garside.Perm.permBraid,
      braidExp_prod_map (N := m + 1) _ _ 1 fun i _ => braidExp_σ (N := m + 1) i, mul_one,
      ← (Garside.Perm.exists_isReduced π).choose_spec.2,
      (Garside.Perm.exists_isReduced π).choose_spec.1]

/-- Shifting a braid to other strands keeps the exponent sum. -/
theorem braidExp_shiftHom {k : ℕ} (o : ℕ) (h : o + k ≤ N) (β : BraidGroup k) :
    braidExp (shiftHom o h β) = braidExp β := by
  have e : (exponentSum N).comp (shiftHom o h) = exponentSum k := monoidHom_ext fun i => by
    rw [MonoidHom.comp_apply, shiftHom_σ, exponentSum, exponentSum, lift_σ, lift_σ]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun e β)

/-- The exponent sum of a crossing of two bundles. -/
theorem braidExp_blockProd (o : ℕ) : ∀ (a b : ℕ), o + a + b ≤ N →
    braidExp (blockProd (shift o (σNat N)) a b) = a * b := by
  intro a
  induction a with
  | zero => intro b _; simp [braidExp_one]
  | succ a ih =>
    intro b hb
    have hd : ∀ c, o + a + c + 1 ≤ N →
        braidExp (descProd (shift a (shift o (σNat N))) c) = c := by
      intro c
      induction c with
      | zero => intro _; exact braidExp_one
      | succ c ihc =>
        intro hc
        rw [descProd, braidExp_mul, ihc (by omega)]
        simp only [shift]
        rw [σNat_of_lt (show o + (a + c) < N - 1 by omega), braidExp_σ]
        push_cast
        ring
    rw [blockProd_succ_left, braidExp_mul, ih b (by omega), hd b (by omega)]
    push_cast
    ring

/-- **The exponent sum of an equal cable** is `r ^ 2` times the writhe. -/
theorem toAdd_exponentSum_cableBraid {k : ℕ} (r : ℕ) (hN : ∑ _a : Fin k, r = N) :
    ∀ (w : List (Fin (k - 1) × Bool)) (e : Fin k ≃ Fin k),
      braidExp (cableBraid (fun _ => r) hN w e) =
        (r : ℤ) ^ 2 * ((w.countP fun l => l.2 = true : ℤ) - (w.countP fun l => l.2 = false)) := by
  intro w
  induction w with
  | nil => intro e; simp [cableBraid, braidExp_one]
  | cons l w ih =>
    intro e
    have hb : ∀ (κ : Fin k → Unit) (i : Fin (k - 1)),
        braidExp (bundleBraid (fun _ : Unit => r) κ N i) = (r : ℤ) ^ 2 := by
      intro κ i
      have hsum : ∑ a : Fin k, (fun _ : Unit => r) (κ a) = N := hN
      have h1 := bundleOffset_succ (fun _ : Unit => r) κ ⟨i.val, by omega⟩
      have h2 := bundleOffset_add_le_sum (fun _ : Unit => r) κ ⟨i.val + 1, by omega⟩
      rw [hsum] at h2
      simp only at h1 h2
      rw [bundleBraid, braidExp_blockProd _ _ _ (by omega), sq]
    rw [cableBraid, braidExp_mul, ih]
    obtain ⟨i, b⟩ := l
    cases b
    · have h := cableStep_false (fun _ : Unit => r) (fun _ : Fin k => ()) hN e i
      rw [h, braidExp_inv, hb]
      simp
      ring
    · have h := cableStep_true (fun _ : Unit => r) (fun _ : Fin k => ()) hN e i
      rw [h, hb]
      simp
      ring

variable {K : Type*} [Field K] (x v s : Kˣ)

/-- Multiply each braid of a combination by `x` to its exponent sum. -/
def scaleTwist (N : ℕ) :
    MonoidAlgebra K (BraidGroup N) →ₐ[K] MonoidAlgebra K (BraidGroup N) :=
  MonoidAlgebra.lift K (MonoidAlgebra K (BraidGroup N)) (BraidGroup N)
    { toFun := fun β => MonoidAlgebra.single β ((x : K) ^ braidExp β)
      map_one' := by rw [braidExp_one, zpow_zero]; rfl
      map_mul' := fun a b => by
        rw [braidExp_mul, zpow_add₀ x.ne_zero, MonoidAlgebra.single_mul_single] }

/-- The image of one braid. -/
theorem scaleTwist_single (β : BraidGroup N) (c : K) :
    scaleTwist x N (MonoidAlgebra.single β c) =
      MonoidAlgebra.single β (c * (x : K) ^ braidExp β) := by
  rw [scaleTwist, MonoidAlgebra.lift_single]
  simp [MonoidAlgebra.smul_single]

/-- **The value in the skein at `x` is the value at `1` of the rescaled combination.** -/
theorem skeinTrace_eq_skeinTrace_one (a : MonoidAlgebra K (BraidGroup N)) :
    skeinTrace x v s N (braidSkeinClass (x : K)⁻¹ ((s : K) - (s : K)⁻¹) N a) =
      skeinTrace 1 v s N
        (braidSkeinClass (((1 : Kˣ) : K))⁻¹ ((s : K) - (s : K)⁻¹) N (scaleTwist x N a)) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single β c =>
    have : Invertible (1 : K) := invertibleOne
    rw [scaleTwist_single, braidSkeinClass_single, braidSkeinClass_single, map_smul, map_smul,
      skeinTrace_ofBraid x v s (isOcneanuTrace_family_rescaleT v s),
      skeinTrace_ofBraid 1 v s (isOcneanuTrace_family_rescaleT v s), Units.val_one, one_zpow]
    simp only [braidExp, smul_eq_mul]
    ring

/-- The rescaling commutes with shifting to other strands. -/
theorem scaleTwist_shift {k : ℕ} (o : ℕ) (h : o + k ≤ N) (a : MonoidAlgebra K (BraidGroup k)) :
    scaleTwist x N (MonoidAlgebra.mapDomainAlgHom K K (shiftHom o h) a) =
      MonoidAlgebra.mapDomainAlgHom K K (shiftHom o h) (scaleTwist x k a) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | single β c => simp [scaleTwist_single, braidExp_shiftHom, MonoidAlgebra.mapDomain_single]

/-- The rescaled sum over the permutations within the rows. -/
theorem scaleTwist_rowSum (c : K) (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    scaleTwist x n (rowSum c μ h) = rowSum (c * x) μ h := by
  rw [rowSum, rowSum, map_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [scaleTwist_single, braidExp_positivePermBraid, zpow_natCast, mul_pow]

/-- The rescaled element of Aiston and Morton is the one at `x = 1`. -/
theorem scaleTwist_aistonMortonSum (μ : YoungDiagram) :
    scaleTwist x _ (aistonMortonSum x s μ) = aistonMortonSum 1 s μ := by
  have hc : ∀ β : BraidGroup μ.cells.card, scaleTwist x _ (MonoidAlgebra.single β (1 : K)) =
      ((x : K) ^ braidExp β) • MonoidAlgebra.single β (1 : K) := fun β => by
    rw [scaleTwist_single, MonoidAlgebra.smul_single, smul_eq_mul, one_mul, mul_one]
  simp only [aistonMortonSum, map_mul, scaleTwist_rowSum, hc, braidExp_inv, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  rw [← zpow_add₀ x.ne_zero, add_neg_cancel, zpow_zero, one_smul]
  congr 2
  · congr 2
    simp
  · simp [mul_comm]

/-- **The value of a cable of writhe zero does not depend on `x`.** -/
theorem skeinTrace_cable_eq_one {k r : ℕ} (μ : YoungDiagram) (o : ℕ) (ho : o + μ.cells.card ≤ N)
    (hN : ∑ _a : Fin k, r = N) (w : List (Fin (k - 1) × Bool)) (e : Fin k ≃ Fin k)
    (hw : wordWrithe w = 0) (α : K) :
    skeinTrace x v s N
        (SkeinAlgebra.shiftAlg _ _ o ho
            (α • braidSkeinClass (x : K)⁻¹ ((s : K) - (s : K)⁻¹) _ (aistonMortonSum x s μ)) *
          SkeinAlgebra.ofBraid _ _ (cableBraid (fun _ => r) hN w e)) =
      skeinTrace 1 v s N
        (SkeinAlgebra.shiftAlg _ _ o ho
            (α • braidSkeinClass (((1 : Kˣ) : K))⁻¹ ((s : K) - (s : K)⁻¹) _
              (aistonMortonSum 1 s μ)) *
          SkeinAlgebra.ofBraid _ _ (cableBraid (fun _ => r) hN w e)) := by
  have hs : ∀ t z : K, ∀ a : MonoidAlgebra K (BraidGroup μ.cells.card),
      SkeinAlgebra.shiftAlg t z o ho (braidSkeinClass t z _ a) =
        braidSkeinClass t z N (MonoidAlgebra.mapDomainAlgHom K K (shiftHom o ho) a) := by
    intro t z a
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [map_add, hf, hg]
    | single β c => simp [braidSkeinClass_single, MonoidAlgebra.mapDomain_single,
        SkeinAlgebra.shiftAlg_ofBraid]
  have hb : ∀ t z : K, SkeinAlgebra.ofBraid t z (cableBraid (fun _ => r) hN w e) =
      braidSkeinClass t z N (MonoidAlgebra.single (cableBraid (fun _ => r) hN w e) 1) := fun t z => by
    rw [braidSkeinClass_single, one_smul]
  have he : braidExp (cableBraid (fun _ => r) hN w e) = 0 := by
    rw [toAdd_exponentSum_cableBraid, ← toAdd_exponentSum_mk]
    exact mul_eq_zero_of_right _ hw
  simp only [map_smul, smul_mul_assoc, hs, hb, ← map_mul, skeinTrace_eq_skeinTrace_one x v s]
  rw [map_mul (scaleTwist x N), scaleTwist_shift, scaleTwist_aistonMortonSum, scaleTwist_single,
    he, zpow_zero, mul_one]

end Homfly.SymColour
