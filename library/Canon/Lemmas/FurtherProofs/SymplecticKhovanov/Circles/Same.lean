/-
Isomorphisms of graded vector spaces with dots.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Dotted

/-!
# Isomorphisms of spaces with dots

## Main results

* `SeidelSmith.DottedSpace.IsSame.symm`, `SeidelSmith.DottedSpace.IsSame.trans`
* `SeidelSmith.ArcCalculus.Dots.value_twist_twist`, `SeidelSmith.ArcCalculus.Dots.value_twist_right`:
  half twists of both objects, and of one.
-/

namespace SeidelSmith

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

namespace DottedSpace

variable {F : Type} [Field F] {U V W : DottedSpace F} {s t : ℤ} {g g' : ℕ → ℕ} {ε ε' : ℕ → F}

theorem IsSame.refl (V : DottedSpace F) : V.IsSame V 0 :=
  ⟨.refl F _, fun k _ hx => (add_zero k).symm ▸ hx, fun _ _ => rfl⟩

/-- An injective map that moves degrees does so in both directions. -/
theorem mem_part_of_apply_mem {f : V.carrier →ₗ[F] W.carrier} (hf : Function.Injective f)
    (h : ∀ k, ∀ x ∈ V.part k, f x ∈ W.part (k + s)) {k : ℤ} {x : V.carrier}
    (hx : f x ∈ W.part (k + s)) : x ∈ V.part k := by
  let _ := V.isInternal.chooseDecomposition
  let _ := W.isInternal.chooseDecomposition
  have key (x : V.carrier) : (DirectSum.decompose W.part (f x) (k + s) : W.carrier) =
      f (DirectSum.decompose V.part x k) := by
    induction x using DirectSum.Decomposition.inductionOn V.part with
    | zero => simp
    | @homogeneous j x =>
      obtain rfl | hj := eq_or_ne j k
      · rw [DirectSum.decompose_coe, DirectSum.of_eq_same,
          DirectSum.decompose_of_mem_same _ (h _ _ x.2)]
      · rw [DirectSum.decompose_coe, DirectSum.of_eq_of_ne _ _ _ hj.symm,
          DirectSum.decompose_of_mem_ne _ (h _ _ x.2) (by omega)]
        simp
    | add x y hx hy => simp [hx, hy]
  rw [hf ((DirectSum.decompose_of_mem_same _ hx).symm.trans (key x))]
  exact SetLike.coe_mem _

theorem IsSame.symm (h : V.IsSame W s) : W.IsSame V (-s) := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨e.symm, fun k x hx => mem_part_of_apply_mem (f := e.toLinearMap) e.injective he ?_,
    fun p x => ?_⟩
  · simpa using hx
  · rw [e.symm_apply_eq, h, e.apply_symm_apply]

theorem IsSame.trans (h : U.IsSame V s) (h' : V.IsSame W t) : U.IsSame W (s + t) := by
  obtain ⟨e, he, h⟩ := h
  obtain ⟨e', he', h'⟩ := h'
  exact ⟨e.trans e', fun k x hx => add_assoc k s t ▸ he' _ _ (he _ _ hx), fun p x => by
    simp [h, h']⟩

theorem IsSame.relabel (h : V.IsSame W s) (g : ℕ → ℕ) (ε : ℕ → F) :
    (V.relabel g ε).IsSame (W.relabel g ε) s := by
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, he, fun p x => (map_smul e (ε p) (V.dot (g p) x)).trans (congrArg _ (h _ x))⟩

theorem relabel_relabel (V : DottedSpace F) :
    (V.relabel g ε).relabel g' ε' = V.relabel (g ∘ g') fun p => ε' p * ε (g' p) := by
  simp only [DottedSpace.relabel, mul_smul]
  rfl

/-- An involution of the dots may be put on the other side. -/
theorem IsSame.of_relabel_left {σ : Equiv.Perm ℕ} (hσ : σ * σ = 1)
    (h : (V.relabel σ 1).IsSame W s) : V.IsSame (W.relabel σ 1) s := by
  have h1 := h.relabel σ 1
  have h2 : (V.relabel σ 1).relabel σ 1 = V := by
    have h3 : ∀ p, σ (σ p) = p := fun p => congrArg (· p) hσ
    rw [relabel_relabel]
    simp [DottedSpace.relabel, h3]
  rwa [h2] at h1

/-- The nonzero elements of isomorphic spaces have degrees of one parity. -/
theorem HasParity.of_isSame {r : ℤ} (h : V.IsSame W s) (hW : W.HasParity r) :
    V.HasParity (s + r) := by
  obtain ⟨e, he, -⟩ := h
  exact fun k x hx h0 => add_assoc k s r ▸ hW _ _ (he k x hx) fun h => h0 (by simpa using h)

end DottedSpace

namespace ArcCalculus.Dots

variable {Obj V : Type*} {S : ArcCalculus Obj V} {F : Type} [Field F] (D : S.Dots F) {A B : Obj}
  {j : ℕ} {b : Bool}

/-- **Half twists of both objects** exchange two dots. -/
theorem value_twist_twist (hs : S.size A = S.size B) (hj : j + 2 ≤ 2 * S.size A) :
    (D.value (S.twist j b A) (S.twist j b B)).IsSame
      ((D.value A B).relabel (Equiv.swap j (j + 1)) 1) 0 :=
  (D.value_twist hs hj).of_relabel_left (Equiv.swap_mul_self _ _)

/-- **A half twist goes to the other side**, in the other direction. -/
theorem value_twist_right (hs : S.size A = S.size B) (hj : j + 2 ≤ 2 * S.size A) :
    (D.value A (S.twist j b B)).IsSame
      ((D.value (S.twist j (!b) A) B).relabel (Equiv.swap j (j + 1)) 1) 0 := by
  have h := D.value_twist_twist (b := b) (A := S.twist j (!b) A) (B := B) (by simpa using hs)
    (by simpa using hj)
  have h1 := S.twist_not (b := !b) hj
  rw [Bool.not_not] at h1
  rwa [h1] at h

end ArcCalculus.Dots

end SeidelSmith
