/-
The stable tangles of composites, identities and Jones–Wenzl idempotents.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LegForks
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopStates.StateTangles
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.Export.Skein.StableRecursion
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DiagramReading
import Canon.Lemmas.TemperleyLieb.FusionStep

/-!
# Stable tangles of morphisms

A composite of morphisms has the product of their stable tangles as its stable tangle, and strands
on the right are not seen.  So the projections of stable tangles, which obey Wenzl's recursion, are
the stable tangles of the Jones–Wenzl idempotents.

## Main results

* `FurtherTheorems.GraphLikeBasis.stableOf_comp`, `FurtherTheorems.GraphLikeBasis.stableOf_id`
* `FurtherTheorems.GraphLikeBasis.stableOf_mul_sh`: two endomorphisms side by side.
* `FurtherTheorems.GraphLikeBasis.projection_eq_stableOf`
-/

open CategoryTheory Canon
open TemperleyLiebB (Diagram)

namespace FurtherTheorems.GraphLikeBasis

section Field

variable {K : Type*} [Field K] {δ : K} {n m p : ℕ}

/-- A composite is a product, the first factor on the right. -/
theorem stableOf_comp (f : TLCat.of δ n ⟶ TLCat.of δ m) (g : TLCat.of δ m ⟶ TLCat.of δ p) :
    TL.stableOf (f ≫ g) = TL.stableOf g * TL.stableOf f := by
  induction f using hom_induction with
  | zero => simp
  | add f f' hf hf' => rw [Preadditive.add_comp, map_add, map_add, hf, hf', mul_add]
  | smul r D =>
    induction g using hom_induction with
    | zero => simp
    | add g g' hg hg' => rw [Preadditive.comp_add, map_add, map_add, hg, hg', add_mul]
    | smul s E =>
      have h := BHMVPlanar.stableOf_comp_diagram δ D E 0 0
      simp only [zero_add, pow_zero, one_smul] at h
      rw [Linear.smul_comp, Linear.comp_smul, diagram_comp, map_smul, map_smul, map_smul,
        map_smul, map_smul, h, smul_mul_smul_comm, smul_smul, mul_comm r s]

/-- Vertical strands are the unit. -/
theorem stableOf_id (n : ℕ) : TL.stableOf (𝟙 (TLCat.of δ n)) = 1 := by
  obtain ⟨f, -, hf⟩ := TL.one_mem_stableIntegralHoms (R := (⊤ : Subring K)) (δ := δ) n
  replace hf : TL.stableOf f = 1 := hf
  have h := stableOf_comp f (𝟙 (TLCat.of δ n))
  rwa [Category.comp_id, hf, mul_one, eq_comm] at h

/-- Strands on the right are not seen. -/
theorem stableOf_tensorHom_id (f : TLCat.of δ n ⟶ TLCat.of δ m) (k : ℕ) :
    TL.stableOf (TL.tensorHom δ f (𝟙 (TLCat.of δ k))) = TL.stableOf f := by
  rw [TL.stableOf_tensorHom, stableOf_id, map_one, one_mul]

/-- Strands on the left are a shift. -/
theorem stableOf_id_tensorHom (f : TLCat.of δ n ⟶ TLCat.of δ m) (k : ℕ) :
    TL.stableOf (TL.tensorHom δ (𝟙 (TLCat.of δ k)) f) =
      (TL.stableStrands δ).sh k (TL.stableOf f) := by
  rw [TL.stableOf_tensorHom, stableOf_id, mul_one]

/-- An endomorphism beside a morphism, the left one applied last. -/
theorem stableOf_mul_sh (f : TLCat.of δ n ⟶ TLCat.of δ n) (g : TLCat.of δ m ⟶ TLCat.of δ p) :
    TL.stableOf f * (TL.stableStrands δ).sh n (TL.stableOf g) =
      TL.stableOf (TL.tensorHom δ f g) := by
  rw [← stableOf_id_tensorHom, ← stableOf_tensorHom_id f p, ← stableOf_comp,
    tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]

/-- The last generator is the shifted turnback. -/
theorem stableOf_reading_gen (n : ℕ)
    {e : TemperleyLiebB.TLCat.obj K δ (n + 2) ⟶ TemperleyLiebB.TLCat.obj K δ (n + 2)}
    (he : e = TemperleyLiebB.TL.gen K δ n (Nat.lt_succ_self (n + 1))) :
    TL.stableOf (reading δ (n + 2) (n + 2) e) =
      (TL.stableStrands δ).sh n ((TL.stableStrands δ).cup * (TL.stableStrands δ).cap) := by
  have hside {m p : ℕ} (D : Diagram m p) {N : PlanarMatching m p}
      (hN : D = Diagram.toMatching.symm N) :
      TL.stableOf (TL.diagram δ (Diagram.toMatching ((Diagram.id n).tensor D))) =
        (TL.stableStrands δ).sh n (TL.stableOf (TL.diagram δ N)) := by
    rw [toMatching_tensor, hN, Equiv.apply_symm_apply, Diagram.toMatching_id, ← tensorHom_diagram]
    exact stableOf_id_tensorHom _ n
  have h := diagram_comp (δ := δ) (Diagram.toMatching ((Diagram.id n).tensor Diagram.cap))
    (Diagram.toMatching ((Diagram.id n).tensor Diagram.cup))
  rw [Diagram.loopCount_toMatching, ← Diagram.toMatching_comp, Diagram.id_tensor_cap_loops_cup,
    Diagram.id_tensor_cap_comp_cup, pow_zero, ← reading_single _ 1 he] at h
  rw [← h, stableOf_comp,
    hside Diagram.cap (N := PlanarMatching.nestedCap 1) (Subtype.ext (by decide)),
    hside Diagram.cup (N := PlanarMatching.nestedCup 1) (Subtype.ext (by decide)), ← map_mul]
  rfl

end Field

/-- The projections of stable tangles are the Jones–Wenzl idempotents, as far as the Chebyshev
values below are not zero. -/
theorem projection_eq_stableOf {K : Type} [Field K] {δ : K} {q : Kˣ} {n : ℕ} (hδ : δ = -qInt q 2)
    (hu : ∀ j, j < n → (Polynomial.Chebyshev.S K j).eval δ ≠ 0) :
    (TL.stableStrands δ).projection q n = TL.stableOf (TL.jonesWenzl δ n).asHom := by
  have hq : ∀ n : ℤ, qInt q n = QuantumGroup.qInt q n := QuantumGroup.otherQInt_eq q
  refine (Export.eq_map_jonesWenzl_of_recursion q (by rw [hδ, hq])
    (fun n => TL.stableOf ∘ₗ (reading δ n n).toLinearMap) _ _
    (fun n => (congrArg TL.stableOf (reading_id n)).trans (stableOf_id n))
    (fun n x y => (congrArg TL.stableOf (reading_comp _ _)).trans (stableOf_comp _ _))
    (fun n x => (congrArg TL.stableOf ((reading_tensorHom x _).trans
      (congrArg (TL.tensorHom δ _) (reading_id 1)))).trans (stableOf_tensorHom_id _ 1))
    (fun n => stableOf_reading_gen n rfl) rfl ?_ (fun n => ?_) n).trans
      (congrArg TL.stableOf (reading_jonesWenzl (fun j hj => (hu j hj).isUnit) rfl))
  · simp [StrandShift.projection, hq]
  · rw [StrandShift.projection, hq, hq, Ring.inverse_eq_inv', div_eq_mul_inv, Nat.add_sub_cancel]

end FurtherTheorems.GraphLikeBasis
