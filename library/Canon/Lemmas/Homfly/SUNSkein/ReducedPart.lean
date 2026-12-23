import Canon.Homfly.SUNReduced
import Canon.Lemmas.Homfly.SUNSkein.YoungObjects
import Canon.Lemmas.StatementNotions.SUNReduced.RowDegree

/-!
# The part of degree zero modulo the rank

At the parameters of level `K` every object of Blanchet's category with direct sums is a direct sum
of the simple objects of the diagrams of `Γ_{N,K}`. It is in the reduced part when all of these have
a multiple of `N` cells.

## Main results

* `Homfly.SUNSkeinCategory.exists_iso_biproduct_young`: the decomposition.
* `Homfly.SUNSkeinCategory.reducedSubcategory_iff`: the objects of the reduced part.
-/

open CategoryTheory CategoryTheory.Limits KazhdanWenzl YoungDiagram VerlindeSL

noncomputable section

namespace Homfly.SUNSkeinCategory

variable {N K : ℕ} {x s : ℂˣ}

/-- **Every object is a direct sum of diagrams of `Γ_{N,K}`.** -/
theorem exists_iso_biproduct_young (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K)))
    (X : (TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s)).carrier) :
    ∃ (n : ℕ) (f : Fin n → admissible N K), Nonempty (X ≅ ⨁ fun i =>
      (TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)).obj
        (young x s (f i).1)) := by
  have hx' : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K)) := IsPrimitiveRoot.coe_units_iff.2 hx
  have hc : (x : ℂ) ^ N * (s : ℂ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hxs, Units.inv_mul]
  have hl : orderOf (s ^ 2) = N + K :=
    orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx' (eq_inv_of_mul_eq_one_right hc)
  have hFV : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
  obtain ⟨hRig⟩ := hFV.rigid
  have hR : RightRigidCategory (Ver s N).1 := hRig.toRightRigidCategory
  let _ := Ver.braided hc
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts ℂ (Ver s N).1
  obtain ⟨P, hP, hidem, F, -, hFa, -, hFe, -, hFy, -⟩ := exists_verlindeEquivalence hN hK hx' hc
  obtain ⟨n, S, b, ⟨hb⟩, ⟨e⟩⟩ := (Ver.reducedObj_spec hN hl (by omega) hc hR hP
    hidem).2.2.1 (F.obj X)
  have hS : ∀ i, (S i).1 ∈ admissible N K := fun i =>
    ⟨(S i).2.2.trans (Nat.add_sub_cancel_left N K).le, (S i).2.1⟩
  exact ⟨n, fun i => ⟨(S i).1, hS i⟩, ⟨F.preimageIso (e ≪≫ biproduct.uniqueUpToIso _ hb ≪≫
    biproduct.mapIso (fun i => (hFy _ (hS i)).some.symm) ≪≫ (F.mapBiproduct _).symm)⟩⟩

/-- **The reduced part consists of the objects of degree zero modulo `N`**: at the parameters of
level `K` an object is in it exactly when every diagram of `Γ_{N,K}` with a non-zero morphism to
the object has a multiple of `N` cells. -/
theorem reducedSubcategory_iff (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K)))
    (X : (TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s)).carrier) :
    reducedSubcategory ℂ N x s X ↔ ∀ μ ∈ admissible N K,
      (∃ g : (TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)).obj
        (young x s μ) ⟶ X, g ≠ 0) → N ∣ μ.cells.card := by
  let E := TensorCat.additiveCompletion.embedding (SUNSkeinCategory ℂ N x s)
  have : E.Full := inferInstanceAs (Mat_.embedding _).Full
  have : E.Faithful := inferInstanceAs (Mat_.embedding _).Faithful
  have : E.Additive := inferInstanceAs (Mat_.embedding _).Additive
  refine (sum_rows_iff_sum_young hN hK hxs hx X).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨n, f, b, ⟨hb⟩, ⟨e⟩⟩ μ hμ ⟨g, hg⟩
    by_contra hd
    refine hg ?_
    rw [← cancel_mono e.inv, zero_comp, ← Category.comp_id (g ≫ e.inv), ← IsBilimit.total hb,
      Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    obtain ⟨g', hg'⟩ := E.map_surjective ((g ≫ e.inv) ≫ b.π i)
    rw [← Category.assoc, ← hg', young_hom_eq_zero hN hK hxs hx hμ (f i).2.1
      (fun h => hd (h ▸ (f i).2.2)) g', E.map_zero, zero_comp]
  · obtain ⟨n, f, ⟨e⟩⟩ := exists_iso_biproduct_young hN hK hxs hx X
    let V := fun i => E.obj (young (k := ℂ) (N := N) x s (f i).1)
    refine ⟨n, fun i => ⟨(f i).1, (f i).2, h _ (f i).2 ⟨biproduct.ι V i ≫ e.inv, fun h0 => ?_⟩⟩,
      biproduct.bicone V, ⟨biproduct.isBilimit V⟩, ⟨e.symm⟩⟩
    have h1 : 𝟙 (V i) = 0 := by
      rw [← biproduct.ι_π_self V i, ← Category.id_comp (biproduct.π V i), ← e.inv_hom_id,
        Category.assoc, reassoc_of% h0, zero_comp]
    exact (exists_smul_id_young hN hK hxs hx (f i).2).1 (E.map_injective (by
      rw [E.map_id, E.map_zero]; exact h1))

end Homfly.SUNSkeinCategory
