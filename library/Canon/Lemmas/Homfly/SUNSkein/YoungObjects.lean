/-
Morphisms, duals and the determinant object among the Young objects of Blanchet's category.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding
import Canon.Lemmas.Homfly.SUNSkein.VerlindeEquivalence
import Canon.Lemmas.TensorCat.FullyFaithfulTransport

/-!
# The Young objects of `H^{N,K}`

Let `x` be a primitive `2N(N+K)`-th root of unity and `s = x ^ (-N)`, and let `μ`, `ν` be diagrams
of `Γ_{N,K}`.

* `Homfly.SUNSkeinCategory.young_hom_eq_zero`: there is no non-zero morphism between the objects
  of two different diagrams.
* `Homfly.SUNSkeinCategory.exists_smul_id_young`: the object of a diagram has only scalar
  endomorphisms.
* `Homfly.SUNSkeinCategory.nonempty_dual_young_iso`: the dual of the object of `μ` is that of
  `μ†`.
* `Homfly.SUNSkeinCategory.nonempty_young_column_iso_unit`: the column with `N` cells gives the
  unit object.
* `Homfly.SUNSkeinCategory.dominates_young`: every morphism is a combination of morphisms through
  the objects of the diagrams, so adjoining all idempotents adds nothing to their completion.
-/

open CategoryTheory MonoidalCategory KazhdanWenzl YoungDiagram VerlindeSL

noncomputable section

namespace Homfly.SUNSkeinCategory

variable {N K : ℕ} {x s : ℂˣ}

/-- The Young objects under a fully faithful braided functor to the Verlinde category. -/
theorem exists_verlindeEmbedding (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) :
    ∃ (hc : (x : ℂ) ^ N * (s : ℂ) = 1) (_ : RightRigidCategory (Ver s N).1)
      (P : PieriSystem ℂ (Ver.vectorObj s N) (Alc N (N + K)) (Alc.edge N (N + K))),
      letI := Ver.braided hc
      P.IsCyclicType N (Alc.colLabel N (N + K) (show N < N + K by omega) le_rfl) ∧
      (∀ m μ (p : PieriPath (Alc.edge N (N + K)) m μ),
        P.proj m μ p ≫ P.incl m μ p = Ver.wordEnd s N m (alcoveIdem s N (N + K) m μ p)) ∧
      ∃ (H : SUNSkeinCategory ℂ N x s ⥤ (Ver s N).1) (_ : H.Braided), H.Additive ∧
        H.Linear ℂ ∧ H.Full ∧ H.Faithful ∧
        (∀ μ (h : μ ∈ admissible N K), Nonempty (H.obj (young x s μ) ≅
          Ver.reducedObj P ⟨μ, mem_reduced_of_admissible h⟩)) ∧
        ∀ μ : YoungDiagram, μ.colLen 1 = 0 → μ.colLen 0 = N →
          Nonempty (H.obj (young x s μ) ≅ 𝟙_ (Ver s N).1) := by
  have hx' : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K)) := IsPrimitiveRoot.coe_units_iff.2 hx
  have hc : (x : ℂ) ^ N * (s : ℂ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hxs, Units.inv_mul]
  have hF : TensorCat.IsFusion ℂ (Ver s N).1 := by
    have hl : orderOf (s ^ 2) = N + K :=
      orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx'
        (eq_inv_of_mul_eq_one_right hc)
    exact Ver.isFusion s N hN (by omega)
  obtain ⟨hR⟩ := hF.toIsMultitensor.rigid
  let _ := Ver.braided hc
  let _ : RightRigidCategory (Ver s N).1 := hR.toRightRigidCategory
  obtain ⟨P, hP, hidem, F, hFb, hFa, hFl, hFe, -, hV, hcol, -⟩ :=
    exists_verlindeEquivalence hN hK hx' hc
  let E : SUNSkeinCategory ℂ N x s ⥤
      TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s) :=
    TensorCat.additiveCompletion.embedding _
  let _ : E.Braided := Mat_.embeddingBraided (C := (SUNSkeinCategory ℂ N x s).carrier)
  have : E.Full := inferInstanceAs (Mat_.embedding _).Full
  have : E.Faithful := inferInstanceAs (Mat_.embedding _).Faithful
  have : E.Additive := inferInstanceAs (Mat_.embedding _).Additive
  have : E.Linear ℂ := { map_smul := fun _ _ => Mat_.hom_ext _ _ fun _ _ => rfl }
  exact ⟨hc, hR.toRightRigidCategory, P, hP, hidem, E ⋙ F, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, hV, hcol⟩

/-- **There is no non-zero morphism between the objects of two different diagrams.** -/
theorem young_hom_eq_zero (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) {μ ν : YoungDiagram}
    (hμ : μ ∈ admissible N K) (hν : ν ∈ admissible N K) (hne : μ ≠ ν)
    (f : young (k := ℂ) (N := N) x s μ ⟶ young (k := ℂ) (N := N) x s ν) : f = 0 := by
  obtain ⟨hc, hR, P, hP, hidem, H, hHb, hHa, hHl, hHf, hHF, hV, -⟩ :=
    exists_verlindeEmbedding hN hK hxs hx
  have hl : orderOf (s ^ 2) = N + K := orderOf_sq_of_isPrimitiveRoot (by omega) (by omega)
    (IsPrimitiveRoot.coe_units_iff.2 hx) (eq_inv_of_mul_eq_one_right hc)
  obtain ⟨hsimple, hinj, -, -⟩ := Ver.reducedObj_spec hN hl (by omega) hc hR hP hidem
  obtain ⟨a⟩ := hV μ hμ
  obtain ⟨b⟩ := hV ν hν
  have := hsimple ⟨μ, mem_reduced_of_admissible hμ⟩
  have := hsimple ⟨ν, mem_reduced_of_admissible hν⟩
  have := Simple.of_iso a
  have := Simple.of_iso b
  have hF : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
  have := TensorCat.IsLocallyFinite.hasKernels ℂ (Ver s N).1
  by_contra h0
  have : IsIso (H.map f) := isIso_of_hom_simple fun h =>
    h0 (H.map_injective (by rw [h, H.map_zero]))
  exact hne (congrArg Subtype.val (hinj _ _ ⟨a.symm ≪≫ asIso (H.map f) ≪≫ b⟩))

/-- **The object of a diagram has only scalar endomorphisms**, and is not zero. -/
theorem exists_smul_id_young (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) {μ : YoungDiagram} (hμ : μ ∈ admissible N K) :
    𝟙 (young (k := ℂ) (N := N) x s μ) ≠ 0 ∧
      ∀ f : young (k := ℂ) (N := N) x s μ ⟶ young (k := ℂ) (N := N) x s μ,
        ∃ c : ℂ, f = c • 𝟙 (young (k := ℂ) (N := N) x s μ) := by
  obtain ⟨hc, hR, P, hP, hidem, H, hHb, hHa, hHl, hHf, hHF, hV, -⟩ :=
    exists_verlindeEmbedding hN hK hxs hx
  have hl : orderOf (s ^ 2) = N + K := orderOf_sq_of_isPrimitiveRoot (by omega) (by omega)
    (IsPrimitiveRoot.coe_units_iff.2 hx) (eq_inv_of_mul_eq_one_right hc)
  obtain ⟨hsimple, -, -, -⟩ := Ver.reducedObj_spec hN hl (by omega) hc hR hP hidem
  have hF : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
  obtain ⟨a⟩ := hV μ hμ
  have := hsimple ⟨μ, mem_reduced_of_admissible hμ⟩
  have := Simple.of_iso a
  refine ⟨fun h => id_nonzero (H.obj (young x s μ)) ?_, fun f => ?_⟩
  · rw [← H.map_id, h, H.map_zero]
  · obtain ⟨c, hc⟩ :=
      (TensorCat.IsLocallyFinite.bijective_algebraMap_end ℂ (H.obj (young x s μ))).2 (H.map f)
    refine ⟨c, H.map_injective ?_⟩
    rw [Functor.map_smul, H.map_id]
    refine hc.symm.trans ?_
    exact Algebra.algebraMap_eq_smul_one (A := End (H.obj (young x s μ))) c

/-- **The dual of the object of `μ` is the object of `μ†`.** -/
theorem nonempty_dual_young_iso (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) {μ : YoungDiagram} (hμ : μ ∈ admissible N K) :
    Nonempty (((young (k := ℂ) (N := N) x s μ)ᘁ : SUNSkeinCategory ℂ N x s) ≅
      young (k := ℂ) (N := N) x s (sunDual N μ)) := by
  obtain ⟨hc, hR, P, hP, hidem, H, hHb, hHa, hHl, hHf, hHF, hV, -⟩ :=
    exists_verlindeEmbedding hN hK hxs hx
  have hl : orderOf (s ^ 2) = N + K := orderOf_sq_of_isPrimitiveRoot (by omega) (by omega)
    (IsPrimitiveRoot.coe_units_iff.2 hx) (eq_inv_of_mul_eq_one_right hc)
  obtain ⟨-, -, -, hdual⟩ := Ver.reducedObj_spec hN hl (by omega) hc hR hP hidem
  have hrot : sunDual N μ ∈ admissible N K :=
    ⟨(rotatedComplement_mem hμ.2).2.trans hμ.1, (rotatedComplement_mem hμ.2).1⟩
  obtain ⟨ν, hν, ⟨e⟩⟩ := hdual ⟨μ, mem_reduced_of_admissible hμ⟩
  exact TensorCat.nonempty_rightDual_iso_of_map H (hV μ hμ).some
    ⟨e ≪≫ eqToIso (congrArg _ (Subtype.ext hν)) ≪≫ (hV _ hrot).some.symm⟩

/-- **The column with `N` cells gives the unit object.** -/
theorem nonempty_young_column_iso_unit (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) {μ : YoungDiagram} (h₁ : μ.colLen 1 = 0)
    (h₂ : μ.colLen 0 = N) :
    Nonempty (young (k := ℂ) (N := N) x s μ ≅ 𝟙_ (SUNSkeinCategory ℂ N x s)) := by
  obtain ⟨hc, hR, P, -, -, H, hHb, -, -, hHf, hHF, -, hcol⟩ :=
    exists_verlindeEmbedding hN hK hxs hx
  exact ⟨H.preimageIso ((hcol μ h₁ h₂).some ≪≫ Functor.Monoidal.εIso H)⟩

/-- **The objects of the diagrams dominate.** -/
theorem dominates_young (hN : 2 ≤ N) (hK : 1 ≤ K) (hxs : x ^ N = s⁻¹)
    (hx : IsPrimitiveRoot x (2 * N * (N + K))) :
    TensorCat.Dominates ℂ fun μ : admissible N K => young (k := ℂ) (N := N) x s μ := by
  obtain ⟨hc, hR, P, hP, hidem, H, hHb, hHa, hHl, hHf, hHF, hV, -⟩ :=
    exists_verlindeEmbedding hN hK hxs hx
  have hl : orderOf (s ^ 2) = N + K := orderOf_sq_of_isPrimitiveRoot (by omega) (by omega)
    (IsPrimitiveRoot.coe_units_iff.2 hx) (eq_inv_of_mul_eq_one_right hc)
  obtain ⟨-, -, hdec, -⟩ := Ver.reducedObj_spec hN hl (by omega) hc hR hP hidem
  have hF : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts ℂ (Ver s N).1
  refine TensorCat.dominates_of_fullyFaithful H _ fun Z => ?_
  obtain ⟨m, S, b, ⟨hb⟩, ⟨e⟩⟩ := hdec Z
  have hmem : ∀ i, (S i).1 ∈ admissible N K := fun i =>
    ⟨(S i).2.2.trans (Nat.add_sub_cancel_left N K).le, (S i).2.1⟩
  exact ⟨m, fun i => ⟨(S i).1, hmem i⟩, Limits.biproduct.bicone _,
    ⟨Limits.biproduct.isBilimit _⟩, ⟨e ≪≫ Limits.biproduct.uniqueUpToIso _ hb ≪≫
      Limits.biproduct.mapIso fun i => (hV _ (hmem i)).some.symm⟩⟩

end Homfly.SUNSkeinCategory

end
