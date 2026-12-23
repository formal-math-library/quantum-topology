/-
Blanchet's category with direct sums is the Verlinde category.
-/
import Canon.Lemmas.Homfly.SUNSkein.ColumnImage
import Canon.Lemmas.Homfly.SUNSkein.Descent
import Canon.Lemmas.TensorCat.AdditiveExtension
import Canon.Lemmas.TensorCat.RibbonTracePairing
import Canon.Lemmas.VerlindeSL.ModularTransport
import Canon.Lemmas.VerlindeSL.SkeinFunctorFull

/-!
# `H^{N,K}` with direct sums is the Verlinde category

* `Homfly.SUNSkeinCategory.exists_verlindeEquivalence`: a braided equivalence of the category
  `H^{N,K}` with direct sums and the Verlinde category of `SL_N` at `q = s` that preserves the
  twists and carries the Young objects to the simple objects, the column with `N` cells to the
  unit object and the box to the vector object.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory KazhdanWenzl YoungDiagram VerlindeSL

noncomputable section

namespace Homfly.SUNSkeinCategory

/-- **`H^{N,K}` with direct sums is the Verlinde category.** -/
theorem exists_verlindeEquivalence {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) {x s : ℂˣ}
    (hx : IsPrimitiveRoot (x : ℂ) (2 * N * (N + K))) (hc : (x : ℂ) ^ N * (s : ℂ) = 1)
    [hR : RightRigidCategory (Ver s N).1] :
    letI := Ver.braided hc
    ∃ P : PieriSystem ℂ (Ver.vectorObj s N) (Alc N (N + K)) (Alc.edge N (N + K)),
      P.IsCyclicType N (Alc.colLabel N (N + K) (show N < N + K by omega) le_rfl) ∧
      (∀ m μ (p : PieriPath (Alc.edge N (N + K)) m μ),
        P.proj m μ p ≫ P.incl m μ p = Ver.wordEnd s N m (alcoveIdem s N (N + K) m μ p)) ∧
      ∃ (F : TensorCat.additiveCompletion (SUNSkeinCategory ℂ N x s) ⥤ (Ver s N).1)
        (_ : F.Braided), F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧
        TensorCat.PreservesTwist F (TensorCat.additiveTwist (twist x s)) (Ver.twist hc) ∧
        (∀ μ (h : μ ∈ admissible N K), Nonempty
          (F.obj ((TensorCat.additiveCompletion.embedding _).obj (young x s μ)) ≅
            Ver.reducedObj P ⟨μ, mem_reduced_of_admissible h⟩)) ∧
        (∀ μ : YoungDiagram, μ.colLen 1 = 0 → μ.colLen 0 = N → Nonempty
          (F.obj ((TensorCat.additiveCompletion.embedding _).obj (young x s μ)) ≅ 𝟙_ _)) ∧
        ∀ μ : YoungDiagram, μ.colLen 1 = 0 → μ.cells.card = 1 → Nonempty
          (F.obj ((TensorCat.additiveCompletion.embedding _).obj (young x s μ)) ≅
            Ver.vectorObj s N) := by
  let _ := Ver.braided hc
  have hnl : N < N + K := by omega
  have hq : (s : ℂ) = ((x : ℂ) ^ N)⁻¹ := eq_inv_of_mul_eq_one_right hc
  have hl : orderOf (s ^ 2) = N + K :=
    orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx hq
  have hF : TensorCat.IsFusion ℂ (Ver s N).1 := Ver.isFusion s N hN (by omega)
  have := Ver.isIdempotentComplete s N
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts ℂ (Ver s N).1
  obtain ⟨P, hP, hidem, -⟩ := Ver.exists_alcovePieri_idem s N hN hl hnl
  obtain ⟨G, hGb, hGa, hGl, hGt, ⟨e⟩⟩ := Ver.exists_couponSkeinFunctor hc hN (by omega) hR
  have : G.Full :=
    ⟨fun {A B} => Ver.map_surjective_of_braided hc hN (by omega) G e A B⟩
  obtain ⟨H, hHb, hHa, hHl, hHf, hHF, hHt, hHy⟩ :=
    SUNSkeinCategory.exists_lift x s (by omega) G hGt
      (fun h => (hF.unit_end.1.ne (one_ne_zero (α := ℂ))) (by
        rw [map_one, map_zero]; exact h))
      (fun f hf => by
        by_contra h0
        obtain ⟨g, hg⟩ := TensorCat.exists_ribbonTrace_comp_ne_zero ℂ (Ver.twist hc) h0
        exact hg (hf g))
  obtain ⟨F, hFb, hFa, hFl, hFF, hFt, hFfull, hFe⟩ :=
    TensorCat.exists_additiveExtension_iso H hHt
  have := hFfull hHf
  have key : ∀ (μ : YoungDiagram) (_ : μ ∈ completionLabels s)
      (_ : youngMorphism x s (CouponSkeinCategory.obj (k := ℂ) (N := N) x s [false]) μ ≫
          youngMorphism x s (CouponSkeinCategory.obj (k := ℂ) (N := N) x s [false]) μ =
        youngMorphism x s (CouponSkeinCategory.obj (k := ℂ) (N := N) x s [false]) μ)
      (W : (Ver s N).1)
      (i : W ⟶ G.obj (BraidRep.tensorPow (CouponSkeinCategory.obj x s [false]) μ.cells.card))
      (r : G.obj (BraidRep.tensorPow (CouponSkeinCategory.obj x s [false]) μ.cells.card) ⟶ W),
      i ≫ r = 𝟙 _ → r ≫ i = G.map (youngMorphism x s (CouponSkeinCategory.obj x s [false]) μ) →
      Nonempty (F.obj ((TensorCat.additiveCompletion.embedding _).obj (young x s μ)) ≅ W) := by
    intro μ hm hμ W i r hir hri
    obtain ⟨i', r', hir', hri'⟩ := hHy μ hm hμ
    exact ⟨(hFe _).some ≪≫
      { hom := i' ≫ r
        inv := i ≫ r'
        hom_inv_id := by
          rw [Category.assoc, ← Category.assoc r i, hri, ← hri', Category.assoc,
            reassoc_of% hir', hir']
        inv_hom_id := by
          rw [Category.assoc, ← Category.assoc r' i', hri', ← hri, Category.assoc,
            reassoc_of% hir, hir] }⟩
  have hV : ∀ μ (h : μ ∈ admissible N K), Nonempty
      (F.obj ((TensorCat.additiveCompletion.embedding _).obj (young x s μ)) ≅
        Ver.reducedObj P ⟨μ, mem_reduced_of_admissible h⟩) := fun μ h => by
    obtain ⟨hidem', i, r, hir, hri⟩ :=
      CouponSkeinCategory.exists_retract_map_youngMorphism hc hN hl (by omega) P hidem G e
        ⟨μ, mem_reduced_of_admissible h⟩
    exact key μ
      (mem_completionLabels_of_reduced hl h.2 (by rw [Nat.add_sub_cancel_left]; exact h.1))
      hidem' _ i r hir hri
  refine ⟨P, hP, hidem, F, hFb, hFa, hFl, ?_, hFt, hV, fun μ h₁ h₂ => ?_, fun μ h₁ h₂ => ?_⟩
  · have : F.EssSurj := ⟨fun Z => by
      obtain ⟨-, -, hdec, -⟩ := Ver.reducedObj_spec hN hl hnl hc hR hP hidem
      obtain ⟨m, S, b, ⟨hb⟩, ⟨f⟩⟩ := hdec Z
      have hmem : ∀ i, (S i).1 ∈ admissible N K := fun i =>
        ⟨(S i).2.2.trans (Nat.add_sub_cancel_left N K).le, (S i).2.1⟩
      exact ⟨⨁ fun i => (TensorCat.additiveCompletion.embedding _).obj (young x s (S i).1),
        ⟨F.mapBiproduct _ ≪≫ biproduct.mapIso (fun i => (hV _ (hmem i)).some) ≪≫
          (biproduct.uniqueUpToIso _ hb).symm ≪≫ f.symm⟩⟩⟩
    exact { }
  · obtain ⟨hidem', i, r, hir, hri⟩ :=
      CouponSkeinCategory.exists_retract_map_column hc hN (by omega) h₁ h₂ G e
    exact key μ (mem_completionLabels_of_column hl h₁ (by omega)) hidem' _ i r hir hri
  · have hy : youngMorphism x s (CouponSkeinCategory.obj (k := ℂ) (N := N) x s [false]) μ =
        𝟙 _ := by
      rw [youngMorphism_of_column x s _ h₁]
      have h1 : ∀ (j : ℕ), j = 1 → antisymmetriser x s
          (CouponSkeinCategory.obj (k := ℂ) (N := N) x s [false]) j = 𝟙 _ := by
        rintro _ rfl
        rw [antisymmetriser, Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1)),
          @Subsingleton.elim _ (Braid.BraidGroup.subsingleton_of_le_one le_rfl)
            (Hecke.positivePermBraid _) 1, Garside.Perm.invCount_one, pow_zero,
          ← MonoidAlgebra.one_def, map_one]
        simp [QuantumGroup.qFactorial, QuantumGroup.qInt]
        exact one_smul ℂ _
      exact h1 _ h₂
    obtain ⟨f⟩ : Nonempty (G.obj (BraidRep.tensorPow (CouponSkeinCategory.obj x s [false])
        μ.cells.card) ≅ Ver.vectorObj s N) :=
      ⟨powImageIso G e μ.cells.card ≪≫ eqToIso (congrArg _ h₂) ≪≫ ρ_ _⟩
    refine key μ (mem_completionLabels_of_card_le_one h₂.le) (by rw [hy, Category.id_comp])
      _ f.inv f.hom f.inv_hom_id ?_
    rw [hy, G.map_id, f.hom_inv_id]

end Homfly.SUNSkeinCategory

end
