/-
The big cell of a simply connected group with a given Lie algebra.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.DecompositionOfTriples
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.Basic
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.RootTangent
import Canon.Lemmas.FurtherProofs.VerlindeGroup.RootDatum
import Canon.Lemmas.FurtherProofs.VerlindeLoops.Basic
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The big cell

A connected group `Spec B` whose Lie algebra is a semisimple Lie algebra `L`, with a torus whose
cocharacters are the integral combinations of the coroots of a Cartan subalgebra of `L`, has a big
cell for the simply connected root datum of `L`.

## Main results

* `FurtherProofs.VerlindeRow.exists_cellDatum`.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling HopfAlgebra

namespace FurtherProofs.VerlindeRow

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
  (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
  (b : (rootSystem H).Base) {N : ℕ} (e : Fin N ≃ ↥b.support)

/-- The element of the Cartan subalgebra on which the integral weights take the values of `l`. -/
def cartanOfCharacter (l : (Fin N → ℤ) →+ ℂ) : H :=
  ∑ i, l (Pi.single i 1) • ((rootSystem H).coroot (e i : H.root) : H)

/-- The vectors of a root are the multiples of one of them. -/
theorem exists_smul_eq_of_mem_rootSpace {α : LieModule.Weight ℂ H L}
    (hα : α.IsNonZero) {x v : L} (hx : x ∈ rootSpace H α) (h0 : x ≠ 0) (hv : v ∈ rootSpace H α) :
    ∃ c : ℂ, c • x = v := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ⟨x, hx⟩ (by simpa using h0)).1
    (finrank_rootSpace_eq_one α hα) ⟨v, hv⟩
  exact ⟨c, congrArg Subtype.val hc⟩

/-- **The big cell** of a group with a semisimple Lie algebra and a simply connected torus. -/
theorem exists_cellDatum {B : Type} [CommRing B] [HopfAlgebra ℂ B] [Algebra.FiniteType ℂ B]
    [ConnectedSpace (PrimeSpectrum B)] (η : L ≃ₗ⁅ℂ⁆ PointDerivation ℂ B)
    (τ : B →ₐc[ℂ] AddMonoidAlgebra ℂ (Fin N → ℤ)) (hτ : Function.Surjective τ)
    (hη : ∀ i, torusLie τ ((Int.castAddHom ℂ).comp (Pi.evalAddMonoidHom _ i)) =
      η ((rootSystem H).coroot (e i : H.root) : H)) :
    ∃ D : CellDatum ℂ B H.root (Fin N → ℤ) (Fin N → ℤ),
      Submodule.span ℤ (Set.range D.P.coroot) = ⊤ ∧
      ∀ a, η.symm (D.rootVector a) ∈
        rootSpace H (((a : H.root) : LieModule.Weight ℂ H L) : H → ℂ) := by
  obtain ⟨R, hroot, hcoroot, hsimple, hdot, b', -⟩ := b.exists_rootDatum e
  have hsum : ∀ l : (Fin N → ℤ) →+ ℂ, ∀ x, l x = ∑ i, l (Pi.single i 1) * x i := fun l x => by
    conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Pi.single i (x i) = x i • (Pi.single i 1 : Fin N → ℤ) by ext; simp [Pi.single_apply],
      map_zsmul, zsmul_eq_mul, mul_comm]
  have htor : ∀ l, torusLie τ l = η (cartanOfCharacter H b e l : H) := fun l => by
    have hl : l = ∑ i, l (Pi.single i 1) •
        (Int.castAddHom ℂ).comp (Pi.evalAddMonoidHom (fun _ => ℤ) i) :=
      AddMonoidHom.ext fun x => by
        simp [hsum l x]
    conv_lhs => rw [← torusLieHom_apply, hl, map_sum]
    simp only [map_smul, torusLieHom_apply, hη]
    simp [cartanOfCharacter]
  have hval : ∀ (l : (Fin N → ℤ) →+ ℂ) (a : H.root),
      (a : LieModule.Weight ℂ H L) (cartanOfCharacter H b e l) = l (R.root a) := fun l a => by
    rw [hsum l, cartanOfCharacter, ← LieModule.Weight.toLinear_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hroot, rootSystem_pairing_apply, rootSystem_coroot_apply]
    rfl
  have hsurj : ∀ x : H, ∃ l, cartanOfCharacter H b e l = x := fun x => by
    let B := b.toCoweightBasis.reindex e.symm
    refine ⟨∑ i, B.repr x i • (Int.castAddHom ℂ).comp (Pi.evalAddMonoidHom (fun _ => ℤ) i), ?_⟩
    conv_rhs => rw [← B.sum_repr x]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    · simp [Pi.single_apply]
    · simp [B]
  -- the root spaces
  have hmem : ∀ (a : H.root) (v : PointDerivation ℂ B),
      (∀ l, ⁅torusLie τ l, v⁆ = l (R.root a) • v) →
      η.symm v ∈ rootSpace H ((a : LieModule.Weight ℂ H L) : H → ℂ) := fun a v hv => by
    refine LieModule.weightSpace_le_genWeightSpace L _
      ((LieModule.mem_weightSpace _ _).2 fun x => ?_)
    obtain ⟨l, rfl⟩ := hsurj x
    have h := congrArg η.symm (hv l)
    rw [htor, map_smul, LieEquiv.map_lie, LieEquiv.symm_apply_apply] at h
    rw [hval]
    exact h
  have hlie : ∀ (χ : H → ℂ) (x : L), x ∈ rootSpace H χ → ∀ l,
      ⁅torusLie τ l, η x⁆ = χ (cartanOfCharacter H b e l) • η x := fun χ x hx l => by
    rw [htor, ← LieEquiv.map_lie, ← map_smul, ← lie_eq_smul_of_mem_rootSpace hx]
    rfl
  have hne : ∀ a : H.root, (a : LieModule.Weight ℂ H L).IsNonZero := fun a =>
    (Finset.mem_filter.1 a.2).2
  choose h x y ht hx hy using fun a : H.root => exists_isSl2Triple_of_weight_isNonZero (hne a)
  have hF : Nonempty (RootDecomposition τ R) := by
    refine RootDecomposition.nonempty_of_triples hτ (fun a => η (x a)) (fun a => η (y a))
      (fun a => ?_) (fun a => ?_) (fun a l => ?_) (fun a l => ?_) (fun a => ?_)
      (fun a v hv => ?_) ?_
    · simpa using (ht a).e_ne_zero
    · simpa using (ht a).f_ne_zero
    · rw [hlie _ _ (hx a), hval]
    · rw [hlie _ _ (hy a), map_neg, ← hval]
      rfl
    · rw [← LieEquiv.map_lie, (ht a).lie_e_f, (ht a).h_eq_coroot (hne a) (hx a) (hy a), htor,
        ← rootSystem_coroot_apply, ← hcoroot a, cartanOfCharacter]
      refine congrArg (fun z : H => η (z : L)) (Finset.sum_congr rfl fun i _ => ?_)
      have h1 : R.coroot' a (Pi.single i 1) = R.coroot a i :=
        (hdot _ _).trans (by simp [Pi.single_apply])
      rw [← Int.cast_smul_eq_zsmul ℂ, corootMap_apply, h1]
    · obtain ⟨c, hc⟩ := exists_smul_eq_of_mem_rootSpace H (hne a) (hx a) (ht a).e_ne_zero
        (hmem a v hv)
      refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
      rw [← map_smul, hc, LieEquiv.apply_symm_apply]
    · refine eq_top_iff.2 fun v _ => ?_
      let W := (LinearMap.range (torusLieHom τ) ⊔
        Submodule.span ℂ (Set.range fun a => η (x a))).comap (η : L →ₗ[ℂ] PointDerivation ℂ B)
      have hW : ⊤ ≤ W := by
        rw [← LieSubmodule.top_toSubmodule (R := ℂ) (L := H), ← cartan_sup_iSup_rootSpace_eq_top,
          LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule]
        refine sup_le (fun z hz => ?_) (iSup_le fun α => ?_)
        · obtain ⟨l, hl⟩ := hsurj ⟨z, hz⟩
          refine Submodule.mem_sup_left ⟨l, ?_⟩
          rw [torusLieHom_apply, htor, hl]
          rfl
        · rw [LieSubmodule.iSup_toSubmodule]
          refine iSup_le fun hα z hz => Submodule.mem_sup_right ?_
          let a : H.root := ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, hα⟩⟩
          obtain ⟨c, rfl⟩ := exists_smul_eq_of_mem_rootSpace H hα (hx a) (ht a).e_ne_zero hz
          rw [LinearMap.map_smul]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨a, rfl⟩)
      simpa [W] using hW (Submodule.mem_top (x := η.symm v))
  obtain ⟨F⟩ := hF
  obtain ⟨G, hGR, hGτ⟩ := F.exists_splitReductiveGroup b'
  obtain ⟨D, hDP, hDτ⟩ := G.exists_cellDatum
  refine ⟨D, ?_, fun a => hmem a _ fun l => ?_⟩
  · rw [hDP, hGR, eq_top_iff, ← (Pi.basisFun ℤ (Fin N)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨e i, by rw [hsimple, Pi.basisFun_apply]⟩
  · have h := (D.isRootHom a).lie_torusLie (ξ := D.rootVector a) (fun f => rfl) l
    rwa [hDτ, hGτ, hDP, hGR] at h

end FurtherProofs.VerlindeRow
