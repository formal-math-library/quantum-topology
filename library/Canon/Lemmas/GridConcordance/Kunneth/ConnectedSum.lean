/-
The filtered hat complex of a connected sum is the tensor product of those of the summands.
-/
import Canon.GridConcordance.HatComplex
import Canon.Knot.SphereConnectedSum
import Canon.Lemmas.Grid.TauFunction
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.GridConcordance.Algebra.FilteredModel
import Canon.Lemmas.GridConcordance.Algebra.TensorEquivalence
import Canon.Lemmas.GridConcordance.Hat.Graded
import Canon.Lemmas.GridConcordance.Kunneth.BlockCone
import Canon.Lemmas.GridConcordance.Kunneth.BlockSumPresentation
import Canon.Lemmas.GridConcordance.Kunneth.BlockTensorDiff
import Canon.Lemmas.GridConcordance.Kunneth.GlueGrading
import Canon.Lemmas.GridConcordance.Kunneth.ShiftedRight

/-!
# The hat complexes of connected sums

A connected sum has a diagram that is a block sum with `O`s in the corners.  Its hat complex is
filtered homotopy equivalent to the complex of its block states one degree and one level up, that
complex is the tensor product of the hat complex of the first summand and of the complex of the
block states of the second summand placed at the left edge, and the latter, one degree and one
level up, is equivalent to the hat complex of the second summand.

## Main results

* `GridConcordance.filteredHomotopyEquivalent_hatDiff`: the hat complex in coordinates.
* `GridConcordance.filteredHomotopyEquivalent_blockDiff`: the block states carry the hat complex.
* `GridConcordance.equivalent_tensor_of_isSphereConnectedSum`: the Künneth formula.
-/

open scoped Manifold
open Fin Grid Grid.Diagram Module

namespace GridConcordance

variable {n o k : ℕ}

/-- The hat complex of a knot diagram in the coordinates of its monomial basis. -/
theorem filteredHomotopyEquivalent_hatDiff (G : Diagram n) (i : Fin n)
    (hG : ∀ j j', G.comp j = G.comp j') :
    FilteredHomotopyEquivalent (hatGrading G i) (hatFiltration G i) (hatDifferential G i)
      (degreePiece fun p : HatIndex i => hatDegree G p.1)
      (levelPiece fun p : HatIndex i => hatLevel G p.1) (hatDiff G i) := by
  refine FilteredHomotopyEquivalent.of_linearEquiv
    ((gradedFiltered_hat G i hG).isComplex (exists_hatFiltration_eq_top G i hG)) (hatBasis i).repr
    (fun d v hv => ?_) (fun d v hv => ?_) (fun m v hv => ?_) (fun m v hv => ?_)
    (hatBasis_repr_differential G i)
  · rw [hatGrading_eq_span,
      Basis.mem_span_image] at hv
    exact (Finsupp.mem_supported _ _).2 hv
  · rw [hatGrading_eq_span, Basis.mem_span_image,
      LinearEquiv.apply_symm_apply]
    exact (Finsupp.mem_supported _ _).1 hv
  · rw [level_eq_span_hatBasis G i hG, Basis.mem_span_image] at hv
    exact (Finsupp.mem_supported _ _).2 hv
  · rw [level_eq_span_hatBasis G i hG, Basis.mem_span_image,
      LinearEquiv.apply_symm_apply]
    exact (Finsupp.mem_supported _ _).1 hv

/-- A map carries combinations of some generators to combinations of others if its coefficients
do. -/
theorem map_mem_supported_of_forall {α β : Type*} {f : (α →₀ ZMod 2) →ₗ[ZMod 2] β →₀ ZMod 2}
    {S : Set α} {T : Set β} (h : ∀ a b, f (Finsupp.single a 1) b ≠ 0 → a ∈ S → b ∈ T)
    {x : α →₀ ZMod 2} (hx : x ∈ Finsupp.supported (ZMod 2) (ZMod 2) S) :
    f x ∈ Finsupp.supported (ZMod 2) (ZMod 2) T :=
  map_mem_of_forall_single f
    (fun a ha => (Finsupp.mem_supported _ _).2 fun b hb =>
      h a b (Finsupp.mem_support_iff.1 hb) ha) hx

/-- The complex of the block states, one degree and one level up, is a filtered chain complex. -/
theorem isComplex_blockDiff {G : Diagram (o + 1 + k)} (hG : (swapMarks G).IsInsertion) :
    FilteredHomotopyEquivalent.IsComplex
      (degreePiece fun p : BlockIndex o k => hatDegree G p.1 + 1)
      (levelPiece fun p : BlockIndex o k => hatLevel G p.1 + 1) (blockDiff G) := by
  refine FilteredHomotopyEquivalent.IsComplex.of_supported (fun p q hq => ?_)
    (fun p => (blockDiff_spec hG _).1) ?_
  · have h : gensDiff G (Finsupp.single p.1 1) q.1 ≠ 0 := by
      rw [← restrictDiff_single_apply G Subtype.val Subtype.val Subtype.val_injective]
      exact Finsupp.mem_support_iff.1 hq
    have := hatDegree_hatLevel_of_rectOp_ne_zero h
    omega
  · obtain ⟨B, hB⟩ := exists_hatLevel_le G (castAdd k (last o))
    refine ⟨B + 1, fun p => ?_⟩
    have : hatLevel G p.1 ≤ B := hB ⟨p.1, p.2.2.1⟩
    omega

/-- **The block states carry the hat complex**, one degree and one level up. -/
theorem filteredHomotopyEquivalent_blockDiff {G : Diagram (o + 1 + k)}
    (hG : (swapMarks G).IsInsertion) (hknot : ∀ i j, G.comp i = G.comp j) :
    FilteredHomotopyEquivalent (degreePiece fun p : BlockIndex o k => hatDegree G p.1 + 1)
      (levelPiece fun p : BlockIndex o k => hatLevel G p.1 + 1) (blockDiff G)
      (degreePiece fun q : HatIndex (castAdd k (last o) : Fin (o + 1 + k)) => hatDegree G q.1)
      (levelPiece fun q : HatIndex (castAdd k (last o) : Fin (o + 1 + k)) => hatLevel G q.1)
      (hatDiff G (castAdd k (last o))) := by
  obtain ⟨hf, hfd, g, a, e, hg, ha, he, hgd, hgf, hfg⟩ :=
    exists_homotopyInverse_blockPhi hG fun i j => G.comp_eq_comp_iff.1 (hknot i j)
  refine ⟨isComplex_blockDiff hG,
    (filteredHomotopyEquivalent_hatDiff G _ hknot).2.1, blockPhi G, g, a, e,
    fun d x hx => map_mem_supported_of_forall (fun p q h hp => ?_) hx,
    fun d x hx => map_mem_supported_of_forall (fun p q h hp => ?_) hx,
    fun d x hx => map_mem_supported_of_forall (fun p q h hp => ?_) hx,
    fun d x hx => map_mem_supported_of_forall (fun p q h hp => ?_) hx,
    fun m x hx => map_mem_supported_of_forall (fun p q h hp => ?_) hx,
    fun m x hx => map_mem_supported_of_forall (fun p q h hp => ?_) hx,
    fun m x hx => map_mem_supported_of_forall (fun p q h hp => ?_) hx,
    fun m x hx => map_mem_supported_of_forall (fun p q h hp => ?_) hx,
    LinearMap.ext hfd, LinearMap.ext hgd, LinearMap.ext fun z => ?_, LinearMap.ext fun z => ?_⟩
  all_goals try simp only [Set.mem_ofPred_eq] at hp ⊢
  · have := hf p q h; omega
  · have := hg p q h; omega
  · have := ha p q h; omega
  · have := he p q h; omega
  · have := hf p q h; omega
  · have := hg p q h; omega
  · have := ha p q h; omega
  · have := he p q h; omega
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      hgf z]
    abel
  · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    rw [eq_sub_of_add_eq' ((add_assoc _ _ _).symm.trans (hfg z)), ZModModule.sub_eq_add,
      ZModModule.sub_eq_add]
    exact add_comm _ _

/-- A bijection of the generators that keeps degree, level and differential gives an
equivalence of based complexes, if the first is a filtered chain complex. -/
theorem filteredHomotopyEquivalent_of_equiv {α β : Type*} (σ : α ≃ β) {dgA lA : α → ℤ}
    {dgB lB : β → ℤ} {dA : (α →₀ ZMod 2) →ₗ[ZMod 2] α →₀ ZMod 2}
    {dB : (β →₀ ZMod 2) →ₗ[ZMod 2] β →₀ ZMod 2} (hdg : ∀ a, dgB (σ a) = dgA a)
    (hl : ∀ a, lB (σ a) = lA a)
    (hd : ∀ z, dB (Finsupp.mapDomain σ z) = Finsupp.mapDomain σ (dA z))
    (hA : FilteredHomotopyEquivalent.IsComplex (degreePiece dgA) (levelPiece lA) dA) :
    FilteredHomotopyEquivalent (degreePiece dgA) (levelPiece lA) dA (degreePiece dgB)
      (levelPiece lB) dB := by
  let e : (α →₀ ZMod 2) ≃ₗ[ZMod 2] (β →₀ ZMod 2) := Finsupp.domLCongr σ
  have he : ∀ a, e (Finsupp.single a 1) = Finsupp.single (σ a) 1 :=
    fun a => Finsupp.domLCongr_single σ a 1
  have he' : ∀ b, e.symm (Finsupp.single b 1) = Finsupp.single (σ.symm b) 1 := fun b => by
    rw [LinearEquiv.symm_apply_eq, he, σ.apply_symm_apply]
  refine FilteredHomotopyEquivalent.of_linearEquiv hA e
    (fun d v hv => map_mem_of_forall_single e.toLinearMap (fun a ha => ?_) hv)
    (fun d v hv => map_mem_of_forall_single e.symm.toLinearMap (fun b hb => ?_) hv)
    (fun m v hv => map_mem_of_forall_single e.toLinearMap (fun a ha => ?_) hv)
    (fun m v hv => map_mem_of_forall_single e.symm.toLinearMap (fun b hb => ?_) hv)
    fun z => ?_
  · rw [LinearEquiv.coe_coe, he]
    exact Finsupp.single_mem_supported _ _ ((hdg a).trans ha)
  · rw [LinearEquiv.coe_coe, he']
    exact Finsupp.single_mem_supported _ _ (by
      rw [Set.mem_ofPred_eq, ← hdg, σ.apply_symm_apply]; exact hb)
  · rw [LinearEquiv.coe_coe, he]
    exact Finsupp.single_mem_supported _ _ ((hl a).trans_le ha)
  · rw [LinearEquiv.coe_coe, he']
    exact Finsupp.single_mem_supported _ _ (by
      rw [Set.mem_ofPred_eq, ← hl, σ.apply_symm_apply]; exact hb)
  · simpa [e, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_eq_mapDomain] using (hd z).symm

/-- **The Künneth formula**: the filtered hat complex of a connected sum is equivalent to the
tensor product of those of the summands. -/
theorem equivalent_tensor_of_isSphereConnectedSum
    {K₁ K₂ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C₁ C₂ C : FilteredComplex} (hK : Knot.IsSphereConnectedSum K₁ K₂ K)
    (hC₁ : IsHatKnotComplex K₁ C₁) (hC₂ : IsHatKnotComplex K₂ C₂) (hC : IsHatKnotComplex K C) :
    C.Equivalent (C₁.tensor C₂) := by
  obtain ⟨o, k, G₁, G₂, hb₂, hb₁, hG₁, hG₂, hF⟩ := exists_swapMarks_blockSum_presents hK
  set S : Diagram (o + 1 + k) := blockSum (swapMarks G₁) hb₂
  have hD : G₂.shiftIndex.Presents K₂ := presents_shiftIndex_iff.2 hG₂
  have hk := hb₂.k_ne_zero
  have hins : S.IsInsertion := isInsertion_blockSum hb₁ hb₂
  have hknot₁ : ∀ i j, (swapMarks G₁).next.SameCycle i j := fun i j => by
    rw [swapMarks_next, Equiv.Perm.sameCycle_inv]
    exact G₁.comp_eq_comp_iff.1 (hG₁.comp_eq i j)
  have hknot₂ : ∀ i j, (swapMarks G₂).next.SameCycle i j := fun i j => by
    rw [swapMarks_next, Equiv.Perm.sameCycle_inv]
    exact G₂.comp_eq_comp_iff.1 (hG₂.comp_eq i j)
  have h₁ := (filteredHomotopyEquivalent_hatDiff G₁ (last o) hG₁.comp_eq).symm.trans
    (hC₁.2 _ _ hG₁ (last o))
  have h₂ := (filteredHomotopyEquivalent_blockDiff (isInsertion_swapMarks_shiftIndex hb₂)
    hD.comp_eq).trans ((filteredHomotopyEquivalent_hatDiff _ _ hD.comp_eq).symm.trans
      (hC₂.2 _ _ hD (castAdd k (last 0))))
  have h := (filteredHomotopyEquivalent_blockDiff (G := swapMarks S) hins hF.comp_eq).trans
    ((filteredHomotopyEquivalent_hatDiff _ _ hF.comp_eq).symm.trans
      (hC.2 _ _ hF (castAdd k (last o))))
  have hDO : G₂.shiftIndex.O = blockPerm 1 (tailPerm G₂.O) := by
    rw [← permCongr_cornerState, cornerState_tailPerm (show G₂.O 0 = 0 from hb₂.1)]
    rfl
  have hT := filteredHomotopyEquivalent_tensor_complex h₁ h₂
  refine h.symm.trans ((filteredHomotopyEquivalent_of_equiv (blockTensorEquiv hk) ?_ ?_
    (blockDiff_blockTensorEquiv (H := swapMarks S) (G₁ := G₁) (D := G₂.shiftIndex) hk rfl hDO hb₁
      hins.X_top) hT.1).symm.trans hT)
  · rintro ⟨u, w⟩
    rw [blockTensorEquiv_apply,
      hatDegree_glueGen hb₂ (F := swapMarks S) (F₁ := G₁) (F₂ := G₂) rfl rfl rfl,
      ← hatDegree_shiftIndex, val_eq_glueGen_innerGen w, add_assoc]
    rfl
  · rintro ⟨u, w⟩
    rw [blockTensorEquiv_apply,
      hatLevel_glueGen hb₂ (F := swapMarks S) (F₁ := G₁) (F₂ := G₂) rfl rfl rfl rfl rfl rfl
        hknot₁ hknot₂,
      ← hatLevel_shiftIndex, val_eq_glueGen_innerGen w, add_assoc]
    rfl

end GridConcordance
