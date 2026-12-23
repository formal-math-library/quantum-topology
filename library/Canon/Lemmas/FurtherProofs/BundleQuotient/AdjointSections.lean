/-
Infinitesimal automorphisms of the members of a universal family.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.BlockDerivations
import Canon.Lemmas.FurtherProofs.BundleQuotient.DualPoints
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameAction
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameBlocks
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount
import Canon.Lemmas.FurtherProofs.BundleQuotient.SplitAutomorphisms

/-!
# Infinitesimal automorphisms of the members of a universal family

The group of invertible matrices in blocks acts on the universal family with a frame in blocks. The
Lie algebra of the stabiliser of a member is the space of sections of its adjoint bundle: a matrix
`X` corresponds to the section that acts on the frame by `X`.

## Main definitions and results

* `BundleQuotient.Setting.stabilizerMaps`: the Lie algebra of the stabiliser as maps of sections.
* `BundleQuotient.Setting.IsUniversal.mem_stabilizerMaps_iff`: they are the sections of the adjoint
  bundle.
-/

noncomputable section

open HopfAlgebra RightComodule TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

/-- Sections of the adjoint bundle act on the sections of an associated bundle. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.adjointAction_mem_sections {k H R : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing R] [Algebra k R]
    {C : TwoChartCurve k} {T : TwoChartTorsor H C R} {n d : ℕ} {c : Fin n → Fin n → H}
    (e : Module.Basis (Fin d) k (adjointComodule k H)) (hc : FDComod.IsComatrix (k := k) c)
    {σ : T.P₀.rows (adjointCoeff e) × T.P₁.rows (adjointCoeff e)}
    (hσ : σ ∈ T.sections (adjointCoeff e) 0) {m : ℤ} {w : T.P₀.rows c × T.P₁.rows c}
    (hw : w ∈ T.sections c m) :
    (T.P₀.adjointAction e hc σ.1 w.1, T.P₁.adjointAction e hc σ.2 w.2) ∈ T.sections c m := by
  have h0 : T.ι₀.mapRows σ.1 = T.ι₁.mapRows σ.2 := by
    have h := sub_eq_zero.1 (LinearMap.mem_ker.1 hσ)
    rwa [zpow_zero, Units.val_one, one_smul] at h
  have h1 := sub_eq_zero.1 (LinearMap.mem_ker.1 hw)
  refine LinearMap.mem_ker.2 (sub_eq_zero.2 ?_)
  rw [AffineTorsor.Hom.mapRows_adjointAction, AffineTorsor.Hom.mapRows_adjointAction, h0, h1,
    map_smul]

/-- Combinations of the members of a frame are determined by their coefficients. -/
theorem ClassicalLanglands.BunG.TwoChartTorsor.IsFrame.eq_of_sum_smul_eq {k H : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {T : TwoChartTorsor H C k} {n a : ℕ}
    {c : Fin n → Fin n → H} {m : ℤ} {w : Fin a → T.P₀.rows c × T.P₁.rows c} (hw : T.IsFrame c m w)
    {r r' : Fin a → k} (h : ∑ i, r i • w i = ∑ i, r' i • w i) : r = r' := by
  have hr (r : Fin a → k) : ∑ i, T.baseSMul c (r i) (w i) = ∑ i, r i • w i :=
    Finset.sum_congr rfl fun i _ ↦ T.baseSMul_eq_smul _ _
  exact (hw.existsUnique _ (sum_mem fun i _ ↦ Submodule.smul_mem _ (r' i) (hw.mem i))).unique
    ((hr r).trans h) (hr r')

namespace BundleQuotient

/-- The adjoint bundle keeps the blocks. -/
theorem BlockRepresentation.rowComponent_adjointAction {k H B : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing B] [Algebra k B]
    (V : BlockRepresentation k H) (P : AffineTorsor k H B) {d : ℕ}
    (e : Module.Basis (Fin d) k (adjointComodule k H)) (b : ℕ) (σ : P.rows (adjointCoeff e))
    (w : P.rows V.c) : V.rowComponent P b (P.adjointAction e V.isComatrix σ w) =
      P.adjointAction e V.isComatrix σ (V.rowComponent P b w) := by
  refine Subtype.ext (funext fun j ↦ ?_)
  have h (i : Fin V.n) (hij : V.block i ≠ V.block j) (l : Fin d) :
      PointDerivation.toForm k H (e l) (V.c i j) = 0 :=
    (congrArg _ (V.eq_zero_of_block_ne i j hij)).trans (map_zero _)
  simp only [rowComponent_apply, AffineTorsor.adjointAction_apply]
  split_ifs with hj
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hi : V.block i = b
    · rw [if_pos hi]
    · rw [h i (fun h ↦ hi (h.trans hj)), zero_smul, zero_smul]
  · refine (Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun l _ ↦ ?_).symm
    by_cases hi : V.block i = b
    · rw [h i (fun h ↦ hj (h.symm.trans hi)), zero_smul]
    · rw [if_neg hi, mul_zero, smul_zero]

namespace Setting

variable {k H B L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {D : Setting C H} {l : Fin (D.r * D.e) → Fin D.r → k} [CommRing B] [Algebra k B]
  {V : TwoChartTorsor H C B} {v : Fin D.a → V.P₀.rows D.c × V.P₁.rows D.c} [CommRing L]
  [HopfAlgebra k L] {g : Fin D.a → Fin D.a → L} {P : RightComodule k L B}
  {hP : P.IsAlgebraCoaction} {x : B →ₐ[k] k} {T : TwoChartTorsor H C k}
  (h : TwoChartTorsor.Hom x V T)

/-- The infinitesimal automorphisms of a member, as maps of its sections. -/
def stabilizerMaps (g : Fin D.a → Fin D.a → L) (P : RightComodule k L B) (x : B →ₐ[k] k) :
    Submodule k (Module.End k (Fin D.a → k)) :=
  (P.lieStabilizer x.toLinearMap).map (Matrix.toLin'.toLinearMap ∘ₗ PointDerivation.matrix g)

/-- There are as many of them as in the Lie algebra. -/
theorem finrank_stabilizerMaps (hg : IsBlockLinear k D.frameBlock g) :
    Module.finrank k (stabilizerMaps g P x) =
      Module.finrank k (P.lieStabilizer x.toLinearMap) := by
  refine (Submodule.equivMapOfInjective _ ?_ _).finrank_eq.symm
  rw [LinearMap.coe_comp]
  exact Matrix.toLin'.injective.comp hg.injective_matrix

/-- The change of a frame by a point `1 + ε ξ`. -/
theorem sum_baseSMul_dualPoint (hg : FDComod.IsComatrix (k := k) g)
    (S : TwoChartTorsor.SplitLift k T) (ξ : PointDerivation k L)
    (w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c) (j : Fin D.a) :
    ∑ i, S.obj.baseSMul D.c (ξ.dualPoint (g i j)) (S.incl.mapPair (w i)) =
      S.incl.mapPair (w j) + S.obj.baseSMul D.c (TrivSqZeroExt.inr 1)
        (S.incl.mapPair (∑ i, PointDerivation.matrix g ξ i j • w i)) := by
  have h (i : Fin D.a) : ξ.dualPoint (g i j) = (if i = j then 1 else 0) +
      PointDerivation.matrix g ξ i j • TrivSqZeroExt.inr 1 := by
    rw [PointDerivation.dualPoint_apply, hg.2]
    refine TrivSqZeroExt.ext ?_ ?_ <;> split_ifs <;> simp [PointDerivation.matrix]
  simp only [h]
  let u (i : Fin D.a) := PointDerivation.matrix g ξ i j • w i
  refine Prod.ext (Prod.fst_sum.trans ?_) (Prod.snd_sum.trans ?_)
  · exact (AffineTorsor.sum_tmul_smul_mapRows S.incl.hom₀ _ _ (fun i ↦ (w i).1) j).trans
      (congrArg (fun z ↦ S.incl.hom₀.mapRows (w j).1 + _ • S.incl.hom₀.mapRows z)
        (map_sum (LinearMap.fst k _ _) u _).symm)
  · exact (AffineTorsor.sum_tmul_smul_mapRows S.incl.hom₁ _ _ (fun i ↦ (w i).2) j).trans
      (congrArg (fun z ↦ S.incl.hom₁.mapRows (w j).2 + _ • S.incl.hom₁.mapRows z)
        (map_sum (LinearMap.snd k _ _) u _).symm)

/-- The member at the translate of a point by `1 + ε ξ`. -/
theorem IsFrameAction.exists_hom_dualPoint (hact : D.IsFrameAction V v g hP)
    (hg : FDComod.IsComatrix (k := k) g) (S : TwoChartTorsor.SplitLift k T)
    (ξ : PointDerivation k L) : ∃ h' : TwoChartTorsor.Hom
      (hP.translate ((Algebra.ofId k (TrivSqZeroExt k k)).comp x) ξ.dualPoint) V S.obj,
      ∀ j, h'.mapPair (v j) = S.incl.mapPair (h.mapPair (v j)) +
        S.obj.baseSMul D.c (TrivSqZeroExt.inr 1)
          (S.incl.mapPair (∑ i, PointDerivation.matrix g ξ i j • h.mapPair (v i))) := by
  obtain ⟨h', hh'⟩ := hact (TrivSqZeroExt k k) _ ξ.dualPoint S.obj (S.incl.comp h)
  refine ⟨h', fun j ↦ (hh' j).trans ?_⟩
  simp only [TwoChartTorsor.Hom.mapPair_comp]
  exact sum_baseSMul_dualPoint hg S ξ (fun i ↦ h.mapPair (v i)) j

variable [Algebra.FiniteType k H] {d : ℕ} (e : Module.Basis (Fin d) k (adjointComodule k H))

/-- Infinitesimal automorphisms are sections of the adjoint bundle. -/
theorem IsFrameAction.exists_section (hact : D.IsFrameAction V v g hP)
    (hg : FDComod.IsComatrix (k := k) g) (hV : V.IsGenerating v) {ξ : PointDerivation k L}
    (hξ : ξ ∈ P.lieStabilizer x.toLinearMap) : ∃ σ : T.sections (adjointCoeff e) 0, ∀ j,
      (T.P₀.adjointAction e D.isComatrix σ.1.1 (h.mapPair (v j)).1,
        T.P₁.adjointAction e D.isComatrix σ.1.2 (h.mapPair (v j)).2) =
          ∑ i, PointDerivation.matrix g ξ i j • h.mapPair (v i) := by
  obtain ⟨S⟩ := TwoChartTorsor.exists_splitLift k T
  obtain ⟨h', hfr⟩ := hact.exists_hom_dualPoint h hg S ξ
  obtain ⟨d, hover, hd⟩ := TwoChartTorsor.Hom.exists_isOver D.isComatrix D.adjoin_eq_top hV S.proj
    (S.incl.comp h) h' (hP.translate_dualPoint_eq_iff.2 hξ) fun j ↦
      ((congrArg _ (hfr j)).trans (S.mapPair_add_baseSMul_inr _ _)).trans
        (congrArg _ (TwoChartTorsor.Hom.mapPair_comp h S.incl (v j))).symm
  obtain ⟨σ, hσ⟩ := S.exists_adjointAction_eq e D.isComatrix hover
  exact ⟨σ, fun j ↦ hσ _ _ ((hd j).trans (hfr j))⟩

/-- Sections of the adjoint bundle act on a frame in blocks by a matrix in blocks. -/
theorem IsThetaFrame.exists_matrix_adjointAction {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
    (hw : D.IsThetaFrame l T w) (σ : T.sections (adjointCoeff e) 0) :
    ∃ X ∈ blockMatrices k D.frameBlock, ∀ j,
      (T.P₀.adjointAction e D.isComatrix σ.1.1 (w j).1,
        T.P₁.adjointAction e D.isComatrix σ.1.2 (w j).2) = ∑ i, X i j • w i := by
  choose X hX using fun j ↦ (hw.isFrame.existsUnique _
    (TwoChartTorsor.adjointAction_mem_sections e D.isComatrix σ.2 (hw.isFrame.mem j))).exists
  refine ⟨Matrix.of fun i j ↦ X j i, fun i j hij ↦ ?_, fun j ↦ ?_⟩
  · refine D.eq_zero_of_sum_baseSMul (r := X j) hw.isFrame hw.component_eq_self
      (b := D.frameBlock j) ?_ hij
    rw [hX]
    have h1 := Prod.ext_iff.1 (hw.component_eq_self j)
    exact Prod.ext ((D.rowComponent_adjointAction T.P₀ e _ σ.1.1 (w j).1).trans (congrArg _ h1.1))
      ((D.rowComponent_adjointAction T.P₁ e _ σ.1.2 (w j).2).trans (congrArg _ h1.2))
  · rw [← hX j]
    exact Finset.sum_congr rfl fun i _ ↦ T.baseSMul_eq_smul _ _

/-- Sections of the adjoint bundle are infinitesimal automorphisms. -/
theorem IsUniversal.exists_mem_lieStabilizer (hV : D.IsUniversal l V v)
    (hg : IsBlockLinear k D.frameBlock g) (hact : D.IsFrameAction V v g hP)
    (σ : T.sections (adjointCoeff e) 0) : ∃ ξ ∈ P.lieStabilizer x.toLinearMap, ∀ j,
      (T.P₀.adjointAction e D.isComatrix σ.1.1 (h.mapPair (v j)).1,
        T.P₁.adjointAction e D.isComatrix σ.1.2 (h.mapPair (v j)).2) =
          ∑ i, PointDerivation.matrix g ξ i j • h.mapPair (v i) := by
  obtain ⟨X, hX0, hσ⟩ := (hV.isThetaFrame.map h).exists_matrix_adjointAction e σ
  obtain ⟨ξ, rfl⟩ := hg.range_matrix.ge hX0
  refine ⟨ξ, hP.translate_dualPoint_eq_iff.1 ?_, hσ⟩
  obtain ⟨S⟩ := TwoChartTorsor.exists_splitLift k T
  obtain ⟨h', hh'⟩ := hact.exists_hom_dualPoint h hg.isComatrix S ξ
  let f := S.autSections e (FDComod.coact_basis (adjointComodule k H) e) (1 ⊗ₜ σ)
  refine hV.algHom_ext h' (f.1.comp (S.incl.comp h)) (funext fun j ↦ (hh' j).trans ?_)
  exact ((S.mapPair_autSections e D.isComatrix σ (h.mapPair (v j))).trans (congrArg
    (fun z ↦ _ + S.obj.baseSMul D.c (TrivSqZeroExt.inr 1) (S.incl.mapPair z)) (hσ j))).symm

/-- **The infinitesimal automorphisms of a member** are the sections of its adjoint bundle. -/
theorem IsUniversal.mem_stabilizerMaps_iff (hV : D.IsUniversal l V v)
    (hg : IsBlockLinear k D.frameBlock g) (hact : D.IsFrameAction V v g hP)
    {N : Module.End k (Fin D.a → k)} :
    N ∈ stabilizerMaps g P x ↔ ∃ σ : T.sections (adjointCoeff e) 0, ∀ j,
      (T.P₀.adjointAction e D.isComatrix σ.1.1 (h.mapPair (v j)).1,
        T.P₁.adjointAction e D.isComatrix σ.1.2 (h.mapPair (v j)).2) =
          ∑ i, LinearMap.toMatrix' N i j • h.mapPair (v i) := by
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.toMatrix'_toLin']
    exact hact.exists_section h e hg.isComatrix (TwoChartTorsor.isGenerating_of_isFrame
      D.isComatrix hV.isThetaFrame.surjective_cech hV.isThetaFrame.isFrame) hξ
  · rintro ⟨σ, hσ⟩
    obtain ⟨ξ, hξ, hξσ⟩ := hV.exists_mem_lieStabilizer h e hg hact σ
    refine ⟨ξ, hξ, LinearMap.toMatrix'.injective (Matrix.ext fun i j ↦ ?_)⟩
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.toMatrix'_toLin']
    exact congrFun ((hV.isThetaFrame.map h).isFrame.eq_of_sum_smul_eq
      ((hξσ j).symm.trans (hσ j))) i

end Setting

end BundleQuotient
