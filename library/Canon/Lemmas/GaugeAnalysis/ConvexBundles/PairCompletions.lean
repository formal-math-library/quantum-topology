/-
Completions of the smooth pairs over a bifold and the charts of its atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.CompactCovers
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.ConvexJoint
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.CriticalPoints
import Canon.Lemmas.FurtherProofs.Orbifold.Official.SobolevHessian

/-!
# Completions of pairs and the charts of an atlas

The smooth pairs of a section and a one-form over a closed bifold are determined by their
restrictions to some charts which cover, and have the same completions as these.  So the extended
Hessian extends to completions over all charts as it does over charts with convex domains.

## Main definition

* `InstantonWeb.partPairs`: smooth pairs and their restrictions.

## Main result

* `InstantonWeb.exists_hessian_completion`: the extended Hessian on completions.
-/

open scoped Manifold ContDiff
open Set Manifold GaugeAnalysis
open InstantonFloer.Admissible
open FurtherProofs.Orbifold.Official (ExtendsHessian IsPairCompletion exists_hessian_of_convex)

noncomputable section

namespace InstantonWeb

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas 3 I M S}
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ}

section Part

variable {ι : Type} {κ : ι → A.Index} {hκ : A.Covers κ} (hi : κ.Injective) {Q : BifoldBundle A}
  {B : FrameOneForm A} (hB : Q.IsConnection B)

/-- **The smooth pairs and their restrictions** to some charts. -/
def partPairs : pairForms Q ≃ₗ[ℝ] pairForms (Q.part hκ) :=
  LinearEquiv.ofBijective
    { toFun := fun u => ⟨(u.1.1 ∘ κ, u.1.2 ∘ κ), u.2.1.part hκ, u.2.2.part hκ⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } (by
    refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => Subtype.ext (Prod.ext ?_ ?_), fun v => ?_⟩
    · exact funext fun i => funext fun x => u.2.1.eq_zero_of_part hκ fun j y _ _ =>
        congrFun (congrFun (congrArg (fun v => v.1.1) hu) j) y
    · exact funext fun i => funext fun x => u.2.2.eq_zero_of_part hκ fun j y _ _ =>
        congrFun (congrFun (congrArg (fun v => v.1.2) hu) j) y
    · obtain ⟨γ, hγ, e⟩ := exists_isZeroForm_part hi v.2.1
      obtain ⟨b, hb, e'⟩ := exists_isOneForm_part hB v.2.2
      exact ⟨⟨(γ, b), hγ, hb⟩, Subtype.ext (Prod.ext e e')⟩)

variable [CompactSpace M]

/-- The norms of restricted pairs. -/
private theorem exists_sliceNormSq_part (k : ℕ) :
    ∃ C ∈ compactCovers A, ∃ C' ∈ compactCovers (A.part hκ), ∀ u : pairForms Q,
      ∑ j ∈ C'.1, sliceNormSq k j (C'.2 j) (partPairs (hκ := hκ) hi hB u).1 =
        ∑ i ∈ C.1, sliceNormSq k i (C.2 i) u.1 := by
  obtain ⟨C, hC, D, hD, h⟩ := exists_compactCovers_part hκ hi
  refine ⟨_, hD, C, hC, fun u => Eq.trans ?_ (Finset.sum_map _ _ _).symm⟩
  exact Finset.sum_congr rfl fun j _ => congrArg (sliceNormSq k (κ j) · u.1) (h j).symm

variable [T2Space M]

/-- Completions of the restricted pairs are completions of the pairs. -/
theorem isPairCompletion_part {J : pairForms (Q.part hκ) →ₗ[ℝ] E} (h : IsPairCompletion k J) :
    IsPairCompletion k (J ∘ₗ (partPairs (hκ := hκ) hi hB).toLinearMap) := by
  obtain ⟨C, hC, C', hC', h1⟩ := exists_sliceNormSq_part (hκ := hκ) hi hB k
  exact h.comp_equiv _ ⟨C', hC', C, hC, h1⟩

/-- Completions of the pairs are completions of the restricted pairs. -/
theorem isPairCompletion_part_symm {J : pairForms Q →ₗ[ℝ] E} (h : IsPairCompletion k J) :
    IsPairCompletion k (J ∘ₗ (partPairs (hκ := hκ) hi hB).symm.toLinearMap) := by
  obtain ⟨C, hC, C', hC', h1⟩ := exists_sliceNormSq_part (hκ := hκ) hi hB k
  exact h.comp_equiv _ ⟨C, hC, C', hC', fun u => by rw [← h1, LinearEquiv.apply_symm_apply]⟩

omit [CompactSpace M] in
/-- Extensions of the extended Hessian to completions of the restricted pairs. -/
theorem extendsHessian_part_iff [IsManifold I ∞ M] {L : SpinLift Q (U \ (S ∪ w))}
    {L' : SpinLift (Q.part hκ) (U \ (S ∪ w))}
    (hL : (L'.ofPart hi).IsCompatible L (U \ (S ∪ w)) fun _ _ => 1) (π : Perturbation A U w)
    (g : BifoldMetric A) (ho : A.IsOriented) {J : pairForms (Q.part hκ) →ₗ[ℝ] E}
    {J' : pairForms (Q.part hκ) →ₗ[ℝ] F} {T : E →L[ℝ] F} :
    ExtendsHessian (g.part hκ) (π.onAtlas (A.part hκ)) L' (B ∘ κ) J J' T ↔
      ExtendsHessian g π L B (J ∘ₗ (partPairs (hκ := hκ) hi hB).toLinearMap)
        (J' ∘ₗ (partPairs (hκ := hκ) hi hB).toLinearMap) T := by
  have h := (partPairs (hκ := hκ) hi hB).surjective
  refine h.forall.trans (forall_congr' fun u => h.exists.trans (exists_congr fun v =>
    and_congr_left' ?_))
  rw [show ((partPairs (hκ := hκ) hi hB u).1 : FramePair (A.part hκ)) = (u.1.1 ∘ κ, u.1.2 ∘ κ) from
    rfl, extendedHessian_part hB hL π g u.2.2]
  refine ⟨fun h i x hx => ?_, fun h j x hx => h (κ j) x hx⟩
  obtain ⟨z, h1, h2, h3⟩ := exists_extendedHessian_eq (L := L) hB π g ho u.2.2 u.2.1
  obtain ⟨h4, h5⟩ := (pairForms Q).sub_mem (x := z) ⟨h1, h2⟩ v.2
  rw [← (h3 i x hx).1, ← (h3 i x hx).2]
  exact ⟨sub_eq_zero.1 (h4.eq_zero_of_part hκ fun j y hy _ => sub_eq_zero.2
    ((h3 _ y hy).1.trans (h j y hy).1)), sub_eq_zero.1 (h5.eq_zero_of_part hκ fun j y hy _ =>
      sub_eq_zero.2 ((h3 _ y hy).2.trans (h j y hy).2))⟩

end Part

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  [CompleteSpace F]

/-- The extended Hessian on completions over the charts `b` of an atlas, if the other charts have
convex domains and the charts `a` too. -/
private theorem exists_hessian_of_part {ι κ : Type} {a : ι → A.Index} {b : κ → A.Index}
    (ha : A.Covers a) {hb : A.Covers b} (hia : a.Injective) (hib : b.Injective)
    (hA : ∀ i, Convex ℝ (A.domain (a i))) (hA' : ∀ i ∉ range b, Convex ℝ (A.domain i))
    (ho : A.IsOriented) (g : BifoldMetric A) (π : Perturbation A U w) {P : BifoldBundle (A.part hb)}
    {L : SpinLift P (U \ (S ∪ w))} {B : FrameOneForm (A.part hb)} (hB : P.IsConnection B)
    {J : pairForms P →ₗ[ℝ] E} {J' : pairForms P →ₗ[ℝ] F} (hJ : IsPairCompletion (k + 1) J)
    (hJ' : IsPairCompletion k J') : ∃ T : E →L[ℝ] F,
      ExtendsHessian (g.part hb) (π.onAtlas (A.part hb)) L B J J' T ∧
        (IsNondegenerate (g.part hb) (π.onAtlas (A.part hb)) L B ↔ Function.Injective T) := by
  obtain ⟨Q, rfl⟩ := exists_part_eq hb hib hA' P
  obtain ⟨B, h1, rfl⟩ := exists_isConnection_part hB
  have hL : (L.ofPart hib).IsCompatible (L.ofPart hib) (U \ (S ∪ w)) fun _ _ => 1 :=
    BifoldConnection.isCompatible_refl _
  have hL' := (L.ofPart hib).part_isCompatible ha hia
  obtain ⟨T, hT, hT'⟩ := exists_hessian_of_convex (g.part ha) (fun i j => ho (a i) (a j)) hA
    (π := π.onAtlas (A.part ha)) (L := (L.ofPart hib).part ha hia) (h1.part ha)
    (isPairCompletion_part_symm hia h1 (isPairCompletion_part hib h1 hJ))
    (isPairCompletion_part_symm hia h1 (isPairCompletion_part hib h1 hJ'))
  refine ⟨T, (extendsHessian_part_iff hib h1 hL π g ho).2 ?_, (isNondegenerate_part_iff h1 hL π g
    ho).trans ((isNondegenerate_part_iff h1 hL' π g ho).symm.trans hT')⟩
  have h2 := (extendsHessian_part_iff hia h1 hL' π g ho).1 hT
  simpa only [LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id] using h2

/-- **The extended Hessian on completions** over an oriented bifold: it extends to the completions,
and a connection is non-degenerate exactly if the extension is injective. -/
theorem exists_hessian_completion (ho : A.IsOriented) (g : BifoldMetric A)
    (π : Perturbation A U w) {P : BifoldBundle A} {L : SpinLift P (U \ (S ∪ w))}
    {B : FrameOneForm A} (hB : P.IsConnection B) {J : pairForms P →ₗ[ℝ] E}
    {J' : pairForms P →ₗ[ℝ] F} (hJ : IsPairCompletion (k + 1) J) (hJ' : IsPairCompletion k J') :
    ∃ T : E →L[ℝ] F, ExtendsHessian g π L B J J' T ∧
      (IsNondegenerate g π L B ↔ Function.Injective T) := by
  obtain ⟨A', h, h', g', hA', ho', hg⟩ := ho.exists_joint_convex g
  have hC : ∀ i ∉ range (Sum.inr : A.Index → A'.Index ⊕ A.Index),
      Convex ℝ ((Sum.elim A'.domain A.domain : _ → Set (Coord 3)) i) := by
    rintro (i | j) hj
    exacts [hA' i, absurd (mem_range_self j) hj]
  have h1 := exists_hessian_of_part (A := A'.joint A h h') (a := Sum.inl) (b := Sum.inr)
    A'.exists_chart (hb := A.exists_chart) Sum.inl_injective Sum.inr_injective hA' hC ho' hg.joint
      (π.onAtlas _) (P := P) (L := L) (B := B) (J := J) (J' := J') hB hJ hJ'
  rw [π.onAtlas_onAtlas] at h1
  rw [← π.onAtlas_self]
  exact h1

end InstantonWeb
