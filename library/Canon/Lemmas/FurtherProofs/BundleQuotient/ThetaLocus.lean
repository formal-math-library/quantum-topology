import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Locus
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.FrameChange
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameBaseChange
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameChange

/-!
# The locus of families with an invertible determinant

If the member of a family at a point with values in a field has a frame in blocks with an invertible
determinant, so have the restrictions of the family to a neighbourhood: the components of some
members of any frame are one.

## Main results

* `BundleQuotient.Setting.IsThetaFrame.exists_locus`: the locus is open.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.BunG.TwoChartTorsor

universe u

/-- If a matrix of combinations of rows is invertible, so is one of the rows. -/
theorem Matrix.exists_det_ne_zero_of_sum {R n ι : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    [Fintype ι] (A : Matrix n ι R) (N : n → ι → n → R)
    (h : (Matrix.of fun i ↦ ∑ j, A i j • N i j).det ≠ 0) :
    ∃ s : n → ι, (Matrix.of fun i ↦ N i (s i)).det ≠ 0 := by
  classical
  by_contra! hs
  refine h ?_
  have := (Matrix.detRowAlternating (R := R) (n := n)).toMultilinearMap.map_sum
    fun i j ↦ A i j • N i j
  refine this.trans (Finset.sum_eq_zero fun s _ ↦ ?_)
  rw [MultilinearMap.map_smul_univ]
  exact (congrArg _ (hs s)).trans (smul_zero _)

namespace BundleQuotient.Setting

variable {k H : Type u} [Field k] {C : TwoChartCurve k} [CommRing H] [HopfAlgebra k H]
  {D : Setting C H} {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule in
/-- Combining combinations multiplies the coefficients. -/
theorem sum_baseSMul_sum (T : TwoChartTorsor H C R) {a : ℕ} (U : Fin a → Fin a → R) (r : Fin a → R)
    (v : Fin a → T.P₀.rows D.c × T.P₁.rows D.c) :
    ∑ i, T.baseSMul D.c (r i) (∑ j, T.baseSMul D.c (U i j) (v j)) =
      ∑ j, T.baseSMul D.c ((∑ i, r i • U i) j) (v j) :=
  (Fintype.linearCombination_linearCombination (v := v) (Matrix.of U) r).trans
    (by rw [Matrix.vecMul_eq_sum]; rfl)

/-- **Frames with an invertible determinant near a point**: if the member of a family at a point has
one, so have all its restrictions to a neighbourhood of the point. -/
theorem IsThetaFrame.exists_locus {T : TwoChartTorsor H C R} {K : Type u} [Field K] [Algebra k K]
    {f : R →ₐ[k] K} {T' : TwoChartTorsor H C K} (h : Hom f T T')
    {l : Fin (D.r * D.e) → Fin D.r → k} {w : Fin D.a → T'.P₀.rows D.c × T'.P₁.rows D.c}
    (hw : D.IsThetaFrame l T' w) :
    ∃ g, f g ≠ 0 ∧ ∀ (R' : Type u) [CommRing R'] [Algebra k R'] (f' : R →ₐ[k] R')
      (T'' : TwoChartTorsor H C R'), Hom f' T T'' → IsUnit (f' g) →
        ∃ v, D.IsThetaFrame l T'' v := by
  classical
  obtain ⟨g, hg, hgood⟩ := exists_framed_locus D.isComatrix h hw.surjective_cech hw.isFrame
  let L := Localization.Away g
  have lift : ∀ {S : Type u} [CommRing S] [Algebra k S] (e : R →ₐ[k] S), IsUnit (e g) →
      ∃ e₀ : L →ₐ[k] S, ∀ r, e r = e₀ (algebraMap R L r) := fun e he ↦
    ⟨IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := e) fun y ↦ by
      obtain ⟨i, hi⟩ := y.2
      rw [← hi, map_pow]
      exact he.pow i, fun r ↦ by simp [IsLocalization.liftAlgHom_apply]⟩
  obtain ⟨T₀, ⟨j⟩⟩ := T.exists_hom (IsScalarTower.toAlgHom k R L)
  obtain ⟨hs, v₀, hv₀⟩ := hgood L _ T₀ j (IsLocalization.Away.algebraMap_isUnit g)
  have hs' := surjective_cech_mono hs (sub_le_self D.m zero_le_one)
  obtain ⟨f₀, hf₀⟩ := lift f (isUnit_iff_ne_zero.2 hg)
  obtain ⟨φ, -⟩ := j.existsUnique_factor (χ := f₀) hf₀ h
  -- the components of the frame
  choose P hP using fun (b : ℕ) i ↦
    (hv₀.existsUnique _ (D.component_mem_sections (hv₀.mem i) b)).exists
  have hP' : ∀ {S : Type u} [CommRing S] [Algebra k S] {e : L →ₐ[k] S} {U : TwoChartTorsor H C S}
      (ψ : Hom e T₀ U) (b i), D.component U b (ψ.mapPair (v₀ i)) =
        ∑ q, U.baseSMul D.c (e (P b i q)) (ψ.mapPair (v₀ q)) := fun ψ b i ↦ by
    rw [← D.mapPair_component, ← hP, map_sum]
    simp only [Hom.mapPair_baseSMul]
  -- a choice of components that is a frame at the point
  have hK : T'.IsFrame D.c D.m (φ.mapPair ∘ v₀) := φ.isFrame D.isComatrix hs' hv₀
  obtain ⟨A, hA, -⟩ := hK.existsUnique_changeFrame hw.isFrame
  have hA' : (A : Matrix _ _ K) = Matrix.of fun i ↦
      ∑ q, (A : Matrix _ _ K) i q • fun q' ↦ f₀ (P (D.frameBlock i) q q') := by
    refine Matrix.ext fun i ↦ congrFun ((hK.existsUnique (w i) (hw.isFrame.mem i)).unique (hA i) ?_)
    refine (sum_baseSMul_sum T' (fun q q' ↦ f₀ (P (D.frameBlock i) q q')) _ _).symm.trans ?_
    rw [← D.component_eq_self_iff.2 ⟨hw.fst_eq_zero i, hw.snd_eq_zero i⟩, ← hA i, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [D.component_baseSMul, Function.comp_apply, hP']; rfl
  obtain ⟨s, hs⟩ := Matrix.exists_det_ne_zero_of_sum (A : Matrix _ _ K)
    (fun i q q' ↦ f₀ (P (D.frameBlock i) q q'))
    (hA' ▸ ((Matrix.isUnit_iff_isUnit_det _).1 A.isUnit).ne_zero)
  let M : Matrix (Fin D.a) (Fin D.a) L := Matrix.of fun i ↦ P (D.frameBlock i) (s i)
  let v₁ := fun i ↦ D.component T₀ (D.frameBlock i) (v₀ (s i))
  have frame : ∀ {S : Type u} [CommRing S] [Algebra k S] {e : L →ₐ[k] S} {U : TwoChartTorsor H C S}
      (ψ : Hom e T₀ U), IsUnit (e M.det) → U.IsFrame D.c D.m (ψ.mapPair ∘ v₁) := fun ψ he ↦ by
    rw [AlgHom.map_det] at he
    convert (ψ.isFrame D.isComatrix hs' hv₀).changeFrame
      ((Matrix.isUnit_iff_isUnit_det _).2 he).unit using 2 with i
    exact (D.mapPair_component ψ _ _).trans (hP' ψ _ _)
  have hM : f₀ M.det ≠ 0 := by
    rw [AlgHom.map_det]
    exact hs
  obtain ⟨G₀, G₁, hG⟩ := T₀.exists_isGram D.isSelfPairing v₁
  have hθ : f₀ (D.theta l l G₀) ≠ 0 := by
    obtain ⟨B, -, hB⟩ := (frame φ (isUnit_iff_ne_zero.2 hM)).exists_isUnit_matrix hw.isFrame
    have h0 := (hw.isUnit_theta _ _ ((hG.map φ).mul_mul hB)).ne_zero
    rw [theta_mul_mul, theta_map] at h0
    exact right_ne_zero_of_mul h0
  obtain ⟨i, r, hr⟩ := IsLocalization.Away.surj g (M.det * D.theta l l G₀)
  have hr' : ∀ {S : Type u} [CommRing S] [Algebra k S] {e : R →ₐ[k] S} {e₀ : L →ₐ[k] S},
      (∀ r, e r = e₀ (algebraMap R L r)) →
        e r = e₀ M.det * e₀ (D.theta l l G₀) * e g ^ i := fun he ↦ by
    rw [he, he, ← hr, map_mul, map_mul, map_pow]
  refine ⟨g * r, ?_, fun R' _ _ f' T'' h' hu ↦ ?_⟩
  · rw [map_mul, hr' hf₀]
    exact mul_ne_zero hg (mul_ne_zero (mul_ne_zero hM hθ) (pow_ne_zero _ hg))
  rw [map_mul] at hu
  obtain ⟨hg', hu⟩ := IsUnit.mul_iff.1 hu
  obtain ⟨e, he⟩ := lift f' hg'
  rw [hr' he] at hu
  obtain ⟨hM', hθ'⟩ := IsUnit.mul_iff.1 (IsUnit.mul_iff.1 hu).1
  obtain ⟨ψ, -⟩ := j.existsUnique_factor (χ := e) he h'
  have hb := fun q ↦ D.component_eq_self_iff.1 (show D.component T'' (D.frameBlock q)
    (ψ.mapPair (v₁ q)) = ψ.mapPair (v₁ q) by
      rw [← D.mapPair_component, D.component_component])
  refine ⟨ψ.mapPair ∘ v₁, (hgood R' f' T'' h' hg').1, frame ψ hM', fun q ↦ (hb q).1,
    fun q ↦ (hb q).2, fun G₀' G₁' hG' ↦ ?_⟩
  rw [(hG'.unique (hG.map ψ)).1, theta_map]
  exact hθ'

end BundleQuotient.Setting
