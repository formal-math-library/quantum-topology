/-
The action of the invertible matrices in blocks on the universal bundle with a frame.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameBaseChange
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameChange

/-!
# The action of the invertible matrices in blocks

A change of the frame of the universal family by the universal invertible matrix in blocks is a
frame with an invertible determinant of its base change, so it comes from a map of the parameters,
and this is a coaction because such maps are determined by the images of the frame. The determinants
for all covectors change by one factor, so their ratios are invariant.

## Main results

* `BundleQuotient.Setting.IsUniversal.exists_isFrameAction`: the action.
* `BundleQuotient.Setting.IsUniversal.mem_invariants`: the ratios of the determinants are invariant.
-/

noncomputable section

universe u

open TensorProduct RightComodule
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

namespace BundleQuotient

variable {k H : Type u} [Field k] {C : TwoChartCurve k} [CommRing H] [HopfAlgebra k H]
  {D : Setting C H} {l l' : Fin (D.r * D.e) → Fin D.r → k}

/-- An invertible matrix in blocks carries frames with an invertible determinant to such frames. -/
theorem Setting.IsThetaFrame.twistFrame {R : Type u} [CommRing R] [Algebra k R]
    {T : TwoChartTorsor H C R} {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c}
    (hw : D.IsThetaFrame l T w) (V : (Matrix (Fin D.a) (Fin D.a) R)ˣ)
    (hV : ∀ i j, D.frameBlock i ≠ D.frameBlock j → V.1 i j = 0) :
    D.IsThetaFrame l T (T.twistFrame D.c V.1 w) := by
  refine hw.of_isFrame (hw.isFrame.changeFrame V) fun j ↦
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [D.component_baseSMul]
  by_cases hij : D.frameBlock j = D.frameBlock i
  · rw [hij, D.component_eq_self_iff.2 ⟨hw.fst_eq_zero i, hw.snd_eq_zero i⟩]
  · simp [hV j i hij, TwoChartTorsor.baseSMul]

variable {B L : Type u} [CommRing B] [Algebra k B] {U : TwoChartTorsor H C B}
  {v : Fin D.a → U.P₀.rows D.c × U.P₁.rows D.c} [CommRing L] [HopfAlgebra k L]
  {g : Fin D.a → Fin D.a → L}

/-- Maps from the universal family with the same images of the frame have the same parameters. -/
theorem Setting.IsUniversal.algHom_ext (hU : D.IsUniversal l U v) {S : Type u} [CommRing S]
    [Algebra k S] {ψ ψ' : B →ₐ[k] S} {T : TwoChartTorsor H C S} (h : TwoChartTorsor.Hom ψ U T)
    (h' : TwoChartTorsor.Hom ψ' U T) (he : h.mapPair ∘ v = h'.mapPair ∘ v) : ψ = ψ' :=
  (hU.existsUnique S T _ (hU.isThetaFrame.map h)).unique ⟨h, fun _ ↦ rfl⟩
    ⟨h', fun j ↦ (congrFun he j).symm⟩

/-- The matrix of a point of the group of invertible matrices in blocks is invertible. -/
theorem IsBlockLinear.isUnit {a : ℕ} {block : Fin a → ℕ} {g : Fin a → Fin a → L}
    (hg : IsBlockLinear k block g) {S : Type u} [CommRing S] [Algebra k S] (γ : L →ₐ[k] S) :
    IsUnit (Matrix.of fun i j ↦ γ (g i j)) := by
  have h : (Matrix.of fun i j ↦ γ (g i j)) *
      (Matrix.of fun i j ↦ γ (HopfAlgebra.antipode k (g i j))) = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, ← map_mul, ← map_sum]
    rw [hg.isComatrix.sum_mul_antipode, Matrix.one_apply]
    simp [apply_ite γ]
  exact ⟨⟨_, _, h, mul_eq_one_comm.1 h⟩, rfl⟩

/-- Changes of the frame by the group of invertible matrices in blocks change the parameters. -/
theorem Setting.IsUniversal.exists_algHom (hg : IsBlockLinear k D.frameBlock g)
    (hU : D.IsUniversal l U v) :
    ∃ ρ : B →ₐ[k] B ⊗[k] L, ∀ (S : Type u) [CommRing S] [Algebra k S] (ψ : B →ₐ[k] S)
      (γ : L →ₐ[k] S) (T : TwoChartTorsor H C S) (h : TwoChartTorsor.Hom ψ U T),
      ∃ h' : TwoChartTorsor.Hom
        ((Algebra.TensorProduct.lift ψ γ fun _ _ ↦ Commute.all _ _).comp ρ) U T,
        h'.mapPair ∘ v = T.twistFrame D.c (Matrix.of fun j i ↦ γ (g i j)) (h.mapPair ∘ v) := by
  obtain ⟨T₀, ⟨h₀⟩⟩ := U.exists_hom (Algebra.TensorProduct.includeLeft : B →ₐ[k] B ⊗[k] L)
  obtain ⟨V, hV⟩ := (Matrix.isUnit_transpose _).2
    (hg.isUnit (Algebra.TensorProduct.includeRight : L →ₐ[k] B ⊗[k] L))
  obtain ⟨ρ, ⟨h₁, hh₁⟩, -⟩ := hU.existsUnique _ T₀ _ ((hU.isThetaFrame.map h₀).twistFrame V
    fun i j hij ↦ by
      rw [hV, Matrix.transpose_apply, Matrix.of_apply, hg.eq_zero_of_block_ne j i hij.symm,
        map_zero])
  refine ⟨ρ, fun S _ _ ψ γ T h ↦ ?_⟩
  obtain ⟨e, he⟩ := h₀.exists_factor
    (χ := Algebra.TensorProduct.lift ψ γ fun _ _ ↦ Commute.all _ _)
    (AlgHom.ext fun b ↦ by simp) h
  refine ⟨e.comp h₁, ?_⟩
  have h₂ : (e.comp h₁).mapPair ∘ v = e.mapPair ∘ h₁.mapPair ∘ v :=
    funext fun j ↦ TwoChartTorsor.Hom.mapPair_comp _ _ _
  rw [h₂, show h₁.mapPair ∘ v = _ from funext hh₁, e.mapPair_twistFrame, hV,
    TwoChartTorsor.Hom.mapPair_comp_eq he]
  congr 1
  ext j i
  simp

/-- **The group of invertible matrices in blocks acts** on the universal family. -/
theorem Setting.IsUniversal.exists_isFrameAction (hg : IsBlockLinear k D.frameBlock g)
    (hU : D.IsUniversal l U v) :
    ∃ (P : RightComodule k L B) (hP : P.IsAlgebraCoaction), D.IsFrameAction U v g hP := by
  obtain ⟨ρ, hρ⟩ := hU.exists_algHom hg
  have hmul (S : Type u) [CommRing S] [Algebra k S] (ψ : B →ₐ[k] S) {γ₁ γ₂ γ : L →ₐ[k] S}
      (hγ : ∀ i j, γ (g i j) = ∑ l, γ₁ (g i l) * γ₂ (g l j)) (b : B) :
      Algebra.TensorProduct.lift
          ((Algebra.TensorProduct.lift ψ γ₁ fun _ _ ↦ Commute.all _ _).comp ρ) γ₂
          (fun _ _ ↦ Commute.all _ _) (ρ b) =
        Algebra.TensorProduct.lift ψ γ (fun _ _ ↦ Commute.all _ _) (ρ b) := by
    obtain ⟨T, ⟨h⟩⟩ := U.exists_hom ψ
    obtain ⟨h₁, hh₁⟩ := hρ S ψ γ₁ T h
    obtain ⟨h₂, hh₂⟩ := hρ S _ γ₂ T h₁
    obtain ⟨h₃, hh₃⟩ := hρ S ψ γ T h
    refine DFunLike.congr_fun (hU.algHom_ext h₂ h₃ ?_) b
    rw [hh₂, hh₁, hh₃, TwoChartTorsor.twistFrame_twistFrame]
    congr 1
    ext a b
    simp [Matrix.mul_apply, hγ, mul_comm]
  have hone : (Algebra.TensorProduct.lift (AlgHom.id k B)
      ((Algebra.ofId k B).comp (Bialgebra.counitAlgHom k L)) fun _ _ ↦ Commute.all _ _).comp ρ =
        AlgHom.id k B := by
    obtain ⟨h, hh⟩ := hρ B (AlgHom.id k B) ((Algebra.ofId k B).comp (Bialgebra.counitAlgHom k L)) U
      (TwoChartTorsor.Hom.id U)
    refine hU.algHom_ext h (TwoChartTorsor.Hom.id U) ?_
    rw [hh]
    convert TwoChartTorsor.twistFrame_one _
    ext i j
    simp [hg.isComatrix.2, Matrix.one_apply, eq_comm, apply_ite (Algebra.ofId k B)]
  have hassoc : TensorProduct.assoc k B L L ∘ₗ ρ.toLinearMap.rTensor L ∘ₗ ρ.toLinearMap =
      (Coalgebra.comul (R := k) (A := L)).lTensor B ∘ₗ ρ.toLinearMap := by
    let i : L ⊗[k] L →ₐ[k] B ⊗[k] (L ⊗[k] L) := Algebra.TensorProduct.includeRight
    refine LinearMap.ext fun b ↦ ?_
    have h := hmul (B ⊗[k] (L ⊗[k] L)) Algebra.TensorProduct.includeLeft
      (γ₁ := i.comp Algebra.TensorProduct.includeLeft)
      (γ₂ := i.comp Algebra.TensorProduct.includeRight) (γ := i.comp (Bialgebra.comulAlgHom k L))
      (fun a b ↦ by simp [hg.isComatrix.1, i]) b
    refine (?_ : TensorProduct.assoc k B L L (ρ.toLinearMap.rTensor L (ρ b)) = _).trans (h.trans
      (?_ : _ = (Coalgebra.comul (R := k) (A := L)).lTensor B (ρ b)))
    · induction ρ b using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul b x =>
        rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.toLinearMap_apply,
          AlgHom.comp_apply]
        induction ρ b using TensorProduct.induction_on with
        | zero => simp
        | add z w hz hw => simp only [map_add, add_tmul, add_mul, hz, hw]
        | tmul b y => simp [i]
    · induction ρ b using TensorProduct.induction_on with
      | zero => simp
      | add z w hz hw => simp only [map_add, hz, hw]
      | tmul b x => simp [i]
  have hcounit : TensorProduct.rid k B ∘ₗ (Coalgebra.counit (R := k) (A := L)).lTensor B ∘ₗ
      ρ.toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun b ↦ Eq.trans ?_ (DFunLike.congr_fun hone b)
    change TensorProduct.rid k B ((Coalgebra.counit (R := k) (A := L)).lTensor B (ρ b)) =
      Algebra.TensorProduct.lift _ _ (fun _ _ ↦ Commute.all _ _) (ρ b)
    induction ρ b using TensorProduct.induction_on with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul b x => simp [Algebra.ofId_apply, Algebra.smul_def, mul_comm]
  refine ⟨_, isAlgebraCoaction_ofAlgHom hassoc hcounit, fun S _ _ ψ γ T h ↦ ?_⟩
  obtain ⟨h', hh'⟩ := hρ S ψ γ T h
  exact ⟨h', congrFun hh'⟩

/-- **The ratios of the determinants are invariant.** -/
theorem Setting.IsUniversal.mem_invariants (hg : IsBlockLinear k D.frameBlock g)
    (hU : D.IsUniversal l U v) {P : RightComodule k L B} {hP : P.IsAlgebraCoaction}
    (hv : D.IsFrameAction U v g hP) {G₀ G₁} (hG : U.IsGram D.σ v G₀ G₁) {f : B}
    (hf : f * D.theta l l G₀ = D.theta l' l G₀) : f ∈ P.invariants := by
  let ι : B →ₐ[k] B ⊗[k] L := Algebra.TensorProduct.includeLeft
  obtain ⟨T, ⟨h⟩⟩ := U.exists_hom ι
  obtain ⟨h', hh'⟩ := hv _ ι Algebra.TensorProduct.includeRight T h
  have hρ : (Algebra.TensorProduct.lift ι Algebra.TensorProduct.includeRight
      fun _ _ ↦ Commute.all _ _).comp hP.algHom = hP.algHom := by
    rw [Algebra.TensorProduct.lift_includeLeft_includeRight, AlgHom.id_comp]
  let M : Matrix (Fin D.a) (Fin D.a) (B ⊗[k] L) := Matrix.of fun i j ↦
    (Algebra.TensorProduct.includeRight : L →ₐ[k] B ⊗[k] L) (g i j)
  have hθ (x : Fin (D.r * D.e) → Fin D.r → k) : hP.algHom (D.theta x l G₀) =
      M.det ^ (2 * D.r) * ι (D.theta x l G₀) := by
    rw [← theta_map, ← theta_map, ← D.theta_mul_mul,
      ← ((hG.map h').unique ((hG.map h).mul_mul (M := M) fun j ↦ (hh' j).symm)).1, hρ]
  have hu : IsUnit (M.det ^ (2 * D.r) * ι (D.theta l l G₀)) :=
    (((Matrix.isUnit_iff_isUnit_det M).1 (hg.isUnit _)).pow _).mul
      ((hU.isThetaFrame.isUnit_theta G₀ G₁ hG).map ι)
  refine RightComodule.mem_invariants.2 (hu.mul_right_cancel ?_)
  have hf' := congrArg hP.algHom hf
  rw [map_mul, hθ, hθ, ← hf, map_mul] at hf'
  exact hf'.trans (mul_left_comm _ _ _)

end BundleQuotient
