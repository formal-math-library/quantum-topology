/-
The tangent spaces of the universal family with a frame in blocks.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Dimension
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Exists
import Canon.Lemmas.FurtherProofs.BundleQuotient.BlockDerivations
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameAction
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameBlocks
import Canon.Lemmas.FurtherProofs.BundleQuotient.Smooth

/-!
# Tangent spaces of the universal family with a frame in blocks

The tangent spaces of the parameters of the universal family with a frame in blocks have the
dimension of the group of invertible matrices in blocks, plus that of the deformations of a torsor,
less that of its automorphisms. To see this, compare with the universal framed families without
blocks: their tangent vectors are the changes of a frame in blocks by any matrix.

## Main results

* `BundleQuotient.Setting.IsUniversal.finrank_derivation_eq`
-/

noncomputable section

open ClassicalLanglands.BunG TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (PointDerivation)

universe u

namespace BundleQuotient

variable {k : Type u} [Field k]

/-- The dimension of the target of a surjection from a product. -/
theorem finrank_add_finrank_eq {V W E : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    [AddCommGroup W] [Module k W] [AddCommGroup E] [Module k E] [Module.Finite k E]
    {Λ : E × W →ₗ[k] V} (hΛ : Function.Surjective Λ) {E' : Submodule k E}
    (h : ∀ m, Λ m = 0 → m.1 ∈ E') (h' : ∀ X ∈ E', ∃ w, Λ (X, w) = 0)
    (h0 : ∀ w, Λ (0, w) = 0 → w = 0) :
    Module.finrank k V + Module.finrank k E' = Module.finrank k E + Module.finrank k W := by
  have : Module.Finite k W :=
    .of_injective (Λ ∘ₗ LinearMap.inr k _ _) ((injective_iff_map_eq_zero _).2 h0)
  let π : LinearMap.ker Λ →ₗ[k] E' :=
    (LinearMap.fst k _ _ ∘ₗ (LinearMap.ker Λ).subtype).codRestrict _ fun m ↦ h m m.2
  have hπ : Function.Bijective π := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun m hm ↦ ?_, fun X ↦ ?_⟩
    · obtain ⟨⟨X, w⟩, hm'⟩ := m
      obtain rfl : X = 0 := congrArg Subtype.val hm
      obtain rfl := h0 w hm'
      rfl
    · obtain ⟨w, hw⟩ := h' X X.2
      exact ⟨⟨(X, w), hw⟩, rfl⟩
  have h1 := Λ.finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.2 hΛ, finrank_top, (LinearEquiv.ofBijective π hπ).finrank_eq,
    Module.finrank_prod] at h1

section Derivation

variable {A : Type u} [CommRing A] [Algebra k A] [Algebra A k] [IsScalarTower k A k]

/-- A point derivation as a map to the dual numbers. -/
theorem exists_algHom_snd_eq (δ : Derivation k A k) : ∃ ψ : A →ₐ[k] TrivSqZeroExt k k,
    (TrivSqZeroExt.fstHom k k k).comp ψ = IsScalarTower.toAlgHom k A k ∧
      ∀ b, (ψ b).snd = δ b := by
  have h (x y) : δ (x * y) = IsScalarTower.toAlgHom k A k x • δ y +
      IsScalarTower.toAlgHom k A k y • δ x :=
    (δ.leibniz x y).trans (by rw [Algebra.smul_def x, Algebra.smul_def y]; rfl)
  exact ⟨pointAlgHom _ (δ : A →ₗ[k] k) h, AlgHom.ext fun b ↦ (pointAlgHom_apply _ _ h b).1,
    fun b ↦ (pointAlgHom_apply _ _ h b).2⟩

/-- The universal map of a family of point derivations. -/
theorem exists_algHom_snd_apply_eq {M : Type u} [AddCommGroup M] [Module k M]
    (q : M →ₗ[k] Derivation k A k) : ∃ ψ : A →ₐ[k] TrivSqZeroExt k (M →ₗ[k] k),
      (TrivSqZeroExt.fstHom k k (M →ₗ[k] k)).comp ψ = IsScalarTower.toAlgHom k A k ∧
        ∀ b m, (ψ b).snd m = q m b := by
  let ev : A →ₗ[k] (M →ₗ[k] k) :=
    { toFun := fun x ↦
        { toFun := fun m ↦ q m x
          map_add' := fun _ _ ↦ by rw [map_add]; rfl
          map_smul' := fun _ _ ↦ by rw [map_smul]; rfl }
      map_add' := fun x y ↦ LinearMap.ext fun m ↦ (q m).map_add x y
      map_smul' := fun t x ↦ LinearMap.ext fun m ↦ (q m).map_smul t x }
  have h (x y) : ev (x * y) = IsScalarTower.toAlgHom k A k x • ev y +
      IsScalarTower.toAlgHom k A k y • ev x := LinearMap.ext fun m ↦
    ((q m).leibniz x y).trans (by rw [Algebra.smul_def x, Algebra.smul_def y]; rfl)
  exact ⟨pointAlgHom _ ev h, AlgHom.ext fun b ↦ (pointAlgHom_apply _ _ h b).1,
    fun b m ↦ LinearMap.congr_fun (pointAlgHom_apply _ _ h b).2 m⟩

/-- The point derivation of a map to the dual numbers. -/
theorem exists_derivation_eq_snd {ψ : A →ₐ[k] TrivSqZeroExt k k}
    (hψ : (TrivSqZeroExt.fstHom k k k).comp ψ = IsScalarTower.toAlgHom k A k) :
    ∃ δ : Derivation k A k, ∀ b, (ψ b).snd = δ b := by
  obtain ⟨ρ, hρ⟩ := TwoChartTorsor.exists_derivationFamily hψ
    (LinearMap.id : (k →ₗ[k] k) →ₗ[k] k →ₗ[k] k)
  exact ⟨ρ LinearMap.id, fun b ↦ (hρ LinearMap.id b).symm⟩

end Derivation

end BundleQuotient

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k} {n : ℕ}
  {c : Fin n → Fin n → H} {W : Type u} [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W]
  [IsCentralScalar k W] {T₀ : TwoChartTorsor H C k} {T : TwoChartTorsor H C (TrivSqZeroExt k W)}

/-- The matrices `1 + X` and `1 - X` are inverse to each other. -/
theorem twistFrame_twistFrame_neg {p : ℕ} (X : Matrix (Fin p) (Fin p) W)
    (x : Fin p → T.P₀.rows c × T.P₁.rows c) :
    T.twistFrame c (oneAddInr k X).1 (T.twistFrame c (oneAddInr k (-X)).1 x) = x := by
  have h : (oneAddInr k X).1 * (oneAddInr k (-X)).1 = 1 := by
    rw [← Units.val_mul, oneAddInr_mul, add_neg_cancel, oneAddInr_zero, Units.val_one]
  rw [twistFrame_twistFrame, h, twistFrame_one]

/-- Frames of a deformation with the same reduction differ by a matrix `1 + X`. -/
theorem exists_oneAddInr (hc : FDComod.IsComatrix (k := k) c)
    (h : Hom (TrivSqZeroExt.fstHom k k W) T T₀) {j : ℤ} (hj : Function.Surjective (T.cech c j))
    {p : ℕ} {x y : Fin p → T.P₀.rows c × T.P₁.rows c} (hx : T.IsFrame c j x)
    (hy : T.IsFrame c j y) (hxy : h.mapPair ∘ x = h.mapPair ∘ y) :
    ∃ X : Matrix (Fin p) (Fin p) W, T.twistFrame c (oneAddInr k X).1 x = y := by
  obtain ⟨M, hM, -⟩ := hx.existsUnique_changeFrame hy
  have hM' : T.twistFrame c M.1 x = y := funext hM
  have h1 := h.mapPair_twistFrame M.1 x
  rw [hM', ← hxy] at h1
  have h2 : Units.map (TrivSqZeroExt.fstHom k k W).toRingHom.mapMatrix.toMonoidHom M = 1 :=
    ((h.isFrame hc hj hx).existsUnique_changeFrame (h.isFrame hc hj hx)).unique
      (congr_fun h1.symm) (congr_fun (twistFrame_one _))
  exact ⟨_, (congrArg (T.twistFrame c · x)
    (ClassicalLanglands.BunG.eq_oneAddInr_of_map_fst (congrArg Units.val h2))).symm.trans hM'⟩

end ClassicalLanglands.BunG.TwoChartTorsor

namespace BundleQuotient

open ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] {C : TwoChartCurve k} [CommRing H] [HopfAlgebra k H]
  {D : Setting C H} {l : Fin (D.r * D.e) → Fin D.r → k} {B : Type u} [CommRing B] [Algebra k B]
  {U : TwoChartTorsor H C B} {v : Fin D.a → U.P₀.rows D.c × U.P₁.rows D.c}
  [Algebra B k] [IsScalarTower k B k] {F : UniversalFrames C D.c D.m D.a} {i : F.ι}
  [Algebra (F.B i) k] [IsScalarTower k (F.B i) k] {T₀ : TwoChartTorsor H C k}
  {h₀ : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k B k) U T₀}
  {h₁ : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k (F.B i) k) (F.U i) T₀}

/-- A change of the frame at first order. -/
theorem Setting.IsUniversal.exists_twist (hU : D.IsUniversal l U v)
    (he : h₁.mapPair ∘ F.v i = h₀.mapPair ∘ v) {W : Type u} [AddCommGroup W] [Module k W]
    [Module kᵐᵒᵖ W] [IsCentralScalar k W] {T : TwoChartTorsor H C (TrivSqZeroExt k W)}
    {ψ : B →ₐ[k] TrivSqZeroExt k W}
    (hψ : (TrivSqZeroExt.fstHom k k W).comp ψ = IsScalarTower.toAlgHom k B k)
    (h : TwoChartTorsor.Hom ψ U T) (X : Matrix (Fin D.a) (Fin D.a) W) :
    ∃ (ψ' : F.B i →ₐ[k] TrivSqZeroExt k W) (h' : TwoChartTorsor.Hom ψ' (F.U i) T),
      (TrivSqZeroExt.fstHom k k W).comp ψ' = IsScalarTower.toAlgHom k (F.B i) k ∧
        h'.mapPair ∘ F.v i = T.twistFrame D.c (oneAddInr k X).1 (h.mapPair ∘ v) := by
  obtain ⟨r, hr⟩ := h.exists_factor hψ.symm h₀
  have hθ := hU.isThetaFrame.map h
  obtain ⟨ψ', h', hv', hψ', -⟩ := F.exists_extend i (f := TrivSqZeroExt.fstHom k k W)
    (fun x ↦ ⟨TrivSqZeroExt.inl x, TrivSqZeroExt.fst_inl W x⟩)
    (fun x hx ↦ mem_nilradical.2 ⟨2, by
      have h0 : TrivSqZeroExt.fst x = 0 := hx
      ext <;> simp [pow_two, h0]⟩) hθ.surjective_cech
    (w := T.twistFrame D.c (oneAddInr k X).1 (h.mapPair ∘ v))
    (hθ.isFrame.changeFrame (oneAddInr k X)) r h₁
    (by rw [r.mapPair_twistFrame, map_fst_oneAddInr, twistFrame_one, Hom.mapPair_comp_eq hr, he])
  exact ⟨ψ', h', hψ', hv'⟩

omit [Algebra B k] [IsScalarTower k B k] [Algebra (F.B i) k] [IsScalarTower k (F.B i) k] in
/-- Changes of frames at first order go to such changes. -/
theorem comp_mapPair_twistFrame {W : Type u} [AddCommGroup W] [Module k W] [Module kᵐᵒᵖ W]
    [IsCentralScalar k W] {T : TwoChartTorsor H C (TrivSqZeroExt k W)}
    {S : TwoChartTorsor H C (TrivSqZeroExt k k)} {ψ : B →ₐ[k] TrivSqZeroExt k W}
    {χ : B →ₐ[k] TrivSqZeroExt k k} {ψ' : F.B i →ₐ[k] TrivSqZeroExt k W}
    {h : TwoChartTorsor.Hom ψ U T} {e : W →ₗ[k] k}
    {g : TwoChartTorsor.Hom (TrivSqZeroExt.map e) T S} {h₂ : TwoChartTorsor.Hom χ U S}
    (hg : (g.comp h).maps = h₂.maps) {h' : TwoChartTorsor.Hom ψ' (F.U i) T}
    {X : Matrix (Fin D.a) (Fin D.a) W}
    (hv : h'.mapPair ∘ F.v i = T.twistFrame D.c (oneAddInr k X).1 (h.mapPair ∘ v)) :
    (g.comp h').mapPair ∘ F.v i =
      S.twistFrame D.c (oneAddInr k (X.map e)).1 (h₂.mapPair ∘ v) := by
  rw [← Hom.mapPair_comp_eq (e := g.comp h') rfl, hv, g.mapPair_twistFrame, map_oneAddInr,
    Hom.mapPair_comp_eq hg]

variable (v F i) in
/-- The parameters `δ'` are those of the family with the parameters `δ` and the frame changed by
`1 + X`. -/
def IsFrameChange (X : Matrix (Fin D.a) (Fin D.a) k) (δ : Derivation k B k)
    (δ' : Derivation k (F.B i) k) : Prop :=
  ∃ (S : TwoChartTorsor H C (TrivSqZeroExt k k)) (ψ : B →ₐ[k] TrivSqZeroExt k k)
    (ψ' : F.B i →ₐ[k] TrivSqZeroExt k k) (h : TwoChartTorsor.Hom ψ U S)
    (h' : TwoChartTorsor.Hom ψ' (F.U i) S),
    ((TrivSqZeroExt.fstHom k k k).comp ψ = IsScalarTower.toAlgHom k B k ∧ ∀ b, (ψ b).snd = δ b) ∧
      ((TrivSqZeroExt.fstHom k k k).comp ψ' = IsScalarTower.toAlgHom k (F.B i) k ∧
        ∀ b, (ψ' b).snd = δ' b) ∧
      h'.mapPair ∘ F.v i = S.twistFrame D.c (oneAddInr k X).1 (h.mapPair ∘ v)

/-- Changes of the frame and the parameters change the parameters of a universal framed family
linearly. -/
theorem Setting.IsUniversal.exists_linearMap (hU : D.IsUniversal l U v)
    (he : h₁.mapPair ∘ F.v i = h₀.mapPair ∘ v) {M : Type u} [AddCommGroup M] [Module k M]
    (p : M →ₗ[k] Matrix (Fin D.a) (Fin D.a) k) (q : M →ₗ[k] Derivation k B k) :
    ∃ Λ : M →ₗ[k] Derivation k (F.B i) k, ∀ m δ, IsFrameChange v F i (p m) (q m) δ → Λ m = δ := by
  obtain ⟨ψe, hψe, hqe⟩ := exists_algHom_snd_apply_eq q
  let Xu : Matrix (Fin D.a) (Fin D.a) (M →ₗ[k] k) := Matrix.of fun i j ↦
    Matrix.entryLinearMap k k i j ∘ₗ p
  obtain ⟨Te, ⟨hte⟩⟩ := U.exists_hom ψe
  obtain ⟨ψ', h', hψ', hv'⟩ := hU.exists_twist he hψe hte Xu
  obtain ⟨e, he'⟩ : ∃ e : M →ₗ[k] (M →ₗ[k] k) →ₗ[k] k, ∀ m w, e m w = w m :=
    ⟨LinearMap.applyₗ, fun _ _ ↦ rfl⟩
  obtain ⟨Λ, hΛ⟩ := exists_derivationFamily hψ' e
  refine ⟨Λ, fun m δ hm ↦ Derivation.ext fun b ↦ ?_⟩
  obtain ⟨S, ψ, ψ'', h, h'', ⟨hψ, hδ⟩, ⟨-, hδ'⟩, hv''⟩ := hm
  have hmap : ψ = (TrivSqZeroExt.map (e m)).comp ψe := AlgHom.ext fun x ↦
    TrivSqZeroExt.ext ((DFunLike.congr_fun (hψ.trans hψe.symm) x).trans (by simp))
      ((hδ x).trans (by simp [he', hqe]))
  obtain ⟨g, hg⟩ := hte.exists_factor hmap h
  have hX : Xu.map (e m) = p m := Matrix.ext fun i j ↦ he' _ _
  have h1 := (F.maps_eq i (g.comp h') h'' ((comp_mapPair_twistFrame hg hv').trans
    (hX.symm ▸ hv''.symm))).1
  rw [← hδ', ← h1, hΛ]
  simp

/-- Every change of the frame and the parameters gives parameters of a universal framed family. -/
theorem Setting.IsUniversal.exists_isFrameChange (hU : D.IsUniversal l U v)
    (he : h₁.mapPair ∘ F.v i = h₀.mapPair ∘ v) (X : Matrix (Fin D.a) (Fin D.a) k)
    (δ : Derivation k B k) : ∃ δ', IsFrameChange v F i X δ δ' := by
  obtain ⟨ψ, hψ, hδ⟩ := exists_algHom_snd_eq δ
  obtain ⟨S, ⟨h⟩⟩ := U.exists_hom ψ
  obtain ⟨ψ', h', hψ', hv⟩ := hU.exists_twist he hψ h X
  obtain ⟨δ', hδ'⟩ := exists_derivation_eq_snd hψ'
  exact ⟨δ', S, ψ, ψ', h, h', ⟨hψ, hδ⟩, ⟨hψ', hδ'⟩, hv⟩

/-- A change that gives the constant parameters gives a trivial family. -/
theorem IsFrameChange.exists_hom {X : Matrix (Fin D.a) (Fin D.a) k} {δ : Derivation k B k}
    (h : IsFrameChange v F i X δ 0) (he : h₁.mapPair ∘ F.v i = h₀.mapPair ∘ v) :
    ∃ (S : TwoChartTorsor H C (TrivSqZeroExt k k)) (ψ : B →ₐ[k] TrivSqZeroExt k k)
      (h : TwoChartTorsor.Hom ψ U S)
      (s : TwoChartTorsor.Hom (TrivSqZeroExt.inlAlgHom k k k) T₀ S), (∀ b, (ψ b).snd = δ b) ∧
      s.mapPair ∘ h₀.mapPair ∘ v = S.twistFrame D.c (oneAddInr k X).1 (h.mapPair ∘ v) := by
  obtain ⟨S, ψ, ψ', h, h', ⟨-, hδ⟩, ⟨hψ', h0⟩, hv⟩ := h
  obtain ⟨s, hs⟩ := h₁.exists_factor (χ := TrivSqZeroExt.inlAlgHom k k k)
    (AlgHom.ext fun b ↦ TrivSqZeroExt.ext (DFunLike.congr_fun hψ' b) (h0 b)) h'
  exact ⟨S, ψ, h, s, hδ, he ▸ (Hom.mapPair_comp_eq hs _).trans hv⟩

/-- Only the trivial change of the parameters changes nothing. -/
theorem Setting.IsUniversal.eq_zero_of_isFrameChange (hU : D.IsUniversal l U v)
    (he : h₁.mapPair ∘ F.v i = h₀.mapPair ∘ v) {δ : Derivation k B k}
    (h : IsFrameChange v F i 0 δ 0) : δ = 0 := by
  obtain ⟨S, ψ, h, s, hδ, hs⟩ := h.exists_hom he
  rw [oneAddInr_zero, Units.val_one, twistFrame_one] at hs
  refine Derivation.ext fun b ↦ ?_
  rw [← hδ, ← hU.algHom_ext (s.comp h₀) h ((Hom.mapPair_comp_eq rfl v).symm.trans hs)]
  rfl

/-- A change of the frame that a change of the parameters undoes is in blocks. -/
theorem Setting.IsUniversal.mem_blockMatrices (hU : D.IsUniversal l U v)
    (he : h₁.mapPair ∘ F.v i = h₀.mapPair ∘ v) {X : Matrix (Fin D.a) (Fin D.a) k}
    {δ : Derivation k B k} (h : IsFrameChange v F i X δ 0) :
    X ∈ blockMatrices k D.frameBlock := fun i j hij ↦ by
  obtain ⟨S, ψ, h, s, -, hs⟩ := h.exists_hom he
  have hθ := hU.isThetaFrame.map h
  have hθ' := (hU.isThetaFrame.map h₀).map s
  have h1 := D.eq_zero_of_sum_baseSMul hθ.isFrame hθ.component_eq_self
    (r := (oneAddInr k X).1 i) (b := D.frameBlock i) (by
      have h2 := hθ'.component_eq_self i
      rw [hs] at h2
      exact h2) hij.symm
  have hij' : i ≠ j := fun h ↦ hij (congrArg _ h)
  simpa [oneAddInr, hij'] using congrArg TrivSqZeroExt.snd h1

/-- Deformations of a frame with an invertible determinant come from the universal family. -/
theorem Setting.IsUniversal.exists_hom_of_isThetaFrame (hU : D.IsUniversal l U v)
    {S : TwoChartTorsor H C (TrivSqZeroExt k k)} {w : Fin D.a → S.P₀.rows D.c × S.P₁.rows D.c}
    (hw : D.IsThetaFrame l S w) (r : TwoChartTorsor.Hom (TrivSqZeroExt.fstHom k k k) S T₀)
    (hr : r.mapPair ∘ w = h₀.mapPair ∘ v) :
    ∃ (ψ : B →ₐ[k] TrivSqZeroExt k k) (h : TwoChartTorsor.Hom ψ U S) (δ : Derivation k B k),
      ((TrivSqZeroExt.fstHom k k k).comp ψ = IsScalarTower.toAlgHom k B k ∧
        ∀ b, (ψ b).snd = δ b) ∧ h.mapPair ∘ v = w := by
  obtain ⟨ψ, ⟨h, hh⟩, -⟩ := hU.existsUnique _ S w hw
  have hv : h.mapPair ∘ v = w := funext hh
  have hψ := hU.algHom_ext (r.comp h) h₀ ((Hom.mapPair_comp_eq rfl v).symm.trans (hv.symm ▸ hr))
  obtain ⟨δ, hδ⟩ := exists_derivation_eq_snd hψ
  exact ⟨ψ, h, δ, ⟨hψ, hδ⟩, hv⟩

/-- Every change in blocks of the frame is undone by a change of the parameters. -/
theorem Setting.IsUniversal.exists_isFrameChange_zero (hU : D.IsUniversal l U v)
    (he : h₁.mapPair ∘ F.v i = h₀.mapPair ∘ v) {X : Matrix (Fin D.a) (Fin D.a) k}
    (hX : X ∈ blockMatrices k D.frameBlock) : ∃ δ, IsFrameChange v F i X δ 0 := by
  obtain ⟨S, r, s, hs⟩ := exists_trivialDeformation T₀ k
  have hw : D.IsThetaFrame l S
      (S.twistFrame D.c (oneAddInr k (-X)).1 (s.mapPair ∘ h₀.mapPair ∘ v)) :=
    ((hU.isThetaFrame.map h₀).map s).twistFrame (oneAddInr k (-X)) fun i j hij ↦ by
      have hij' : i ≠ j := fun h ↦ hij (congrArg _ h)
      simp [oneAddInr, hij', hX i j hij]
  obtain ⟨ψ, h, δ, hψ, hv⟩ := hU.exists_hom_of_isThetaFrame hw r
    (mapPair_twistFrame_oneAddInr r s hs (-X) (h₀.mapPair ∘ v))
  refine ⟨δ, S, ψ, _, h, s.comp h₁, hψ, ⟨AlgHom.ext fun b ↦ rfl, fun b ↦ rfl⟩, ?_⟩
  rw [hv, twistFrame_twistFrame_neg, ← he]
  exact (Hom.mapPair_comp_eq rfl _).symm

/-- Every universal framed family comes from a frame in blocks, at first order. -/
theorem Setting.IsUniversal.exists_isFrameChange_eq (hU : D.IsUniversal l U v)
    (he : h₁.mapPair ∘ F.v i = h₀.mapPair ∘ v) (δ' : Derivation k (F.B i) k) :
    ∃ X δ, IsFrameChange v F i X δ δ' := by
  obtain ⟨ψ', hψ', hδ'⟩ := exists_algHom_snd_eq δ'
  obtain ⟨S, ⟨h'⟩⟩ := (F.U i).exists_hom ψ'
  obtain ⟨r, hr⟩ := h'.exists_factor hψ'.symm h₁
  obtain ⟨w, hw, hwv⟩ := (hU.isThetaFrame.map h₀).exists_lift
    (fun x ↦ ⟨TrivSqZeroExt.inl x, TrivSqZeroExt.fst_inl k x⟩)
    (fun x hx ↦ mem_nilradical.2 ⟨2, by
      have h0 : TrivSqZeroExt.fst x = 0 := hx
      ext <;> simp [pow_two, h0]⟩) r
  obtain ⟨ψ, h, δ, hψ, rfl⟩ := hU.exists_hom_of_isThetaFrame hw r hwv
  obtain ⟨X, hX⟩ := exists_oneAddInr D.isComatrix r (surjective_cech_mono hw.surjective_cech
    (sub_le_self _ zero_le_one)) hw.isFrame (h'.isFrame D.isComatrix (F.surjective_cech_twist i)
      (F.isFrame i)) (hwv.trans (he.symm.trans (Hom.mapPair_comp_eq hr _).symm))
  exact ⟨X, δ, S, ψ, ψ', h, h', hψ, ⟨hψ', hδ'⟩, hX.symm⟩

/-- The tangent spaces of the universal framed families at a family with a frame in blocks. -/
theorem Setting.IsUniversal.finrank_derivation_add (hU : D.IsUniversal l U v)
    (he : h₁.mapPair ∘ F.v i = h₀.mapPair ∘ v) :
    Module.finrank k (Derivation k (F.B i) k) + Module.finrank k (blockMatrices k D.frameBlock) =
      D.a ^ 2 + Module.finrank k (Derivation k B k) := by
  obtain ⟨Λ, hΛ⟩ := hU.exists_linearMap he
    (M := Matrix (Fin D.a) (Fin D.a) k × Derivation k B k) (LinearMap.fst k _ _)
    (LinearMap.snd k _ _)
  have hker (m) (hm : Λ m = 0) : IsFrameChange v F i m.1 m.2 0 := by
    obtain ⟨δ', h⟩ := hU.exists_isFrameChange he m.1 m.2
    rwa [← hm, hΛ m δ' h]
  have := F.finitePresentation i
  have := Derivation.finite_of_finiteType (k := k) (B := F.B i)
  refine (finrank_add_finrank_eq (Λ := Λ) (fun δ' ↦ ?_)
    (fun m hm ↦ hU.mem_blockMatrices he (hker m hm)) (fun X hX ↦ ?_)
    fun δ hδ ↦ hU.eq_zero_of_isFrameChange he (hker _ hδ)).trans (by
      simp [Module.finrank_matrix, sq])
  · obtain ⟨X, δ, h⟩ := hU.exists_isFrameChange_eq he δ'
    exact ⟨(X, δ), hΛ _ _ h⟩
  · obtain ⟨δ, h⟩ := hU.exists_isFrameChange_zero he hX
    exact ⟨δ, hΛ (X, δ) _ h⟩

/-- **The tangent spaces of the universal family with a frame in blocks.** -/
theorem Setting.IsUniversal.finrank_derivation_eq [IsAlgClosed k] [CharZero k]
    [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    (hU : D.IsUniversal l U v) {L : Type u} [CommRing L] [HopfAlgebra k L]
    {g : Fin D.a → Fin D.a → L} (hg : IsBlockLinear k D.frameBlock g) :
    (Module.finrank k (Derivation k B k) : ℤ) = Module.finrank k (PointDerivation k L) +
      Module.finrank k (PointDerivation k H) * ((Module.finrank k (C.A ⧸
        (LinearMap.range C.i₀.toLinearMap ⊔ LinearMap.range C.i₁.toLinearMap)) : ℤ) - 1) := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨μ, hμ⟩ := hH.exists_isNormalizedIntegral
  obtain ⟨F⟩ := nonempty_universalFrames (C := C) D.isSelfPairing D.isComatrix hμ D.adjoin_eq_top
    D.m D.a
  obtain ⟨T₀, ⟨h₀⟩⟩ := U.exists_hom (IsScalarTower.toAlgHom k B k)
  have hθ := hU.isThetaFrame.map h₀
  obtain ⟨s, hs, hF⟩ := F.cover k T₀ (h₀.mapPair ∘ v) hθ.surjective_cech hθ.isFrame
  obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
    by_contra! h
    refine bot_ne_top (α := Ideal k) (hs ▸ (Ideal.span_eq_bot.2 ?_).symm)
    rintro _ ⟨i, rfl⟩
    exact h i
  obtain ⟨ψ, h₁, he⟩ := (hF i k (AlgHom.id k k) T₀ (TwoChartTorsor.Hom.id T₀)).1 (IsUnit.mk0 _ hi)
  let _ : Algebra (F.B i) k := ψ.toRingHom.toAlgebra
  have : IsScalarTower k (F.B i) k := .of_algebraMap_eq fun c ↦ (ψ.commutes c).symm
  have h := hU.finrank_derivation_add (h₀ := h₀) (h₁ := h₁) (funext he)
  have h' := F.finrank_derivation_eq i D.isComatrix hH
  rw [hg.finrank_pointDerivation]
  zify at h
  linarith

end BundleQuotient
