/-
Spaces of sections of a flat bundle with as many members as their rank allows.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameMaps
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionCount
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.SharpDegree
import Canon.Lemmas.FurtherProofs.LaszloTheta.Maps
import Canon.Lemmas.FurtherProofs.UnitaryBundles.IndependentValues
import Canon.Lemmas.FurtherProofs.UnitaryBundles.PolarRows

/-!
# Constant subspaces of flat bundles

A flat bundle is given by a unitary representation of the fundamental group. A space of its sections
that has as many members as its rank allows consists of the sections with values in a constant
subspace, which the representation preserves. The orthogonal projection to this subspace commutes
with the representation, so that it acts on the bundle.

## Main results

* `UnitaryBundles.Cover.IsFlatAt.exists_idempotent`: such a space of sections is the image of a
  projection that comes from an endomorphism of the bundle.
* `LaszloTheta.IsSharpDegree.exists_forall_mem_iff`: the sections of such a space.
-/

open Module TensorProduct FlatConnection LaszloTheta LaszloLoops
open LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection QuantumRep.SUn BundleQuotient
open Matrix (unitaryGroup)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open scoped MatrixGroups Matrix

universe u

namespace BundleQuotient

/-- The combinations of the columns as functions. -/
theorem columnMap_apply {k B : Type u} {F : Type*} [Field k] [CommRing B] [Algebra k B] [Field F]
    [Algebra k F] {a : ℕ} (φ : B →ₐ[k] F) (G : Matrix (Fin a) (Fin a) B) (x : Fin a → k)
    (i : Fin a) : columnMap φ G x i = φ (G.mulVec (algebraMap k B ∘ x) i) := by
  simp [columnMap, Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, Algebra.smul_def,
    mul_comm]

end BundleQuotient

namespace LaszloTheta

variable {g n N k : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- An invariant subspace of unitary matrices is the image of a projection that commutes with
them. -/
theorem exists_projection {I : Type*} {R : I → Matrix (Fin N) (Fin N) ℂ}
    (hR : ∀ x, R x ∈ unitaryGroup (Fin N) ℂ) {W : Submodule ℂ (Fin N → ℂ)}
    (hW : ∀ x, ∀ v ∈ W, (R x).mulVec v ∈ W) : ∃ Q : Matrix (Fin N) (Fin N) ℂ,
      (∀ x, R x * Q = Q * R x) ∧ (∀ v, Q.mulVec v ∈ W) ∧ ∀ v ∈ W, Q.mulVec v = v := by
  obtain ⟨n₁, n₂, V₁, V₂, -, -, h11, -, h12, hsum, hV₁, hV₂⟩ := exists_isometries W
  have hinv : ∀ x, V₂ᴴ * (R x * V₁) = 0 := fun x => by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    exact hV₂ _ (hW x _ (hV₁ _))
  have h1 : ∀ x, R x * V₁ = V₁ * (V₁ᴴ * R x * V₁) := fun x => by
    calc R x * V₁ = (V₁ * V₁ᴴ + V₂ * V₂ᴴ) * (R x * V₁) := by rw [hsum, Matrix.one_mul]
      _ = _ := by
        rw [Matrix.add_mul, Matrix.mul_assoc V₂, hinv, Matrix.mul_zero, add_zero]
        simp only [Matrix.mul_assoc]
  refine ⟨V₁ * V₁ᴴ, fun x => ?_, fun v => ?_, fun v hv => ?_⟩
  · have h2 := conjTranspose_mul_mul_eq_zero (hR x) h11 hsum (h1 x)
    calc R x * (V₁ * V₁ᴴ) = V₁ * (V₁ᴴ * R x * V₁) * V₁ᴴ := by rw [← h1, Matrix.mul_assoc]
      _ = V₁ * (V₁ᴴ * R x * (V₁ * V₁ᴴ + V₂ * V₂ᴴ)) := by
        rw [Matrix.mul_add, ← Matrix.mul_assoc _ V₂, h2, Matrix.zero_mul, add_zero]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hsum, Matrix.mul_one, Matrix.mul_assoc]
  · rw [← Matrix.mulVec_mulVec]
    exact hV₁ _
  · conv_rhs => rw [← Matrix.one_mulVec v, ← hsum, Matrix.add_mulVec, ← Matrix.mulVec_mulVec v V₂,
      hV₂ v hv, Matrix.mulVec_zero, add_zero]

/-- **A space of sections that is as large as its rank allows** consists of the sections with values
in a constant invariant subspace. -/
theorem IsSharpDegree.exists_forall_mem_iff {M m : ℕ} (hn : IsSharpDegree h N n) (hM : M ≤ N)
    {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ} (hR : ∀ x, R x ∈ unitaryGroup (Fin M) ℂ)
    [FiniteDimensional ℂ (polarSections h R n)] {S : Submodule ℂ (ℂ → Fin M → ℂ)}
    {u : Fin k → ℂ → Fin M → ℂ} (hu : IsSectionFrame h R m u) (huS : ∀ a, u a ∈ S)
    (hS : S ≤ polarSections h R n ⊓ Submodule.pi Set.univ (frameSpan u))
    (hk : k * functionCount h n ≤ finrank ℂ S) :
    ∃ W : Submodule ℂ (Fin M → ℂ), (∀ x, ∀ v ∈ W, (R x).mulVec v ∈ W) ∧
      ∀ f, f ∈ S ↔ f ∈ polarSections h R n ∧ ∀ z, f z ∈ W := by
  have := Submodule.finiteDimensional_inf_left (polarSections h R n)
    (Submodule.pi Set.univ (frameSpan u))
  obtain ⟨W, hWk, hWR, hW⟩ := hn.exists_subspace hM hR hu (hk.trans (Submodule.finrank_mono hS))
  have hSW := Submodule.eq_of_le_of_finrank_le hS ((hn.finrank_le hM hR hu).trans hk)
  refine ⟨W, hWR, fun f => ⟨fun hf => ⟨(hS hf).1, hW f (hS hf)⟩, fun ⟨hf, hfW⟩ => ?_⟩⟩
  rw [hSW]
  refine ⟨hf, fun z _ => mem_frameSpan.2 (((wedge_succ
    (Matrix.vecCons (f z) fun a => u a z)).symm.trans ?_))⟩
  by_contra h0
  have h1 := (wedge_ne_zero_iff.1 h0).le_finrank_of_mem (S := W)
    (Fin.cases (hfW z) fun a => hW _ (hS (huS a)) z)
  omega

end LaszloTheta

namespace UnitaryBundles

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {C : TwoChartCurve ℂ}
  {U : Cover (mirrorHom h) C} {A : Type} [CommRing A] [HopfAlgebra ℂ A] {K : Type} [Group K]
  {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ : RelatorGroup g →* K}

/-- **Spaces of sections with many members are summands.** A space of sections of a flat bundle that
has as many members as its rank allows is the image of a projection, and this projection comes from
a linear map of the fibres over the function field. -/
theorem Cover.IsFlatAt.exists_idempotent (hg : 2 ≤ g) (hh : IsTeichmullerPoint h) {d : ℕ}
    (hU : U.IsPointed d) {D : Setting C A}
    (hD : ∀ s, Matrix.of (fun i j ↦ (ι s).ofConv (D.c i j)) ∈ Matrix.unitaryGroup (Fin D.n) ℂ)
    (hm : IsSharpDegree (mirrorMarking h) D.n (D.m * d).toNat)
    {T : TwoChartTorsor A C ℂ} (hT : U.IsFlatAt ι ρ T (AlgHom.id ℂ ℂ))
    {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} (hw : T.IsFrame D.c D.m w)
    (hgen : T.IsGenerating w) {G₀ G₁} (hG : T.IsGram D.σ w G₀ G₁)
    {F : Type} [Field F] [Algebra ℂ F] {φ : ℂ ⊗[ℂ] C.A₀ →ₐ[ℂ] F} (hφ : Function.Injective φ)
    {S : Submodule ℂ (Fin D.a → ℂ)}
    (hS : finrank F (Submodule.span F (columnMap φ G₀ '' S)) * D.e ≤ finrank ℂ S) :
    ∃ p : Module.End ℂ (Fin D.a → ℂ), IsIdempotentElem p ∧ LinearMap.range p = S ∧
      ∃ P : Module.End F (Fin D.a → F), ∀ u, P (columnMap φ G₀ u) = columnMap φ G₀ (p u) := by
  obtain ⟨m, hm'⟩ := Int.eq_ofNat_of_zero_le D.m_nonneg
  have hd : (D.m * d).toNat = m * d := by rw [hm', ← Nat.cast_mul, Int.toNat_natCast]
  rw [hd] at hm
  rw [hm'] at hw
  obtain ⟨s, e, hs, he⟩ := hT.exists_sections hg hh hU D.isComatrix D.isSelfPairing m
  obtain ⟨X, _, _, P, _, _, _, hP⟩ := exists_isUniformisation_mirrorMarking hg hh
  have hR : ∀ x, multipliers ι D.c ρ x ∈ unitaryGroup (Fin D.n) ℂ := fun x => hD _
  have := finiteDimensional_polarSections (n := m * d) hP (mirrorMarking_centre hh) hR
  -- the coordinates of sections
  let f : (Fin D.a → ℂ) →ₗ[ℂ] T.sections D.c m :=
    Fintype.linearCombination ℂ fun j => ⟨w j, hw.mem j⟩
  have hf1 : ∀ u, (f u).1 = ∑ j, T.baseSMul D.c (u j) (w j) := fun u => by
    simp [f, Fintype.linearCombination_apply, TwoChartTorsor.baseSMul_eq_smul]
  have hf : Function.Bijective f := by
    refine (Function.bijective_iff_existsUnique _).2 fun x => ?_
    simpa only [Subtype.ext_iff, hf1] using hw.existsUnique x.1 x.2
  let E : (Fin D.a → ℂ) ≃ₗ[ℂ] polarSections (mirrorMarking h) (multipliers ι D.c ρ) (m * d) :=
    (LinearEquiv.ofBijective f hf).trans e
  -- the values of functions
  let ev : {z // z ∉ U.D₀} → ℂ ⊗[ℂ] C.A₀ →ₐ[ℂ] ℂ := fun z =>
    (s z).comp ((Algebra.ofId (ℂ ⊗[ℂ] C.A₀) T.P₀).restrictScalars ℂ)
  have hev : ∀ {b : ℂ ⊗[ℂ] C.A₀}, (∀ z, ev z b = 0) → b = 0 := fun {b} hb => by
    refine (Algebra.TensorProduct.lid ℂ C.A₀).injective (U.isChart₀.eq_of_forall fun z => ?_)
    rw [map_zero, map_zero, ← hb z, ← hs]
    exact congrArg (ev z) ((Algebra.TensorProduct.lid ℂ C.A₀).symm_apply_apply b)
  have hG' : ∀ z x i, columnMap (ev z) G₀ x i =
      ∑ l, s z ((w i).1.1 l) * (E x).1 z.1 (D.σ (D.σ l)) := fun z x i => by
    have h1 : ∀ l, (E x).1 z.1 (D.σ (D.σ l)) = ∑ j, x j * s z ((w j).1.1 (D.σ l)) := fun l => by
      let v : T.sections D.c m →ₗ[ℂ] ℂ := (s z).toLinearMap ∘ₗ LinearMap.proj (D.σ l) ∘ₗ
        (T.P₀.rows D.c).subtype.restrictScalars ℂ ∘ₗ LinearMap.fst ℂ _ _ ∘ₗ Submodule.subtype _
      have h1 : v (f x) = ∑ j, x j * v ⟨w j, hw.mem j⟩ := by
        simp only [f, Fintype.linearCombination_apply, map_sum, map_smul, smul_eq_mul]
      exact (he _ z _).trans h1
    have h2 : ∀ j, ev z (G₀ i j) = ∑ l, s z ((w i).1.1 l) * s z ((w j).1.1 (D.σ l)) := fun j =>
      (congrArg (s z) (hG.1 i j)).trans (by simp only [map_sum, map_mul])
    simp only [columnMap, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, h2, h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hker : ∀ z x, columnMap (ev z) G₀ x = 0 ↔ (E x).1 z.1 = 0 := fun z x => by
    refine ⟨fun h0 => ?_, fun h0 => funext fun i => ?_⟩
    · obtain ⟨W, hW⟩ := T.P₀.exists_inverse_rows (fun j => (w j).1) D.isComatrix hgen.1
      refine funext fun q => ?_
      obtain ⟨q, rfl⟩ := (D.σ.trans D.σ).surjective q
      have h1 : ∀ l, ∑ i, s z (W q i) * s z ((w i).1.1 l) = if q = l then 1 else 0 := fun l => by
        simpa [Matrix.mul_apply, Matrix.one_apply, apply_ite (s z)] using
          congrArg (s z) (congrFun (congrFun hW q) l)
      calc (E x).1 z.1 (D.σ (D.σ q))
          = ∑ l, (∑ i, s z (W q i) * s z ((w i).1.1 l)) * (E x).1 z.1 (D.σ (D.σ l)) := by simp [h1]
        _ = ∑ i, s z (W q i) * columnMap (ev z) G₀ x i := by
          simp only [hG', Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        _ = 0 := by simp [h0]
    · rw [hG', h0]
      simp
  -- the rank of the sections
  obtain ⟨k, -, u, hu, huS, hle, -⟩ := exists_frame hP (R := multipliers ι D.c ρ) (n := m * d)
    (S := S.map (Submodule.subtype _ ∘ₗ E.toLinearMap)) (by rintro _ ⟨x, -, rfl⟩; exact (E x).2)
  have hk : k ≤ finrank F (Submodule.span F (columnMap φ G₀ '' S)) := by
    obtain ⟨z, hz, hzu⟩ := hu.exists_linearIndependent
    choose y hy hyu using huS
    have hz₀ : z ∉ U.D₀ := fun h => hz ((mem_markedOrbit_iff hg hh hU.mem_iff z).2 h)
    have h1 : LinearIndependent ℂ fun a i => ev ⟨z, hz₀⟩ (G₀.mulVec (algebraMap ℂ _ ∘ y a) i) := by
      simp only [← columnMap_apply]
      refine Fintype.linearIndependent_iff.2 fun r hr => Fintype.linearIndependent_iff.1 hzu r ?_
      have h1 := (hker ⟨z, hz₀⟩ (∑ a, r a • y a)).1 (by simpa only [map_sum, map_smul] using hr)
      simpa [← hyu] using h1
    have h2 := h1.of_algHom (F := F) (f := φ.toRingHom) hφ
    refine h2.le_finrank_of_mem fun a => Submodule.subset_span ⟨y a, hy a, ?_⟩
    exact funext fun i => columnMap_apply φ G₀ (y a) i
  have hcount : k * functionCount (mirrorMarking h) (m * d) ≤
      finrank ℂ (S.map (Submodule.subtype _ ∘ₗ E.toLinearMap)) := by
    rw [← hU.finrank_ker hg hh, ← hm', D.finrank_ker, ← (S.equivMapOfInjective _
      (Subtype.val_injective.comp E.injective)).finrank_eq]
    exact (Nat.mul_le_mul_right _ hk).trans hS
  obtain ⟨W, hW, hWS⟩ := hm.exists_forall_mem_iff le_rfl hR hu huS hle hcount
  obtain ⟨Q, hQ, hQW, hQ'⟩ := exists_projection hR hW
  let p : Module.End ℂ (Fin D.a → ℂ) :=
    E.symm.toLinearMap ∘ₗ sectionMap (mirrorMarking h) (m * d) Q hQ ∘ₗ E.toLinearMap
  have hp : ∀ x z, (E (p x)).1 z = Q.mulVec ((E x).1 z) := fun x z =>
    congrFun (congrArg Subtype.val (E.apply_symm_apply (sectionMap _ _ Q hQ (E x)))) z
  have hpS : ∀ x, p x ∈ S := fun x => by
    obtain ⟨y, hy, hyx⟩ := (hWS (E (p x)).1).2 ⟨(E (p x)).2, fun z => hp x z ▸ hQW _⟩
    rwa [← E.injective (Subtype.ext hyx)]
  have hpS' : ∀ x ∈ S, p x = x := fun x hx => E.injective <| Subtype.ext <| funext fun z =>
    (hp x z).trans (hQ' _ (((hWS (E x).1).1 ⟨x, hx, rfl⟩).2 z))
  obtain ⟨K', hK⟩ := Matrix.exists_mul_mul_eq_self_of_minors G₀ D.n
    (HopfAlgebra.AffineTorsor.span_det_gram_eq_top hG.1 D.isComatrix hgen.1)
    (HopfAlgebra.AffineTorsor.det_gram_submatrix_eq_zero hG.1)
  refine ⟨p, LinearMap.ext fun x => hpS' _ (hpS x), le_antisymm ?_ fun x hx => ⟨x, hpS' x hx⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hpS x
  let B : Matrix (Fin D.a) (Fin D.a) (ℂ ⊗[ℂ] C.A₀) := (LinearMap.toMatrix' p).map (algebraMap ℂ _)
  have hBp : ∀ x, B.mulVec (algebraMap ℂ _ ∘ x) = algebraMap ℂ _ ∘ p x := fun x => by
    rw [← LinearMap.toMatrix'_mulVec p x]
    exact funext fun i => (RingHom.map_mulVec (algebraMap ℂ _) _ _ i).symm
  have hBz : ∀ z v, ev z ∘ B.mulVec v = p (ev z ∘ v) := fun z v => by
    have h1 : B.map (ev z).toRingHom = LinearMap.toMatrix' p :=
      Matrix.ext fun i j => (ev z).commutes _
    rw [← LinearMap.toMatrix'_mulVec p, ← h1]
    exact funext fun i => RingHom.map_mulVec (ev z).toRingHom B v i
  have hGz : ∀ z v i, ev z (G₀.mulVec v i) = columnMap (ev z) G₀ (ev z ∘ v) i := fun z v i => by
    simp [columnMap, Fintype.linearCombination_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hB : ∀ v, G₀.mulVec v = 0 → G₀.mulVec (B.mulVec v) = 0 := fun v hv => by
    refine funext fun i => hev fun z => ?_
    have h1 := (hker z (ev z ∘ v)).1 (funext fun i => by simp [← hGz, hv])
    rw [hGz, hBz, (hker z _).2 (by rw [hp, h1, Matrix.mulVec_zero]), Pi.zero_apply]
  refine ⟨((G₀ * B * K').map φ).mulVecLin, fun x => ?_⟩
  have h1 := hB (K'.mulVec (G₀.mulVec (algebraMap ℂ _ ∘ x)) - algebraMap ℂ _ ∘ x) (by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hK, sub_self])
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, hBp, sub_eq_zero, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec] at h1
  refine funext fun i => ?_
  rw [columnMap_apply, ← h1, funext (columnMap_apply φ G₀ x)]
  exact (RingHom.map_mulVec φ.toRingHom (G₀ * B * K') _ i).symm

end UnitaryBundles
