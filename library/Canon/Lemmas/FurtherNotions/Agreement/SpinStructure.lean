/-
Spin structures on manifolds: reductions of the structure group and classes of the frame bundle.
-/
import Canon.Lemmas.FurtherNotions.SpinReduction.DavisKirk
import Canon.FurtherNotions.Agreement.SpinStructure

/-!
# Two definitions of spin structures on a manifold

Let `M` be an oriented manifold of dimension `n`.  Davis and Kirk define a spin structure on a
vector bundle as a principal `Spin(n)`-bundle `P` with an isomorphism of `P ×_{Spin(n)} ℝⁿ` with the
bundle.  For the tangent bundle such an isomorphism is an equivariant map from `P` to the bundle of
positive frames, which sends a point to the images of the standard basis.  For connected `M` these
maps are classified by the homomorphisms from the fundamental group of the frame bundle to `{1, -1}`
with value `-1` on rotations, which are the spin structures of `Manifold.SpinStructureB`.

## Main results

* `FurtherNotions.VectorBundleSpinStructure.classEquivReduction`: spin structures on the tangent bundle
  are equivariant maps to the positive frames.
* `FurtherNotions.VectorBundleSpinStructure.exists_equiv_spinStructureB`: for a connected manifold they
  are the spin structures in cohomological form.
-/

open scoped Manifold ContDiff
open Module MulOpposite InnerProductSpace Bundle Manifold

noncomputable section

universe u

namespace FurtherNotions.VectorBundleSpinStructure

open SpinReduction

attribute [local instance] spinVectorAction

/-- The projection of a principal bundle has the local trivialisations of a principal bundle. -/
theorem isRightPrincipalBundle_proj {G B : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace B] (P : PrincipalBundle.{u} G B) : IsRightPrincipalBundle G P.proj :=
  fun b => by
    obtain ⟨e, hb, he⟩ := P.exists_trivialization b
    refine ⟨e, hb, fun p hp g => ?_⟩
    have h : op g • p ∈ e.source := by
      rw [e.mem_source, P.proj_smul]
      exact e.mem_source.1 hp
    exact ⟨h, Prod.ext (by rw [e.coe_fst h, P.proj_smul, e.coe_fst hp]) (he p hp g)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

section ToReduction

variable (σ : VectorBundleSpinStructure.{u} E (TangentSpace I : M → Type _))
  (hσ : σ.Induces o.toFun)

include hσ in
/-- The frame at a point of the principal bundle: the images of the standard basis. -/
def frame (p : σ.principal.E) : OrientedFrameBundle o :=
  ⟨(σ.principal.proj p, fun i => σ.toBundle (.mk _ (p, EuclideanSpace.single i 1))), hσ p⟩

/-- The isomorphism with the tangent bundle is given by coordinates in the frames. -/
theorem toBundle_mk (p : σ.principal.E) (v : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
    σ.toBundle (.mk _ (p, v)) = tangentVector (σ.frame hσ p) v := by
  obtain ⟨L, hL⟩ := σ.isAssociatedIso.2 p
  rw [hL, tangentVector_eq_mk (q := σ.frame hσ p) (L := L) fun j => hL _]
  rfl

/-- Turning the point of the principal bundle is turning the vector. -/
theorem mk_smul {n : ℕ} {B : Type*} [TopologicalSpace B]
    (P : PrincipalBundle.{u} (spin (EuclideanSpace ℝ (Fin n))) B)
    (g : spin (EuclideanSpace ℝ (Fin n))) (p : P.E) (v : EuclideanSpace ℝ (Fin n)) :
    PrincipalBundle.BorelConstruction.mk P (op g • p, v) = .mk P (p, spinAd g v) :=
  (Quot.sound ⟨g, Prod.ext rfl (inv_smul_smul g v).symm⟩).symm

/-- The spin structure as a map to the frames of the manifold. -/
def toReduction : Reduction.{u} o where
  TotalSpace := σ.principal.E
  toFrame := ⟨σ.frame hσ, (σ.principal.continuous_proj.prodMk (continuous_pi fun i =>
    σ.isAssociatedIso.1.continuous.comp
      (continuous_coinduced_rng.comp (by fun_prop)))).subtype_mk _⟩
  isRightPrincipalBundle := isRightPrincipalBundle_proj σ.principal
  toFrame_smul g p := by
    refine Subtype.ext (Prod.ext (σ.principal.proj_smul _ p) (funext fun i => ?_))
    refine (congrArg σ.toBundle (mk_smul σ.principal g p _)).trans ?_
    rw [σ.toBundle_mk hσ, ← tangentVector_frameOfMatrix, tangentVector_single]
    rfl

end ToReduction

section OfFrames

variable (P : PrincipalBundle.{u} (spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) M)
  {φ : C(P.E, OrientedFrameBundle o)} (hP : ∀ p, OrientedFrameBundle.proj (φ p) = P.proj p)
  (hφ : ∀ (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : P.E),
    φ (op g • p) = OrientedFrameBundle.frameOfMatrix (φ p) (toDetPos _ (rotation _ g)))

/-- An equivariant map from a principal bundle to the frames as a reduction of the structure
group. -/
def reductionOfFrames : Reduction.{u} o where
  TotalSpace := P.E
  toFrame := φ
  isRightPrincipalBundle := by simpa only [hP] using isRightPrincipalBundle_proj P
  toFrame_smul := hφ

include hφ in
/-- The map to the tangent bundle given by coordinates in the frames. -/
def bundleOfFrames : P.BorelConstruction (EuclideanSpace ℝ (Fin (finrank ℝ E))) →
    TangentBundle I M :=
  Quot.lift (fun a => tangentVector (φ a.1) a.2) (by
    rintro ⟨p, v⟩ _ ⟨g, rfl⟩
    refine Eq.trans ?_ ((congrArg (fun q => tangentVector q _) (hφ g p)).trans
      (tangentVector_frameOfMatrix _ g _)).symm
    exact congrArg (tangentVector (φ p)) (smul_inv_smul g v).symm)

include hP in
/-- The map to the tangent bundle given by coordinates in the frames is an isomorphism. -/
theorem isAssociatedIso_bundleOfFrames : IsAssociatedIso P (bundleOfFrames P hφ) := by
  let ξ := reductionOfFrames P hP hφ
  let m (a : P.E × EuclideanSpace ℝ (Fin (finrank ℝ E))) := PrincipalBundle.BorelConstruction.mk P a
  have hm : Function.Surjective m := Quot.mk_surjective
  have hc : Continuous (bundleOfFrames P hφ ∘ m) :=
    continuous_tangentVector.comp (((map_continuous φ).comp continuous_fst).prodMk continuous_snd)
  refine ⟨⟨continuous_coinduced_dom.2 hc, fun V hV => ?_, fun a b h => ?_, fun t => ?_⟩,
    fun p => ?_⟩
  · have h := isOpenMap_tangentVector ξ (m ⁻¹' V) (hV.preimage continuous_coinduced_rng)
    have h' : bundleOfFrames P hφ ∘ m '' (m ⁻¹' V) = bundleOfFrames P hφ '' V := by
      rw [Set.image_comp, Set.image_preimage_eq V hm]
    exact h' ▸ h
  · obtain ⟨⟨p, v⟩, rfl⟩ := hm a
    obtain ⟨⟨q, w⟩, rfl⟩ := hm b
    obtain ⟨g, hp, hw⟩ := exists_smul_of_tangentVector_eq ξ h
    change p = op g • q at hp
    change w = spinAd g v at hw
    subst hp hw
    exact mk_smul P g q v
  · obtain ⟨a, ha⟩ := exists_tangentVector_eq ξ t
    exact ⟨m a, ha⟩
  · have h : (φ p).1.1 = P.proj p := hP p
    obtain ⟨L, hL, -⟩ := exists_linearEquiv (φ p)
    rw [← h]
    exact ⟨L.toLinearMap, hL⟩

end OfFrames

end FurtherNotions.VectorBundleSpinStructure

namespace FurtherNotions.SpinReduction.Reduction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

/-- Equivalence of reductions is reflexive. -/
theorem Equivalent.refl (ξ : Reduction.{u} o) : ξ.Equivalent ξ :=
  ⟨.refl _, fun _ _ => rfl, ContinuousMap.Homotopy.refl _, fun _ _ => rfl,
    fun _ g p => ξ.toFrame_smul g p⟩

/-- Equivalence of reductions is symmetric. -/
theorem Equivalent.symm {ξ ξ' : Reduction.{u} o} (h : ξ.Equivalent ξ') : ξ'.Equivalent ξ := by
  obtain ⟨ψ, hψ, F, hF, hFS⟩ := h
  have hψ' (g : spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) (p : ξ'.TotalSpace) :
      ψ.symm (op g • p) = op g • ψ.symm p := by
    rw [ψ.symm_apply_eq, hψ, ψ.apply_symm_apply]
  refine ⟨ψ.symm, hψ', ((F.symm.comp (.refl (ψ.symm : C(ξ'.TotalSpace, ξ.TotalSpace)))).cast rfl
    (ContinuousMap.ext fun p => ?_)), fun t p => ?_, fun t g p => ?_⟩
  · exact congrArg ξ'.toFrame (ψ.apply_symm_apply p)
  · refine (hF _ _).trans ((hF 0 _).symm.trans ?_)
    rw [F.apply_zero]
    exact congrArg (fun q => OrientedFrameBundle.proj (ξ'.toFrame q)) (ψ.apply_symm_apply p)
  · exact (congrArg (fun q => F (unitInterval.symm t, q)) (hψ' g p)).trans (hFS _ g _)

/-- Equivalence of reductions is transitive. -/
theorem Equivalent.trans {ξ ξ' ξ'' : Reduction.{u} o} (h : ξ.Equivalent ξ')
    (h' : ξ'.Equivalent ξ'') : ξ.Equivalent ξ'' := by
  obtain ⟨ψ, hψ, F, hF, hFS⟩ := h
  obtain ⟨ψ', hψ', F', hF', hFS'⟩ := h'
  have hproj (p : ξ.TotalSpace) : OrientedFrameBundle.proj (ξ'.toFrame (ψ p)) =
      OrientedFrameBundle.proj (ξ.toFrame p) := (congrArg _ (F.apply_zero p)).symm.trans (hF 0 p)
  let G := (F'.comp (.refl (ψ : C(ξ.TotalSpace, ξ'.TotalSpace)))).trans F
  refine ⟨ψ.trans ψ', fun g p => (congrArg ψ' (hψ g p)).trans (hψ' g _),
    G.cast (ContinuousMap.ext fun _ => rfl) rfl, fun t p => ?_, fun t g p => ?_⟩
  · change OrientedFrameBundle.proj (G (t, p)) = _
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact (hF' _ _).trans (hproj p)
    · exact hF _ p
  · change G (t, op g • p) = OrientedFrameBundle.frameOfMatrix (G (t, p)) _
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact (congrArg (fun q => F' (_, q)) (hψ g p)).trans (hFS' _ g _)
    · exact hFS _ g p

end FurtherNotions.SpinReduction.Reduction

namespace FurtherNotions.VectorBundleSpinStructure

open SpinReduction

attribute [local instance] spinVectorAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

section OfReduction

attribute [local instance] isTopologicalGroup_spin

/-- The principal bundle of a reduction of the structure group. -/
def principalOfReduction (ξ : Reduction.{u} o) :
    PrincipalBundle.{u} (spin (EuclideanSpace ℝ (Fin (finrank ℝ E)))) M where
  E := ξ.TotalSpace
  continuousSMul := continuousSMul_of_isRightPrincipalBundle ξ.isRightPrincipalBundle
  proj p := OrientedFrameBundle.proj (ξ.toFrame p)
  proj_smul g p := (congrArg _ (ξ.toFrame_smul g.unop p)).trans
    (OrientedFrameBundle.proj_frameOfMatrix _ _)
  exists_trivialization b := by
    obtain ⟨e, hb, he⟩ := ξ.isRightPrincipalBundle b
    exact ⟨e, hb, fun p hp g => congrArg Prod.snd (he p hp g).2⟩

/-- A map to the frames of the manifold as a spin structure on the tangent bundle. -/
def ofReduction (ξ : Reduction.{u} o) :
    VectorBundleSpinStructure.{u} E (TangentSpace I : M → Type _) where
  principal := principalOfReduction ξ
  toBundle := bundleOfFrames (principalOfReduction ξ) ξ.toFrame_smul
  isAssociatedIso := isAssociatedIso_bundleOfFrames _ (fun _ => rfl) _

/-- The spin structure of a map to the positive frames gives the orientation of the manifold. -/
theorem induces_ofReduction (ξ : Reduction.{u} o) : (ofReduction ξ).Induces o.toFun := fun p => by
  obtain ⟨b, hb, hv⟩ := (ξ.toFrame p).2
  exact ⟨b, hb, fun i => (tangentVector_single (ξ.toFrame p) i).trans (hv i)⟩

/-- The frames of the spin structure of a map to the frames are the values of the map. -/
theorem toFrame_ofReduction (ξ : Reduction.{u} o) (p : ξ.TotalSpace) :
    ((ofReduction ξ).toReduction (induces_ofReduction ξ)).toFrame p = ξ.toFrame p :=
  Subtype.ext (Prod.ext rfl (funext fun j => tangentVector_single (ξ.toFrame p) j))

/-- The map to the frames of the spin structure of a map to the frames. -/
theorem equivalent_toReduction_ofReduction (ξ : Reduction.{u} o) :
    ((ofReduction ξ).toReduction (induces_ofReduction ξ)).Equivalent ξ :=
  ⟨Homeomorph.refl ξ.TotalSpace, fun _ _ => rfl,
    (ContinuousMap.Homotopy.refl ξ.toFrame).cast rfl
      (ContinuousMap.ext fun p => (toFrame_ofReduction ξ p).symm),
    fun _ p => congrArg _ (toFrame_ofReduction ξ p).symm, fun _ g p => ξ.toFrame_smul g p⟩

end OfReduction

section Equivalence

/-- A family of linear maps that depends continuously on a parameter in the unit interval and that
consists of isomorphisms keeps the orientation. -/
theorem orientation_eq_of_continuous {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {b : unitInterval → Basis (Fin n) ℝ V} (hb : ∀ i, Continuous fun t => b t i)
    (s t : unitInterval) : (b s).orientation = (b t).orientation := by
  have : FiniteDimensional ℝ V := (b s).finiteDimensional_of_finite
  have hc : Continuous fun r => (b s).det (b r) := by
    refine Continuous.congr ?_ fun r => ((b s).det_apply (b r)).symm
    refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
    exact ((b s).coord i).continuous_of_finiteDimensional.comp (hb j)
  refine (Basis.orientation_eq_iff_det_pos _ _).2 (not_le.1 fun h => ?_)
  obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t, h⟩ ⟨s, by simp [Basis.det_self]⟩
  exact (b s).isUnit_det (b r) |>.ne_zero hr

/-- If one member of a family of isomorphisms with the tangent bundle gives the orientation of the
manifold, so do all members. -/
theorem exists_basis_of_homotopy (σ : VectorBundleSpinStructure.{u} E (TangentSpace I : M → Type _))
    (hσ : σ.Induces o.toFun)
    {F : C(unitInterval × σ.principal.BorelConstruction (EuclideanSpace ℝ (Fin (finrank ℝ E))),
      TangentBundle I M)}
    (hF : ∀ t, IsAssociatedIso σ.principal fun z => F (t, z)) (h1 : ∀ z, F (1, z) = σ.toBundle z)
    (t : unitInterval) (p : σ.principal.E) :
    ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (σ.principal.proj p)),
      b.orientation = o.toFun (σ.principal.proj p) ∧
        ∀ i, F (t, .mk _ (p, EuclideanSpace.single i 1)) = ⟨σ.principal.proj p, b i⟩ := by
  obtain ⟨c, hc, hcv⟩ := hσ p
  have : FiniteDimensional ℝ (TangentSpace I (σ.principal.proj p)) := c.finiteDimensional_of_finite
  choose L hL using fun t => (hF t).2 p
  have hinj (t) : Function.Injective (L t) := fun v w h => by
    have h2 : PrincipalBundle.BorelConstruction.mk σ.principal (p, v) = .mk _ (p, w) :=
      (hF t).1.bijective.1 ((hL t v).trans ((congrArg _ h).trans (hL t w).symm))
    obtain ⟨A, hA, -⟩ := exists_linearEquiv (σ.frame hσ p)
    have h3 := congrArg σ.toBundle h2
    rw [σ.toBundle_mk hσ, σ.toBundle_mk hσ, hA, hA] at h3
    exact A.injective (TotalSpace.mk_inj.1 h3)
  have hb (t) : ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I (σ.principal.proj p)),
      ∀ i, F (t, .mk _ (p, EuclideanSpace.single i 1)) = ⟨σ.principal.proj p, b i⟩ := by
    refine ⟨(EuclideanSpace.basisFun _ ℝ).toBasis.map
      ((L t).linearEquivOfInjective (hinj t) finrank_euclideanSpace_fin), fun i => ?_⟩
    rw [Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact hL t _
  choose b hb using hb
  have hbc : b 1 = c := Basis.eq_of_apply_eq fun i =>
    TotalSpace.mk_inj.1 ((hb 1 i).symm.trans ((h1 _).trans (hcv i)))
  refine ⟨b t, ?_, hb t⟩
  rw [← hc, ← hbc]
  refine orientation_eq_of_continuous (V := E) (b := b) (fun i => ?_) t 1
  refine (FiberBundle.totalSpaceMk_isInducing E (TangentSpace I)
    (σ.principal.proj p)).continuous_iff.2 (Continuous.congr ?_ fun t => hb t i)
  fun_prop

/-- The classes of pairs are an open quotient of the product. -/
theorem isOpenQuotientMap_mk (σ : VectorBundleSpinStructure.{u} E (TangentSpace I : M → Type _))
    (hσ : σ.Induces o.toFun) : IsOpenQuotientMap
      (PrincipalBundle.BorelConstruction.mk σ.principal
        (F := EuclideanSpace ℝ (Fin (finrank ℝ E)))) where
  surjective := Quot.mk_surjective
  continuous := continuous_coinduced_rng
  isOpenMap := by
    refine σ.isAssociatedIso.1.isOpenEmbedding.isOpenMap_iff.2 ?_
    have h : σ.toBundle ∘ PrincipalBundle.BorelConstruction.mk σ.principal =
        fun a : σ.principal.E × EuclideanSpace ℝ (Fin (finrank ℝ E)) =>
          tangentVector (σ.frame hσ a.1) a.2 := funext fun a => σ.toBundle_mk hσ a.1 a.2
    rw [h]
    exact isOpenMap_tangentVector (σ.toReduction hσ)

/-- Two spin structures on the tangent bundle are the same exactly when their maps to the frames of
the manifold are. -/
theorem equivalent_iff {σ σ' : VectorBundleSpinStructure.{u} E (TangentSpace I : M → Type _)}
    (hσ : σ.Induces o.toFun) (hσ' : σ'.Induces o.toFun) :
    σ.Equivalent σ' ↔ (σ.toReduction hσ).Equivalent (σ'.toReduction hσ') := by
  constructor
  · rintro ⟨ψ, hψM, hψ, F, hF, h0, h1⟩
    have hb := σ.exists_basis_of_homotopy hσ hF h1
    let σt (t) : VectorBundleSpinStructure.{u} E (TangentSpace I : M → Type _) :=
      ⟨σ.principal, fun z => F (t, z), hF t⟩
    have hσt (t) : (σt t).Induces o.toFun := hb t
    refine ⟨ψ, hψ, ⟨⟨fun a => (σt a.1).frame (hσt a.1) a.2, ?_⟩, fun p => ?_, fun p => ?_⟩,
      fun _ _ => rfl, fun t => ((σt t).toReduction (hσt t)).toFrame_smul⟩
    · exact ((σ.principal.continuous_proj.comp continuous_snd).prodMk (continuous_pi fun j =>
        F.continuous.comp (continuous_fst.prodMk (continuous_coinduced_rng.comp
          (continuous_snd.prodMk continuous_const))))).subtype_mk _
    · exact Subtype.ext (Prod.ext (hψM p).symm (funext fun j => h0 p _))
    · exact Subtype.ext (Prod.ext rfl (funext fun j => h1 _))
  · rintro ⟨ψ, hψ, F, hF, hFS⟩
    let φ (t : unitInterval) : C(σ.principal.E, OrientedFrameBundle o) :=
      F.toContinuousMap.comp ((ContinuousMap.const _ t).prodMk (.id _))
    let G (a : unitInterval × σ.principal.BorelConstruction
      (EuclideanSpace ℝ (Fin (finrank ℝ E)))) : TangentBundle I M :=
      bundleOfFrames (φ := φ a.1) σ.principal (hFS a.1) a.2
    have hG : Continuous G := by
      refine (IsOpenQuotientMap.id.prodMap
        (σ.isOpenQuotientMap_mk hσ)).isQuotientMap.continuous_iff.2 ?_
      exact continuous_tangentVector.comp ((F.continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))
    refine ⟨ψ, fun p => ?_, hψ, ⟨G, hG⟩, fun t => ?_, fun p v => ?_, fun z => ?_⟩
    · exact (congrArg OrientedFrameBundle.proj (F.apply_zero p)).symm.trans (hF 0 p)
    · exact isAssociatedIso_bundleOfFrames (φ := φ t) σ.principal (hF t) (hFS t)
    · exact (congrArg (tangentVector · v) (F.apply_zero p)).trans (σ'.toBundle_mk hσ' (ψ p) v).symm
    · obtain ⟨⟨p, v⟩, rfl⟩ := (σ.isOpenQuotientMap_mk hσ).surjective z
      exact (congrArg (tangentVector · v) (F.apply_one p)).trans (σ.toBundle_mk hσ p v).symm

end Equivalence

section Main

universe v w u'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M}

variable (o) in
/-- The spin structures on the tangent bundle that give the orientation of the manifold, up to
sameness, are the equivariant maps to the frames of the manifold, up to equivalence. -/
def classEquivReduction :
    Quot (fun σ σ' : {σ : VectorBundleSpinStructure.{u'} E (TangentSpace I : M → Type _) //
      σ.Induces o.toFun} => σ.1.Equivalent σ'.1) ≃ Quot (Reduction.Equivalent.{u'} (o := o)) where
  toFun := Quot.map (fun σ => σ.1.toReduction σ.2) fun σ σ' h => (equivalent_iff σ.2 σ'.2).1 h
  invFun := Quot.map (fun ξ => ⟨ofReduction ξ, induces_ofReduction ξ⟩) fun ξ ξ' h =>
    (equivalent_iff _ _).2 (((equivalent_toReduction_ofReduction ξ).trans h).trans
      (equivalent_toReduction_ofReduction ξ').symm)
  left_inv := by
    rintro ⟨σ⟩
    exact Quot.sound ((equivalent_iff _ σ.2).2 (equivalent_toReduction_ofReduction _))
  right_inv := by
    rintro ⟨ξ⟩
    exact Quot.sound (equivalent_toReduction_ofReduction ξ)

/-- **Agreement with the spin structures of Davis and Kirk.**  Let `M` be a connected smooth
manifold with an orientation.  The spin structures of `M` in cohomological form, homomorphisms from
the fundamental group of the bundle of positive frames to `{1, -1}` with value `-1` on rotations,
correspond one to one to the spin structures on the tangent bundle, principal `Spin(n)`-bundles `P`
with an isomorphism of `P ×_{Spin(n)} ℝⁿ` with the tangent bundle, that give the orientation of `M`,
up to sameness.  A homomorphism corresponds to the class of `P` when its value on a loop of frames
is `1` exactly for the loops that can be deformed to the frames of a loop of `P`. -/
theorem exists_equiv_spinStructureB [ConnectedSpace M] [T2Space M] [SigmaCompactSpace M]
    (p₀ : OrientedFrameBundle o) :
    ∃ Φ : SpinStructureB o p₀ ≃ Quot (fun σ σ' : {σ : VectorBundleSpinStructure.{max u v u'} E
        (TangentSpace I : M → Type _) // σ.Induces o.toFun} => σ.1.Equivalent σ'.1),
      ∀ s σ, Φ s = Quot.mk _ σ ↔ ∀ (ℓ : C(Circle, OrientedFrameBundle o))
        (g : FundamentalGroup (OrientedFrameBundle o) p₀), FundamentalGroup.RepresentsLoop g ℓ →
          (s.1 g = 1 ↔ ∃ m : C(Circle, σ.1.principal.E),
            ((σ.1.toReduction σ.2).toFrame.comp m).Homotopic ℓ) := by
  obtain ⟨Φ, hΦ⟩ := exists_equiv_reduction.{u, v, w, u'} p₀
  refine ⟨Φ.trans (classEquivReduction o).symm, fun s σ => ?_⟩
  rw [Equiv.trans_apply, Equiv.symm_apply_eq]
  exact hΦ s (σ.1.toReduction σ.2)

end Main

end FurtherNotions.VectorBundleSpinStructure
