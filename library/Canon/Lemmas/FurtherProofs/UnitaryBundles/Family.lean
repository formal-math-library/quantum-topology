/-
The family of all flat bundles of a compact group.
-/
import Canon.Lemmas.FurtherProofs.CompactFactors.Integral
import Canon.Lemmas.FurtherProofs.UnitaryBundles.ChartFamilies
import Canon.Lemmas.FurtherProofs.UnitaryBundles.DualBases
import Canon.Lemmas.FurtherProofs.UnitaryBundles.TautologicalPoint

/-!
# The family of all flat bundles

The flat bundles of the representations of a surface group in a compact group are the members of one
family of torsors over the functions of the representation that are smooth at one of them.

## Main results

* `UnitaryBundles.exists_family`: the family.
-/

noncomputable section

open TensorProduct UpperHalfPlane LowDimensionalTopology.TwistedHodge FlatConnection WithConv
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open QuantumRep.SUn FurtherProofs.LaszloSection
open scoped ContDiff MatrixGroups

namespace UnitaryBundles

variable {Γ : Type} [Group Γ] {j : Γ →* SL(2, ℝ)} {A : Type} [CommRing A] [HopfAlgebra ℂ A]
  {K : Type} [Group K] {ι : K →* WithConv (A →ₐ[ℂ] ℂ)} {ρ₀ : Γ →* K} {D D' : Set ℍ}
  {E E' : Type} [CommRing E] [Algebra ℂ E] [CommRing E'] [Algebra ℂ E']
  {v : {z // z ∉ D} → E →ₐ[ℂ] ℂ} {v' : {z // z ∉ D'} → E' →ₐ[ℂ] ℂ}

variable (ι ρ₀) in
/-- The families over a chart, as an algebra over the functions of the representation and of the
point. -/
def FamilyAlgebra (_ : IsChart j D v) : Type :=
  smoothFamilies ι ρ₀ D

instance (h : IsChart j D v) : CommRing (FamilyAlgebra ι ρ₀ h) :=
  inferInstanceAs (CommRing (smoothFamilies ι ρ₀ D))

instance (h : IsChart j D v) : Algebra ℂ (FamilyAlgebra ι ρ₀ h) :=
  inferInstanceAs (Algebra ℂ (smoothFamilies ι ρ₀ D))

instance (h : IsChart j D v) : Algebra (smoothAt ι ρ₀ ⊗[ℂ] E) (FamilyAlgebra ι ρ₀ h) :=
  (baseFamilies ι ρ₀ h).toRingHom.toAlgebra

instance (h : IsChart j D v) :
    IsScalarTower ℂ (smoothAt ι ρ₀ ⊗[ℂ] E) (FamilyAlgebra ι ρ₀ h) :=
  .of_algebraMap_eq (R := ℂ) (S := smoothAt ι ρ₀ ⊗[ℂ] E) (A := FamilyAlgebra ι ρ₀ h)
    fun c => ((baseFamilies ι ρ₀ h).commutes c).symm

variable (ι ρ₀) in
/-- The action of the group on the families, linear over the functions that do not change. -/
def moveHom (h : IsChart j D v) (γ : Γ) :
    FamilyAlgebra ι ρ₀ h →ₐ[smoothAt ι ρ₀ ⊗[ℂ] E] FamilyAlgebra ι ρ₀ h :=
  { moveFamilies ι ρ₀ h γ with commutes' := moveFamilies_baseFamilies ι ρ₀ h γ }

variable (ι ρ₀) in
/-- The values of the functions on the group at an element of the surface group. -/
def coefficientHom (γ : Γ) : A →ₐ[ℂ] smoothAt ι ρ₀ where
  toFun x := ⟨fun ρ => (ι (ρ γ)).ofConv x, {(γ, x)}, fun c => c ⟨(γ, x), by simp⟩,
    contDiffAt_apply _ _ _ _, .of_forall fun _ => rfl⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  commutes' c := Subtype.ext (funext fun ρ => (ι (ρ γ)).ofConv.commutes c)

variable (ι ρ₀ E) in
/-- The points of the group given by the representation. -/
def representationPoint (γ : Γ) : A →ₐ[ℂ] smoothAt ι ρ₀ ⊗[ℂ] E :=
  Algebra.TensorProduct.includeLeft.comp (coefficientHom ι ρ₀ γ⁻¹)

/-- The values of the points of the group. -/
theorem algebraMap_representationPoint (h : IsChart j D v) (γ : Γ) (x : A) (ρ : Γ →* K)
    (z : {z // z ∉ D}) :
    familyEval ι ρ₀ D ρ z (algebraMap _ (FamilyAlgebra ι ρ₀ h) (representationPoint ι ρ₀ E γ x)) =
      (ι (ρ γ⁻¹)).ofConv x := by
  refine (familyEval_baseFamilies ι ρ₀ h ρ z _).trans ?_
  change Algebra.TensorProduct.lift _ _ _ (coefficientHom ι ρ₀ γ⁻¹ x ⊗ₜ 1) = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  rfl

variable (ι ρ₀) in
/-- The restriction of families to a smaller set. -/
def restrictFamilies (hD : D ⊆ D') : smoothFamilies ι ρ₀ D →ₐ[ℂ] smoothFamilies ι ρ₀ D' where
  toFun F := ⟨fun p => F.1 (p.1, ⟨p.2, fun hz => p.2.2 (hD hz)⟩), fun z => by
    obtain ⟨s, hs⟩ := F.2.1 ⟨z, fun hz => z.2 (hD hz)⟩
    exact ⟨s, IsSmoothIn.comp (c := pointCoefficients ι D s) (x' := (ρ₀, z))
      (π := fun p : (Γ →* K) × {z // z ∉ D'} => (p.1, ⟨p.2, fun hz => p.2.2 (hD hz)⟩)) (r := id)
      contDiffAt_id (.of_forall fun _ => rfl) hs⟩, by
    obtain ⟨n, hn⟩ := F.2.2
    refine ⟨n, fun ρ => ?_⟩
    obtain ⟨f, hf, ha, hm⟩ := hn ρ
    refine ⟨f, fun z => hf _, fun z hz => ha z fun h => hz (hD h), fun z _ => ?_⟩
    by_cases hz : z ∈ D
    · exact hm z hz
    · exact ⟨(ha z hz).meromorphicAt, le_trans (by exact_mod_cast (by omega : (-n : ℤ) ≤ 0))
        (ha z hz).meromorphicOrderAt_nonneg⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Restrictions of the functions of the representation and of the point. -/
theorem restrictFamilies_baseFamilies (h : IsChart j D v) (h' : IsChart j D' v') (hD : D ⊆ D')
    {ψ : smoothAt ι ρ₀ ⊗[ℂ] E →ₐ[ℂ] smoothAt ι ρ₀ ⊗[ℂ] E'} {r : E → E'}
    (hψ : ∀ f a, ψ (f ⊗ₜ a) = f ⊗ₜ r a) (hr : ∀ z a, v' z (r a) = v ⟨z, fun hz => z.2 (hD hz)⟩ a)
    (b) : restrictFamilies ι ρ₀ hD (baseFamilies ι ρ₀ h b) = baseFamilies ι ρ₀ h' (ψ b) := by
  induction b using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul f a =>
    refine Subtype.ext (funext fun p => (baseFamilies_tmul ι ρ₀ h f a _).trans ?_)
    rw [hψ, baseFamilies_tmul, hr]

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
  (hι : HopfAlgebra.IsComplexification ι) (ρ₀ : RelatorGroup g →* K)
  (hv : IsChart (mirrorHom h) D v) (hv' : IsChart (mirrorHom h) D' v')

include hg hh hι in
/-- **The families over a chart have dual bases** for every representation of the group. -/
theorem isFramed :
    IsFramed (B := smoothAt ι ρ₀ ⊗[ℂ] E) (moveHom ι ρ₀ hv) (representationPoint ι ρ₀ E) where
  injective := injective_baseFamilies ι ρ₀ hv
  mem_range _ hF := exists_baseFamilies_eq ι ρ₀ (isProperCocompact_mirrorHom hg hh) hv hF
  exists_dual hc := by
    obtain ⟨S, -, ⟨z, hz⟩, hS⟩ := hv.exists_finite
    obtain ⟨r, f, φ, h1, h2⟩ := exists_dual hg hh hι ρ₀ (D := D)
      ⟨z, (hS z).2 ⟨1, by rwa [map_one, one_smul]⟩⟩ hv.smul_mem_iff hc
    let ev (p : (RelatorGroup g →* K) × {z // z ∉ D}) : FamilyAlgebra ι ρ₀ hv →ₐ[ℂ] ℂ :=
      familyEval ι ρ₀ D p.1 p.2
    have hev (p) (γ) (x : A) : ev p (algebraMap _ _ (representationPoint ι ρ₀ E γ x)) =
        (ι (p.1 γ⁻¹)).ofConv x := algebraMap_representationPoint hv γ x p.1 p.2
    refine ⟨r, f, φ, fun γ i s => Subtype.ext (funext fun p => ?_),
      fun γ i l => Subtype.ext (funext fun p => ?_), h2⟩
    · refine ((h1 γ p.1 p.2 ⟨_, hv.smul_notMem γ p.2⟩ rfl i).1 s).trans ?_
      change _ = ev p _
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ =>
        (congrArg ((f i l).1 p * ·) (hev p γ _).symm).trans (map_mul (ev p) (f i l) _).symm
    · refine Eq.trans ?_ ((h1 γ p.1 p.2 ⟨_, hv.smul_notMem γ p.2⟩ rfl i).2 l)
      change ev p _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun s _ =>
        (map_mul (ev p) _ (moveHom ι ρ₀ hv γ (φ i s))).trans (congrArg (· * _) (hev p γ _))

/-- The torsor over a chart. -/
def familyTorsor : AffineTorsor ℂ A (smoothAt ι ρ₀ ⊗[ℂ] E) :=
  (isFramed hg hh hι ρ₀ hv).torsor hι.exists_isNormalizedIntegral.choose_spec

/-- The tautological point of the torsor as a family of functions. -/
def familyFrame : familyTorsor hg hh hι ρ₀ hv →ₐ[ℂ] smoothFamilies ι ρ₀ D :=
  (isFramed hg hh hι ρ₀ hv).point hι.exists_isNormalizedIntegral.choose_spec

/-- **The tautological point is a flat frame.** -/
theorem isFlatFrame_familyFrame (ρ : RelatorGroup g →* K) :
    IsFlatFrame (mirrorHom h) ι ρ
      (fun z => Algebra.TensorProduct.lift (evalAt ι ρ₀ ρ) (v z) fun _ _ => .all _ _)
      (familyTorsor hg hh hι ρ₀ hv)
      fun z => (familyEval ι ρ₀ D ρ z).comp (familyFrame hg hh hι ρ₀ hv) where
  apply_algebraMap z b :=
    (congrArg (familyEval ι ρ₀ D ρ z) ((isFramed hg hh hι ρ₀ hv).point_algebraMap _ b)).trans
      (familyEval_baseFamilies ι ρ₀ hv ρ z b)
  exists_hasPoles x := by
    obtain ⟨n, hn⟩ := (familyFrame hg hh hι ρ₀ hv x).2.2
    exact ⟨n, hn ρ⟩
  apply_smul γ z z' hz := by
    let s : FamilyAlgebra ι ρ₀ hv →ₐ[ℂ] ℂ := familyEval ι ρ₀ D ρ z
    have h1 := (isFramed hg hh hι ρ₀ hv).act_point hι.exists_isNormalizedIntegral.choose_spec γ s
      (g := ι (ρ γ)) (by
        have h2 : toConv ((s.comp (IsScalarTower.toAlgHom ℂ (smoothAt ι ρ₀ ⊗[ℂ] E)
            (FamilyAlgebra ι ρ₀ hv))).comp (representationPoint ι ρ₀ E γ)) = ι (ρ γ⁻¹) :=
          congrArg toConv (AlgHom.ext fun x => algebraMap_representationPoint hv γ x ρ z)
        rw [h2, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one])
    refine Eq.trans ?_ h1
    obtain ⟨z', hz'⟩ := z'
    subst hz
    rfl

/-- **Restrictions of the torsors.** -/
theorem exists_restriction (hD : D ⊆ D')
    {ψ : smoothAt ι ρ₀ ⊗[ℂ] E →ₐ[ℂ] smoothAt ι ρ₀ ⊗[ℂ] E'} {r : E →ₐ[ℂ] E'}
    (hψ : ∀ f a, ψ (f ⊗ₜ a) = f ⊗ₜ r a) (hr : ∀ z a, v' z (r a) = v ⟨z, fun hz => z.2 (hD hz)⟩ a) :
    ∃ f : AffineTorsor.Hom ψ (familyTorsor hg hh hι ρ₀ hv) (familyTorsor hg hh hι ρ₀ hv'),
      ∀ x, familyFrame hg hh hι ρ₀ hv' (f.toAlgHom x) =
        restrictFamilies ι ρ₀ hD (familyFrame hg hh hι ρ₀ hv x) := by
  let F : FamilyAlgebra ι ρ₀ hv →ₐ[ℂ] FamilyAlgebra ι ρ₀ hv' := restrictFamilies ι ρ₀ hD
  obtain ⟨f, hf⟩ := (isFramed hg hh hι ρ₀ hv).exists_hom (isFramed hg hh hι ρ₀ hv')
    hι.exists_isNormalizedIntegral.choose_spec (F := F)
    (restrictFamilies_baseFamilies hv hv' hD hψ hr) (fun γ m => rfl) fun γ => AlgHom.ext fun x =>
      (hψ _ 1).trans (by rw [map_one]; rfl)
  exact ⟨f, fun x => ((congrArg (valuePoint (AlgHom.id ℂ _) 1) (hf x)).trans
    (valuePoint_map _ _ _ _)).trans ((isFramed hg hh hι ρ₀ hv).comp_point _ F x).symm⟩

omit hg hh hι ρ₀ in
/-- **The family of all flat bundles**, smooth at one of them. -/
theorem exists_family {C : TwoChartCurve ℂ} (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (U : Cover (mirrorHom h) C) (hι : HopfAlgebra.IsComplexification ι) (ρ₀ : RelatorGroup g →* K) :
    ∃ T : TwoChartTorsor A C (smoothAt ι ρ₀), U.IsFlatNear ι ρ₀ T (evalAt ι ρ₀) := by
  obtain ⟨f₀, hf₀⟩ := exists_restriction hg hh hι ρ₀ U.isChart₀ U.isChart Set.subset_union_left
    (ψ := (C.res₀ _).restrictScalars ℂ) (r := C.i₀) (fun f a => by simp) U.apply_i₀
  obtain ⟨f₁, hf₁⟩ := exists_restriction hg hh hι ρ₀ U.isChart₁ U.isChart Set.subset_union_right
    (ψ := (C.res₁ _).restrictScalars ℂ) (r := C.i₁) (fun f a => by simp) U.apply_i₁
  exact ⟨⟨_, _, _, f₀, f₁⟩, familyFrame hg hh hι ρ₀ U.isChart₀, familyFrame hg hh hι ρ₀ U.isChart₁,
    familyFrame hg hh hι ρ₀ U.isChart, 1, one_ne_zero, fun ρ _ =>
    ⟨isFlatFrame_familyFrame hg hh hι ρ₀ U.isChart₀ ρ,
      isFlatFrame_familyFrame hg hh hι ρ₀ U.isChart₁ ρ,
      isFlatFrame_familyFrame hg hh hι ρ₀ U.isChart ρ,
      fun z x => congrFun (congrArg Subtype.val (hf₀ x)) (ρ, z),
      fun z x => congrFun (congrArg Subtype.val (hf₁ x)) (ρ, z)⟩⟩

end UnitaryBundles
