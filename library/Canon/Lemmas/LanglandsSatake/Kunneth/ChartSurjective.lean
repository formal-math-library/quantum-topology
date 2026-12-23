import Canon.Lemmas.ClassicalLanglands.SixOperations.FibreChartPresentation
import Canon.Lemmas.LanglandsSatake.Kunneth.SurjectiveLocalization
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Divisibility over the inverse images of affine opens of the base

On a chart of a morphism with coordinates along the fibres, functions from the base commute with
the derivations along the fibres. Over the part above an affine open of the base the chart is
affine, and if each derivation is surjective on the common kernel of those before it in the
sections over the chart of a quasi-coherent D-module, the same holds there.

## Main results

* `LanglandsSatake.commute_mulOn_pullbackSections_ops`
* `LanglandsSatake.isAffineOpen_source_inf_preimage`
* `LanglandsSatake.surjectiveBelow_source_inf_preimage`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands
  ClassicalLanglands.SixOperations ClassicalLanglands.SixOperations.SheafRightQuotient

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} {f : X ⟶ Y}
  {d : ℕ} (c : FibreChart f d)

omit [CharZero k] in
/-- A derivation along the fibres kills the functions of the base. -/
theorem deriv_natAdd_pullbackSections (l : Fin d) (b : Γ(Y.left, c.target)) :
    c.sourceCoord.deriv (Fin.natAdd c.dim l) (pullbackSections f c.source_le b) = 0 := by
  let := pullAlgebra f c.source_le
  have := pullAlgebra_isScalarTower f c.source_le
  refine Eq.trans ?_ (LinearMap.congr_fun (c.targetCoord.deriv_inr_comp_algebraMap
    Γ(X.left, c.source) (c.sourceCoord.reindex finSumFinEquiv.symm)
      (fun i => (CoordinateSystem.reindex_coord _ _ _).trans (c.coord_castAdd i)) l) b)
  rw [LinearMap.comp_apply]
  exact (Derivation.congr_fun (c.sourceCoord.deriv_reindex finSumFinEquiv.symm (.inr l))
    (pullbackSections f c.source_le b)).symm

/-- Functions from the base commute with the derivations along the fibres. -/
theorem commute_mulOn_pullbackSections_ops (l : Fin d) (b : Γ(Y.left, c.target)) :
    Commute (show (differentialOperatorSheaf X).obj.obj (op c.source) from
      mulOn X c.source (pullbackSections f c.source_le b)) (c.ops l) := by
  let Φ := differentialFrameOn X c.isAffineOpen_source c.sourceCoord
  have h : Φ.op (Fin.natAdd c.dim l) * Φ.coeff (pullbackSections f c.source_le b) =
      Φ.coeff (pullbackSections f c.source_le b) * Φ.op (Fin.natAdd c.dim l) := by
    rw [Φ.op_coeff]
    have hz : Φ.der (Fin.natAdd c.dim l) (pullbackSections f c.source_le b) = 0 :=
      deriv_natAdd_pullbackSections c l b
    rw [hz, map_zero, add_zero]
  rw [coe_differentialFrameOn_coeff X c.isAffineOpen_source c.sourceCoord] at h
  exact h.symm

variable [IsSeparated Y.hom]

omit [CharZero k] in
/-- An affine open of the base inside the target is covered by basic opens of the target, whose
functions generate the unit ideal on it. -/
theorem exists_basicOpen_cover_target {V : Y.left.Opens} (hV : IsAffineOpen V) :
    ∃ s : Set Γ(Y.left, c.target), (∀ g ∈ s, Y.left.basicOpen g ≤ V) ∧
      Ideal.span ((restrictSections Y (inf_le_right : V ⊓ c.target ≤ c.target)) '' s) = ⊤ := by
  have : Y.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from Y.hom]; infer_instance⟩
  have hVT : IsAffineOpen (V ⊓ c.target) := hV.inf c.isAffineOpen_target
  refine ⟨{g | Y.left.basicOpen g ≤ V}, fun g hg => hg, hVT.iSup_basicOpen_eq_self_iff.1 ?_⟩
  refine le_antisymm (iSup_le fun g => Y.left.basicOpen_le g.1) fun y hy => ?_
  obtain ⟨g, hg, hyg⟩ := c.isAffineOpen_target.exists_basicOpen_le ⟨y, hy.1⟩ hy.2
  refine Opens.mem_iSup.2 ⟨⟨_, g, hg, rfl⟩, ?_⟩
  exact (Y.left.basicOpen_res g (homOfLE inf_le_right).op).ge ⟨hy, hyg⟩

omit [CharZero k] in
/-- The part of the chart over an affine open of the base is affine. -/
theorem isAffineOpen_source_inf_preimage {V : Y.left.Opens} (hV : IsAffineOpen V) :
    IsAffineOpen (c.source ⊓ f.left ⁻¹ᵁ V) := by
  obtain ⟨s, hs, hspan⟩ := exists_basicOpen_cover_target c hV
  have hle : c.source ⊓ f.left ⁻¹ᵁ V ≤ f.left ⁻¹ᵁ (V ⊓ c.target) := fun x hx =>
    ⟨hx.2, c.source_le hx.1⟩
  let φ := pullbackSections f hle
  let r := restrictSections Y (inf_le_right : V ⊓ c.target ≤ c.target)
  refine isAffineOpen_of_isAffineOpen_basicOpen _ (φ '' (r '' s)) ?_ ?_
  · change Ideal.span (φ.toRingHom '' (r '' s)) = ⊤
    rw [← Ideal.map_span, hspan, Ideal.map_top]
  · rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    have e : φ (r g) = restrictSections X inf_le_left (pullbackSections f c.source_le g) :=
      (pullbackSections_restrict f hle inf_le_right g).symm.trans
        (restrict_pullbackSections f c.source_le inf_le_left g).symm
    rw [e, show X.left.basicOpen (restrictSections X inf_le_left
        (pullbackSections f c.source_le g)) = X.left.basicOpen (pullbackSections f c.source_le g)
      from ?_]
    · exact c.isAffineOpen_source.basicOpen _
    refine (X.left.basicOpen_res _ (homOfLE inf_le_left).op).trans (inf_eq_right.2 ?_)
    refine (Scheme.basicOpen_appLE f.left c.source c.target c.source_le g).trans_le ?_
    exact le_inf inf_le_left (inf_le_right.trans (f.left.preimage_mono (hs g hg)))

/-- On the part of the chart over an affine open of the base, all functions from that open commute
with the derivations along the fibres. -/
theorem commute_mulOn_pullbackSections_ops_res {V : Y.left.Opens} (hV : IsAffineOpen V)
    (hle : c.source ⊓ f.left ⁻¹ᵁ V ≤ f.left ⁻¹ᵁ (V ⊓ c.target))
    (b : Γ(Y.left, V ⊓ c.target)) (l : Fin d) :
    Commute (show (differentialOperatorSheaf X).obj.obj (op (c.source ⊓ f.left ⁻¹ᵁ V)) from
        mulOn X (c.source ⊓ f.left ⁻¹ᵁ V) (pullbackSections f hle b))
      (resElts (differentialOperatorSheaf X) c.ops inf_le_left l) := by
  obtain ⟨s, hs, hspan⟩ := exists_basicOpen_cover_target c hV
  have : Y.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from Y.hom]; infer_instance⟩
  have hVT : IsAffineOpen (V ⊓ c.target) := hV.inf c.isAffineOpen_target
  let W := c.source ⊓ f.left ⁻¹ᵁ V
  let T (g : s) := X.left.basicOpen (pullbackSections f c.source_le g.1)
  have hTD : ∀ g : s, T g ≤ c.source := fun g => X.left.basicOpen_le _
  have hT : ∀ g : s, T g ≤ W := fun g =>
    (Scheme.basicOpen_appLE f.left c.source c.target c.source_le g.1).trans_le
      (le_inf inf_le_left (inf_le_right.trans (f.left.preimage_mono (hs g g.2))))
  refine operators_ext_of_cover (T := T) hT (fun x hx => ?_) fun g => ?_
  · have h : f.left x ∈ ⨆ a : (restrictSections Y inf_le_right '' s : Set Γ(Y.left, V ⊓ c.target)),
        Y.left.basicOpen a.1 := (hVT.iSup_basicOpen_eq_self_iff.2 hspan).ge (hle hx)
    obtain ⟨⟨_, g, hg, rfl⟩, hxg⟩ := Opens.mem_iSup.1 h
    refine Opens.mem_iSup.2 ⟨⟨g, hg⟩,
      (Scheme.basicOpen_appLE f.left c.source c.target c.source_le g).ge ⟨hx.1, ?_⟩⟩
    exact ((Y.left.basicOpen_res g (homOfLE inf_le_right).op).le hxg).2
  · have hTV : T g ≤ f.left ⁻¹ᵁ Y.left.basicOpen g.1 :=
      (Scheme.basicOpen_appLE f.left c.source c.target c.source_le g.1).trans_le inf_le_right
    let := restrictionAlgebra Y (Y.left.basicOpen_le g.1)
    have : IsLocalization (Submonoid.powers g.1) Γ(Y.left, Y.left.basicOpen g.1) :=
      c.isAffineOpen_target.isLocalization_basicOpen g.1
    obtain ⟨⟨a, _, n, rfl⟩, hab⟩ := IsLocalization.surj (Submonoid.powers g.1)
      (restrictSections Y (le_inf (hs g g.2) (Y.left.basicOpen_le g.1) :
        Y.left.basicOpen g.1 ≤ V ⊓ c.target) b)
    have key : ∀ a : Γ(Y.left, c.target), Commute
        (show (differentialOperatorSheaf X).obj.obj (op (T g)) from
          mulOn X (T g) (pullbackSections f hTV (restrictSections Y (Y.left.basicOpen_le g.1) a)))
        (resElts (differentialOperatorSheaf X) c.ops (hTD g) l) := fun a => by
      rw [show pullbackSections f hTV (restrictSections Y (Y.left.basicOpen_le g.1) a) =
          restrictSections X (hTD g) (pullbackSections f c.source_le a) from
        (pullbackSections_restrict f hTV (Y.left.basicOpen_le g.1) a).symm.trans
          (restrict_pullbackSections f c.source_le (hTD g) a).symm,
        ← resRing_mulOn (hTD g)]
      exact (commute_mulOn_pullbackSections_ops c l a).map
        (resRing (differentialOperatorSheaf X) (hTD g))
    let φ : Γ(Y.left, Y.left.basicOpen g.1) →+*
        (differentialOperatorSheaf X).obj.obj (op (T g)) :=
      (mulOn X (T g)).comp (pullbackSections f hTV).toRingHom
    have hu : IsUnit (φ (restrictSections Y (Y.left.basicOpen_le g.1) (g.1 ^ n))) :=
      (IsLocalization.map_units Γ(Y.left, Y.left.basicOpen g.1)
        (⟨g.1 ^ n, n, rfl⟩ : Submonoid.powers g.1)).map φ
    obtain ⟨u, hu⟩ := hu
    let β := φ (restrictSections Y (le_inf (hs g g.2) (Y.left.basicOpen_le g.1)) b)
    have hβ : β = φ (restrictSections Y (Y.left.basicOpen_le g.1) a) * ↑u⁻¹ := by
      rw [Units.eq_mul_inv_iff_mul_eq, hu, ← map_mul]
      exact congrArg φ hab
    have hc : Commute β (resElts (differentialOperatorSheaf X) c.ops (hTD g) l) := by
      rw [hβ]
      have h₁ : ∀ a, Commute (φ (restrictSections Y (Y.left.basicOpen_le g.1) a))
          (resElts (differentialOperatorSheaf X) c.ops (hTD g) l) := key
      exact (h₁ a).mul_left (Commute.units_inv_left (hu ▸ h₁ _))
    have e : resRing (differentialOperatorSheaf X) (hT g)
        (mulOn X W (pullbackSections f hle b)) = β := by
      rw [resRing_mulOn]
      refine congrArg (mulOn X (T g)) ?_
      exact (restrict_pullbackSections f hle (hT g) b).trans
        (pullbackSections_restrict f hTV _ b)
    refine (map_mul (resRing (differentialOperatorSheaf X) (hT g)) _ _).trans
      (Eq.trans ?_ (map_mul (resRing (differentialOperatorSheaf X) (hT g)) _ _).symm)
    rw [resRing_resRing]
    exact (congrArg (· * _) e).trans (hc.eq.trans (congrArg (_ * ·) e.symm))

/-- **Divisibility over the inverse image of an affine open of the base.** -/
theorem surjectiveBelow_source_inf_preimage
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    {V : Y.left.Opens} (hV : IsAffineOpen V) (h : SurjectiveBelow c.ops (M.val.obj (op c.source))) :
    SurjectiveBelow (resElts (differentialOperatorSheaf X) c.ops
        (inf_le_left : c.source ⊓ f.left ⁻¹ᵁ V ≤ c.source))
      (M.val.obj (op (c.source ⊓ f.left ⁻¹ᵁ V))) := by
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  obtain ⟨s, hs, hspan⟩ := exists_basicOpen_cover_target c hV
  have hle : c.source ⊓ f.left ⁻¹ᵁ V ≤ f.left ⁻¹ᵁ (V ⊓ c.target) := fun x hx =>
    ⟨hx.2, c.source_le hx.1⟩
  let r := restrictSections Y (inf_le_right : V ⊓ c.target ≤ c.target)
  let B' := (pullbackSections f hle).toRingHom.range
  have he : ∀ g, pullbackSections f hle (r g) =
      restrictSections X inf_le_left (pullbackSections f c.source_le g) := fun g =>
    (pullbackSections_restrict f hle inf_le_right g).symm.trans
      (restrict_pullbackSections f c.source_le inf_le_left g).symm
  refine surjectiveBelow_of_localizing inf_le_left
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen c.isAffineOpen_source)
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen (isAffineOpen_source_inf_preimage c hV))
    (pullbackSections f hle).toRingHom ?_ (fun g : s => pullbackSections f c.source_le g)
    (fun g => r g) (fun g => (he g).symm) (fun g => ?_)
    (fun g l => commute_mulOn_pullbackSections_ops c l g) ?_ h
  · intro b l
    exact commute_mulOn_pullbackSections_ops_res c hV hle b l
  · refine (Scheme.basicOpen_appLE f.left c.source c.target c.source_le g.1).trans_le ?_
    exact le_inf inf_le_left (inf_le_right.trans (f.left.preimage_mono (hs g g.2)))
  · rw [← hspan, Set.image_eq_range]

end LanglandsSatake

end
