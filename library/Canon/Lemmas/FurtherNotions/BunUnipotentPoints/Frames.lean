import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.TwoChartDuality
import Canon.Lemmas.LanglandsStatement.Whittaker.Character

/-!
# The cohomology of the line of a character on two charts

Sections of a torus bundle on two affine charts of a curve give frames of the line of a character.
The kernel of the difference of coordinates is the group of sections of the line, and its cokernel
is one-dimensional when the line is the canonical bundle.

## Main results

* `FurtherNotions.BunUnipotent.exists_frames`: the frames.
* `FurtherNotions.BunUnipotent.nonempty_sections_equiv`: the kernel.
* `FurtherNotions.BunUnipotent.exists_functional`: the cokernel.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry AlgebraicGeometry.SplitTorus
open ClassicalLanglands ClassicalLanglands.CurveBridge LanglandsStatement BunUnipotent
open AlgebraicGeometry.Scheme.Modules (sectionRes)

namespace FurtherNotions.BunUnipotent

section Frames

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor (scheme k M) C}

/-- Sections of a torus bundle on two charts give frames of the line of a character, in which the
differences of two sections are those of their coordinates. -/
theorem exists_frames {U₀ U₁ : C.left.Opens} (h₀ : IsAffineOpen U₀)
    (h₁ : IsAffineOpen U₁) (h₀₁ : IsAffineOpen (U₀ ⊓ U₁))
    (c : TwoCharts M C F (chartAlg C.hom U₀) (chartAlg C.hom U₁) (chartAlg C.hom (U₀ ⊓ U₁))
      (chartAlgRes C.hom inf_le_left) (chartAlgRes C.hom inf_le_right))
    (hc₀ : c.chart₀ = chartι h₀) (hc₁ : c.chart₁ = chartι h₁) (χ : M) :
    let L := F.associatedBundle (FDComod.character k χ)
    ∃ (e₀ : Γ(L, U₀)) (e₁ : Γ(L, U₁)), L.IsTrivializingSection e₀ ∧ L.IsTrivializingSection e₁ ∧
      ∀ (a : Γ(C.left, U₀)) (b : Γ(C.left, U₁)),
        (show Γ(C.left, U₀ ⊓ U₁) from lineDifference (chartAlgRes C.hom inf_le_left)
          (chartAlgRes C.hom inf_le_right) (c.point (Multiplicative.ofAdd χ)) (a, b)) •
            sectionRes L inf_le_left e₀ =
          sectionRes L inf_le_left (a • e₀) - sectionRes L inf_le_right (b • e₁) := by
  have hσ₀ : (openToChart h₀ ≫ c.sect₀) ≫ F.proj = openι U₀ := by
    exact (Category.assoc _ _ _).trans ((congrArg (openToChart h₀ ≫ ·)
      (c.sect₀_proj.trans hc₀)).trans (openToChart_chartι h₀))
  have hσ₁ : (openToChart h₁ ≫ c.sect₁) ≫ F.proj = openι U₁ := by
    exact (Category.assoc _ _ _).trans ((congrArg (openToChart h₁ ≫ ·)
      (c.sect₁_proj.trans hc₁)).trans (openToChart_chartι h₁))
  obtain ⟨e₀, e₁, he₀, he₁, ht⟩ := exists_characterFrames F _ _ hσ₀ hσ₁
    (openToChart h₀₁ ≫ charPoint c.point) (by
      have h := openToChart h₀₁ ≫= c.transition
      exact (openToChart_chartRes_assoc h₁ h₀₁ inf_le_right c.sect₁).symm.trans (h.trans
        ((comp_lift_assoc _ _ _ _).trans (congrArg (fun z ↦ lift z _ ≫ F.act)
          (openToChart_chartRes_assoc h₀ h₀₁ inf_le_left c.sect₀))))) χ
  rw [charFun_openToChart h₀₁] at ht
  refine ⟨e₀, e₁, he₀, he₁, fun a b => ?_⟩
  have hb : sectionRes _ (inf_le_right : U₀ ⊓ U₁ ≤ U₁) (b • e₁) =
      ((show Γ(C.left, U₀ ⊓ U₁) from c.point (Multiplicative.ofAdd χ)) *
        (show Γ(C.left, U₀ ⊓ U₁) from chartAlgRes C.hom inf_le_right b)) •
          sectionRes _ inf_le_left e₀ := by
    refine (Scheme.Modules.sectionRes_smul _ _ b e₁).trans ((congrArg (_ • ·) ht).trans ?_)
    rw [mul_comm, mul_smul]
    rfl
  rw [hb, Scheme.Modules.sectionRes_smul, ← sub_smul, sub_eq_add_neg]
  rfl

end Frames

section Cohomology

variable {k : Type u} [Field k] {C : Over (Spec (CommRingCat.of k))}
  {L : C.left.Modules} {U₀ U₁ : C.left.Opens} {e₀ : Γ(L, U₀)} {e₁ : Γ(L, U₁)}
  {t : chartAlg C.hom (U₀ ⊓ U₁)}

/-- The kernel of the differences on two charts is the group of sections. -/
theorem nonempty_sections_equiv (hcov : U₀ ⊔ U₁ = ⊤)
    (he₀ : L.IsTrivializingSection e₀) (he₁ : L.IsTrivializingSection e₁)
    (hD : ∀ (a : Γ(C.left, U₀)) (b : Γ(C.left, U₁)),
      (show Γ(C.left, U₀ ⊓ U₁) from lineDifference (chartAlgRes C.hom inf_le_left)
        (chartAlgRes C.hom inf_le_right) t (a, b)) • sectionRes L inf_le_left e₀ =
          sectionRes L inf_le_left (a • e₀) - sectionRes L inf_le_right (b • e₁)) :
    Nonempty (Γ(L, ⊤) ≃+ LinearMap.ker (lineDifference
      (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀))
      (chartAlgRes C.hom (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) t)) := by
  let φ₀ : Γ(C.left, U₀) ≃+ Γ(L, U₀) := AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun a => a • e₀) fun a b => add_smul a b e₀) (by
      have h := he₀ U₀ le_rfl
      rwa [show L.presheaf.map (homOfLE le_rfl).op e₀ = e₀ from
        Scheme.Modules.sectionRes_self L e₀] at h)
  let φ₁ : Γ(C.left, U₁) ≃+ Γ(L, U₁) := AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun a => a • e₁) fun a b => add_smul a b e₁) (by
      have h := he₁ U₁ le_rfl
      rwa [show L.presheaf.map (homOfLE le_rfl).op e₁ = e₁ from
        Scheme.Modules.sectionRes_self L e₁] at h)
  have hker : ∀ a b, lineDifference (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀))
      (chartAlgRes C.hom (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) t (a, b) = 0 ↔
        sectionRes L inf_le_left (φ₀ a) = sectionRes L (inf_le_right : U₀ ⊓ U₁ ≤ U₁) (φ₁ b) :=
    fun a b => by
      rw [← sub_eq_zero (a := sectionRes L _ _)]
      refine Iff.trans ?_ (Eq.congr_left (hD a b))
      refine ((he₀ (U₀ ⊓ U₁) inf_le_left).1.eq_iff' (zero_smul _ _)).symm
  let κ : Γ(L, ⊤) → LinearMap.ker (lineDifference
      (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀))
      (chartAlgRes C.hom (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) t) := fun s =>
    ⟨(φ₀.symm (sectionRes L le_top s), φ₁.symm (sectionRes L le_top s)), (hker _ _).2 (by
      rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
        Scheme.Modules.sectionRes_sectionRes, Scheme.Modules.sectionRes_sectionRes])⟩
  refine ⟨AddEquiv.ofBijective (AddMonoidHom.mk' κ fun s v => Subtype.ext (Prod.ext ?_ ?_))
    ⟨fun s v h => ?_, fun ⟨⟨a, b⟩, h⟩ => ?_⟩⟩
  · exact (congrArg φ₀.symm (map_add _ s v)).trans (map_add _ _ _)
  · exact (congrArg φ₁.symm (map_add _ s v)).trans (map_add _ _ _)
  · refine TopCat.Sheaf.eq_of_locally_eq₂ ⟨L.presheaf, L.isSheaf⟩ (homOfLE (le_top : U₀ ≤ ⊤))
      (homOfLE (le_top : U₁ ≤ ⊤)) hcov.ge s v (φ₀.symm.injective ?_) (φ₁.symm.injective ?_)
    · exact congrArg (fun z => z.1.1) h
    · exact congrArg (fun z => z.1.2) h
  · obtain ⟨s, h₀, h₁⟩ := L.exists_glue_of_cover (U₀ := U₀) (U₁ := U₁)
      (fun y => show y ∈ U₀ ⊔ U₁ from hcov ▸ trivial) (φ₀ a) (φ₁ b) ((hker a b).1 h)
    exact ⟨s, Subtype.ext (Prod.ext (φ₀.symm_apply_eq.2 h₀) (φ₁.symm_apply_eq.2 h₁))⟩

/-- For the canonical bundle of a curve the cokernel of the differences is a line. -/
theorem exists_functional [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve C.hom]
    [L.IsQuasicoherent] (hL : Nonempty (L ≅ Scheme.canonicalBundle C.hom))
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (hcov : U₀ ⊔ U₁ = ⊤)
    (he₀ : L.IsTrivializingSection e₀) (he₁ : L.IsTrivializingSection e₁)
    (hD : ∀ (a : Γ(C.left, U₀)) (b : Γ(C.left, U₁)),
      (show Γ(C.left, U₀ ⊓ U₁) from lineDifference (chartAlgRes C.hom inf_le_left)
        (chartAlgRes C.hom inf_le_right) t (a, b)) • sectionRes L inf_le_left e₀ =
          sectionRes L inf_le_left (a • e₀) - sectionRes L inf_le_right (b • e₁)) :
    ∃ l : chartAlg C.hom (U₀ ⊓ U₁) →ₗ[k] k, Function.Surjective l ∧
      LinearMap.ker l = LinearMap.range (lineDifference
        (chartAlgRes C.hom (inf_le_left : U₀ ⊓ U₁ ≤ U₀))
        (chartAlgRes C.hom (inf_le_right : U₀ ⊓ U₁ ≤ U₁)) t) := by
  obtain ⟨l, hadd, hsmul, hsurj, hker⟩ := exists_cechFunctional L hL h₀ h₁ hcov
  let r : Γ(L, U₀ ⊓ U₁) := sectionRes L inf_le_left e₀
  refine ⟨{ toFun := fun a => l ((show Γ(C.left, U₀ ⊓ U₁) from a) • r)
            map_add' := fun a b => (congrArg l (add_smul (R := Γ(C.left, U₀ ⊓ U₁)) a b r)).trans
              (hadd _ _)
            map_smul' := fun c a => by
              rw [Algebra.smul_def]
              exact (congrArg l (mul_smul (α := Γ(C.left, U₀ ⊓ U₁)) _ a r)).trans (hsmul c _) },
    fun c => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj c
    obtain ⟨a, ha⟩ := (he₀ (U₀ ⊓ U₁) inf_le_left).2 x
    exact ⟨a, congrArg l ha⟩
  · ext a
    refine (hker _).trans ⟨fun ⟨p, q, hpq⟩ => ?_, fun ⟨⟨a₀, a₁⟩, h⟩ => ?_⟩
    · obtain ⟨a₀, rfl⟩ := (he₀ U₀ le_rfl).2 p
      obtain ⟨a₁, rfl⟩ := (he₁ U₁ le_rfl).2 q
      refine ⟨(a₀, a₁), (he₀ (U₀ ⊓ U₁) inf_le_left).1 ((hD a₀ a₁).trans (Eq.trans ?_ hpq))⟩
      exact congrArg₂ (sectionRes L inf_le_left · - sectionRes L inf_le_right ·)
        (congrArg (a₀ • ·) (Scheme.Modules.sectionRes_self L e₀).symm)
        (congrArg (a₁ • ·) (Scheme.Modules.sectionRes_self L e₁).symm)
    · exact ⟨_, _, (hD a₀ a₁).symm.trans (congrArg (fun z : Γ(C.left, U₀ ⊓ U₁) => z • r) h)⟩

end Cohomology

end FurtherNotions.BunUnipotent

end
