import Canon.Lemmas.ClassicalLanglands.BunG.Frames.Vanishing
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.Universal
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The parts of a scheme of framed families as universal families

The families at the parts of a scheme of framed families are a system of universal families with
frames, and a point of the scheme is invertible on a part exactly when its family comes from it.

Original citation: Faltings, Stable G-bundles and projective connections.
See more: Gómez, Algebraic stacks, arXiv:math/9911199, Definition 2.3; Hoskins, Moduli problems and
geometric invariant theory (after Faltings, 1993).

## Main results

* `LanglandsSpectral.FrameScheme.universalFrames`,
  `LanglandsSpectral.FrameScheme.exists_universalFrames`: the system.
* `LanglandsSpectral.FrameScheme.smooth_away`: the parts are smooth.
-/

noncomputable section

open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor

universe u

namespace LanglandsSpectral.FrameScheme

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}

/-- The functions generate the unit ideal at the inclusion of a part. -/
theorem span_toAlgHom_eq_top (Q : FrameScheme C c m a) (i : Q.ι) :
    Ideal.span (Set.range (IsScalarTower.toAlgHom k Q.A (Localization.Away (Q.f i)) ∘ Q.f)) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i, rfl⟩)
    (IsLocalization.Away.algebraMap_isUnit (Q.f i))

/-- A part is met exactly where its function is invertible at the point of a framed family. -/
theorem isUnit_iff_exists_hom (hc : FDComod.IsComatrix (k := k) c) (Q : FrameScheme C c m a)
    (i : Q.ι) {U : TwoChartTorsor H C (Localization.Away (Q.f i))}
    {v : Fin a → U.P₀.rows c × U.P₁.rows c} (hU : Function.Surjective (U.cech c (m - 1)))
    (hv : U.IsFrame c m v)
    (hpt : Q.IsPoint (IsScalarTower.toAlgHom k Q.A (Localization.Away (Q.f i))) U v)
    {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R']
    {T : TwoChartTorsor H C R} {w : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hT : Function.Surjective (T.cech c (m - 1))) (hw : T.IsFrame c m w) {x : Q.A →ₐ[k] R}
    (hx : Q.IsPoint x T w) {f : R →ₐ[k] R'} {T' : TwoChartTorsor H C R'} (h : Hom f T T') :
    IsUnit (f (x (Q.f i))) ↔ ∃ (ψ : Localization.Away (Q.f i) →ₐ[k] R') (h' : Hom ψ U T'),
      ∀ j, h'.mapPair (v j) = h.mapPair (w j) := by
  have hT' := h.surjective_cech hc hT
  have hw' := h.isFrame hc (surjective_cech_mono hT (by omega)) hw
  constructor
  · intro hu
    have hu' : IsUnit (f.comp x (Q.f i)) := hu
    obtain ⟨ψ, hψ⟩ : ∃ ψ : Localization.Away (Q.f i) →ₐ[k] R',
        ψ.comp (IsScalarTower.toAlgHom k Q.A _) = f.comp x := by
      refine ⟨IsLocalization.Away.liftAlgHom (Q.f i) hu', AlgHom.ext fun y ↦ ?_⟩
      rw [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, IsLocalization.Away.liftAlgHom_apply]
      exact IsLocalization.Away.lift_eq (Q.f i) hu' y
    exact ⟨ψ, Q.exists_hom ψ hU hv hpt hT' hw' (hψ ▸ Q.map h hx)⟩
  · rintro ⟨ψ, h', he⟩
    have h₁ := Q.map h' hpt
    rw [show h'.mapPair ∘ v = h.mapPair ∘ w from funext he] at h₁
    have e := DFunLike.congr_fun ((Q.existsUnique_point hT' hw').unique (Q.map h hx) h₁) (Q.f i)
    rw [← AlgHom.comp_apply, e]
    exact (IsLocalization.Away.algebraMap_isUnit (Q.f i)).map ψ

/-- Maps out of the family of a part are determined by the images of its frame. -/
theorem eq_of_mapPair_eq (hc : FDComod.IsComatrix (k := k) c) (Q : FrameScheme C c m a)
    (i : Q.ι) {U : TwoChartTorsor H C (Localization.Away (Q.f i))}
    {v : Fin a → U.P₀.rows c × U.P₁.rows c} (hU : Function.Surjective (U.cech c (m - 1)))
    (hv : U.IsFrame c m v)
    (hpt : Q.IsPoint (IsScalarTower.toAlgHom k Q.A (Localization.Away (Q.f i))) U v)
    {R' : Type u} [CommRing R'] [Algebra k R'] {T' : TwoChartTorsor H C R'}
    {ψ ψ' : Localization.Away (Q.f i) →ₐ[k] R'} (h : Hom ψ U T') (h' : Hom ψ' U T')
    (he : ∀ j, h.mapPair (v j) = h'.mapPair (v j)) :
    ψ = ψ' ∧ h.map₀ = h'.map₀ ∧ h.map₁ = h'.map₁ ∧ h.map = h'.map := by
  have hT' := h.surjective_cech hc hU
  have hw' := h.isFrame hc (surjective_cech_mono hU (by omega)) hv
  have h₁ := Q.map h' hpt
  rw [show h'.mapPair ∘ v = h.mapPair ∘ v from funext fun l ↦ (he l).symm] at h₁
  have e : ψ = ψ' := IsLocalization.algHom_ext (Submonoid.powers (Q.f i))
    ((Q.existsUnique_point hT' hw').unique (Q.map h hpt) h₁)
  subst e
  obtain rfl := Q.hom_eq hU hv h h' he
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The family on a part. -/
def partFamily (Q : FrameScheme C c m a) (i : Q.ι) :
    TwoChartTorsor H C (Localization.Away (Q.f i)) :=
  (Q.exists_family _ (Q.span_toAlgHom_eq_top i)).choose

/-- The frame of the family on a part. -/
def partFrame (Q : FrameScheme C c m a) (i : Q.ι) :
    Fin a → (Q.partFamily i).P₀.rows c × (Q.partFamily i).P₁.rows c :=
  (Q.exists_family _ (Q.span_toAlgHom_eq_top i)).choose_spec.choose

/-- The family on a part is framed, with the inclusion of the part as its point. -/
theorem partFamily_spec (Q : FrameScheme C c m a) (i : Q.ι) :
    Function.Surjective ((Q.partFamily i).cech c (m - 1)) ∧
      (Q.partFamily i).IsFrame c m (Q.partFrame i) ∧
        Q.IsPoint (IsScalarTower.toAlgHom k Q.A (Localization.Away (Q.f i))) (Q.partFamily i)
          (Q.partFrame i) :=
  (Q.exists_family _ (Q.span_toAlgHom_eq_top i)).choose_spec.choose_spec

/-- The system of universal families on the parts. -/
def universalFrames (hc : FDComod.IsComatrix (k := k) c) (Q : FrameScheme C c m a) :
    UniversalFrames C c m a where
  ι := Q.ι
  B i := Localization.Away (Q.f i)
  finitePresentation := Q.finitePresentation
  U := Q.partFamily
  v := Q.partFrame
  surjective_cech i := (Q.partFamily_spec i).1
  isFrame i := (Q.partFamily_spec i).2.1
  cover R _ _ T w hT hw := by
    obtain ⟨x, hx, -⟩ := Q.existsUnique_point hT hw
    exact ⟨x ∘ Q.f, Q.span_eq_top hT hw hx, fun i R' _ _ f T' h ↦
      Q.isUnit_iff_exists_hom hc i (Q.partFamily_spec i).1 (Q.partFamily_spec i).2.1
        (Q.partFamily_spec i).2.2 hT hw hx h⟩
  ext i R' _ _ T' ψ ψ' h h' he :=
    Q.eq_of_mapPair_eq hc i (Q.partFamily_spec i).1 (Q.partFamily_spec i).2.1
      (Q.partFamily_spec i).2.2 h h' he

/-- The parts are finitely many. -/
theorem finite_universalFrames (hc : FDComod.IsComatrix (k := k) c) (Q : FrameScheme C c m a) :
    Finite (Q.universalFrames hc).ι :=
  Q.finite

/-- **The parts of a scheme of framed families form a system of universal families.** -/
theorem exists_universalFrames (hc : FDComod.IsComatrix (k := k) c) (Q : FrameScheme C c m a) :
    ∃ F : UniversalFrames C c m a, Finite F.ι ∧ ∃ e : F.ι ≃ Q.ι,
      ∀ i, Nonempty (F.B i ≃ₐ[k] Localization.Away (Q.f (e i))) :=
  ⟨Q.universalFrames hc, Q.finite_universalFrames hc, Equiv.refl _, fun _ ↦ ⟨AlgEquiv.refl⟩⟩

/-- **The parts are smooth** under a smooth linearly reductive group. -/
theorem smooth_away (hc : FDComod.IsComatrix (k := k) c) [Algebra.Smooth k H] {μ : H →ₗ[k] k}
    (hμ : RightComodule.IsNormalizedIntegral μ) (Q : FrameScheme C c m a) (i : Q.ι) :
    Algebra.Smooth k (Localization.Away (Q.f i)) := by
  obtain ⟨F, -, e, he⟩ := Q.exists_universalFrames hc
  obtain ⟨φ⟩ := e.apply_symm_apply i ▸ he (e.symm i)
  have := UniversalFrames.formallySmooth (F := F) (i := e.symm i) hc hμ
  exact ⟨.of_equiv φ, Q.finitePresentation i⟩

end LanglandsSpectral.FrameScheme

end
