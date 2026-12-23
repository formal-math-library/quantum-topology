import Canon.ClassicalLanglands.ConnectionFamily
import Canon.Lemmas.ClassicalLanglands.BunG.Atlas.Model
import Canon.Lemmas.LanglandsSpectral.SL.FrameScheme.Action
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Framed families over fields come from the union of the parts

The inclusions of the parts give one point of a scheme of framed families over the product of
their algebras, every point over a field factors through it, so the bundles that have frames over
fields map to the bundle of its family.

See more: Faltings, *Stable G-bundles and projective connections*, §1.

## Main definitions

* `LanglandsSpectral.FrameScheme.unionPoint`: the point on the product of the parts.

## Main results

* `LanglandsSpectral.FrameScheme.nonempty_hom_unionPoint`: the maps of bundles over fields.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)

namespace LanglandsSpectral.FrameScheme

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}

/-- The product of the algebras of the parts. -/
abbrev unionAlgebra {C : TwoChartCurve k} (Q : FrameScheme C c m a) : CommAlgCat.{u} k :=
  CommAlgCat.of k (∀ i, Localization.Away (Q.f i))

/-- The point of the union of the parts. -/
def unionPoint {C : TwoChartCurve k} (Q : FrameScheme C c m a) : Q.Point Q.unionAlgebra :=
  ⟨CommAlgCat.ofHom (AlgHom.pi fun i ↦ IsScalarTower.toAlgHom k Q.A (Localization.Away (Q.f i))),
    by
      classical
      have := Fintype.ofFinite Q.ι
      rw [Ideal.eq_top_iff_one, ← Finset.univ_sum_single (1 : Q.unionAlgebra)]
      refine Ideal.sum_mem _ fun i _ ↦ ?_
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.1
        (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (Q.f i)) (Q.f i))
      let pt : Q.A →ₐ[k] Q.unionAlgebra :=
        AlgHom.pi fun i ↦ IsScalarTower.toAlgHom k Q.A (Localization.Away (Q.f i))
      have key : pt (Q.f i) * Pi.single i v = Pi.single i 1 := by
        funext j
        rcases eq_or_ne j i with rfl | h
        · simp [pt, hv]
        · simp [pt, h]
      exact key ▸ Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_range_self (f := fun i ↦ pt (Q.f i)) i))⟩

/-- Points over fields factor through the union of the parts. -/
theorem exists_unionPoint_comp_eq {C : TwoChartCurve k} (Q : FrameScheme C c m a) {L : Type u}
    [Field L] [Algebra k L] (x : Q.A →ₐ[k] L) (hx : Ideal.span (Set.range (x ∘ Q.f)) = ⊤) :
    ∃ g : Q.unionAlgebra →ₐ[k] L, g.comp Q.unionPoint.1.hom = x := by
  obtain ⟨i, hi⟩ : ∃ i, x (Q.f i) ≠ 0 := by
    by_contra! h
    rw [Ideal.span_eq_bot.2 (by rintro _ ⟨i, rfl⟩; exact h i)] at hx
    exact bot_ne_top hx
  refine ⟨(IsLocalization.Away.liftAlgHom (Q.f i) (IsUnit.mk0 _ hi)).comp
    (Pi.evalAlgHom k (fun j ↦ Localization.Away (Q.f j)) i), AlgHom.ext fun y ↦ ?_⟩
  exact IsLocalization.Away.lift_eq (S := Localization.Away (Q.f i)) (Q.f i) (g := x.toRingHom)
    (IsUnit.mk0 _ hi) y

variable [IsAlgClosed k] [Algebra.FinitePresentation k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **Bundles with a frame over fields map to the bundle of the union of the parts.** -/
theorem nonempty_hom_unionPoint (Q : FrameScheme C.toTwoChartCurve c m a)
    (M₀ : Model (Q.family Q.unionPoint))
    (hfr : ∀ (L : CommAlgCat.{u} k) (E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op L))), E.ConnectionAlongFst → IsField L →
      ∃ (T : TwoChartTorsor H C.toTwoChartCurve L) (M : Model T)
        (_ : (⟨(Spec (.of L)).asOver (Spec (.of k)), E⟩ :
          Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ M.obj)
        (w : Fin a → T.P₀.rows c × T.P₁.rows c),
        Function.Surjective (T.cech c (m - 1)) ∧ T.IsFrame c m w)
    (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
    (hA : IsField A.toBunPoint.algebra) :
    Nonempty ((⟨(Spec (.of A.toBunPoint.algebra)).asOver (Spec (.of k)),
      A.toBunPoint.torsor⟩ : Bun X ((Spec (.of H)).asOver (Spec (.of k)))) ⟶ M₀.obj) := by
  obtain ⟨T, M, e, w, hT, hw⟩ := hfr _ _ A.connection hA
  obtain ⟨x, hx, -⟩ := Q.existsUnique_point hT hw
  let := hA.toField
  obtain ⟨g, hg⟩ := Q.exists_unionPoint_comp_eq x (Q.span_eq_top hT hw hx)
  obtain ⟨h, -⟩ := Q.exists_hom g (Q.surjective_cech_family _) (Q.isFrame_frame _)
    (Q.isPoint_frame _) hT hw (hg ▸ hx)
  exact ⟨e ≫ M₀.map M h⟩

end LanglandsSpectral.FrameScheme

end
