/-
The compact objects of centered bimodule categories.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.CompactCentral
import Canon.PrTensor.CenteredComposite

/-!
# Compact objects of centered bimodule categories

* `HigherFusion.compactCentered`: the compact objects of a centered bimodule category, a 2-morphism
  of `Alg₂(Cat_k)`.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor SharedLemmasB
open HigherFusion.IsInvertibleBraidedCategory

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace HigherFusion

variable {k : Type u} [Field k] {X Y : BrTensCat k} (hX : IsObj X) (hY : IsObj Y)

/-- The compact objects of a centered bimodule category. -/
@[reducible]
noncomputable def compactCentered {C D : CentralAlg X Y} (hC : IsOne C) (hD : IsOne D)
    (M : CenteredBimod C D) (hM : IsTwo M) :
    CenteredBimodC (compactCentral hX hY C hC) (compactCentral hX hY D hD) where
  toBimodCatC := compactBimod hC.1 hD.1 M.toBimodCatB ⟨hM.1, hM.2.1, hM.2.2⟩
  centering p m := ObjectProperty.isoMk _ (M.centering (p.1.obj, p.2.obj) m.obj)
  centering_naturality f g := by
    ext
    exact M.centering_naturality (Prod.mkHom f.1.hom f.2.hom) g.hom
  centering_left p c m := by
    ext
    exact M.centering_left (p.1.obj, p.2.obj) c.obj m.obj
  centering_right p m d := by
    ext
    exact M.centering_right (p.1.obj, p.2.obj) m.obj d.obj
  centering_tensor p q m := by
    ext
    exact M.centering_tensor (p.1.obj, p.2.obj) (q.1.obj, q.2.obj) m.obj

end HigherFusion
