import Canon.LanglandsStatement.PerverseCrystal
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.EtaleCover

/-!
# Étale covers by a point have finite rational fibres

The fibre of an étale cover at a rational point is an étale algebra over the field, which is finite.

## Main results

* `LanglandsStatement.hasFiniteRationalFibres_of_isEtaleCover`.
-/

universe u

open CategoryTheory Limits

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] {Y : ClassicalPrestack k}

/-- **A point that is an étale cover has finite rational fibres.** -/
theorem hasFiniteRationalFibres_of_isEtaleCover {a : Y.obj} (h : Y.IsEtaleCover a) :
    HasFiniteRationalFibres Y a := fun b ⟨e⟩ => by
  obtain ⟨c, i, j, ⟨hc⟩, hj, -⟩ := h b
  let e' := CommAlgCat.algEquivOfIso e
  have hk : (algebraMap k (Y.p.obj c)).Etale := by
    rw [show algebraMap k (Y.p.obj c) = (Y.p.map j).hom.toRingHom.comp e'.symm.toRingHom from
      RingHom.ext fun r => (((Y.p.map j).hom.comp e'.symm.toAlgHom).commutes r).symm]
    exact RingHom.Etale.respectsIso.2 _ e'.symm.toRingEquiv hj
  have : Algebra.Etale k (Y.p.obj c) := RingHom.etale_algebraMap.1 hk
  have : Module.Finite k (Y.p.obj c) := Algebra.FormallyUnramified.finite_of_free _ _
  have : Finite (Y.p.obj c ⟶ Y.p.obj b) := Finite.of_injective
    (fun g => (g ≫ e.hom).hom) fun g g' hg => (cancel_mono e.hom).1 (CommAlgCat.hom_ext hg)
  choose φ hφ using fun f : {f : Y.p.obj a ⟶ Y.p.obj b // ∃ φ : a ⟶ b, Y.p.map φ = f} => f.2
  let g f := BinaryCofan.IsColimit.desc' hc (φ f) (𝟙 b)
  have hg f : Y.p.map i ≫ Y.p.map (g f).1 = f.1 :=
    (Y.p.map_comp _ _).symm.trans ((congrArg Y.p.map (g f).2.1).trans (hφ f))
  exact Finite.of_injective (β := Y.p.obj c ⟶ Y.p.obj b) (fun f => Y.p.map (g f).1) fun f f' hf =>
    Subtype.ext ((hg f).symm.trans ((congrArg _ hf).trans (hg f')))

end LanglandsStatement
