import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Dense

/-!
# Endomorphisms of units under dense embeddings

A dense embedding of linear Gray categories is fully faithful on the endomorphisms of the units, and
all endomorphisms are retracts of values.
-/

universe w u

open CategoryTheory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification.IsDenseEmbedding

variable {k : Type w} [Field k] {ι : Type} {C L : LinearGrayCat.{w, u} k ι} {Φ : C ⟶ L}
  (hΦ : IsDenseEmbedding Φ) (i : ι)

private theorem isEquivalence_castEnd {B : LinearTwoCat.{w, u} k} {a b : B} (h : a = b) :
    (castEnd h).IsEquivalence := by
  subst h
  exact inferInstanceAs (𝟭 _).IsEquivalence

include hΦ

theorem full_endMap : (Φ.endMap i).Full :=
  have := hΦ.full (C.unit i) (C.unit i)
  have := isEquivalence_castEnd (Φ.obj_unit i)
  inferInstanceAs (_ ⋙ castEnd _).Full

theorem faithful_endMap : (Φ.endMap i).Faithful :=
  have := hΦ.faithful (C.unit i) (C.unit i)
  have := isEquivalence_castEnd (Φ.obj_unit i)
  inferInstanceAs (_ ⋙ castEnd _).Faithful

theorem exists_retract_endMap {i : ι} (z : L.EndUnit i) :
    ∃ f : C.EndUnit i, Nonempty (Retract z ((Φ.endMap i).obj f)) := by
  have := isEquivalence_castEnd (Φ.obj_unit i)
  obtain ⟨f, ⟨r⟩⟩ := hΦ.exists_retract ((castEnd (Φ.obj_unit i)).objPreimage z)
  exact ⟨f, ⟨(Retract.ofIso ((castEnd (Φ.obj_unit i)).objObjPreimageIso z).symm).trans
    (r.map (castEnd (Φ.obj_unit i)))⟩⟩

end FurtherProofs.MultifusionClassification.IsDenseEmbedding
