/-
The presentation of handlebodies from operations on layered states with the standard values.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Fullness.Full
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Moves.Invariance
import Canon.Lemmas.HandleCalculus.FreeBPHopf.ReadBack.Faithful
import Canon.Lemmas.HandleCalculus.FreeBPHopf.ReadBack.StdStates
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Universal

/-!
# Handlebodies as the free category on a BP Hopf algebra, from operations on states

* `HandleCalculus.FreeBP.presentation_of_opsData`: chord operations in the free category with the
  standard maps and the laws of layered states present handlebodies by generators and relations.
-/

open CategoryTheory MonoidalCategory Kirby

namespace HandleCalculus.FreeBP

/-- Chord operations in the free category on a BP Hopf algebra that have the standard maps and
satisfy the laws of layered states make handlebodies the free braided category on the algebra of
the handles. -/
theorem presentation_of_opsData {H : BPHopfObj HandlebodyCat.one}
    (hH : H.HasStructureMaps HandlebodyCat.mulHandle HandlebodyCat.unitHandle
      HandlebodyCat.comulHandle HandlebodyCat.counitHandle HandlebodyCat.antipodeHandle
      HandlebodyCat.ribbonHandle HandlebodyCat.integralHandle HandlebodyCat.cointegralHandle)
    (d : OpsData FreeBPHopfCat.gen) (h : StdMaps d)
    (L : ∀ A : FreeBPHopfCat, LayeredLaws (d.layeredOps A)) :
    (∃ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) (_ : Φ.Braided),
        BPHopfObj.IsMappedTo Φ FreeBPHopfCat.bpHopfObj H) ∧
      ∀ (Φ : FreeBPHopfCat ⥤ HandlebodyCat) [Φ.Braided],
        BPHopfObj.IsMappedTo Φ FreeBPHopfCat.bpHopfObj H →
          (Φ.IsEquivalence ∧ Φ.Full ∧ Φ.Faithful) ∧
          ∀ (Ψ : FreeBPHopfCat ⥤ HandlebodyCat) [Ψ.Braided],
            BPHopfObj.IsMappedTo Ψ FreeBPHopfCat.bpHopfObj H →
              ∃ e : Φ ≅ Ψ, NatTrans.IsMonoidal e.hom :=
  presentation_of_full_of_faithful (handleFunctor_full hH)
    (handleFunctor_faithful hH (fun A => d.layeredOps A) (fun A => d.stdSt (A := A)) L
      (OpsData.stdValues h) fun A _ _ _ _ hfg => (L A).sem_of_twoDeformation hfg)

end HandleCalculus.FreeBP
