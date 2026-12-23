/-
The fibre classes of the Seifert vertices of a tree of tori with boundary.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.EdgeClasses
import Canon.Lemmas.FurtherProofs.UniversalPairing.VisibleTorus.Proofs.Neighbours

/-!
# The classes of the Seifert vertices

A group acts on a tree of tori whose vertices are Seifert or Klein, or have edges like cusps, such
as the hyperbolic pieces and the pieces at the boundary.  Let the fibres of neighbouring Seifert
vertices, and of the two neighbours of a Klein vertex, have no common power.  Then different Seifert
vertices have different fibre classes, and the group of a Seifert vertex is the stabiliser of its
class.

## Main results

* `UniversalPairing.IsTorusTree.eq_of_mk_eq`: Seifert vertices with one class.
* `UniversalPairing.IsTorusTree.stabilizer_mk`: the stabiliser of the class.
-/

open Function MulAction

namespace UniversalPairing

variable {X V : Type*} [Group X] [MulAction X V] {T : SimpleGraph V} {v w : V} {t s : X}
  (hT : IsTorusTree X T)
  (hV : ∀ v, IsCuspVertex X T v ∨ (∃ t : X, IsSeifertVertex T v t) ∨ IsKleinVertex X T v)
  (hSS : ∀ ⦃v w⦄ ⦃t t' : X⦄, T.Adj v w → IsSeifertVertex T v t → IsSeifertVertex T w t' →
    PowerClass.mk t ≠ .mk t')
  (hKK : ∀ ⦃v w⦄, T.Adj v w → IsKleinVertex X T v → ¬ IsKleinVertex X T w)
  (hSKS : ∀ ⦃v w w'⦄ ⦃t t' : X⦄, IsKleinVertex X T v → T.Adj v w → T.Adj v w' → w ≠ w' →
    IsSeifertVertex T w t → IsSeifertVertex T w' t' → PowerClass.mk t ≠ .mk t')
include hT hV hSS hKK hSKS

/-- **Different Seifert vertices have different fibre classes.** -/
theorem IsTorusTree.eq_of_mk_eq (hv : IsSeifertVertex T v t) (hw : IsSeifertVertex T w s)
    (h : PowerClass.mk t = .mk s) : v = w := by
  by_contra hvw
  obtain ⟨g, ⟨hgv, hgw⟩, hg⟩ := PowerClass.Meets.exists_mem_inf (c := .mk t)
    (K := stabilizer X v) (L := stabilizer X w) ⟨t, hv.smul_eq, rfl⟩ ⟨s, hw.smul_eq, h.symm⟩
  have hg1 : g ≠ 1 := by
    rintro rfl
    exact hT.mk_ne_mk_one hv.ne_one hg.symm
  obtain ⟨a, ha, hda, hfix⟩ := hT.exists_adj hvw
  have hga := hfix g hgv hgw
  rcases eq_or_ne a w with rfl | haw
  · exact hSS ha hv hw h
  obtain ⟨b, hb, hdb, hfix'⟩ := hT.exists_adj haw
  have hgb := hfix' g hga hgw
  have hvb : v ≠ b := fun e => by
    rw [← e] at hdb
    omega
  rcases hV a with h1 | ⟨u, h1⟩ | h1
  · exact hvb (h1.eq_of_smul_eq ha.symm hb hg1 hga hgv hgb)
  · exact hSS ha hv h1 (hg.symm.trans (h1.mk_eq_mk ha.symm hb hvb hg1 hga hgv hgb))
  rcases eq_or_ne b w with rfl | hbw
  · exact hSKS h1 ha.symm hb hvb hv hw h
  obtain ⟨c, hc, hdc, hfix''⟩ := hT.exists_adj hbw
  have hgc := hfix'' g hgb hgw
  have hac : a ≠ c := fun e => by
    rw [← e] at hdc
    omega
  rcases hV b with h2 | ⟨u, h2⟩ | h2
  · exact hac (h2.eq_of_smul_eq hb.symm hc hg1 hgb hga hgc)
  · exact hSKS h1 ha.symm hb hvb hv h2
      (hg.symm.trans (h2.mk_eq_mk hb.symm hc hac hg1 hgb hga hgc))
  · exact hKK hb h1 h2

/-- **The group of a Seifert vertex** is the stabiliser of the class of its fibre. -/
theorem IsTorusTree.stabilizer_mk (hv : IsSeifertVertex T v t) :
    stabilizer X (PowerClass.mk t) = stabilizer X v := by
  ext x
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · exact hT.eq_of_mk_eq hV hSS hKK hSKS (hv.smul hT x) hv hx
  · rw [mem_stabilizer_iff, PowerClass.smul_mk]
    rcases hv.isFibreOf.2 x hx with h | h
    · rw [h]
    · rw [h, ← zpow_neg_one, PowerClass.mk_zpow _ (by norm_num)]

end UniversalPairing
