import Canon.Lemmas.Jacobi.Wheeling.ContractComm
import Canon.Lemmas.Jacobi.Wheeling.LegSpan
import Canon.Lemmas.Jacobi.Wheeling.ContractLinkMem
import Canon.Lemmas.Jacobi.Wheeling.LinkRelatorOps

/-!
# Diagrams with legs at given colours only

`legsOnly κ T` is the span of the classes of the diagrams all of whose legs lie at the sites of
a set `T`. It is closed under the product, lies among the diagrams without legs on the strands
when `T` contains none of them, and is kept by the contractions.

## Main definitions

* `Jacobi.TangleSpace.legsOnly`: the span of the diagrams with legs at the sites of `T` only.

## Main statements

* `Jacobi.TangleSpace.contract_mem_legsOnly`: contractions keep `legsOnly`.
* `Jacobi.TangleSpace.mul_legsOnly_mem_linkRelators`: a product with an element of `legsOnly`
  keeps the link relators at the colours outside `T`.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type}

/-- Gluing an open diagram into a diagram does not raise the number of legs at any site. -/
theorem numLegs_glueInto_le (C : TangleDiagram Unit) (D : TangleDiagram S) (φ : C.L ↪ D.L)
    (h : C.GlueAdmissible D φ) (u : S) : (C.glueInto D φ h).numLegs u ≤ D.numLegs u :=
  List.length_filterMap_le _ _

/-- Every leg of a diagram without legs outside a set of sites lies at a site of the set. -/
theorem exists_mem_legs_of_forall_numLegs_eq_zero {T : Set S} {U : TangleDiagram S}
    (hU : ∀ c, c ∉ T → U.numLegs c = 0) (l : U.L) : ∃ c ∈ T, l ∈ U.legs c := by
  obtain ⟨c, hc⟩ := U.legs_cover l
  refine ⟨c, ?_, hc⟩
  by_contra h
  rw [List.length_eq_zero_iff.mp (hU c h)] at hc
  exact List.not_mem_nil hc

end TangleDiagram

namespace TangleSpace

open TangleDiagram

section commRing

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The span of the classes of the diagrams all of whose legs lie at the sites of `T`. -/
def legsOnly (T : Set S) : Submodule k (TangleSpace k κ) :=
  legSpan κ fun n => ∀ c, c ∉ T → n c = 0

variable {k κ}

/-- The class of a diagram with legs at the sites of `T` only. -/
theorem of_mem_legsOnly {T : Set S} {D : TangleDiagram S} (h : ∀ c, c ∉ T → D.numLegs c = 0) :
    of k κ D ∈ legsOnly k κ T :=
  of_mem_legSpan D h

/-- A larger set of sites gives a larger span. -/
theorem legsOnly_mono {T T' : Set S} (h : T ⊆ T') : legsOnly k κ T ≤ legsOnly k κ T' :=
  legSpan_mono fun _ hn c hc => hn c fun hT => hc (h hT)

/-- The projection onto the diagrams without legs at a free colour outside `T` fixes the
diagrams with legs at the sites of `T` only. -/
theorem legFree_eq_self_of_mem_legsOnly {T : Set S} {f : TangleSpace k κ}
    (hf : f ∈ legsOnly k κ T) {u : S} (hu : u ∉ T)
    (hκu : κ u = SiteKind.asterisk ∨ κ u = SiteKind.circledAsterisk) :
    legFree κ u hκu f = f := by
  refine sub_eq_zero.mp ((Submodule.mem_bot k).mp
    (map_mem_of_mem_legSpan (legFree κ u hκu - LinearMap.id) ⊥ (fun D hD => ?_) hf))
  rw [Submodule.mem_bot, LinearMap.sub_apply, legFree_of, if_pos (hD u hu), LinearMap.id_apply,
    sub_self]

variable [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- The product of diagrams with legs at the sites of `T` only has legs there only. -/
theorem mul_mem_legsOnly {T : Set S} {f g : TangleSpace k κ} (hf : f ∈ legsOnly k κ T)
    (hg : g ∈ legsOnly k κ T) : f * g ∈ legsOnly k κ T :=
  mul_mem_legSpan hf hg fun m n hm hn c hc => by
    rw [Pi.add_apply, hm c hc, hn c hc, add_zero]

/-- Diagrams with legs at plain colours only have no legs on the strands. -/
theorem mem_freeLegged_of_mem_legsOnly {T : Set S} {f : TangleSpace k κ}
    (hf : f ∈ legsOnly k κ T) (hT : ∀ c ∈ T, κ c = SiteKind.asterisk) :
    f ∈ freeLegged (k := k) κ :=
  mem_freeLegged_of_mem_legSpan hf fun n hn s hs => hn s fun hsT => by
    rw [hT s hsT] at hs
    cases hs

/-- A product with diagrams with legs at the sites of `T` only keeps the link relators at a
colour outside `T`. -/
theorem mul_legsOnly_mem_linkRelators {T : Set S} {p : S} (hp : p ∉ T) {R W : TangleSpace k κ}
    (hR : R ∈ linkRelators κ p) (hW : W ∈ legsOnly k κ T) :
    R * W ∈ linkRelators (k := k) κ p := by
  refine map_mem_of_mem_legSpan (LinearMap.mulLeft k R) (linkRelators κ p) (fun U hU => ?_) hW
  have key : linkRelators (k := k) κ p
      ≤ (linkRelators κ p).comap (LinearMap.mulRight k (of k κ U)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, t, ℓ, ht, hℓ, rfl⟩
    change linkRelator κ p D ℓ * of k κ U ∈ linkRelators κ p
    rw [linkRelator_mul_of κ D U ℓ (List.length_eq_zero_iff.mp (hU p hp))]
    exact Submodule.subset_span
      ⟨D.stack U, t, Sum.inl ℓ, ht, (inl_mem_stack_legs D U t ℓ).mpr hℓ, rfl⟩
  exact key hR

end commRing

section field

variable {k : Type*} [Field k] {S : Type} {κ : S → SiteKind}

/-- The contractions keep the span of the diagrams with legs at the sites of `T` only. -/
theorem contract_mem_legsOnly {T : Set S} {f : TangleSpace k κ} (hf : f ∈ legsOnly k κ T)
    (x t : S) (hx : κ x = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk) :
    contract κ x t hx ht f ∈ legsOnly k κ T := by
  classical
  refine map_mem_of_mem_legSpan (contract κ x t hx ht) (legsOnly k κ T) (fun D hD => ?_) hf
  rw [contract_of]
  split_ifs
  · refine Submodule.smul_mem _ _ ?_
    unfold strutSum glueSum
    refine Submodule.sum_mem _ fun φ _ => ?_
    split_ifs with h
    · exact of_mem_legsOnly fun c hc =>
        Nat.le_zero.mp ((numLegs_glueInto_le _ D φ h.2 c).trans (hD c hc).le)
    · exact Submodule.zero_mem _
  · exact Submodule.zero_mem _

/-- The contraction of two colours keeps the link relators at a third colour. -/
theorem contract_mem_linkRelators {x t p : S} (hx : κ x = SiteKind.asterisk)
    (ht : κ t = SiteKind.asterisk) (hpx : p ≠ x) (hpt : p ≠ t) {R : TangleSpace k κ}
    (hR : R ∈ linkRelators κ p) : contract κ x t hx ht R ∈ linkRelators (k := k) κ p := by
  have key : linkRelators (k := k) κ p ≤ (linkRelators κ p).comap (contract κ x t hx ht) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, t', ℓ, ht', hℓ, rfl⟩
    exact contract_linkRelator_mem κ x t p hx ht hpx hpt D ℓ ht' hℓ
  exact key hR

end field

end TangleSpace

end Jacobi

end
