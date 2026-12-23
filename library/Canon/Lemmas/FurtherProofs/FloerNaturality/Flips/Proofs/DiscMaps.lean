/-
Maps which agree off a disc induce one map of fundamental groups.
-/
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Maps which agree off a disc

Two maps that agree outside a closed set, and carry this set into one open disc of the target, are
homotopic relative to the points where they agree.

## Main result

* `FurtherProofs.FloerNaturality.mapOfEq_eq_of_disc`.
-/

open Set Function Topology FundamentalGroup

namespace FurtherProofs.FloerNaturality

/-- **Maps which agree off a disc** induce one map of fundamental groups. -/
theorem mapOfEq_eq_of_disc {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : C(X, Y)} {x : X} {y : Y} (hp : p x = y)
    (hq : q x = y) {A : Set X} (hA : IsClosed A) {d : E → Y} (hd : IsOpenEmbedding d)
    (hpA : MapsTo p A (range d)) (hqA : MapsTo q A (range d)) (h : ∀ a ∉ A, p a = q a) :
    mapOfEq p hp = mapOfEq q hq := by
  classical
  set r := (hd.toOpenPartialHomeomorph d).symm
  have hrd : ∀ z, r (d z) = z := fun z => (hd.toOpenPartialHomeomorph d).left_inv (mem_univ z)
  have hrc : ContinuousOn r (range d) := by
    have := (hd.toOpenPartialHomeomorph d).continuousOn_symm
    rwa [hd.toOpenPartialHomeomorph_target] at this
  set G : unitInterval × X → Y := fun z =>
    d ((1 - (z.1 : ℝ)) • r (p z.2) + (z.1 : ℝ) • r (q z.2)) with hG
  have hGA : ContinuousOn G (univ ×ˢ A) :=
    hd.continuous.comp_continuousOn ((ContinuousOn.smul (by fun_prop)
      (hrc.comp (by fun_prop) fun z hz => hpA hz.2)).add (ContinuousOn.smul (by fun_prop)
        (hrc.comp (by fun_prop) fun z hz => hqA hz.2)))
  have hGp : ∀ z : unitInterval × X, z.2 ∈ A → p z.2 = q z.2 → G z = p z.2 := by
    intro z hz he
    obtain ⟨w, hw⟩ := hpA hz
    simp only [hG, ← he, ← hw, hrd, ← add_smul, sub_add_cancel, one_smul]
  have hcl : ∀ a ∈ closure Aᶜ, p a = q a := fun a ha =>
    (isClosed_eq p.continuous q.continuous).closure_subset_iff.2 h ha
  set H : unitInterval × X → Y := fun z => if z.2 ∈ A then G z else p z.2 with hH
  have hHA : EqOn H G (univ ×ˢ A) := fun z hz => if_pos hz.2
  have hHp : EqOn H (fun z => p z.2) (univ ×ˢ closure Aᶜ) := fun z hz => by
    by_cases hz' : z.2 ∈ A
    · exact (if_pos hz').trans (hGp z hz' (hcl _ hz.2))
    · exact if_neg hz'
  have hHc : Continuous H := by
    have h1 := (hGA.congr hHA).union_of_isClosed (t := univ ×ˢ closure Aᶜ)
      ((p.continuous.comp continuous_snd).continuousOn.congr hHp) (isClosed_univ.prod hA)
        (isClosed_univ.prod isClosed_closure)
    have h2 : A ∪ closure Aᶜ = univ :=
      univ_subset_iff.1 ((union_compl_self A).ge.trans (union_subset_union_right A subset_closure))
    rwa [← prod_union, h2, univ_prod_univ, continuousOn_univ] at h1
  have hd' : ∀ z ∈ range d, d (r z) = z := by
    rintro _ ⟨w, rfl⟩
    rw [hrd]
  refine mapOfEq_eq_of_homotopicRel ⟨⟨⟨⟨H, hHc⟩, fun a => ?_, fun a => ?_⟩, ?_⟩⟩ hp hq
  · by_cases ha : a ∈ A
    · simp [hH, hG, ha, hd' _ (hpA ha)]
    · simp [hH, ha]
  · by_cases ha : a ∈ A
    · simp [hH, hG, ha, hd' _ (hqA ha)]
    · simp [hH, ha, h a ha]
  · intro t z hz
    by_cases ha : z ∈ A
    · exact (if_pos ha).trans (hGp (t, z) ha (by rw [hz, hp, hq]))
    · exact if_neg ha

end FurtherProofs.FloerNaturality
