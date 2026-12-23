/-
A spanning surface of a knot sum splits into spanning surfaces of the summands.
-/
import Canon.Knot.ConnectedSum
import Canon.Lemmas.Knot.GluedUnknots
import Canon.Lemmas.Knot.SpanFlatten
import Canon.Lemmas.Knot.SpanSum.Cut
import Canon.Lemmas.Knot.SpanningStep
import Canon.Lemmas.Knot.SumPositionWindow
import Canon.Lemmas.Topology.BruschlinskyUnion

/-!
# Splitting a spanning surface of a knot sum

Three knots of `ℝ³` in sum position agree, in a slab `|x| < η` around the dividing plane, with
the unit circle of the plane `z = 0`.  A spanning surface `F` of the sum is first put in normal
form with respect to a plane `x = c` of the slab.  The level is chosen regular; as long as the
cut of the surface by the plane is not connected, a compression removes one of its closed curves
without raising the rank of the group of classes of maps to the circle; once the cut is a single
arc, the surface is made flat near the plane.  The flat surface is then cut along the plane, and
each half, closed by the half disc on the other side, spans a summand.  The ranks of the two
pieces add up to the rank of the flat surface.

## Main statements

* `Knot.isConnected_carrier_of_knot`: the image of a knot is connected.
* `Knot.IsSpanning.exists_flat`: the flat normal form.
* `Knot.IsSumPosition.exists_isSpanning_split`: the splitting.
-/

open scoped Manifold ContDiff
open Set Module Bruschlinsky

namespace Knot

/-- The image of a knot is connected. -/
theorem isConnected_carrier_of_knot
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    IsConnected K.carrier := by
  rw [carrier_eq_range_of_knot]
  exact isConnected_range (K.contMDiff 0).continuous

/-- **Flat normal form of a spanning surface.**  Let `F` be a spanning surface, with finitely
generated group of classes of maps to the circle, of a connected curve `C` that is the unit
circle of the plane `z = 0` in the slab `|x| < η`.  Then for some level `c` in any given interval
of the slab there is a spanning surface of `C`, of rank at most that of `F`, that is the flat
unit disc in a slab around the plane `x = c`. -/
theorem IsSpanning.exists_flat {C F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsSpanning C F)
    (hCc : IsConnected C) {η a b : ℝ} (hη : η < 1)
    (hC : C ∩ {p | |p 0| < η} = planeCircle ∩ {p | |p 0| < η})
    (ha : -η < a) (hab : a < b) (hb : b < η) [Module.Finite ℤ (H1 F)] :
    ∃ c ∈ Ioo a b, ∃ F' : Set (EuclideanSpace ℝ (Fin 3)), IsSpanning C F' ∧
      Module.Finite ℤ (H1 F') ∧ finrank ℤ (H1 F') ≤ finrank ℤ (H1 F) ∧
      ∃ δ > 0, F' ∩ {p | |p 0 - c| < δ} = planeDisc ∩ {p | |p 0 - c| < δ} := by
  obtain ⟨c, hc, hreg₀⟩ := hF.exists_isRegularLevel isOpen_Ioo (nonempty_Ioo.2 hab)
  have hcη : |c| < η := abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  -- compress until the level is connected: induction on the number of its components
  have key : ∀ n : ℕ, ∀ G : Set (EuclideanSpace ℝ (Fin 3)), IsSpanning C G →
      IsRegularLevel C G c → Module.Finite ℤ (H1 G) →
      Nat.card (ConnectedComponents ↥(G ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c})) = n →
      ∃ G' : Set (EuclideanSpace ℝ (Fin 3)), IsSpanning C G' ∧ IsRegularLevel C G' c ∧
        Module.Finite ℤ (H1 G') ∧ finrank ℤ (H1 G') ≤ finrank ℤ (H1 G) ∧
        IsConnected (G' ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c}) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro G hG hreg hfin hn
      by_cases hconn : IsConnected (G ∩ {p : EuclideanSpace ℝ (Fin 3) | p 0 = c})
      · exact ⟨G, hG, hreg, hfin, le_rfl, hconn⟩
      · obtain ⟨G₁, hG₁, hreg₁, hfin₁, hle₁, hlt⟩ :=
          hG.exists_surgery hCc hη hC hcη hreg hconn
        obtain ⟨G₂, hG₂, hreg₂, hfin₂, hle₂, hconn₂⟩ := ih _ (hn ▸ hlt) G₁ hG₁ hreg₁ hfin₁ rfl
        exact ⟨G₂, hG₂, hreg₂, hfin₂, hle₂.trans hle₁, hconn₂⟩
  obtain ⟨F₁, hF₁, hreg₁, hfin₁, hle₁, hconn₁⟩ := key _ F hF hreg₀ inferInstance rfl
  -- flatten the connected level
  obtain ⟨F₂, hF₂, ⟨e₂⟩, δ, hδ, hflat⟩ := hF₁.exists_flat_of_isConnected hη hC hcη hreg₁ hconn₁
  refine ⟨c, hc, F₂, hF₂, Module.Finite.equiv (pullbackEquiv e₂), ?_, δ, hδ, hflat⟩
  rw [← (pullbackEquiv e₂).finrank_eq]
  exact hle₁

/-- **A spanning surface of a knot sum splits.**  Let three knots of `ℝ³` be in sum position and
let `F` be a spanning surface of the sum whose group of classes of maps to the circle is
finitely generated.  Then the two summands have spanning surfaces whose groups are finitely
generated and whose ranks add up to at most the rank of `F`. -/
theorem IsSumPosition.exists_isSpanning_split
    {k₁ k₂ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hF : IsSpanning k.carrier F) [Module.Finite ℤ (H1 F)] :
    ∃ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3)), IsSpanning k₁.carrier F₁ ∧
      IsSpanning k₂.carrier F₂ ∧ Module.Finite ℤ (H1 F₁) ∧ Module.Finite ℤ (H1 F₂) ∧
      finrank ℤ (H1 F₁) + finrank ℤ (H1 F₂) ≤ finrank ℤ (H1 F) := by
  obtain ⟨η, hη0, hη1, h₁, h₂, hcut⟩ := exists_slab_of_isSumPosition h
  -- in the slab the sum is the unit circle
  have hslab : k.carrier ∩ {p | |p 0| < η} = planeCircle ∩ {p | |p 0| < η} := by
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hpk, hp⟩
      have h3 : p ∈ k₁.carrier ∩ {q | q 0 ≤ p 0} := by
        rw [← (hcut (p 0) hp).1]
        exact ⟨hpk, le_refl (p 0)⟩
      have h4 : p ∈ planeCircle ∩ {q | -η < q 0} := by
        rw [← h₁]
        exact ⟨h3.1, (abs_lt.1 hp).1⟩
      exact ⟨h4.1, hp⟩
    · rintro ⟨hpc, hp⟩
      have h4 : p ∈ k₁.carrier ∩ {q | -η < q 0} := by
        rw [h₁]
        exact ⟨hpc, (abs_lt.1 hp).1⟩
      have h3 : p ∈ k.carrier ∩ {q | q 0 ≤ p 0} := by
        rw [(hcut (p 0) hp).1]
        exact ⟨h4.1, le_refl (p 0)⟩
      exact ⟨h3.1, hp⟩
  obtain ⟨c, hc, F', hF', hfin', hle, δ, hδ, hflat⟩ :=
    hF.exists_flat (isConnected_carrier_of_knot k) hη1 hslab (a := -(η / 2)) (b := η / 2)
      (by linarith) (by linarith) (by linarith)
  have hcη : |c| < η := abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩
  set δ' : ℝ := min δ (η - |c|) with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ (by linarith)
  have hm : δ' ≤ η - |c| := min_le_right _ _
  have hc1 := neg_abs_le c
  have hc2 := le_abs_self c
  have hflat' : F' ∩ {p | |p 0 - c| < δ'} = planeDisc ∩ {p | |p 0 - c| < δ'} :=
    inter_setOf_eq_of_imp hflat fun _ hp => lt_of_lt_of_le hp (min_le_left _ _)
  -- cut along the plane `x = c`
  obtain ⟨hs₁, hs₂, ⟨e⟩⟩ := hF'.cut (C₁ := k₁.carrier) (C₂ := k₂.carrier) (by linarith) hδ'pos
    (inter_setOf_eq_of_imp h₁ fun p (hp : c - δ' < p 0) => by linarith)
    (inter_setOf_eq_of_imp h₂ fun p (hp : p 0 < c + δ') => by linarith)
    (hcut c hcη).1 (hcut c hcη).2 hflat'
  set A₁ : Set (EuclideanSpace ℝ (Fin 3)) := F' ∩ {p | p 0 ≤ c} ∪ planeDisc ∩ {p | c ≤ p 0}
  set A₂ : Set (EuclideanSpace ℝ (Fin 3)) := F' ∩ {p | c ≤ p 0} ∪ planeDisc ∩ {p | p 0 ≤ c}
  have hfinP : Module.Finite ℤ (H1 A₁ × H1 A₂) := Module.Finite.equiv e
  have hfin1 : Module.Finite ℤ (H1 A₁) :=
    Module.Finite.of_surjective (LinearMap.fst ℤ (H1 A₁) (H1 A₂)) LinearMap.fst_surjective
  have hfin2 : Module.Finite ℤ (H1 A₂) :=
    Module.Finite.of_surjective (LinearMap.snd ℤ (H1 A₁) (H1 A₂)) LinearMap.snd_surjective
  refine ⟨A₁, A₂, hs₁, hs₂, hfin1, hfin2, ?_⟩
  have hr : finrank ℤ (H1 F') = finrank ℤ (H1 A₁) + finrank ℤ (H1 A₂) := by
    rw [e.finrank_eq]
    exact Bruschlinsky.finrank_prod_eq_add _ _
  omega

end Knot
