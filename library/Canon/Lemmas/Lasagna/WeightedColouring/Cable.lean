/-
Braids and dotted annuli in the lasagna algebras of weighted colourings.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringAnnuli
import Canon.Lemmas.Lasagna.CabledHomology.AnnulusEuler
import Canon.Lemmas.Lasagna.WeightedColouring.Theory

/-!
# Cobordisms of cables on weighted colourings

A colouring of a cable is a colour for each of its parallels.  In the lasagna algebra of weighted
colourings the cobordism of a braid permutes the colours.  A dotted annulus gives its two new
parallels one colour, with the inverse of the weight of this colour and the value of the label of
its ball as factors.

## Main results

* `Lasagna.eulerCharacteristic_of_sheets`: clopen sets of sheets have Euler characteristic `0`.
* `Lasagna.ColourWeights.weightedSum_braid`, `Lasagna.ColourWeights.weightedSum_dottedAnnulus`.
-/

open scoped Manifold ContDiff Topology
open Metric Set AlgebraicTopology StatementNotions
open FloerLinks.ColouringTheory

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **A clopen set of points of sheets** has Euler characteristic `0`, as it is a union of some of
them. -/
theorem eulerCharacteristic_of_sheets {γ : Strand k → ℝ → ℂ} (hc : ∀ a, Continuous (γ a))
    (hγ : NeverMeet γ) {X : Set E4} (hX : ∀ a, sheet T γ a ⊆ X) {Z : Set X} (hZ : IsClopen Z)
    (hcov : ∀ x ∈ Z, ∃ a, (x : E4) ∈ sheet T γ a) : eulerCharacteristic Z = 0 := by
  let A := {a : Strand k // ∃ x ∈ Z, (x : E4) ∈ sheet T γ a}
  have hA : ∀ a : A, ∀ x : X, (x : E4) ∈ sheet T γ a.1 → x ∈ Z := by
    rintro ⟨a, y, hy, t', ρ', hρ', hy'⟩ x ⟨t, ρ, hρ, hx⟩
    have hpre : IsPreconnected (range fun q : ℝ × Icc (1 / 2 : ℝ) 1 =>
        (⟨(q.2 : ℝ) • (T a.1 (q.1, γ a q.2) : E4), hX a ⟨q.1, q.2, q.2.2, rfl⟩⟩ : X)) := by
      have : PreconnectedSpace (Icc (1 / 2 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
      have h2 : Continuous fun q : ℝ × Icc (1 / 2 : ℝ) 1 => (q.2 : ℝ) :=
        continuous_subtype_val.comp continuous_snd
      exact isPreconnected_range ((h2.smul (continuous_subtype_val.comp
        ((T.contMDiff a.1).continuous.comp (continuous_fst.prodMk ((hc a).comp h2))))).subtype_mk _)
    exact hpre.subset_isClopen hZ ⟨y, ⟨(t', ⟨ρ', hρ'⟩), Subtype.ext hy'.symm⟩, hy⟩
      ⟨(t, ⟨ρ, hρ⟩), Subtype.ext hx.symm⟩
  have e : Subtype.val '' Z = tubeSheets T (fun a : A => a.1.1) (fun _ r => r) (fun a => γ a.1)
      (1 / 2) 1 := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, t, ρ, hρ, h⟩ := hcov x hx
      exact ⟨⟨a, x, hx, t, ρ, hρ, h⟩, t, ρ, hρ, h⟩
    · rintro ⟨a, t, ρ, hρ, h⟩
      exact ⟨⟨x, hX a.1 ⟨t, ρ, hρ, h⟩⟩, hA a _ ⟨t, ρ, hρ, h⟩, rfl⟩
  have h : eulerCharacteristic (tubeSheets T (fun a : A => a.1.1) (fun _ r => r) (fun a => γ a.1)
      (1 / 2) 1) = 0 := by
    refine (tubeSheets_euler T (fun a : A => a.1.1) (fun _ r => r) (fun a => γ a.1)
      (by norm_num) (fun _ => continuous_id) (fun a => hc a.1)
      (fun _ r hr => lt_of_lt_of_le (by norm_num) hr.1) ?_).2.2
    intro a a' r hr r' _ he hi hw
    subst he
    exact ⟨Subtype.ext (hγ a.1 a'.1 r hr hi hw), rfl⟩
  exact (eulerCharacteristic_eq_of_homeomorph
    ((Topology.IsEmbedding.subtypeVal.homeomorphImage Z).trans (Homeomorph.setCongr e))).trans h

namespace ColourWeights

variable {C R : Type} [Fintype C] [CommRing R] {N : ℕ} (w : ColourWeights C R N)

/-- **Braids permute colours.** -/
theorem weightedSum_braid {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b)
    (u : LocallyConstant (cable T k).carrier C → R) (c : LocallyConstant (cable T k).carrier C) :
    w.weightedSum E (fun _ => u) c = u (relabel T b.perm c) := by
  refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_) (stateSum_braid hE u c)
  obtain ⟨hs, -, -, hmeet⟩ := b.isBraidPath
  rw [w.total_eq_one fun c => eulerCharacteristic_of_sheets (T := T) (fun a => (hs a).continuous)
    hmeet (fun a x hx => hE.2.1.symm.subset ⟨a, hx⟩) (f.isLocallyConstant.isClopen_fiber c)
    fun x _ => hE.2.1.subset x.2, Units.val_one, one_mul]

variable {i : Fin m} {E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
  (cable T (addPair k i))}

/-- **The weight of a colouring of a dotted annulus** is the inverse of that of the colour of the
annulus, which is the colour of the link of the ball. -/
theorem total_dottedAnnulus (hE : E.IsDottedAnnulus T i) (f : LocallyConstant E.surface.carrier C)
    (p : roundUnknot.carrier) : w.total f = (w.weight (inp E none f p))⁻¹ := by
  obtain ⟨hAc, hA, hdisj⟩ := bornAnnulus_spec T k i
  have hχ := hE.eulerCharacteristic_eq
  obtain ⟨-, hmeet, hflat, hcar, -⟩ := hE
  have hS : (E.ball none).toFun '' closedBall 0 1 ∩
      (strandCylinders T (fun (a : Strand k) _ => a.point) ∪ bornAnnulus T k i) ⊆
        bornAnnulus T k i := hmeet.subset.trans hflat
  have hsheet : ∀ a : Strand k, sheet T (fun (a : Strand k) _ => a.point) a ⊆ E.surface.carrier :=
    fun a x hx => hcar.superset ⟨.inl ⟨a, hx⟩, fun hb => Set.disjoint_left.1 (hdisj a) hx
      (hS ⟨image_mono ball_subset_closedBall hb, .inl ⟨a, hx⟩⟩)⟩
  have hp : (E.ball none).sphereMap p ∈ bornAnnulus T k i := by
    have h := (E.inter_image' none).superset ⟨p, p.2, rfl⟩
    exact hS ⟨h.2, (hcar.subset h.1).1⟩
  have hconn : IsPreconnected (Subtype.val ⁻¹' bornAnnulus T k i : Set E.surface.carrier) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_comm]
    exact isPreconnected_inter_carrier E none isPreconnected_roundUnknot.1
      isPreconnected_roundUnknot.2 hA hAc subset_union_right hS hcar
  have hne : ∀ c, c ≠ inp E none f p → eulerCharacteristic (f ⁻¹' {c}) = 0 := fun c hc =>
    eulerCharacteristic_of_sheets (T := T) (γ := fun (a : Strand k) _ => a.point)
      (fun _ => continuous_const) (fun a b _ _ hi he => Strand.point_injective hi he) hsheet
      (f.isLocallyConstant.isClopen_fiber c) fun x hx => by
        refine (hcar.subset x.2).1.resolve_right fun hx' => hc ?_
        exact hx.symm.trans (f.isLocallyConstant.apply_eq_of_isPreconnected hconn hx' hp)
  have hone : eulerCharacteristic (f ⁻¹' {inp E none f p}) = -1 := by
    rw [← hχ, ← sum_eulerCharacteristic E.surface f]
    exact (Finset.sum_eq_single _ (fun c _ hc => hne c hc)
      fun h => absurd (Finset.mem_univ _) h).symm
  refine (Finset.prod_eq_single (inp E none f p) (fun c _ hc => by rw [hne c hc, zpow_zero])
    fun h => absurd (Finset.mem_univ _) h).trans ?_
  rw [hone, zpow_neg_one]

/-- **A dotted annulus on colourings**: the two new parallels have one colour, and the inverse of
its weight and its value at the label of the ball are factors. -/
theorem weightedSum_dottedAnnulus [DecidableEq C] (hE : E.IsDottedAnnulus T i)
    (u : ∀ b : Option Unit, LocallyConstant
      (b.elim roundUnknot fun _ => cable T k : SphereLink).carrier C → R)
    (c : LocallyConstant (cable T (addPair k i)).carrier C) :
    w.weightedSum E u c =
      if colours T c (Strand.born k i true) = colours T c (Strand.born k i false) then
        ((w.weight (colours T c (Strand.born k i true)))⁻¹ : Rˣ) *
          u none (LocallyConstant.const _ (colours T c (Strand.born k i true))) *
          u (some ()) ((colours T).symm fun a => colours T c (Strand.old i a)) else 0 := by
  obtain ⟨p, hp⟩ := isPreconnected_roundUnknot.2
  let u' : ∀ b : Option Unit, LocallyConstant
      (b.elim roundUnknot fun _ => cable T k : SphereLink).carrier C → R := fun b => match b with
    | none => fun κ => ((w.weight (κ ⟨p, hp⟩))⁻¹ : Rˣ) * u none κ
    | some () => u (some ())
  refine Eq.trans (Finset.sum_congr rfl fun f _ => ?_) (stateSum_dottedAnnulus hE u' c)
  rw [w.total_dottedAnnulus hE f ⟨p, hp⟩, Fintype.prod_option, Fintype.prod_option, ← mul_assoc]
  rfl

end ColourWeights

end Lasagna

end
