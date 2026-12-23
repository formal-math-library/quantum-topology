/-
Marked bifold connections over some charts of an atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Markings
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.Sections

/-!
# Marked connections and the charts of an atlas

A marked connection restricts to some charts which cover.  Two marked connections are isomorphic
exactly if their restrictions are, and every marked connection over the given charts is isomorphic
to a restriction if the other charts have convex domains.  So over charts with convex domains the
isomorphism classes of marked connections do not depend on the charts.

## Main definitions

* `InstantonWeb.MarkedConnection.part`: the restriction of a marked connection.

## Main results

* `InstantonWeb.MarkedConnection.exists_isIso_part_iff`: isomorphisms of restrictions.
* `InstantonWeb.MarkedConnection.exists_part_isIso`: all marked connections are restrictions.
-/

open scoped Manifold ContDiff
open Set GaugeAnalysis
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {ι : Type} {κ : ι → A.Index}
  (hκ : A.Covers κ)

/-- A connection restricts to some charts. -/
theorem BifoldBundle.IsConnection.part {Q : BifoldBundle A} {B : FrameOneForm A}
    (hB : Q.IsConnection B) : (Q.part hκ).IsConnection (B ∘ κ) :=
  ⟨fun j => hB.1 (κ j), fun j => hB.2.1 (κ j), fun j => hB.2.2.1 (κ j),
    fun j k => hB.2.2.2 (κ j) (κ k)⟩

variable (hi : κ.Injective)

/-- The restriction of a lift to some charts, which is determined up to isomorphism. -/
def SpinLift.part {Q : BifoldBundle A} {R : Set M} (L : SpinLift Q R) : SpinLift (Q.part hκ) R :=
  (L.exists_isCompatible_ofPart hi).choose

theorem SpinLift.isCompatible_part {Q : BifoldBundle A} {R : Set M} (L : SpinLift Q R) :
    L.IsCompatible ((L.part hκ hi).ofPart hi) R fun _ _ => 1 :=
  (L.exists_isCompatible_ofPart hi).choose_spec

theorem SpinLift.part_isCompatible {Q : BifoldBundle A} {R : Set M} (L : SpinLift Q R) :
    ((L.part hκ hi).ofPart hi).IsCompatible L R fun _ _ => 1 := by
  simpa using BifoldConnection.isCompatible_symm (BifoldConnection.isBundleIso_refl Q)
    (L.isCompatible_part hκ hi)

namespace MarkedConnection

/-- **The restriction of a marked connection** to some charts. -/
def part (c : MarkedConnection A U w) : MarkedConnection (A.part hκ) U w where
  bundle := c.bundle.part hκ
  form := c.form ∘ κ
  isConnection := c.isConnection.part hκ
  spin := c.spin.part hκ hi
  isMarking := (SpinLift.isMarking_ofPart_iff hi).1
    (BifoldConnection.isMarking_of_isCompatible rfl (c.spin.isCompatible_part hκ hi) c.isMarking)

variable {c c' : MarkedConnection A U w} {τ : FrameZeroForm A}

/-- An isomorphism of bundles is one of marked connections if it is one over some charts. -/
theorem isIso_part_iff (hτ : c.bundle.IsBundleIso c'.bundle τ) :
    (c.part hκ hi).IsIso (c'.part hκ hi) (τ ∘ κ) ↔ c.IsIso c' τ := by
  have h1 := BifoldConnection.isBundleIso_refl c'.bundle
  constructor
  · rintro ⟨-, hc, hs⟩
    refine ⟨hτ, ?_, ?_⟩
    · have h2 := (Marking.isConnection_carriedForm hτ c.isConnection).eq_of_part hκ c'.isConnection
        (funext fun j => funext fun x => funext fun μ => ?_)
      · exact h2 ▸ Marking.carries_carriedForm hτ
      · by_cases hx : x ∈ A.domain (κ j)
        · refine (if_pos hx).trans ?_
          refine (congrArg (· * star (τ (κ j) x)) (hc j x hx μ).symm).trans ?_
          exact (mul_assoc _ _ _).trans
            ((congrArg _ (mul_star_of_isRotation (hτ.2.1 _ x hx))).trans (mul_one _))
        · exact (if_neg hx).trans (congrFun (c'.isConnection.2.1 _ x hx) μ).symm
    · have h2 := BifoldConnection.isCompatible_trans h1 subset_rfl
        (BifoldConnection.isCompatible_trans hτ subset_rfl (c.spin.isCompatible_part hκ hi)
          ((SpinLift.isCompatible_ofPart_iff hi).2 hs)) (c'.spin.part_isCompatible hκ hi)
      simpa only [one_mul, mul_one] using h2
  · rintro ⟨-, hc, hs⟩
    refine ⟨⟨fun j => hτ.1 (κ j), fun j => hτ.2.1 (κ j), fun j k => hτ.2.2 (κ j) (κ k)⟩,
      fun j => hc (κ j), (SpinLift.isCompatible_ofPart_iff hi).1 ?_⟩
    have h2 := BifoldConnection.isCompatible_trans h1 subset_rfl
      (BifoldConnection.isCompatible_trans hτ subset_rfl (c.spin.part_isCompatible hκ hi) hs)
      (c'.spin.isCompatible_part hκ hi)
    simp only [one_mul, mul_one] at h2
    exact h2

/-- **Marked connections are isomorphic exactly if their restrictions are.** -/
theorem exists_isIso_part_iff :
    (∃ σ, (c.part hκ hi).IsIso (c'.part hκ hi) σ) ↔ ∃ τ, c.IsIso c' τ := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨τ, hτ, rfl⟩ := exists_isBundleIso_part hi hσ.1
    exact ⟨τ, (isIso_part_iff hκ hi hτ).1 hσ⟩
  · rintro ⟨τ, hτ⟩
    exact ⟨_, (isIso_part_iff hκ hi hτ.1).2 hτ⟩

/-- **Every marked connection over some charts is a restriction**, up to isomorphism, if the other
charts have convex domains. -/
theorem exists_part_isIso (hA : ∀ i ∉ range κ, Convex ℝ (A.domain i))
    (d : MarkedConnection (A.part hκ) U w) :
    ∃ c : MarkedConnection A U w, (c.part hκ hi).IsIso d fun _ _ => 1 := by
  obtain ⟨P, B, hB, L, hL⟩ := d
  obtain ⟨Q, rfl⟩ := exists_part_eq hκ hi hA P
  obtain ⟨B, hB', rfl⟩ := exists_isConnection_part hB
  refine ⟨⟨Q, B, hB', L.ofPart hi, (SpinLift.isMarking_ofPart_iff hi).2 hL⟩,
    BifoldConnection.isBundleIso_refl _, BifoldConnection.carries_refl _,
    (SpinLift.isCompatible_ofPart_iff hi (τ := fun _ _ => 1)).1
      ((L.ofPart hi).part_isCompatible hκ hi)⟩

end MarkedConnection

end InstantonWeb
