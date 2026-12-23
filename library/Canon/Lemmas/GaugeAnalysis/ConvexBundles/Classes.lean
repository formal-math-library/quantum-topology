/-
Isomorphism classes of marked bifold connections do not depend on the atlas.
-/
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.JointAtlas
import Canon.Lemmas.GaugeAnalysis.ConvexBundles.MarkedConnections

/-!
# Classes of marked connections

For two atlases of one bifold whose charts have convex domains the isomorphism classes of marked
connections correspond: each class over one atlas is that of the restriction of a marked connection
over all charts of both.

## Main definitions

* `InstantonWeb.MarkedClass`: the isomorphism classes of marked connections over an atlas.

## Main results

* `InstantonWeb.MarkedClass.bijective_part`: restriction to some charts.
* `InstantonWeb.MarkedClass.exists_equiv`: two atlases of one bifold.
-/

open Set

noncomputable section

namespace InstantonWeb

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- The marked connections over an atlas up to isomorphism. -/
def MarkedClass (A : BifoldAtlas n I M S) (U w : Set M) : Type _ :=
  Quot fun c c' : MarkedConnection A U w => ∃ τ, c.IsIso c' τ

namespace MarkedClass

variable {A B : BifoldAtlas n I M S} {ι : Type} {κ : ι → A.Index} (hκ : A.Covers κ)
  (hi : κ.Injective) (U w : Set M)

/-- The restriction of a class to some charts. -/
def part : MarkedClass A U w → MarkedClass (A.part hκ) U w :=
  Quot.map (MarkedConnection.part hκ hi) fun _ _ =>
    (MarkedConnection.exists_isIso_part_iff hκ hi).2

/-- **Restriction is one to one and onto** on classes if the other charts have convex domains. -/
theorem bijective_part (hA : ∀ i ∉ range κ, Convex ℝ (A.domain i)) :
    Function.Bijective (part hκ hi U w) := by
  have heq : Equivalence fun c c' : MarkedConnection (A.part hκ) U w => ∃ τ, c.IsIso c' τ :=
    ⟨fun c => ⟨_, GaugeAnalysis.BifoldConnection.isIso_refl c⟩,
      fun ⟨_, h⟩ => ⟨_, GaugeAnalysis.BifoldConnection.isIso_symm h⟩,
      fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, GaugeAnalysis.BifoldConnection.isIso_trans h h'⟩⟩
  refine ⟨fun a b => ?_, fun d => ?_⟩
  · induction a using Quot.ind with | mk c =>
    induction b using Quot.ind with | mk c' =>
    intro h
    exact Quot.sound ((MarkedConnection.exists_isIso_part_iff hκ hi).1
      (heq.eqvGen_iff.1 (Quot.eqvGen_exact h)))
  · induction d using Quot.ind with | mk d =>
    obtain ⟨c, hc⟩ := MarkedConnection.exists_part_isIso hκ hi hA d
    exact ⟨Quot.mk _ c, Quot.sound ⟨_, hc⟩⟩

/-- **The classes of marked connections do not depend on the atlas**: over two atlases of one bifold
whose charts have convex domains they correspond, the classes of the two restrictions of a marked
connection over all charts to each other. -/
theorem exists_equiv (h : A.IsJoined B) (h' : B.IsJoined A) (hA : ∀ i, Convex ℝ (A.domain i))
    (hB : ∀ j, Convex ℝ (B.domain j)) :
    ∃ e : MarkedClass A U w ≃ MarkedClass B U w, ∀ c : MarkedClass (A.joint B h h') U w,
      e (part (A := A.joint B h h') (κ := Sum.inl) A.exists_chart Sum.inl_injective U w c) =
        part (A := A.joint B h h') (κ := Sum.inr) B.exists_chart Sum.inr_injective U w c := by
  have hC : ∀ i, Convex ℝ ((A.joint B h h').domain i) := Sum.rec hA hB
  let a := Equiv.ofBijective _ (bijective_part (A := A.joint B h h') (κ := Sum.inl)
    A.exists_chart Sum.inl_injective U w fun i _ => hC i)
  let b := Equiv.ofBijective _ (bijective_part (A := A.joint B h h') (κ := Sum.inr)
    B.exists_chart Sum.inr_injective U w fun i _ => hC i)
  exact ⟨a.symm.trans b, fun c => congrArg b (a.symm_apply_apply c)⟩

end MarkedClass

end InstantonWeb
