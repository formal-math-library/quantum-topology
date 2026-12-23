/-
Lemmas only: the groups of all bidegrees as copies of those of a doubly pointed diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Levels.Proofs.LevelGroups
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.SamePathBidegrees

/-!
# The groups of all bidegrees along the diagrams of a knot

Let `M` give a group for every pair of a degree and a level.  A marked diagram whose circles span
has the groups of `M` with `n` copies when its groups are those of `M` tensored with `n` copies of
the group with one generator in each of the bidegrees `(0, 0)` and `(1, 1)`: one copy of
`M (b - (#s, #s))` for each set `s` of the copies.  Diagrams with the same groups share this, and a
doubly pointed diagram has its own groups with no copies.

## Main definitions

* `FurtherNotions.SignedKnotFloer.HasBidegreeGroups`: the property.

## Main results

* `FurtherNotions.SignedKnotFloer.hasBidegreeGroups_iff`: diagrams with the same groups.
* `FurtherNotions.SignedKnotFloer.exists_hasBidegreeGroups_zero`: the groups of a doubly pointed
  diagram.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.BP FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SignedKnotFloer

variable (M : ℤ × ℤ → Type) [∀ b, AddCommGroup (M b)]

/-- The circles span, and for all data and a generic path some system and bigrading give the groups
of `M` with `n` copies. -/
def HasBidegreeGroups (P : MarkedDiagram) (n : ℕ) : Prop :=
  P.1.IsSpanned ∧ ∀ A : AnalyticData P.1, A.HoldsForGenericPath fun J =>
    ∃ (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.1.lower))
        (torus (range ∘ P.1.upper))) (N : P.1.Generator → ℤ × ℤ),
      IsBigrading P.1 P.2 N ∧ ∀ b, Nonempty (bidegreeGroup P.1 P.2 o J N b ≃+
        copiedGroup (fun k => M (b + (k, k))) n 0)

/-- With no copies the group of a bidegree is that of `M`. -/
theorem nonempty_copiedGroup_diagonal_zero (b : ℤ × ℤ) :
    Nonempty (copiedGroup (fun k => M (b + (k, k))) 0 0 ≃+ M b) := by
  have h := nonempty_copiedGroup_zero (fun k => M (b + (k, k))) 0
  beta_reduce at h
  rwa [show b + ((0 : ℤ), (0 : ℤ)) = b from add_zero b] at h

variable {M}

/-- **Diagrams with the same groups** have the groups of `M` with as many copies. -/
theorem hasBidegreeGroups_iff {P Q : MarkedDiagram} (h : HasSameBidegreeGroups P Q)
    (h' : HasSameBidegreeGroups Q P) {n : ℕ} :
    HasBidegreeGroups M P n ↔ HasBidegreeGroups M Q n := by
  have key : ∀ {P Q : MarkedDiagram}, HasSameBidegreeGroups P Q → P.1.IsSpanned →
      HasBidegreeGroups M Q n → HasBidegreeGroups M P n := fun {P Q} h hP hQ => by
    refine ⟨hP, fun A => ?_⟩
    obtain ⟨A'⟩ := Diag.nonempty_analyticData Q.1
    obtain ⟨Good, Good', hG, hG', hiso⟩ := (h hP).2 A A'
    obtain ⟨J', hJ', o', N', hN', hgroup'⟩ :=
      Grid.exists_and_of_holdsForGenericPath A'.toNearlySymmetricData hG' (hQ.2 A')
    obtain ⟨t, ht, hd, hGood⟩ := hG
    refine ⟨t, ht, hd, fun J hJ => ?_⟩
    obtain ⟨o, N, hN, hgroup⟩ := hiso J.1 J' (hGood J hJ) hJ' o' N' hN'
    refine ⟨o, N, hN, fun b => ?_⟩
    obtain ⟨e⟩ := hgroup b
    obtain ⟨e'⟩ := hgroup' b
    exact ⟨e.trans e'⟩
  exact ⟨fun hP => key h' (h hP.1).1 hP, fun hQ => key h (h' hQ.1).1 hQ⟩

/-- **A doubly pointed diagram has its own groups** with no copies: its groups for any one generic
path serve all data and generic paths. -/
theorem exists_hasBidegreeGroups_zero {P : MarkedDiagram} (hR : IsRigid P.1 P.2)
    (hspan : P.1.IsSpanned) (A₀ : AnalyticData P.1) :
    A₀.HoldsForGenericPath fun J₀ =>
      ∀ (o₀ : CoherentOrientation {J | A₀.IsPath J} (torus (range ∘ P.1.lower))
          (torus (range ∘ P.1.upper))) (N₀ : P.1.Generator → ℤ × ℤ), IsBigrading P.1 P.2 N₀ →
        HasBidegreeGroups (fun b => bidegreeGroup P.1 P.2 o₀ J₀ N₀ b) P 0 := by
  have hself := carriesBidegrees_self P hR
  obtain ⟨Good₁, Good₀, hG₁, hG₀, hiso₀⟩ := hself A₀ A₀
  obtain ⟨t₀, ht₀, hd₀, hGood₀⟩ := hG₀
  refine ⟨t₀, ht₀, hd₀, fun J₀ hJ₀ o₀ N₀ hN₀ => ⟨hspan, fun A => ?_⟩⟩
  obtain ⟨Good, Good', hG, hG', hiso⟩ := hself A A₀
  obtain ⟨J₁, hJ₁, hJ₁'⟩ :=
    Grid.exists_and_of_holdsForGenericPath A₀.toNearlySymmetricData hG₁ hG'
  obtain ⟨o₁, N₁, hN₁, hgroup₁⟩ := hiso₀ J₁ J₀.1 hJ₁ (hGood₀ J₀ hJ₀) o₀ N₀ hN₀
  obtain ⟨t, ht, hd, hGood⟩ := hG
  refine ⟨t, ht, hd, fun J hJ => ?_⟩
  obtain ⟨o, N, hN, hgroup⟩ := hiso J.1 J₁ (hGood J hJ) hJ₁' o₁ N₁ hN₁
  refine ⟨o, N, hN, fun b => ?_⟩
  obtain ⟨e⟩ := hgroup b
  obtain ⟨e₁⟩ := hgroup₁ b
  obtain ⟨e₀⟩ := nonempty_copiedGroup_diagonal_zero (bidegreeGroup P.1 P.2 o₀ J₀.1 N₀) b
  exact ⟨e.trans (e₁.trans e₀.symm)⟩

end FurtherNotions.SignedKnotFloer

end
