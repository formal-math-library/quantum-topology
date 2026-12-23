import Canon.Lemmas.HigherFusion.Ribbon.Bun.Equivalence
import Canon.Lemmas.HigherFusion.Ribbon.Bun.FramedCopies
import Canon.Lemmas.HigherFusion.Ribbon.Bun.TotalLifts

/-!
# The simplicial space of resolved bundles with lifts is that of solidly framed bundles

Over every simplex of parameters the total spaces of the resolved bundles with lifts of their
tangent functors give an equivalence of groupoids.  So the simplicial space of these bundles is
equivalent to that of the constructible bundles with a solid framing.

## Main results

* `HigherFusion.isWeakEquivalence_liftedToBun`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CobordismProgram.Bisimplicial HigherCat SatakeTheory.AnimatedEquivalence

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex)
open SmoothSpace

variable {l n q : ℕ}

namespace WalledBundle.LiftedChain

/-- **The isomorphisms of total spaces that preserve solid framings are those of the resolved
bundles that preserve the lifts.** -/
theorem existsUnique_total_eq (B : Fin (q + 1) → WalledBundle (simplex l) n)
    (h : ∀ a, (B a).HasConstructibleLinks) (c : FramedChain (simplex l) q n)
    (hc : ∀ a, c.chain.bundle a = (B a).smoothSpace) :
    ∃! d : {d : LiftedChain (simplex l) q n // d.chain.bundle = B}, d.1.total = c := by
  obtain ⟨c, φ, hφ, hiso⟩ := c
  obtain ⟨⟨d, rfl⟩, rfl, hu⟩ := Chain.existsUnique_total_eq B h c hc
  choose ψ hψ _ using fun a => existsUnique_velocity_eq (h a) (hφ a)
  refine ⟨⟨⟨d, ⟨ψ, fun a b => velocity_injective (funext₂ fun s γ => ?_)⟩, h⟩, rfl⟩, ?_, ?_⟩
  · by_cases hγ : (d.bundle a).smoothSpace.IsCurve s γ
    · rw [d.velocity_comap_isoFrames a b _ hγ, hψ, hψ]
      exact hiso a b s γ hγ
    · rw [velocity_of_not_isCurve _ hγ, velocity_of_not_isCurve _ hγ]
  · exact FramedChain.ext rfl (funext hψ)
  · rintro ⟨⟨e, ⟨χ, hχ⟩, he⟩, hb⟩ H
    obtain ⟨⟩ := hu ⟨e, hb⟩ (congrArg FramedChain.chain H)
    obtain rfl : χ = ψ := funext fun a =>
      velocity_injective ((congrArg (FramedChain.framing · a) H).trans (hψ a).symm)
    rfl

/-- Chains of the same resolved bundles with the same total spaces are equal. -/
theorem ext_total {c d : LiftedChain (simplex l) q n} (h : c.chain.bundle = d.chain.bundle)
    (h' : c.total = d.total) : c = d :=
  congrArg Subtype.val ((existsUnique_total_eq d.chain.bundle d.hasConstructibleLinks d.total
    fun _ => rfl).unique (y₁ := ⟨c, h⟩) (y₂ := ⟨d, rfl⟩) h' rfl)

end WalledBundle.LiftedChain

open WalledBundle (LiftedChain)

/-- The homotopy that takes the bundles of a chain to total spaces of resolved bundles. -/
def toFramedTotalSpaces (N L : SimplexCategoryᵒᵖ) :
    (framedBun.obj N).flip.obj L ⊗ Δ[1] ⟶ (framedBun.obj N).flip.obj L where
  app _ := ↾fun z => FramedChain.copy z.1 fun a => if SSet.stdSimplex.asOrderHom z.2 a = 0 then
    Chain.selfCopy (FramedChain.chain z.1) a else
      (Chain.isConstructibleBundle (FramedChain.chain z.1) a).exists_copy.choose
  naturality _ _ _ := rfl

/-- **The simplicial space of the resolved bundles with lifts of their tangent functors is
equivalent to that of the solidly framed constructible bundles.** -/
theorem isWeakEquivalence_liftedToBun (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((Functor.whiskerRight liftedToBun diag).app N) := by
  refine isWeakEquivalence_diag_map_of_flip (liftedToBun.app N) fun L => ?_
  refine isWeakEquivalence_of_vertices (fun K x y h => ?_) (toFramedTotalSpaces N L) ?_ fun y => ?_
  · obtain ⟨⟨d, hd⟩, hdy, hu⟩ := LiftedChain.existsUnique_total_eq
      (fun i => WalledBundle.Chain.bundle (LiftedChain.chain (x i)) 0)
      (fun i => (x i).hasConstructibleLinks 0) y
        fun i => (congrArg (fun c => Chain.bundle (FramedChain.chain c) 0) (h i)).symm
    refine ⟨d, ⟨fun i => LiftedChain.ext_total (funext fun a => ?_) ?_, hdy⟩, fun z hz => ?_⟩
    · exact (congrFun hd i).trans (congrArg _ (Subsingleton.elim (α := Fin 1) 0 a))
    · exact (congrArg (FramedChain.select fun _ => i) hdy).trans (h i).symm
    · exact congrArg Subtype.val (hu ⟨z, funext fun i => congrArg
        (fun c => WalledBundle.Chain.bundle (LiftedChain.chain c) 0) (hz.1 i)⟩ hz.2)
  · ext A c
    exact FramedChain.copy_selfCopy c
  · obtain ⟨B, hB, h⟩ :=
      (Chain.isConstructibleBundle (FramedChain.chain y) 0).exists_copy.choose_spec
    obtain ⟨d, hdy, -⟩ := LiftedChain.existsUnique_total_eq (fun _ => B)
      (fun _ => hB) ((SSet.ι₁ ≫ toFramedTotalSpaces N L).app _ y) fun a => by
        obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) a 0
        exact (congrArg Copy.bundle (if_neg one_ne_zero)).trans h
    exact ⟨d.1, hdy⟩

end HigherFusion

end
