import Canon.Lemmas.HigherFusion.Ribbon.Bun.FramedCopies
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Full
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Isomorphisms
import Canon.Lemmas.HigherFusion.Ribbon.Framings.LiftedBundles

/-!
# Solid framings of the total spaces of resolved bundles

The solid framings of the total space of a resolved bundle are the lifts of its tangent functor.

## Main definitions

* `HigherFusion.liftedToBun`: the total spaces of the resolved bundles with a lift.

## Main results

* `HigherFusion.WalledBundle.existsUnique_velocity_eq`
-/

open CategoryTheory

noncomputable section

namespace HigherFusion

open ParameterSpace (simplex IsSmooth)

variable {P Q : ParameterSpace} {l m n q : ℕ}

namespace WalledBundle

/-- The velocities given by a framing of the frames are a solid framing of the total space. -/
theorem isFraming_velocity {B : WalledBundle P n} (hB : B.HasConstructibleLinks)
    (ψ : B.frames.Framing 3) : B.smoothSpace.IsFraming (velocity ψ) where
  eq_zero _ _ h := dif_neg fun ⟨_, hy⟩ => h hy.1
  exists_lift := by
    obtain ⟨f, hf, e⟩ := SmoothSpace.exists_isSmoothMap (X := B.smoothSpace) (Y := B.smoothSpace)
      (f := Prod.snd) (fun _ h => h) (fun _ h => h) fun _ _ _ h => h
    have h x (hx : x ∈ B.smoothSpace.space) : f (x.1, f x) = x.2 := by rw [e hx, e hx]
    exact ⟨B, hB, f, f, hf, hf, h, h, ψ, fun s γ hγ => velocity_congr ψ
      (hγ.eventually_mem.mono fun t ht => (e ht).symm)⟩

variable {B B' : WalledBundle (simplex l) n}

/-- An isomorphism of total spaces is an isomorphism of resolved bundles. -/
theorem exists_placeMap_eq (hB : B.HasConstructibleLinks) (hB' : B'.HasConstructibleLinks)
    {f g : (simplex l).Places n → Place} (hf : B.smoothSpace.IsSmoothMap B'.smoothSpace f)
    (hg : B'.smoothSpace.IsSmoothMap B.smoothSpace g)
    (hgf : ∀ x ∈ B.smoothSpace.space, g (x.1, f x) = x.2)
    (hfg : ∀ x ∈ B'.smoothSpace.space, f (x.1, g x) = x.2) :
    ∃ c : Chain (simplex l) 1 n, c.bundle 0 = B ∧ c.bundle 1 = B' ∧ c.placeMap 0 1 = f := by
  have e {x} (hx : x ∈ B.smoothSpace.space) : B.smoothSpace.compMap f g x = x.2 :=
    (SmoothSpace.compMap_of_mem hx).trans (hgf x hx)
  have h x (hx : x ∈ B.smoothSpace.space) :
      B.smoothSpace.compMap f g (x.1, B.smoothSpace.compMap f g x) = x.2 := by rw [e hx, e hx]
  let r : Fin 2 → B.smoothSpace.Copy :=
    ![⟨_, _, _, hB.isConstructibleBundle, hf.comp hg, hf.comp hg, h, h⟩,
      ⟨_, f, g, hB'.isConstructibleBundle, hf, hg, hgf, hfg⟩]
  obtain ⟨⟨d, hd⟩, hdc, -⟩ := Chain.existsUnique_total_eq ![B, B']
    (Fin.forall_fin_two.2 ⟨hB, hB'⟩) (SmoothSpace.copies r) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  refine ⟨d, congrFun hd 0, congrFun hd 1,
    (congrFun₂ (congrArg SmoothSpace.Chain.iso hdc) 0 1).trans (funext fun x => ?_)⟩
  by_cases hx : x ∈ B.smoothSpace.space
  · exact (SmoothSpace.compMap_of_mem hx).trans (congrArg (fun y => f (x.1, y)) (e hx))
  · exact (if_neg hx).trans (hf.eq_default x hx).symm

/-- **Every solid framing of the total space is given by exactly one framing of the frames.** -/
theorem existsUnique_velocity_eq (hB : B.HasConstructibleLinks)
    {φ : (simplex l).Point × stdSimplex ℝ (Fin (n + 1)) → (ℝ → Place) → Fin 3 → ℝ}
    (h : B.smoothSpace.IsFraming φ) : ∃! ψ : B.frames.Framing 3, velocity ψ = φ := by
  obtain ⟨h₀, B', hB', f, g, hf, hg, hgf, hfg, ψ, hψ⟩ := h
  obtain ⟨c, rfl, rfl, rfl⟩ := exists_placeMap_eq hB hB' hf hg hgf hfg
  have e : velocity (ψ.comap (c.isoFrames 0 1)) = φ := by
    funext s γ
    by_cases hγ : (c.bundle 0).smoothSpace.IsCurve s γ
    · exact (c.velocity_comap_isoFrames 0 1 ψ hγ).trans (hψ s γ hγ).symm
    · exact (dif_neg fun ⟨_, hy⟩ => hγ hy.1).trans (h₀ s γ hγ).symm
  exact ⟨_, e, fun _ h => velocity_injective (h.trans e.symm)⟩

namespace LiftedChain

/-- The total spaces of the bundles of a chain with their solid framings. -/
def total (c : LiftedChain P q n) : SmoothSpace.FramedChain P q n where
  chain := c.chain.total c.hasConstructibleLinks
  framing a := velocity (c.framing.framing a)
  isFraming a := isFraming_velocity (c.hasConstructibleLinks a) _
  iso a b s γ h := (c.chain.velocity_comap_isoFrames a b _ h).symm.trans
    (congrArg (velocity · s γ) (c.framing.comap_isoFrames a b))

/-- The total spaces of the restrictions of the bundles to other parameters. -/
theorem total_pull (c : LiftedChain Q q n) {g : P.Point → Q.Point} (hg : IsSmooth g) :
    (c.pull g hg).total = c.total.pull g hg :=
  SmoothSpace.FramedChain.ext (c.chain.total_pull c.hasConstructibleLinks hg) <|
    funext₃ fun a s γ => velocity_comap_pullFrames hg (c.framing.framing a) s γ

/-- The total spaces of the restrictions of the bundles to another simplex. -/
theorem total_reindex (θ : Fin (m + 1) →o Fin (n + 1)) (c : LiftedChain P q n) :
    (c.reindex θ).total = c.total.reindex θ :=
  SmoothSpace.FramedChain.ext (Chain.total_reindex θ c.chain c.hasConstructibleLinks) <|
    funext₃ fun a s γ => velocity_comap_reindexFrames θ (c.framing.framing a) s γ

end LiftedChain

end WalledBundle

/-- The total spaces of the resolved bundles with lifts of their tangent functors. -/
def liftedToBun : liftedBundles ⟶ framedBun where
  app N :=
    { app := fun A =>
        { app := fun L => TypeCat.ofHom WalledBundle.LiftedChain.total
          naturality := fun L L' α => by
            ext c : 3
            exact WalledBundle.LiftedChain.total_pull c _ }
      naturality := fun _ _ _ => rfl }
  naturality N N' θ := by
    ext A L c : 5
    exact WalledBundle.LiftedChain.total_reindex _ c

end HigherFusion

end
