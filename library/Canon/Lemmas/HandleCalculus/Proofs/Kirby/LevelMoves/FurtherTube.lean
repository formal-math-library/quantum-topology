/-
Surgery on one further tube off a link.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GraphPullback

/-!
# Surgery on a further tube

With a manifold given as surgery on a link of space, a tube of space off the link is carried to
a tube of the manifold; surgery on it is read in space off the link and the circle of the tube.

## Main results

* `HandleCalculus.exists_surgeryExchange_tube`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold SphereThree toSphereThree IsSurgeryExchange
  IsTubeSystem tubeCores)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → E3}
  {Y : ClosedOrientedManifold 3} {ψ : SphereThree → Y.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}

/-- Surgery on one further tube off the link. -/
theorem exists_surgeryExchange_tube (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ)
    {P₀ : ℝ × ℂ → E3} (hP : ContDiff ℝ ∞ P₀) (hper : ∀ t z, P₀ (t + 1, z) = P₀ (t, z))
    (hd : ∀ p, Bijective (fderiv ℝ P₀ p))
    (heq : ∀ p q, P₀ p = P₀ q → p.2 = q.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hmem : ∀ p, P₀ p ∉ F.toLink.image) :
    ∃ (Z : ClosedOrientedManifold 3) (Q : ℝ × ℂ → Z.carrier) (χ : Y.carrier → Z.carrier),
      IsSurgeryExchange Y.orientation Z.orientation
        (fun _ : Fin 1 => fun p => ψ (toSphereThree (P₀ p))) (fun _ => Q) χ ∧
      (∀ x, x ∉ F.toLink.image → x ∉ range (fun t => P₀ (t, 0)) →
        IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (χ ∘ ψ ∘ toSphereThree) x) ∧
      InjOn (χ ∘ ψ ∘ toSphereThree) (F.toLink.image ∪ range fun t => P₀ (t, 0))ᶜ ∧
      ∀ x t, x ∉ F.toLink.image → x ∉ range (fun s => P₀ (s, 0)) →
        χ (ψ (toSphereThree x)) ≠ Q (t, 0) := by
  set e : E3 → Y.carrier := ψ ∘ toSphereThree
  let P : Fin 1 → ℝ × ℂ → Y.carrier := fun _ p => e (P₀ p)
  have hloc : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ P₀ p := fun p =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun q => hP.contMDiff q)
      (by rw [mfderiv_eq_fderiv]; exact hd p)
  have hT : IsTubeSystem P :=
    { isLocalDiffeomorph := fun _ p =>
        (hloc p).comp (hg := g.isLocalDiffeomorphAt_comp_toSphereThree (hmem p))
      periodic := fun _ t z => congrArg e (hper t z)
      eq_imp := fun i l p q h => ⟨Subsingleton.elim i l,
        heq p q (g.injOn_comp_toSphereThree (hmem p) (hmem q) h)⟩ }
  obtain ⟨Z, Q, χ, hχ⟩ := hT.exists_isSurgeryExchange Y.orientation
  have hoff : ∀ x, x ∉ F.toLink.image → x ∉ range (fun t => P₀ (t, 0)) →
      e x ∉ tubeCores P := fun x hx hx' hm => by
    obtain ⟨_, t, ht⟩ := mem_iUnion.1 hm
    exact hx' ⟨t, g.injOn_comp_toSphereThree (hmem _) hx ht⟩
  refine ⟨Z, Q 0, χ, ?_, fun x hx hx' => ?_, fun x hx y hy h => ?_, fun x t hx hx' h => ?_⟩
  · rw [show (fun _ : Fin 1 => Q 0) = Q from funext fun i => congrArg Q (Subsingleton.elim 0 i)]
    exact hχ
  · exact (g.isLocalDiffeomorphAt_comp_toSphereThree hx).comp
      (hg := hχ.isLocalDiffeomorphAt _ (hoff x hx hx'))
  · rw [mem_compl_iff, mem_union, not_or] at hx hy
    exact g.injOn_comp_toSphereThree hx.1 hy.1
      (hχ.injOn (hoff x hx.1 hx.2) (hoff y hy.1 hy.2) h)
  · exact hχ.notMem_tubeCores (hoff x hx hx') (mem_iUnion.2 ⟨0, t, h.symm⟩)

end HandleCalculus

end
