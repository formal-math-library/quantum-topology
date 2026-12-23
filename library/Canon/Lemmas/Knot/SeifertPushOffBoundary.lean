/-
The push-off homomorphisms of an oriented surface of Euclidean 3-space agree on its boundary
curves.
-/
import Canon.Lemmas.Knot.SeifertPushOffCurves
import Canon.Lemmas.Knot.SeifertEdgeAnnulus
import Canon.Lemmas.Knot.SeifertMatrixPushOff

/-!
# The push-off homomorphisms on the boundary curves

Let `F` be a compact connected oriented surface in `ℝ³` with oriented boundary a link `L` and
positive unit normal field `ν`, and `U = Knot.cutOpen F L.carrier` the complement of `F`.

* `Knot.IsSeifertMatrix.IsOrientedSurface.exists_pushOff_homs`: the homomorphisms `Ip`, `Im`
  induced on first homology by the push-offs of `F` to its two sides and the linking map `ℓ` of
  `Knot.exists_pushOff_homs_of_curves` have one more property: `Ip` and `Im` agree on the class
  of every closed curve of `F` that runs once along a component of `L`, because the two push-offs
  of a boundary curve are homotopic off the surface
  (`Knot.exists_pos_forall_homotopic_pushOff_component`).
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

variable {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

namespace IsSeifertMatrix.IsOrientedSurface

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The push-off homomorphisms of an oriented surface with boundary.**  Let `F` be a compact
connected oriented surface in `ℝ³` with oriented boundary the link `L` and positive unit normal
field `ν`, such that the complement `U` of `F` in the complement of `L` is path connected.  Let
`a i` be smooth closed curves of `F`, indexed by a finite type and represented by elements `g i`
of the fundamental group of `F`, with linking numbers `S i j = lk (a i, a j⁺)`.  Then there are
`ε₀`, `Ip`, `Im` and `ℓ` with all the properties of `Knot.exists_pushOff_homs_of_curves` and one
more: `Ip` and `Im` agree on the class of every closed curve of `F` that runs once along a
component of `L`. -/
theorem exists_pushOff_homs (h : IsSeifertMatrix.IsOrientedSurface L F ν)
    (hU : IsPathConnected (cutOpen F L.carrier)) (x₀ : F) (u₀ : ↥(cutOpen F L.carrier))
    {ι : Type} [Finite ι] (a : ι → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (g : ι → FundamentalGroup F x₀)
    (hrep : ∀ i, FundamentalGroup.RepresentsLoop (g i) (a i))
    (S : Matrix ι ι ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) :
    ∃ ε₀ > 0, ∃ (Ip Im : Additive (Abelianization (FundamentalGroup F x₀)) →+
        Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)))
      (ℓ : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+ (ι → ℤ)),
      (∀ i j, ℓ (Ip (Additive.ofMul (Abelianization.of (g j)))) i = S i j) ∧
      (∀ i j, ℓ (Im (Additive.ofMul (Abelianization.of (g j)))) i = S j i) ∧
      (∀ (i : ι)
        (hK1 : ContDiff ℝ 1 fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (hKp : Function.Periodic
          (fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi))
        (hKF : ∀ t : ℝ, (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) ∈ F)
        (w : FundamentalGroup ↥(cutOpen F L.carrier) u₀),
        ℓ (Additive.ofMul (Abelianization.of w)) i =
          Multiplicative.toAdd (linkingHom hK1 hKp (cutOpenToCompl L.carrier hKF u₀)
            (FundamentalGroup.map (cutOpenToCompl L.carrier hKF) u₀ w))) ∧
      (∀ ip im : C(↥(F \ L.carrier), ↥(cutOpen F L.carrier)),
        (∀ b, ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧ ((ip b : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) =
          (b : EuclideanSpace ℝ (Fin 3)) + s • ν b) →
        (∀ b, ∃ s : ℝ, 0 < s ∧ s ≤ ε₀ ∧ ((im b : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) =
          (b : EuclideanSpace ℝ (Fin 3)) - s • ν b) →
        ∀ (c : C(Circle, ↥(F \ L.carrier))) (gp gm : FundamentalGroup ↥(cutOpen F L.carrier) u₀)
          (h : FundamentalGroup F x₀),
          FundamentalGroup.RepresentsLoop gp (ip.comp c) →
          FundamentalGroup.RepresentsLoop gm (im.comp c) →
          FundamentalGroup.RepresentsLoop h ((inclDiff F L.carrier).comp c) →
            Additive.ofMul (Abelianization.of gp) = Ip (Additive.ofMul (Abelianization.of h)) ∧
            Additive.ofMul (Abelianization.of gm) = Im (Additive.ofMul (Abelianization.of h))) ∧
      (∀ (c : C(Circle, F)) (s : ℝ), 0 < s → s ≤ ε₀ →
        ∀ (cp cm : C(Circle, ↥(cutOpen F L.carrier))),
          (∀ z, ((cp z : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) =
            (c z : EuclideanSpace ℝ (Fin 3)) + s • ν (c z)) →
          (∀ z, ((cm z : ↥(L.carrier)ᶜ) : EuclideanSpace ℝ (Fin 3)) =
            (c z : EuclideanSpace ℝ (Fin 3)) - s • ν (c z)) →
          ∀ (gp gm : FundamentalGroup ↥(cutOpen F L.carrier) u₀) (h : FundamentalGroup F x₀),
            FundamentalGroup.RepresentsLoop gp cp →
            FundamentalGroup.RepresentsLoop gm cm →
            FundamentalGroup.RepresentsLoop h c →
              Additive.ofMul (Abelianization.of gp) = Ip (Additive.ofMul (Abelianization.of h)) ∧
              Additive.ofMul (Abelianization.of gm) =
                Im (Additive.ofMul (Abelianization.of h))) ∧
      ∀ (i : Fin n) (b : C(Circle, F)) (hb : FundamentalGroup F x₀),
        (∀ t : ℝ, (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = L i t) →
        FundamentalGroup.RepresentsLoop hb b →
          Ip (Additive.ofMul (Abelianization.of hb)) =
            Im (Additive.ofMul (Abelianization.of hb)) := by
  obtain ⟨s₀, hs₀, hann⟩ := exists_pos_forall_homotopic_pushOff_component h
  obtain ⟨⟨g', hg'⟩, hint, hedge, hν, hunit, ho⟩ := h
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hg'.compactSpace
  have hCF : L.carrier ⊆ F := fun p hp => IsSurfaceWithEdgeAt.mem (hedge p hp) hp
  have ho1 : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w hγ hw => (ho γ w hγ hw).1
  obtain ⟨ε₀, hε₀, Ip, Im, ℓ, h1, h2, h3, h4, h5⟩ := exists_pushOff_homs_of_curves hF hint hedge
    hν hunit ho1 hU x₀ u₀ a hsm g hrep S hS
  refine ⟨ε₀, hε₀, Ip, Im, ℓ, h1, h2, h3, h4, h5, fun i b hb hbL hrepb => ?_⟩
  -- a small amount by which both push-offs leave the surface
  have hp := eventually_forall_add_smul_notMem hF hint hedge hν.continuous.continuousOn hunit ho1
  have hm := eventually_forall_add_smul_notMem hF hint hedge (ν := fun p => -ν p)
    hν.continuous.neg.continuousOn (fun p hp => by rw [norm_neg, hunit p hp])
    (fun γ w hγ hw => by rw [inner_neg_left, ho1 γ w hγ hw, neg_zero])
  have hε₀' : (0 : ℝ) < ε₀ := hε₀
  obtain ⟨s, ⟨⟨hsp, hsm'⟩, hs, hsle⟩⟩ :=
    ((hp.and hm).and (Ioc_mem_nhdsGT (lt_min hε₀' hs₀))).exists
  have hs' : s ≤ ε₀ := hsle.trans (min_le_left _ _)
  have hs'' : s ≤ s₀ := hsle.trans (min_le_right _ _)
  have hνc : Continuous ν := hν.continuous
  let cp : C(Circle, ↥(cutOpen F L.carrier)) := toCutOpen hCF
    ⟨fun z => (b z : EuclideanSpace ℝ (Fin 3)) + s • ν (b z), by fun_prop⟩
    (fun z => hsp _ (b z).2)
  let cm : C(Circle, ↥(cutOpen F L.carrier)) := toCutOpen hCF
    ⟨fun z => (b z : EuclideanSpace ℝ (Fin 3)) - s • ν (b z), by fun_prop⟩
    (fun z => by
      have := hsm' _ (b z).2
      rwa [smul_neg, ← sub_eq_add_neg] at this)
  have : PathConnectedSpace ↥(cutOpen F L.carrier) := isPathConnected_iff_pathConnectedSpace.1 hU
  obtain ⟨gp, hgp⟩ := FundamentalGroup.exists_representsLoop u₀ cp
  obtain ⟨gm, hgm⟩ := FundamentalGroup.exists_representsLoop u₀ cm
  obtain ⟨e1, e2⟩ := h5 b s hs hs' cp cm (fun z => rfl) (fun z => rfl) gp gm hb hgp hgm hrepb
  have hh : cp.Homotopic cm := hann s hs hs'' i cp cm
    (fun t => by
      show (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) + s • ν (b (Circle.exp t)) = _
      rw [hbL])
    (fun t => by
      show (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) - s • ν (b (Circle.exp t)) = _
      rw [hbL])
  rw [← e1, ← e2]
  exact congrArg Additive.ofMul
    (Abelianization.of_eq_of_isConj ((hgp.of_homotopic hh).isConj hgm))

end IsSeifertMatrix.IsOrientedSurface

end Knot

