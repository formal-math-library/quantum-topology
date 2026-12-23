/-
The Alexander module of a link from an oriented surface, with the linking numbers as a pairing.
-/
import Canon.Lemmas.Knot.BoundaryLinking
import Canon.Lemmas.Knot.SeifertLinkModule
import Canon.Lemmas.Knot.SeifertLinkingPairing
import Canon.Lemmas.Knot.SeifertMatrixOfCurves

/-!
# The linking pairing of an oriented surface bounded by a link

Let `F` be a compact connected oriented surface in `ℝ³` bounded by a link `L`, and `U` the
complement of `F` in the complement of `L`.  The Alexander module of `L` is presented by the
first homology of `U` and the two push-off maps from the first homology of `F`
(`Knot.IsSeifertMatrix.IsOrientedSurface.exists_module_pushOff_homs`).  This file restates that
presentation for a family of curves indexed by any finite type, with the linking numbers in the
form in which the duality argument uses them
(`Knot.IsSeifertMatrix.IsOrientedSurface.exists_module_pairing`): the linking number with a loop
of `U` is an additive function of the class of the curve of `F`
(`Knot.exists_addMonoidHom_toAdd_linkingHom`), and on a curve that runs along a component of `L`
it is the linking homomorphism of that component
(`Knot.Link.linkingHom_cutOpenToCompl_eq_componentLinkingHom`).
-/

open scoped Manifold ContDiff Topology
open LaurentPolynomial Metric Set

noncomputable section

namespace Knot.IsSeifertMatrix.IsOrientedSurface

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The Alexander module of a link from an oriented surface, with the linking pairing.**  Let
`F` be a compact connected oriented surface in `ℝ³` with oriented boundary the link `L`, of at
least one component, and positive unit normal field `ν`; let `U` be the complement of `F` in the
complement of `L`.  Let `c s` be a finite family of smooth closed curves of `F`, represented by
elements `g s` of the fundamental group of `F`.  Then the family has a matrix `S` of linking
numbers with its push-offs along `ν`, and there are a point `u₀` of `U`, a surjection `φ` of the
group of `L` at `u₀` onto the integers, trivial on the image of the group of `U`, the additive
map `κ` that sends the class of a loop of `U` to its class in the Alexander module of `φ`,
push-off homomorphisms `Ip`, `Im` from the abelianised group of `F` to that of `U` and a
homomorphism `ℓ` from the abelianised group of `U` to `ℤ^ι` such that

* `ℓ (Ip [g s']) s = S s s'` and `ℓ (Im [g s']) s = S s' s`;
* `Ip` and `Im` agree on the class of every closed curve of `F` that runs once along a component
  of `L`;
* for every element `γ` of the group of `U` there is an additive map `Ψ` on the abelianised
  group of `F` (the linking number with `γ`) whose values on the classes `[g s]` are the
  coordinates of `ℓ` on the class of `γ`, and whose value on the class of a closed curve of `F`
  that runs once along the `i`-th component of `L` is the value on `γ` of the linking
  homomorphism of that component;
* `κ (Im x) = T • κ (Ip x)` for every class `x` of `F`, and the Alexander module is universal
  with this property. -/
theorem exists_module_pairing (hn : 0 < n) (h : IsSeifertMatrix.IsOrientedSurface L F ν)
    (x₀ : F) {ι : Type} [Fintype ι] (c : ι → C(Circle, F))
    (hsm : ∀ s, ContDiff ℝ ∞ fun t : ℝ => (c s (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (g : ι → FundamentalGroup F x₀)
    (hrep : ∀ s, FundamentalGroup.RepresentsLoop (g s) (c s)) :
    ∃ S : Matrix ι ι ℤ,
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s s',
        S s s' = curveLinkingNumber (fun t => (c s (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (IsSeifertMatrix.pushOff ν ε
            fun t => (c s' (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) ∧
      ∃ (u₀ : ↥(cutOpen F L.carrier))
        (φ : FundamentalGroup ↥(L.carrier)ᶜ (u₀ : ↥(L.carrier)ᶜ) →* Multiplicative ℤ)
        (hφ : Function.Surjective φ)
        (hφU : ∀ γ : FundamentalGroup ↥(cutOpen F L.carrier) u₀,
          FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀ γ ∈ φ.ker)
        (κ : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+
          Alexander.Module φ hφ)
        (Ip Im : Additive (Abelianization (FundamentalGroup F x₀)) →+
          Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)))
        (ℓ : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+
          (ι → ℤ)),
        (∀ γ, κ (Additive.ofMul (Abelianization.of γ)) =
          Alexander.Module.mk φ hφ ⟨_, hφU γ⟩) ∧
        (∀ s s', ℓ (Ip (Additive.ofMul (Abelianization.of (g s')))) s = S s s') ∧
        (∀ s s', ℓ (Im (Additive.ofMul (Abelianization.of (g s')))) s = S s' s) ∧
        (∀ (i : Fin n) (b : C(Circle, F)) (hb : FundamentalGroup F x₀),
          (∀ t : ℝ, (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = L i t) →
          FundamentalGroup.RepresentsLoop hb b →
            Ip (Additive.ofMul (Abelianization.of hb)) =
              Im (Additive.ofMul (Abelianization.of hb))) ∧
        (∀ γ : FundamentalGroup ↥(cutOpen F L.carrier) u₀,
          ∃ Ψ : Additive (Abelianization (FundamentalGroup F x₀)) →+ ℤ,
            (∀ s, Ψ (Additive.ofMul (Abelianization.of (g s))) =
              ℓ (Additive.ofMul (Abelianization.of γ)) s) ∧
            ∀ (i : Fin n) (b : C(Circle, F)) (hb : FundamentalGroup F x₀),
              (∀ t : ℝ, (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = L i t) →
              FundamentalGroup.RepresentsLoop hb b →
                Ψ (Additive.ofMul (Abelianization.of hb)) =
                  (L.componentLinkingHom i (u₀ : ↥(L.carrier)ᶜ) (FundamentalGroup.map
                    ⟨Subtype.val, continuous_subtype_val⟩ u₀ γ)).toAdd) ∧
        (∀ x, κ (Im x) = (T 1 : ℤ[T;T⁻¹]) • κ (Ip x)) ∧
        ∀ (M : Type) [AddCommGroup M] [_root_.Module ℤ[T;T⁻¹] M]
          (f : Additive (Abelianization (FundamentalGroup ↥(cutOpen F L.carrier) u₀)) →+ M),
          (∀ x, f (Im x) = (T 1 : ℤ[T;T⁻¹]) • f (Ip x)) →
            ∃! G : Alexander.Module φ hφ →ₗ[ℤ[T;T⁻¹]] M, ∀ y, G (κ y) = f y := by
  classical
  have h' := h
  obtain ⟨⟨g₀, hType⟩, hint, hedge, hν, hunit, ho⟩ := h
  have ho' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0 :=
    fun γ w hγ hw => (ho γ w hγ hw).1
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hType.compactSpace
  have hCF : L.carrier ⊆ F := fun p hp => IsSurfaceWithEdgeAt.mem (hedge p hp) hp
  have hper : ∀ b : C(Circle, F), Function.Periodic
      (fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) := by
    intro b t
    show (b (Circle.exp (t + 2 * Real.pi)) : EuclideanSpace ℝ (Fin 3)) = b (Circle.exp t)
    rw [Circle.periodic_exp t]
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  obtain ⟨S₀, hS₀⟩ := exists_isSeifertMatrixOfCurves hF hint hedge hν hunit ho'
    (fun (k : Fin (Fintype.card ι)) (t : ℝ) =>
      (c (e.symm k) (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (fun k => hsm _) (fun k => hper _) (fun k t => (c (e.symm k) _).2)
  refine ⟨fun s s' => S₀ (e s) (e s'), ?_, ?_⟩
  · filter_upwards [hS₀] with ε hε s s'
    have h1 := hε (e s) (e s')
    simp only [Equiv.symm_apply_apply] at h1
    exact h1
  obtain ⟨u₀, φ, hφ, hφU, κ, Ip, Im, ℓ, hκ, hℓp, hℓm, hℓlk, hann, hrel, huniv⟩ :=
    exists_module_pushOff_homs hn h' x₀ (fun k => c (e.symm k)) (fun k => hsm _)
      (fun k => g (e.symm k)) (fun k => hrep _) S₀ hS₀
  refine ⟨u₀, φ, hφ, hφU, κ, Ip, Im, AddMonoidHom.pi fun s =>
    (Pi.evalAddMonoidHom (fun _ : Fin (Fintype.card ι) => ℤ) (e s)).comp ℓ, hκ,
    fun s s' => ?_, fun s s' => ?_, hann, fun γ => ?_, hrel, huniv⟩
  · have h1 := hℓp (e s) (e s')
    simp only [Equiv.symm_apply_apply] at h1
    exact h1
  · have h1 := hℓm (e s) (e s')
    simp only [Equiv.symm_apply_apply] at h1
    exact h1
  · obtain ⟨Ψ, hΨ⟩ := exists_addMonoidHom_toAdd_linkingHom hF hCF x₀ u₀ γ
    refine ⟨Ψ, fun s => ?_, fun i b hb hbL hbrep => ?_⟩
    · have h1 : ∀ k : Fin (Fintype.card ι),
          Ψ (Additive.ofMul (Abelianization.of (g (e.symm k)))) =
            ℓ (Additive.ofMul (Abelianization.of γ)) k := by
        intro k
        rw [hℓlk (fun i => (hsm _).of_le (by simp)) (fun i => hper _)
          (fun i t => (c (e.symm i) _).2) k γ]
        exact hΨ (c (e.symm k)) _ _ _ (g (e.symm k)) (hrep _)
      have h2 := h1 (e s)
      rwa [Equiv.symm_apply_apply] at h2
    · have e1 : (fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) = L i :=
        funext hbL
      have hK : ContDiff ℝ 1 fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
        rw [e1]
        exact (L.contDiff i).of_le (by simp)
      rw [hΨ b hK (hper b) (fun t => (b _).2) hb hbrep]
      exact congrArg Multiplicative.toAdd
        (L.linkingHom_cutOpenToCompl_eq_componentLinkingHom i hbL hK (hper b) _ u₀ γ)

end Knot.IsSeifertMatrix.IsOrientedSurface
