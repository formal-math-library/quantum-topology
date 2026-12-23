import Canon.Lemmas.GukovManolescu.Proofs.PlumbedKnotUnique

/-!
# Plumbed knots are invertible

A plumbing link is isotopic to itself with all its components reversed.  So a diffeomorphism of the
plumbed manifold reverses the meridian and the longitude of the knot of a vertex together, and it
does not matter how they are oriented: a weighted tree with a distinguished vertex has one knot
complement with parametrised boundary.

Gukov and Manolescu, *A two-variable series for knot complements*, Sections 3.1 and 4.1.

## Main results

* `Checks.Plumbing.isotopicB_reorient_true`: plumbing links are invertible.
* `FurtherTheory.IsPlumbedKnotComplement.exists_inversion`: both curves can be reversed.
* `FurtherTheory.IsPlumbedKnotComplement.iff_exists_diffeomorph_eq`: the parametrised knot
  complement is unique.
* `Plumbing.IsPlumbedKnot.isotopicB_reverse`: plumbed knots are invertible.
* `Plumbing.IsPlumbedKnot.iff_isotopicB_oriented`: the plumbed knot is unique up to isotopy.
-/

open scoped Manifold ContDiff
open Metric Knot

noncomputable section

/-- **Plumbing links are invertible**: a chained link of unknots along a tree is isotopic to the
same link with all components reversed. -/
theorem Checks.Plumbing.isotopicB_reorient_true {n : ℕ} {G : SimpleGraph (Fin n)}
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Plumbing.IsChainedLink G L) : L.IsotopicB (L.reorient fun _ => true) := by
  obtain ⟨ε, hε⟩ := exists_reorient_eq_one h
  have h₁ := FurtherTheory.isChainedLink_reorient h ε
  have h₂ := (isotopicB_of_eq_one h₁ (FurtherTheory.isChainedLink_reorient h₁ fun _ => true) hε
    fun x y hxy => by
      rw [Link.sphereLinkingNumber_reorient, hε x y hxy]
      rfl).reorient ε
  rw [Link.reorient_reorient_self, Link.reorient_reorient, Link.reorient_reorient] at h₂
  convert h₂ using 2
  funext i
  cases ε i <;> rfl

namespace FurtherTheory

variable {s : ℕ} {Γ : Plumbing.Graph (s + 1)} {v₀ : Fin (s + 1)} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {K : Link (𝓡 3) M 1} {U : Tube K} {M' : Type*}
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Manifold.Orientation (𝓡 3) M'} {K' : Link (𝓡 3) M' 1} {U' : Tube K'}

/-- **The meridian and the longitude can be reversed together**: an orientation-preserving
diffeomorphism of the plumbed manifold carries the solid torus of the knot onto itself by the half
turn, which reverses both curves. -/
theorem IsPlumbedKnotComplement.exists_inversion (h : IsPlumbedKnotComplement Γ v₀ o U) :
    ∃ g : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, o.Preserves o g ∧
      ∀ t w, ‖w‖ ≤ 1 → g (U 0 (t, w)) = U 0 (Tube.flipCLE true (t, w)) := by
  obtain ⟨L, T, φ, hL, hT, hφ, hU⟩ := h
  obtain ⟨Ψ, hΨ, hΨT⟩ :=
    exists_diffeomorph_tube hT hT (Checks.Plumbing.isotopicB_reorient_true hL.1) fun _ => rfl
  obtain ⟨g, hg, hgφ⟩ := Export.SphereGluing.exists_diffeomorph_of_isSurgeryMap hφ
    (Export.SphereGluing.isSurgeryMap_comp_of_eqOn (T := T.sublink (Fin.succAboveEmb v₀))
      (hφ.reorient fun _ => true) hφ.2.1 Ψ hΨ fun i t w hw => hΨT (v₀.succAbove i) t w hw)
  refine ⟨g, hg, fun t w hw => ?_⟩
  rw [hU t w hw, hU _ _ ((norm_flipCLE_snd true (t, w)).le.trans hw),
    hgφ _ ((Link.mem_complement _ _).2 fun i t' e => ?_)]
  · exact congrArg φ (hΨT v₀ t w hw)
  · exact Fin.succAbove_ne v₀ i (T.injective ((T.core _ t').trans e)).1

/-- **The parametrised knot complement is unique.**  Let `U` be a tube that cuts out the plumbed
knot complement `Y(Γ, v₀)`.  Then another one does so exactly if an orientation-preserving
diffeomorphism of the two closed manifolds carries the solid torus of `U` onto the other one, point
by point: so it carries the meridian and the longitude onto each other, with their orientations. -/
theorem IsPlumbedKnotComplement.iff_exists_diffeomorph_eq
    (h : IsPlumbedKnotComplement Γ v₀ o U) : IsPlumbedKnotComplement Γ v₀ o' U' ↔
      ∃ g : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M', o.Preserves o' g ∧
        ∀ t w, ‖w‖ ≤ 1 → g (U 0 (t, w)) = U' 0 (t, w) := by
  refine h.iff_exists_diffeomorph.trans ⟨?_, fun ⟨g, hg, hU⟩ => ⟨g, false, hg, fun t w hw => ?_⟩⟩
  · rintro ⟨g, _ | _, hg, hU⟩
    · exact ⟨g, hg, fun t w hw => (congrArg (fun p => g (U 0 p)) (by
        rw [Tube.flipCLE_false])).trans (hU t w hw)⟩
    · obtain ⟨k, hk, hkU⟩ := h.exists_inversion
      refine ⟨k.trans g, fun x => (hg _).comp (hk x) (g.mdifferentiable (by simp) _)
        (k.mdifferentiable (by simp) _), fun t w hw => ?_⟩
      exact (congrArg g (hkU t w hw)).trans (hU t w hw)
  · rw [Tube.flipCLE_false]
    exact hU t w hw

end FurtherTheory

/-- **Plumbed knots are invertible.** -/
theorem Plumbing.IsPlumbedKnot.isotopicB_reverse {s : ℕ} {Γ : Plumbing.Graph (s + 1)}
    {v₀ : Fin (s + 1)} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Plumbing.IsPlumbedKnot Γ v₀ K) : K.IsotopicB K.reverse := by
  obtain ⟨U, hU⟩ := FurtherTheory.exists_isPlumbedKnotComplement h
  obtain ⟨g, hg, hgU⟩ := hU.exists_inversion
  have hflip (t : ℝ) : Tube.flipCLE true (t, 0) = (Link.flip true t, 0) := by simp [Link.flip]
  have e : K.reverse = K.mapDiffeo g := Link.ext fun i t => by
    rw [Fin.fin_one_eq_zero i]
    refine (U.core 0 _).symm.trans ((congrArg (U 0) (hflip t)).symm.trans ?_)
    exact (hgU t 0 (by simp)).symm.trans (congrArg g (U.core 0 t))
  rw [e]
  exact (Link.isotopicB_mapDiffeo_sphere K g hg).symm

/-- **The plumbed knot is unique as an oriented knot.**  Let `K` be the plumbed knot of a tree at a
vertex.  Then another knot of the 3-sphere is so exactly if it is isotopic to `K`. -/
theorem Plumbing.IsPlumbedKnot.iff_isotopicB_oriented {s : ℕ} {Γ : Plumbing.Graph (s + 1)}
    {v₀ : Fin (s + 1)} {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Plumbing.IsPlumbedKnot Γ v₀ K) : Plumbing.IsPlumbedKnot Γ v₀ K' ↔ K'.IsotopicB K :=
  h.iff_isotopicB.trans
    ⟨fun h' => h'.elim id fun h' => h'.trans h.isotopicB_reverse.symm, Or.inl⟩

end
