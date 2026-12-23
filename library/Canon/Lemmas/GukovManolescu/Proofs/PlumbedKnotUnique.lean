import Canon.Bridge.Proofs.Kirby.SphereDiffeo
import Canon.Lemmas.Checks.Plumbing.Uniqueness
import Canon.Lemmas.Export.CGP.SphereGluing.Moves
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Existence
import Canon.Lemmas.FurtherTheory.PlumbedComplement.Framing

/-!
# Uniqueness of plumbed knots

The plumbing link of a weighted tree is unique, and so are the surgeries along its components.  So
a weighted tree with a distinguished vertex has one knot complement, with its parametrised boundary,
up to orientation-preserving diffeomorphism and a reversal of both curves, and at most one knot of
the 3-sphere up to isotopy and reversal.

Gukov and Manolescu, *A two-variable series for knot complements*, Sections 3.1 and 4.1.

## Main results

* `FurtherTheory.IsPlumbedKnotComplement.iff_exists_diffeomorph`: the plumbed knot complements of
  a tree at a vertex are the images of one of them.
* `Plumbing.IsPlumbedKnot.iff_isotopicB`: the plumbed knots of a tree at a vertex are the knots
  isotopic to one of them or to its reverse.
-/

open scoped Manifold ContDiff
open Metric Knot

noncomputable section

namespace FurtherTheory

/-- Isotopic links of the 3-sphere with equal framing numbers have tubes that a diffeomorphism of
the sphere carries onto each other, up to half turns at the components that are reversed. -/
theorem exists_diffeomorph_tube {n : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {T : Tube L} {T' : Tube L'}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3)) {ε : Fin n → Bool}
    (h : L.IsotopicB (L'.reorient ε)) (hf : ∀ i,
      (T'.corePair i).sphereLinkingNumber 0 1 = (T.corePair i).sphereLinkingNumber 0 1) :
    ∃ Ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Ψ ∧
        ∀ i t w, ‖w‖ ≤ 1 → Ψ (T i (t, w)) = T' i (Tube.flipCLE (ε i) (t, w)) := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  have hψo : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (ψ 1) :=
    Manifold.Orientation.preserves_of_diffeomorph_family _ ψ hψ hψ0 1
  let A : Tube (L'.reorient ε) := (T.mapDiffeo (ψ 1)).copy _ fun i t => (hψ1 i t).symm
  let B : Tube (L'.reorient ε) :=
    (T'.relabel (Function.Embedding.refl _) ε).copy _ fun _ _ => rfl
  have hA : A.PreservesOrientation (Manifold.sphereOrientation 3) := hT.mapDiffeo hψo
  have hB : B.PreservesOrientation (Manifold.sphereOrientation 3) := fun i => by
    cases hi : ε i
    · refine (iff_of_eq (congrArg _ (funext fun p => ?_))).2 (hT' i)
      show T' i (Tube.flipCLE (ε i) p) = T' i p
      rw [hi, Tube.flipCLE_false]
    · refine (iff_of_eq (congrArg _ (funext fun p => ?_))).2
        ((Tube.preserves_comp_halfTurn_iff T' i _).2 (hT' i))
      show T' i (Tube.flipCLE (ε i) p) = T' i (Tube.halfTurn p)
      rw [hi]
      rfl
  have hfA : ∀ i, (A.corePair i).sphereLinkingNumber 0 1 = (T.corePair i).sphereLinkingNumber 0 1 :=
    fun i => Export.SphereGluing.sphereLinkingNumber_corePair_of_eq (ψ 1) hψo fun p => rfl
  have hfB : ∀ i, (B.corePair i).sphereLinkingNumber 0 1 =
      (T'.corePair i).sphereLinkingNumber 0 1 := fun i =>
    (congrArg (fun K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 =>
      K.sphereLinkingNumber 0 1) (Tube.corePair_congr fun _ => rfl)).trans
        (T'.sphereLinkingNumber_corePair_relabel (Function.Embedding.refl _) ε i)
  obtain ⟨Ξ, hΞ, hAB⟩ := Export.SphereGluing.exists_isotopicRefl_tube A B hA hB fun i => by
    rw [hfA, hfB, hf]
  have hΞo := Export.SphereGluing.preserves_of_isotopicRefl hΞ (Manifold.sphereOrientation 3)
  exact ⟨(ψ 1).trans Ξ, fun x => (hΞo _).comp (hψo x) (Ξ.mdifferentiable (by simp) _)
    ((ψ 1).mdifferentiable (by simp) _), hAB⟩

/-- A half turn of the solid torus keeps the distance from the core. -/
theorem norm_flipCLE_snd (b : Bool) (p : ℝ × ℂ) : ‖(Tube.flipCLE b p).2‖ = ‖p.2‖ := by
  cases b
  · rfl
  · exact Complex.norm_conj p.2

variable {s : ℕ} {Γ : Plumbing.Graph (s + 1)} {v₀ : Fin (s + 1)} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {K : Link (𝓡 3) M 1} {U : Tube K} {M' : Type*}
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
  {o' : Manifold.Orientation (𝓡 3) M'} {K' : Link (𝓡 3) M' 1} {U' : Tube K'}

/-- **The plumbed knot complement is unique.**  Let `U` be a tube that cuts out the plumbed knot
complement `Y(Γ, v₀)`.  Then another one does so exactly if an orientation-preserving diffeomorphism
of the two closed manifolds carries the solid torus of `U` onto the other one, point by point, up to
the half turn, which reverses the meridian and the longitude. -/
theorem IsPlumbedKnotComplement.iff_exists_diffeomorph (h : IsPlumbedKnotComplement Γ v₀ o U) :
    IsPlumbedKnotComplement Γ v₀ o' U' ↔
      ∃ (g : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') (b : Bool), o.Preserves o' g ∧
        ∀ t w, ‖w‖ ≤ 1 → g (U 0 (Tube.flipCLE b (t, w))) = U' 0 (t, w) := by
  constructor
  · obtain ⟨L, T, φ, hL, hT, hφ, hU⟩ := h
    rintro ⟨L', T', φ', hL', hT', hφ', hU'⟩
    obtain ⟨⟨ε, hiso⟩, hf⟩ := (Checks.Plumbing.isPlumbingLink_iff hL T').1 hL'
    obtain ⟨Ψ, hΨ, hΨT⟩ := exists_diffeomorph_tube hT hT' hiso hf
    -- the second surgery, carried back to the first link
    have hs := Export.SphereGluing.isSurgeryMap_comp_of_eqOn
      (T := T.sublink (Fin.succAboveEmb v₀)) (hφ'.reorient fun i => ε (v₀.succAbove i)) hφ.2.1
      Ψ hΨ fun i t w hw => hΨT (v₀.succAbove i) t w hw
    obtain ⟨g, hg, hgφ⟩ := Export.SphereGluing.exists_diffeomorph_of_isSurgeryMap hφ hs
    refine ⟨g, ε v₀, hg, fun t w hw => ?_⟩
    have hw' : ‖(Tube.flipCLE (ε v₀) (t, w)).2‖ ≤ 1 := (norm_flipCLE_snd _ _).le.trans hw
    refine (congrArg g (hU _ _ hw')).trans
      ((hgφ _ ((Link.mem_complement _ _).2 fun i t' e => ?_)).trans ?_)
    · exact Fin.succAbove_ne v₀ i (T.injective ((T.core _ t').trans e)).1
    · exact (congrArg φ' (hΨT v₀ _ _ hw')).trans
        ((congrArg (fun p => φ' (T' v₀ p)) (Tube.flipCLE_flipCLE _ _)).trans (hU' t w hw).symm)
  · rintro ⟨g, b, hg, hgU⟩
    obtain ⟨L, T, φ, hp, hU⟩ := isPlumbedKnotComplement_iff.1 h
    obtain ⟨L₁, T₁, hp₁, hT₁⟩ := exists_isKnotPresentation_flip hp b
    refine ⟨L₁, T₁, g ∘ φ, hp₁.1, hp₁.2.1, hp₁.2.2.2.comp_diffeomorph g hg, fun t w hw => ?_⟩
    rw [← hgU t w hw, Function.comp_apply, hT₁]
    exact congrArg g (hU _ _ ((norm_flipCLE_snd b (t, w)).le.trans hw))

end FurtherTheory

open FurtherTheory

/-- **The plumbed knot is unique.**  Let `K` be the plumbed knot of a tree at a vertex.  Then
another knot of the 3-sphere is so exactly if it is isotopic to `K` or to its reverse. -/
theorem Plumbing.IsPlumbedKnot.iff_isotopicB {s : ℕ} {Γ : Plumbing.Graph (s + 1)}
    {v₀ : Fin (s + 1)} {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Plumbing.IsPlumbedKnot Γ v₀ K) :
    Plumbing.IsPlumbedKnot Γ v₀ K' ↔ K'.IsotopicB K ∨ K'.IsotopicB K.reverse := by
  obtain ⟨U, hU⟩ := exists_isPlumbedKnotComplement h
  have hflip : ∀ (b : Bool) (t : ℝ), Tube.flipCLE b (t, 0) = (Link.flip b t, 0) := fun b t => by
    cases b <;> simp [Link.flip]
  constructor
  · intro h'
    obtain ⟨U', hU'⟩ := exists_isPlumbedKnotComplement h'
    obtain ⟨g, b, hg, hgU⟩ := hU.iff_exists_diffeomorph.1 hU'
    have e : K' = (K.reorient fun _ => b).mapDiffeo g := Link.ext fun i t => by
      rw [Fin.fin_one_eq_zero i, ← U'.core, ← hgU t 0 (by simp), hflip]
      exact congrArg g (U.core 0 _)
    have hi := Link.isotopicB_mapDiffeo_sphere (K.reorient fun _ => b) g hg
    rw [← e] at hi
    cases b
    · exact .inl hi
    · exact .inr hi
  · intro h'
    obtain ⟨b, hb⟩ : ∃ b : Bool, K'.IsotopicB (K.reorient fun _ => b) :=
      h'.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
    obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hb.symm.exists_diffeomorph_family_sphere
    have hψo := Manifold.Orientation.preserves_of_diffeomorph_family
      (Manifold.sphereOrientation 3) ψ hψ hψ0 1
    let U' : Tube K' := ((U.relabel (Function.Embedding.refl _) fun _ => b).mapDiffeo (ψ 1)).copy K'
      fun i t => (hψ1 i t).symm
    have h1 : IsPlumbedKnotComplement Γ v₀ (Manifold.sphereOrientation 3) U' :=
      hU.iff_exists_diffeomorph.2 ⟨ψ 1, b, hψo, fun t w _ => rfl⟩
    exact h1.isPlumbedKnot

end
