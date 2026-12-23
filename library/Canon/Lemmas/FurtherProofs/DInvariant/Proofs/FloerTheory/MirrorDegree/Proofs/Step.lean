import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.System
import Canon.Lemmas.FloerTheory.MirrorDegree.Proofs.MirroredClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorDegree.Proofs.Family

/-!
# The step of a two-handle

A class of triangles of a two-handle from `D` to `D'` over a biholomorphism of the surfaces gives
the mirrored class, one of the two-handle from the mirror of `D'` to that of `D`, with the same
numbers.  So the degrees of the mirrors go back by what those of the diagrams go forward, and the
mirror defect is kept.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.MirrorDegree.exists_mirroredTriangle`: the mirrored class
  and its triple;
* `FurtherProofs.DInvariant.FloerTheory.MirrorDegree.isKeptByTwoHandles_mirrorDefect`: **the mirror
  defect is kept**. -/

open scoped Manifold ContDiff

open Set Function FloerTheory.AbsoluteGrading HeegaardFloer HeegaardFloer.Conjugation
  HeegaardFloer.Reversal FurtherProofs.DInvariant.HeegaardFloer.Reversal FloerAnalysis
  FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.Reflection

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MirrorDegree

open _root_.FloerTheory.MirrorDegree

/-- Two injective families with the same values differ by a renumbering. -/
theorem exists_perm_of_range_eq {α : Type*} {d : ℕ} {f g : Fin d → α} (hf : Injective f)
    (hg : Injective g) (h : range f = range g) : ∃ σ : Equiv.Perm (Fin d), ∀ i, f i = g (σ i) :=
  ⟨(Equiv.ofInjective f hf).trans ((Equiv.setCongr h).trans (Equiv.ofInjective g hg).symm),
    fun i => (Equiv.apply_ofInjective_symm hg
      (Equiv.setCongr h (Equiv.ofInjective f hf i))).symm⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'}

/-- The point sets of the images of a family of circles. -/
theorem range_range_comp {α β ι : Type*} (f : α → β) (g : ι → Circle → α) :
    (range fun i => range (f ∘ g i)) = image f '' range (range ∘ g) := by
  rw [← range_comp]
  exact congrArg range (funext fun i => range_comp f (g i))

/-- **The mirrored class and its triple**, for families numbered by any copy of the numbers. -/
theorem exists_mirroredTriangle (hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e)
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det) {d d' : ℕ} (h : d = d')
    {a b c : Fin d → Circle → S} {z : S} {n : ℕ} (hT : IsTwoHandleTriple a b c z n)
    {q p : Fin d → S} {θ : SymmetricProductSpace S d}
    (hθ : IsTopIntersectionPoint (range ∘ b) (range ∘ c) z θ)
    {x : SymmetricProductSpace S d} (hx : x = SymmetricProductSpace.mk q)
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ
      (SymmetricProductSpace.mk p)} {F : ℤ} (hF : HasShiftedIndex z ψ F) {r : ℚ}
    (hr : HasTriangleShift z n ψ r) {A B : Fin d' → Circle → ConjSurface S'}
    (hA : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (A i))
    (hAd : Pairwise (onFun Disjoint (range ∘ A)))
    (hAr : range (range ∘ A) = range fun i => range (mirrorHomeomorph e ∘ a i))
    (hB : ∀ i u, B i u = mirrorHomeomorph e (c (Fin.cast h.symm i) u))
    {X : SymmetricProductSpace (ConjSurface S') d'}
    (hX : X = SymmetricProductSpace.mk fun i => mirrorHomeomorph e (p (Fin.cast h.symm i))) :
    ∃ (θ' : SymmetricProductSpace (ConjSurface S') d')
      (ψ' : TriangleClass (torus (range ∘ A)) (torus (range ∘ B))
        (torus (range ∘ fun i => mirrorHomeomorph e ∘ b (Fin.cast h.symm i))) X θ'
        (SymmetricProductSpace.mk fun i => mirrorHomeomorph e (q (Fin.cast h.symm i)))),
      IsTwoHandleTriple A B (fun i => mirrorHomeomorph e ∘ b (Fin.cast h.symm i))
          (mirrorHomeomorph e z) n ∧
        IsTopIntersectionPoint (range ∘ B)
          (range ∘ fun i => mirrorHomeomorph e ∘ b (Fin.cast h.symm i)) (mirrorHomeomorph e z) θ' ∧
        HasShiftedIndex (mirrorHomeomorph e z) ψ' F ∧
        HasTriangleShift (mirrorHomeomorph e z) n ψ' r := by
  subst h
  simp only [Fin.cast_eq_self] at hB hX ⊢
  have hinj : ∀ {T : Type} {f : Fin d → Circle → T}, Pairwise (onFun Disjoint (range ∘ f)) →
      Injective (range ∘ f) := fun {T f} hf i j hij => by
    by_contra hne
    have hd : Disjoint (range (f i)) (range (f j)) := hf hne
    rw [show range (f i) = range (f j) from hij, disjoint_self] at hd
    exact (range_nonempty (f j)).ne_empty hd
  obtain ⟨σ, hσ⟩ := exists_perm_of_range_eq (hinj hAd)
    (hinj (f := fun i => mirrorHomeomorph e ∘ a i) fun i j hij => by
      simp only [onFun, comp_apply, range_comp]
      exact disjoint_image_of_injective (mirrorHomeomorph e).injective (hT.1.2.1.2.1 hij)) hAr
  have H : IsMovedTriple (mirrorDiffeomorph e) (conjFamily a) (conjFamily c) (conjFamily b) A B
      (fun i => mirrorHomeomorph e ∘ b i) :=
    ⟨det_mirrorDiffeomorph_pos he, hA, ⟨σ, hσ⟩, funext fun i => funext (hB i), rfl⟩
  obtain rfl := hX
  subst hx
  rw [show (fun i => mirrorHomeomorph e (p i)) = mirrorHomeomorph e ∘ p from rfl,
    show (fun i => mirrorHomeomorph e (q i)) = mirrorHomeomorph e ∘ q from rfl,
    ← symHomeomorph_mk, ← symHomeomorph_mk]
  exact ⟨_, mirroredClass hol H hT ψ, H.isTwoHandleTriple (isTwoHandleTriple_reflect hT),
    isTopIntersectionPoint_mirrored hol H hT hθ, hasShiftedIndex_mirroredClass hol H hT hF,
    hasTriangleShift_mirroredClass hol H hT hr⟩

/-- **The mirror defect is kept by classes of triangles of two-handles.** -/
theorem isKeptByTwoHandles_mirrorDefect {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg) :
    IsKeptByTwoHandles (mirrorDefect deg) := by
  intro Y _ _ _ _ _ Y' _ _ _ _ _ o o' D D' t t' e h c n x y θ p ψ r F hY hY' hx hy hg he hol hc
    hp hT hθ hF hr
  have := Manifold.metrizableSpace (𝓡 3) Y
  have := Manifold.metrizableSpace (𝓡 3) Y'
  obtain ⟨q, -, hq⟩ := x.2.1
  set R := mirrorHomeomorph e with hR
  have hy' : (mirroredGenerator D' y).1 =
      SymmetricProductSpace.mk fun i => R (p (Fin.cast h.symm i)) := by
    show symHomeomorph (toConj D'.Surface) _ y.1 = _
    rw [← hp, symHomeomorph_mk]
    rfl
  obtain ⟨θ', ψ', hT', hθ', hF', hr'⟩ := exists_mirroredTriangle hol he.1 h hT hθ hq.symm hF hr
    (A := (mirroredDiagram D').lower) (B := (mirroredDiagram D').upper)
    (fun i => (isPointedSystem_lower (mirroredDiagram D')).isSmoothEmbedding i)
    (isPointedSystem_lower (mirroredDiagram D')).disjoint
    ((range_range_comp (toConj D'.Surface) D'.lower).trans
      ((congrArg (image (toConj D'.Surface) '' ·) he.2.1.symm).trans
        (range_range_comp (toConj D'.Surface) fun i => e ∘ D.lower i).symm))
    (fun i u => by
      show toConj D'.Surface (D'.upper i u) = toConj D'.Surface (e (c (Fin.cast h.symm i) u))
      rw [hc, e.apply_symm_apply]
      rfl)
    hy'
  have hz : R D.basepoint = (mirroredDiagram D').basepoint :=
    congrArg (toConj D'.Surface) he.2.2
  rw [hz] at hT' hθ' hF' hr'
  set g := mirrorDiffeomorph e
  have hsame : HasSameLowerHalf (mirroredDiagram D') (mirroredDiagram D) g.symm := by
    refine ⟨BP.det_mfderiv_symm_pos g (det_mirrorDiffeomorph_pos he.1), ?_, ?_⟩
    · refine (range_range_comp (g.symm ∘ toConj D'.Surface) D'.lower).trans
        ((congrArg (image (g.symm ∘ toConj D'.Surface) '' ·) he.2.1.symm).trans
          ((range_range_comp (g.symm ∘ toConj D'.Surface) fun i => e ∘ D.lower i).symm.trans ?_))
      refine congrArg range (funext fun i => congrArg range (funext fun u => ?_))
      exact congrArg (toConj D.Surface) (e.symm_apply_apply _)
    · show g.symm (toConj D'.Surface D'.basepoint) = toConj D.Surface D.basepoint
      rw [← he.2.2]
      exact congrArg (toConj D.Surface) (e.symm_apply_apply _)
  have hx' : SymmetricProductSpace.mk (fun i => g.symm (R (q (Fin.cast h.symm (Fin.cast h i))))) =
      (mirroredGenerator D x).1 := by
    show _ = symHomeomorph (toConj D.Surface) _ x.1
    rw [← hq, symHomeomorph_mk]
    exact congrArg _ (funext fun i => congrArg (toConj D.Surface) (e.symm_apply_apply (q i)))
  have key := hdeg.cobordisms.1 (mirroredDiagram D') (mirroredDiagram D) t' t g.symm h.symm
    (fun i => R ∘ D.upper (Fin.cast h.symm i)) n (mirroredGenerator D' y) (mirroredGenerator D x)
    θ' (fun i => R (q (Fin.cast h.symm i))) ψ' r F
    (hasTorsionChernClass_of_isRationalHomologySphere _ hY' t')
    (hasTorsionChernClass_of_isRationalHomologySphere _ hY t)
    ((mem_spinGenerators_mirrored_iff D' t' y).2 hy) ((mem_spinGenerators_mirrored_iff D t x).2 hx)
    (by show 0 < D'.genus; omega) hsame (fun i u => rfl) hx' hT' hθ' hF' hr'
  have key₀ := hdeg.cobordisms.1 D D' t t' e h c n x y θ p ψ r F
    (hasTorsionChernClass_of_isRationalHomologySphere _ hY t)
    (hasTorsionChernClass_of_isRationalHomologySphere _ hY' t') hx hy hg he hc hp hT hθ hF hr
  simp only [mirrorDefect]
  linarith

end FurtherProofs.DInvariant.FloerTheory.MirrorDegree

end
