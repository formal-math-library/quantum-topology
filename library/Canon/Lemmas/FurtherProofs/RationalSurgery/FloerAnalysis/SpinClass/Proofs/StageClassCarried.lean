/-
The generators of a Spin^c structure on stages carried along isotopies.
-/
import Canon.Lemmas.HeegaardFloer.SpinClassIsotopy
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.BendStage

/-!
# Carrying the class sets

The class of a tuple depends on the circles only as sets and not on their numbering.  So the set
of a class on a stage may be read with any numbering, and a stage carried by a diffeomorphism
isotopic to the identity, which carries each class to itself, has the image set.

## Main results

* `FloerAnalysis.SpinClass.isGeneratorSpinClass_of_range_eq`: other numberings.
* `FloerAnalysis.MOV.Stage.mem_spinSet_iff_of_range_eq`: reading the set with other numberings.
* `FloerAnalysis.MOV.Stage.IsCarried.exists_isImageSet_spinSet`: carried stages.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.IsGeneratorSpinClass SymmetricProductSpace Canon

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g g' : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
  {α' β' : Fin g' → Circle → M} {z : M} {x : Fin g → M} {x' : Fin g' → M}
  {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- **The numberings do not matter**: the same sets of circles and of points give the same
class. -/
theorem isGeneratorSpinClass_of_range_eq (σ τ π : Fin g' ≃ Fin g)
    (hα : ∀ i, range (α' i) = range (α (σ i))) (hβ : ∀ j, range (β' j) = range (β (τ j)))
    (hx : ∀ k, x' k = x (π k)) (h : IsGeneratorSpinClass H₁ H₂ α β z x s) :
    IsGeneratorSpinClass H₁ H₂ α' β' z x' s := by
  obtain ⟨w, ⟨hws, a₀, b₀, a, b, f, c, ha, hb, hai, hbi, ha₀, hb₀, hZ, ⟨hs0, hs1, hs2, hs3⟩,
    hf, hinc, hlev, hαw, hβw⟩, B₀, B, γ₀, γ, hB₀, hB, hd₀, hd, hγ₀, hγ, v, hv, hvw, hvs⟩ := h
  refine ⟨w, ⟨hws, a₀, b₀, a ∘ σ, b ∘ τ, f, c, ?_, ?_, hai.comp σ.injective, hbi.comp τ.injective,
    ?_, ?_, fun q => ?_, ⟨hs0, fun i => hs1 _, fun j => hs2 _, hs3⟩, hf, hinc, hlev,
    fun i => (hα i).trans (hαw _), fun j => (hβ j).trans (hβw _)⟩, B₀, B ∘ π, γ₀, γ ∘ π, hB₀,
    fun k => hB _, fun k => hd₀ _, fun k l hkl => hd (π.injective.ne hkl), hγ₀,
    fun k => ⟨(hγ _).1, ((hγ _).2.1).trans (hx k).symm, (hγ _).2.2⟩, v, hv, fun q hq => hvw q ?_,
    hvs⟩
  · rwa [σ.surjective.range_comp]
  · rwa [τ.surjective.range_comp]
  · rwa [σ.surjective.range_comp]
  · rwa [τ.surjective.range_comp]
  · rw [σ.surjective.range_comp, τ.surjective.range_comp]
    exact hZ q
  · simp only [comp_apply] at hq
    rwa [π.surjective.iUnion_comp] at hq

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV _root_.FloerAnalysis.MOV.Stage
open FurtherProofs.RationalSurgery

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- Membership in the set of a class is read at any numbering of the points. -/
theorem mem_spinSet_iff {x : A.diagram.Generator} {p : Fin A.diagram.d → A.diagram.Surface}
    (hp : SymmetricProductSpace.mk p = x.1) :
    x ∈ A.spinSet s ↔ IsGeneratorSpinClass (closure A.side) A.sideᶜ
      (fun i => A.map ∘ A.diagram.lower i) (fun i => A.map ∘ A.diagram.upper i)
      (A.map (A.diagram.w (Fin.cast A.k_eq_one.symm 0))) (A.map ∘ p) s := by
  refine ⟨fun ⟨q, hq, h⟩ => ?_, fun h => ⟨p, hp, h⟩⟩
  obtain ⟨π, rfl⟩ := (mk_eq_mk_iff q p).1 (hq.trans hp.symm)
  exact SpinClass.isGeneratorSpinClass_comp_perm π h

/-- Membership in the set of a class is read at any numbering of the same circles and points. -/
theorem mem_spinSet_iff_of_range_eq {x : A.diagram.Generator}
    {p : Fin A.diagram.d → A.diagram.Surface} (hp : SymmetricProductSpace.mk p = x.1) {g : ℕ}
    {α β : Fin g → Circle → M.carrier} {y : Fin g → M.carrier} (σ τ π : Fin A.diagram.d ≃ Fin g)
    (hα : ∀ i, range (A.map ∘ A.diagram.lower i) = range (α (σ i)))
    (hβ : ∀ j, range (A.map ∘ A.diagram.upper j) = range (β (τ j)))
    (hy : ∀ k, A.map (p k) = y (π k)) (m : Fin A.diagram.k) :
    x ∈ A.spinSet s ↔
      IsGeneratorSpinClass (closure A.side) A.sideᶜ α β (A.map (A.diagram.w m)) y s := by
  have : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
  rw [mem_spinSet_iff hp, Subsingleton.elim m (Fin.cast A.k_eq_one.symm 0)]
  refine ⟨SpinClass.isGeneratorSpinClass_of_range_eq σ.symm τ.symm π.symm (fun i => ?_)
      (fun j => ?_) (fun k => ?_),
    SpinClass.isGeneratorSpinClass_of_range_eq σ τ π hα hβ hy⟩
  · rw [hα, σ.apply_symm_apply]
  · rw [hβ, τ.apply_symm_apply]
  · rw [comp_apply, hy, π.apply_symm_apply]

/-- **Carried stages have the image sets.** -/
theorem IsCarried.exists_isImageSet_spinSet (h : IsCarried A B) :
    ∃ φ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B.diagram.Surface,
      A.diagram.IsPointedDiffeomorphism B.diagram φ ∧
        ∀ s, FlavourLevels.IsImageSet φ (A.spinSet s) (B.spinSet s) := by
  obtain ⟨F, φ, hF, hφ, hside, hmap⟩ := h
  refine ⟨φ, hφ, fun s hd x y q hx hy => ?_⟩
  obtain ⟨-, hl, hu, hw⟩ := hφ
  have hnum : ∀ (a : Fin A.diagram.d → Circle → A.diagram.Surface)
      (a' : Fin B.diagram.d → Circle → B.diagram.Surface),
      (Pairwise fun i j => Disjoint (range (a i)) (range (a j))) →
      (Pairwise fun i j => Disjoint (range (a' i)) (range (a' j))) →
      (range fun i => range (φ ∘ a i)) = range (range ∘ a') →
      ∃ σ : Fin B.diagram.d ≃ Fin A.diagram.d,
        ∀ i, range (B.map ∘ a' i) = range (F ∘ A.map ∘ a (σ i)) := by
    intro a a' had had' ha
    obtain ⟨σ, hσ⟩ := FloerAnalysis.Transport.exists_equiv_of_range_eq
      (f := fun i => range (φ ∘ a i)) (f' := range ∘ a') (fun i j e => by
        simp only [range_comp φ] at e
        exact FloerAnalysis.Transport.injective_range_of_disjoint had
          (φ.injective.image_injective e))
      (FloerAnalysis.Transport.injective_range_of_disjoint had') ha
    refine ⟨σ, fun i => ?_⟩
    rw [range_comp B.map, show range (a' i) = range (φ ∘ a (σ i)) from hσ i, ← range_comp,
      ← comp_assoc, hmap, comp_assoc]
  obtain ⟨σ, hσ⟩ := hnum _ _ A.diagram.lower_disjoint B.diagram.lower_disjoint hl
  obtain ⟨τ, hτ⟩ := hnum _ _ A.diagram.upper_disjoint B.diagram.upper_disjoint hu
  have hcl : F '' closure A.side = closure B.side := by
    rw [← hside]
    exact F.toHomeomorph.image_closure _
  have hco : F '' A.sideᶜ = B.sideᶜ := by
    rw [← hside]
    exact image_compl_eq ⟨injective_coe F, surjective_coe F⟩
  set m := Fin.cast A.k_eq_one.symm 0
  obtain ⟨m', hm'⟩ : φ (A.diagram.w m) ∈ range B.diagram.w :=
    hw ▸ mem_image_of_mem _ (mem_range_self m)
  rw [mem_spinSet_iff hx.symm, mem_spinSet_iff_of_range_eq (y := F ∘ A.map ∘ q) hy.symm σ τ
      (finCongr hd) (α := fun i => F ∘ A.map ∘ A.diagram.lower i)
      (β := fun i => F ∘ A.map ∘ A.diagram.upper i) hσ hτ (fun k => congrFun hmap _) m', hm',
    show B.map (φ (A.diagram.w m)) = F (A.map (A.diagram.w m)) from congrFun hmap _, ← hcl, ← hco]
  exact (isGeneratorSpinClass_image_iff F (isCarriedBy_self_of_isSmoothlyIsotopicRefl hF s)).symm

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage
