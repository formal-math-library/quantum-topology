/-
Carrying along an isotopy keeps strong admissibility of stages.
-/
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr
import Canon.Lemmas.HeegaardFloer.IsotopicCarried
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.StronglyAdmissibleIsotopy
import Canon.Lemmas.FurtherProofs.RationalSurgery.HeegaardFloer.ChernPairingPushforward

/-!
# Carried stages and strong admissibility

A diffeomorphism isotopic to the identity keeps the orientation and every `Spin^c` structure, so
with it the pairings of periodic domains.  So a stage carried along one is strongly admissible for
a structure when the first stage is.

## Main results

* `FloerAnalysis.MOV.Stage.IsCarried.forall_basepoint`: carrying keeps conditions on the circles.
* `FloerAnalysis.MOV.Stage.IsCarried.isStronglyAdmissibleFor`: carrying keeps the property.
-/

open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV _root_.FloerAnalysis.MOV.Stage
open FurtherProofs.RationalSurgery

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M}
  {o : Manifold.Orientation (𝓡 3) M.carrier} {s : Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- The circles of a stage are embedded in the manifold. -/
theorem isEmbedding_map_circle (A : Stage M) {γ : Circle → A.diagram.Surface}
    (hγ : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ) : IsEmbedding (A.map ∘ γ) :=
  A.placed.isEmbedding.comp hγ.isEmbedding

/-- **Carrying along an isotopy keeps conditions on the circles of a diagram in the manifold**
which isotopic diffeomorphisms keep and which see the circles only as sets. -/
theorem IsCarried.forall_basepoint {R : ∀ n : ℕ, Set M.carrier → Set M.carrier →
      (Fin n → Circle → M.carrier) → (Fin n → Circle → M.carrier) → M.carrier → Prop}
    (himage : ∀ (F : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier), Manifold.IsSmoothlyIsotopicRefl F →
      ∀ {n : ℕ} {H H' : Set M.carrier} {a b : Fin n → Circle → M.carrier} {z : M.carrier},
        R n H H' a b z → R n (F '' H) (F '' H') (fun i => F ∘ a i) (fun i => F ∘ b i) (F z))
    (hcongr : ∀ {n n' : ℕ} {H H' : Set M.carrier} {a b : Fin n → Circle → M.carrier}
        {a' b' : Fin n' → Circle → M.carrier} {z : M.carrier}, R n H H' a b z →
      (∀ i, IsEmbedding (a i)) → (∀ i, IsEmbedding (a' i)) → (∀ i, IsEmbedding (b i)) →
      (∀ i, IsEmbedding (b' i)) → ∀ {τ σ : Fin n' ≃ Fin n},
      (∀ i, range (a' i) = range (a (τ i))) → (∀ i, range (b' i) = range (b (σ i))) →
      R n' H H' a' b' z)
    (h : IsCarried A B)
    (hA : ∀ m, R _ (closure A.side) A.sideᶜ (fun i => A.map ∘ A.diagram.lower i)
      (fun i => A.map ∘ A.diagram.upper i) (A.map (A.diagram.w m))) (m : Fin B.diagram.k) :
    R _ (closure B.side) B.sideᶜ (fun i => B.map ∘ B.diagram.lower i)
      (fun i => B.map ∘ B.diagram.upper i) (B.map (B.diagram.w m)) := by
  obtain ⟨F, φ, hF, ⟨-, hl, hu, hw⟩, hside, hmap⟩ := h
  obtain ⟨x, ⟨m', rfl⟩, hx⟩ : B.diagram.w m ∈ φ '' range A.diagram.w := hw ▸ mem_range_self m
  have hS := himage F hF (hA m')
  rw [show F '' closure A.side = closure B.side by
      rw [← hside]
      exact F.toHomeomorph.image_closure _,
    show F '' A.sideᶜ = B.sideᶜ from (image_compl_eq
      F.toEquiv.bijective).trans (congrArg compl hside),
    show F (A.map (A.diagram.w m')) = B.map (B.diagram.w m) by
      rw [← hx]; exact (congrFun hmap _).symm] at hS
  have hd : ∀ {n n' : ℕ} (a : Fin n → Circle → A.diagram.Surface)
      (b : Fin n' → Circle → B.diagram.Surface),
      (range fun i => range (φ ∘ a i)) = range (range ∘ b) →
      (range fun i => range (B.map ∘ b i)) = range fun i => range (F ∘ A.map ∘ a i) := by
    intro n n' a b hab
    rw [show (fun i => range (B.map ∘ b i)) = Set.image B.map ∘ (range ∘ b) from
        funext fun i => range_comp _ _, range_comp, ← hab, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    show B.map '' range (φ ∘ a i) = range (F ∘ A.map ∘ a i)
    rw [← range_comp, ← comp_assoc, hmap, comp_assoc]
  have hdisj : ∀ (C : Stage M) {n : ℕ} {c : Fin n → Circle → C.diagram.Surface},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range (C.map ∘ c i)) (range (C.map ∘ c j)) :=
    fun C n c hc i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective C.placed.isEmbedding.injective (hc hij)
  have hdisjF : ∀ {n : ℕ} {c : Fin n → Circle → A.diagram.Surface},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range (F ∘ A.map ∘ c i)) (range (F ∘ A.map ∘ c j)) :=
    fun {n c} hc i j hij => by
      simp only [range_comp F]
      exact disjoint_image_of_injective F.injective (hdisj A hc hij)
  obtain ⟨τ, hτ⟩ := HeegaardFloer.exists_equiv_of_circles (hdisjF A.diagram.lower_disjoint)
    (hdisj B B.diagram.lower_disjoint) (hd _ _ hl)
  obtain ⟨σ, hσ⟩ := HeegaardFloer.exists_equiv_of_circles (hdisjF A.diagram.upper_disjoint)
    (hdisj B B.diagram.upper_disjoint) (hd _ _ hu)
  exact hcongr hS
    (fun i => F.toHomeomorph.isEmbedding.comp
      (A.isEmbedding_map_circle (A.diagram.lower_isSmoothEmbedding i)))
    (fun i => B.isEmbedding_map_circle (B.diagram.lower_isSmoothEmbedding i))
    (fun i => F.toHomeomorph.isEmbedding.comp
      (A.isEmbedding_map_circle (A.diagram.upper_isSmoothEmbedding i)))
    (fun i => B.isEmbedding_map_circle (B.diagram.upper_isSmoothEmbedding i)) hτ hσ

/-- A diffeomorphism smoothly isotopic to the identity preserves every orientation. -/
theorem preserves_of_isSmoothlyIsotopicRefl {F : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}
    (hF : Manifold.IsSmoothlyIsotopicRefl F) : o.Preserves o F := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hF.exists_family
  exact (show Ψ 1 = F from Diffeomorph.ext h1) ▸
    o.preserves_of_diffeomorph_family Ψ hΨ (Diffeomorph.ext h0) 1

/-- **Carrying along an isotopy keeps strong admissibility for a structure.** -/
theorem IsCarried.isStronglyAdmissibleFor (h : IsCarried A B)
    (hA : A.IsStronglyAdmissibleFor o s) : B.IsStronglyAdmissibleFor o s :=
  ⟨h.isSide hA.1, h.isAdmissible hA.2.1, h.forall_basepoint
    (R := fun _ H H' a b z => HeegaardFloer.IsStronglyAdmissible o H H' a b z s)
    (fun F hF _ _ _ _ _ _ hR =>
      hR.image F (preserves_of_isSmoothlyIsotopicRefl hF) (isCarriedBy_self_of_isotopic hF s))
    (fun hR h1 h2 h3 h4 _ _ h5 h6 => hR.congr_range h1 h2 h3 h4 h5 h6) hA.2.2⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

end
