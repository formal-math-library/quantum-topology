import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceIdentification
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BendStabilises
import Canon.Lemmas.Links2.Proofs.DiagramStage.Equiv

/-!
# Stages stabilised at a bend

In the proofs a stage is stabilised in coordinates in which the surface is bent to a fixed model
surface with a handle, and the new circles are two fixed ovals on the handle. In terms of the
embedded diagrams of the stages, such a step is described by the subsets of the manifold that are
their handlebodies and circles.

## Main definitions

* `Published2.Links.DiagramStage.IsStandardStabilisation`

## Main statements

* `Published2.Links.DiagramStage.isBendStep_iff`
-/

open Set FloerAnalysis Canon.BirthModel
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DiagramStage

open HeegaardDiagram PointedDiagram

variable {M : Canon.ClosedOrientedManifold 3}

/-- The embedded diagram `D'` is the *standard stabilisation* of `D` in some coordinates `ψ`, away
from the circles and basepoints of `D`: in these coordinates the surface of `D'` is the model
surface with a handle, and outside of them it is that of `D`; the origin lies in the region of a
basepoint; and `D'` has the basepoints and circles of `D` and besides the two ovals on the handle.
-/
def IsStandardStabilisation {o : Manifold.Orientation (𝓡 3) M.carrier}
    (D D' : EmbeddedDiagram o) : Prop :=
  ∃ ψ : OpenPartialHomeomorph M.carrier Space,
    MOV.IsBendChart ∅ D.upperBodyᶜ D'.upperBodyᶜ ψ ∧
    (∀ i, Disjoint ψ.source (range (D.inclusion ∘ D.lower i))) ∧
    (∀ i, Disjoint ψ.source (range (D.inclusion ∘ D.upper i))) ∧
    Disjoint ψ.source (range (D.inclusion ∘ D.w)) ∧
    (∃ q m, D.inclusion q = ψ.symm 0 ∧
      q ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)) ∧
    range (D'.inclusion ∘ D'.w) = range (D.inclusion ∘ D.w) ∧
    (range fun i => range (D'.inclusion ∘ D'.lower i)) =
      insert (ψ.symm '' range (BendLevel.ovalLoop 1 1))
        (range fun i => range (D.inclusion ∘ D.lower i)) ∧
    (range fun i => range (D'.inclusion ∘ D'.upper i)) =
      insert (ψ.symm '' range (BendLevel.ovalLoop (-1) 2))
        (range fun i => range (D.inclusion ∘ D.upper i))

/-- The ovals lie in the image of the coordinates of a bend. -/
theorem range_ovalLoop_subset {ψ : OpenPartialHomeomorph M.carrier Space} {K U V : Set M.carrier}
    (h : MOV.IsBendChart K U V ψ) {σ : ℝ} (hσ : σ ^ 2 = 1) (i : Fin 3) :
    range (BendLevel.ovalLoop σ i) ⊆ ψ.target :=
  range_subset_iff.2 fun u => h.2.1 (mem_closedBall_zero_iff.2
    ((norm_ovalDisc_le hσ i (u : ℂ)).trans (by norm_num)))

/-- The ovals of the manifold lie in the coordinates of a bend. -/
theorem image_ovalLoop_subset {ψ : OpenPartialHomeomorph M.carrier Space} {K U V : Set M.carrier}
    (h : MOV.IsBendChart K U V ψ) {σ : ℝ} (hσ : σ ^ 2 = 1) (i : Fin 3) :
    ψ.symm '' range (BendLevel.ovalLoop σ i) ⊆ ψ.source :=
  image_subset_iff.2 fun _ hp => ψ.map_target (range_ovalLoop_subset h hσ i hp)

/-- If a map between two surfaces in a manifold fixes the old circles, the new circles are the old
ones and the one that is not among them. -/
theorem range_circles_eq {P Q : PointedDiagram} {e : P.Surface → M.carrier}
    {e' : Q.Surface → M.carrier} {f : P.Surface → Q.Surface} {O S : Set M.carrier} {n n' : ℕ}
    {c : Fin n → Circle → P.Surface} {c' : Fin n' → Circle → Q.Surface} {a b : Fin n'}
    (hf : ∀ x, e x ∉ S → e' (f x) = e x) (hc : ∀ i, Disjoint S (range (e ∘ c i)))
    (h : range (range ∘ c') = insert (range (c' a)) (range fun i => range (f ∘ c i)))
    (hO : O ⊆ S) (hO' : O.Nonempty) (hb : range (e' ∘ c' b) = O) :
    (range fun i => range (e' ∘ c' i)) = insert O (range fun i => range (e ∘ c i)) := by
  have he : ∀ i, range (e' ∘ f ∘ c i) = range (e ∘ c i) := fun i =>
    congrArg range (funext fun u => hf _ fun hs => disjoint_left.1 (hc i) hs ⟨u, rfl⟩)
  have h1 : (range fun i => range (e' ∘ c' i)) =
      insert (range (e' ∘ c' a)) (range fun i => range (e ∘ c i)) := by
    have h2 := congrArg (image (image e')) h
    rw [image_insert_eq, ← range_comp, ← range_comp, ← range_comp] at h2
    simp only [← he]
    simpa only [Function.comp_def, ← range_comp] using h2
  rcases h1.le ⟨b, hb⟩ with h2 | ⟨i, rfl⟩
  · rw [h1, h2]
  · obtain ⟨x, hx⟩ := hO'
    exact (disjoint_left.1 (hc i) (hO hx) hx).elim

/-- A stabilisation map followed by a diffeomorphism that carries the circles to those of a third
diagram is a stabilisation map. -/
theorem isStabilisationMap_trans {P Q R : PointedDiagram} {p : P.Surface}
    {f : OpenPartialHomeomorph P.Surface Q.Surface} (h : P.IsStabilisationMap Q p f)
    {χ : Q.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R.Surface} (hχ : IsOrientationPreservingOn χ univ)
    (hl : range (fun i => range (χ ∘ Q.lower i)) = range (range ∘ R.lower))
    (hu : range (fun i => range (χ ∘ Q.upper i)) = range (range ∘ R.upper)) :
    P.IsStabilisationMap R p (f.transHomeomorph χ.toHomeomorph) := by
  obtain ⟨a, b, c, hp, hc, hs, ht, hf, hf', ho, hl', hu'⟩ := h
  obtain ⟨a', ha⟩ := hl.le ⟨a, rfl⟩
  obtain ⟨b', hb⟩ := hu.le ⟨b, rfl⟩
  have ha : range (R.lower a') = χ '' range (Q.lower a) := ha.trans (range_comp χ _)
  have hb : range (R.upper b') = χ '' range (Q.upper b) := hb.trans (range_comp χ _)
  have hins : ∀ {n n' : ℕ} {c : Fin n → Circle → P.Surface} {c' : Fin n' → Circle → Q.Surface}
      {O : Set Q.Surface}, range (range ∘ c') = insert O (range fun i => range (f ∘ c i)) →
      range (fun i => range (χ ∘ c' i)) =
        insert (χ '' O) (range fun i => range (f.transHomeomorph χ.toHomeomorph ∘ c i)) :=
    fun {n n' c c' O} h => by
      have h2 := congrArg (image (image χ)) h
      rw [image_insert_eq, ← range_comp, ← range_comp] at h2
      simp only [Function.comp_def, ← range_comp] at h2
      exact h2
  refine ⟨a', b', χ c, hp, ?_, hs, ?_, χ.contMDiff.comp_contMDiffOn hf,
    hf'.comp χ.symm.contMDiff.contMDiffOn fun x hx => hx, fun x hx => ?_, ?_, ?_⟩
  · rw [ha, hb, ← image_inter (f := χ) χ.injective, hc, image_singleton]
  · rw [ha, hb, ← image_union, ← image_compl_eq (f := χ) χ.bijective, ← ht]
    exact (χ.toHomeomorph.image_eq_preimage_symm f.target).symm
  · show 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (χ ∘ f) x : ℂ →L[ℝ] ℂ).det
    rw [det_mfderiv_comp (χ.contMDiff.mdifferentiable (by simp) _)
      ((hf.contMDiffAt (f.open_source.mem_nhds hx)).mdifferentiableAt (by simp))]
    exact mul_pos (hχ _ (mem_univ _)) (ho x hx)
  · rw [← hl, ha, hins hl']
  · rw [← hu, hb, hins hu']

variable {A B : MOV.Stage M}

/-- **Stages stabilised at a bend.** A stage arises from another one by a bend exactly when its
embedded diagram is a standard stabilisation of that of the other one. -/
theorem isBendStep_iff [ConnectedSpace M.carrier] (hA : MOV.IsSide A.side)
    (hB : MOV.IsSide B.side) :
    MOV.Stage.IsBendStep A B ↔ IsStandardStabilisation (ofStage A hA) (ofStage B hB) := by
  unfold IsStandardStabilisation
  constructor
  · rintro ⟨ψ, q, f, hψ, hq, hl, hu, hw, ⟨m, hm⟩, -, ⟨a, b, c, -, -, -, -, -, -, -, hl', hu'⟩, hwf,
      hfix, a', b', ha, hb⟩
    have hf : ∀ x, A.map x ∉ ψ.source → B.map (f x) = A.map x := fun x hx =>
      (hfix x fun h => (hx h).elim).2
    refine ⟨ψ, by simpa only [ofStage, compl_compl] using hψ, hl, hu, hw, ⟨q, m, hq, hm⟩, ?_,
      range_circles_eq hf hl hl' (image_ovalLoop_subset hψ (by norm_num) 1)
        ((range_nonempty _).image _) ha,
      range_circles_eq hf hu hu' (image_ovalLoop_subset hψ (by norm_num) 2)
        ((range_nonempty _).image _) hb⟩
    show range (B.map ∘ B.diagram.w) = range (A.map ∘ A.diagram.w)
    rw [range_comp, hwf, ← range_comp, ← range_comp]
    exact congrArg range (funext fun i => hf _ fun hs => disjoint_left.1 hw hs ⟨i, rfl⟩)
  · rintro ⟨ψ, hψ, hl, hu, hw, ⟨q, m, hq, hm⟩, hw', hl', hu'⟩
    simp only [ofStage, compl_compl] at hψ hl hu hw hq hw' hl' hu'
    obtain ⟨N, hN⟩ := hA
    obtain ⟨Q, e, q', f, hq', -, hQ, -, hf, hfw, hfix, a, b, ha, hb⟩ := MOV.exists_stabilisation
      (z := ∅) hN hψ A.placed hl hu (by rwa [union_empty, ← range_comp])
    obtain rfl : q' = q := A.placed.isEmbedding.injective (hq'.trans hq.symm)
    obtain ⟨χ, hχ, hmap⟩ := Link.exists_identification_of_isSide hB hQ B.placed
    have hinj := B.placed.isEmbedding.injective.image_injective
    have hmap' : B.map ∘ χ = e := funext hmap
    have hfix' : ∀ x, A.map x ∉ ψ.source → e (f x) = A.map x := fun x hx =>
      (hfix x fun h => (hx h).elim).2
    -- the diffeomorphism carries the circles of the model to those of the stage
    have hcirc : ∀ {n n' : ℕ} {c : Fin n → Circle → Q.Surface}
        {c' : Fin n' → Circle → B.diagram.Surface},
        (range fun i => range (e ∘ c i)) = (range fun i => range (B.map ∘ c' i)) →
        range (fun i => range (χ ∘ c i)) = range (range ∘ c') := fun {n n' c c'} h => by
      refine hinj.image_injective ?_
      rw [← range_comp, ← range_comp]
      simpa only [Function.comp_def, ← range_comp, ← hmap] using h
    obtain ⟨a₁, b₁, -, -, -, -, -, -, -, -, hlQ, huQ⟩ := id hf
    have hl₁ := hcirc ((range_circles_eq hfix' hl hlQ (image_ovalLoop_subset hψ (by norm_num) 1)
      ((range_nonempty _).image _) ha).trans hl'.symm)
    have hu₁ := hcirc ((range_circles_eq hfix' hu huQ (image_ovalLoop_subset hψ (by norm_num) 2)
      ((range_nonempty _).image _) hb).trans hu'.symm)
    have hst := isStabilisationMap_trans hf hχ hl₁ hu₁
    have hwB : range B.diagram.w = f.transHomeomorph χ.toHomeomorph '' range A.diagram.w := by
      refine hinj ?_
      rw [← range_comp, hw', ← range_comp, ← range_comp]
      exact congrArg range (funext fun i => ((hmap _).trans
        (hfix' _ fun hs => disjoint_left.1 hw hs ⟨i, rfl⟩)).symm)
    refine ⟨ψ, q', f.transHomeomorph χ.toHomeomorph, hψ, hq, hl, hu, hw, ⟨m, hm⟩,
      (isStabilisationAt_iff _ _ _ _).2 ⟨_, hst, fun h => h, hwB.symm, image_empty _⟩, hst, hwB,
      fun x hx => ⟨(hfix x hx).1, (hmap _).trans (hfix x hx).2⟩, ?_⟩
    obtain ⟨i, hi⟩ := hl'.ge (mem_insert _ _)
    obtain ⟨j, hj⟩ := hu'.ge (mem_insert _ _)
    exact ⟨i, j, hi, hj⟩

end Published2.Links.DiagramStage
