import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.Matching
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Invariance.Proofs.StageChain
import Canon.Lemmas.Topology.CircleLog

/-!
# One step, by its kind

A diagram carried along an isotopy has the same complexes and systems of orientations, the same
generators of every structure and, a character into the units of the integers being one on
exponentials, the same differences of systems.  So a step is matched once the changes of the
analytic data over one stage, the circle steps and the stabilisations at bends are.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.monoidHom_comp_isotopic`: characters do not see
  isotopies.
* `FurtherProofs.DInvariant.HeegaardFloer.haveMatchedHomologies_of_pushforward_target`: a carried
  second diagram.
* `FurtherProofs.DInvariant.HeegaardFloer.haveMatchedHomologies_of_isStageStep`: the reduction to
  three kinds of steps. -/

open scoped Manifold ContDiff Polynomial

open Set Function FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.MOV

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

open FurtherProofs.DInvariant

/-- A character into the units of the integers is one on exponentials, which are squares. -/
theorem monoidHom_eq_one_of_exp {X : Type*} [TopologicalSpace X] (δ : C(X, Circle) →* ℤˣ)
    (θ : C(X, Circle)) {l : X → ℝ} (hl : Continuous l) (h : ∀ x, θ x = Circle.exp (l x)) :
    δ θ = 1 := by
  let r : C(X, Circle) := ⟨fun x => Circle.exp (l x / 2), by fun_prop⟩
  have e : θ = r * r := ContinuousMap.ext fun x => by
    rw [h x, ContinuousMap.mul_apply]
    show _ = Circle.exp (l x / 2) * Circle.exp (l x / 2)
    rw [← Circle.exp_add, add_halves]
  rw [e, map_mul, Int.units_mul_self]

variable {M : Canon.ClosedOrientedManifold 3}

/-- **Characters do not see isotopies**: a map to the circle and its pull-back by the end of an
isotopy differ by an exponential. -/
theorem monoidHom_comp_isotopic (δ : C(M.carrier, Circle) →* ℤˣ)
    {F : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier} (hF : _root_.Manifold.IsSmoothlyIsotopicRefl F) :
    δ.comp (ContinuousMap.compMonoidHom' ⟨F, F.continuous⟩) = δ := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hF.exists_family
  ext θ : 1
  set q : unitInterval × M.carrier → ℂ := fun p =>
    (θ (Ψ p.1 p.2) : ℂ) / (θ p.2 : ℂ) with hq
  have hqc : Continuous q := by
    refine Continuous.div ?_ (by fun_prop) fun p => Circle.coe_ne_zero _
    exact continuous_subtype_val.comp (θ.continuous.comp (hΨ.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
  obtain ⟨l, hl, hle⟩ := CircleLog.exists_log_of_homotopy q hqc
    (fun p => div_ne_zero (Circle.coe_ne_zero _) (Circle.coe_ne_zero _)) (fun _ => 0)
    continuous_const fun x => by
      simp [hq, h0]
  have key : δ (θ.comp ⟨F, F.continuous⟩ * θ⁻¹) = 1 := by
    refine monoidHom_eq_one_of_exp δ _ (l := fun x => (l x).im) (Complex.continuous_im.comp hl)
      fun x => Subtype.ext ?_
    have hx : Complex.exp (l x) = (θ (F x) : ℂ) / (θ x : ℂ) := by
      rw [hle x, hq]
      simp [h1]
    have hre : (l x).re = 0 := by
      have := congrArg (fun z : ℂ => ‖z‖) hx
      simpa [Complex.norm_exp, Circle.norm_coe] using this
    rw [Circle.coe_exp, show ((l x).im : ℂ) * Complex.I = l x from
      Complex.ext (by simp [hre]) (by simp), hx]
    simp [div_eq_mul_inv]
  rw [map_mul, map_inv, mul_inv_eq_one] at key
  exact key

variable {f : Flavour} {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {X Y : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)}
  {F : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier}

/-- A diagram carried along an isotopy may stand in for the diagram as the source of a matching. -/
theorem haveMatchedHomologies_of_pushforward_source (hF : _root_.Manifold.IsSmoothlyIsotopicRefl F)
    (h : HaveMatchedHomologies
      (pushforwardDiagram X F (MOV.Stage.preserves_of_isSmoothlyIsotopicRefl hF)) Y f s) :
    HaveMatchedHomologies X Y f s := by
  obtain ⟨m, hm, hiso⟩ := h
  rw [spinGenerators_pushforwardDiagram X F (MOV.Stage.preserves_of_isSmoothlyIsotopicRefl hF)
    (isCarriedBy_self_of_isotopic hF s)] at hm hiso
  exact ⟨m, fun hX hY or or₂ δ hd => hm hX hY or or₂ δ (monoidHom_comp_isotopic δ hF ▸
    hasOrientationDifference_pushforwardDiagram F
      (MOV.Stage.preserves_of_isSmoothlyIsotopicRefl hF) hd), hiso⟩

/-- **A diagram carried along an isotopy may stand in for the diagram as the target of a
matching.** -/
theorem haveMatchedHomologies_of_pushforward_target (hF : _root_.Manifold.IsSmoothlyIsotopicRefl F)
    (h : HaveMatchedHomologies X
      (pushforwardDiagram Y F (MOV.Stage.preserves_of_isSmoothlyIsotopicRefl hF)) f s) :
    HaveMatchedHomologies X Y f s := by
  obtain ⟨m, hm, hiso⟩ := h
  rw [spinGenerators_pushforwardDiagram Y F (MOV.Stage.preserves_of_isSmoothlyIsotopicRefl hF)
    (isCarriedBy_self_of_isotopic hF s)] at hm hiso
  refine ⟨m, fun hX hY or or₂ δ hd => ?_, hiso⟩
  refine (hasOrientationDifference_pushforwardDiagram_iff F
    (MOV.Stage.preserves_of_isSmoothlyIsotopicRefl hF)).1 ?_
  rw [monoidHom_comp_isotopic δ hF]
  exact hm hX hY or or₂ δ hd

/-- A diagram over a stage, carried, lies over the carried stage. -/
theorem IsDiagramOverStage.pushforward {A B : MOV.Stage M} (h : IsDiagramOverStage X A)
    {φ : A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B.diagram.Surface}
    (hF : _root_.Manifold.IsSmoothlyIsotopicRefl F)
    (hφ : A.diagram.IsPointedDiffeomorphism B.diagram φ) (hside : F '' A.side = B.side)
    (hmap : B.map ∘ φ = F ∘ A.map) :
    IsDiagramOverStage (pushforwardDiagram X F (MOV.Stage.preserves_of_isSmoothlyIsotopicRefl hF))
      B := by
  obtain ⟨hgX, h1, h2, hl, hu, hw⟩ := h
  obtain ⟨-, hl', hu', hw'⟩ := hφ
  have hg : A.diagram.genus = B.diagram.genus := by
    have hd : Pairwise fun i j => Disjoint (range (φ ∘ A.diagram.lower i))
        (range (φ ∘ A.diagram.lower j)) := fun i j hij => by
      show Disjoint (range (φ ∘ A.diagram.lower i)) (range (φ ∘ A.diagram.lower j))
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective φ.injective (A.diagram.lower_disjoint hij)
    obtain ⟨τ, -⟩ := exists_equiv_of_circles hd B.diagram.lower_disjoint hl'.symm
    have h1 := Fin.equiv_iff_eq.1 ⟨τ⟩
    have h2 := A.d_eq_genus_add_one_sub_one
    have h3 := B.d_eq_genus_add_one_sub_one
    omega
  have push : ∀ {n : ℕ} (a : Fin n → Circle → A.diagram.Surface)
      (b : Fin B.diagram.d → Circle → B.diagram.Surface)
      (c : Fin (X.genus + 1 - 1) → Circle → X.Surface),
      (range fun i => range (φ ∘ a i)) = range (range ∘ b) →
      (range fun i => range (X.inclusion ∘ c i)) = (range fun i => range (A.map ∘ a i)) →
      (range fun i => range ((F ∘ X.inclusion) ∘ c i)) = range fun i => range (B.map ∘ b i) := by
    intro n a b c hab hc
    calc (range fun i => range ((F ∘ X.inclusion) ∘ c i))
        = image F '' range (fun i => range (X.inclusion ∘ c i)) := by
          rw [← range_comp]
          exact congrArg range (funext fun i => range_comp F _)
      _ = image F '' range (fun i => range (A.map ∘ a i)) := by rw [hc]
      _ = image B.map '' range (fun i => range (φ ∘ a i)) := by
          rw [← range_comp, ← range_comp]
          refine congrArg range (funext fun i => ?_)
          show F '' range (A.map ∘ a i) = B.map '' range (φ ∘ a i)
          rw [← range_comp, ← range_comp, ← comp_assoc, ← comp_assoc, hmap]
      _ = range fun i => range (B.map ∘ b i) := by
          rw [hab, ← range_comp]
          exact congrArg range (funext fun i => (range_comp B.map _).symm)
  refine ⟨hgX.trans hg, ?_, ?_, push _ _ _ hl' hl, push _ _ _ hu' hu, fun m => ?_⟩
  · show F '' X.lowerBody = closure B.side
    rw [h1, ← hside]
    exact F.toHomeomorph.image_closure _
  · show F '' X.upperBody = B.sideᶜ
    rw [h2, ← hside]
    exact image_compl_eq F.toEquiv.bijective
  · obtain ⟨x, ⟨m', rfl⟩, hx⟩ : B.diagram.w m ∈ φ '' range A.diagram.w := hw' ▸ mem_range_self m
    rw [← hx]
    exact (congrFun hmap _).trans (congrArg F (hw m'))

/-- **A step is matched once the three kinds are**: two diagrams over one stage, circle steps and
stabilisations at bends, the latter two in both orders. -/
theorem haveMatchedHomologies_of_isStageStep
    (hsame : ∀ (X Y : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation))
      (A : MOV.Stage M), X.IsAdmissibleFor f s → Y.IsAdmissibleFor f s → IsDiagramOverStage X A →
        IsDiagramOverStage Y A → HaveMatchedHomologies X Y f s)
    (hcircle : ∀ (X Y : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation))
      (A B : MOV.Stage M), X.IsAdmissibleFor f s → Y.IsAdmissibleFor f s → IsDiagramOverStage X A →
        IsDiagramOverStage Y B → MOV.Stage.IsCircleStep A B →
          HaveMatchedHomologies X Y f s ∧ HaveMatchedHomologies Y X f s)
    (hbend : ∀ (X Y : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation))
      (A B : MOV.Stage M), X.IsAdmissibleFor f s → Y.IsAdmissibleFor f s → IsDiagramOverStage X A →
        IsDiagramOverStage Y B → MOV.Stage.IsBendStep A B →
        A.IsStronglyAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) s →
        B.IsStronglyAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) s →
          HaveMatchedHomologies X Y f s ∧ HaveMatchedHomologies Y X f s)
    (h : IsStageStep M f s X Y) : HaveMatchedHomologies X Y f s := by
  obtain ⟨hX, hY, A, B, hA, hB, hs⟩ := h
  rcases hs with (hc | hc | hc) | (hc | hc | hc)
  · obtain ⟨F, φ, hF, hφ, hside, hmap⟩ := hc
    exact haveMatchedHomologies_of_pushforward_source hF (hsame _ _ B
      (isAdmissibleFor_pushforwardDiagram hX F _ (isCarriedBy_self_of_isotopic hF s)) hY
      (hA.pushforward hF hφ hside hmap) hB)
  · exact (hcircle X Y A B hX hY hA hB hc).1
  · exact (hbend X Y A B hX hY hA hB hc.1 hc.2.1 hc.2.2).1
  · obtain ⟨F, φ, hF, hφ, hside, hmap⟩ := hc
    exact haveMatchedHomologies_of_pushforward_target hF (hsame _ _ A hX
      (isAdmissibleFor_pushforwardDiagram hY F _ (isCarriedBy_self_of_isotopic hF s))
      hA (hB.pushforward hF hφ hside hmap))
  · exact (hcircle Y X B A hY hX hB hA hc).2
  · exact (hbend Y X B A hY hX hB hA hc.1 hc.2.1 hc.2.2).2

end FurtherProofs.DInvariant.HeegaardFloer

end
