/-
Diagrams with analytic data over the stages of the moves.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StageAnalytic
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StronglyAdmissibleCarried.Core
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.FlowSide
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr

/-!
# Diagrams over stages

A diagram with analytic data lies over a stage of the moves when its curves and its surface are
those of the stage in the manifold.  The two are then admissible for the same flavours and `Spin^c`
structures.  Every stage at a side lies under a diagram, and every diagram of a connected manifold
over a stage.

## Main definitions

* `FloerAnalysis.MOV.Stage.IsAdmissibleFor o f s A`: a stage at a side that the flavour admits.
* `HeegaardFloer.IsDiagramOverStage D A`: the diagram lies over the stage.

## Main results

* `HeegaardFloer.IsDiagramOverStage.isAdmissibleFor_iff`,
  `HeegaardFloer.IsDiagramOverStage.isAdmissible_iff`: the stage and the diagram agree.
* `HeegaardFloer.exists_isDiagramOverStage`: a diagram over each stage at a side.
* `HeegaardFloer.exists_stage_isDiagramOverStage`: a stage under each diagram.
-/

open scoped Manifold ContDiff
open Set Function Topology Canon

noncomputable section

namespace FloerAnalysis.MOV.Stage

open HeegaardFloer

variable {M : Canon.ClosedOrientedManifold 3} {A B : Stage M}
  {o : _root_.Manifold.Orientation (𝓡 3) M.carrier} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- The stage is at a side and has, for the structure `s`, the admissibility of the flavour `f`:
strong for `-` and `∞`, weak for hat and `+`. -/
def IsAdmissibleFor (o : _root_.Manifold.Orientation (𝓡 3) M.carrier) (f : Flavour)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (A : Stage M) : Prop :=
  IsSide A.side ∧
    ((-1 : ℤ) ∈ f.levels → ∀ m, IsStronglyAdmissible o (closure A.side) A.sideᶜ
      (fun i => A.map ∘ A.diagram.lower i) (fun i => A.map ∘ A.diagram.upper i)
      (A.map (A.diagram.w m)) s) ∧
    ((-1 : ℤ) ∉ f.levels → ∀ m, IsWeaklyAdmissible o (closure A.side) A.sideᶜ
      (fun i => A.map ∘ A.diagram.lower i) (fun i => A.map ∘ A.diagram.upper i)
      (A.map (A.diagram.w m)) s)

end FloerAnalysis.MOV.Stage

namespace HeegaardFloer

open FloerAnalysis FloerAnalysis.MOV

variable {M : Canon.ClosedOrientedManifold 3} {f : Flavour}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}

/-- The diagram with analytic data lies over the stage: it has its genus, handlebodies, sets of
circles and basepoint in the manifold. -/
def IsDiagramOverStage (D : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation))
    (A : Stage M) : Prop :=
  D.genus = A.diagram.genus ∧ D.lowerBody = closure A.side ∧ D.upperBody = A.sideᶜ ∧
    (range fun i => range (D.inclusion ∘ D.lower i)) =
      (range fun i => range (A.map ∘ A.diagram.lower i)) ∧
    (range fun i => range (D.inclusion ∘ D.upper i)) =
      (range fun i => range (A.map ∘ A.diagram.upper i)) ∧
    ∀ m, A.map (A.diagram.w m) = D.inclusion D.basepoint

variable {D : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)} {A : Stage M}

/-- A diagram over a stage has circles. -/
theorem IsDiagramOverStage.genus_pos (h : IsDiagramOverStage D A) : 0 < D.genus := by
  have h1 := A.diagram.d_pos
  have h2 := A.d_eq_genus_add_one_sub_one
  have h3 := h.1
  omega

/-- **A diagram and the stage under it are admitted together.** -/
theorem IsDiagramOverStage.isAdmissibleFor_iff (h : IsDiagramOverStage D A)
    (hside : IsSide A.side) :
    D.IsAdmissibleFor f s ↔ A.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation)
      f s := by
  obtain ⟨-, h1, h2, hl, hu, hw⟩ := h
  have hp := D.isDiagram.isPointed
  have hd : ∀ {n : ℕ} {c : Fin n → Circle → A.diagram.Surface},
      (Pairwise fun i j => Disjoint (range (c i)) (range (c j))) →
      Pairwise fun i j => Disjoint (range (A.map ∘ c i)) (range (A.map ∘ c j)) :=
    fun hc i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective A.placed.isEmbedding.injective (hc hij)
  have ea : ∀ i, IsEmbedding (A.map ∘ A.diagram.lower i) := fun i =>
    A.isEmbedding_map_circle (A.diagram.lower_isSmoothEmbedding i)
  have eb : ∀ i, IsEmbedding (A.map ∘ A.diagram.upper i) := fun i =>
    A.isEmbedding_map_circle (A.diagram.upper_isSmoothEmbedding i)
  obtain ⟨τ, hτ⟩ := exists_equiv_of_circles (hd A.diagram.lower_disjoint) hp.lower_disjoint hl
  obtain ⟨σ, hσ⟩ := exists_equiv_of_circles (hd A.diagram.upper_disjoint) hp.upper_disjoint hu
  obtain ⟨τ', hτ'⟩ :=
    exists_equiv_of_circles hp.lower_disjoint (hd A.diagram.lower_disjoint) hl.symm
  obtain ⟨σ', hσ'⟩ :=
    exists_equiv_of_circles hp.upper_disjoint (hd A.diagram.upper_disjoint) hu.symm
  refine ⟨fun hD => ⟨hside, fun hf m => ?_, fun hf m => ?_⟩, fun hA => ⟨fun hf => ?_, fun hf => ?_⟩⟩
  · rw [hw, ← h1, ← h2]
    exact (hD.1 hf).congr_range hp.lower_isEmbedding ea hp.upper_isEmbedding eb hτ' hσ'
  · rw [hw, ← h1, ← h2]
    exact (hD.2 hf).congr_range hp.lower_isEmbedding ea hp.upper_isEmbedding eb hτ' hσ'
  · rw [h1, h2, ← hw (Fin.cast A.k_eq_one.symm 0)]
    exact (hA.2.1 hf _).congr_range ea hp.lower_isEmbedding eb hp.upper_isEmbedding hτ hσ
  · rw [h1, h2, ← hw (Fin.cast A.k_eq_one.symm 0)]
    exact (hA.2.2 hf _).congr_range ea hp.lower_isEmbedding eb hp.upper_isEmbedding hτ hσ

/-- A diagram and the stage under it are **admissible together**. -/
theorem IsDiagramOverStage.isAdmissible_iff (h : IsDiagramOverStage D A) :
    D.IsAdmissible ↔ A.diagram.IsAdmissible := by
  obtain ⟨-, h1, h2, hl, hu, hw⟩ := h
  have hc {n m : ℕ} {c : Fin n → Circle → M.carrier} {c' : Fin m → Circle → M.carrier}
      (h : range (fun i => range (c i)) = range fun i => range (c' i)) :
      Manifold3.circleSet c = Manifold3.circleSet c' := by
    simp only [Manifold3.circleSet, ← sUnion_range, h]
  have : Nonempty (Fin A.diagram.k) := ⟨Fin.cast A.k_eq_one.symm 0⟩
  rw [PointedDiagram.IsAdmissible, ← Manifold3.isAdmissibleDiagram_image_iff A.placed.isEmbedding,
    image_univ, A.placed.range_eq, A.isOpen_side.frontier_eq, ← range_comp,
    show A.map ∘ A.diagram.w = fun _ => D.inclusion D.basepoint from funext hw, range_const,
    sdiff_eq, ← h1, ← h2]
  unfold AnalyticDiagram.IsAdmissible Manifold3.IsAdmissibleDiagram
  rw [hc hl, hc hu]

/-- Every stage at a side has a diagram with analytic data over it. -/
theorem exists_isDiagramOverStage (A : Stage M) (hA : IsSide A.side) :
    ∃ D : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation),
      IsDiagramOverStage D A := by
  obtain ⟨X, _, _, _, oX, C, d, hlev, hsm⟩ := A.exists_isSmoothDiagram hA
  obtain ⟨D, hg, hQ, -⟩ := hsm.exists_analyticDiagram_over
  have hs : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
  have hle : ∀ γ : Circle → A.diagram.Surface, (Diag.level C ∘ (d ∘ γ)) = A.map ∘ γ :=
    fun γ => funext fun u => hlev _
  have hr : ∀ c : Fin A.diagram.d → Circle → A.diagram.Surface,
      (range fun i => range (Diag.level C ∘ (d ∘ c (Fin.cast A.d_eq_genus_add_one_sub_one.symm i))))
        = range fun i => range (A.map ∘ c i) := fun c => by
    simp only [hle]
    exact (finCongr A.d_eq_genus_add_one_sub_one.symm).surjective.range_comp
      fun i => range (A.map ∘ c i)
  refine ⟨D, hg, hQ (fun _ H H' a b z => H = closure A.side ∧ H' = A.sideᶜ ∧
    (range fun i => range (a i)) = (range fun i => range (A.map ∘ A.diagram.lower i)) ∧
    (range fun i => range (b i)) = (range fun i => range (A.map ∘ A.diagram.upper i)) ∧
    ∀ m, A.map (A.diagram.w m) = z) ⟨rfl, rfl, hr _, hr _, fun m => ?_⟩⟩
  rw [hs.elim m (Fin.cast A.k_eq_one.symm 0)]
  exact (hlev _).symm

/-- A diagram with circles lies over a stage at a side. -/
theorem exists_stage_isDiagramOverStage [ConnectedSpace M.carrier]
    (D : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)) (hD : 0 < D.genus) :
    ∃ A : Stage M, IsSide A.side ∧ IsDiagramOverStage D A ∧ ∃ (P : PointedDiagram)
      (H₁ H₂ : Set M.carrier) (ι : P.Surface → M.carrier) (hk : P.k = 1)
      (hP : IsComplexHeegaardDiagram (_root_.Manifold.Orientation.ofOther M.orientation)
        P.genus P.k H₁ H₂ (fun i => ι ∘ P.lower (Fin.cast P.genus_add_k_sub_one i))
        (fun i => ι ∘ P.upper (Fin.cast P.genus_add_k_sub_one i)) (ι ∘ P.w) ι),
      A = Stage.ofDiagram hk hP := by
  have hd : 0 < D.genus + 1 - 1 := by omega
  have hc := D.isDiagram.complexStructure
  obtain ⟨hcl, -⟩ := closure_interior_fst hc.isHeegaardSplitting
  refine ⟨Stage.ofDiagram (D := AnalyticBridge.pointed D hd) rfl D.isDiagram,
    SpinClass.isSide_interior_of_diagram D.isDiagram, ⟨rfl, hcl.symm, ?_, rfl, rfl, fun _ => rfl⟩,
    _, _, _, _, rfl, D.isDiagram, rfl⟩
  show D.upperBody = (interior D.lowerBody)ᶜ
  rw [interior_fst_eq hc.isHeegaardSplitting, compl_compl]

end HeegaardFloer

end
