/-
Admissible diagrams of one manifold are joined by moves through admissible diagrams.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AnalyticDiagramExists
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.AdmissibleWeights
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.ArcPlacedOfKnotDiagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.StageAnalytic
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.StronglyAdmissibleInvariant

/-!
# A chain of diagrams between two admissible ones

Two diagrams of a connected manifold that a flavour admits for a `Spin^c` structure are the ends
of a chain of diagrams with analytic data, all admitted, in which two neighbours lie over stages
one move apart (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Proposition 7.2).  Strong admissibility is invariant and implies the
admissibility of each flavour, so the stages in between can be taken to have it.  The first and
last moves are isotopies and moves of circles, so both stages of every stabilisation have it.

## Main definitions

* `FloerAnalysis.MOV.Stage.IsAdmissibleFor o f s A`: a stage at a side that the flavour admits.
* `FloerAnalysis.MOV.Stage.IsStrongStep o s A B`: a move whose stabilisations are strongly
  admissible.
* `HeegaardFloer.IsDiagramOverStage D A`: the diagram lies over the stage.
* `HeegaardFloer.IsStageStep M f s D D'`: admitted diagrams over stages one move apart.

## Main results

* `HeegaardFloer.IsDiagramOverStage.isAdmissibleFor_iff`: the stage and the diagram agree.
* `HeegaardFloer.reflTransGen_isStageStep`: the chain.
-/

open scoped Manifold ContDiff
open Set Function Topology Canon

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV _root_.FloerAnalysis.MOV.Stage
open FurtherProofs.RationalSurgery
open _root_.HeegaardFloer FurtherProofs.RationalSurgery.HeegaardFloer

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

/-- Strong admissibility gives the admissibility of every flavour. -/
theorem IsStronglyAdmissibleFor.isAdmissibleFor (h : A.IsStronglyAdmissibleFor o s)
    (f : Flavour) : A.IsAdmissibleFor o f s := by
  refine ⟨h.1, fun _ => h.2.2, fun _ m => ?_⟩
  have hs : Subsingleton (Fin A.diagram.k) := by rw [A.k_eq_one]; infer_instance
  refine SpinAdmissible.isWeaklyAdmissible_of_isAdmissibleDiagram ?_ s
  have key := (Manifold3.isAdmissibleDiagram_image_iff A.placed.isEmbedding (S := univ)
    (b := range A.diagram.w) (α := A.diagram.lower) (β := A.diagram.upper)).2 h.2.1
  rwa [image_univ, A.placed.range_eq, A.isOpen_side.frontier_eq,
    show range A.diagram.w = {A.diagram.w m} from Subset.antisymm
      (range_subset_iff.2 fun m' => congrArg A.diagram.w (hs.elim m' m))
      (singleton_subset_iff.2 (mem_range_self _)), image_singleton] at key

/-- Carrying along an isotopy keeps the admissibility of each flavour. -/
theorem IsCarried.isAdmissibleFor (h : IsCarried A B) (hA : A.IsAdmissibleFor o f s) :
    B.IsAdmissibleFor o f s := by
  refine ⟨h.isSide hA.1, fun hf => h.forall_basepoint
    (R := fun _ H H' a b z => IsStronglyAdmissible o H H' a b z s)
    (fun F hF _ _ _ _ _ _ hR =>
      hR.image F (preserves_of_isSmoothlyIsotopicRefl hF) (isCarriedBy_self_of_isotopic hF s))
    (fun hR h1 h2 h3 h4 _ _ h5 h6 => hR.congr_range h1 h2 h3 h4 h5 h6) (hA.2.1 hf),
    fun hf => h.forall_basepoint
    (R := fun _ H H' a b z => IsWeaklyAdmissible o H H' a b z s)
    (fun F hF _ _ _ _ _ _ hR =>
      hR.image F (preserves_of_isSmoothlyIsotopicRefl hF) (isCarriedBy_self_of_isotopic hF s))
    (fun hR h1 h2 h3 h4 _ _ h5 h6 => hR.congr_range h1 h2 h3 h4 h5 h6) (hA.2.2 hf)⟩

/-- One move forwards, both stages strongly admissible for the structure if it stabilises. -/
def IsStrongElementaryStep (o : _root_.Manifold.Orientation (𝓡 3) M.carrier)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (A B : Stage M) : Prop :=
  IsCarried A B ∨ IsCircleStep A B ∨
    (IsBendStep A B ∧ A.IsStronglyAdmissibleFor o s ∧ B.IsStronglyAdmissibleFor o s)

/-- One move in either direction, both stages strongly admissible if it stabilises. -/
def IsStrongStep (o : _root_.Manifold.Orientation (𝓡 3) M.carrier)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (A B : Stage M) : Prop :=
  IsStrongElementaryStep o s A B ∨ IsStrongElementaryStep o s B A

/-- Moves between strongly admissible stages are such moves. -/
theorem IsStep.isStrongStep (h : IsStep A B) (hA : A.IsStronglyAdmissibleFor o s)
    (hB : B.IsStronglyAdmissibleFor o s) : IsStrongStep o s A B :=
  h.imp (fun h => h.imp_right (Or.imp_right fun h => ⟨h, hA, hB⟩))
    fun h => h.imp_right (Or.imp_right fun h => ⟨h, hB, hA⟩)

/-- A stage is one step from itself. -/
theorem isStrongStep_self (A : Stage M) : IsStrongStep o s A A :=
  .inl (.inl ⟨Diffeomorph.refl (𝓡 3) M.carrier ∞,
    Diffeomorph.refl 𝓘(ℝ, ℂ) A.diagram.Surface ∞, _root_.Manifold.IsSmoothlyIsotopicRefl.refl,
    ⟨isOrientationPreservingOn_refl A.diagram, rfl, rfl, image_id _⟩, image_id _, rfl⟩)

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

namespace FurtherProofs.RationalSurgery.HeegaardFloer

open _root_.HeegaardFloer
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis _root_.FloerAnalysis.MOV
  FurtherProofs.RationalSurgery.FloerAnalysis.MOV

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

/-- Two diagrams which the flavour admits for the structure, over stages one move apart, strongly
admissible ones if it is a stabilisation. -/
def IsStageStep (M : Canon.ClosedOrientedManifold 3) (f : Flavour)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier)
    (D D' : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)) : Prop :=
  D.IsAdmissibleFor f s ∧ D'.IsAdmissibleFor f s ∧
    ∃ A B : Stage M, IsDiagramOverStage D A ∧ IsDiagramOverStage D' B ∧
      Stage.IsStrongStep (_root_.Manifold.Orientation.ofOther M.orientation) s A B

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
    BP.isSide_interior_fst hc.isHeegaardSplitting hc.contMDiff hc.isEmbedding
      hc.injective_mfderiv hc.range_eq, ⟨rfl, hcl.symm, ?_, rfl, rfl, fun _ => rfl⟩,
    _, _, _, _, rfl, D.isDiagram, rfl⟩
  show D.upperBody = (interior D.lowerBody)ᶜ
  rw [interior_fst_eq hc.isHeegaardSplitting, compl_compl]

/-- **Admitted diagrams of a connected manifold are joined by a chain of admitted diagrams over
stages one move apart.** -/
theorem reflTransGen_isStageStep [ConnectedSpace M.carrier]
    {D D' : AnalyticDiagram (_root_.Manifold.Orientation.ofOther M.orientation)}
    (hg : 0 < D.genus) (hg' : 0 < D'.genus) (hD : D.IsAdmissibleFor f s)
    (hD' : D'.IsAdmissibleFor f s) : Relation.ReflTransGen (IsStageStep M f s) D D' := by
  obtain ⟨A, hA, hDA, P, H₁, H₂, ι, hk, hP, rfl⟩ := exists_stage_isDiagramOverStage D hg
  obtain ⟨B, hB, hDB, P', H₁', H₂', ι', hk', hP', rfl⟩ := exists_stage_isDiagramOverStage D' hg'
  obtain ⟨-, hchain⟩ := (Stage.isInvariant_isStronglyAdmissibleFor
    (_root_.Manifold.Orientation.ofOther M.orientation) s).areJoinedBy_ofDiagram
    (r := Stage.IsStrongStep (_root_.Manifold.Orientation.ofOther M.orientation) s)
    (fun _ _ h => .inl (h.imp_right .inl)) (fun _ _ => Or.symm)
    (fun _ _ h hX hY => h.isStrongStep hX hY) (fun _ h => h.isAdmissibleFor f)
    (fun h h' => h.isAdmissibleFor h') hk hP hk' hP'
    ((hDA.isAdmissibleFor_iff hA).1 hD) ((hDB.isAdmissibleFor_iff hB).1 hD')
  -- every admitted diagram over the last stage is reached
  suffices key : ∀ C, Relation.ReflTransGen (fun X Y =>
      Stage.IsStrongStep (_root_.Manifold.Orientation.ofOther M.orientation) s X Y ∧
      Y.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s)
      (Stage.ofDiagram hk hP) C → IsSide C.side ∧
        C.IsAdmissibleFor (_root_.Manifold.Orientation.ofOther M.orientation) f s ∧
        ∀ E, IsDiagramOverStage E C → Relation.ReflTransGen (IsStageStep M f s) D E from
    (key _ hchain).2.2 D' hDB
  intro C hC
  induction hC with
  | refl => exact ⟨hA, (hDA.isAdmissibleFor_iff hA).1 hD, fun E hE => .single
      ⟨hD, (hE.isAdmissibleFor_iff hA).2 ((hDA.isAdmissibleFor_iff hA).1 hD),
        _, _, hDA, hE, Stage.isStrongStep_self _⟩⟩
  | tail _ hs ih =>
    obtain ⟨hX, hXa, hreach⟩ := ih
    refine ⟨hs.2.1, hs.2, fun E hE => ?_⟩
    obtain ⟨F, hF⟩ := exists_isDiagramOverStage _ hX
    exact (hreach F hF).tail ⟨(hF.isAdmissibleFor_iff hX).2 hXa,
      (hE.isAdmissibleFor_iff hs.2.1).2 hs.2, _, _, hF, hE, hs.1⟩

end FurtherProofs.RationalSurgery.HeegaardFloer

end
