/-
The two model spaces of bordisms with corners.
-/
import Canon.Bridge.Proofs.Bordism.Unoriented.CollarModel
import Canon.Other.Proofs.TQFT.CornerBordism

/-!
# The model spaces of bordisms with corners

The bordisms with corners of the proofs are charted over `(ℝᵐ × [0, ∞)) × [0, ∞)` and the official
ones over `[0, ∞) × ([0, ∞) × ℝᵐ)`.  Moving the last half line to the first place turns one model
into the other.

## Main definitions

* `Published2.Links.CornerBordism.cornerHomeomorph`: the homeomorphism of the model spaces.
* `Published2.Links.CornerBordism.OverOfficialModel`, `OverProofModel`: a manifold over one of the
  models, charted over the other; the identity is a diffeomorphism.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Published2.Links.CornerBordism

open Unoriented.BordismB (collarCoords collarCoords_inr_zero collarHomeomorph)

/-- The model space `(ℝᵐ × [0, ∞)) × [0, ∞)` of the bordisms with corners of the proofs. -/
abbrev ProofModel (m : ℕ) : Type :=
  ModelProd (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace 1)) (EuclideanHalfSpace 1)

/-- The model space `[0, ∞) × ([0, ∞) × ℝᵐ)` of the official bordisms with corners. -/
abbrev OfficialModel (m : ℕ) : Type :=
  ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (m + 1))

/-- The official model with corners of the bordisms between bordisms. -/
abbrev officialModel (m : ℕ) : ModelWithCorners ℝ
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (m + 1))) (OfficialModel m) :=
  (𝓡∂ 1).prod (𝓡∂ (m + 1))

/-- The exchange of the two model spaces: the last half line moves to the first place. -/
def cornerHomeomorph (m : ℕ) : ProofModel m ≃ₜ OfficialModel m :=
  (Homeomorph.prodComm _ _).trans ((Homeomorph.refl _).prodCongr (collarHomeomorph m))

/-- The exchange of the model spaces, on points. -/
theorem cornerHomeomorph_apply (m : ℕ) (p : ProofModel m) :
    cornerHomeomorph m p = (p.2, collarHomeomorph m p.1) :=
  rfl

/-- The inverse exchange of the model spaces, on points. -/
theorem cornerHomeomorph_symm_apply (m : ℕ) (p : OfficialModel m) :
    (cornerHomeomorph m).symm p = ((collarHomeomorph m).symm p.2, p.1) :=
  rfl

/-- The exchange of the model spaces is smooth. -/
theorem contMDiffOn_cornerHomeomorph (m : ℕ) (n : WithTop ℕ∞) (s : Set (ProofModel m)) :
    ContMDiffOn (Canon.cornerModel m) (officialModel m) n (cornerHomeomorph m) s := by
  refine Manifold.contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1)) ×
        EuclideanSpace ℝ (Fin 1) =>
      (p.2, (WithLp.toLp 2 fun i => Sum.elim p.1.1.ofLp p.1.2.ofLp ((collarCoords m).symm i) :
        EuclideanSpace ℝ (Fin (m + 1)))))
    (cornerHomeomorph m).continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (contDiff_snd.prodMk (contDiff_piLp' 2 fun i => ?_))
  obtain ⟨s, rfl⟩ := (collarCoords m).surjective i
  cases s with
  | inl j =>
    simp only [Equiv.symm_apply_apply, Sum.elim_inl]
    exact (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := j)).comp (contDiff_fst.comp contDiff_fst)
  | inr j =>
    simp only [Equiv.symm_apply_apply, Sum.elim_inr]
    exact (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := j)).comp (contDiff_snd.comp contDiff_fst)

/-- The inverse exchange of the model spaces is smooth. -/
theorem contMDiffOn_cornerHomeomorph_symm (m : ℕ) (n : WithTop ℕ∞) (s : Set (OfficialModel m)) :
    ContMDiffOn (officialModel m) (Canon.cornerModel m) n (cornerHomeomorph m).symm s := by
  refine Manifold.contMDiffOn_of_model_eq (U := univ)
    (Φ := fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (m + 1)) =>
      (((WithLp.toLp 2 fun j => p.2.ofLp (collarCoords m (Sum.inl j)) : EuclideanSpace ℝ (Fin m)),
        (WithLp.toLp 2 fun j => p.2.ofLp (collarCoords m (Sum.inr j)) :
          EuclideanSpace ℝ (Fin 1))), p.1))
    (cornerHomeomorph m).symm.continuous.continuousOn ?_ (subset_univ _) fun x _ => rfl
  refine ContDiff.contDiffOn (ContDiff.prodMk (ContDiff.prodMk ?_ ?_) contDiff_fst)
  · refine contDiff_piLp' 2 fun j => ?_
    exact (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := collarCoords m (Sum.inl j))).comp contDiff_snd
  · refine contDiff_piLp' 2 fun j => ?_
    exact (contDiff_piLp_apply (𝕜 := ℝ) 2 (i := collarCoords m (Sum.inr j))).comp contDiff_snd

section ToOfficial

variable {m : ℕ} (P : Type) [TopologicalSpace P] [ChartedSpace (ProofModel m) P]

/-- The exchange of the models is defined everywhere. -/
theorem chartAt_mem_source (x : P) :
    chartAt (ProofModel m) x x ∈ (cornerHomeomorph m).toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A manifold over the model of the proofs, charted over the official model. -/
abbrev OverOfficialModel : Type :=
  Manifold.ModelChange (cornerHomeomorph m).toOpenPartialHomeomorph P
    (chartAt_mem_source (m := m) P)

instance OverOfficialModel.instIsManifold {n : WithTop ℕ∞} [IsManifold (Canon.cornerModel m) n P] :
    IsManifold (officialModel m) n (OverOfficialModel (m := m) P) :=
  Manifold.ModelChange.isManifold (Canon.cornerModel m) (officialModel m)
    (contMDiffOn_cornerHomeomorph m n _) (contMDiffOn_cornerHomeomorph_symm m n _) P _

/-- The identity onto the manifold over the official model. -/
def OverOfficialModel.diffeomorph [IsManifold (Canon.cornerModel m) ∞ P] :
    P ≃ₘ^∞⟮Canon.cornerModel m, officialModel m⟯ OverOfficialModel (m := m) P :=
  Manifold.ModelChange.diffeomorph (Canon.cornerModel m) (officialModel m)
    (contMDiffOn_cornerHomeomorph m ∞ _) (contMDiffOn_cornerHomeomorph_symm m ∞ _) P _

end ToOfficial

section ToProofs

variable {m : ℕ} (P : Type) [TopologicalSpace P] [ChartedSpace (OfficialModel m) P]

/-- The inverse exchange of the models is defined everywhere. -/
theorem chartAt_mem_symm_source (x : P) :
    chartAt (OfficialModel m) x x ∈ (cornerHomeomorph m).symm.toOpenPartialHomeomorph.source :=
  mem_univ _

/-- A manifold over the official model, charted over the model of the proofs. -/
abbrev OverProofModel : Type :=
  Manifold.ModelChange (cornerHomeomorph m).symm.toOpenPartialHomeomorph P
    (chartAt_mem_symm_source (m := m) P)

instance OverProofModel.instIsManifold {n : WithTop ℕ∞} [IsManifold (officialModel m) n P] :
    IsManifold (Canon.cornerModel m) n (OverProofModel (m := m) P) :=
  Manifold.ModelChange.isManifold (officialModel m) (Canon.cornerModel m)
    (contMDiffOn_cornerHomeomorph_symm m n _) (contMDiffOn_cornerHomeomorph m n _) P _

/-- The identity onto the manifold over the model of the proofs. -/
def OverProofModel.diffeomorph [IsManifold (officialModel m) ∞ P] :
    P ≃ₘ^∞⟮officialModel m, Canon.cornerModel m⟯ OverProofModel (m := m) P :=
  Manifold.ModelChange.diffeomorph (officialModel m) (Canon.cornerModel m)
    (contMDiffOn_cornerHomeomorph_symm m ∞ _) (contMDiffOn_cornerHomeomorph m ∞ _) P _

end ToProofs

end Published2.Links.CornerBordism

end
