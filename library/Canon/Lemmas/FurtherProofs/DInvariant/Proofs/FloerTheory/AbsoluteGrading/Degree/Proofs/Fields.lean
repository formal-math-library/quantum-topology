import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Frame.ExistsFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.FrameChange.Frames

/-!
# The degree of the models on torsion generators

Where the discs of the models are round, every generator has a value in some frame; at torsion
there is exactly one if the symmetries of the models act on tethers, so the degree is that value.
As frames are carried by pointed diffeomorphisms and give frames of the dual diagram, the degree
is carried by diffeomorphisms and changes its sign in the dual diagram.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsFrame.exists_hasValue`: every preimage has
  a value.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.exists_hasDegree`: every generator has a
  value.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.hasDegree_modelDegree`: at torsion the
  degree is a value.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.modelDegree_map`: **pointed diffeomorphisms
  keep the degree.**
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.modelDegree_dual`: **the dual diagram
  changes its sign.** -/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- Angles of a generator on circles that a map carries to the circles of a diagram. -/
theorem exists_angles {S T : Type*} [TopologicalSpace T] {d : ℕ} {e : S → T} (he : Injective e)
    {g : Fin d → Circle → S} {G : Fin d → Circle → T}
    (hg : Pairwise fun i j => Disjoint (range (g i)) (range (g j)))
    (hG : Pairwise fun i j => Disjoint (range (G i)) (range (G j)))
    (h : range (fun i => range (e ∘ g i)) = range (range ∘ G)) {x : SymmetricProductSpace T d}
    (hx : x ∈ torus (range ∘ G)) :
    ∃ θ : Fin d → ℝ, SymmetricProductSpace.mk (fun i => e (g i (Circle.exp (θ i)))) = x := by
  obtain ⟨π, hπ⟩ := Transport.exists_perm_of_range_eq he hg hG h
  obtain ⟨q, hq, rfl⟩ := hx
  have hq' : ∀ i, ∃ v, e (g i (Circle.exp v)) = q (π.symm i) := fun i => by
    obtain ⟨a, ⟨t, rfl⟩, ha⟩ := (hπ (π.symm i)).le (hq (π.symm i))
    obtain ⟨v, rfl⟩ := Circle.exp_surjective t
    exact ⟨v, by simpa using ha⟩
  choose θ hθ using hq'
  exact ⟨θ, (SymmetricProductSpace.mk_eq_mk_iff _ _).2
    ⟨π, funext fun j => by simpa using (hθ (π j)).symm⟩⟩

variable {Ms : GradingModels} {E : PointedDiagram}

/-- In a frame a generator is a generator of the two systems of the model, with a value. -/
theorem IsFrame.exists_hasValue {M : GradingModel E.d}
    {e : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
    {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface} (h : IsFrame E M e s) (x : E.Generator) :
    ∃ (p : Fin E.d → M.Surface) (u : (M.pairDiagram E.d_pos h.general).Generator) (q : ℚ),
      SymmetricProductSpace.mk (e ∘ p) = x.1 ∧ u.1 = SymmetricProductSpace.mk p ∧
        M.HasValue s u.1 q := by
  obtain ⟨θ, hθ⟩ := exists_angles e.injective M.circle_attaching.2.1 E.lower_disjoint h.lower_eq
    x.2.1
  obtain ⟨θ', hθ'⟩ := exists_angles e.injective (M.isCurveFamily_movedCircle s).disjoint
    E.upper_disjoint h.upper_eq x.2.2
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hθ'.trans hθ.symm)
  have hθ'' : SymmetricProductSpace.mk (fun i => M.movedCircle s i (Circle.exp (θ' i))) =
      SymmetricProductSpace.mk fun i => M.circle i (Circle.exp (θ i)) :=
    (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, funext fun i => e.injective (congrFun hσ i)⟩
  obtain ⟨q, hq⟩ := GradingModel.exists_hasValue h.general
    (x := SymmetricProductSpace.mk fun i => M.circle i (Circle.exp (θ i))) rfl hθ''
  exact ⟨_, ⟨_, ⟨_, fun i => mem_range_self _, rfl⟩, ⟨_, fun i => mem_range_self _, hθ''⟩⟩, q, hθ,
    rfl, hq⟩

/-- **Every generator has a value** in a frame, where the disc of the model is round. -/
theorem exists_hasDegree (hround : (Ms E.d E.d_pos).HasRoundDisc) (hk : E.k = 1)
    (x : E.Generator) : ∃ q, HasDegree Ms E x q := by
  obtain ⟨e, s, hf⟩ := exists_isFrame E hk (Ms E.d E.d_pos) hround.exists_round
  obtain ⟨p, u, q, hp, hu, hq⟩ := hf.exists_hasValue x
  exact ⟨q, e, s, p, hf, hp, hu ▸ hq⟩

/-- **At torsion the degree is a value**, the only one. -/
theorem hasDegree_modelDegree
    (hA : IsTetherAction (GradingModel.Symmetry.readingHom (Ms E.d E.d_pos))
      GradingModel.Symmetry.tetherVector GradingModel.Symmetry.symmetryNumber)
    (hround : (Ms E.d E.d_pos).HasRoundDisc) (hk : E.k = 1) {x : E.Generator}
    (hx : IsTorsionAt E x) : HasDegree Ms E x (modelDegree Ms E x) := by
  obtain ⟨q, hq⟩ := exists_hasDegree hround hk x
  rwa [modelDegree_eq hq fun q' hq' => HasDegree.unique hA hround hx hq' hq]

/-- **Pointed diffeomorphisms keep the degree** of a torsion generator. -/
theorem modelDegree_map {E' : PointedDiagram}
    (hA : IsTetherAction (GradingModel.Symmetry.readingHom (Ms E.d E.d_pos))
      GradingModel.Symmetry.tetherVector GradingModel.Symmetry.symmetryNumber)
    (hround : (Ms E.d E.d_pos).HasRoundDisc) (hk : E.k = 1)
    {e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface} (he : E.IsPointedDiffeomorphism E' e)
    (hd : E'.d = E.d) {x : E.Generator} {y : E'.Generator} {r : Fin E.d → E.Surface}
    (hx : x.1 = SymmetricProductSpace.mk r)
    (hy : y.1 = SymmetricProductSpace.mk fun i => e (r (Fin.cast hd i))) (ht : IsTorsionAt E x) :
    modelDegree Ms E' y = modelDegree Ms E x := by
  refine modelDegree_eq ((hasDegree_modelDegree hA hround hk ht).map e he hd hx hy) fun q hq => ?_
  refine (HasDegree.unique hA hround ht ?_ (hasDegree_modelDegree hA hround hk ht))
  refine hq.map e.symm (MOV.isPointedDiffeomorphism_symm he) hd.symm hy ?_
  rw [hx]
  congr 1
  funext i
  simp

/-- A value in the dual diagram, with the sign changed. -/
theorem HasDegree.dual {x : (Duality.dual E).Generator} {q : ℚ}
    (h : HasDegree Ms E (Duality.dualGenerator E x) q)
    (hx : IsTorsionAt E (Duality.dualGenerator E x)) : HasDegree Ms (Duality.dual E) x (-q) := by
  obtain ⟨e, s, p, hf, hp, hv⟩ := h
  refine ⟨s.trans e, s.symm, s.symm ∘ p, ⟨fun a _ => ?_, hf.general.symm, ?_, ?_, ?_⟩, ?_,
    hv.symm hf.general (hf.isCentredAt hp hx)⟩
  · exact det_trans_pos (fun b => hf.general.mem.1 b (mem_univ b))
      (fun b => hf.preserves b (mem_univ b)) a
  · show range E.w = {e (s (Ms E.d E.d_pos).base)}
    rw [show s (Ms E.d E.d_pos).base = (Ms E.d E.d_pos).base from
      hf.general.mem.2 (mem_of_mem_nhds (Ms E.d E.d_pos).disc_mem)]
    exact hf.base_eq
  · exact hf.upper_eq
  · refine Eq.trans (congrArg range (funext fun i => congrArg range (funext fun u => ?_)))
      hf.lower_eq
    exact congrArg e (s.apply_symm_apply _)
  · show SymmetricProductSpace.mk (⇑(s.trans e) ∘ ⇑s.symm ∘ p) = x.1
    rw [show (⇑(s.trans e) ∘ ⇑s.symm ∘ p) = e ∘ p from
      funext fun i => congrArg e (s.apply_symm_apply _)]
    exact hp

/-- **The dual diagram changes the sign** of the degree of a torsion generator. -/
theorem modelDegree_dual
    (hA : IsTetherAction (GradingModel.Symmetry.readingHom (Ms E.d E.d_pos))
      GradingModel.Symmetry.tetherVector GradingModel.Symmetry.symmetryNumber)
    (hround : (Ms E.d E.d_pos).HasRoundDisc) (hk : E.k = 1) {x : (Duality.dual E).Generator}
    (hx : IsTorsionAt E (Duality.dualGenerator E x)) :
    modelDegree Ms (Duality.dual E) x = -modelDegree Ms E (Duality.dualGenerator E x) :=
  modelDegree_eq ((hasDegree_modelDegree hA hround hk hx).dual hx) fun _ hq =>
    HasDegree.unique (E := Duality.dual E) hA hround ((isTorsionAt_dual_iff E x).2 hx) hq
      ((hasDegree_modelDegree hA hround hk hx).dual hx)

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
