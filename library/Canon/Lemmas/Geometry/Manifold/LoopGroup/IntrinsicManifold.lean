/-
The smooth structure of the Sobolev loops, without coordinates.
-/
import Canon.Geometry.Manifold.LoopGroup.SobolevLoop
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Group
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph

/-!
# The smooth structure of the Sobolev loops

The loops of class `H^s` in a compact Lie group have a structure of a Banach manifold for which a
map into them is smooth exactly when its composites with all smooth functions are, as maps to the
functions of class `H^s`.  The group operations are smooth for it.

## Main results

* `LieGroup.SobolevLoop.exists_banachLieStructure`: the structure, with its universal property.
-/

open Set Function SobolevCircle
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup.SobolevLoop

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- The loops and their tuples of coordinates. -/
def coordinatesEquiv (c : AmbientCoordinates 𝓘(ℝ, E) G) :
    SobolevLoop E G s ≃ c.sobolevLoops (1 : ℝ) hs.out where
  toFun γ := ((c.energy_ne_top_iff_exists_toLoop_eq (1 : ℝ) hs.out γ.1).1 γ.2).choose
  invFun u := ⟨c.toLoop (1 : ℝ) hs.out u,
    fun f hf => (c.energy_ne_top_iff_exists_toLoop_eq (1 : ℝ) hs.out _).2 ⟨u, rfl⟩ f hf⟩
  left_inv γ := Subtype.ext
    ((c.energy_ne_top_iff_exists_toLoop_eq (1 : ℝ) hs.out γ.1).1 γ.2).choose_spec
  right_inv u := c.toLoop_injective (1 : ℝ) hs.out
    ((c.energy_ne_top_iff_exists_toLoop_eq (1 : ℝ) hs.out (c.toLoop (1 : ℝ) hs.out u)).1
      fun f hf => (c.energy_ne_top_iff_exists_toLoop_eq (1 : ℝ) hs.out _).2
          ⟨u, rfl⟩ f hf).choose_spec

omit [CompactSpace G] [T2Space G] in
/-- The coordinates of a loop are those of its values. -/
theorem toLoop_coordinatesEquiv (c : AmbientCoordinates 𝓘(ℝ, E) G) (γ : SobolevLoop E G s)
    (x : AddCircle (1 : ℝ)) : c.toLoop (1 : ℝ) hs.out (coordinatesEquiv c γ) x = γ x :=
  congrArg (fun δ : SobolevLoop E G s => δ x) ((coordinatesEquiv c).symm_apply_apply γ)

omit [CompactSpace G] [T2Space G] in
/-- The functions of class `H^s` of the composites of a loop, in coordinates. -/
theorem exists_contDiff_comp_eq (c : AmbientCoordinates 𝓘(ℝ, E) G) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {f : G → V}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f) :
    ∃ P : (Fin c.n → Space s) → Vec V s, ContDiff ℝ ∞ P ∧
      ∀ γ : SobolevLoop E G s, P (coordinatesEquiv c γ).1 = γ.comp f hf := by
  obtain ⟨P, hP, hPf⟩ := Manifold.exists_contDiff_factor c.contMDiff_e c.isClosedEmbedding_e
    c.injective_mfderiv_e hf
  have hP' : ContDiff ℝ ∞ (Vec.coordEquiv V ∘ P) := (Vec.coordEquiv V).contDiff.comp hP
  refine ⟨Space.compVec (1 : ℝ) hs.out hP', Space.contDiff_compVec hs.out hP', fun γ => ?_⟩
  refine Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => (Vec.coordEquiv V).injective
      (funext fun i => ?_)
  rw [vals_comp, Vec.coord_vals]
  show Space.tupleFun hs.out (Space.compVec (1 : ℝ) hs.out hP' _) x i = _
  rw [Space.tupleFun_compVec, comp_apply, ← c.e_toLoop, hPf, toLoop_coordinatesEquiv]

/-- **The structure.** -/
theorem exists_banachLieStructure :
    ∃ (t : TopologicalSpace (SobolevLoop E G s))
      (C : @ChartedSpace (LoopAlgebra E s) _ (SobolevLoop E G s) t),
      @IsManifold ℝ _ (LoopAlgebra E s) _ _ (LoopAlgebra E s) _ 𝓘(ℝ, LoopAlgebra E s) ∞
        (SobolevLoop E G s) t C ∧
      @LieGroup ℝ _ (LoopAlgebra E s) _ (LoopAlgebra E s) _ _ 𝓘(ℝ, LoopAlgebra E s) ∞
        (SobolevLoop E G s) _ t C ∧
      ∀ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (N : Type)
        (_ : TopologicalSpace N) (_ : ChartedSpace P N) (φ : N → SobolevLoop E G s),
        ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, LoopAlgebra E s) ∞ φ ↔
          ∀ (n : ℕ) (f : G → Fin n → ℝ) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) ∞ f),
            ContMDiff 𝓘(ℝ, P) 𝓘(ℝ, Vec (Fin n → ℝ) s) ∞ fun p => (φ p).comp f hf := by
  obtain ⟨c⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  let e := coordinatesEquiv (s := s) c
  let : TopologicalSpace (SobolevLoop E G s) := TopologicalSpace.induced e inferInstance
  let h : SobolevLoop E G s ≃ₜ c.sobolevLoops (1 : ℝ) hs.out :=
    { toEquiv := e
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.2
        (continuous_id.congr fun u => (e.apply_symm_apply u).symm) }
  let : ChartedSpace (LoopAlgebra E s) (SobolevLoop E G s) := h.chartedSpacePullback
  have hM : IsManifold 𝓘(ℝ, LoopAlgebra E s) ∞ (SobolevLoop E G s) :=
    h.isManifold_pullback 𝓘(ℝ, LoopAlgebra E s) ∞
  have hh : ContMDiff 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, LoopAlgebra E s) ∞
      (h : SobolevLoop E G s → _) := h.contMDiff_pullback 𝓘(ℝ, LoopAlgebra E s) ∞
  have hinto : ∀ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Type} [TopologicalSpace K]
      {J : ModelWithCorners ℝ P K} {N : Type} [TopologicalSpace N] [ChartedSpace K N]
      {φ : N → SobolevLoop E G s}, ContMDiff J 𝓘(ℝ, LoopAlgebra E s) ∞ (h ∘ φ) →
      ContMDiff J 𝓘(ℝ, LoopAlgebra E s) ∞ φ := fun hφ =>
    contMDiffOn_univ.1 (h.contMDiffOn_pullback _ _ hφ.contMDiffOn)
  have hmul : ∀ γ δ, e (γ * δ) = c.mulLoop (1 : ℝ) hs.out (e γ) (e δ) := fun γ δ =>
    c.ext_toLoop (1 : ℝ) hs.out fun x => by
      rw [c.toLoop_mulLoop, toLoop_coordinatesEquiv, toLoop_coordinatesEquiv,
        toLoop_coordinatesEquiv, mul_apply]
  have hinv : ∀ γ, e γ⁻¹ = c.invLoop (1 : ℝ) hs.out (e γ) := fun γ =>
    c.ext_toLoop (1 : ℝ) hs.out fun x => by
      rw [c.toLoop_invLoop, toLoop_coordinatesEquiv, toLoop_coordinatesEquiv]
      rfl
  refine ⟨_, _, hM, { toIsManifold := hM, contMDiff_mul := ?_, contMDiff_inv := ?_ },
    fun P _ _ N _ _ φ => ⟨fun hφ n f hf => ?_, fun hφ => hinto ?_⟩⟩
  · exact hinto (((c.contMDiff_mulLoop (1 : ℝ) hs.out).comp
      ((hh.comp contMDiff_fst).prodMk (hh.comp contMDiff_snd))).congr fun p => hmul p.1 p.2)
  · exact hinto (((c.contMDiff_invLoop (1 : ℝ) hs.out).comp hh).congr fun p => hinv p)
  · obtain ⟨Q, hQ, hQf⟩ := exists_contDiff_comp_eq (s := s) c hf
    exact ((hQ.contMDiff.comp (Manifold.contMDiff_slice_val (c.sliceData (1 : ℝ) hs.out))).comp
      (hh.comp hφ)).congr fun p => (hQf (φ p)).symm
  · refine Manifold.contMDiff_slice_of_comp_val (c.sliceData (1 : ℝ) hs.out) (f := h ∘ φ) ?_
    -- the coordinates are a linear image of the composite with the embedding
    have hlin : ContDiff ℝ ∞ fun w : Vec (Fin c.n → ℝ) s => fun j : Fin c.n =>
        ∑ i, (Module.finBasis ℝ (Fin c.n → ℝ) i) j • w i :=
      contDiff_pi.2 fun j => ContDiff.sum fun i _ =>
        (contDiff_apply ℝ (Space s) i).const_smul ((Module.finBasis ℝ (Fin c.n → ℝ) i) j)
    refine (hlin.contMDiff.comp (hφ c.n c.e c.contMDiff_e)).congr fun p => ?_
    refine Space.tupleFun_injective (T := (1 : ℝ)) hs.out
        (ContinuousMap.ext fun x => funext fun j => ?_)
    have hv := congrFun (Vec.sum_coord_smul (c.e ((φ p) x))) j
    have he : Space.tupleFun hs.out (h (φ p)).1 x = c.e ((φ p) x) := by
      rw [← c.e_toLoop]
      exact congrArg c.e (toLoop_coordinatesEquiv c (φ p) x)
    have hcoord : ∀ i, Space.toFun hs.out ((φ p).comp c.e c.contMDiff_e i) x =
        Vec.coordEquiv (Fin c.n → ℝ) (c.e ((φ p) x)) i := fun i => by
      rw [← Vec.coord_vals, vals_comp]
    rw [comp_apply, he, ← hv]
    simp [Space.tupleFun, hcoord, map_sum, mul_comm]

end LieGroup.SobolevLoop
