/-
Complete lists of solutions for insertions with other place functions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedList

/-!
# Complete lists for other place functions

The points of an insertion lie where its place function is zero.  Another function which has the
same zeros, and whose derivatives there are those of the first one up to one isomorphism, has the
same complete lists of solutions, with the same signs.

## Main result

* `FurtherProofs.PropertyP.IsSignedList.withPlace`
-/

open scoped Manifold ContDiff ENNReal Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {ι κ Φ α : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup Φ] [NormedSpace ℂ Φ] {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} {C : Insertions e G ι κ Φ} {A₀ : Fin 4 → M → ℍ[ℝ]}
  {B : α → Fin 4 → M → ℍ[ℝ]} {y : α → ι → M} {ε : α → ℤ}

/-- **Complete lists for another place function** with the same zeros. -/
theorem IsSignedList.withPlace (h : IsSignedList he P C A₀ B y ε) {p : ι → M → Φ}
    (L : ι → Φ ≃L[ℝ] Φ) (h0 : ∀ i, ∀ x ∈ C.domain i, p i x = 0 ↔ C.place i x = 0)
    (hL : ∀ i, ∀ x ∈ C.domain i, C.place i x = 0 → frameDifferential e (p i) x =
      (L i : Φ →L[ℝ] Φ) ∘L frameDifferential e (C.place i) x) :
    IsSignedList he P { C with place := p } A₀ B y ε := by
  set C' : Insertions e G ι κ Φ := { C with place := p }
  let T : (ι → ℍ[ℝ] × Φ) ≃L[ℝ] ι → ℍ[ℝ] × Φ :=
    .piCongrRight fun i => (ContinuousLinearEquiv.refl ℝ ℍ[ℝ]).prodCongr (L i)
  have hmem : insertionsNear he P C' A₀ = insertionsNear he P C A₀ := by
    ext z
    refine and_congr_right fun _ => and_congr_right fun hz => ?_
    simp only [funext_iff, Insertions.value, Pi.zero_apply, Prod.ext_iff]
    exact forall_congr' fun i => and_congr_right fun _ => h0 i _ (hz i)
  have hpts : ∀ k, C'.derivPoints q (B k) (y k) = (T : _ →L[ℝ] _) ∘L C.derivPoints q (B k) (y k) :=
      fun k => by
    have h1 := (h.mem k).2
    refine ContinuousLinearMap.ext fun ξ => funext fun i => Prod.ext rfl ?_
    exact congrArg (fun D : ℍ[ℝ] →L[ℝ] Φ => D (ξ i))
      (hL i (y k i) (h1.1 i) (congrArg Prod.snd (congrFun h1.2 i)))
  have hT : ∀ A a x, T.symm (C'.derivForm q A a x) = C.derivForm q A a x := fun A a x =>
    funext fun i => Prod.ext rfl (map_zero (L i).symm)
  have hl : ∀ k {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
      {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ},
      IsInsertionLinearization P C' (B k) (y k) D l ↔
        IsInsertionLinearization P C (B k) (y k) D ((T.symm : _ →L[ℝ] _) ∘L l) := fun k D l =>
    ⟨fun h => ⟨h.isLinearization, fun hJ hw =>
      (congrArg T.symm (h.eq_derivForm hJ hw)).trans (hT _ _ _)⟩, fun h => ⟨h.isLinearization,
        fun hJ hw => T.symm.injective ((h.eq_derivForm hJ hw).trans (hT _ _ _).symm)⟩⟩
  have hb : ∀ k (D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e))
      (l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ),
      border D l (C'.derivPoints q (B k) (y k)) =
        (((ContinuousLinearEquiv.refl ℝ (TwistedLp (twistForm q) imaginaryForms 2
          (frameVolume e))).prodCongr T : _ ≃L[ℝ] _) : _ →L[ℝ] _) ∘L
          border D ((T.symm : _ →L[ℝ] _) ∘L l) (C.derivPoints q (B k) (y k)) := fun k D l => by
    refine ContinuousLinearMap.ext fun v => Prod.ext rfl ?_
    rw [hpts]
    exact ((map_add T (T.symm (l v.1)) (C.derivPoints q (B k) (y k) v.2)).trans
      (congrArg (· + T (C.derivPoints q (B k) (y k) v.2)) (T.apply_symm_apply (l v.1)))).symm
  refine ⟨fun k => hmem ▸ h.mem k, fun k => ?_, fun hz => h.existsUnique (hmem ▸ hz),
    fun k m D D' l l' h1 h2 => ?_⟩
  · obtain ⟨⟨D, l⟩, h1, h2⟩ := h.isRegularInsertion k
    have h3 : (T.symm : (ι → ℍ[ℝ] × Φ) →L[ℝ] ι → ℍ[ℝ] × Φ) ∘L
        (T : (ι → ℍ[ℝ] × Φ) →L[ℝ] ι → ℍ[ℝ] × Φ) ∘L l = l :=
      ContinuousLinearMap.ext fun J => T.symm_apply_apply (l J)
    refine ⟨(D, (T : (ι → ℍ[ℝ] × Φ) →L[ℝ] ι → ℍ[ℝ] × Φ) ∘L l), (hl k).2 (h3.symm ▸ h1), ?_⟩
    rw [hb, h3]
    exact ContinuousLinearMap.IsInvertible.comp ⟨_, rfl⟩ h2
  · rw [hb, hb, relSign_comp_left ⟨_, rfl⟩]
    exact h.relSign_eq k m ((hl k).1 h1) ((hl m).1 h2)

end FurtherProofs.PropertyP
