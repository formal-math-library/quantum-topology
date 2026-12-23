/-
Lists of solutions with insertions on isometric framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Reindex
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.BorderPath
import Canon.Lemmas.FurtherProofs.PropertyP.Isometry.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedList

/-!
# Lists of solutions and isometries

An isometry of framed four-manifolds preserves the relative signs of solutions with insertions.  So
it carries a complete list of solutions to such a list with the same signs.

## Main definition

* `FurtherProofs.PropertyP.HasRelativeSign`: the relative sign of two solutions.

## Main results

* `FurtherProofs.PropertyP.relSign_border_push`: relative signs of operators with conditions.
* `FurtherProofs.PropertyP.IsIsometry.relSign_push`: relative signs of solutions.
-/

open scoped Manifold ContDiff ENNReal NNReal Matrix Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Isomorphisms do not change the relative sign of operators with conditions, nor do changes of the
further unknowns which preserve orientations. -/
theorem relSign_border_push {E F E₁ F₁ V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    {D D' : E →L[ℝ] F} {l l' : E →L[ℝ] V} {m m' : W →L[ℝ] V} (h : (border D l m).IsInvertible)
    (h' : (border D' l' m').IsInvertible) (hD : D' - D ∈ approximable E F) (T : E ≃L[ℝ] E₁)
    (S : F ≃L[ℝ] F₁) {B B' : W →L[ℝ] W} (hB : 0 < LinearMap.det B.toLinearMap)
    (hB' : 0 < LinearMap.det B'.toLinearMap) :
    (border (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap)
      (l ∘L T.symm.toContinuousLinearMap) (m ∘L B)).IsInvertible ∧
    (border (S.toContinuousLinearMap ∘L D' ∘L T.symm.toContinuousLinearMap)
      (l' ∘L T.symm.toContinuousLinearMap) (m' ∘L B')).IsInvertible ∧
    S.toContinuousLinearMap ∘L D' ∘L T.symm.toContinuousLinearMap -
      S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap ∈ approximable E₁ F₁ ∧
    relSign (border (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap)
        (l ∘L T.symm.toContinuousLinearMap) (m ∘L B))
      (border (S.toContinuousLinearMap ∘L D' ∘L T.symm.toContinuousLinearMap)
        (l' ∘L T.symm.toContinuousLinearMap) (m' ∘L B')) =
      relSign (border D l m) (border D' l' m') := by
  have h0 : ∀ {D : E →L[ℝ] F} {l : E →L[ℝ] V} {m : W →L[ℝ] V} {B : W →L[ℝ] W},
      (border D l m).IsInvertible → 0 < LinearMap.det B.toLinearMap →
        (border D l (m ∘L B)).IsInvertible ∧ relSign (border D l m) (border D l (m ∘L B)) = 1 :=
    fun {D l m B} h hB => by
      obtain ⟨h1, -, h2⟩ := relSign_id_prodMap E hB
      have h3 : border D l (m ∘L B) = border D l m ∘L ContinuousLinearMap.prodMap (.id ℝ E) B := by
        ext <;> simp
      rw [h3]
      refine ⟨h.comp h1, ?_⟩
      rw [← h2, ← relSign_comp_left h, ContinuousLinearMap.comp_id]
  have h1 : ∀ {D D' : E →L[ℝ] F} {l l' : E →L[ℝ] V} {m m' : W →L[ℝ] V},
      D' - D ∈ approximable E F → border D' l' m' - border D l m ∈ approximable (E × W) (F × V) :=
    fun hD => border_sub_mem_approximable hD _ _ _ _
  have h2 : ∀ {D : E →L[ℝ] F}, D - D ∈ approximable E F := fun {D} => by
    rw [sub_self]
    exact zero_mem _
  obtain ⟨h3, h4⟩ := h0 h hB
  obtain ⟨h3', h4'⟩ := h0 h' hB'
  have h5 : ∀ (D : E →L[ℝ] F) (l : E →L[ℝ] V) (m : W →L[ℝ] V),
      border (S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap)
        (l ∘L T.symm.toContinuousLinearMap) m = (S.prodCongr (.refl ℝ V)).toContinuousLinearMap ∘L
          border D l m ∘L (T.symm.prodCongr (.refl ℝ W)).toContinuousLinearMap := fun _ _ _ => rfl
  have h6 : ∀ {U : E × W →L[ℝ] F × V}, U.IsInvertible → ((S.prodCongr
      (.refl ℝ V)).toContinuousLinearMap ∘L U ∘L
        (T.symm.prodCongr (.refl ℝ W)).toContinuousLinearMap).IsInvertible := fun hU =>
    .comp ⟨_, rfl⟩ (hU.comp ⟨_, rfl⟩)
  refine ⟨h5 D l _ ▸ h6 h3, h5 D' l' _ ▸ h6 h3', ?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    exact comp_mem_approximable _ (mem_approximable_comp hD _)
  rw [h5, h5, relSign_comp_left ⟨_, rfl⟩, relSign_comp_right h3 h3' (h1 hD) ⟨_, rfl⟩,
    ← relSign_mul_relSign h3 h h3' (h1 h2) (h1 hD), ← relSign_mul_relSign h h' h3' (h1 hD) (h1 h2),
    h4', relSign_comm h3 h (h1 h2), h4, one_mul, mul_one]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold I N] [SigmaCompactSpace N] [T2Space N]
  {e e' : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 4 → (y : N) → TangentSpace I y}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {hf : IsLocalFrameOn I E ∞ f univ} {φ : M ≃ₘ^∞⟮I, I⟯ N}
  {T : TwistedJets (twistForm q) imaginaryForms he ≃L[ℝ]
    TwistedJets (twistForm q) imaginaryForms hf}
  {S : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)}
  {P : Perturbation (I := I) e q} {P' : Perturbation (I := I) f q}
  {ι κ Φ α : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ] {C : Insertions e G ι κ Φ} {A₀ : Fin 4 → M → ℍ[ℝ]}
  {B : α → Fin 4 → M → ℍ[ℝ]} {y : α → ι → M} {ε : α → ℤ} {K₀ : ℝ≥0} {R : ℝ}

/-- The linearised problems at the solutions `(A, x)` and `(A', x')` with insertions are
isomorphisms which differ by a compact operator, and their relative sign is `s`. -/
def HasRelativeSign (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (C : Insertions e G ι κ Φ) (A : Fin 4 → M → ℍ[ℝ]) (x : ι → M) (A' : Fin 4 → M → ℍ[ℝ])
    (x' : ι → M) (s : ℤ) : Prop :=
  ∀ ⦃D D' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)⦄
    ⦃l l' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ⦄,
    IsInsertionLinearization P C A x D l → IsInsertionLinearization P C A' x' D' l' →
      (border D l (C.derivPoints q A x)).IsInvertible ∧
      (border D' l' (C.derivPoints q A' x')).IsInvertible ∧ D' - D ∈ approximable _ _ ∧
      relSign (border D l (C.derivPoints q A x)) (border D' l' (C.derivPoints q A' x')) = s

variable {A A' : Fin 4 → M → ℍ[ℝ]} {x x' : ι → M} {s : ℤ}

/-- **Regular solutions with insertions** have a relative sign if their linearised equations differ
by a compact operator. -/
theorem IsRegularInsertion.hasRelativeSign (hr : IsRegularInsertion he P C A x)
    (hr' : IsRegularInsertion he P C A' x') (ht : IsTwist e q) (hC : C.IsAdmissible P)
    (hK₀ : IsEmbedded he q K₀) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    (hR : ∀ x i j k, |structureFunction he i j k x| ≤ R) (hA : IsConnection I q A)
    (hA' : IsConnection I q A') (hb : ∃ K, ∀ i x, ‖A i x‖ ≤ K) (hb' : ∃ K, ∀ i x, ‖A' i x‖ ≤ K)
    (hD : ∀ {D D'}, IsLinearization he P A D → IsLinearization he P A' D' →
      D' - D ∈ approximable _ _)
    (hs : ∀ {D D'} {l l' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ},
      IsInsertionLinearization P C A x D l → IsInsertionLinearization P C A' x' D' l' →
        relSign (border D l (C.derivPoints q A x)) (border D' l' (C.derivPoints q A' x')) = s) :
    HasRelativeSign he P C A x A' x' s := by
  have := FiniteDimensional.complexToReal Φ
  have := FiniteDimensional.complete ℝ Φ
  have h1 : ∀ {A : Fin 4 → M → ℍ[ℝ]} {x : ι → M} {D}
      {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι → ℍ[ℝ] × Φ}, IsConnection I q A →
      (∃ K, ∀ i x, ‖A i x‖ ≤ K) → IsRegularInsertion he P C A x →
        IsInsertionLinearization P C A x D l → (border D l (C.derivPoints q A x)).IsInvertible := by
    rintro A x D l hA ⟨K, hK⟩ ⟨⟨D₀, l₀⟩, h1, h2⟩ h3
    obtain ⟨rfl, h4⟩ := h1.eq ht hA
      (memLp_top_deformationPotential (fun i => (hA i).1.continuous) hR hK) hK₀ hd hC h3
    exact isInvertible_border_congr h2 h4
  intro D D' l l' h2 h3
  exact ⟨h1 hA hb hr h2, h1 hA' hb' hr' h3, hD h2.isLinearization h3.isLinearization, hs h2 h3⟩

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] in
/-- **Relative signs** do not depend on the order of the insertions. -/
theorem HasRelativeSign.reindex {ι' : Type*} [Fintype ι'] (h : HasRelativeSign he P C A x A' x' s)
    (σ : ι' ≃ ι) : HasRelativeSign he P (C.reindex σ) A (x ∘ σ) A' (x' ∘ σ) s := by
  have := FiniteDimensional.complexToReal Φ
  let ρ := (LinearEquiv.funCongrLeft ℝ (ℍ[ℝ] × Φ) σ).toContinuousLinearEquiv
  let ρ' := (LinearEquiv.funCongrLeft ℝ ℍ[ℝ] σ).toContinuousLinearEquiv
  have key : ∀ {A : Fin 4 → M → ℍ[ℝ]} {x : ι → M} {D}
      {l : TwistedJets (twistForm q) imaginaryForms he →L[ℝ] ι' → ℍ[ℝ] × Φ},
      IsInsertionLinearization P (C.reindex σ) A (x ∘ σ) D l →
        IsInsertionLinearization P C A x D (ρ.symm.toContinuousLinearMap ∘L l) ∧
        border D l ((C.reindex σ).derivPoints q A (x ∘ σ)) =
          ((ContinuousLinearEquiv.refl ℝ _).prodCongr ρ).toContinuousLinearMap ∘L
            border D (ρ.symm.toContinuousLinearMap ∘L l) (C.derivPoints q A x) ∘L
              ((ContinuousLinearEquiv.refl ℝ _).prodCongr ρ'.symm).toContinuousLinearMap := by
    intro A x D l h
    refine ⟨⟨h.isLinearization, fun hJ hw =>
      ρ.symm_apply_eq.2 (h.eq_derivForm hJ fun i => hw (σ i))⟩, ?_⟩
    refine ContinuousLinearMap.ext fun y => Prod.ext rfl (funext fun i => ?_)
    have h3 : ρ'.symm y.2 (σ i) = y.2 i := congrFun (ρ'.apply_symm_apply y.2) i
    have h4 : ρ.symm (l y.1) (σ i) = l y.1 i := congrFun (ρ.apply_symm_apply (l y.1)) i
    have h5 : C.derivPoints q A x (ρ'.symm y.2) (σ i) =
        (C.reindex σ).derivPoints q A (x ∘ σ) y.2 i := by
      simp only [Insertions.derivPoints, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, h3]
      rfl
    exact (congrArg₂ (· + ·) h4 h5).symm
  intro D D' l l' h1 h1'
  obtain ⟨h2, h3⟩ := key h1
  obtain ⟨h2', h3'⟩ := key h1'
  obtain ⟨h4, h5, h6, h7⟩ := h h2 h2'
  rw [h3, h3']
  refine ⟨.comp ⟨_, rfl⟩ (h4.comp ⟨_, rfl⟩), .comp ⟨_, rfl⟩ (h5.comp ⟨_, rfl⟩), h6, ?_⟩
  rw [relSign_comp_left ⟨_, rfl⟩, relSign_comp_right h4 h5 (border_sub_mem_approximable h6 _ _ _ _)
    ⟨_, rfl⟩, h7]

namespace IsIsometry

variable (h : IsIsometry G he e' f φ) (he' : IsLocalFrameOn I E ∞ e' univ) (ht : IsTwist e q)
  (htf : IsTwist f q) (hT : ∀ J, ∀ᵐ x ∂frameVolume e,
    ((T J).1.1 (φ x)).1 = formTurn (frameMatrix he e' x) (J.1.1 x).1)
  (hS : ∀ F, ∀ᵐ x ∂frameVolume e,
    (S F).1 (φ x) = formTurn (valueTurn (frameMatrix he e' x)) (F.1 x))
  (hP : IsPushedTerm he e' φ P P') (hC : C.IsAdmissible P)
include h he' ht htf hT hS hP hC

omit [Fintype G] in
/-- **Relative signs of solutions** are preserved by isometries. -/
theorem hasRelativeSign_push (hA : IsConnection I q A) (hA' : IsConnection I q A')
    (hs : HasRelativeSign he P C A x A' x' s) :
    HasRelativeSign hf P' (C.push h.toIsFrameDiffeo he he') (pushForm he e' φ A) (fun i => φ (x i))
      (pushForm he e' φ A') (fun i => φ (x' i)) s := by
  intro D D' l l' h1 h1'
  have := FiniteDimensional.complexToReal Φ
  have h2 : ∀ {A : Fin 4 → M → ℍ[ℝ]} {x : ι → M} {D' l'}, IsConnection I q A →
      IsInsertionLinearization P' (C.push h.toIsFrameDiffeo he he') (pushForm he e' φ A)
        (fun i => φ (x i)) D' l' → ∃ D l, S.toContinuousLinearMap ∘L D ∘L
          T.symm.toContinuousLinearMap = D' ∧ l ∘L T.symm.toContinuousLinearMap = l' ∧
            IsInsertionLinearization P C A x D l := by
    intro A x D' l' hA h3
    obtain ⟨D, rfl⟩ : ∃ D, S.toContinuousLinearMap ∘L D ∘L T.symm.toContinuousLinearMap = D' :=
      ⟨S.symm.toContinuousLinearMap ∘L D' ∘L T.toContinuousLinearMap, by ext J : 1; simp⟩
    obtain ⟨l, rfl⟩ : ∃ l, l ∘L T.symm.toContinuousLinearMap = l' :=
      ⟨l' ∘L T.toContinuousLinearMap, by ext J : 1; simp⟩
    exact ⟨D, l, rfl, rfl, (h.isInsertionLinearization_push_iff he' hT hS hP ht htf hC hA).1 h3⟩
  obtain ⟨D, l, rfl, rfl, h3⟩ := h2 hA h1
  obtain ⟨D', l', rfl, rfl, h3'⟩ := h2 hA' h1'
  have h5 : ∀ {A : Fin 4 → M → ℍ[ℝ]} {x : ι → M}, IsConnection I q A →
      (C.push h.toIsFrameDiffeo he he').derivPoints q (pushForm he e' φ A) (fun i => φ (x i)) =
        C.derivPoints q A x ∘L pointTurn fun i => frameMatrix he e' (x i) := fun hA =>
    C.derivPoints_push h.toIsFrameDiffeo he he' _ (fun i => ((hC.isTransportWeight
      i).contMDiff_transportSum (q := q) hA).mdifferentiable (by simp) _)
      fun i => (hC.contMDiff_place i).mdifferentiable (by simp) _
  have h6 : ∀ x : ι → M, 0 < LinearMap.det (pointTurn fun i =>
      frameMatrix he e' (x i)).toLinearMap := fun x => det_pointTurn_pos fun i => by
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem (x i))).2]
    exact one_pos
  obtain ⟨h7, h8, h9, rfl⟩ := hs h3 h3'
  rw [h5 hA, h5 hA']
  exact relSign_border_push h7 h8 h9 T S (h6 x) (h6 x')

end IsIsometry

end FurtherProofs.PropertyP
