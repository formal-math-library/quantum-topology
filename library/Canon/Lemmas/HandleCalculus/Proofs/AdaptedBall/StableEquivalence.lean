/-
Stable equivalence of trisections is an equivalence relation.
-/
import Canon.Lemmas.HandleCalculus.Proofs.AdaptedBall.Replace
import Mathlib.Logic.Relation

/-!
# Stable equivalence

Two triples are stably equivalent when iterated stabilisations of them correspond piece by piece
under an orientation-preserving diffeomorphism.  Any two stabilisations of one triple become the
same after one further stabilisation of each, because they are replacements in charts which may be
taken disjoint.  So stable equivalence of locally trisected triples is transitive.

## Main results

* `HandleCalculus.IsStabilisation.exists_diamond`: the diamond.
* `HandleCalculus.IsStablyEquivalent`: the relation.
* `HandleCalculus.IsStablyEquivalent.trans`: transitivity.
-/

open Set Function Filter Manifold Module Topology
open scoped Topology ContDiff Manifold

noncomputable section

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M} {T T' T'' A B : Fin 3 → Set M}

/-- An orientation-preserving diffeomorphism carries `T` to `T'` piece by piece. -/
def IsCarried (o : Manifold.Orientation (𝓡 4) M) (T T' : Fin 3 → Set M) : Prop :=
  ∃ F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, o.Preserves o F ∧ ∀ c, F '' T c = T' c

omit [T2Space M] in
theorem IsCarried.refl (o : Manifold.Orientation (𝓡 4) M) (T : Fin 3 → Set M) : IsCarried o T T :=
  ⟨Diffeomorph.refl (𝓡 4) M ∞, Manifold.Orientation.preserves_diffeomorph_refl o,
    fun c => by simp⟩

omit [T2Space M] in
theorem IsCarried.symm (h : IsCarried o T T') : IsCarried o T' T := by
  obtain ⟨F, hF, e⟩ := h
  refine ⟨F.symm, hF.of_inverse F.apply_symm_apply (F.contMDiff.mdifferentiable (by simp))
    (F.symm.contMDiff.mdifferentiable (by simp)), fun c => ?_⟩
  rw [← e c, image_image]
  simp

omit [T2Space M] in
theorem IsCarried.trans (h : IsCarried o T T') (h' : IsCarried o T' T'') : IsCarried o T T'' := by
  obtain ⟨F, hF, e⟩ := h
  obtain ⟨G, hG, e'⟩ := h'
  refine ⟨F.trans G, hG.comp hF (G.contMDiff.mdifferentiable (by simp))
    (F.contMDiff.mdifferentiable (by simp)), fun c => ?_⟩
  rw [← e' c, ← e c, ← image_comp]
  rfl

omit [T2Space M] in
theorem IsCarried.isLocallyTrisected (h : IsCarried o T T') (hT : IsLocallyTrisected T) :
    IsLocallyTrisected T' := by
  obtain ⟨F, -, e⟩ := h
  rw [show T' = fun c => F '' T c from funext fun c => (e c).symm]
  exact hT.image F

omit [T2Space M] in
/-- A stabilisation is followed along a carrying diffeomorphism. -/
theorem IsCarried.exists_stabilisation (h : IsCarried o T T') (hs : IsStabilisation o T A) :
    ∃ A', IsStabilisation o T' A' ∧ IsCarried o A A' := by
  obtain ⟨F, hF, e⟩ := h
  refine ⟨fun c => F '' A c, ?_, F, hF, fun c => rfl⟩
  have := hs.image hF
  rwa [show (fun c => F '' T c) = T' from funext e] at this

/-- Two disjoint positive charts at the surface. -/
theorem IsLocallyTrisected.exists_disjoint_charts (hT : IsLocallyTrisected T)
    (o : Manifold.Orientation (𝓡 4) M) :
    ∃ φA φB, IsTrisectionChart T φA ∧ IsTrisectionChart T φB ∧ Disjoint (range φA) (range φB) ∧
      (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves o φA ∧
      (Manifold.Orientation.ofModel (𝓡 4) stdOrientation).Preserves o φB := by
  obtain ⟨x, hx⟩ := hT.isConnected.nonempty
  obtain ⟨φ, hφ, hφx⟩ := hT.exists_chart x hx
  let y := φ (splitPlane.symm (EuclideanSpace.single (0 : Fin 2) (1 : ℝ), 0))
  have hy : y ∈ ⋂ c, T c := (hφ.apply_mem_iInter_iff _).2 (by simp)
  have hxy : x ≠ y := fun e => by
    have := congrArg (fun z => (splitPlane z).1 0) (hφ.injective (hφx.trans e))
    simp at this
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  obtain ⟨φA, hφA, -, hrA, hoA⟩ := hT.exists_chart_subset o stdOrientation hx (hU.mem_nhds hxU)
  obtain ⟨φB, hφB, -, hrB, hoB⟩ := hT.exists_chart_subset o stdOrientation hy (hV.mem_nhds hyV)
  exact ⟨φA, φB, hφA, hφB, hUV.mono hrA hrB, hoA, hoB⟩

/-- **The diamond.**  Two stabilisations of one triple have stabilisations carried to each
other. -/
theorem IsStabilisation.exists_diamond (hT : IsLocallyTrisected T) (hA : IsStabilisation o T A)
    (hB : IsStabilisation o T B) :
    ∃ C D, IsStabilisation o A C ∧ IsStabilisation o B D ∧ IsCarried o C D := by
  obtain ⟨QA, hQA, hAQ⟩ := hA.exists_carried hT
  obtain ⟨QB, hQB, hBQ⟩ := hB.exists_carried hT
  obtain ⟨φA, φB, hφA, hφB, hd, hoA, hoB⟩ := hT.exists_disjoint_charts o
  let E := localReplace (localReplace T φA QA) φB QB
  have hE : E = localReplace (localReplace T φB QB) φA QA := localReplace_comm QA QB hd
  have hAE : IsStabilisation o (localReplace T φA QA) E :=
    hQB.isStabilisation (hφB.localReplace hd) hoB
  have hBE : IsStabilisation o (localReplace T φB QB) E :=
    hE ▸ hQA.isStabilisation (hφA.localReplace hd.symm) hoA
  obtain ⟨C, hC, hEC⟩ := (IsCarried.symm (hAQ φA hφA hoA)).exists_stabilisation hAE
  obtain ⟨D, hD, hED⟩ := (IsCarried.symm (hBQ φB hφB hoB)).exists_stabilisation hBE
  exact ⟨C, D, hC, hD, hEC.symm.trans hED⟩

/-- One stabilisation of a locally trisected triple followed by a carrying diffeomorphism. -/
def StabilisesTo (o : Manifold.Orientation (𝓡 4) M) (T A : Fin 3 → Set M) : Prop :=
  IsLocallyTrisected T ∧ ∃ A', IsStabilisation o T A' ∧ IsCarried o A' A

theorem StabilisesTo.isLocallyTrisected (h : StabilisesTo o T A) : IsLocallyTrisected A := by
  obtain ⟨hT, A', hs, hc⟩ := h
  exact hc.isLocallyTrisected (hs.isLocallyTrisected hT)

/-- The diamond up to carrying. -/
theorem StabilisesTo.exists_join (hA : StabilisesTo o T A) (hB : StabilisesTo o T B) :
    ∃ C, StabilisesTo o A C ∧ StabilisesTo o B C := by
  obtain ⟨hT, A', hsA, hcA⟩ := hA
  obtain ⟨-, B', hsB, hcB⟩ := hB
  obtain ⟨C, D, hC, hD, hCD⟩ := hsA.exists_diamond hT hsB
  obtain ⟨C', hC', hCC'⟩ := hcA.exists_stabilisation hC
  obtain ⟨D', hD', hDD'⟩ := hcB.exists_stabilisation hD
  exact ⟨D, ⟨hcA.isLocallyTrisected (hsA.isLocallyTrisected hT), C', hC',
    hCC'.symm.trans hCD⟩, hcB.isLocallyTrisected (hsB.isLocallyTrisected hT), D', hD',
    hDD'.symm⟩

/-- Iterated stabilisations keep triples locally trisected. -/
theorem isLocallyTrisected_of_reflTransGen (hT : IsLocallyTrisected T)
    (h : Relation.ReflTransGen (IsStabilisation o) T A) : IsLocallyTrisected A := by
  induction h with
  | refl => exact hT
  | tail _ hs ih => exact hs.isLocallyTrisected ih

/-- Iterated stabilisations as iterated steps up to carrying. -/
theorem reflTransGen_stabilisesTo (hT : IsLocallyTrisected T)
    (h : Relation.ReflTransGen (IsStabilisation o) T A) :
    Relation.ReflTransGen (StabilisesTo o) T A := by
  induction h with
  | refl => exact .refl
  | tail hAB hs ih =>
    exact ih.tail ⟨isLocallyTrisected_of_reflTransGen hT hAB, _, hs, IsCarried.refl o _⟩

omit [T2Space M] in
/-- Steps up to carrying are iterated stabilisations followed by one carrying diffeomorphism. -/
theorem exists_reflTransGen_of_stabilisesTo (h : Relation.ReflTransGen (StabilisesTo o) T A)
    (hTT' : IsCarried o T T') :
    ∃ A', Relation.ReflTransGen (IsStabilisation o) T' A' ∧ IsCarried o A A' := by
  induction h with
  | refl => exact ⟨T', .refl, hTT'⟩
  | tail _ hs ih =>
    obtain ⟨A', hA', hc⟩ := ih
    obtain ⟨-, B', hB', hc'⟩ := hs
    obtain ⟨B'', hB'', hc''⟩ := hc.exists_stabilisation hB'
    exact ⟨B'', hA'.tail hB'', hc'.symm.trans hc''⟩

/-- Iterated stabilisations of the two triples correspond piece by piece under an
orientation-preserving diffeomorphism. -/
def IsStablyEquivalent (o : Manifold.Orientation (𝓡 4) M) (T T' : Fin 3 → Set M) : Prop :=
  ∃ U U' : Fin 3 → Set M, Relation.ReflTransGen (IsStabilisation o) T U ∧
    Relation.ReflTransGen (IsStabilisation o) T' U' ∧
    ∃ φ : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, o.Preserves o φ ∧ ∀ c, φ '' U c = U' c

namespace IsStablyEquivalent

omit [T2Space M] in
theorem of_isCarried (h : IsCarried o T T') : IsStablyEquivalent o T T' :=
  ⟨T, T', .refl, .refl, h⟩

omit [T2Space M] in
theorem refl (o : Manifold.Orientation (𝓡 4) M) (T : Fin 3 → Set M) : IsStablyEquivalent o T T :=
  of_isCarried (IsCarried.refl o T)

omit [T2Space M] in
theorem of_isStabilisation (h : IsStabilisation o T T') : IsStablyEquivalent o T T' :=
  ⟨T', T', Relation.ReflTransGen.single h, .refl, IsCarried.refl o T'⟩

omit [T2Space M] in
theorem symm (h : IsStablyEquivalent o T T') : IsStablyEquivalent o T' T := by
  obtain ⟨U, U', hU, hU', hc⟩ := h
  exact ⟨U', U, hU', hU, IsCarried.symm hc⟩

/-- **Transitivity.** -/
theorem trans (h : IsStablyEquivalent o T T') (h' : IsStablyEquivalent o T' T'')
    (hT' : IsLocallyTrisected T') : IsStablyEquivalent o T T'' := by
  obtain ⟨U, U', hU, hU', hc⟩ := h
  obtain ⟨V, V', hV, hV', hc'⟩ := h'
  obtain ⟨W, hUW, hVW⟩ := Relation.church_rosser
    (fun a b c hab hac => by
      obtain ⟨d, hbd, hcd⟩ := StabilisesTo.exists_join hab hac
      exact ⟨d, .single hbd, .single hcd⟩)
    (reflTransGen_stabilisesTo hT' hU') (reflTransGen_stabilisesTo hT' hV)
  obtain ⟨A, hA, hWA⟩ := exists_reflTransGen_of_stabilisesTo hUW (IsCarried.symm hc)
  obtain ⟨B, hB, hWB⟩ := exists_reflTransGen_of_stabilisesTo hVW hc'
  exact ⟨A, B, hU.trans hA, hV'.trans hB, hWA.symm.trans hWB⟩

end IsStablyEquivalent

end HandleCalculus
