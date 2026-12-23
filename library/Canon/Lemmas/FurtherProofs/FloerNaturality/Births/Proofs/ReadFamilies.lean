/-
Multi-diagrams, read on one Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.SURG.PositiveJacobian
import Canon.Lemmas.Manifold3.DiagramTransport
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SewnReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.PulledMulti
import Canon.Lemmas.FurtherProofs.FloerNaturality.Potentials.Proofs.SidedFamilies
import Canon.Lemmas.Surface.TypeGenus

/-!
# Multi-diagrams, read on one surface

Two Riemann surfaces that are read on one based surface are diffeomorphic, and so a multi-diagram on
the one is a multi-diagram on the other with another complex structure.  Its circles are complete
systems of the same handlebodies.

## Main results

* `FurtherProofs.FloerNaturality.isAdmissible_of_marked`: admissibility with another complex
  structure;
* `FurtherProofs.FloerNaturality.exists_areFamilies_of_isReadOn`: the multi-diagram.
-/

open Set Function Topology Canon FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

open BasedSurface

section Surfaces

variable {F : BasedSurface} {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace T] [ChartedSpace ℂ T] {d : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}
  {d' : T ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F}

/-- Two readings differ by an orientation preserving diffeomorphism. -/
theorem BasedSurface.IsReadOn.isOrientationPreservingOn [RiemannSurface S] [RiemannSurface T]
    {v : S} {w : T} (hd : F.IsReadOn v d) (hd' : F.IsReadOn w d') :
    IsOrientationPreservingOn (d.trans d'.symm) univ := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
  have : IsManifold 𝓘(ℝ, ℂ) ∞ T := RiemannSurface.isManifold_real
  obtain ⟨o, ho, h⟩ := hd.exists_preserves
  obtain ⟨o', ho', h'⟩ := hd'.exists_preserves
  exact fun x _ => Surgery.det_mfderiv_pos_of_preserves ho ho'
    (h.diffeomorph_trans h'.diffeomorph_symm x)

/-- Complete systems, read on another surface. -/
theorem Body.IsReadBy.comp_symm {V : Body F} {n l : ℕ} {γ : Fin n → Circle → T}
    (h : V.IsReadBy d' γ) (hn : l = n) :
    V.IsReadBy d fun i => (d.trans d'.symm).symm ∘ γ (Fin.cast hn i) := by
  subst hn
  obtain ⟨a, ha, hr⟩ := h
  refine ⟨a, ha, fun i => (hr i).trans ?_⟩
  show _ = d '' range ((d.trans d'.symm).symm ∘ γ i)
  rw [range_comp, ← image_comp]
  exact image_congr fun x _ => (d.apply_symm_apply (d' x)).symm

end Surfaces

variable {N : ℕ} {M : MultiDiagram N} {E : PointedDiagram}

/-- Admissibility does not depend on the complex structure. -/
theorem isAdmissible_of_marked (X : MarkedSurface M.Surface) (h : (markedMulti M X).IsAdmissible) :
    M.IsAdmissible := by
  have hU : ∀ i, X.map.symm '' (⋃ c, range ((markedMulti M X).curve i c)) =
      ⋃ c, range (M.curve i c) := fun i => by
    rw [image_iUnion]
    refine iUnion_congr fun c => ?_
    rw [← range_comp]
    exact congrArg range (funext fun t => X.map.symm_apply_apply _)
  have hmem : ∀ p, p ∈ ⋃ i, ⋃ c, range ((markedMulti M X).curve i c) ↔
      X.map.symm p ∈ ⋃ i, ⋃ c, range (M.curve i c) := fun p => by
    rw [← iUnion_congr hU, ← image_iUnion]
    exact X.map.symm.injective.mem_set_image.symm
  have hw : X.map.symm '' range (markedMulti M X).w = range M.w := by
    rw [← range_comp]
    exact congrArg range (funext fun t => X.map.symm_apply_apply _)
  intro φ hφ ⟨p, hp, hne⟩
  obtain ⟨⟨q, hq, hq'⟩, r, hr, hr'⟩ := h (φ ∘ X.map.symm) (fun i => by
    refine Manifold3.IsPeriodicDomain.comp X.map.symm.toHomeomorph.isEmbedding ?_
    convert hφ i using 1
    · exact image_univ_of_surjective X.map.symm.surjective
    · exact hU i
    · exact (image_iUnion₂ _ _).trans (iUnion₂_congr fun j _ => hU j)
    · exact hw) ⟨X.map p, fun h => hp (by simpa using (hmem _).1 h), by simpa using hne⟩
  exact ⟨⟨_, fun h => hq ((hmem _).2 h), hq'⟩, _, fun h => hr ((hmem _).2 h), hr'⟩

/-- A multi-diagram on a surface that is diffeomorphic to that of `E`, as families there. -/
theorem exists_areFamilies_markedMulti (hE : E.k = 1) (hM : M.k = 1)
    (ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface) (hψ : IsOrientationPreservingOn ψ univ)
    {m : Fin E.k} {m' : Fin M.k} (hw : ψ (E.w m) = M.w m') :
    ∃ (hd : E.d = M.d) (h : AreFamilies E fun i k => ψ.symm ∘ M.curve i (Fin.cast hd k)),
      markedMulti h.multi ⟨M.Surface, ψ, hψ⟩ = M := by
  have hg : M.genus = E.genus := M.isOfType.genus_unique (E.isOfType.of_homeomorph ψ.toHomeomorph)
  have hd : E.d = M.d := by
    have := E.d_add_one
    have := M.d_add_one
    omega
  refine ⟨hd, ?_⟩
  have hc : (fun i k => ψ ∘ ψ.symm ∘ M.curve i k) = M.curve :=
    funext₂ fun i k => funext fun t => ψ.apply_symm_apply _
  obtain ⟨h2, g, k, d, h3, h4, S, h5, c, w, h6, h7, h8, h9, h10, h11, h12⟩ := M
  let P := pulledMulti ⟨h2, g, k, d, h3, h4, S, h5, c, w, h6, h7, h8, h9, h10, h11, h12⟩ ψ hψ
  dsimp only at hM hd hg hw ψ hψ hc
  subst hg hd
  obtain rfl : k = E.k := hM.trans hE.symm
  have hw' : ψ ∘ E.w = w := by
    have : Subsingleton (Fin E.k) := by rw [hE]; infer_instance
    funext i
    rw [Subsingleton.elim i m, comp_apply, hw]
    exact congrArg w (Subsingleton.elim _ _)
  have hPw : P.w = E.w := funext fun i =>
    (congrArg ψ.symm (congrFun hw' i)).symm.trans (ψ.symm_apply_apply _)
  refine ⟨⟨h2, fun i => ⟨P.curve_isSmoothEmbedding i, P.curve_disjoint i, fun k =>
    hPw ▸ P.w_notMem k i, hPw ▸ P.component i⟩, P.transverse, fun _ _ _ =>
      circleSet_inter_eq_empty P⟩, ?_⟩
  unfold markedMulti imageDiagram
  congr

/-- **A multi-diagram, read on a given surface.** -/
theorem exists_areFamilies_of_isReadOn {F : BasedSurface} (hM : M.k = 1) {m' : Fin M.k}
    {d' : M.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd' : F.IsReadOn (M.w m') d') (hE : E.k = 1)
    {m : Fin E.k} {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn (E.w m) d) :
    ∃ (c : Fin N → CircleFamily E) (h : AreFamilies E c) (Z : MarkedSurface E.Surface),
      markedMulti h.multi Z = M ∧
        ∀ i {V : Body F}, V.IsReadBy d' (M.curve i) → V.IsReadBy d (c i) := by
  obtain ⟨hn, h, he⟩ := exists_areFamilies_markedMulti hE hM (d.trans d'.symm)
    (hd.isOrientationPreservingOn hd') (m := m) (m' := m')
    (by rw [Diffeomorph.coe_trans, comp_apply, hd.map_point, ← hd'.map_point, d'.symm_apply_apply])
  exact ⟨_, h, _, he, fun i V hV => hV.comp_symm hn⟩

end FurtherProofs.FloerNaturality
