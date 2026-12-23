/-
Homeomorphisms of finite order of a compact surface with boundary.
-/
import Canon.Lemmas.Surface.FatGraph.ThickeningCompletion
import Canon.Surface.NielsenThurstonTypes.Proofs.Efficient
import Canon.Surface.NielsenThurstonTypes.Proofs.Gluing.Compose

/-!
# Periodic classes on compact surfaces

A homeomorphism of a compact surface with boundary whose class on the interior is neither reducible
nor pseudo-Anosov is homotopic to one of finite order: a fat graph map representing the class
permutes the strips of the thickening, which cut off at height one form a compact surface.

## Main results

* `FurtherTheorems.FibredClass.exists_pow_eq_one`: the homeomorphism of finite order.
-/

open Set Topology Surface
open scoped Manifold NNReal

noncomputable section

namespace FurtherTheorems.FibredClass

/-- Homotopic homeomorphisms have homotopic inverses. -/
theorem homotopic_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : X ≃ₜ Y}
    (h : (f : C(X, Y)).Homotopic (g : C(X, Y))) :
    (f.symm : C(Y, X)).Homotopic (g.symm : C(Y, X)) := by
  have h1 := ((ContinuousMap.Homotopic.refl (g.symm : C(Y, X))).comp h).comp
    (.refl (f.symm : C(Y, X)))
  have e1 : ((g.symm : C(Y, X)).comp (f : C(X, Y))).comp (f.symm : C(Y, X)) = g.symm :=
    ContinuousMap.ext fun y => congrArg g.symm (f.apply_symm_apply y)
  have e2 : ((g.symm : C(Y, X)).comp (g : C(X, Y))).comp (f.symm : C(Y, X)) = f.symm :=
    ContinuousMap.ext fun y => g.symm_apply_apply _
  rw [e1, e2] at h1
  exact h1.symm

/-- **Finite order on a compact surface.** Let a homeomorphism `φ` of a compact surface `F` with
boundary restrict to the interior `S` with a class neither reducible nor pseudo-Anosov. Then `φ` is
homotopic to a homeomorphism of finite order of `F`. -/
theorem exists_pow_eq_one {S Sbar : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S] [TopologicalSpace Sbar]
    {o : Manifold.Orientation (𝓡 2) S} {ι : S → Sbar} {g n : ℕ} (hS : IsPuncturedSurface ι g n)
    (hn : 1 ≤ n) (hχ : 2 < 2 * g + n) {F κ : Type*} [TopologicalSpace F] [CompactSpace F]
    [T2Space F] [TopologicalSpace κ] [DiscreteTopology κ] [Finite κ] [Nonempty κ] {j : S → F}
    {c : κ × Circle × ℝ≥0 → F} (hF : IsCircleCompletion j c) {φ₀ : homeoGroup o (∅ : Set S)}
    (hred : ¬ IsReducibleClass (HomeoMod.mk φ₀)) (hpA : ¬ IsPseudoAnosovClass ι (HomeoMod.mk φ₀))
    {φ : F ≃ₜ F} (hφ : ∀ s, φ (j s) = j (φ₀.1 s)) :
    ∃ (P : F ≃ₜ F) (P₀ : S ≃ₜ S) (m : ℕ), 1 ≤ m ∧ P ^ m = 1 ∧ (∀ s, P (j s) = j (P₀ s)) ∧
      (P : C(F, F)).Homotopic (φ : C(F, F)) := by
  obtain ⟨G, gm, hg, hirr, h1⟩ := (FatGraph.exists_unit_or_efficient hS hn hχ hred).resolve_right
    fun ⟨G, gm, h, _, _, _, _, _, ⟨D⟩⟩ => hpA (h.isPseudoAnosovClass_of_gluingData hS hχ D)
  obtain ⟨φ₁, θ, Ψ, Q, hφ₁, ⟨m, hm, hΨ⟩, hQ, hom⟩ :=
    hg.exists_strips_of_unit h1 (gm.forall_exists_mem_word hirr)
  have hT : T2Space S := hF.interior.toIsEmbedding.t2Space
  have hT' : T2Space G.blowUp.Thickening := θ.symm.t2Space
  have hK : CompactSpace {z : G.blowUp.Thickening // G.blowUp.height z ≤ 1} :=
    isCompact_iff_compactSpace.1 (G.blowUp.isCompact_height_le 1)
  -- the strips are permuted, so heights are kept
  have hΨh : ∀ z, G.blowUp.height (Ψ z) = G.blowUp.height z := by
    rintro ⟨d, t, y⟩
    exact (congrArg G.blowUp.height (hQ d t y)).trans rfl
  have hsq : ∀ z, Ψ (G.blowUp.squash z).1 = (G.blowUp.squash (Ψ z)).1 := by
    rintro ⟨d, t, y⟩
    refine (hQ d t (y / (1 + y))).trans ?_
    exact congrArg (fun z => (G.blowUp.squash z).1) (hQ d t y).symm
  let Ψ₁ : {z : G.blowUp.Thickening // G.blowUp.height z ≤ 1} ≃ₜ
      {z : G.blowUp.Thickening // G.blowUp.height z ≤ 1} := Ψ.subtype fun z => by rw [hΨh]
  let Ψ₀ : {z : G.blowUp.Thickening // G.blowUp.height z < 1} ≃ₜ
      {z : G.blowUp.Thickening // G.blowUp.height z < 1} := Ψ.subtype fun z => by rw [hΨh]
  -- the surface is the completed thickening
  obtain ⟨κ', _, _, _, c', hc'⟩ := G.blowUp.exists_isCircleCompletion
  let α : S ≃ₜ {z : G.blowUp.Thickening // G.blowUp.height z < 1} := θ.symm.trans G.blowUp.squash
  obtain ⟨β, β₀, hβ, -, hβα⟩ := hF.exists_homeomorph hc' α one_pos
  let P : F ≃ₜ F := β.trans (Ψ₁.trans β.symm)
  let P₀ : S ≃ₜ S := β₀.trans (Ψ₀.trans β₀.symm)
  have hβP : ∀ x, β (P x) = Ψ₁ (β x) := fun x => β.apply_symm_apply _
  have hPj : ∀ s, P (j s) = j (P₀ s) := fun s => β.injective (by
    rw [hβP, hβ, hβ, show β₀ (P₀ s) = Ψ₀ (β₀ s) from β₀.apply_symm_apply _]
    rfl)
  have hpow : ∀ (k : ℕ) x, (β ((P ^ k) x)).1 = (Ψ ^ k) (β x).1 := by
    intro k
    induction k with
    | zero => exact fun x => rfl
    | succ k ih =>
      intro x
      rw [pow_succ, pow_succ]
      refine (ih (P x)).trans ?_
      rw [hβP]
      rfl
  refine ⟨P, P₀, m, hm, Homeomorph.ext fun x => β.injective (Subtype.ext ?_), hPj,
    hF.homotopic_of_comp ?_⟩
  · rw [hpow, hΨ]
    rfl
  -- the homotopy on the interior
  have hP₀ : (P₀ : C(S, S)).Homotopic (θ.symm.trans (Ψ.trans θ) : C(S, S)) := by
    have h := (homotopic_symm hβα).comp ((ContinuousMap.Homotopic.refl (Ψ₀ : C(_, _))).comp hβα)
    convert h using 1
    · rfl
    · refine ContinuousMap.ext fun s => ?_
      show θ (Ψ (θ.symm s)) = θ (G.blowUp.squash.symm (Ψ₀ (G.blowUp.squash (θ.symm s))))
      rw [show Ψ₀ (G.blowUp.squash (θ.symm s)) = G.blowUp.squash (Ψ (θ.symm s)) from
        Subtype.ext (hsq _), Homeomorph.symm_apply_apply]
  have hφ₁₀ : (φ₁.1 : C(S, S)).Homotopic (φ₀.1 : C(S, S)) := by
    obtain ⟨K, hK0, hK1, -⟩ := Homeomorph.isotopicThrough_iff.1 (HomeoMod.mk_eq_mk_iff.1 hφ₁)
    exact ⟨⟨K, hK0, hK1⟩⟩
  have h := (ContinuousMap.Homotopic.refl (⟨j, hF.interior.continuous⟩ : C(S, F))).comp
    ((hP₀.trans hom).trans hφ₁₀)
  convert h using 1
  · exact ContinuousMap.ext hPj
  · exact ContinuousMap.ext hφ

end FurtherTheorems.FibredClass

end
