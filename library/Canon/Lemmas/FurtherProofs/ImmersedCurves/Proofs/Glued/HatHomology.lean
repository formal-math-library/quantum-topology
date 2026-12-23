/-
The hat homology of two manifolds glued across the reflection.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.NiceGluing
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Data
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Proofs.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Proofs.Splitting
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Reversed
import Canon.Lemmas.FloerAnalysis.HAT.CodeTransfer
import Canon.Lemmas.HeegaardFloer.CellCodeTransport

/-!
# The hat homology of manifolds glued by the exchange of the axes

Across the exchange of the axes the second torus circle is the reversed one with its pairs
renamed, so nice representations of the two manifolds glue to a nice admissible diagram of the
glued space.  Its code is glued from the codes of the pieces, and so the hat homology is the glued
complex of the two structures.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Glued.Proofs.HatHomology`,
over fewer files.

## Main results

* `FloerTheory.BorderedUniqueness.exists_gluedCode_of_representations`: the glued code.
* `FloerTheory.BorderedUniqueness.isHatHomology_of_representations`: the hat homology.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Metric BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing HeegaardFloer
  BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open Function (uncurry)
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

open FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedUniqueness

/-- Conjugation of the polygon exchanges the two coordinates of the plane. -/
theorem torusCoord_conj (z : ℂ) : torusCoord (conj z) = (torusCoord z).swap := by
  simp only [torusCoord, TorusSurface.squareCoord, TorusSurface.toSquare, Complex.norm_conj,
    Complex.conj_re, Complex.conj_im, abs_neg, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

/-- The reversed torus circle has the pairs of the torus circle with the names exchanged. -/
theorem matching_reverse_torusCircle (q : Fin (4 * 1)) :
    torusCircle.reverse.matching q = Fin.revPerm (torusCircle.matching q) := by
  fin_cases q <;> rfl

/-- The circles of a pointed diagram with one basepoint form a Heegaard diagram, whatever they
are numbered by. -/
theorem isHeegaardDiagram_of_isPointed {M : Type*} [TopologicalSpace M] [T2Space M] {g k d : ℕ}
    (hk : k = 1) (hd : g + k - 1 = d) {H₁ H₂ : Set M} {α β : Fin d → Circle → M}
    {w : Fin k → M}
    (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ (fun i => α (Fin.cast hd i))
      (fun i => β (Fin.cast hd i)) w) :
    Manifold3.IsHeegaardDiagram d H₁ H₂ α β := by
  subst hk hd
  exact h.isHeegaardDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {H : AnalyticBorderedDiagram torusCircle}
  {γ : Fin 2 → Circle → H.Surface} {m : ℕ} {p : Fin m}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)}

/-- The loops of a representation are loops at the back ends. -/
theorem IsNiceRepresentation.isLoopPairAt (h : IsNiceRepresentation φ H γ p edge low up P) :
    IsLoopPairAt H γ := fun s => by
  obtain ⟨h1, h2, h3, ε, hε, h4⟩ := h.loop s
  exact ⟨h1, by rw [matching_backEnd]; exact h2, h3,
    eventually_of_mem (Ioo_mem_nhdsGT hε) h4⟩

section glued

variable {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace (EuclideanHalfSpace 3) M₁]
  [IsManifold (𝓡∂ 3) ∞ M₁] {M₂ : Type*} [TopologicalSpace M₂] [T2Space M₂]
  [ChartedSpace (EuclideanHalfSpace 3) M₂] [IsManifold (𝓡∂ 3) ∞ M₂]
  {φ₁ : ℝ × ℝ → M₁} {φ₂ : ℝ × ℝ → M₂}
  {H₁ : AnalyticBorderedDiagram torusCircle} {γ₁ : Fin 2 → Circle → H₁.Surface}
  {m₁ : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin H₁.alphaCount ⊕ Fin 2} {up₁ : Fin m₁ → Fin (H₁.alphaCount + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)}
  {H₂ : AnalyticBorderedDiagram torusCircle} {γ₂ : Fin 2 → Circle → H₂.Surface}
  {m₂ : ℕ} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin H₂.alphaCount ⊕ Fin 2} {up₂ : Fin m₂ → Fin (H₂.alphaCount + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} (hφ₁ : IsBorderedStructure ((𝓡∂ 3).boundary M₁) φ₁)
  (hφ₂ : IsBorderedStructure ((𝓡∂ 3).boundary M₂) φ₂)
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] {i₁ : M₁ → Y} {i₂ : M₂ → Y}
  (hi₁ : Topology.IsEmbedding i₁) (hi₂ : Topology.IsEmbedding i₂)
  (hY : range i₁ ∪ range i₂ = univ)
  (hglue : ∀ x y, i₁ x = i₂ y ↔ ∃ u : ℝ × ℝ, x = φ₁ u.swap ∧ y = φ₂ u)
  (h₁ : IsNiceRepresentation φ₁ H₁ γ₁ p₁ edge₁ low₁ up₁ P₁)
  (hn₁ : IsNiceBordered H₁) (ha₁ : H₁.IsAdmissible)
  (h₂ : IsNiceRepresentation φ₂ H₂ γ₂ p₂ edge₂ low₂ up₂ P₂)
  (hn₂ : IsNiceBordered H₂) (ha₂ : H₂.IsProvinciallyAdmissible)
include hφ₁ hφ₂ hi₁ hi₂ hY hglue h₁ hn₁ ha₁ h₂ hn₂ ha₂

/-- **The codes of nice representations are glued** to a nice code of a Heegaard diagram of the
glued space. -/
theorem exists_gluedCode_of_representations :
    ∃ (d n : ℕ) (U V : Set Y) (α β : Fin d → Circle → Y) (w : Y)
      (e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n)
      (a : (Fin H₁.alphaCount ⊕ Fin H₂.alphaCount) ⊕ Fin 2 ≃ Fin d)
      (b : Fin (H₁.alphaCount + 1) ⊕ Fin (H₂.alphaCount + 1) ≃ Fin d)
      (edge : Fin n × ZMod 4 → Fin n × ZMod 4) (circ : Fin n × Bool → Fin d)
      (P : Finset (Fin n × ZMod 4)),
      Manifold3.IsHeegaardDiagram d U V α β ∧
        IsCellCode (U ∩ V) (uncurry α) (uncurry β) w edge circ P ∧
        IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P ∧
        FloerAnalysis.CodeDarts.IsDartCode edge circ ∧ HasBigonSquareFaces edge P ∧
          IsAdmissibleCode edge P := by
  obtain ⟨o₁, hr₁⟩ := h₁.represents
  obtain ⟨o₂, hr₂⟩ := h₂.represents
  have hr := represents_renameArcs matching_reverse_torusCircle hr₁
  let L := renameArcs H₁ matching_reverse_torusCircle
  have hd : 0 < L.genus + H₂.genus := by
    simp only [L, AnalyticBorderedDiagram.genus]; omega
  -- the identification of the boundaries is conjugation
  have hconj : ∀ x : torusCircle.Surface, ∀ u : closedBall (0 : ℂ) 1, Surface.mk u = x →
      torusParametrisation φ₁ (renameSurface matching_reverse_torusCircle
        (Surface.conj torusCircle x)) = φ₁ (torusCoord u).swap := by
    rintro _ u rfl
    rw [← torusCoord_conj]
    exact torusParametrisation_mk hφ₁ _
  have heq : ∀ a b, i₁ a = i₂ b ↔ ∃ x : torusCircle.Surface,
      a = (torusParametrisation φ₁ ∘ renameSurface matching_reverse_torusCircle)
        (Surface.conj torusCircle x) ∧ b = torusParametrisation φ₂ x := fun a b => by
    rw [hglue]
    constructor
    · rintro ⟨u, rfl, rfl⟩
      obtain ⟨z, hz, i, j, rfl⟩ := exists_torusCoord_eq u
      refine ⟨Surface.mk ⟨z, mem_closedBall_zero_iff.2 hz⟩, ?_, ?_⟩
      · rw [Function.comp_apply, hconj _ _ rfl, hφ₁.apply_eq_iff]
        exact ⟨j, i, rfl⟩
      · rw [torusParametrisation_mk hφ₂, hφ₂.apply_eq_iff]
        exact ⟨i, j, rfl⟩
    · rintro ⟨x, rfl, rfl⟩
      exact ⟨_, hconj _ _ (Quot.out_eq x), rfl⟩
  obtain ⟨θ, U, V, hθ, hUV, hD⟩ := exists_embeddedSplitting hi₁ hi₂ hY heq hr hr₂ hd
  obtain ⟨pt₁, c₁, w₁, -, hcode₁, -⟩ := h₁.code
  obtain ⟨pt₂, c₂, w₂, -, hcode₂, -⟩ := h₂.code
  have hl₁ : IsLoopPairAt L γ₁ := fun s => by
    obtain ⟨h1, h2, h3, h4⟩ := h₁.isLoopPairAt s
    refine ⟨h1, h2.trans ?_, h3, h4⟩
    show _ = range (H₁.arc (Fin.revPerm.symm _))
    rw [matching_reverse_torusCircle, Equiv.symm_apply_apply]
  obtain ⟨n, e, a, b, edge, circ, P, σ, hG, hread, -, -, hcell, hfaces, hadm⟩ :=
    exists_gluedCode (L := L) (H := H₂) (α₁ := Equiv.refl _) (β₁ := finCongr (add_comm _ _))
      (α₂ := Equiv.refl _) (β₂ := finCongr (add_comm _ _)) (fun _ => rfl) (fun _ => rfl) hl₁
      hcode₁ h₁.loopCode (isNiceBordered_renameArcs _ hn₁) (isAdmissible_renameArcs _ ha₁)
      (fun _ => rfl) (fun _ => rfl) h₂.isLoopPairAt hcode₂ h₂.loopCode hn₂ ha₂ hd
  refine ⟨_, n, U, V, fun i => θ ∘ (gluedDiagram L H₂ hd).lower i,
    fun i => θ ∘ (gluedDiagram L H₂ hd).upper i, θ (gluedBasepoint L H₂), e, a, b, edge, circ, P,
    isHeegaardDiagram_of_isPointed rfl (gluedDiagram L H₂ hd).genus_add_k_sub_one hD, ?_, hG,
    hread.isDartCode, hfaces, hadm⟩
  have hi := hcell.image hθ
  rw [image_univ, hUV] at hi
  exact hi

/-- **The hat homology of the glued space is the glued complex of nice representations.** -/
theorem isHatHomology_of_representations {N₁ : TypeD (BorderedGenerators p₁ low₁ up₁)}
    (hN₁ : N₁.δ = typeDMatrix p₁ edge₁ low₁ up₁ P₁)
    (hi₁' : ∀ x, N₁.idem x = generatorIdem low₁ x.1)
    {N₂ : TypeD (BorderedGenerators p₂ low₂ up₂)}
    (hN₂ : N₂.δ = typeDMatrix p₂ edge₂ low₂ up₂ P₂)
    (hi₂' : ∀ x, N₂.idem x = generatorIdem low₂ x.1)
    (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (hV : Module.finrank (ZMod 2) V =
      Module.finrank (ZMod 2) (CurvePairing.homology (CurvePairing.glueDiff N₁ N₂))) :
    IsHatHomology Y V := by
  obtain ⟨d, n, U, V', α, β, w, e, a, b, edge, circ, P, hD, hcell, hG, -, hfaces, hadm⟩ :=
    exists_gluedCode_of_representations hφ₁ hφ₂ hi₁ hi₂ hY hglue h₁ hn₁ ha₁ h₂ hn₂ ha₂
  have hfin : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) (hatHomology edge circ P) :=
    hV.trans (hG.finrank_hatHomology_eq_glue h₁.loopCode h₂.loopCode h₁.up_edge hN₁ hN₂ hi₁' hi₂'
      (CurveExistence.isHomotopyEquivalent_refl N₂)).symm
  have : Module.Finite (ZMod 2) (hatHomology edge circ P) :=
    Module.Finite.quotient (ZMod 2) _
  exact ⟨d, U, V', α, β, w, n, edge, circ, P, hD, hcell, hfaces, hadm,
    ⟨LinearEquiv.ofFinrankEq _ _ hfin⟩⟩

end glued

end FloerTheory.BorderedUniqueness

end FurtherProofs.ImmersedCurves
