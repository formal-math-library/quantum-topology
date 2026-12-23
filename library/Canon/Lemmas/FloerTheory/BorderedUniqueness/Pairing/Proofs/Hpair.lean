/-
The pairing with morphisms from represented diagrams and their gluing.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Pairing
import Canon.Lemmas.BorderedFloer.CurvePairing.Reflection
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Data
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.Proofs.HalfTurn
import Canon.Lemmas.FloerTheory.DiagonalPiece.Matrix
import Canon.HeegaardFloer.Hat

/-!
# The hat homology of a glued manifold as morphisms

Seen across the reflection, two manifolds are glued by the exchange of the axes.  The glued
complex of nice representations is then the hat complex; the diagonal piece makes gluing to a
structure the morphisms out of its dual, and the half turn compares the words of the two signs.

## Main results

* `FloerTheory.BorderedUniqueness.isHatHomology_morphismDiff`: the hat homology of the glued
  manifold is that of the morphisms from the reflected words.
-/

open scoped Manifold ContDiff
open Set Topology BorderedFloer BorderedFloer.CodeGluing BorderedFloer.CurvePairing
open BorderedFloer.PuncturedTorus (isTorusChange_comp)
open BorderedFloer.CurveUniqueness (wordTypeD)
open BorderedFloer.CurveExistence (isHomotopyEquivalent_symm isHomotopyEquivalent_trans
  exists_reindex)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- Gluing a representation to another structure is the morphisms out of the dual structure, when
the diagonal piece is a diagram of the same parametrised manifold and the invariant is unique. -/
theorem finrank_glueHomology_eq_dual_morphisms
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] {ψ : ℝ × ℝ → M}
    (huniq : ∀ (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')),
      IsCFD ((𝓡∂ 3).boundary M) ψ N → IsCFD ((𝓡∂ 3).boundary M) ψ N' → N.IsHomotopyEquivalent N')
    {H : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle}
    {γ : Fin 2 → Circle → H.Surface} {m : ℕ} {p : Fin m}
    {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin H.alphaCount ⊕ Fin 2}
    {up : Fin m → Fin (H.alphaCount + 1)} {P : Finset (Fin m × ZMod 4)}
    (h : IsNiceRepresentation ψ H γ p edge low up P)
    (hdiag : ∀ N' : TypeD (BorderedGenerators (DiagonalPiece.oldPoint p) (DiagonalPiece.low up)
        (DiagonalPiece.up low)),
      N'.δ = typeDMatrix (DiagonalPiece.oldPoint p) (DiagonalPiece.edge p edge)
        (DiagonalPiece.low up) (DiagonalPiece.up low) (DiagonalPiece.marked p P) →
      (∀ x, N'.idem x = generatorIdem (DiagonalPiece.low up) x.1) →
        IsCFD ((𝓡∂ 3).boundary M) ψ N')
    {N : TypeD (BorderedGenerators p low up)} (hi : ∀ x, N.idem x = generatorIdem low x.1)
    (hδ : N.δ = typeDMatrix p edge low up P) {n : ℕ} {N₀ : TypeD (Fin n)}
    (hN₀ : IsCFD ((𝓡∂ 3).boundary M) ψ N₀) (hN : N₀.IsHomotopyEquivalent N)
    {K : Type*} [Fintype K] [DecidableEq K] {X : TypeD K} (hX : IsNice X) :
    Module.finrank (ZMod 2) (homology (glueDiff N X)) =
      Module.finrank (ZMod 2) (homology (morphismDiff (CurveTwist.dual N) X)) := by
  obtain ⟨M', hM'δ, hM'i⟩ := DiagonalPiece.exists_typeD h.loopCode h.up_edge hi hδ
  obtain ⟨M'', hM''⟩ := exists_reindex M' (Fintype.equivFin _).symm
  obtain ⟨hb, g, C, U, a, b, l, m', p', edge', low', up', P', N'', h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    hdiag M' hM'δ hM'i
  have hCFD : IsCFD ((𝓡∂ 3).boundary M) ψ M'' :=
    ⟨hb, g, C, U, a, b, l, m', p', edge', low', up', P', N'', h₁, h₂, h₃, h₄, h₅,
      isHomotopyEquivalent_trans (isHomotopyEquivalent_symm hM'') h₆⟩
  have hNM : N.IsHomotopyEquivalent M' := isHomotopyEquivalent_trans
    (isHomotopyEquivalent_symm hN)
    (isHomotopyEquivalent_trans (huniq _ _ N₀ M'' hN₀ hCFD) (isHomotopyEquivalent_symm hM''))
  rw [finrank_glueHomology_comm (isNice_of_isLoopCode h.loopCode h.up_edge hδ) hX,
    finrank_glueHomology_congr_right hX hNM,
    finrank_glueHomology_comm hX (isNice_of_isLoopCode
      (DiagonalPiece.isLoopCode h.loopCode h.up_edge) (DiagonalPiece.up_edge h.loopCode) hM'δ)]
  exact DiagonalPiece.finrank_glueHomology_eq_morphisms h.loopCode h.up_edge hi hδ hM'δ hM'i X

variable {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁]
  [ChartedSpace (EuclideanHalfSpace 3) M₁] [IsManifold (𝓡∂ 3) ∞ M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [T2Space M₂]
  [ChartedSpace (EuclideanHalfSpace 3) M₂] [IsManifold (𝓡∂ 3) ∞ M₂]

/-- **The hat homology of two glued manifolds is that of morphisms from reflected words**, given
representations by nice diagrams, the diagonal diagram and the gluing of representations. -/
theorem isHatHomology_morphismDiff {φ₁ : ℝ × ℝ → M₁} {φ₂ : ℝ × ℝ → M₂}
    (hrepr₁ : ∀ (ψ : ℝ × ℝ → M₁) (n : ℕ) (N : TypeD (Fin n)),
      IsCFD ((𝓡∂ 3).boundary M₁) ψ N →
      ∃ (H : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle)
        (γ : Fin 2 → Circle → H.Surface) (m : ℕ) (p : Fin m)
        (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (low : Fin m → Fin H.alphaCount ⊕ Fin 2)
        (up : Fin m → Fin (H.alphaCount + 1)) (P : Finset (Fin m × ZMod 4))
        (X : TypeD (BorderedGenerators p low up)),
        IsNiceRepresentation ψ H γ p edge low up P ∧ Gluing.IsNiceBordered H ∧ H.IsAdmissible ∧
          (∀ x, X.idem x = generatorIdem low x.1) ∧ X.δ = typeDMatrix p edge low up P ∧
            N.IsHomotopyEquivalent X)
    (hrepr₂ : ∀ (ψ : ℝ × ℝ → M₂) (n : ℕ) (N : TypeD (Fin n)),
      IsCFD ((𝓡∂ 3).boundary M₂) ψ N →
      ∃ (H : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle)
        (γ : Fin 2 → Circle → H.Surface) (m : ℕ) (p : Fin m)
        (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (low : Fin m → Fin H.alphaCount ⊕ Fin 2)
        (up : Fin m → Fin (H.alphaCount + 1)) (P : Finset (Fin m × ZMod 4))
        (X : TypeD (BorderedGenerators p low up)),
        IsNiceRepresentation ψ H γ p edge low up P ∧ Gluing.IsNiceBordered H ∧ H.IsAdmissible ∧
          (∀ x, X.idem x = generatorIdem low x.1) ∧ X.δ = typeDMatrix p edge low up P ∧
            N.IsHomotopyEquivalent X)
    (hdiag : ∀ (ψ : ℝ × ℝ → M₂) (H : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle)
      (γ : Fin 2 → Circle → H.Surface) (m : ℕ) (p : Fin m)
      (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (low : Fin m → Fin H.alphaCount ⊕ Fin 2)
      (up : Fin m → Fin (H.alphaCount + 1)) (P : Finset (Fin m × ZMod 4)),
      IsBorderedStructure ((𝓡∂ 3).boundary M₂) ψ → IsNiceRepresentation ψ H γ p edge low up P →
      ∀ N' : TypeD (BorderedGenerators (DiagonalPiece.oldPoint p) (DiagonalPiece.low up)
        (DiagonalPiece.up low)),
      N'.δ = typeDMatrix (DiagonalPiece.oldPoint p) (DiagonalPiece.edge p edge)
        (DiagonalPiece.low up) (DiagonalPiece.up low) (DiagonalPiece.marked p P) →
      (∀ x, N'.idem x = generatorIdem (DiagonalPiece.low up) x.1) →
        IsCFD ((𝓡∂ 3).boundary M₂) ψ N')
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hglued : ∀ (ψ₁ : ℝ × ℝ → M₁) (ψ₂ : ℝ × ℝ → M₂),
      IsBorderedStructure ((𝓡∂ 3).boundary M₁) ψ₁ → IsBorderedStructure ((𝓡∂ 3).boundary M₂) ψ₂ →
      ∀ (i₁ : M₁ → Y) (i₂ : M₂ → Y), IsEmbedding i₁ → IsEmbedding i₂ →
      range i₁ ∪ range i₂ = univ →
      (∀ x y, i₁ x = i₂ y ↔ ∃ u, x = ψ₁ u.swap ∧ y = ψ₂ u) →
      ∀ (H₁ : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle)
        (γ₁ : Fin 2 → Circle → H₁.Surface) (m₁ : ℕ) (p₁ : Fin m₁)
        (edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4) (low₁ : Fin m₁ → Fin H₁.alphaCount ⊕ Fin 2)
        (up₁ : Fin m₁ → Fin (H₁.alphaCount + 1)) (P₁ : Finset (Fin m₁ × ZMod 4))
        (H₂ : AnalyticBorderedDiagram AnalyticDiagramTest.torusCircle)
        (γ₂ : Fin 2 → Circle → H₂.Surface) (m₂ : ℕ) (p₂ : Fin m₂)
        (edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4) (low₂ : Fin m₂ → Fin H₂.alphaCount ⊕ Fin 2)
        (up₂ : Fin m₂ → Fin (H₂.alphaCount + 1)) (P₂ : Finset (Fin m₂ × ZMod 4)),
      IsNiceRepresentation ψ₁ H₁ γ₁ p₁ edge₁ low₁ up₁ P₁ → Gluing.IsNiceBordered H₁ →
      H₁.IsAdmissible → IsNiceRepresentation ψ₂ H₂ γ₂ p₂ edge₂ low₂ up₂ P₂ →
      Gluing.IsNiceBordered H₂ → H₂.IsAdmissible →
      ∀ (X₁ : TypeD (BorderedGenerators p₁ low₁ up₁))
        (X₂ : TypeD (BorderedGenerators p₂ low₂ up₂)),
      X₁.δ = typeDMatrix p₁ edge₁ low₁ up₁ P₁ → (∀ x, X₁.idem x = generatorIdem low₁ x.1) →
      X₂.δ = typeDMatrix p₂ edge₂ low₂ up₂ P₂ → (∀ x, X₂.idem x = generatorIdem low₂ x.1) →
      ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V],
        Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) (homology (glueDiff X₁ X₂)) →
          HeegaardFloer.IsHatHomology Y V)
    (hex : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD ((𝓡∂ 3).boundary M₂) (φ₂ ∘ K) N)
    (huniq : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K → ∀ (n n' : ℕ) (N : TypeD (Fin n))
      (N' : TypeD (Fin n')), IsCFD ((𝓡∂ 3).boundary M₂) (φ₂ ∘ K) N →
        IsCFD ((𝓡∂ 3).boundary M₂) (φ₂ ∘ K) N' → N.IsHomotopyEquivalent N')
    (hext : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K → ∀ (n : ℕ) (N : TypeD (Fin n)),
      IsCFD ((𝓡∂ 3).boundary M₂) (φ₂ ∘ K) N → N.IsExtendable)
    (htwist : ∀ (φ : ℝ × ℝ → M₂) (T : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange T →
      (∀ p, T (latticePoint p) = latticePoint (p.1, p.2 - p.1)) →
        ∀ (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')),
          IsCFD ((𝓡∂ 3).boundary M₂) φ N → IsCFD ((𝓡∂ 3).boundary M₂) (φ ∘ T.symm) N' →
            N'.IsHomotopyEquivalent (CurveTwist.twist N))
    (i₁ : M₁ → Y) (i₂ : M₂ → Y) (hi₁ : IsEmbedding i₁) (hi₂ : IsEmbedding i₂)
    (hY : range i₁ ∪ range i₂ = univ) {H : ℝ × ℝ ≃ₜ ℝ × ℝ}
    (hglue : ∀ x y, i₁ x = i₂ y ↔ ∃ w, x = φ₁ (H w.swap) ∧ y = φ₂ w) :
    ∀ T : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange T → (∀ x, H (-x).swap = (-T.symm x).swap) →
      ∀ (n₁ n₂ : ℕ) (N₁ : TypeD (Fin n₁)) (N₂ : TypeD (Fin n₂)),
        IsCFD ((𝓡∂ 3).boundary M₁) φ₁ N₁ → IsCFD ((𝓡∂ 3).boundary M₂) (φ₂ ∘ T) N₂ →
          ∀ (r : ℕ) (k rk : Fin r → ℕ) (w : ∀ c, Fin (k c + 1) → ZMod 4)
            (hw : ∀ c, IsReducedWord (w c)) (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)),
            N₂.IsHomotopyEquivalent (wordTypeD w hw Φ) →
              HeegaardFloer.IsHatHomology Y (homology (morphismDiff
                (wordTypeD (fun c i => 3 - w c i) (fun c => isReducedWord_three_sub (hw c))
                  fun c => transposeUnit (Φ c)⁻¹) N₁)) := by
  intro T hT hacross n₁ n₂ N₁ N₂ hN₁ hN₂ r k rk w hw Φ hNw
  -- the change of parametrisation moved by the reflection
  let σ := Homeomorph.neg (ℝ × ℝ)
  have hσ : IsTorusChange σ := by
    refine ⟨by simp [σ], -1, 0, 0, -1, by norm_num, fun x i j => ?_⟩
    ext <;> simp [σ, latticePoint] <;> ring
  let T' : ℝ × ℝ ≃ₜ ℝ × ℝ := (σ.trans T).trans σ
  have hT'apply : ∀ x, T' x = -T (-x) := fun _ => rfl
  have hT' : IsTorusChange T' := isTorusChange_comp (isTorusChange_comp hσ hT) hσ
  have hlat : ∀ q, T (latticePoint q) = T' (latticePoint q) := fun q => by
    obtain ⟨h0, a, b, c, d, -, h⟩ := hT
    have hlin : ∀ p : ℤ × ℤ,
        T (latticePoint p) = latticePoint (a * p.1 + b * p.2, c * p.1 + d * p.2) := fun p => by
      simpa [h0] using h 0 p.1 p.2
    have hn : -latticePoint q = latticePoint (-q) := by simp [latticePoint]
    rw [hT'apply, hn, hlin, hlin]
    ext <;> simp [latticePoint] <;> ring
  have hN₂' : IsCFD ((𝓡∂ 3).boundary M₂) (φ₂ ∘ T') N₂ := isCFD_comp_torusChange hT hT' hlat hN₂
  have hex' : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD ((𝓡∂ 3).boundary M₂) ((φ₂ ∘ T') ∘ K) N :=
    fun K hK => hex (K.trans T') (isTorusChange_comp hK hT')
  obtain ⟨n₃, N₃, hN₃⟩ := hex' σ hσ
  have hN₃w : N₃.IsHomotopyEquivalent
      (wordTypeD (fun c i => w c i + 2) (fun c => isReducedWord_add_two (hw c)) Φ) :=
    isHomotopyEquivalent_halfTurn hex'
      (fun K hK => huniq (K.trans T') (isTorusChange_comp hK hT'))
      (fun K hK => hext (K.trans T') (isTorusChange_comp hK hT')) htwist hN₂' hN₃ hNw
  -- the representations
  obtain ⟨H₁, γ₁, m₁, p₁, edge₁, low₁, up₁, P₁, X₁, h₁, hn₁, ha₁, hX₁i, hX₁, hNX₁⟩ :=
    hrepr₁ φ₁ n₁ N₁ hN₁
  obtain ⟨H₂, γ₂, m₂, p₂, edge₂, low₂, up₂, P₂, X₂, h₂, hn₂, ha₂, hX₂i, hX₂, hNX₂⟩ :=
    hrepr₂ _ n₂ N₂ hN₂'
  obtain ⟨H₃, γ₃, m₃, p₃, edge₃, low₃, up₃, P₃, X₃, h₃, -, -, hX₃i, hX₃, hNX₃⟩ :=
    hrepr₂ _ n₃ N₃ hN₃
  have hX₁n : IsNice X₁ := isNice_of_isLoopCode h₁.loopCode h₁.up_edge hX₁
  have hX₂n : IsNice X₂ := isNice_of_isLoopCode h₂.loopCode h₂.up_edge hX₂
  have hX₃n : IsNice X₃ := isNice_of_isLoopCode h₃.loopCode h₃.up_edge hX₃
  have hdual₂ := finrank_glueHomology_eq_dual_morphisms (huniq T' hT') h₂
    (hdiag _ H₂ γ₂ m₂ p₂ edge₂ low₂ up₂ P₂ hN₂'.1 h₂) hX₂i hX₂ hN₂' hNX₂ hX₁n
  have hdual₃ := finrank_glueHomology_eq_dual_morphisms
    (huniq (σ.trans T') (isTorusChange_comp hσ hT')) h₃
    (hdiag _ H₃ γ₃ m₃ p₃ edge₃ low₃ up₃ P₃ hN₃.1 h₃) hX₃i hX₃ hN₃ hNX₃ hX₁n
  have hpairing := finrank_glueHomology_eq_morphismHomology hw Φ
    (fun c => isReducedWord_three_sub (hw c)) hX₂n hX₃n hX₁n
    (isHomotopyEquivalent_trans (isHomotopyEquivalent_symm hNX₂) hNw)
    (isHomotopyEquivalent_trans (isHomotopyEquivalent_symm hNX₃) hN₃w) hdual₂ hdual₃
  -- the gluing is that of the exchanged axes
  refine hglued φ₁ (φ₂ ∘ T') hN₁.1 hN₂'.1 i₁ i₂ hi₁ hi₂ hY (fun x y => ?_) H₁ γ₁ m₁ p₁ edge₁ low₁
    up₁ P₁ H₂ γ₂ m₂ p₂ edge₂ low₂ up₂ P₂ h₁ hn₁ ha₁ h₂ hn₂ ha₂ X₁ X₂ hX₁ hX₁i hX₂ hX₂i _ ?_
  · rw [hglue]
    refine ⟨fun ⟨v, hx, hy⟩ => ?_, fun ⟨u, hx, hy⟩ => ?_⟩
    · have hv : H v.swap = (-T.symm (-v)).swap := by simpa using hacross (-v)
      exact ⟨-T.symm (-v), hv ▸ hx, by simp [hy, hT'apply]⟩
    · have hu : H (T' u).swap = u.swap := by simpa [hT'apply] using hacross (T (-u))
      exact ⟨T' u, by rw [hu]; exact hx, hy⟩
  · rw [finrank_glueHomology_comm hX₁n hX₂n, hpairing]
    exact finrank_morphismHomology_congr_right hNX₁ _

end FloerTheory.BorderedUniqueness
