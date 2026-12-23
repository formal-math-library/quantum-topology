/-
Lemmas only: integral coefficients of maps that count triangles with a top generator in a corner.
-/
import Canon.Lemmas.FloerTheory.TriangleEdges.Reduction
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Proofs.HasLevelEnds
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.CarriedSigns
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SignedTriangles
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.SubordinateTable

/-!
# Integral coefficients of maps that count triangles

Let the second and third families of an admissible triple be in subordinate position, with one
meridian, and let a map be induced by the triangles with a top generator of the two families in the
middle corner, for generic structures.  Then for some structures the top generator is a single
generator and the numbers of its triangles are the reductions modulo two of the coefficients of a
chain map over the integers.

## Main results

* `FurtherProofs.ContactClass.exists_integralCoefficients`: the coefficients.
-/

open scoped Manifold ContDiff Topology ENNReal Polynomial
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
  FloerAnalysis.Degeneration
open FloerTheory.TriangleLevels (signedDiscs)

noncomputable section

namespace FurtherProofs.ContactClass

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l)

/-- The signed count of the discs of a pair of families from one generator to another at a drop of
levels. -/
abbrev pairCount (o : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))) (P : N.PathOn) (z : N.Surface)
    (x y : N.Generator i j) : ℤ → ℤ :=
  AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ N.curve i)
    (range ∘ N.curve j) z P x.1 y.1 fun φ O => o.diskSign (x := x) (y := y) P φ O

/-- Without classes there are no discs. -/
theorem pairCount_eq_zero (o : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
    (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))) (P : N.PathOn) (z : N.Surface)
    {x y : N.Generator i j} (h : ¬ Nonempty (Cls (N.curve i) (N.curve j) x y)) (n : ℤ) :
    pairCount Δ hij o P z x y n = 0 := by
  unfold pairCount AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  · exact @finsum_of_isEmpty _ _ _ (not_nonempty_iff.1 h) _

/-- At a regular path of an admissible diagram it is the weighted count of the discs. -/
theorem pairCount_eq_signedDiscs (hk : N.k = 1) (m : Fin N.k) (hadm : N.IsAdmissible) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {P : N.PathOn} (h : Δ.IsRegularPath p i j hij P)
    (o : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
      (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))) :
    pairCount Δ hij o P (N.w m) = signedDiscs o P (N.w m) := by
  have hg := FurtherTheory.FloerNaturality.isGoodPath_of_isRegularPath Δ hp hp' hij
    (hadm.pair hij) h
  funext x y n
  exact count_eq_weightCount (A := Δ.pairData i j hij) o h.path m x y n
    (Δ.finite_levelDisc hp hp' hk m hadm hij hg x y n)

/-- **Integral coefficients of a map that counts triangles.**  In an admissible triple with the
second and third families in subordinate position let a property hold for a generic family of
structures and every top generator of these.  Then it holds for a family and a generator with which
the numbers of triangles are the reductions of a chain map over the integers. -/
theorem exists_integralCoefficients (hk : N.k = 1) (m : Fin N.k) (hadm : N.IsAdmissible)
    (hs : HasSubordinatePosition (N.curve j) (N.curve l) (N.w m) 1) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) {Jij Jil : N.PathOn} (h₁ : Δ.IsRegularPath p i j hij Jij)
    (h₃ : Δ.IsRegularPath p i l hil Jil)
    {Q : (N.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2) →
      (ℂ → ∀ x : SymmetricProductSpace N.Surface N.d,
        TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x) → Prop}
    (hQ : (Δ.pairData j l hjl).HoldsForGenericPath fun J₂ =>
      (∃ θ, IsTopGenerator (range ∘ N.curve j) (range ∘ N.curve l) (N.w m) J₂ θ) ∧
      ∀ θ, IsTopGenerator (range ∘ N.curve j) (range ∘ N.curve l) (N.w m) J₂ θ →
        HoldsForGenericTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric Jij J₂ Jil (Q θ)) :
    ∃ (top : N.Generator j l) (L : ℂ → ∀ x : SymmetricProductSpace N.Surface N.d,
        TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin N.d → ℂ) x)
      (oab : CoherentOrientation {P | (Δ.pairData i j hij).IsPath P}
        (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
      (oac : CoherentOrientation {P | (Δ.pairData i l hil).IsPath P}
        (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)))
      (f : N.Generator i j → N.Generator i l → ℤ → ℤ),
      Q (Finsupp.single (top, ⟨0, mem_Iic.2 le_rfl⟩) 1) L ∧
      (∀ x v n, n < 0 → f x v n = 0) ∧
      (∀ x v n, (f x v n : ZMod 2) = triangleLevelCount (range ∘ N.curve i)
        (range ∘ N.curve j) (range ∘ N.curve l) (N.w m) L x.1 top.1 v.1 n) ∧
      FlavourLevels.convolve (pairCount Δ hij oab Jij (N.w m)) f =
        FlavourLevels.convolve f (pairCount Δ hil oac Jil (N.w m)) := by
  have : CompactSpace N.Surface := N.isOfType.compactSpace
  obtain ⟨J, ⟨θ, hθ⟩, -⟩ := hQ.exists_path
  obtain ⟨t, ht⟩ := exists_isTorsionAt (P := N.pair j l hjl) hk m hθ
  obtain ⟨q, π, k₀, em, H, hH⟩ := exists_isOnceCrossed (B := N.pair j l hjl) hk m hs ht
  obtain ⟨T, -, hq, hq', hd, hcl, hch, -, top, htop, huniq⟩ := hH.exists_lensTable hk
  obtain ⟨V, hV, hVf⟩ := exists_integralTriangles Δ hij hjl hil Sum.inl_injective hq
    (by rintro (c | ⟨⟩) hc <;> [exact absurd ⟨c, rfl⟩ hc; exact hq']) hk hch m hadm hp hp' htop
  have hcyc := holdsForGenericPath_count_eq_zero Sum.inl_injective hq
    (by rintro (c | ⟨⟩) hc <;> [exact absurd ⟨c, rfl⟩ hc; exact hq']) hk hch hd (fun c => hcl c)
    (Δ.pairData j l hjl) m
  obtain ⟨J₂, hJV, -, ⟨⟨⟨θ₂, hθ₂⟩, hQ₂⟩, h₂⟩, hc⟩ :=
    (Δ.pairData j l hjl).toNearlySymmetricData.exists_generic_near_complexStructure
      ((hQ.and_of_compactSpace (Δ.holdsForGenericPath_isRegularPath hp hp' hjl)).and_of_compactSpace
        hcyc) hV
  obtain rfl := eq_single_of_isTopGenerator Sum.inl_injective hq
    (by rintro (c | ⟨⟩) hc <;> [exact absurd ⟨c, rfl⟩ hc; exact hq']) hk hch m htop huniq
    (hc top htop) hθ₂
  let P : Fin n → Fin n → N.PathOn := fun a b => if a = i then if b = j then Jij else Jil else J₂
  have e₁ : P i j = Jij := (if_pos rfl).trans (if_pos rfl)
  have e₂ : P j l = J₂ := if_neg hij.symm
  have e₃ : P i l = Jil := (if_pos rfl).trans (if_neg hjl.symm)
  have hreg : HoldsForGenericTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j)
      (range ∘ N.curve l) Δ.marked Δ.nearDiagonal Δ.metric (P i j) (P j l) (P i l)
      (Δ.IsRegularFamily p P i j l) := fun T hT => by
    have hab := e₁ ▸ h₁.path
    have hbc := e₂ ▸ h₂.path
    have hac := e₃ ▸ h₃.path
    obtain ⟨hex, G, hGδ, hd, hG⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl hil
      hab hbc hac hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T)
      (fun T _ => Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T) T hT
    exact ⟨hex, G, hGδ, hd, fun L hL => ⟨hG L hL, T, hT, L.2⟩⟩
  obtain ⟨oab, oac, hf⟩ := hVf P (e₂ ▸ hJV) (e₁ ▸ h₁) (e₂ ▸ h₂) (e₃ ▸ h₃) (e₂ ▸ hc top htop)
  have hQ₃ := hQ₂ _ hθ₂
  rw [← e₁, ← e₂, ← e₃] at hQ₃
  obtain ⟨F, hF⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨L, hL, hL'⟩ := FloerTheory.TriangleEdges.exists_family_and ⟨F, hF i j⟩ ⟨F, hF j l⟩ hQ₃ hreg
  obtain ⟨f, hneg, hf₂, hcomm⟩ := hf L hL'
  rw [e₁, e₃, ← pairCount_eq_signedDiscs Δ hij hk m hadm hp hp' h₁,
    ← pairCount_eq_signedDiscs Δ hil hk m hadm hp hp' h₃] at hcomm
  exact ⟨top, L, oab, oac, f, hL, hneg, hf₂, hcomm⟩

end FurtherProofs.ContactClass

end
