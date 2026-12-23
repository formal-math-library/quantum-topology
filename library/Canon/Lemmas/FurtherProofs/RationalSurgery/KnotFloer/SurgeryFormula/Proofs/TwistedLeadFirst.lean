/-
The leading entry of the first twisted map.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelEquivalence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.GenericEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieDomains
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieTriangles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TwistedEntries

/-!
# The leading entry of the first twisted map

Near the complex structure every generic set of families meets those that count the small
triangles of all generators of the lower circles with the first family once.  A triangle of
multiplicity zero from such a generator to its matched one at another first corner would have
weight zero at the far points when the first corners have one level, and then its corner has the
residue of the strand of the generator.  So the entry of multiplicity zero is one.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_meetsGeneric_first`: the families.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.coefficientsAt_firstMap_eq_one`: the entry.
-/

open scoped Manifold ContDiff Topology Real TensorProduct
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} [NeZero m] {ε b c η φ : ℝ}
  {γ δ : Circle → S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) {p : S}
  (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) (Δ : MultiAnalyticData (D.quadruple p hp))
  {P : Type*} {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)
  (wt : Gen F.lower F.core × Fin q → ZMod m) {z : Finset S}

include D

/-- **Families that count the small triangles**: near the complex structure every generic set
meets the families with one triangle of multiplicity zero, modulo two, from each generator of the
first family at the corner of its residue to the matched generator. -/
theorem exists_meetsGeneric_first
    (hsmall : ∀ x : Gen F.lower (shiftedFamily F φ γ),
      IsSmallTriangle (M := D.quadruple p hp) Δ 0 1 2 x.1
        (D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ)).1
        (D.generators hX hη wt (.inl x)).1 z) :
    ∃ O ∈ 𝓝 (complexStructurePath
        (SymmetricProductSpace (D.quadruple p hp).Surface (D.quadruple p hp).d)),
      Plus.MeetsGeneric Δ O 0 1 2 (by decide) (by decide) (by decide) fun _ _ _ L =>
        ∀ x : Gen F.lower (shiftedFamily F φ γ),
          triangleLevelCount (S := (D.quadruple p hp).Surface)
            (range ∘ (D.quadruple p hp).curve 0) (range ∘ (D.quadruple p hp).curve 1)
            (range ∘ (D.quadruple p hp).curve 2) p L x.1
            (D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ)).1
            (D.generators hX hη wt (.inl x)).1 0 = 1 := by
  have : Finite (Gen F.lower (shiftedFamily F φ γ)) :=
    ((D.quadruple p hp).pair 0 1 (by decide)).finite_generator
  have : Finite ↥(torus (range ∘ (D.quadruple p hp).curve 0) ∩
      torus (range ∘ (D.quadruple p hp).curve 2)) :=
    ((D.quadruple p hp).pair 0 2 (by decide)).finite_generator
  choose Dom f hlist _ _ hodd using hsmall
  obtain ⟨O, hO, hcount⟩ := exists_nhds_forall_parity Δ
    (fun x : Gen F.lower (shiftedFamily F φ γ) => x.1)
    (fun x => (D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ)).1)
    (fun x => (D.generators hX hη wt (.inl x)).1) hlist fun x _ => hodd x
  refine ⟨O, hO, fun J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ Q hQ => ?_⟩
  obtain ⟨L, hL, hpar⟩ := hcount J₁ h₁ J₂ h₂ J₃ h₃ p₁ p₂ p₃ Q hQ
  refine ⟨L, hL, fun x => ?_⟩
  refine (MinusTriangle.triangleLevelCount_zero (S := (D.quadruple p hp).Surface)
    (k := 1) (a := range ∘ (D.quadruple p hp).curve 0) (b := range ∘ (D.quadruple p hp).curve 1)
    (c := range ∘ (D.quadruple p hp).curve 2) (fun _ => p) 0 L
    (x : (D.quadruple p hp).Generator 0 1)
    (D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ) : (D.quadruple p hp).Generator 1 2)
    (D.generators hX hη wt (.inl x) : (D.quadruple p hp).Generator 0 2)).symm.trans ?_
  exact (triangleMap_single_tmul_single_apply _ _ _ _ L _ _ _).trans
    ((hpar x).trans (by simp))

variable {e : ℕ} {cs : Fin e → Circle → S} {Q K' C : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S}
  {R : Set ℝ} (Pf : IsFarPicture F cs Q K' C circ lo hi ch qf z p R)
  (G : IsFarGap T φT ι F σ (K' ∪ C) R η)
  {A : ∀ i j, (D.quadruple p hp).Generator i j → ℚ}
  (hA : (D.quadruple p hp).IsLevelSystem z A)
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {τ : ℝ} (hL : IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 1) (range ∘ (D.quadruple p hp).curve 2) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac τ L)

include Pf G hA hL

/-- **A triangle to the matched generator has the corner of the residue.** -/
theorem eq_smallIndex_of_triangle (hι : Topology.IsEmbedding ι)
    {x : Gen F.lower (shiftedFamily F φ γ)}
    (hlevel : A 0 2 (D.generators hX hη wt (.inl x)) =
      A 0 1 x + A 1 2 (D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ)))
    (hcorner : ∀ i j : Fin q, A 1 2 (D.firstCorner ((i : ℕ) : ℤ)) =
      A 1 2 (D.firstCorner ((j : ℕ) : ℤ)))
    (i : Fin q) (u : Weighted.Triangle F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) L x
      (D.firstCorner ((i : ℕ) : ℤ)) (D.generators hX hη wt (.inl x)))
    (hu : IsTriangleMultiplicity p u.1.1 0) : i = D.smallIndex hX hη x := by
  have hz : ∀ w ∈ z, ∀ j, w ∉ circleSet (families F φ γ δ j) := fun w hw j =>
    D.far_notMem Pf G (Pf.subset hw) j
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hd, hw, ha, hc, hb, hsum, -⟩ :=
    D.exists_countedDomain_first hp Δ hz hA hL u hu
  have hw0 : ∑ w ∈ z, f w = 0 := by
    rw [hlevel, hcorner i (D.smallIndex hX hη x), sub_self] at hw
    exact_mod_cast hw.symm
  obtain ⟨top, h1, h2, h3, hend, -, -⟩ := hd.exists_top D Pf G hw0
  have hjγ := fun y (hy : γ (Circle.exp y) ∉ circleSet F.lower ∪
      circleSet (fractionalFamily F δ) ∪ circleSet F.core) => show
      HasJump f γ y (crossCount y (sb F.μ) (eb F.μ)) by
    have := hb.jump F.μ y
    rw [shiftedFamily_self] at this
    exact this fun h => hy (Or.inl h)
  have hjδ := fun y (hy : δ (Circle.exp y) ∉ circleSet F.lower ∪
      circleSet (shiftedFamily F φ γ) ∪ circleSet F.core) => show
      HasJump f δ y (crossCount y (sc F.μ) (ec F.μ)) by
    have := hc.jump F.μ y
    rw [fractionalFamily_self] at this
    exact this fun h => hy (Or.inl h)
  obtain ⟨-, ⟨k, hk⟩, -⟩ := D.tie_first hX hη wt hd.const h1 h2 h3 hend hι ((i : ℕ) : ℤ)
    (x := x) (x' := x) rfl hb.start hb.finish hc.start hc.finish hjγ hjδ hsum
  refine Fin.ext ?_
  have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  have h4 : ((i : ℕ) : ℤ) % q = smallStrand n (D.meridianCrossing hX hη x) % q := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.emod_eq_zero_of_dvd ⟨k, hk⟩]
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast i.2)] at h4
  simp only [smallIndex]
  rw [← h4]
  simp

variable {N : ℕ} {Jαγ Jαδ Jαβ Jγδ Jδβ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {κ : Type*} {θ' : κ → Gen (fractionalFamily F δ) F.core}

/-- **The leading entry of the first map**: one at multiplicity zero from a generator of the
first family to the matched generator. -/
theorem coefficientsAt_firstMap_eq_one (hι : Topology.IsEmbedding ι) (hN : 0 < N)
    {θ : Fin q → Gen (shiftedFamily F φ γ) (fractionalFamily F δ)}
    (hθ : ∀ i, θ i = D.firstCorner ((i : ℕ) : ℤ))
    (h : TwistedInputs N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
      (twistedPoints F p) Jαγ Jαδ Jαβ Jγδ Jδβ L K₂ K₃ K₄ Jr θ θ')
    (hcount : ∀ x : Gen F.lower (shiftedFamily F φ γ),
      triangleLevelCount (range ∘ F.lower) (range ∘ shiftedFamily F φ γ)
        (range ∘ fractionalFamily F δ) p L x.1
        (D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ)).1
        (D.generators hX hη wt (.inl x)).1 0 = 1)
    (hlevel : ∀ x, A 0 2 (D.generators hX hη wt (.inl x)) =
      A 0 1 x + A 1 2 (D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ)))
    (hcorner : ∀ i j : Fin q, A 1 2 (D.firstCorner ((i : ℕ) : ℤ)) =
      A 1 2 (D.firstCorner ((j : ℕ) : ℤ)))
    (x : Gen F.lower (shiftedFamily F φ γ)) :
    coefficientsAt (firstMap N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
      (twistedPoints F p) L θ) x (D.generators hX hη wt (.inl x)) 0 = 1 := by
  rw [h.coefficientsAt_firstMap x _ (n := 0) (by exact_mod_cast hN),
    Finset.sum_eq_single (D.smallIndex hX hη x) (fun i _ hi => ?_)
      fun h' => absurd (Finset.mem_univ _) h',
    hθ]
  · exact hcount x
  by_contra hne
  rw [MinusTriangle.triangleLevelCount_eq_natCard h.family₀ h.family₁ h.family₂ h.crosses₀₁
    h.crosses₁₂ h.crosses₀₂ (h.triangles₁.off 0), hθ] at hne
  obtain ⟨u, hu⟩ := exists_of_natCard_ne_zero hne
  exact hi (D.eq_smallIndex_of_triangle hp Δ hX hη wt Pf G hA hL hι (hlevel x) hcorner i u hu)

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
