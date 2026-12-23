/-
The leading entries of the second map of the twisted surgery triangle.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.HS.TriangleLevel
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Proofs.TopCounts
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.TriangleFredholmAtComplexStructure
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Plus.Proofs.GenericEnds
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedRigid
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedSpiralOdd
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTriangle

/-!
# The spiral gives the leading entries of the second map

At a matched generator of a copy of a labelled generator the spiral is a class of triangles to
the corner and the generator of the cores that vanishes at the far points, so their levels add
up.  All rigid triangles at these vertices with multiplicity zero at the basepoint are in such
classes, so their label is that of the copy, and near the complex structure some family of every
generic set has an odd number of them for each copy at once.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.level_spiral`: the levels along a spiral.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_nhds_meetsGeneric_second`: the odd counts.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Manifold3 Manifold3.TunnelFilling HeegaardFloer HeegaardFloer.CurveFamily
  FloerAnalysis FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
  FloerAnalysis.Weighted
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K₀ : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K₀} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Q K C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {R : Set ℝ}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) [NeZero m]
  (Pic : IsFarPicture F cs Q K C circ lo hi ch qf z p R)
  (G : IsFarGap T φT ι F σ (K ∪ C) R η)
  {P : Type*} {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)
  (wt : Gen F.lower F.core × Fin q → ZMod m)
  (θ' : Fin q → Gen (fractionalFamily F δ) F.core)
  (hθ' : ∀ k, (θ' k).1 = SymmetricProductSpace.mk fun j =>
    fractionalFamily F δ j (spiralCorner F.μ a₀ δ₀ q (n + q * m) k j))

omit [TopologicalSpace Y] [ChartedSpace E3 Y] [Nonempty S] in
/-- The parameters of the generator of the cores form a crossing tuple. -/
theorem isCrossingTuple_torusParam (y : Gen F.lower F.core) :
    IsCrossingTuple (range ∘ F.lower) F.core (torusParam F.core y.1) :=
  (generatorEquiv F.isCurveFamily_core (range ∘ F.lower) y).2

include D Pic G hX hη hθ'

/-- **The levels along a spiral.**  The level of a generator of the cores is the sum of those of
each matched generator and its corner. -/
theorem level_spiral {A : ∀ i j, (D.quadruple p (D.base_notMem Pic G)).Generator i j → ℚ}
    (hA : (D.quadruple p (D.base_notMem Pic G)).IsLevelSystem z A) (y : Gen F.lower F.core)
    (k : Fin q) (l : ZMod m) :
    A 0 2 (D.generators hX hη wt (.inr ((y, k), l))) = A 0 3 y - A 2 3 (θ' k) := by
  have hρ := isCrossingTuple_torusParam y
  have hP := D.isCutPosition_spiralHeight hρ k (l - wt (y, k))
  obtain ⟨ψ, -, -, -, -, -, -, hO⟩ := WindingFrame.IsCutPosition.exists_class
    (M := D.quadruple p (D.base_notMem Pic G)) (i := 0) (j := 2) (l := 3) hP rfl rfl
    (x := D.generators hX hη wt (.inr ((y, k), l))) (y := θ' k) (v := y)
    (D.spiral_start_eq hρ k _ p (D.base_notMem Pic G) hX hη rfl)
    (D.spiral_top_eq k (l - wt (y, k)) p (D.base_notMem Pic G) (hθ' k))
    (D.spiral_core_eq hρ k (l - wt (y, k)) p (D.base_notMem Pic G)
      (mk_torusParam y.2.2).symm)
  refine (eq_sub_of_add_eq (Eq.symm ?_))
  refine HS.level_eq_of_avoids (Q := D.quadruple p (D.base_notMem Pic G)) (by decide) (by decide)
    ψ ((D.quadruple p (D.base_notMem Pic G)).isWFreeTriangle_of_zero fun _ => hO p ?_ ?_)
    (fun u hu => hO u ?_ ?_) (Finset.Subset.refl z) hA
  · exact fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact D.basepoint_notMem_spiral hρ k _ p (fun j r => base_band_ne Pic j r) i hi
  · exact fun hm => (mem_iUnion.1 hm).elim fun i hi => D.base_notMem Pic G i hi
  · exact fun hm => by
      obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.1 hm
      exact Pic.strip i r ((hP.abs_snd_le hr).trans (by norm_num))
        (Or.inl (Pic.far.subset (Pic.subset hu)))
  · exact fun hm => (mem_iUnion.1 hm).elim fun i hi => D.far_notMem Pic G (Pic.subset hu) i hi

/-- **The triangles of the leading entry** are the rigid ones at the spiral: their label is that
of the copy. -/
theorem natCard_spiral (Δ : MultiAnalyticData (D.quadruple p (D.base_notMem Pic G)))
    (y : Gen F.lower F.core) (k : Fin q) (l : ZMod m)
    {Jab Jbc Jac : (D.quadruple p (D.base_notMem Pic G)).PathOn} {τ : ℝ}
    {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
      TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
    (hfam : IsTriangleFamily (range ∘ (D.quadruple p (D.base_notMem Pic G)).curve 0)
      (range ∘ (D.quadruple p (D.base_notMem Pic G)).curve 2)
      (range ∘ (D.quadruple p (D.base_notMem Pic G)).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac τ L) :
    Nat.card {s : Weighted.Triangle F.lower (fractionalFamily F δ) F.core L
        (D.generators hX hη wt (.inr ((y, k), l))) (θ' k) y //
      IsTriangleMultiplicity (twistedPoints F p 0) s.1.1 0 ∧
        ∃ nw nz, IsTriangleMultiplicity (twistedPoints F p 1) s.1.1 nw ∧
          IsTriangleMultiplicity (twistedPoints F p 2) s.1.1 nz ∧
            (nz : ZMod m) - (nw : ZMod m) = l - wt (y, k)} =
      (rigidTriangles (range ∘ F.lower) (range ∘ fractionalFamily F δ) (range ∘ F.core)
        (fun _ : Fin 1 => p) L
        (D.generators hX hη wt (.inr ((y, k), l))).1 (θ' k).1 y.1).ncard := by
  have hρ := isCrossingTuple_torusParam y
  have hpt : ∀ h : ℝ, |h| = 1 / 4 → ∀ i, F.band F.μ (F.s₀, h) ∉ circleSet (families F φ γ δ i) := by
    intro h hh i hi
    have := D.segment_notMem hh.le
    simp only [mem_union, not_or] at this
    fin_cases i
    exacts [this.1.1 hi, this.1.2 hi, this.2 hi, band_radius_notMem_core
      (fun e => by norm_num [e] at hh) (hh.trans_lt (by norm_num)) hi]
  have he : rigidTriangles (range ∘ F.lower) (range ∘ fractionalFamily F δ) (range ∘ F.core)
      (fun _ : Fin 1 => p) L
      (D.generators hX hη wt (.inr ((y, k), l))).1 (θ' k).1 y.1 =
      trianglesVanishingAt (D.quadruple p (D.base_notMem Pic G)) 0 2 3 L
        (D.generators hX hη wt (.inr ((y, k), l))).1 (θ' k).1 y.1
        (range (D.quadruple p (D.base_notMem Pic G)).w) := by
    ext u
    constructor
    · rintro ⟨ψ, hψ, h⟩
      exact ⟨ψ, forall_mem_range.2 fun i => (hψ i 0).2 rfl, h⟩
    · rintro ⟨ψ, hψ, h⟩
      exact ⟨ψ, (D.quadruple p (D.base_notMem Pic G)).isWFreeTriangle_of_zero fun i =>
        hψ _ ⟨i, rfl⟩, h⟩
  rw [he]
  refine Eq.trans ?_ (natCard_triangles_vanishing (M := (D.quadruple p (D.base_notMem Pic G)))
    (i := 0) (j := 2) (l := 3)
    (by decide) (by decide) (by decide) L (D.generators hX hη wt (.inr ((y, k), l))) (θ' k) y
    (range (D.quadruple p (D.base_notMem Pic G)).w))
  refine Nat.card_congr (Equiv.subtypeEquivRight fun s => ⟨fun h => ?_, fun h => ?_⟩)
  · rintro _ ⟨i, rfl⟩
    exact h.1
  · have h0 : IsTriangleMultiplicity p s.1.1 0 := h _ ⟨(0 : Fin 1), rfl⟩
    have hoff : ∀ x : ℝ, |x| = 1 / 4 → F.band F.μ (F.s₀, x) ∉
        (⋃ i, ⋃ c, range ((D.quadruple p (D.base_notMem Pic G)).curve i c) : Set S) :=
      fun x hx hm =>
      (mem_iUnion.1 hm).elim fun i hi => hpt x hx i hi
    have hu := fun x (hx : |x| = (1 / 4 : ℝ)) => existsUnique_isTriangleMultiplicity
      ((D.quadruple p (D.base_notMem Pic G)).notMem_circle (hoff x hx) 0)
      ((D.quadruple p (D.base_notMem Pic G)).notMem_circle (hoff x hx) 2)
      ((D.quadruple p (D.base_notMem Pic G)).notMem_circle (hoff x hx) 3)
      (p := F.band F.μ (F.s₀, x)) s.1.1
    obtain ⟨nw, hnw, -⟩ := hu (-(1 / 4)) (by norm_num)
    obtain ⟨nz, hnz, -⟩ := hu (1 / 4) (by norm_num)
    refine ⟨h0, nw, nz, hnw, hnz, ?_⟩
    simpa using (D.spiral_label hρ k (l - wt (y, k)) p (D.base_notMem Pic G)
      (fun j r => base_band_ne Pic j r)
      (D.isRigidOutside Pic G (D.isCutPosition_spiralHeight hρ k (l - wt (y, k)))) hX hη
      (x := D.generators hX hη wt (.inr ((y, k), l))) rfl (hθ' k) (mk_torusParam y.2.2).symm Δ
      hfam ((D.quadruple p (D.base_notMem Pic G)).isWFreeTriangle_of_zero fun _ => h0)
      s.2.2 hnw hnz).2

/-- **The odd counts.**  Near the complex structure every generic set holds a family with an odd
number of the triangles of every leading entry. -/
theorem exists_nhds_meetsGeneric_second
    (Δ : MultiAnalyticData (D.quadruple p (D.base_notMem Pic G))) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace
        (D.quadruple p (D.base_notMem Pic G)).Surface (D.quadruple p (D.base_notMem Pic G)).d)),
      Plus.MeetsGeneric Δ O 0 2 3 (by decide) (by decide) (by decide)
        fun _ _ _ L => ∀ d : (Gen F.lower F.core × Fin q) × ZMod m,
          (Nat.card {s : Weighted.Triangle F.lower (fractionalFamily F δ) F.core
              (show ℂ → ∀ x : SymmetricProductSpace S (t + 1),
                TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x
                from L)
              (D.generators hX hη wt (.inr d)) (θ' d.1.2) d.1.1 //
            IsTriangleMultiplicity (twistedPoints F p 0) s.1.1 0 ∧
              ∃ nw nz, IsTriangleMultiplicity (twistedPoints F p 1) s.1.1 nw ∧
                IsTriangleMultiplicity (twistedPoints F p 2) s.1.1 nz ∧
                  (nz : ZMod m) - (nw : ZMod m) = d.2 - wt d.1} : ZMod 2) = 1 := by
  have : T2Space S := F.isOfType.t2Space
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Finite ((D.quadruple p (D.base_notMem Pic G)).Generator 0 3) :=
    ((D.quadruple p (D.base_notMem Pic G)).pair 0 3 (by decide)).finite_generator
  have : Finite (Gen F.lower F.core) := this
  obtain ⟨hfred, hindex⟩ := Δ.hasTriangleFredholm_and_index_complexStructurePath
    (p := (3 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top (i := 0) (j := 2) (l := 3)
    (by decide) (by decide) (by decide) 1
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨O, hO, h⟩ := exists_nhds_forall_generic (hJ₀ 0 2).1 (hJ₀ 2 3).1
    (Q := fun L => ∀ d : (Gen F.lower F.core × Fin q) × ZMod m,
      Odd (rigidTriangles (range ∘ (D.quadruple p (D.base_notMem Pic G)).curve 0)
        (range ∘ (D.quadruple p (D.base_notMem Pic G)).curve 2)
        (range ∘ (D.quadruple p (D.base_notMem Pic G)).curve 3)
        (D.quadruple p (D.base_notMem Pic G)).w L
        (D.generators hX hη wt (.inr d)).1 (θ' d.1.2).1 d.1.1.1).ncard)
    fun J hJ hlim L hL hLlim => eventually_all.2 fun ⟨⟨y, k⟩, l⟩ =>
      D.eventually_odd_rigid_spiral (isCrossingTuple_torusParam y) k (l - wt (y, k)) p
        (D.base_notMem Pic G)
        (fun j r => base_band_ne Pic j r)
        (D.isRigidOutside Pic G
          (D.isCutPosition_spiralHeight (isCrossingTuple_torusParam y) k (l - wt (y, k))))
        hX hη (x := D.generators hX hη wt (.inr ((y, k), l))) (y := θ' k) (v := y) rfl (hθ' k)
        (mk_torusParam y.2.2).symm Δ (r := (3 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top hfred
        hindex hJ hlim hL hLlim
  refine ⟨O, hO, fun J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃ Pr hPr => ?_⟩
  obtain ⟨L, ⟨hPL, τ, hfam⟩, hL⟩ := h J₁ m₁ J₂ m₂ J₃ m₃ p₁ p₂ p₃
    (fun L => Pr L ∧ ∃ T, IsTriangleFamily (range ∘ (D.quadruple p (D.base_notMem Pic G)).curve 0)
      (range ∘ (D.quadruple p (D.base_notMem Pic G)).curve 2)
        (range ∘ (D.quadruple p (D.base_notMem Pic G)).curve 3)
      Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ T L) fun T hT => by
    obtain ⟨hne, G', hG, hGd, hGP⟩ := hPr T hT
    exact ⟨hne, G', hG, hGd, fun J hJ => ⟨hGP J hJ, T, J.2⟩⟩
  exact ⟨L, hPL, fun ⟨⟨y, k⟩, l⟩ => (D.natCard_spiral Pic G hX hη wt θ' hθ' Δ y k l hfam).symm ▸
    ZMod.natCast_eq_one_iff_odd.2 (hL ((y, k), l))⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
