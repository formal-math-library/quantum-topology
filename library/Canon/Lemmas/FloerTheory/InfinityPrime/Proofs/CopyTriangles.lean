/-
Lemmas only: exactly one triangle of multiplicity zero at regions of small translates.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.Proofs.RegionTriangle
import Canon.Lemmas.FloerAnalysis.HS.NearbyFamilies
import Canon.Lemmas.FloerAnalysis.HS.TopTriangleList
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts
import Canon.Lemmas.FloerAnalysis.TRI.MultiDiagramDomains

/-!
# One triangle at a copy

Let disjoint regions of small translates join three generators, miss the basepoint and leave no
periodic domain that is non-negative outside them.  Then along families near the complex
structure the rigid triangles of multiplicity zero at the generators are those of the product of
the regions, so exactly one, and one family of every generic set serves finitely many such
triples.

## Main definitions

* `FloerTheory.InfinityPrime.HasCopyRegions`: the regions.

## Main results

* `FloerTheory.InfinityPrime.eventually_card_levelTriangle_copy`: one triangle along sequences.
* `FloerTheory.InfinityPrime.exists_nhds_forall_card_copy`: one family for finitely many triples.
-/

open Set Filter Function Complex HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open scoped Manifold Topology ENNReal

noncomputable section

namespace FloerTheory.InfinityPrime

variable {n : ℕ} {M : MultiDiagram n} {i j l : Fin n}

/-- Disjoint regions of small translates with the vertices `x`, `y`, `v`, off the basepoints,
outside which no periodic domain but zero is non-negative. -/
def HasCopyRegions (x : M.Generator i j) (y : M.Generator j l) (v : M.Generator i l) : Prop :=
  ∃ (τ : Equiv.Perm (Fin M.d)) (K E : Fin M.d → Set M.Surface) (Φ : Fin M.d → M.Surface → ℂ)
    (Ψ : Fin M.d → ℂ → M.Surface) (χ : Fin M.d → OpenPartialHomeomorph M.Surface ℂ),
    (∀ k, HS.IsTranslateRegion (circleSet (M.curve i)) (M.curve i k) (M.curve j (τ k))
      (M.curve l (τ k)) (K k) (E k) (Φ k) (Ψ k) (χ k)) ∧
    Pairwise (onFun Disjoint K) ∧
    (∀ k, circleSet (M.curve j) ∩ K k ⊆ range (M.curve j (τ k))) ∧
    (∀ k, circleSet (M.curve l) ∩ K k ⊆ range (M.curve l (τ k))) ∧
    x.1 = SymmetricProductSpace.mk (fun k => Ψ k (-I)) ∧
    y.1 = SymmetricProductSpace.mk (fun k => Ψ k (-1)) ∧
    v.1 = SymmetricProductSpace.mk (fun k => Ψ k I) ∧
    (∀ m k, M.w m ∉ K k) ∧
    ∀ φ, M.IsMultiPeriodicDomain φ →
      (∀ p ∉ ⋃ a, ⋃ c, range (M.curve a c), p ∉ ⋃ k, K k → 0 ≤ φ p) →
      ∀ p ∉ ⋃ a, ⋃ c, range (M.curve a c), φ p = 0

variable (Δ : MultiAnalyticData M) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞}
  [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : M.IsAdmissible) (hk : M.k = 1) (m₀ : Fin M.k)
include hij hjl hil hp hp' hadm hk

/-- **One triangle of multiplicity zero** eventually along families that tend to the complex
structure. -/
theorem eventually_card_levelTriangle_copy {x : M.Generator i j} {y : M.Generator j l}
    {v : M.Generator i l} (h : HasCopyRegions x y v)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)}
    (hJ : ∀ r k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J r k))
    (hlim : ∀ k, Tendsto (fun r => J r k) atTop (𝓝 (complexStructurePath _)))
    {L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)}
    (hL : ∀ r, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J r 0) (J r 1) (J r 2) 1 (L r))
    (hLlim : Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace M.Surface M.d))) :
    ∀ᶠ r in atTop, Nat.card (MinusTriangle.LevelTriangle (M.curve i) (M.curve j) (M.curve l)
      (M.w m₀) (L r) x y v 0) = 1 := by
  classical
  obtain ⟨τ, K, E, Φ, Ψ, χ, hR, hdisj, hsecond, hthird, hx, hy, hv, hwK, hzero⟩ := h
  have hKcl : IsClosed (⋃ k, K k) := isClosed_iUnion_of_finite fun k =>
    ((hR k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hR k).region.inv_continuousOn).isClosed
  set D : Set M.Surface := {q | q ∉ (⋃ a, ⋃ c, range (M.curve a c)) ∧ q ∉ ⋃ k, K k} with hD
  have hall : ∀ {q}, q ∈ D → ∀ a, q ∉ circleSet (M.curve a) := fun hq a h =>
    hq.1 (mem_iUnion.2 ⟨a, h⟩)
  have hwD : range M.w ⊆ D := by
    rintro _ ⟨m, rfl⟩
    exact ⟨M.w_notMem_familySet m, fun h => (mem_iUnion.1 h).elim fun k hk' => hwK m k hk'⟩
  have hdense : (⋃ k, K k)ᶜ ⊆ closure D := fun q hq =>
    closure_mono (fun q (hq : q ∈ (⋃ k, K k)ᶜ ∩ (⋃ a, ⋃ c, range (M.curve a c))ᶜ) =>
        (show q ∈ D from ⟨hq.2, hq.1⟩))
      (M.dense_compl_curves.open_subset_closure_inter hKcl.isOpen_compl hq)
  have hoff : ∀ q ∈ D,
      q ∉ circleSet (M.curve i) ∪ circleSet (M.curve j) ∪ circleSet (M.curve l) := fun q hq h => by
    rcases h with (h | h) | h
    exacts [hall hq i h, hall hq j h, hall hq l h]
  have hDK : ∀ q ∈ D, ∀ k, q ∉ K k := fun q hq k h => hq.2 (mem_iUnion.2 ⟨k, h⟩)
  obtain ⟨u, hu, -, -, hmult, -⟩ := HS.exists_translateTriangle (M.isCurveFamily_curve i)
    (M.isCurveFamily_curve j) (M.isCurveFamily_curve l) τ hR hdisj
    (fun k q hq h => h.imp (fun h => hsecond k ⟨h, hq⟩) fun h => hthird k ⟨h, hq⟩)
    hx hy hv hdense hoff hDK
  set ψ₀ : M.TriClass x y v := Quot.mk _ ⟨u, hu⟩
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  have hw₀ : ∀ {ψ : M.TriClass x y v}, IsTriangleMultiplicity (M.w m₀) ψ 0 →
      IsWFreeTriangle M.w ψ := fun {ψ} h0 m r => by
    obtain rfl := Subsingleton.elim m m₀
    refine ⟨fun hr => ?_, fun hr => hr ▸ h0⟩
    exact (existsUnique_isTriangleMultiplicity (M.w_notMem_circle' _ i) (M.w_notMem_circle' _ j)
      (M.w_notMem_circle' _ l) ψ).unique hr h0
  filter_upwards [FarFloer.Signs.eventually_ncard_regionTriangle Δ hij hjl hil hp hp' hadm τ hR
    hdisj hsecond hthird hx hy hv hwD hdense hoff hDK hJ hlim hL hLlim] with r hr
  -- a rigid triangle of multiplicity zero vanishes outside the regions
  have hclass : ∀ t : MinusTriangle.LevelTriangle (M.curve i) (M.curve j) (M.curve l) (M.w m₀)
      (L r) x y v 0, ∀ q ∈ D, IsTriangleMultiplicity q t.1.1.1 0 := by
    intro t q hq
    obtain ⟨A, hA, hAm⟩ := M.exists_triangleDomain hij hjl hil t.1.1.1 (hw₀ t.2)
    obtain ⟨A₀, hA₀, hA₀m⟩ := M.exists_triangleDomain hij hjl hil ψ₀
      (hw₀ (hmult _ (hwD ⟨m₀, rfl⟩)))
    have hval₀ : ∀ q ∈ D, A₀ q = 0 := fun q hq => ((hA₀m q hq.1 0).1 (hmult q hq)).symm
    have h0 := hzero _ (M.isMultiPeriodicDomain_sub hA hA₀) (fun q hq hqK => by
      rw [hval₀ q ⟨hq, hqK⟩, sub_zero]
      exact (Δ.multiplicity_nonneg_of_triangle (hL r) t.1.2.2 hq ((hAm q hq _).2 rfl)).1) q hq.1
    rw [hval₀ q hq, sub_zero] at h0
    exact (hAm q hq.1 0).2 h0.symm
  rw [← hr, ← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective (fun t => ⟨t.1.2.1, t.1.1.1, hclass t, fun μ =>
    ⟨fun hμ => (Polygon.existsUnique_isTriangleIndex (M.isCurveFamily_curve i)
      (M.isCurveFamily_curve j) (M.isCurveFamily_curve l) (M.transverse i j hij)
      (M.transverse j l hjl) (M.transverse i l hil) t.1.1.1).unique hμ t.1.1.2,
      fun e => e ▸ t.1.1.2⟩, t.1.2.2⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨⟨ψ, hψ⟩, w, hw⟩, hm⟩ ⟨⟨⟨ψ', hψ'⟩, w', hw'⟩, hm'⟩ e
    obtain rfl : w = w' := congrArg Subtype.val e
    obtain rfl : ψ = ψ' := hw.choose_spec.1.symm.trans hw'.choose_spec.1
    rfl
  · rintro ⟨w, ψ, hzero', hμ, hw⟩
    exact ⟨⟨⟨⟨ψ, (hμ 0).2 rfl⟩, w, hw⟩, hzero' _ (hwD ⟨m₀, rfl⟩)⟩, rfl⟩

/-- **One family with one triangle at each of finitely many copies**, in every generic set near
the complex structure. -/
theorem exists_nhds_forall_card_copy {ι : Type*} [Finite ι] (x : ι → M.Generator i j)
    (y : M.Generator j l) (v : ι → M.Generator i l) (h : ∀ a, HasCopyRegions (x a) y (v a)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData i j hij).IsPath J₁ →
        (Δ.pairData j l hjl).IsPath J₂ → (Δ.pairData i l hil).IsPath J₃ →
        ∀ P, HoldsForGenericTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
            (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ P →
          ∃ L, P L ∧ ∀ a, Nat.card (MinusTriangle.LevelTriangle (M.curve i) (M.curve j)
            (M.curve l) (M.w m₀) L (x a) y (v a) 0) = 1 := by
  obtain ⟨_, hJ₀⟩ := Δ.exists_isNearlySymmetric
  exact FloerAnalysis.exists_nhds_forall_generic (hJ₀ i j).1 (hJ₀ j l).1
    fun J hJ hlim L hL hLlim => eventually_all.2 fun a =>
      eventually_card_levelTriangle_copy Δ hij hjl hil hp hp' hadm hk m₀ (h a) hJ hlim hL hLlim

end FloerTheory.InfinityPrime

end
