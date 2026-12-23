/-
Triangles with a long neck of each multiplicity.
-/
import Canon.FloerAnalysis.Naturality.Continuation
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Proofs.Count
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Proofs.Generic
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# The levels of a long neck

The multiplicity of a triangle with a long neck is the sum of those of the two pieces of the pair it
is near.  So the numbers of the triangles of each multiplicity are the convolution of those of the
triangles of `F` with those of the discs of `S`.

## Main results

* `FloerAnalysis.MultiAnalyticData.NeckInputs.natCast_ncard_neckPairs`: the pairs.
* `FloerAnalysis.MultiAnalyticData.NeckInputs.eventually_triangleLevelCount_eq`: the triangles.
* `FloerAnalysis.MultiAnalyticData.NeckInputs.exists_generic_triangleLevelCount_eq`: those of a
  generic family.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open Continuation (discs)

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {Jij Jjl J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T₀ T' : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set (D.Generator i j)} {B : Set (D.Generator j l)}
  {C : Set (D.Generator i l)} {M : ℕ} (H : Δ.NeckInputs p Jij Jjl J J' F T₀ S T' A B C M)
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {q : D.Surface}
  (hq : q ∉ ⋃ c, familySet D.curve c) {n : ℤ}

include H hij hjl hil hq in
/-- **The number of pairs of each multiplicity.** -/
theorem NeckInputs.natCast_ncard_neckPairs (hx : x ∈ A) (hy : y ∈ B) (hv : v ∈ C)
    (hM : ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      IsTriangleMultiplicity q ψ n →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) :
    ((D.neckPairs F S {ψ : D.TriClass x y v |
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
        IsTriangleMultiplicity q ψ n ∧
        ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k}).ncard : ZMod 2) =
      FlavourLevels.convolve (fun (x : A) (v : C) => triangleLevelCount (range ∘ D.curve i)
          (range ∘ D.curve j) (range ∘ D.curve l) q F x.1.1 y.1 v.1.1)
        (fun v v' : C => continuationCount (range ∘ D.curve i) (range ∘ D.curve l) q
          (fun s t => S t s) v.1.1 v'.1.1) ⟨x, hx⟩ ⟨v, hv⟩ n := by
  classical
  set Λ := {ψ : D.TriClass x y v |
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
    IsTriangleMultiplicity q ψ n ∧ ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k}
  have hΛ : ∀ ψ ∈ Λ, ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ) :=
    fun ψ hψ => hM ψ hψ.1 hψ.2.1 hψ.2.2
  have hfin := (H.finite_neckPairs hil hx hy hv hΛ).to_subtype
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have : Fintype C := Fintype.ofFinite C
  have hoff : ∀ a k, q ∉ (range ∘ D.curve a) k := fun a k => D.notMem_circle hq a k
  -- the triangles and the discs of one multiplicity
  let AF : C → ℤ → Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := fun v' k =>
    {u | ∃ ψ : D.TriClass x y v'.1,
      (∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ↔
        μ = 0) ∧ (∀ m, IsTriangleMultiplicity q ψ m ↔ m = k) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F ψ}
  let AS : C → ℤ → Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) := fun v' k =>
    {w | ∃ φ : D.DiscClass v'.1 v,
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve l)
        φ μ ↔ μ = 0) ∧
      (∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve l)
        q φ m ↔ m = k) ∧
      w ∈ discs S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v'.1.1 v.1 φ}
  have hindex : ∀ {v' : D.Generator i l} {c : D.TriClass x y v'} {φ : D.DiscClass v' v},
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 →
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ 0 →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        (spliceThird c φ) 0 := fun hc hφ =>
    add_zero (0 : ℤ) ▸ Polygon.isTriangleIndex_spliceThird (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) hc hφ
  have hnonneg : ∀ {v' : D.Generator i l} {c : D.TriClass x y v'} {φ : D.DiscClass v' v} {u w},
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F c →
      w ∈ discs S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v'.1 v.1 φ →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z (spliceThird c φ) k → 0 ≤ k := by
    intro v' c φ u w hu hw z hz k hk
    have hz := Δ.marked_finite_and_off.2 z hz
    have hzo : ∀ a k, z ∉ (range ∘ D.curve a) k := fun a k => D.notMem_circle hz a k
    obtain ⟨m, hm, -⟩ := existsUnique_isTriangleMultiplicity (hzo i) (hzo j) (hzo l) c
    obtain ⟨m', hm', -⟩ := CLS.existsUnique_hasClassMultiplicity (hzo i) (hzo l) φ
    have h0 := H.zero_le_multiplicity hil hu hw hz hm hm'
    rw [(existsUnique_isTriangleMultiplicity (hzo i) (hzo j) (hzo l) _).unique hk
      (isTriangleMultiplicity_spliceThird (hzo i) (hzo j) (hzo l) hm hm')]
    exact add_nonneg h0.1 h0.2
  let f : (Σ (v' : C) (k : ↥(Finset.Icc (0 : ℤ) n)), AF v' k.1 × AS v' (n - k.1)) →
      D.neckPairs F S Λ := fun t => ⟨(t.2.2.1.1, t.2.2.2.1), by
    obtain ⟨v', k, ⟨u, c, hc, hck, hu⟩, w, φ, hφ, hφk, hw⟩ := t
    exact ⟨v'.1, c, φ, (hc 0).2 rfl, (hφ 0).2 rfl, hu, hw, hindex ((hc 0).2 rfl) ((hφ 0).2 rfl),
      add_sub_cancel k.1 n ▸ isTriangleMultiplicity_spliceThird (hoff i) (hoff j) (hoff l)
        ((hck _).2 rfl) ((hφk _).2 rfl), hnonneg hu hw⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨v', k, ⟨u, c, hc, hck, hu⟩, w, φ, hφ, hφk, hw⟩
        ⟨v'', k', ⟨u', c', hc', hck', hu'⟩, w', φ', hφ', hφk', hw'⟩ e
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (congrArg Subtype.val e)
      have hI : ‖(I : ℂ)‖ ≤ 1 := by simp
      obtain rfl : v' = v'' := Subtype.ext (Subtype.ext
        ((hu.1.2.2.1 ⟨I, mem_closedBall_zero_iff.2 hI⟩ rfl).symm.trans (hu'.1.2.2.1 _ rfl)))
      obtain rfl : c = c' := hu.2.1.symm.trans hu'.2.1
      obtain rfl : k = k' := Subtype.ext ((hck' _).1 ((hck _).2 rfl))
      rfl
    · rintro ⟨⟨u, w⟩, v', c, φ, hc, hφ, hu, hw, -, hn, -⟩
      obtain ⟨k, hk, hk'⟩ := existsUnique_isTriangleMultiplicity (hoff i) (hoff j) (hoff l) c
      obtain ⟨m, hm, hm'⟩ := CLS.existsUnique_hasClassMultiplicity (hoff i) (hoff l) φ
      have h0 := H.zero_le_multiplicity hil hu hw hq hk hm
      have hkm : k + m = n := (existsUnique_isTriangleMultiplicity (hoff i) (hoff j) (hoff l)
        _).unique (isTriangleMultiplicity_spliceThird (hoff i) (hoff j) (hoff l) hk hm) hn
      refine ⟨⟨⟨v', (H.bottom.mem_iff φ).2 hv⟩, ⟨k, Finset.mem_Icc.2 ⟨h0.1, by omega⟩⟩,
        ⟨u, c, fun μ => ⟨fun h => ?_, fun h => h ▸ hc⟩, fun a => ⟨hk' a, fun h => h ▸ hk⟩, hu⟩,
        ⟨w, φ, fun μ => ⟨fun h => ?_, fun h => h ▸ hφ⟩, fun a =>
          ⟨fun h => (hm' a h).trans (by dsimp only; omega), fun h => by
            rwa [show a = m by dsimp only at h; omega]⟩, hw⟩⟩, rfl⟩
      · exact (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
          (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
          (D.transverse j l hjl) (D.transverse i l hil) c).unique h hc
      · exact (DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve i)
          (D.isCurveFamily_curve l) (D.transverse i l hil) φ).unique h hφ
  have := Finite.of_injective f hf.1
  have h₁ := fun v' => Finite.of_injective (Sigma.mk (β := fun v' : C =>
    Σ k : ↥(Finset.Icc (0 : ℤ) n), AF v' k.1 × AS v' (n - k.1)) v') sigma_mk_injective
  have h₂ := fun v' k => Finite.of_injective (Sigma.mk (β := fun k : ↥(Finset.Icc (0 : ℤ) n) =>
    AF v' k.1 × AS v' (n - k.1)) k) sigma_mk_injective
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_of_bijective f hf, Nat.card_sigma, Nat.cast_sum,
    FlavourLevels.convolve, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun v' _ => ?_
  rw [Nat.card_sigma, Nat.cast_sum]
  refine Eq.trans ?_ (Finset.sum_coe_sort (Finset.Icc (0 : ℤ) n) _)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Nat.card_prod, Nat.cast_mul]
  rfl

include H hij hjl hil hq in
/-- **The number of triangles with a long neck of each multiplicity** up to a bound. -/
theorem NeckInputs.eventually_triangleLevelCount_eq [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
    (hp : 2 < p) (hp' : p ≠ ⊤) {b : ℤ}
    (hM : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ≤ b, IsTriangleMultiplicity q ψ n) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) :
    ∀ᶠ T in atTop, ∀ (x : A) (y : B) (v : C), ∀ n ≤ b,
      triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q
          (insertTop T F fun s t => S t s) x.1.1 y.1.1 v.1.1 n =
        FlavourLevels.convolve (fun (x : A) (v : C) => triangleLevelCount (range ∘ D.curve i)
            (range ∘ D.curve j) (range ∘ D.curve l) q F x.1.1 y.1.1 v.1.1)
          (fun v v' : C => continuationCount (range ∘ D.curve i) (range ∘ D.curve l) q
            (fun s t => S t s) v.1.1 v'.1.1) x v n := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hL := Δ.isStripFamily_of_isPathJoining hil H.joining H.path_strip
  have hoff : ∀ a k, q ∉ (range ∘ D.curve a) k := fun a k => D.notMem_circle hq a k
  have key : ∀ (x : A) (y : B) (v : C) (n : Icc 0 b), ∀ᶠ T in atTop,
      {u | ∃ ψ ∈ {ψ : D.TriClass x.1 y.1 v.1 |
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
        IsTriangleMultiplicity q ψ n ∧
        ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k},
        u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop T F fun s t => S t s) ψ}.ncard =
      (D.neckPairs F S {ψ : D.TriClass x.1 y.1 v.1 |
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
        IsTriangleMultiplicity q ψ n ∧
        ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k}).ncard := fun x y v n =>
    (H.eventually_ncard_eq hij hjl hil m₀ hp hp' x.2 y.2 v.2 fun ψ hψ => ⟨hψ.1, hM x x.2 y y.2 v v.2
      ψ hψ.1 ⟨n, n.2.2, hψ.2.1⟩ hψ.2.2⟩).mono fun T hT => hT.1
  filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 fun v =>
    eventually_all.2 (key x y v), eventually_gt_atTop T₀, eventually_gt_atTop T']
    with T hT hTT₀ hTT' x y v n hn
  have hfam := H.family.insertTop hL H.one_le hTT₀ hTT'
  rcases lt_or_ge n 0 with h0 | h0
  · have hempty : {u | ∃ ψ : D.TriClass x.1 y.1 v.1,
        (∀ μ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ ↔
          μ = 0) ∧ (∀ m, IsTriangleMultiplicity q ψ m ↔ m = n) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop T F fun s t => S t s) ψ} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun u ⟨ψ, _, hm, hu⟩ => h0.not_ge
        (Δ.multiplicity_nonneg_of_triangle hfam hu hq ((hm n).2 rfl)).1
    simp only [FlavourLevels.convolve, Finset.Icc_eq_empty h0.not_ge, Finset.sum_empty, finsum_zero]
    exact (congrArg (fun s => ((ncard s : ℕ) : ZMod 2)) hempty).trans (by simp)
  · refine Eq.trans (congrArg (fun s => ((ncard s : ℕ) : ZMod 2)) ?_) ((congrArg Nat.cast
      (hT x y v ⟨n, h0, hn⟩)).trans (H.natCast_ncard_neckPairs hij hjl hil hq x.2 y.2 v.2
        fun ψ hψ hψn => hM x x.2 y y.2 v v.2 ψ hψ ⟨n, hn, hψn⟩))
    refine Subset.antisymm (fun u ⟨ψ, hμ, hm, hu⟩ => ⟨ψ, ⟨(hμ 0).2 rfl, (hm n).2 rfl,
      fun z hz k hk => (Δ.multiplicity_nonneg_of_triangle hfam hu (Δ.marked_finite_and_off.2 z hz)
        hk).1⟩, hu⟩) fun u ⟨ψ, ⟨hψ, hψn, _⟩, hu⟩ => ⟨ψ, fun μ => ⟨fun h => ?_, fun h => h ▸ hψ⟩,
        fun m => ⟨fun h => ?_, fun h => h ▸ hψn⟩, hu⟩
    · exact (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
        (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
        (D.transverse j l hjl) (D.transverse i l hil) ψ).unique h hψ
    · exact (existsUnique_isTriangleMultiplicity (hoff i) (hoff j) (hoff l) ψ).unique h hψn

include H hij hjl hil hq in
/-- **Generic families with the counts of a long neck.**  A generic family with the paths of the
neck at the vertices has as many rigid triangles of each multiplicity up to a bound as there are
pairs of a triangle of `F` and a disc of `S`. -/
theorem NeckInputs.exists_generic_triangleLevelCount_eq [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
    (hp : 2 < p) (hp' : p ≠ ⊤) {b : ℤ}
    (hM : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ≤ b, IsTriangleMultiplicity q ψ n) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))
    {Q : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop}
    (hQ : HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric Jij Jjl J' Q) :
    ∃ K, Q K ∧ ∀ (x : A) (y : B) (v : C), ∀ n ≤ b,
      triangleLevelCount (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) q K
          x.1.1 y.1.1 v.1.1 n =
        FlavourLevels.convolve (fun (x : A) (v : C) => triangleLevelCount (range ∘ D.curve i)
            (range ∘ D.curve j) (range ∘ D.curve l) q F x.1.1 y.1.1 v.1.1)
          (fun v v' : C => continuationCount (range ∘ D.curve i) (range ∘ D.curve l) q
            (fun s t => S t s) v.1.1 v'.1.1) x v n := by
  obtain ⟨T, hT, hreg, hTT₀, hTT'⟩ := ((H.eventually_triangleLevelCount_eq hij hjl hil hq m₀ hp hp'
    hM).and ((H.eventually_isRegularTriangle hij hjl hil m₀ hp hp').and
      ((eventually_gt_atTop T₀).and (eventually_gt_atTop T')))).exists
  have hJ' := H.joining.eq_top _ le_rfl ▸ H.path_strip T'
  obtain ⟨K, hK, hn⟩ := Δ.exists_generic_triangleLevelCount_eq m₀ hij hjl hil hp hp'
    (J₀ := ![Jij, Jjl, J'])
    (Fin.forall_fin_succ.2 ⟨H.path_fst, Fin.forall_fin_two.2 ⟨H.path_snd, hJ'⟩⟩)
    (by linarith [H.one_le, le_max_right T' 0]) (H.family.insertTop
      (Δ.isStripFamily_of_isPathJoining hil H.joining H.path_strip) H.one_le hTT₀ hTT')
    H.fst H.snd H.top hreg (Λ := Iic b) hM hQ
  exact ⟨K, hK, fun x y v n hnb => (hn x x.2 y y.2 v v.2 n hnb).trans (hT x y v n hnb)⟩

end FloerAnalysis.MultiAnalyticData
