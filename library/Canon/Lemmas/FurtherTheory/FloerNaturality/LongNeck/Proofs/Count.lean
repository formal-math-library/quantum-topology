/-
The triangles with a long neck are as many as the pairs of a triangle and a strip.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.NearModels
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Proofs.Rigid
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Proofs.TopPieces
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Splice
import Canon.Lemmas.FurtherTheory.FloerNaturality.LongNeck.Triangles
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.FamilyPoints
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm

/-!
# The count of triangles with a long neck

For long necks each triangle of index at most zero is near a pair of a triangle of `F` and a disc of
`S`, both of index zero, and has the class of their splice.  Near each pair there is one triangle.
So there are as many triangles as pairs, and all are regular.

## Main results

* `FloerAnalysis.MultiAnalyticData.NeckInputs.eventually_exists_neckPair`: the pairs.
* `FloerAnalysis.MultiAnalyticData.NeckInputs.eventually_ncard_eq`: the count.
* `FloerAnalysis.MultiAnalyticData.NeckInputs.eventually_isRegularTriangle`: regularity.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis.MultiAnalyticData

open Continuation (discs)
open GLUB (IsSplicedAt stripCurve)

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {Jij Jjl J J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {S : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T₀ T' : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {A : Set (D.Generator i j)} {B : Set (D.Generator j l)}
  {C : Set (D.Generator i l)} {M : ℕ} (H : Δ.NeckInputs p Jij Jjl J J' F T₀ S T' A B C M)
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {W : Type*} [NormedAddCommGroup W]
  {e : SymmetricProductSpace D.Surface D.d → W}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}

include H hij hjl hil in
/-- **Triangles near pairs.** -/
theorem NeckInputs.eventually_exists_neckPair [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
    [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (hx : x ∈ A) (hy : y ∈ B) (hv : v ∈ C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ ψ : D.TriClass x y v,
      (∃ μ ≤ 0,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop T F fun s t => S t s) ψ,
        ∃ q ∈ D.neckPairs F S {ψ},
          IsSplicedAt (stripCurve e q.1) (stripCurve e q.2) ε 0 (2 * T) (stripCurve e u) := by
  have hemb := (he i j hij).isClosedEmbedding.isEmbedding
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  -- near each of the finitely many pairs the class is that of the splice
  let P : Set (C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) ×
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) :=
    ⋃ v' ∈ C, {u | ∃ ψ : D.TriClass x y v',
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) ∧
      u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F ψ} ×ˢ
      {w | ∃ φ : D.DiscClass v' v,
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ 0 ∧
        (∀ z ∈ Δ.marked, ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
          (range ∘ D.curve l) z φ k → k ≤ (M : ℤ)) ∧
        w ∈ discs S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v'.1 v.1 φ}
  have hP : P.Finite := C.toFinite.biUnion fun v' hv' =>
    (H.finite_triangle x hx y hy v' hv').prod (H.finite_strip v' hv' v hv)
  have hclass : ∀ q ∈ P, ∃ ε > 0, ∀ᶠ T in atTop, ∀ ψ : D.TriClass x y v,
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop T F fun s t => S t s) ψ,
        IsSplicedAt (stripCurve e q.1) (stripCurve e q.2) ε 0 (2 * T) (stripCurve e u) →
          q ∈ D.neckPairs F S {ψ} := by
    rintro ⟨U, w⟩ hq
    obtain ⟨v', -, ⟨c, hc, -, hU⟩, φ, hφ, -, hw⟩ := mem_iUnion₂.1 hq
    obtain ⟨hUW, rfl, -⟩ := id hU
    obtain ⟨hwW, rfl, -⟩ := (Continuation.mem_discs_iff H.joining).1 hw
    obtain ⟨ε, hε, h⟩ := D.exists_class_eq_of_isSplicedAt hemb hUW hwW
    refine ⟨ε, hε, h.mono fun T hT ψ u hu hs => ?_⟩
    obtain ⟨huW, rfl, -⟩ := id hu
    exact ⟨v', _, _, hc, hφ, hU, hw, (hT u huW hs).symm⟩
  choose! ε₁ hε₁ hclass using hclass
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 ε ∧ ∀ q ∈ P, δ ∈ Ioc 0 (ε₁ q) :=
    Filter.Eventually.and (Ioc_mem_nhdsGT hε) ((eventually_all_finite hP).2 fun q hq =>
      Ioc_mem_nhdsGT (hε₁ q hq))
  obtain ⟨δ, ⟨hδ, hδε⟩, hδ₁⟩ := hsmall.exists
  by_contra hnot
  obtain ⟨T, hT, hbad⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hnot).and_eventually
    ((eventually_gt_atTop T₀).and (eventually_gt_atTop T')))
  choose hbad hTT₀ hTT' using hbad
  simp only [not_forall] at hbad
  choose ψ hψ hM u hu hno using hbad
  obtain ⟨f, v', c, U, φ, w, hf, hv', hU, hc, hcM, hw, ⟨hφ, hφM⟩, hcore, R, hR, hend⟩ :=
    H.exists_limit m₀ hij hjl hil he hx hy hv hψ hT hTT₀ hTT' hu hM (half_pos hδ)
  have hq : (U, w) ∈ P := mem_iUnion₂.2 ⟨v', hv', ⟨c, hc, hcM, hU⟩, φ, hφ, hφM, hw⟩
  have hTf := hT.comp hf.tendsto_atTop
  have hnear := eventually_isSplicedAt hemb.continuous hTf (half_pos hδ) hU.choose
    (fun n => (hu (f n)).choose) hcore hend
  rw [mul_div_cancel₀ _ two_ne_zero] at hnear
  obtain ⟨n, hn, hcl⟩ := (hnear.and (hTf.eventually (hclass _ hq))).exists
  exact hno (f n) ⟨(U, w), hcl _ _ (hu (f n)) (hn.mono hδ (hδ₁ _ hq).2), hn.mono hδ hδε⟩

include H hij hjl hil in
/-- **No triangle of negative index** for long necks. -/
theorem NeckInputs.eventually_zero_le_index [Subsingleton (Fin D.k)] (m₀ : Fin D.k) (hx : x ∈ A)
    (hy : y ∈ B) (hv : v ∈ C) :
    ∀ᶠ T in atTop, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop T F fun s t => S t s) ψ, ∀ μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
        0 ≤ μ := by
  obtain ⟨_, e, he⟩ := Δ.exists_isStripTarget
  filter_upwards [H.eventually_exists_neckPair hij hjl hil m₀ he hx hy hv one_pos] with T hT ψ hM u
    hu μ hμ
  by_contra hneg
  obtain ⟨q, ⟨v', c, φ, hc, hφ, -, -, rfl⟩, -⟩ := hT ψ ⟨μ, (not_le.1 hneg).le, hμ⟩ hM u hu
  have h := Polygon.isTriangleIndex_spliceThird (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
    hc hφ
  exact hneg ((Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) _).unique hμ h).ge

include H hil in
/-- The pieces of a pair have no negative multiplicity. -/
theorem NeckInputs.zero_le_multiplicity {v' : D.Generator i l} {c : D.TriClass x y v'}
    {φ : D.DiscClass v' v} {u w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F c)
    (hw : w ∈ discs S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v'.1 v.1 φ)
    {z : D.Surface} (hz : z ∉ ⋃ c, familySet D.curve c) {m n : ℤ}
    (hm : IsTriangleMultiplicity z c m)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve l) z φ
      n) : 0 ≤ m ∧ 0 ≤ n :=
  ⟨(Δ.multiplicity_nonneg_of_triangle H.family hu hz hm).1,
    Degeneration.nonneg_familyPoints (D := D.pair i l hil) (Δ.pairData i l hil) H.path_strip
      ⟨w, hw⟩ (fun h => h.elim (fun h => (mem_iUnion.1 h).elim (D.notMem_circle hz i)) fun h =>
        (mem_iUnion.1 h).elim (D.notMem_circle hz l)) hn⟩

include H hil in
/-- The pieces of a pair have at most the multiplicities of their splice. -/
theorem NeckInputs.exists_of_mem_neckPairs (hv : v ∈ C) {Λ : Set (D.TriClass x y v)}
    (hΛ : ∀ ψ ∈ Λ, ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))
    {q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) ×
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hq : q ∈ D.neckPairs F S Λ) :
    ∃ v' ∈ C, ∃ (c : D.TriClass x y v') (φ : D.DiscClass v' v),
      (IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 ∧
        (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z c k → k ≤ (M : ℤ)) ∧
        q.1 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F c) ∧
      (IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ 0 ∧
        (∀ z ∈ Δ.marked, ∀ k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
          (range ∘ D.curve l) z φ k → k ≤ (M : ℤ)) ∧
        q.2 ∈ discs S (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l)) v'.1 v.1 φ) ∧
      spliceThird c φ ∈ Λ := by
  obtain ⟨v', c, φ, hc, hφ, hU, hw, hcφ⟩ := hq
  have hoff : ∀ z ∈ Δ.marked, ∀ a k, z ∉ (range ∘ D.curve a) k := fun z hz a k =>
    D.notMem_circle (Δ.marked_finite_and_off.2 z hz) a k
  have hsum : ∀ z ∈ Δ.marked, ∀ m n, IsTriangleMultiplicity z c m →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve l) z φ n →
      m ≤ M ∧ n ≤ M := fun z hz m n hm hn => by
    have h0 := H.zero_le_multiplicity hil hU hw (Δ.marked_finite_and_off.2 z hz) hm hn
    have := hΛ _ hcφ z hz _ (isTriangleMultiplicity_spliceThird (hoff z hz i) (hoff z hz j)
      (hoff z hz l) hm hn)
    omega
  refine ⟨v', (H.bottom.mem_iff φ).2 hv, c, φ, ⟨hc, fun z hz m hm => ?_, hU⟩,
    ⟨hφ, fun z hz n hn => ?_, hw⟩, hcφ⟩
  · obtain ⟨n, hn, -⟩ := CLS.existsUnique_hasClassMultiplicity (hoff z hz i) (hoff z hz l) φ
    exact (hsum z hz m n hm hn).1
  · obtain ⟨m, hm, -⟩ := existsUnique_isTriangleMultiplicity (hoff z hz i) (hoff z hz j)
      (hoff z hz l) c
    exact (hsum z hz m n hm hn).2

include H hij hjl hil in
/-- **One triangle near each pair.** -/
theorem NeckInputs.exists_triangle_near (hp : 2 < p) (hp' : p ≠ ⊤) (he : Topology.IsEmbedding e)
    (hx : x ∈ A) (hy : y ∈ B) (hv : v ∈ C) {Λ : Set (D.TriClass x y v)}
    (hΛ : ∀ ψ ∈ Λ, ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))
    {q : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) ×
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hq : q ∈ D.neckPairs F S Λ) :
    ∃ δ > 0, ∀ ε > 0, ∀ᶠ T in atTop,
      ∃ a ∈ {u | ∃ ψ ∈ Λ, u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop T F fun s t => S t s) ψ},
        IsRegularTriangle p (insertTop T F fun s t => S t s) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 a ∧
        IsSplicedAt (stripCurve e q.1) (stripCurve e q.2) ε 0 (2 * T) (stripCurve e a) ∧
        ∀ b ∈ {u | ∃ ψ ∈ Λ,
            u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop T F fun s t => S t s) ψ},
          IsSplicedAt (stripCurve e q.1) (stripCurve e q.2) δ 0 (2 * T) (stripCurve e b) →
            b = a := by
  by_contra hG
  obtain ⟨v', hv', c, φ, ⟨hc, hcM, hU⟩, ⟨hφ, -, hw⟩, hcφ⟩ := H.exists_of_mem_neckPairs hil hv hΛ hq
  have hJ := H.joining.eq_bot _ le_rfl ▸ H.path_strip (-T')
  have hJ' := H.joining.eq_top _ le_rfl ▸ H.path_strip T'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hpieces, hT₀, hT'⟩ := Δ.exists_topPieces
    (F := ⟨F, H.family⟩) hij hjl hil H.path_fst H.path_snd hJ hp hp'
    (Δ.hasTriangleFredholm hij hjl hil H.path_fst H.path_snd hJ hp hp' T₀)
    (Δ.hasTriangleFredholmIndex hij hjl hil H.path_fst H.path_snd hJ hp hp' T₀) hc hU
    ((H.triangle x hx y hy v' hv' c hcM _ hU 0 hc).2 rfl) H.joining H.path_strip hφ hw
    ((H.strip v' hv' v hv φ _ hw 0 hφ).2 rfl)
  obtain ⟨hUW, rfl, -⟩ := id hU
  obtain ⟨hwW, rfl, -⟩ := (Continuation.mem_discs_iff H.joining).1 hw
  obtain ⟨δ₁, hδ₁, hnear⟩ := Δ.exists_triangle_near_splice hij hjl hil H.path_fst H.path_snd hJ'
    H.one_le (Δ.isStripFamily_of_isPathJoining hil H.joining H.path_strip) hp hp' hpieces hT₀ hT'
    hUW hwW rfl he
  obtain ⟨δ₂, hδ₂, hclass⟩ := D.exists_class_eq_of_isSplicedAt he hUW hwW
  refine hG ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε => ?_⟩
  filter_upwards [hnear ε hε, hclass] with T ⟨a, ha, hreg, hs, huniq⟩ hclass
  refine ⟨a, ⟨_, hcφ, ha⟩, hreg, hs, fun b ⟨ψ, _, hb⟩ hbs => huniq b ?_
    (hbs.mono (lt_min hδ₁ hδ₂) (min_le_left _ _))⟩
  obtain ⟨hbW, rfl, -⟩ := id hb
  exact hclass b hbW (hbs.mono (lt_min hδ₁ hδ₂) (min_le_right _ _)) ▸ hb

include H hil in
/-- The pairs are finitely many. -/
theorem NeckInputs.finite_neckPairs (hx : x ∈ A) (hy : y ∈ B) (hv : v ∈ C)
    {Λ : Set (D.TriClass x y v)}
    (hΛ : ∀ ψ ∈ Λ, ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) :
    (D.neckPairs F S Λ).Finite := by
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  refine (C.toFinite.biUnion fun v' hv' => (H.finite_triangle x hx y hy v' hv').prod
    (H.finite_strip v' hv' v hv)).subset fun q hq => ?_
  obtain ⟨v', hv', c, φ, hU, hw, -⟩ := H.exists_of_mem_neckPairs hil hv hΛ hq
  exact mem_iUnion₂.2 ⟨v', hv', ⟨c, hU⟩, φ, hw⟩

include H hij hjl hil in
/-- **The count of triangles with a long neck.**  In classes of index zero there are as many as
pairs of a triangle and a disc that splice to these classes, and all are regular. -/
theorem NeckInputs.eventually_ncard_eq [Subsingleton (Fin D.k)] (m₀ : Fin D.k) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hx : x ∈ A) (hy : y ∈ B) (hv : v ∈ C) {Λ : Set (D.TriClass x y v)}
    (hΛ : ∀ ψ ∈ Λ,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) :
    ∀ᶠ T in atTop,
      {u | ∃ ψ ∈ Λ,
        u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop T F fun s t => S t s) ψ}.ncard =
        (D.neckPairs F S Λ).ncard ∧
      ∀ ψ ∈ Λ, ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop T F fun s t => S t s) ψ,
        IsRegularTriangle p (insertTop T F fun s t => S t s) (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u := by
  obtain ⟨_, e, he⟩ := Δ.exists_isStripTarget
  have hemb := (he i j hij).isClosedEmbedding.isEmbedding
  have hM := fun ψ h => (hΛ ψ h).2
  have := (H.finite_neckPairs hil hx hy hv hM).to_subtype
  refine (eventually_ncard_eq_of_near (ι := D.neckPairs F S Λ)
    (near := fun q ε T a =>
      IsSplicedAt (stripCurve e q.1.1) (stripCurve e q.1.2) ε 0 (2 * T) (stripCurve e a))
    (fun q T a ε ε' hε hle h => h.mono hε hle)
    (fun q => H.exists_triangle_near hij hjl hil hp hp' hemb hx hy hv hM q.2)
    (fun ε hε => ?_) fun q q' hne => ?_).mono fun T hT =>
      ⟨hT.1.trans (Nat.card_coe_set_eq _), fun ψ hψ u hu => hT.2 u ⟨ψ, hψ, hu⟩⟩
  · filter_upwards [H.eventually_exists_neckPair hij hjl hil m₀ he hx hy hv hε] with T hT
    rintro u ⟨ψ, hψ, hu⟩
    obtain ⟨q, ⟨v', c, φ, hc, hφ, hU, hw, rfl⟩, hq⟩ :=
      hT ψ ⟨0, le_rfl, (hΛ ψ hψ).1⟩ (hM ψ hψ) u hu
    exact ⟨⟨q, v', c, φ, hc, hφ, hU, hw, hψ⟩, hq⟩
  · have hinj : ∀ {a b : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
        stripCurve e a = stripCurve e b → a = b := fun h =>
      GLUB.eq_of_forall_stripPointIn fun s t => hemb.injective (congrFun (congrFun h s) t)
    obtain ⟨ε, hε, h⟩ := exists_not_isSplicedAt (f₁ := stripCurve e q.1.1)
      (f₂ := stripCurve e q.1.2) (g₁ := stripCurve e q'.1.1) (g₂ := stripCurve e q'.1.2)
      fun h₁ h₂ => hne (Subtype.ext (Prod.ext (hinj h₁) (hinj h₂)))
    exact ⟨ε, hε, h.mono fun T hT a => hT _⟩

include H hij hjl hil in
/-- **Regularity of long necks.**  Between the given generators and with bounded multiplicities no
triangle has negative index, and those of index zero are regular. -/
theorem NeckInputs.eventually_isRegularTriangle [Subsingleton (Fin D.k)] (m₀ : Fin D.k) (hp : 2 < p)
    (hp' : p ≠ ⊤) :
    ∀ᶠ T in atTop, ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (insertTop T F fun s t => S t s) ψ, ∀ μ,
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
        0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p (insertTop T F fun s t => S t s)
          (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
          x.1 y.1 v.1 u) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  filter_upwards [eventually_all.2 fun x : A => eventually_all.2 fun y : B => eventually_all.2
    fun v : C => (H.eventually_zero_le_index hij hjl hil m₀ x.2 y.2 v.2).and
      (H.eventually_ncard_eq hij hjl hil m₀ hp hp' x.2 y.2 v.2 (Λ := {ψ |
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
        ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)}) fun ψ hψ => hψ)]
    with T hT x hx y hy v hv ψ hM u hu μ hμ
  obtain ⟨h0, -, hreg⟩ := hT ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩
  exact ⟨h0 ψ hM u hu μ hμ, fun h => hreg ψ ⟨h ▸ hμ, hM⟩ u hu⟩

end FloerAnalysis.MultiAnalyticData
