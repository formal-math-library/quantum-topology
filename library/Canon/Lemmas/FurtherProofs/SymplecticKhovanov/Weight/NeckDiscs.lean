/-
The discs over the bigon on the necks of their structure.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckMouths
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckPart
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckParts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckRange
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckedFibres
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PoleDiscs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalNecks

/-!
# The discs over the bigon on the necks

A structure on the total space is given short necks at the two points of the edges.  For all
structures near it, the parts in the fibre of the discs over the bigon are discs on the necks: they
have a bound that does not depend on the necks, and at the mouths they are near the values at the
edges of the discs without necks.  This holds for the discs without pole and for those with one pole
far inside a neck.

## Main results

* `SymplecticKhovanov.IsPoleTarget.exists_forall_isNeckPart`: the discs on the necks.
-/

open EmbeddedKahler Filter FurtherTheory.SymplecticKhovanov FloerAnalysis Function HeegaardFloer
open Metric FurtherProofs.SeidelSmith SeidelSmith Set
open Manifold.IsChartExtension (restrictPath)
open scoped ContDiff Manifold Topology

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

namespace SymplecticKhovanov

section

variable {d N : ℕ} {M X E : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [Nonempty M] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] {ι : M → E} {j : M → X} {hj : Manifold.IsChartExtension (Fin d → ℂ) j}
  {s : ℝ}

/-- A larger bound at the mouth of the neck. -/
theorem IsNeckPart.mono {V : Bool → Set (M × (Fin N → ℂ))}
    {D : NeckData (d + N) (M × (Fin N → ℂ))} {b : Bool} {G : Set (M × (Fin N → ℂ))}
    {a r ρ R ε ε' : ℝ} {q : ℝ × ℝ} {w : ℝ × ℝ → X × (Fin N → ℂ)}
    (hw : IsNeckPart hj ι s V D b G a r ρ R ε q w) (h : ε ≤ ε') :
    IsNeckPart hj ι s V D b G a r ρ R ε' q w :=
  ⟨hw.1, hw.2, fun v hv => (hw.3 v hv).imp fun _ hm => ⟨hm.1, fun t ht =>
    ⟨(hm.2 t ht).1.trans h, (hm.2 t ht).2.trans h⟩⟩⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- The structure with necks is complex linear in the part in the target where neither the given
structure nor the necks move it. -/
theorem IsTotalStructure.neckedStructure_apply_target {R R' ρ : ℝ}
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}
    {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (d + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hA : IsTotalStructure hj ι s R ρ J O A) (hR : R ≤ R')
    {D : Bool → NeckData (d + N) (M × (Fin N → ℂ))} {a r : ℝ}
    (hD : ∀ b, ∀ p : M × (Fin N → ℂ), R' < ‖ι p.1‖ →
      ((joinEquiv d N).symm ((D b).velocity p)).1 = 0 ∧ ∀ t, ∀ x ∈ Icc (0 : ℝ) 1,
        ∀ v : Fin (d + N) → ℂ, ((joinEquiv d N).symm ((D b).fibres a r b t x p v)).1 =
          Complex.I • ((joinEquiv d N).symm v).1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {p : (X × (Fin N → ℂ)) × PlanePair} (hp : p.1.1 ∉ j '' {x | ‖ι x‖ ≤ R'})
    (v : Fin (d + N + (1 + 1)) → ℂ) :
    ((joinEquiv d N).symm ((joinEquiv (d + N) (1 + 1)).symm
      (SeidelSmith.neckedStructure (isChartExtension_prodMap hj) J D a r A t p v)).1).1 =
        Complex.I • ((joinEquiv d N).symm ((joinEquiv (d + N) (1 + 1)).symm v).1).1 := by
  have h1 {m : M} (hm : j m = p.1.1) : R' < ‖ι m‖ := by
    by_contra! h
    exact hp ⟨m, h, hm⟩
  have h2 (q : M × (Fin N → ℂ)) (hq : R < ‖ι q.1‖) (t' : ℝ) :
      J t' t q = complexStructurePath (d := d + N) _ t q :=
    (hA.isTamedFamily.isTamedStructure t').eq_complexStructure t ht q fun h => hq.not_ge h.1
  refine SymplecticKhovanov.neckedStructure_apply_target hj (fun v => ?_) (fun m hm v => ?_)
    (fun m hm b => ⟨(hD b m (h1 hm)).1, (hD b m (h1 hm)).2 _ t ht⟩) v
  · rw [eq_complexStructurePath_of_notMem (C := {x | ‖ι x‖ ≤ R'}) (J := fun ζ => J (bend ζ)) hj
      hA.isSuspension (fun p hp => ?_) (fun ζ t ht p hp => ?_) ht hp]
    · rfl
    · obtain ⟨q, hq, hqp⟩ := hA.mem_planeBox p hp
      exact ⟨q.1, hq.1.trans hR, congrArg Prod.fst hqp⟩
    · exact (hA.isTamedFamily.isTamedStructure _).eq_complexStructure t ht p fun h =>
        hp ⟨h.1.trans hR, mem_univ _⟩
  · rw [h2 m (hR.trans_lt (h1 hm))]
    rfl

end

variable {n N : ℕ} {M Z X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace Z] [ChartedSpace (Fin (2 * n) → ℂ) Z] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [Nonempty M]
  {ι : M → Slice n} {κ : Z → Slice n} {j : M → X} {i : Z → X} {s R ρ : ℝ}

/-- **The discs over the bigon on the necks.**  The bound `R₂` does not depend on the necks, which
begin at a small radius `ρ₁`.  The point `q'` of a neck is the pole of a disc, or `(0, -1)` if there
is none. -/
theorem IsPoleTarget.exists_forall_isNeckPart [T2Space X]
    (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ}
    {hι : IsKahlerEmbedding (d := 2 * n) ι} (hκ : IsKahlerEmbedding (d := 2 * n) κ)
    (hY : range ι = fibre n μ) (hZ : range κ = poleSet n (fibrePolynomial μ)) {hs : 0 < s}
    {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
    {O : Set ((X × (Fin N → ℂ)) × PlanePair)}
    {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
    (hA : IsTotalStructure h.isChartExtension ι s R ρ J O A)
    (hO : ∀ p ∈ O, bend p.2 ∉ Icc (1 / 4 : ℝ) (3 / 4))
    (hJi : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), J t = complexStructurePath (d := 2 * n + N) _)
    {L₀ : Set M} {V : Set (M × (Fin N → ℂ))} {deg : M × (Fin N → ℂ) → ℤ}
    (hP : IsShiftedPair hs hι (fibreVolume n) L₀ V deg)
    (hC : IsComparison J (fun _ => id) (L₀ ×ˢ antidiagonal N) V (fun _ => deg)
      (restrictPath (Prod.map (Prod.map j id) id) A))
    {T : Type} [TopologicalSpace T] [FirstCountableTopology T] {t₀ : T}
    {Δ : Set (T × ((M × (Fin N → ℂ)) × PlanePair))} (hΔ : IsClosed Δ)
    (hΔ' : ∀ x y u s, IsDiscBetween (restingSet (L₀ ×ˢ antidiagonal N)) (movingSet (fun _ => id) V)
      (restrictPath (Prod.map (Prod.map j id) id) A) x y u → (t₀, stripForm u (1 / 2, s)) ∈ Δ →
        2 ≤ suspendedDegree (fun _ => deg) x - suspendedDegree (fun _ => deg) y)
    {R₁ : ℝ} (hR : R ≤ R₁) (hL₀ : ∀ m ∈ L₀, ‖ι m‖ ≤ R₁) (hV : ∀ p ∈ V, ‖ι p.1‖ ≤ R₁) :
    ∃ R₂ : ℝ, ∀ {R' ρ' ε : ℝ}, R₁ ≤ R' → 5 ≤ ρ' → 0 < ε →
      ∃ ρ₁ r : ℝ, 0 < r ∧ r ≤ ρ₁ ∧ ρ₁ < 1 / 16 ∧ ∀ {a : ℝ}
        {D : Bool → NeckData (2 * n + N) (M × (Fin N → ℂ))}
        {O' : Set ((X × (Fin N → ℂ)) × PlanePair)}, 0 < a →
      (∀ b, (D b).IsTamed (planesEmbedding s N ι) ({x | ‖ι x‖ ≤ R'} ×ˢ univ)) →
      (∀ b, ∀ p : M × (Fin N → ℂ), R₁ < ‖ι p.1‖ →
        ((joinEquiv (2 * n) N).symm ((D b).velocity p)).1 = 0 ∧ ∀ t, ∀ x ∈ Icc (0 : ℝ) 1,
          ∀ v : Fin (2 * n + N) → ℂ, ((joinEquiv (2 * n) N).symm ((D b).fibres a r b t x p v)).1 =
            Complex.I • ((joinEquiv (2 * n) N).symm v).1) →
      IsTotalStructure h.isChartExtension ι s R' ρ' (neckedFamily J D a r) O'
        (neckedStructure (isChartExtension_prodMap h.isChartExtension) J D a r A) →
      ∀ U : Set ((X × (Fin N → ℂ)) × PlanePair),
        ∀ᶠ q in 𝓝[shearedOff (fun ζ => (isChartExtension_prodMap (B := Fin N → ℂ)
            h.isChartExtension).extendPath (neckedFamily J D a r (bend ζ))) U
              (startRegion N ι j R (ρ' + 1) (1 / 4) (1 / 8) (1 / 4))
              (neckedStructure (isChartExtension_prodMap h.isChartExtension) J D a r A)]
              (neckedStructure (isChartExtension_prodMap h.isChartExtension) J D a r A) ×ˢ 𝓝 t₀,
          ∀ {x y u}, IsDiscBetween (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
              (movingSet (fun _ => id) (Prod.map j id '' V)) q.1 x y u → IsOverBigon 0 u →
            (extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0 x -
                extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0 y ≤ 2 ∨
              extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0 x -
                extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0 y ≤ 3 ∧
              ∃ s m, (q.2, m) ∈ Δ ∧ Prod.map (Prod.map j id) id m = stripForm u (1 / 2, s)) →
            ∀ {b q'}, ((∀ z, (u z).1.1 ∈ range j) ∧ q' = (0, -1) ∨
              q'.1 ∈ Icc (2 / 5 : ℝ) (3 / 5) ∧ 2 * (ρ₁ * Real.exp (-(Real.pi * q'.2))) ≤ r ∧
                ∃ a c, HasResidue {p | p.1.1 ∈ range i}
                  (fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1.1) (stripForm u) a c ∧
                    Complex.equivRealProdCLM a = neckPoint b ρ₁ q') →
            IsNeckPart h.isChartExtension ι s (fun b => if b then L₀ ×ˢ antidiagonal N else V) (D b)
              b (edgeValues (restingSet (L₀ ×ˢ antidiagonal N)) (movingSet (fun _ => id) V)
                (restrictPath (Prod.map (Prod.map j id) id) A) (suspendedDegree fun _ => deg)
                {p | (t₀, p) ∈ Δ} (if b then 1 else 0, 0)) a r ρ₁ R₂ ε q' fun z =>
                  (stripForm u z).1 := by
  have hι' := isKahlerEmbedding_planesEmbedding (N := N) hs hι
  have hj' := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hX := h.isAlmostComplexPath_complexStructurePath hι hκ
  have hX' : IsAlmostComplexPath 𝓘(ℝ, Fin (2 * n + N) → ℂ)
      (complexStructurePath (d := 2 * n + N) (X × (Fin N → ℂ))) := by
    rw [complexStructurePath_prod]
    exact isAlmostComplexPath_prodPath hX ComplexStructurePath.isAlmostComplexPath_smul_I
  have hιc : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have := hιc.isEmbedding.secondCountableTopology
  have : ProperSpace (Slice n) := FiniteDimensional.proper ℂ _
  have hball : IsCompact {x | ‖ι x‖ ≤ R₁} := by
    have h1 : {x | ‖ι x‖ ≤ R₁} = ι ⁻¹' closedBall 0 R₁ := by
      ext
      simp
    exact h1 ▸ hιc.isCompact_preimage (isCompact_closedBall 0 R₁)
  obtain ⟨R₂, hR₂⟩ := h.exists_forall_neck_le hn hι hκ hY hZ (N := N) hball
    (Q := Icc (2 / 5 : ℝ) (3 / 5)) isCompact_Icc (Icc_subset_Ioo (by norm_num) (by norm_num))
  refine ⟨R₂, fun {R' ρ' ε} hR' hρ' hε => ?_⟩
  have hJ : IsTamedFamily (planesEmbedding s N ι) ({x | ‖ι x‖ ≤ R'} ×ˢ univ) J :=
    hA.isTamedFamily.mono (prod_mono_left fun x hx => hx.trans (hR.trans hR'))
  obtain ⟨ρ₀, hρ₀, h1⟩ := hC.exists_forall_mouth hj' (hA.isSuspension.mono (subset_univ _)) hι' hJ
    hP.isStraightPair hP.isExactSubset_fst hP.isExactSubset_snd
    (isCompact_planeBox (N := N) (R := R₂) (ρ := ρ' + 1) hιc) hΔ hΔ' hε
  have hρ₁ : 0 < min ρ₀ (1 / 17) := by positivity
  have hρ₁' : min ρ₀ (1 / 17) < 1 / 16 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨r₀, hr₀, h2⟩ := h1 _ ⟨hρ₁, min_le_left _ _⟩
  generalize min ρ₀ (1 / 17) = ρ₁ at hρ₁ hρ₁' h2
  have hr : 0 < min r₀ ρ₁ := lt_min hr₀ hρ₁
  refine ⟨ρ₁, min r₀ ρ₁, hr, min_le_right _ _, hρ₁', fun {a D O'} ha hD hDR hA' U => ?_⟩
  have hr' : min r₀ ρ₁ ≤ 1 / 16 := (min_le_right _ _).trans hρ₁'.le
  have hU : ∀ p ∈ startRegion N ι j R (ρ' + 1) (1 / 4) (1 / 8) (1 / 4),
      bend p.2 ∉ Icc (1 / 4 : ℝ) (3 / 4) := fun p hp hp' => hp.2.2.2.not_ge hp'.1
  filter_upwards [h2 _ ⟨hr, min_le_left _ _⟩ ha hD (subset_univ _) hU rfl,
    eventually_mem_nhdsWithin.prod_inl (𝓝 t₀)]
    with q hq hqB x y u hu hu0 hdeg b q' hpole
  have hB := hA'.of_mem_shearedOff (hR.trans hR') hqB
  obtain ⟨h3, h4⟩ := hR₂ hB.isSuspension.isAlmostComplexPath.1 (fun t ht p hp v => by
    rw [show q.1 t p = _ from hqB.2 t ht p fun h => hp
      (image_mono (fun x hx => hx.le.trans hR) h.1)]
    exact hA.neckedStructure_apply_target hR hDR ht hp v) (L := L₀ ×ˢ antidiagonal N) (V := V) (by
      rintro p (hp | hp)
      exacts [hL₀ _ hp.1, hV _ hp]) hu hρ₁ hr' hpole
  refine ⟨?_, h4, fun v hv => ?_⟩
  · exact hu.exists_isTermSolution_neck hj' hι' hX'
      (isClosed_prodMap_image h.isChartExtension.isOpenEmbedding.continuous hιc) hJ hJi
        hA.isSuspension hO hD ha hr hr' hU hqB hP.isStraightPair (hA'.isTamedPath_family hP) hu0 b
          hρ₁'
  · obtain ⟨x', rfl⟩ : ∃ x', Prod.map (Prod.map j id) id x' = x := by
      obtain ⟨m, -, hm⟩ := hu.left_mem.1.1
      exact ⟨(m, x.2), Prod.ext hm rfl⟩
    obtain ⟨y', rfl⟩ : ∃ y', Prod.map (Prod.map j id) id y' = y := by
      obtain ⟨m, -, hm⟩ := hu.right_mem.1.1
      exact ⟨(m, y.2), Prod.ext hm rfl⟩
    have hi : Injective (Prod.map (Prod.map j (id : (Fin N → ℂ) → _)) (id : PlanePair → _)) :=
      hj'.isOpenEmbedding.injective.prodMap injective_id
    rw [hi.extend_apply, hi.extend_apply] at hdeg
    refine hq x' y' u hu hu0 (fun z hz => ?_) hdeg b v hv
    obtain ⟨m, hm, hmR⟩ := h3 z hz
    exact ⟨(m, (stripForm u z).1.2), ⟨hmR, StripPath.stripArc_eq_stripForm u z.2 ⟨z.1, hz.1.1⟩ ▸
      hB.norm_plane_le hP (by linarith) hu _⟩, Prod.ext hm rfl⟩

end SymplecticKhovanov
