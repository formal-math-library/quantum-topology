/-
The part of a fibred 3-manifold off a disc of the sphere, from the parts over the other discs.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Collar
import Canon.Lemmas.FurtherProofs.GraphManifold.DiscPair
import Canon.Lemmas.FurtherProofs.GraphManifold.Legs
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.Attach
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.SphereBundle

/-!
# Planar assembly

Let a 3-manifold be mapped to the sphere so that the map is a circle bundle off finitely many discs
over all but one of which stand legs.  Two of the discs with a pair of pants that surrounds them are
a new leg, so the legs grow together to one, and the part of the manifold off the last disc is made
of the pieces of a tree.

## Main results

* `GraphManifold.IsLeg.exists_gluing`: a leg is glued to a fibred torus.
* `GraphManifold.exists_realisesOn_annulus`, `GraphManifold.exists_realisesOn_pants`: one and two
  legs.
* `GraphManifold.exists_realisesOn_compl`: any number of legs.
-/

open Topology Manifold3 Metric Set unitInterval Function
open scoped Manifold OnePoint

noncomputable section

universe u

namespace FurtherProofs.GraphManifold

variable {Y : Type u} [TopologicalSpace Y]

/-- Two embeddings of one space with the same image differ by a homeomorphism. -/
theorem exists_homeomorph_of_range_eq {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    {f g : A → X} (hf : IsEmbedding f) (hg : IsEmbedding g) (h : range f = range g) :
    ∃ θ : A ≃ₜ A, ∀ x, g (θ x) = f x := by
  refine ⟨hf.toHomeomorph.trans ((Homeomorph.setCongr h).trans hg.toHomeomorph.symm), fun x => ?_⟩
  exact congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply _)

/-- The boundary torus of a part of a space that is made of the pieces of a tree. -/
theorem Code.Realises.isEmbedding_val {c : Code} {K : Set Y} {φ : Circle × Circle → K}
    (h : c.Realises K φ) : IsEmbedding fun x => (φ x : Y) :=
  IsEmbedding.subtypeVal.comp h.compact.2.2.isEmbedding

/-- The boundary of a leg is glued to a torus that is fibred over the boundary of the disc. -/
theorem IsLeg.exists_gluing {B : Type*} [TopologicalSpace B] [T2Space B] {q : Y → B} {D : ℂ → B}
    {m : ℤ} {s : Code} (hs : IsLeg q D m s) (hm : 2 ≤ m) {ψ : Circle × Circle → Y}
    (hψ : IsEmbedding ψ) (hr : range ψ = q ⁻¹' (D '' sphere 0 1)) {β : Circle → B}
    (hβ : Continuous β) (hβ' : Injective β) (hβr : range β = D '' sphere 0 1)
    (h : ∀ u v, q (ψ (u, v)) = β u) :
    ∃ (A : Gluing) (s' : Code) (g : Circle × Circle → q ⁻¹' (D '' closedBall 0 1)),
      A.IsReduced s' ∧ s'.IsReduced ∧ s'.Realises _ g ∧
        ∀ x, (g x : Y) = ψ (Torus.monomialMap A.1 x) := by
  obtain ⟨f, ⟨φ, hφ, hφf⟩, hfr, hsol⟩ := hs.exists_realisesOn
  obtain rfl : (fun x => (φ x : Y)) = f := funext hφf
  obtain ⟨A, s', g, hs', hg, hgψ, hA⟩ := hφ.exists_gluing hψ (hfr.trans hr.symm)
  have hsolid : s' = .solid → s = .solid := by
    rintro rfl
    rcases hs' with h | h
    exacts [h.symm, Code.mirror_eq_solid_iff.1 h.symm]
  refine ⟨A, s', g, fun h0 => ?_, ?_, hg, hgψ⟩
  · obtain ⟨β₀, a, hβ₀, hβ₀', hβ₀r, ha, hq⟩ := hsol (hsolid h0)
    obtain ⟨θ, hθ⟩ := exists_homeomorph_of_range_eq
      (hβ₀.isClosedEmbedding hβ₀').isEmbedding (hβ.isClosedEmbedding hβ').isEmbedding
      (hβ₀r.trans hβr.symm)
    obtain ⟨Θ, hΘ⟩ := exists_homeomorph_of_range_eq hφ.isEmbedding_val hψ (hfr.trans hr.symm)
    let g₀ : C(Circle, Circle × Circle) := ⟨fun z => Θ (z, 1), by fun_prop⟩
    have hg₀ : ContinuousMap.fst.comp g₀ =
        (θ : C(Circle, Circle)).comp ⟨fun z => z ^ a, continuous_zpow a⟩ :=
      ContinuousMap.ext fun z => hβ' <| by
        show β (Θ (z, 1)).1 = β (θ (z ^ a))
        rw [hθ, ← hq]
        exact (h _ _).symm.trans (congrArg q (hΘ _))
    rw [hA g₀ fun z => hΘ _, Torus.loopClass_zero, hg₀, Circle.degree_comp, Circle.degree_zpow,
      abs_mul]
    rcases Circle.degree_homeomorph θ with h | h <;> simpa [h] using hm.trans ha
  · rcases hs' with rfl | rfl
    exacts [hs.isReduced, hs.isReduced.mirror]

/-- A leg whose disc is surrounded by an annulus. -/
theorem exists_realisesOn_annulus {B : Type*} [TopologicalSpace B] [T2Space B] {q : Y → B}
    (hq : Continuous q) {U V : Set B} {D : ℂ → B} (hD : IsOpenEmbedding D)
    {s : Code} {f : Circle × Circle → Y} (hs : s.RealisesOn (q ⁻¹' (D '' closedBall 0 1)) f)
    (hf : range f = q ⁻¹' (D '' sphere 0 1)) {C : (Circle × Circle) × I → Y}
    (hC : IsClosedEmbedding C) (hCr : range C = q ⁻¹' (U ∪ D '' ball 0 1)ᶜ)
    (hC0 : (range fun x => C (x, 0)) = q ⁻¹' (D '' sphere 0 1))
    (hC1 : (range fun x => C (x, 1)) = q ⁻¹' V) (hU : Disjoint U (D '' closedBall 0 1))
    (hUo : IsOpen U) : ∃ f', s.RealisesOn (q ⁻¹' U)ᶜ f' ∧ range f' = q ⁻¹' V := by
  obtain ⟨φ, hφ, hφf⟩ := hs
  obtain rfl : (fun x => (φ x : Y)) = f := funext hφf
  have hK : IsClosed (q ⁻¹' (D '' closedBall 0 1)) :=
    ((isCompact_closedBall 0 1).image hD.continuous).isClosed.preimage hq
  have h0 : IsClosedEmbedding fun x : Circle × Circle => ((x, 0) : (Circle × Circle) × I) :=
    Continuous.isClosedEmbedding (by fun_prop) fun x y h => congrArg Prod.fst h
  obtain ⟨θ, hθ⟩ := exists_homeomorph_of_range_eq hφ.isEmbedding_val (hC.comp h0).isEmbedding
    (hf.trans hC0.symm)
  have hM := (hUo.preimage hq).isClosed_compl.isClosedEmbedding_subtypeVal
  have hKM : q ⁻¹' (D '' closedBall 0 1) ⊆ (q ⁻¹' U)ᶜ := fun y hy hy' => hU.le_bot ⟨hy', hy⟩
  have hCM : ∀ p, C p ∈ (q ⁻¹' U)ᶜ := fun p hp =>
    (hCr.subset (mem_range_self p) : _) (Or.inl hp)
  have hglue : IsGluedAlong (inclusion hKM)
      (fun p : (Circle × Circle) × I => (⟨C (θ p.1, p.2), hCM _⟩ : ((q ⁻¹' U)ᶜ : Set Y))) φ
      fun x => (x, 0) := by
    refine ⟨hM.of_comp_iff.1 hK.isClosedEmbedding_subtypeVal, hM.of_comp_iff.1
      (hC.comp (θ.prodCongr (.refl I)).isClosedEmbedding), ?_, fun k p => ?_⟩
    · refine eq_univ_of_forall fun y => ?_
      by_cases hy : q y ∈ D '' ball 0 1
      · exact Or.inl ⟨⟨y, image_mono ball_subset_closedBall hy⟩, rfl⟩
      · obtain ⟨p, hp⟩ : (y : Y) ∈ range C := hCr.symm.subset fun h => h.elim y.2 hy
        exact Or.inr ⟨(θ.symm p.1, p.2), Subtype.ext (by simpa using hp)⟩
    · refine Subtype.ext_iff.trans ⟨fun h => ?_, ?_⟩
      · obtain ⟨w, hw, hwk⟩ := k.2
        have hk : ¬ (q k ∈ U ∪ D '' ball 0 1) := hCr.subset ⟨_, h.symm⟩
        have hw' : w ∈ sphere (0 : ℂ) 1 := (le_antisymm hw <| not_lt.1 fun hlt =>
          hk (Or.inr ⟨w, hlt, hwk⟩) : dist w 0 = 1)
        obtain ⟨x, hx⟩ := hC0.symm.subset (show q k ∈ D '' sphere 0 1 from ⟨w, hw', hwk⟩)
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hC.injective (hx.trans h))
        exact ⟨p.1, Subtype.ext (hx.symm.trans ((congrArg (fun x => C (x, 0)) h1).trans (hθ _))),
          Prod.ext rfl h2.symm⟩
      · rintro ⟨x, rfl, rfl⟩
        exact (hθ x).symm
  refine ⟨fun x => C (θ x, 1), ⟨_, hφ.absorb hglue, fun _ => rfl⟩, ?_⟩
  rw [← hC1]
  exact θ.surjective.range_comp fun x => C (x, 1)

/-- Two legs whose discs lie in the holes of a pair of pants. -/
theorem exists_realisesOn_pants {B : Type*} [TopologicalSpace B] [T2Space B] {q : Y → B}
    (hq : Continuous q) {D : Fin 3 → ℂ → B} (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    {j : holedAnnulus 1 × Circle → Y} {ψ : holedAnnulus 1 → B} (hj : IsClosedEmbedding j)
    (hψ : IsClosedEmbedding ψ) (hjψ : ∀ x v, q (j (x, v)) = ψ x) (hjr : range j = q ⁻¹' range ψ)
    (hψr : range ψ = (⋃ i, D i '' ball 0 1)ᶜ)
    (hψi : ∀ i, (range fun u => ψ (boundaryCircle 1 i u)) = D i '' sphere 0 1)
    {s : Fin 3 → Code} {m : ℤ} (hm : 2 ≤ m) (hs : ∀ i, i ≠ 0 → IsLeg q (D i) m (s i)) :
    ∃ (t : Code) (f : Circle × Circle → Y), t.IsReduced ∧ t ≠ .solid ∧
      t.RealisesOn (q ⁻¹' (D 0 '' ball 0 1))ᶜ f ∧ range f = q ⁻¹' (D 0 '' sphere 0 1) ∧
      ∃ β : Circle → B, Continuous β ∧ Injective β ∧ ∀ u v, q (f (u, v)) = β u := by
  have hK : ∀ i, IsClosed (q ⁻¹' (D i '' closedBall 0 1)) := fun i =>
    ((isCompact_closedBall 0 1).image (hD i).continuous).isClosed.preimage hq
  have hM : IsClosed (q ⁻¹' (D 0 '' ball 0 1))ᶜ :=
    (((hD 0).isOpenMap _ isOpen_ball).preimage hq).isClosed_compl
  have hM := hM.isClosedEmbedding_subtypeVal
  have hβ : ∀ i, Continuous fun u => ψ (boundaryCircle 1 i u) := fun i =>
    hψ.continuous.comp (continuous_pantsCircle i)
  have hβ' : ∀ i, Injective fun u => ψ (boundaryCircle 1 i u) := fun i =>
    hψ.injective.comp (injective_pantsCircle i)
  have hr : ∀ i, range (j ∘ pantsTorus i) = q ⁻¹' (D i '' sphere 0 1) := fun i => by
    rw [← hψi]
    refine Subset.antisymm ?_ fun y ⟨u, hu⟩ => ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨x.1, (hjψ _ _).symm⟩
    · obtain ⟨⟨x, v⟩, rfl⟩ := hjr.symm.subset (show q y ∈ range ψ from ⟨_, hu⟩)
      rw [hjψ] at hu
      exact ⟨(u, v), congrArg (fun x => j (x, v)) (hψ.injective hu)⟩
  have hleg : ∀ i, i ≠ 0 → ∃ (A : Gluing) (s' : Code)
      (g : Circle × Circle → q ⁻¹' (D i '' closedBall 0 1)), A.IsReduced s' ∧ s'.IsReduced ∧
        s'.Realises _ g ∧ ∀ x, (g x : Y) = (j ∘ pantsTorus i) (Torus.monomialMap A.1 x) :=
    fun i hi => (hs i hi).exists_gluing hm (hj.comp (isClosedEmbedding_pantsTorus i)).isEmbedding
      (hr i) (hβ i) (hβ' i) (hψi i) fun u v => hjψ _ _
  have key : ∀ (i : Fin 3) (A : Gluing) (g : Circle × Circle → q ⁻¹' (D i '' closedBall 0 1)),
      (∀ x, (g x : Y) = (j ∘ pantsTorus i) (Torus.monomialMap A.1 x)) →
        ∀ x (k : q ⁻¹' (D i '' closedBall 0 1)),
          j x = k ↔ ∃ y, x = pantsTorus i (A.homeo y) ∧ k = g y := fun i A g hg x k => by
    constructor
    · intro h
      obtain ⟨w, hw, hwk⟩ := k.2
      have hk : q k ∈ (⋃ i, D i '' ball 0 1)ᶜ := hψr ▸ hjr.subset ⟨x, h⟩
      have hw' : w ∈ sphere (0 : ℂ) 1 := (le_antisymm hw <| not_lt.1 fun hlt =>
        hk (mem_iUnion.2 ⟨i, w, hlt, hwk⟩) : dist w 0 = 1)
      obtain ⟨y, hy⟩ := (hr i).symm.subset (show q k ∈ D i '' sphere 0 1 from ⟨w, hw', hwk⟩)
      refine ⟨A.homeo.symm y, ?_, Subtype.ext ?_⟩
      · rw [A.homeo.apply_symm_apply]
        exact hj.injective (h.trans hy.symm)
      · rw [hg, ← A.homeo_apply, A.homeo.apply_symm_apply, hy]
    · rintro ⟨y, rfl, rfl⟩
      exact (hg y).symm
  obtain ⟨A, s₁, g₁, hA, h₁, hg₁, hg₁j⟩ := hleg 1 (by decide)
  obtain ⟨B, s₂, g₂, hB, h₂, hg₂, hg₂j⟩ := hleg 2 (by decide)
  have hKM : ∀ i, i ≠ 0 → q ⁻¹' (D i '' closedBall 0 1) ⊆ (q ⁻¹' (D 0 '' ball 0 1))ᶜ :=
    fun i hi y hy hy' => (hdisj hi).le_bot ⟨hy, image_mono ball_subset_closedBall hy'⟩
  have hjM : ∀ x, j x ∈ (q ⁻¹' (D 0 '' ball 0 1))ᶜ := fun x hx =>
    (hψr ▸ hjr.subset (mem_range_self x) : q (j x) ∈ (⋃ i, D i '' ball 0 1)ᶜ)
      (mem_iUnion.2 ⟨0, hx⟩)
  have hglue : IsGluedAlong (fun x => (⟨j x, hjM x⟩ : ((q ⁻¹' (D 0 '' ball 0 1))ᶜ : Set Y)))
      (Sum.elim (inclusion (hKM 1 (by decide))) (inclusion (hKM 2 (by decide)))) (nodeSeam A B)
      (Sum.map g₁ g₂) := by
    refine ⟨hM.of_comp_iff.1 hj, (hM.of_comp_iff.1 (hK 1).isClosedEmbedding_subtypeVal).sumElim
      (hM.of_comp_iff.1 (hK 2).isClosedEmbedding_subtypeVal) ?_, ?_, fun x z => ?_⟩
    · exact (inclusion_injective _).sumElim (inclusion_injective _) fun x y h =>
        (hdisj (by decide : (1 : Fin 3) ≠ 2)).le_bot
          ⟨x.2, (congrArg Subtype.val h : (x : Y) = y) ▸ y.2⟩
    · refine eq_univ_of_forall fun y => ?_
      by_cases hy : q y ∈ range ψ
      · obtain ⟨x, hx⟩ := hjr.symm.subset hy
        exact Or.inl ⟨x, Subtype.ext hx⟩
      · rw [hψr, mem_compl_iff, not_not, mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_two] at hy
        rcases hy with hy | hy | hy
        · exact (y.2 hy).elim
        · exact Or.inr ⟨.inl ⟨y, image_mono ball_subset_closedBall hy⟩, rfl⟩
        · exact Or.inr ⟨.inr ⟨y, image_mono ball_subset_closedBall hy⟩, rfl⟩
    · rcases z with k | k
      · refine Subtype.ext_iff.trans ((key 1 A g₁ hg₁j x k).trans ?_)
        simp [nodeSeam]
      · refine Subtype.ext_iff.trans ((key 2 B g₂ hg₂j x k).trans ?_)
        simp [nodeSeam]
  exact ⟨.node A s₁ B s₂, j ∘ pantsTorus 0, ⟨hA, h₁, hB, h₂⟩, by simp,
    ⟨_, hglue.realises_node hg₁ hg₂, fun _ => rfl⟩, hr 0, _, hβ 0, hβ' 0, fun u v => hjψ _ _⟩

/-- **Planar assembly.**  Let an oriented closed 3-manifold be mapped to the sphere so that the map
is a circle bundle off finitely many disjoint discs.  If the parts over all discs but one are legs,
then the part off the last one is made of the pieces of a tree, and if there are at least two legs,
the first coordinate of its boundary torus runs round the last disc. -/
theorem exists_realisesOn_compl [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) 1 Y]
    (o : Manifold.Orientation (𝓡 3) Y) {q : Y → OnePoint ℂ}
    (hq : Continuous q) {n : ℕ} {D : Fin (n + 2) → ℂ → OnePoint ℂ}
    (hD : ∀ i, IsOpenEmbedding (D i))
    (hdisj : Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1))
    (hloc : ∀ x, (∀ i, x ∉ D i '' ball 0 1) → IsCircleBundleAt q x)
    {s : Fin (n + 2) → Code} {m : ℤ} (hm : n ≠ 0 → 2 ≤ m)
    (hs : ∀ i, i ≠ 0 → IsLeg q (D i) m (s i)) :
    ∃ (t : Code) (f : Circle × Circle → Y), t.IsReduced ∧
      t.RealisesOn (q ⁻¹' (D 0 '' ball 0 1))ᶜ f ∧ range f = q ⁻¹' (D 0 '' sphere 0 1) ∧
      (n = 0 → t = s 1) ∧ (n ≠ 0 → t ≠ .solid ∧ ∃ β : Circle → OnePoint ℂ, Continuous β ∧
        Function.Injective β ∧ ∀ u v, q (f (u, v)) = β u) := by
  induction n with
  | zero =>
    obtain ⟨C, hC, hCr, hC0, hC1⟩ := exists_annulusProduct o hD hdisj hloc
    obtain ⟨f, hf, hfr, -⟩ := (hs 1 one_ne_zero).exists_realisesOn
    have h2 : ⋃ i, D i '' ball 0 1 = D 0 '' ball 0 1 ∪ D 1 '' ball 0 1 := by
      ext
      exact mem_iUnion.trans Fin.exists_fin_two
    obtain ⟨f', h1, hr⟩ := exists_realisesOn_annulus hq (hD 1) hf hfr hC (h2 ▸ hCr) hC0 hC1
      ((hdisj zero_ne_one).mono_left (image_mono ball_subset_closedBall))
      ((hD 0).isOpenMap _ isOpen_ball)
    exact ⟨s 1, f', (hs 1 one_ne_zero).isReduced, h1, hr, fun _ => rfl, fun h => absurd rfl h⟩
  | succ n ih =>
    have hm' := hm n.succ_ne_zero
    rcases n.eq_zero_or_pos with rfl | hn
    · obtain ⟨j, ψ, hj, hψ, hjψ, hjr, hψr, hψi⟩ := exists_pantsProduct o hD hdisj hloc
      obtain ⟨t, f, h1, h2, h3, h4, h5⟩ :=
        exists_realisesOn_pants hq hD hdisj hj hψ hjψ hjr hψr hψi hm' hs
      exact ⟨t, f, h1, h3, h4, fun h => absurd h one_ne_zero, fun _ => ⟨h2, h5⟩⟩
    -- the last two discs and the others
    let a : Fin (n + 1 + 2) := Fin.last _
    let b : Fin (n + 1 + 2) := (Fin.last _).castSucc
    let c : Fin (n + 1) → Fin (n + 1 + 2) := fun k => k.castSucc.castSucc
    have hab : a ≠ b := (Fin.castSucc_lt_last _).ne'
    have hca : ∀ k, c k ≠ a := fun k => (Fin.castSucc_lt_last _).ne
    have hcb : ∀ k, c k ≠ b := fun k h =>
      (Fin.castSucc_lt_last k).ne (Fin.castSucc_injective _ h)
    have hc : ∀ i, i = a ∨ i = b ∨ ∃ k, i = c k := fun i => by
      induction i using Fin.lastCases with
      | last => exact .inl rfl
      | cast i =>
        induction i using Fin.lastCases with
        | last => exact .inr (.inl rfl)
        | cast k => exact .inr (.inr ⟨k, rfl⟩)
    have ha0 : a ≠ 0 := (hca 0).symm
    have hb0 : b ≠ 0 := (hcb 0).symm
    obtain ⟨D', E, hD', hE, hEb, hEs, ha, hb, hi⟩ := exists_disc_of_pair hD hdisj hab
    have hsub : ∀ D : ℂ → OnePoint ℂ, D '' ball 0 1 ⊆ D '' closedBall 0 1 := fun D =>
      image_mono ball_subset_closedBall
    have hcE : ∀ k, D (c k) '' closedBall 0 1 ⊆ E '' ball 0 1 := fun k => hi _ (hca k) (hcb k)
    -- the two legs over the discs in `D'` make one leg
    have hE' : ∀ A, A ⊆ D' '' ball 0 1 → Disjoint (E '' closedBall 0 1) A := fun A hA => by
      rw [← ball_union_sphere, image_union, hEb, hEs, disjoint_union_left]
      exact ⟨disjoint_compl_left.mono_right (hA.trans (hsub D')),
        ((disjoint_image_iff hD'.injective).2 sphere_disjoint_ball).mono_right hA⟩
    obtain ⟨t, f, ht, ht', hf, hfr⟩ : ∃ (t : Code) (f : Circle × Circle → Y), t.IsReduced ∧
        t ≠ .solid ∧ t.RealisesOn (q ⁻¹' (E '' ball 0 1))ᶜ f ∧
          range f = q ⁻¹' (E '' sphere 0 1) := by
      have h1 : ∀ i, IsOpenEmbedding ((![E, D a, D b] : Fin 3 → ℂ → OnePoint ℂ) i) := fun i => by
        fin_cases i
        exacts [hE, hD a, hD b]
      have h2 : Pairwise fun i j => Disjoint ((![E, D a, D b] : Fin 3 → ℂ → OnePoint ℂ) i ''
          closedBall 0 1) ((![E, D a, D b] : Fin 3 → ℂ → OnePoint ℂ) j '' closedBall 0 1) := by
        intro i j hij
        fin_cases i <;> fin_cases j
        exacts [absurd rfl hij, hE' _ ha, hE' _ hb, (hE' _ ha).symm, absurd rfl hij, hdisj hab,
          (hE' _ hb).symm, hdisj hab.symm, absurd rfl hij]
      have h3 : ∀ i, i ≠ 0 → IsLeg q ((![E, D a, D b] : Fin 3 → ℂ → OnePoint ℂ) i) m
          ((![.solid, s a, s b] : Fin 3 → Code) i) := fun i hi => by
        fin_cases i
        exacts [absurd rfl hi, hs a ha0, hs b hb0]
      obtain ⟨j, ψ, hj, hψ, hjψ, hjr, hψr, hψi⟩ := exists_pantsProduct o h1 h2 fun x hx => by
        refine hloc x fun i h => ?_
        rcases hc i with rfl | rfl | ⟨k, rfl⟩
        exacts [hx 1 h, hx 2 h, hx 0 (hcE k (hsub _ h))]
      obtain ⟨t, f, h4, h5, h6, h7, -⟩ :=
        exists_realisesOn_pants hq h1 h2 hj hψ hjψ hjr hψr hψi hm' h3
      exact ⟨t, f, h4, h5, h6, h7⟩
    have hleg : IsLeg q D' m t := ⟨ht, f, by
      rwa [← preimage_compl, hEb, compl_compl] at hf, by rwa [← hEs], fun h => absurd h ht'⟩
    let D₁ : Fin (n + 2) → ℂ → OnePoint ℂ := Fin.snoc (fun k => D (c k)) D'
    let s₁ : Fin (n + 2) → Code := Fin.snoc (fun k => s (c k)) t
    have hl : D₁ (Fin.last _) = D' := Fin.snoc_last (α := fun _ => ℂ → OnePoint ℂ) _ _
    have hk : ∀ k : Fin (n + 1), D₁ k.castSucc = D (c k) := fun k =>
      Fin.snoc_castSucc (α := fun _ => ℂ → OnePoint ℂ) _ _ k
    have hD₁ : ∀ i, IsOpenEmbedding (D₁ i) := fun i => by
      induction i using Fin.lastCases with
      | last => exact hl ▸ hD'
      | cast k => exact hk k ▸ hD (c k)
    have hD'k : ∀ k, Disjoint (D' '' closedBall 0 1) (D (c k) '' closedBall 0 1) := fun k =>
      (hEb ▸ disjoint_compl_right).mono_right (hcE k)
    have hdisj₁ : Pairwise fun i j =>
        Disjoint (D₁ i '' closedBall 0 1) (D₁ j '' closedBall 0 1) := fun i j hij => by
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd rfl hij
        | cast l => simpa only [hl, hk] using hD'k l
      | cast k =>
        induction j using Fin.lastCases with
        | last => simpa only [hl, hk] using (hD'k k).symm
        | cast l =>
          simp only [hk]
          exact hdisj fun h => hij (Fin.castSucc_injective _ h)
    have hloc₁ : ∀ x, (∀ i, x ∉ D₁ i '' ball 0 1) → IsCircleBundleAt q x := fun x hx =>
      hloc x fun i h => by
        rcases hc i with rfl | rfl | ⟨k, rfl⟩
        · exact hx (Fin.last _) (hl ▸ ha (hsub _ h))
        · exact hx (Fin.last _) (hl ▸ hb (hsub _ h))
        · exact hx k.castSucc (hk k ▸ h)
    have hs₁ : ∀ i, i ≠ 0 → IsLeg q (D₁ i) m (s₁ i) := fun i hi => by
      induction i using Fin.lastCases with
      | last =>
        rw [hl, show s₁ (Fin.last _) = t from Fin.snoc_last (α := fun _ => Code) _ _]
        exact hleg
      | cast k =>
        rw [hk, show s₁ k.castSucc = s (c k) from Fin.snoc_castSucc (α := fun _ => Code) _ _ k]
        exact hs _ fun h => hi (Fin.castSucc_injective _ h)
    obtain ⟨t₁, f₁, h1, h2, h3, -, h4⟩ := ih hD₁ hdisj₁ hloc₁ (fun _ => hm') hs₁
    have h0 : D₁ 0 = D 0 := hk 0
    rw [h0] at h2 h3
    exact ⟨t₁, f₁, h1, h2, h3, fun h => absurd h n.succ_ne_zero, fun _ => h4 hn.ne'⟩

end FurtherProofs.GraphManifold
