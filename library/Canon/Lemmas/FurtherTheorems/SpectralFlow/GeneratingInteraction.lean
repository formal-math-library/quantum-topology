/-
The interaction that generates the limit of the spectral flows.
-/
import Canon.Lemmas.FurtherTheorems.SpectralFlow.JoinedTerms
import Canon.Lemmas.FurtherTheorems.SpectralFlow.LimitFlow
import Canon.Lemmas.FurtherTheorems.SpectralFlow.PieceLimit
import Canon.Lemmas.FurtherTheorems.SpectralFlow.TermPieces
import Canon.Lemmas.StandardForms.SpectralFlow.InteractionFlow

/-!
# The generating interaction

The generator in a finite volume of the spectral flow of an interaction is the sum of the pieces of
the averaged evolutions of its terms, on the thickenings of their supports.  As the volume grows the
pieces converge.  The sums of the limits with the same support form an interaction that decays as
the bounds of the pieces do and generates the limit of the flows.

* `FurtherTheorems.SpectralFlow.GrowthIndex`: the indices of the pieces.
* `FurtherTheorems.SpectralFlow.sum_volumeTerms`: the pieces sum to the generator.
* `FurtherTheorems.SpectralFlow.exists_generatingInteraction`: the interaction and the limit flow.
* `FurtherTheorems.SpectralFlow.exists_hasDerivWithinAt_limit`: the derivative of the limit flow.
-/

open MeasureTheory Filter Finset LatticeDynamics
open scoped Topology

namespace FurtherTheorems.SpectralFlow

section index

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V)

/-- A set with a radius at which its thickening is larger than before. -/
abbrev GrowthIndex : Type _ :=
  {q : Finset V × ℕ // ∀ m < q.2, thicken G q.1 m ≠ thicken G q.1 q.2}

variable {G}

/-- The thickening of the set of an index by its radius. -/
def GrowthIndex.support (i : GrowthIndex G) : Finset V := thicken G i.1.1 i.1.2

/-- A finite set is the thickening of finitely many indices. -/
theorem GrowthIndex.finite_support (Z : Finset V) :
    {i : GrowthIndex G | i.support = Z}.Finite := by
  refine Set.Finite.of_finite_image (f := fun i => i.1.1) (Z.powerset.finite_toSet.subset ?_) ?_
  · rintro _ ⟨i, rfl, rfl⟩
    exact mem_coe.2 (mem_powerset.2 (subset_thicken G _ _))
  · rintro ⟨⟨Y, m⟩, hm⟩ hi ⟨⟨Y', n⟩, hn⟩ hj (rfl : Y = Y')
    have h : thicken G Y m = thicken G Y n := Eq.trans hi (Eq.symm hj)
    rcases lt_trichotomy m n with hmn | rfl | hmn
    exacts [absurd h (hn m hmn), rfl, absurd h.symm (hm n hmn)]

open Classical in
/-- The indices with a set inside the volume and a radius at most `N`. -/
noncomputable def growthIndices (Λ : Finset V) (N : ℕ) : Finset (GrowthIndex G) :=
  (Λ.powerset ×ˢ range (N + 1)).subtype _

/-- An index belongs to them if its set is inside the volume and its radius at most `N`. -/
theorem mem_growthIndices {Λ : Finset V} {N : ℕ} {i : GrowthIndex G} :
    i ∈ growthIndices Λ N ↔ i.1.1 ⊆ Λ ∧ i.1.2 ≤ N := by
  simp [growthIndices]

end index

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V) {A : Type*} [CStarAlgebra A]
  {P : Finset V → StarSubalgebra ℂ A} (hP : IsLocalNet P) {W : ℝ → ℝ} {H : A}

/-- The averaged evolution of an element that commutes with the Hamiltonian is a multiple of it. -/
theorem smearedEvolution_of_commute (W : ℝ → ℝ) {a : A} (h : Commute H a) :
    smearedEvolution W H a = (∫ t, W t) • a := by
  have h' : ∀ t, heisenberg H t a = a := fun t => by
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    rw [heisenberg, ((h.smul_left _).exp_left).eq, mul_assoc,
      ← NormedSpace.exp_add_of_commute ((Commute.refl _).neg_right), add_neg_cancel,
      NormedSpace.exp_zero, mul_one]
  simp only [smearedEvolution, h']
  exact integral_smul_const W a

/-- The pieces of a term of the volume sum to its averaged evolution. -/
theorem sum_range_termPiece {Λ : Finset V} (hH : H ∈ P Λ) {Y : Finset V} (hY : Y ⊆ Λ)
    {a : A} (ha : a ∈ P Y) {N : ℕ} (hN : ∀ x ∈ Λ, ∀ y ∈ Λ, G.dist x y ≤ N) :
    ∑ n ∈ range (N + 1), termPiece G hP W Λ H Y a n = smearedEvolution W H a := by
  rcases Y.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · have hc := smearedEvolution_of_commute W (hP.commute (disjoint_empty_right Λ) H hH a ha)
    simp only [termPiece, IsLocalNet.sum_localPiece]
    rw [hP.expect_eq_of_commute (empty_subset _), IsLocalNet.expect_empty]
    · rfl
    · intro x _ u hu
      rw [hc]
      exact (hP.commute (disjoint_empty_left _) a ha u hu).smul_left _
  · exact sum_termPiece G fun x hx => (mem_thicken G).2 ⟨y, hy, hN y (hY hy) x hx⟩

/-- The piece at a radius where the thickening does not grow vanishes. -/
theorem termPiece_eq_zero {Λ Y : Finset V} {a : A} {m n : ℕ} (hmn : m < n)
    (h : thicken G Y m = thicken G Y n) : termPiece G hP W Λ H Y a n = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hmn)
  have h' : thicken G Y n = thicken G Y (n + 1) :=
    (thicken_mono G Y n.le_succ).antisymm (h ▸ thicken_mono G Y (Nat.lt_succ_iff.1 hmn))
  rw [termPiece, IsLocalNet.localPiece, h', sub_self]

/-- **The pieces of the generator.** The pieces of the terms in a volume sum to the averaged
evolution of the sum of the terms. -/
theorem sum_growthIndices_termPiece (hW : Integrable W) (hsa : IsSelfAdjoint H) {Λ : Finset V}
    (hH : H ∈ P Λ) {a : Finset V → A} (ha : ∀ Y, a Y ∈ P Y) {N : ℕ}
    (hN : ∀ x ∈ Λ, ∀ y ∈ Λ, G.dist x y ≤ N) :
    ∑ i ∈ growthIndices (G := G) Λ N, termPiece G hP W Λ H i.1.1 (a i.1.1) i.1.2 =
      smearedEvolution W H (∑ Y ∈ Λ.powerset, a Y) := by
  classical
  rw [smearedEvolution_sum _ hW hsa, growthIndices,
    sum_subtype_eq_sum_filter fun q : Finset V × ℕ => termPiece G hP W Λ H q.1 (a q.1) q.2,
    sum_filter_of_ne fun q _ hq m hm h => hq (termPiece_eq_zero G hP hm h), sum_product]
  exact sum_congr rfl fun Y hY =>
    sum_range_termPiece G hP hH (Finset.mem_powerset.1 hY) (ha Y) hN

section terms

variable {b : Finset V → ℝ} {c : Finset V → ℝ} {h a : Finset V → ℝ → A} {β : Finset V × ℕ → ℝ}

/-- The pieces in the volume of the averaged evolutions of the terms inside it. -/
noncomputable def volumeTerms (W : ℝ → ℝ) (h a : Finset V → ℝ → A) (Λ : Finset V)
    (i : GrowthIndex G) (r : ℝ) : A :=
  if i.1.1 ⊆ Λ then termPiece G hP W Λ (∑ X ∈ Λ.powerset, h X r) i.1.1 (a i.1.1 r) i.1.2 else 0

/-- The pieces in a volume are local terms. -/
theorem isTermFamily_volumeTerms (hh : IsTermFamily P id b h) (ha : IsTermFamily P id c a)
    (hW : Integrable W) (hβ0 : ∀ q, 0 ≤ β q) {Λ : Finset V} (hβ : ∀ Y, Y ⊆ Λ → ∀ n r,
      ‖termPiece G hP W Λ (∑ X ∈ Λ.powerset, h X r) Y (a Y r) n‖ ≤ β (Y, n)) :
    IsTermFamily P GrowthIndex.support (fun i => β i.1) (volumeTerms G hP W h a Λ) where
  mem i r := by
    rw [volumeTerms]
    split_ifs with hi
    · exact hP.mono inter_subset_right (hP.localPiece_mem (thicken_mono G _)
        (smearedEvolution_powerset_mem hP hh hW hi (ha.mem _ r) r) _)
    · exact zero_mem _
  isSelfAdjoint i r := by
    rw [volumeTerms]
    split_ifs with hi
    · exact isSelfAdjoint_termPiece G (hh.isSelfAdjoint_sum _ r) (ha.isSelfAdjoint _ r) _
    · exact .zero _
  continuous i := by
    unfold volumeTerms
    split_ifs with hi
    · exact (continuous_localPiece hP Λ _ _).comp (continuous_smearedEvolution hW
        (hh.continuous_sum _) (fun r => hh.isSelfAdjoint_sum _ r) (ha.continuous _))
    · exact continuous_const
  norm_le i r := by
    rw [volumeTerms]
    split_ifs with hi
    · exact hβ _ hi _ r
    · simpa using hβ0 _

/-- The pieces in a volume sum to its generator. -/
theorem sum_volumeTerms (hh : IsTermFamily P id b h) (ha : IsTermFamily P id c a)
    (hW : Integrable W) {Λ : Finset V} {N : ℕ} (hN : ∀ x ∈ Λ, ∀ y ∈ Λ, G.dist x y ≤ N) (r : ℝ) :
    ∑ i ∈ growthIndices Λ N, volumeTerms G hP W h a Λ i r =
      smearedEvolution W (∑ X ∈ Λ.powerset, h X r) (∑ Y ∈ Λ.powerset, a Y r) := by
  rw [← sum_growthIndices_termPiece G hP hW (hh.isSelfAdjoint_sum _ r)
    (sum_mem fun X hX => hP.mono (Finset.mem_powerset.1 hX) (hh.mem X r)) (fun Y => ha.mem Y r) hN]
  exact sum_congr rfl fun i hi => if_pos (mem_growthIndices.1 hi).1

variable {F F' : V → V → ℝ} {K K' : ℝ}

/-- **The generating interaction.** The limits of the pieces form an interaction, which inherits the
bounds through two sites.  Along every sequence of volumes growing to the whole space the flows of
the generators converge to a continuous cocycle of automorphisms, to which the flows of the
interaction in all finite sets converge, too. -/
theorem exists_generatingInteraction (hD : Dense (⋃ X, (P X : Set A))) (hF : IsSummableWeight F)
    (hK0 : 0 ≤ K) (hK : HasPairSums id b F K) (hh : IsTermFamily P id b h)
    (ha : IsTermFamily P id c a) (hW : Integrable W) (hβ0 : ∀ q, 0 ≤ β q)
    (hβ : ∀ Λ Y, Y ⊆ Λ → ∀ n r,
      ‖termPiece G hP W Λ (∑ X ∈ Λ.powerset, h X r) Y (a Y r) n‖ ≤ β (Y, n))
    (hF' : IsSummableWeight F') (hK'0 : 0 ≤ K')
    (hK' : HasPairSums (fun q : Finset V × ℕ => thicken G q.1 q.2) β F' K') :
    ∃ (Ψ : Finset V → ℝ → A) (b' : Finset V → ℝ), IsTermFamily P id b' Ψ ∧
      (∀ F'' K'', HasPairSums (fun q : Finset V × ℕ => thicken G q.1 q.2) β F'' K'' →
        HasPairSums id b' F'' K'') ∧
      ∀ Λ : ℕ → Finset V, Tendsto Λ atTop atTop → ∀ U : ℕ → ℝ → ℝ → A,
        (∀ n, IsEvolution (fun r => smearedEvolution W (∑ X ∈ (Λ n).powerset, h X r)
          (∑ Y ∈ (Λ n).powerset, a Y r)) (U n)) →
        ∃ α : ℝ → ℝ → A ≃⋆ₐ[ℂ] A,
          (∀ a : A, TendstoUniformlyOn
            (fun n (p : ℝ × ℝ) => star (U n p.1 p.2) * a * U n p.1 p.2)
            (fun p => α p.1 p.2 a) atTop (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) ∧
          (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ a, α s s a = a) ∧
          (∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ a,
            α s t a = α s r (α r t a)) ∧
          (∀ a : A, ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2 a) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) ∧
          ∀ U' : Finset V → ℝ → ℝ → A,
            (∀ X, IsEvolution (fun r => ∑ Z ∈ X.powerset, Ψ Z r) (U' X)) →
            ∀ a : A, TendstoUniformlyOn
              (fun X (p : ℝ × ℝ) => star (U' X p.1 p.2) * a * U' X p.1 p.2)
              (fun p => α p.1 p.2 a) atTop (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
  have hpair : ∀ F'' K'', HasPairSums (fun q : Finset V × ℕ => thicken G q.1 q.2) β F'' K'' →
      HasPairSums (GrowthIndex.support (G := G)) (fun i => β i.1) F'' K'' := by
    intro F'' K'' h x y I hI
    refine le_of_eq_of_le (sum_map I (Function.Embedding.subtype _) β).symm (h x y _ fun q hq => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hq
    exact hI i hi
  have hV := fun Λ => isTermFamily_volumeTerms G hP hh ha hW hβ0 (hβ Λ)
  choose L hLc hL hLu using fun i : GrowthIndex G => exists_limitPiece hP hF hK0 hK hh hW
    (ha.mem i.1.1) (ha.isSelfAdjoint i.1.1) (ha.continuous i.1.1) (ha.norm_le i.1.1)
    (thicken_mono G i.1.1) i.1.2
  have hlim : ∀ i, TendstoUniformlyOn (fun Λ => volumeTerms G hP W h a Λ i) (L i) atTop .univ :=
    fun i => (tendstoUniformlyOn_univ.2 (hLu i)).congr ((eventually_ge_atTop i.1.1).mono
      fun Λ hΛ r _ => (if_pos hΛ).symm)
  have hLf : IsTermFamily P GrowthIndex.support (fun i => β i.1) L :=
    ⟨fun i r => (hL i r).1, fun i r => (hL i r).2, hLc, fun i r =>
      le_of_tendsto ((hlim i).tendsto_at (Set.mem_univ r)).norm
        (.of_forall fun Λ => (hV Λ).norm_le i r)⟩
  refine ⟨joinTerms GrowthIndex.finite_support L, joinTerms GrowthIndex.finite_support
    fun i => β i.1, hLf.joinTerms _, fun F'' K'' h => (hpair F'' K'' h).joinTerms _,
    fun Λ hΛ U hU => ?_⟩
  set N : ℕ → ℕ := fun n => n + (Λ n).sup fun x => (Λ n).sup (G.dist x) with hN
  have hNle : ∀ n, ∀ x ∈ Λ n, ∀ y ∈ Λ n, G.dist x y ≤ N n := fun n x hx y hy =>
    (le_sup hy).trans ((le_sup (f := fun x => (Λ n).sup (G.dist x)) hx).trans (Nat.le_add_left _ _))
  have hI : ∀ i : GrowthIndex G, ∀ᶠ n in atTop, i ∈ growthIndices (Λ n) (N n) := fun i => by
    filter_upwards [hΛ.eventually (eventually_ge_atTop i.1.1), eventually_ge_atTop i.1.2]
      with n hn hn'
    exact mem_growthIndices.2 ⟨hn, hn'.trans (Nat.le_add_right _ _)⟩
  have hlim' : ∀ i, TendstoUniformlyOn (fun n => volumeTerms G hP W h a (Λ n) i) (L i) atTop
      (Set.Icc 0 1) := fun i =>
    ((hlim i).mono (Set.subset_univ _)).seq_tendstoUniformlyOn Λ hΛ
  have hU' : ∀ n, IsEvolution
      (fun r => ∑ i ∈ growthIndices (Λ n) (N n), volumeTerms G hP W h a (Λ n) i r) (U n) :=
    fun n => by simpa only [sum_volumeTerms G hP hh ha hW (hNle n)] using hU n
  obtain ⟨α, hα, h1, h2, h3⟩ := exists_limit_automorphisms_of_tendsto hP hD hF' (fun i => hβ0 i.1)
    hK'0 (hpair _ _ hK') (fun n => hV (Λ n)) hI hlim' hU'
  refine ⟨α, hα, h1, h2, h3, fun U' hU'' => tendstoUniformlyOn_of_eventually_norm_conj_sub_le hD
    (fun n p _ => (hU n).mem_unitary _ _) (fun X p _ => (hU'' X).mem_unitary _ _)
    (fun X₀ ε hε => ?_) hα⟩
  have hJ : ∀ i : GrowthIndex G, ∀ᶠ X in atTop,
      i ∈ indicesOf GrowthIndex.finite_support (Finset.powerset X) := fun i =>
    (eventually_ge_atTop i.support).mono fun X hX =>
      (mem_indicesOf _).2 (Finset.mem_powerset.2 hX)
  filter_upwards [eventually_norm_conj_sub_conj_le (f := fun _ => L) hP hF' (fun i => hβ0 i.1) hK'0
    (hpair _ _ hK') (fun _ => hLf) (fun n => hV (Λ n)) hJ hI
    (fun i u hu => .of_forall fun _ _ _ => refl_mem_uniformity hu) hlim' (fun X => by
      simpa only [← Finset.sum_apply, ← sum_joinTerms GrowthIndex.finite_support L fun i =>
        mem_indicesOf _] using hU'' X) hU' X₀ hε] with q hq a ha p hp
  exact hq a ha _ hp.1 _ hp.2

end terms

variable {F : V → V → ℝ} {K : ℝ} {b : Finset V → ℝ} {Ψ : Finset V → ℝ → A}

/-- **The derivative of the limit flow.** The limit of the flows of an interaction is generated by
it: on local elements, its derivative is the flow of `i` times the commutator with the sum of the
terms. -/
theorem exists_hasDerivWithinAt_limit (hP : IsLocalNet P) (hF : IsSummableWeight F) (hK0 : 0 ≤ K)
    (hK : HasPairSums id b F K) (hΨ : IsTermFamily P id b Ψ) {Λ : ℕ → Finset V}
    (hΛ : Tendsto Λ atTop atTop) {α : ℝ → ℝ → A ≃⋆ₐ[ℂ] A}
    (hα : ∀ U : Finset V → ℝ → ℝ → A,
      (∀ X, IsEvolution (fun r => ∑ Z ∈ X.powerset, Ψ Z r) (U X)) →
      ∀ a : A, TendstoUniformlyOn (fun X (p : ℝ × ℝ) => star (U X p.1 p.2) * a * U X p.1 p.2)
        (fun p => α p.1 p.2 a) atTop (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    (hc : ∀ a : A, ContinuousOn (fun p : ℝ × ℝ => α p.1 p.2 a) (Set.Icc 0 1 ×ˢ Set.Icc 0 1))
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) {X₀ : Finset V} {a : A}
    (ha : a ∈ P X₀) :
    ∃ δ, Tendsto (fun n => ∑ Z ∈ (Λ n).powerset, (Ψ Z t * a - a * Ψ Z t)) atTop (𝓝 δ) ∧
      HasDerivWithinAt (fun r => α s r a) (α s t (Complex.I • δ)) (Set.Icc 0 1) t := by
  choose U hU using fun S : Finset V => hΨ.exists_isEvolution S.powerset
  obtain ⟨δ, hδ, h⟩ := StandardForms.SpectralFlow.hasDerivWithinAt_limit_flow hP hF
    (Φ := fun Z r => -Ψ Z r) (b := b) ⟨fun X t => neg_mem (hΨ.mem X t),
      fun X t => (hΨ.isSelfAdjoint X t).neg, fun X => (hΨ.continuous X).neg,
      fun X t => (norm_neg _).trans_le (hΨ.norm_le X t), K, hK0, hK⟩ hΛ (U := U)
    (fun S => ⟨(hU S).self, (hU S).mem_unitary, by simpa using (hU S).hasDerivAt, (hU S).cocycle⟩)
    hs (f := fun r e => α s r e) (fun r _ e e' => by
      rw [← map_sub]
      exact (StarAlgEquiv.norm_map (α s r) _).le)
    (fun e => (hc e).comp (f := fun r => (s, r)) (by fun_prop) fun r hr => ⟨hs, hr⟩)
    (fun r hr e => ((hα U hU e).tendsto_at (x := (s, r)) ⟨hs, hr⟩).comp hΛ) ha ht
  refine ⟨-δ, hδ.neg.congr fun n => ?_, by simpa using h⟩
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun Z _ => by
    rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add, neg_neg, ← sub_eq_add_neg]

end FurtherTheorems.SpectralFlow
