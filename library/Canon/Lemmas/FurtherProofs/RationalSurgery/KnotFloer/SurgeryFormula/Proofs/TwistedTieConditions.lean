/-
The order conditions of the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieDomains
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieTriangles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TwistedEntries

/-!
# The order of the generators

The middle generators are ordered by their levels and, at one level, the two sorts by the sign of
the slope.  An entry of multiplicity zero does not raise the level, and when it keeps it the
generators are at one place, where the ties say that it is a leading entry or leads downwards in
the order.

## Main definitions

* `KnotFloer.SurgeryFormula.tieLevel`: the order.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.lower_first`, `first_le`, `lower_second`,
  `lower_middle`, `middle_le`, `null_le`: the six conditions of the twisted triangle.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- *The order of the middle generators*: the level and, at one level, the first sort above the
second exactly for a positive slope. -/
def tieLevel {G₁ G₂ Q : Type*} (g : G₁ ⊕ Q ≃ G₂) (n : ℤ) (A : G₂ → ℚ) (v : G₂) : ℚ ×ₗ Bool :=
  toLex (A v, decide ((g.symm v).isLeft = true ↔ 0 < n))

variable {G₁ G₂ Q : Type*} {g : G₁ ⊕ Q ≃ G₂} {n : ℤ} {A : G₂ → ℚ}

/-- A fall of the level is a fall in the order. -/
theorem tieLevel_lt_of_level_lt {v w : G₂} (h : A v < A w) :
    tieLevel g n A v < tieLevel g n A w :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

/-- At one level the second sort is below the first exactly for a positive slope. -/
theorem tieLevel_kinds {x : G₁} {r : Q} (h : A (g (.inr r)) = A (g (.inl x))) :
    (0 < n → tieLevel g n A (g (.inr r)) < tieLevel g n A (g (.inl x))) ∧
      (n ≤ 0 → tieLevel g n A (g (.inl x)) < tieLevel g n A (g (.inr r))) :=
  ⟨fun hn => Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h, by simp [hn]⟩),
    fun hn => Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨h.symm, by simp [hn.not_gt]⟩)⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Qs K' C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {R : Set ℝ}

omit [RiemannSurface S] [Nonempty S] in
/-- The upper families are among those but the lower circles. -/
theorem subset_upper (F : WindingFrame S (t + 1)) (φ : ℝ) (γ δ : Circle → S) {i : Fin 4}
    (hi : i ≠ 0) : circleSet (IsTwistedSystem.families F φ γ δ i) ⊆
      ⋃ i ∈ {i : Fin 4 | i ≠ 0}, circleSet (IsTwistedSystem.families F φ γ δ i) :=
  fun _ hu => mem_biUnion hi hu

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (Pf : IsFarPicture F cs Qs K' C circ lo hi ch qf z p R)
  (G : IsFarGap T φT ι F σ (K' ∪ C) R η) (hι : Topology.IsEmbedding ι)
  {P : Type*} {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)

omit [Nonempty S] in
/-- Without turns no generator of the first family is at the place of one of the cores. -/
theorem places_ne_of_zero (hn : n = 0) (x : Gen F.lower (shiftedFamily F φ γ))
    (y : Gen F.lower F.core) : D.firstPlaces hX hη x ≠ corePlaces P y := by
  intro h
  have h' := congrFun h F.μ
  simp only [firstPlaces, update_self, corePlaces] at h'
  rcases hz : D.meridianCrossing hX hη x with w | w <;> rw [hz] at h' <;>
    simp only [crossingPlace, Sum.map_inl, Sum.map_inr, reduceCtorEq] at h'
  obtain ⟨i, hi⟩ := w.2.2.1
  have := D.turn_strand_mem hi (D.first_crossing_mem w.2.2.1 w.2.2.2).2
  omega

variable [NeZero m] (wt : Gen F.lower F.core × Fin q → ZMod m)
  (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) (Δ : MultiAnalyticData (D.quadruple p hp))
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  (hJ : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j))
  (hL : ∀ i j l, i < j → j < l → ∃ τ, IsTriangleFamily (range ∘ (D.quadruple p hp).curve i)
    (range ∘ (D.quadruple p hp).curve j) (range ∘ (D.quadruple p hp).curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) τ (L i j l))
  (hnn : ∀ x y u v
    (r : Weighted.Rectangle F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core Jr x y u v),
    ∀ w : S, w ∉ ⋃ i, ⋃ k, range (families F φ γ δ i k) →
      ∀ k, HasRectangleWinding w r.1.1 k → 0 ≤ k)
  {N : ℕ} (hN : 0 < N) {θ : Fin q → Gen (shiftedFamily F φ γ) (fractionalFamily F δ)}
  {θ' : Fin q → Gen (fractionalFamily F δ) F.core}
  (h : TwistedInputs N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
    (twistedPoints F p) (J 0 1) (J 0 2) (J 0 3) (J 1 2) (J 2 3) (L 0 1 2) (L 0 2 3) (L 1 2 3)
    (L 0 1 3) Jr θ θ')
  {A : ∀ i j, (D.quadruple p hp).Generator i j → ℚ}
  (hA : (D.quadruple p hp).IsLevelSystem z A)
  (hrel : ∀ r M, (D.quadruple p hp).IsDomainRelation r M →
    Finsupp.linearCombination ℤ (fun u => A u.1.1 u.1.2 u.2) r = ((∑ w ∈ z, M w : ℤ) : ℚ))
  (hθ : ∀ i, ∃ j, θ i = D.firstCorner j)
  (hθ' : ∀ k, (θ' k).1 = SymmetricProductSpace.mk fun i =>
    fractionalFamily F δ i (spiralCorner F.μ a₀ δ₀ q (n + q * m) k i))
  (hlevel : ∀ i i', A 1 2 (θ i) = A 1 2 (θ i'))
  (hlevel₁ : ∀ x, ∃ i, A 0 2 (D.generators hX hη wt (.inl x)) = A 0 1 x + A 1 2 (θ i))
  (hlevel₂ : ∀ y k l, A 0 2 (D.generators hX hη wt (.inr ((y, k), l))) =
    A 0 3 y - A 2 3 (θ' k))

include Pf G hN h hA

section First

include hL hlevel hlevel₁ hθ hι

/-- **The other leading entries of the first map fall.** -/
theorem lower_first (x x' : Gen F.lower (shiftedFamily F φ γ)) (hx : x' ≠ x)
    (hne : coefficientsAt (firstMap N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
      (twistedPoints F p) (L 0 1 2) θ) x (D.generators hX hη wt (.inl x')) 0 ≠ 0) :
    tieLevel (D.generators hX hη wt) n (A 0 2) (D.generators hX hη wt (.inl x')) <
      tieLevel (D.generators hX hη wt) n (A 0 2) (D.generators hX hη wt (.inl x)) := by
  obtain ⟨i, u, hu⟩ := h.exists_of_firstMap (by exact_mod_cast hN) hne
  obtain ⟨τ, hτ⟩ := hL 0 1 2 (by decide) (by decide)
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hd, hlev, he₁, he₂, he₃, hsum, -⟩ :=
    D.exists_countedDomain_first hp Δ (fun _ hw => D.far_notMem Pf G (Pf.subset hw)) hA hτ u hu
  obtain ⟨i₀, hi₀⟩ := hlevel₁ x
  rw [hlevel i i₀, ← hi₀] at hlev
  rcases (hd.sum_nonneg D Pf G).lt_or_eq with hw | hw
  · have : (0 : ℚ) < ((∑ w ∈ z, f w : ℤ) : ℚ) := by exact_mod_cast hw
    exact tieLevel_lt_of_level_lt (by linarith)
  obtain ⟨top, h1, h2, h3, hend, -, -⟩ := hd.exists_top D Pf G hw.symm
  obtain ⟨j, hj⟩ := hθ i
  have hplace := hd.places_eq D Pf G hw.symm hι hX
    (union_subset (subset_upper F φ γ δ (i := 1) (by decide))
      (subset_upper F φ γ δ (i := 2) (by decide))) he₁
    (mk_torusParam x.2.2) (mk_torusParam (D.generators hX hη wt (.inl x')).2.2)
    (D.isAtPlace_first hX hη x) (D.isAtPlace_inl hX hη wt x')
  refine absurd (D.eq_of_tie_first hX hη wt hd.const h1 h2 h3 hend hι j hplace.symm
    (by rw [← hj]; exact he₃.start) he₃.finish he₂.start (by rw [← hj]; exact he₂.finish)
    (fun y hy => ?_) (fun y hy => ?_) hsum) hx
  · rw [← shiftedFamily_self (F := F) φ γ] at hy ⊢
    exact he₃.jump F.μ y fun hm => hy (Or.inl hm)
  · rw [← fractionalFamily_self (F := F) δ] at hy ⊢
    exact he₂.jump F.μ y fun hm => hy (Or.inl hm)

/-- **The first map leads downwards into the second sort.** -/
theorem first_le (x : Gen F.lower (shiftedFamily F φ γ))
    (r : (Gen F.lower F.core × Fin q) × ZMod m)
    (hne : coefficientsAt (firstMap N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
      (twistedPoints F p) (L 0 1 2) θ) x (D.generators hX hη wt (.inr r)) 0 ≠ 0) :
    tieLevel (D.generators hX hη wt) n (A 0 2) (D.generators hX hη wt (.inr r)) ≤
      tieLevel (D.generators hX hη wt) n (A 0 2) (D.generators hX hη wt (.inl x)) := by
  obtain ⟨⟨y, k⟩, l⟩ := r
  obtain ⟨i, u, hu⟩ := h.exists_of_firstMap (by exact_mod_cast hN) hne
  obtain ⟨τ, hτ⟩ := hL 0 1 2 (by decide) (by decide)
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hd, hlev, he₁, he₂, he₃, -⟩ :=
    D.exists_countedDomain_first hp Δ (fun _ hw => D.far_notMem Pf G (Pf.subset hw)) hA hτ u hu
  obtain ⟨i₀, hi₀⟩ := hlevel₁ x
  rw [hlevel i i₀, ← hi₀] at hlev
  rcases (hd.sum_nonneg D Pf G).lt_or_eq with hw | hw
  · have : (0 : ℚ) < ((∑ w ∈ z, f w : ℤ) : ℚ) := by exact_mod_cast hw
    exact (tieLevel_lt_of_level_lt (by linarith)).le
  rw [← hw, Int.cast_zero, sub_eq_zero] at hlev
  rcases lt_trichotomy n 0 with hn | hn | hn
  rotate_left 2
  · exact ((tieLevel_kinds hlev.symm).1 hn).le
  all_goals
    have hplace := hd.places_eq D Pf G hw.symm hι hX
      (union_subset (subset_upper F φ γ δ (i := 1) (by decide))
        (subset_upper F φ γ δ (i := 2) (by decide))) he₁
      (mk_torusParam x.2.2) (mk_torusParam ((D.generators hX hη wt) (.inr ((y, k), l))).2.2)
      (D.isAtPlace_first hX hη x) (D.isAtPlace_inr hX hη wt y k l)
  · obtain ⟨top, h1, h2, h3, hend, htop, hpos⟩ := hd.exists_top D Pf G hw.symm
    obtain ⟨j, hj⟩ := hθ i
    refine absurd hpos (not_le.2 (D.neg_of_tie_first hX hη wt hd.const h1 h2 h3 hend htop hn j k l
      hplace (by rw [← hj]; exact he₃.start) he₃.finish he₂.start
      (by rw [← hj]; exact he₂.finish) (fun v hv => ?_) fun v hv => ?_))
    · rw [← shiftedFamily_self (F := F) φ γ] at hv ⊢
      exact he₃.jump F.μ v fun hm => hv (Or.inl hm)
    · rw [← fractionalFamily_self (F := F) δ] at hv ⊢
      exact he₂.jump F.μ v fun hm => hv (Or.inl hm)
  · exact absurd hplace (D.places_ne_of_zero hX hη hn x y)

end First

section Second

include hL hlevel₂ hθ' hι

/-- **The other leading entries of the second map fall.** -/
theorem lower_second (r r' : (Gen F.lower F.core × Fin q) × ZMod m) (hr : r' ≠ r)
    (hne : coefficientsInto (secondMap N m F.lower (fractionalFamily F δ) F.core
      (twistedPoints F p) (L 0 2 3) θ') wt (D.generators hX hη wt (.inr r)) r' 0 ≠ 0) :
    tieLevel (D.generators hX hη wt) n (A 0 2) (D.generators hX hη wt (.inr r')) <
      tieLevel (D.generators hX hη wt) n (A 0 2) (D.generators hX hη wt (.inr r)) := by
  obtain ⟨⟨y, k⟩, l⟩ := r
  obtain ⟨⟨y', k'⟩, l'⟩ := r'
  obtain ⟨u, hu, hlab⟩ := h.exists_of_secondMap (by exact_mod_cast hN) hne
  obtain ⟨τ, hτ⟩ := hL 0 2 3 (by decide) (by decide)
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hd, hlev, hf, he₁, he₂, he₃, hjγ, hsum⟩ :=
    D.exists_countedDomain_second hp Δ (fun _ hw => D.far_notMem Pf G (Pf.subset hw)) hA hτ u hu
        hlab
  have h' := hlevel₂ y' k' l'
  rcases (hd.sum_nonneg D Pf G).lt_or_eq with hw | hw
  · have : (0 : ℚ) < ((∑ w ∈ z, f w : ℤ) : ℚ) := by exact_mod_cast hw
    exact tieLevel_lt_of_level_lt (by linarith)
  obtain ⟨top, h1, h2, h3, hend, -, -⟩ := hd.exists_top D Pf G hw.symm
  have hplace := hd.places_eq D Pf G hw.symm hι hX
    (union_subset (subset_upper F φ γ δ (i := 2) (by decide))
      (subset_upper F φ γ δ (i := 3) (by decide))) he₁
    (mk_torusParam ((D.generators hX hη wt) (.inr ((y, k), l))).2.2) (mk_torusParam y'.2.2)
    (D.isAtPlace_inr hX hη wt y k l) (πB := corePlaces P y') fun j => isAtPlace_core j _
  have hjδ : ∀ v, δ (Circle.exp v) ∉ circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
      circleSet F.core → HasJump f δ v (crossCount v (sb F.μ) (eb F.μ)) := fun v hv => by
    rw [← fractionalFamily_self (F := F) δ] at hv ⊢
    exact he₃.jump F.μ v fun hm => hv (hm.imp_left Or.inl)
  obtain ⟨rfl, rfl, hval⟩ := D.eq_of_tie_second hX hη wt hd.const h1 h2 h3 hend hι k k' l (hθ' k')
    hplace.symm he₃.start he₃.finish he₂.start he₂.finish hjγ hjδ
    (fun v hv => he₂.jump F.μ v fun hm => hv (hm.imp_left Or.inl)) hsum
  rw [hval, sub_left_inj] at hf
  exact absurd (by rw [hf]) hr

end Second

section Middle

include hJ

/-- **Discs from the second sort to the first fall.** -/
theorem lower_middle (hι : Topology.IsEmbedding ι) (r : (Gen F.lower F.core × Fin q) × ZMod m)
    (x : Gen F.lower (shiftedFamily F φ γ))
    (hne : coefficientsAt (middleDifferential N m F.lower (fractionalFamily F δ)
      (twistedPoints F p) (J 0 2)) (D.generators hX hη wt (.inr r)) ((D.generators hX hη wt)
          (.inl x)) 0 ≠ 0) :
    tieLevel (D.generators hX hη wt) n (A 0 2) (D.generators hX hη wt (.inl x)) <
      tieLevel (D.generators hX hη wt) n (A 0 2) (D.generators hX hη wt (.inr r)) := by
  obtain ⟨⟨y, k⟩, l⟩ := r
  obtain ⟨u, hu⟩ := h.exists_of_middleDifferential (by exact_mod_cast hN) hne
  obtain ⟨f, sa, ea, sb, eb, hd, hlev, he₁, he₂, hjγ, hsum⟩ :=
    D.exists_countedDomain_middle hp Δ (fun _ hw => D.far_notMem Pf G (Pf.subset hw)) hA
      (hJ 0 2 (by decide)) u hu
  rcases (hd.sum_nonneg D Pf G).lt_or_eq with hw | hw
  · have : (0 : ℚ) < ((∑ w ∈ z, f w : ℤ) : ℚ) := by exact_mod_cast hw
    exact tieLevel_lt_of_level_lt (by linarith)
  rw [← hw, Int.cast_zero, sub_eq_zero] at hlev
  rcases le_or_gt n 0 with hn | hn
  · exact (tieLevel_kinds hlev).2 hn
  obtain ⟨top, h1, h2, h3, hend, -, -⟩ := hd.exists_top D Pf G hw.symm
  have hplace := hd.places_eq D Pf G hw.symm hι hX (subset_upper F φ γ δ (i := 2) (by decide)) he₁
    (mk_torusParam ((D.generators hX hη wt) (.inr ((y, k), l))).2.2) (mk_torusParam
        (D.generators hX hη wt (.inl x)).2.2)
    (D.isAtPlace_inr hX hη wt y k l) (D.isAtPlace_inl hX hη wt x)
  refine (D.false_of_tie_middle hX hη wt hd.const h1 h2 h3 hend hι hn k l hplace.symm
    he₂.start he₂.finish hjγ (fun v hv => ?_) hsum).elim
  rw [← fractionalFamily_self (F := F) δ] at hv ⊢
  exact he₂.jump F.μ v fun hm => hv (Or.inl (Or.inl hm))

/-- **Discs within the second sort do not rise.** -/
theorem middle_le (r r' : (Gen F.lower F.core × Fin q) × ZMod m)
    (hne : coefficientsAt (middleDifferential N m F.lower (fractionalFamily F δ)
      (twistedPoints F p) (J 0 2)) (D.generators hX hη wt (.inr r)) ((D.generators hX hη wt)
          (.inr r')) 0 ≠ 0) :
    tieLevel (D.generators hX hη wt) n (A 0 2) (D.generators hX hη wt (.inr r')) ≤
      tieLevel (D.generators hX hη wt) n (A 0 2) (D.generators hX hη wt (.inr r)) := by
  obtain ⟨u, hu⟩ := h.exists_of_middleDifferential (by exact_mod_cast hN) hne
  obtain ⟨f, sa, ea, sb, eb, hd, hlev, -⟩ :=
    D.exists_countedDomain_middle hp Δ (fun _ hw => D.far_notMem Pf G (Pf.subset hw)) hA
      (hJ 0 2 (by decide)) u hu
  have : (0 : ℚ) ≤ ((∑ w ∈ z, f w : ℤ) : ℚ) := by exact_mod_cast hd.sum_nonneg D Pf G
  rcases (show A 0 2 (D.generators hX hη wt (.inr r')) ≤ A 0 2 (D.generators hX hη wt (.inr
      r)) by linarith).lt_or_eq with hlt | he
  · exact (tieLevel_lt_of_level_lt hlt).le
  · simp [tieLevel, he]

end Middle

section Null

include hnn hrel hlevel hlevel₁ hlevel₂ hθ hθ' hι

omit hA in
/-- **The homotopy leads downwards.** -/
theorem null_le (x : Gen F.lower (shiftedFamily F φ γ))
    (r : (Gen F.lower F.core × Fin q) × ZMod m)
    (hne : coefficientsInto (nullHomotopy N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
      F.core (twistedPoints F p) Jr θ θ') wt x r 0 ≠ 0) :
    tieLevel (D.generators hX hη wt) n (A 0 2) (D.generators hX hη wt (.inr r)) ≤
      tieLevel (D.generators hX hη wt) n (A 0 2) (D.generators hX hη wt (.inl x)) := by
  obtain ⟨⟨y, k⟩, l⟩ := r
  obtain ⟨i, u, hu, -⟩ := h.exists_of_nullHomotopy (by exact_mod_cast hN) hne
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hd, hlev, he₁, he₂, he₃⟩ :=
    D.exists_countedDomain_null hp (fun _ hw => D.far_notMem Pf G (Pf.subset hw)) hrel hnn u hu
  obtain ⟨i₀, hi₀⟩ := hlevel₁ x
  rw [hlevel i i₀, ← hi₀] at hlev
  have h' := hlevel₂ y k l
  rcases (hd.sum_nonneg D Pf G).lt_or_eq with hw | hw
  · have : (0 : ℚ) < ((∑ w ∈ z, f w : ℤ) : ℚ) := by exact_mod_cast hw
    exact (tieLevel_lt_of_level_lt (by linarith)).le
  have hlev' : A 0 2 ((D.generators hX hη wt) (.inr ((y, k), l))) = A 0 2 ((D.generators hX hη
      wt) (.inl x)) := by
    rw [← hw, Int.cast_zero] at hlev
    linarith
  rcases lt_trichotomy n 0 with hn | hn | hn
  rotate_left 2
  · exact ((tieLevel_kinds hlev').1 hn).le
  all_goals
    have hplace := hd.places_eq D Pf G hw.symm hι hX
      (union_subset (union_subset (subset_upper F φ γ δ (i := 1) (by decide))
        (subset_upper F φ γ δ (i := 2) (by decide))) (subset_upper F φ γ δ (i := 3) (by decide)))
      he₁ (mk_torusParam x.2.2) (mk_torusParam y.2.2)
      (D.isAtPlace_first hX hη x) (πB := corePlaces P y) fun j => isAtPlace_core j _
  · obtain ⟨top, h1, h2, h3, hend, htop, hpos⟩ := hd.exists_top D Pf G hw.symm
    obtain ⟨j, hj⟩ := hθ i
    refine absurd hpos (not_le.2 (D.neg_of_tie_null hX hη hd.const h1 h2 h3 hend htop hn j k
      hplace (hθ' k) (by rw [← hj]; exact he₃.start) he₃.finish he₂.start
      (by rw [← hj]; exact he₂.finish) (fun v hv => ?_) fun v hv => ?_))
    · rw [← shiftedFamily_self (F := F) φ γ] at hv ⊢
      exact he₃.jump F.μ v hv
    · rw [← fractionalFamily_self (F := F) δ] at hv ⊢
      exact he₂.jump F.μ v hv
  · exact absurd hplace (D.places_ne_of_zero hX hη hn x y)

end Null

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
