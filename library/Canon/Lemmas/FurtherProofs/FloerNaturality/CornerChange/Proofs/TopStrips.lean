/-
Continuation maps take top generators to top generators.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.TorsionBlock
import Canon.Lemmas.FurtherTheory.Naturality.Proofs.StepChainMap
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerChange.Proofs.CornerSquares

/-!
# Continuation maps and the highest class

The map of a joining of two paths is a bijective chain map on the levels `i ≤ 0` and keeps the
degree.  So it takes a cycle with the highest class to such a cycle, and to one that is homologous
to any other one.

## Main results

* `FurtherProofs.FloerNaturality.IsTopCycle.map_of_bijective`: bijective chain maps.
* `FurtherProofs.FloerNaturality.IsTopCycle.sub_mem_range`: two cycles with the highest class.
-/

open Set HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
open FurtherTheory.FloerNaturality FloerAnalysis.GradedTower
open FloerAnalysis.Degeneration
open FloerAnalysis.FlavourLevels (IsSummable levelMap_single_apply restrictCoeff toBlock ofBlock
  toBlock_ofBlock)
open FurtherTheory.FloerNaturality.Associativity (discs)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

section Algebra

variable {R G G' : Type*} [CommRing R] [Finite G'] {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R}
  {F : G → G' → ℤ → R} {M : G → ℤ} {M' : G' → ℤ} {L : Set ℤ} {e e' : ℤ} {θ : G × L →₀ R}
  (hs : IsSummable F L) (hdeg : ∀ x y n, F x y n ≠ 0 → M' y = M x + 2 * n)

include hs hdeg

open Classical in
/-- A map that keeps the degree commutes with taking the part of a degree. -/
theorem levelMap_filter (v : G × L →₀ R) (k : ℤ) :
    levelMap F L (v.filter fun p => levelDegree M p = k) =
      (levelMap F L v).filter fun p => levelDegree M' p = k := by
  induction v using Finsupp.induction_linear with
  | zero => rw [Finsupp.filter_zero, map_zero, Finsupp.filter_zero]
  | add v w hv hw => rw [Finsupp.filter_add, map_add, map_add, Finsupp.filter_add, hv, hw]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, j⟩ => ?_
    have key : F x y ((i : ℤ) - j) ≠ 0 → levelDegree M' (y, j) = levelDegree M (x, i) :=
      fun hne => by
        have := hdeg x y _ hne
        simp only [levelDegree]
        omega
    rw [Finsupp.filter_apply, levelMap_single_apply hs]
    by_cases h1 : levelDegree M (x, i) = k
    · rw [Finsupp.filter_single_of_pos (fun p => levelDegree M p = k) h1, levelMap_single_apply hs]
      split_ifs with h2
      · rfl
      · exact mul_eq_zero_of_right _ (by_contra fun hne => h2 ((key hne).trans h1))
    · rw [Finsupp.filter_single_of_neg (fun p => levelDegree M p = k) h1, map_zero,
        Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with h2
      · exact (mul_eq_zero_of_right _ (by_contra fun hne => h1 ((key hne).symm.trans h2))).symm
      · rfl

/-- **Bijective chain maps that keep the degree** keep the highest class. -/
theorem IsTopCycle.map_of_bijective (hbij : Function.Bijective (levelMap F L))
    (hcomm : levelMap F L ∘ₗ levelDifferential c L = levelDifferential c' L ∘ₗ levelMap F L)
    (h : IsTopCycle c M L e θ) : IsTopCycle c' M' L e (levelMap F L θ) := by
  classical
  have hc := fun v => LinearMap.congr_fun hcomm v
  have hmap : ∀ {k v}, v ∈ degreeChains R L M k → levelMap F L v ∈ degreeChains R L M' k :=
    fun {k v} hv => by
      rw [← filter_eq_self hv, levelMap_filter hs hdeg]
      exact filter_mem_supported _ _
  have hlift : ∀ {k} {w : G' × L →₀ R}, w ∈ degreeChains R L M' k → levelDifferential c' L w = 0 →
      ∃ v ∈ degreeChains R L M k, levelDifferential c L v = 0 ∧ levelMap F L v = w := by
    intro k w hw hw0
    obtain ⟨v, rfl⟩ := hbij.2 w
    refine ⟨v, ?_, hbij.1 ?_, rfl⟩
    · have : v.filter (fun p => levelDegree M p = k) = v := hbij.1 (by
        rw [levelMap_filter hs hdeg, filter_eq_self hw])
      rw [← this]
      exact filter_mem_supported _ _
    · rw [map_zero]
      exact (hc v).trans hw0
  refine ⟨hmap h.mem_degreeChains, ?_, fun ⟨w, hw⟩ => h.notMem_range ?_, fun w hw hw0 => ?_,
    fun k hk w hw hw0 => ?_⟩
  · refine (hc θ).symm.trans ?_
    rw [LinearMap.comp_apply, h.differential_eq_zero, map_zero]
  · obtain ⟨v, rfl⟩ := hbij.2 w
    exact ⟨v, hbij.1 ((hc v).trans hw)⟩
  · obtain ⟨v, hv, hv0, rfl⟩ := hlift hw hw0
    obtain ⟨r, u, hu⟩ := h.exists_sub_mem_range v hv hv0
    exact ⟨r, levelMap F L u, by rw [← map_smul, ← map_sub, ← hu]; exact (hc u).symm⟩
  · obtain ⟨v, hv, hv0, rfl⟩ := hlift hw hw0
    obtain ⟨u, hu⟩ := h.mem_range_of_lt k hk v hv hv0
    exact ⟨levelMap F L u, by rw [← hu]; exact (hc u).symm⟩

end Algebra

/-- **Two cycles with the highest class** are homologous. -/
theorem IsTopCycle.sub_mem_range {G : Type*} {c : G → G → ℤ → ZMod 2} {M : G → ℤ} {L : Set ℤ}
    {e e' : ℤ} {θ θ' : G × L →₀ ZMod 2} (h : IsTopCycle c M L e θ) (h' : IsTopCycle c M L e' θ') :
    θ - θ' ∈ LinearMap.range (levelDifferential c L) := by
  rcases lt_trichotomy e e' with hlt | rfl | hlt
  · exact absurd (h.mem_range_of_lt _ hlt _ h'.mem_degreeChains h'.differential_eq_zero)
      h'.notMem_range
  · obtain ⟨r, hr⟩ := h'.exists_sub_mem_range θ h.mem_degreeChains h.differential_eq_zero
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
    · rw [zero_smul, sub_zero] at hr
      exact absurd hr h.notMem_range
    · rwa [one_smul] at hr
  · exact absurd (h'.mem_range_of_lt _ hlt _ h.mem_degreeChains h.differential_eq_zero)
      h.notMem_range

/-- The highest class for a grading that differs by a constant. -/
theorem IsTopCycle.shift {R G : Type*} [CommRing R] {c : G → G → ℤ → R} {M M' : G → ℤ} {L : Set ℤ}
    {e a : ℤ} {θ : G × L →₀ R} (h : IsTopCycle c M L e θ) (hM : ∀ x, M' x = M x + a) :
    IsTopCycle c M' L (e + a) θ := by
  have key : ∀ k, degreeChains R L M' (k + a) = degreeChains R L M k := fun k =>
    congrArg (Finsupp.supported R R) (Set.ext fun p => by
      simp only [levelDegree, hM, mem_ofPred_eq]
      omega)
  exact ⟨key e ▸ h.mem_degreeChains, h.differential_eq_zero, h.notMem_range,
    fun v hv hv0 => h.exists_sub_mem_range v (key e ▸ hv) hv0, fun k hk v hv hv0 =>
      h.mem_range_of_lt (k - a) (by omega) v (by rwa [← key, sub_add_cancel]) hv0⟩

section Joining

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {P P' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  (hk : D.k = 1) (m : Fin D.k) (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsDiscSetting D .minus S)
  (H : IsLowRegularJoining A p S K P P' T)

include hk hp hp' h H

/-- **The map of a joining** is a bijective chain map on each interval of levels. -/
theorem bijective_levelMap_of_joining (L : Set ℤ) [L.OrdConnected] :
    Function.Bijective (levelMap (stripCount D m (fun s t => K t s) S) L) ∧
      levelMap (stripCount D m (fun s t => K t s) S) L ∘ₗ
          levelDifferential (FlavourLevels.setCount D m P S) L =
        levelDifferential (FlavourLevels.setCount D m P' S) L ∘ₗ
          levelMap (stripCount D m (fun s t => K t s) S) L := by
  have := D.finite_generator
  have : Finite S := Subtype.finite
  have hstrong := h.strong (by simp [Flavour.minus])
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hS' : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S :=
    fun x hx y h' => (h.closed x y h').1 hx
  have hF0 : stripCount D m (fun s t => K t s) S =
      fun a b => DiscLevels.pointCount (familyPoints K) (D.w m) a.1 b.1 :=
    funext₃ fun a b n => continuationCount_eq_pointCount m K a.1 b.1 n
  have hs := H.hasFiniteSupport_pointCount hk m hp hp' h.closed hstrong
  have hsP := H.bot.hasFiniteSupport_setCount hp hp' H.isPath_bot hk hS' hw hstrong m
  have hsP' := H.top.hasFiniteSupport_setCount hp hp' H.isPath_top hk hS' hw hstrong m
  obtain ⟨wt, hwt⟩ := H.exists_weight_lt hk m ⊤ hstrong.eq_zero
  rw [hF0]
  refine ⟨FlavourLevels.bijective_levelMap_of_isTriangular (e := Equiv.refl _) (E := wt)
    ⟨fun x => (H.pointCount_self_zero hk m h.antichain x.2).symm ▸ isUnit_one,
      fun x y n hne => hwt x y n (AddSubmonoid.mem_top n) hne⟩ (hs.isSummable _), ?_⟩
  exact (FlavourLevels.levelMap_comp hsP.neg hs.neg (hsP.isSummable _) (hs.isSummable _)
    ((hsP.convolve hs).isSummable _)).trans ((congrArg (levelMap · L)
      (H.convolve_comm hk m hp hp' h.closed h.antichain).symm).trans
        (FlavourLevels.levelMap_comp hs.neg hsP'.neg (hs.isSummable _) (hsP'.isSummable _)
          ((hs.convolve hsP').isSummable _)).symm)

end Joining

section Torsion

variable {N : ℕ} {D : MultiDiagram N} {a b : Fin N} {m : Fin D.k} {Q Q' : D.PathOn}
  {θ θ' : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2}

/-- The torsion generators of a pair are closed under classes of discs. -/
theorem isClassClosed_torsionGenerators (m : Fin D.k) (hab : a ≠ b) :
    FlavourLevels.IsClassClosed (D.pair a b hab) (torsionGenerators D m a b) :=
  FurtherTheory.TriangleEdges.isClassClosed_torsion (D.pair a b hab) m

/-- The part of a top generator on the torsion generators. -/
abbrev torsionPart (m : Fin D.k) (θ : D.Generator a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2) :
    torsionGenerators D m a b × ↥(Iic (0 : ℤ)) →₀ ZMod 2 :=
  toBlock (torsionGenerators D m a b) (Iic 0) θ

/-- A top generator gives the highest class of the complex of torsion generators. -/
theorem exists_isTopCycle_torsionPart (hab : a ≠ b)
    (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) Q θ) :
    ofBlock _ _ (torsionPart m θ) = θ ∧ ∃ (M : D.Generator a b → ℤ) (e : ℤ),
      IsTorsionDegree (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) M ∧
      IsTopCycle (restrictCoeff (discs m Q) (torsionGenerators D m a b) (torsionGenerators D m a b))
        (fun x => M x.1) (Iic 0) e (torsionPart m θ) := by
  obtain ⟨-, M, e, u, hM, hu, rfl⟩ := (isTopGenerator_iff (respectsBlock_discs hab
    (isClassClosed_torsionGenerators m hab) m Q)).1 hθ
  have e' : torsionPart m (ofBlock _ _ u) = u := toBlock_ofBlock _ u
  rw [e']
  exact ⟨rfl, M, e, hM, hu⟩

/-- Two lifts of the relative degree of the torsion generators differ by a constant, if these are in
one structure. -/
theorem exists_eq_add_of_isTorsionDegree
    (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) Q θ)
    {M M' : D.Generator a b → ℤ}
    (hM : IsTorsionDegree (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) M)
    (hM' : IsTorsionDegree (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) M') :
    ∃ k, ∀ x : torsionGenerators D m a b, M' x.1 = M x.1 + k := by
  by_cases h : Nonempty (torsionGenerators D m a b)
  · obtain ⟨x₀⟩ := h
    refine ⟨M' x₀.1 - M x₀.1, fun x => ?_⟩
    obtain ⟨φ, μ, n, hμ, hn⟩ := hθ.1 x.1 x₀.1 x.2 x₀.2
    linarith [hM x.1 x₀.1 x.2 x₀.2 φ μ n hμ hn, hM' x.1 x₀.1 x.2 x₀.2 φ μ n hμ hn]
  · exact ⟨0, fun x => (h ⟨x⟩).elim⟩

variable {Δ : MultiAnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {hab : a ≠ b} (hk : D.k = 1)
  (hp : 2 < p) (hp' : p ≠ ⊤)
  (h : IsDiscSetting (D.pair a b hab) .minus (torsionGenerators D m a b)) {B : ℝ → D.PathOn} {T : ℝ}
  (hB : IsLowRegularJoining (Δ.pairData a b hab) p (torsionGenerators D m a b) B Q Q' T)

include hk hp hp' h hB

/-- **The map of a joining takes top generators to top generators.** -/
theorem levelMap_strips_sub_mem_range
    (hθ : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) Q θ)
    (hθ' : IsTopGenerator (range ∘ D.curve a) (range ∘ D.curve b) (D.w m) Q' θ') :
    levelMap (restrictCoeff (strips m B) (torsionGenerators D m a b) (torsionGenerators D m a b))
        (Iic 0) (torsionPart m θ) - torsionPart m θ' ∈
      LinearMap.range (levelDifferential (restrictCoeff (discs m Q') (torsionGenerators D m a b)
        (torsionGenerators D m a b)) (Iic 0)) := by
  have := (D.pair a b hab).finite_generator
  obtain ⟨-, M, e, hM, hu⟩ := exists_isTopCycle_torsionPart hab hθ
  obtain ⟨-, M', e', hM', hu'⟩ := exists_isTopCycle_torsionPart hab hθ'
  obtain ⟨k, hk'⟩ := exists_eq_add_of_isTorsionDegree hθ hM hM'
  obtain ⟨hbij, hcomm⟩ := bijective_levelMap_of_joining (D := D.pair a b hab) hk m hp hp' h hB
    (Iic (0 : ℤ))
  have hF : FurtherTheory.FloerNaturality.Associativity.HasFlavour .minus
      (restrictCoeff (strips m B) (torsionGenerators D m a b) (torsionGenerators D m a b)) :=
    h.hasFlavour_strips hp hp' hk hB
  refine IsTopCycle.sub_mem_range (IsTopCycle.shift (IsTopCycle.map_of_bijective
    (FlavourLevels.isSummable_of_finite (hF.finite (by simp [Flavour.minus])) _)
    (fun x y n hne => ?_) hbij hcomm hu) hk') hu'
  obtain ⟨u, φ, hμ, hn, -⟩ := nonempty_of_ncard_ne_zero fun h0 => hne (by
    show ((ncard _ : ℕ) : ZMod 2) = 0
    rw [h0, Nat.cast_zero])
  have := hM x.1 y.1 x.2 y.2 φ 0 n ((hμ 0).2 rfl) ((hn n).2 rfl)
  omega

end Torsion

end FurtherProofs.FloerNaturality
