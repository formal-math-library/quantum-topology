/-
Lemmas only: plus cycles whose image under a change of the upper circles is homogeneous.
-/
import Canon.Lemmas.FloerTheory.LevelMap.Restriction
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FurtherProofs.ContactClass.NonzeroProducts.Proofs.TopProducts
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Homogeneous

/-!
# Cycles with a homogeneous image

A cycle of the hat complex of a pair of families of circles, of generators of one degree, may go to
a generator of the plus group.  We ask whether the triangle map with a top generator in the corner
takes such a cycle to a chain that is homologous to one with degrees that agree modulo an integer.
For three families of an admissible multi-diagram this does not depend on the data, the regular
paths and the triangle map.

## Main definitions

* `FurtherProofs.OpenBook.IsHomogeneousChain`: the degrees agree modulo an integer.
* `FurtherProofs.OpenBook.IsPlusCycle`: the cycles.
* `FurtherProofs.OpenBook.HasHomogeneousImage`: the property of a triangle map.

## Main results

* `FurtherProofs.OpenBook.HasHomogeneousImage.of_isUpperMap`: the triangle maps of all data.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FurtherProofs.ContactClass
open FurtherTheory.FloerNaturality.Associativity (discs)
open FloerAnalysis.FlavourLevels (IsClassClosed restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.OpenBook

/-- The degrees of any two generators of the chain differ by a multiple of `n`. -/
def IsHomogeneousChain (E : PointedDiagram) (n : ℕ) {S : Set E.Generator}
    (v : S × Flavour.hat.levels →₀ ZMod 2) : Prop :=
  ∀ p ∈ v.support, ∀ q ∈ v.support, ∃ k : ℤ, E.HasDegreeDifference p.1.1 q.1.1 (n * k)

/-- A map of hat chains whose coefficients keep the differences of degrees keeps homogeneous
chains. -/
theorem IsHomogeneousChain.levelMap {E E' : PointedDiagram} {n : ℕ} {S : Set E.Generator}
    {S' : Set E'.Generator} {c : S → S' → ℤ → ZMod 2} (hc : ∀ x y x' y', c x y 0 ≠ 0 →
      c x' y' 0 ≠ 0 → ∀ d, E.HasDegreeDifference x.1 x'.1 d → E'.HasDegreeDifference y.1 y'.1 d)
    {v : S × Flavour.hat.levels →₀ ZMod 2} (hv : IsHomogeneousChain E n v) :
    IsHomogeneousChain E' n (levelMap c Flavour.hat.levels v) := by
  intro q hq q' hq'
  obtain ⟨p, hp, h⟩ := exists_of_mem_support_levelMap hq
  obtain ⟨p', hp', h'⟩ := exists_of_mem_support_levelMap hq'
  have h0 : ∀ (a b : Flavour.hat.levels), (a : ℤ) - b = 0 := fun a b => by
    rw [show (a : ℤ) = 0 from a.2, show (b : ℤ) = 0 from b.2, sub_zero]
  rw [h0] at h h'
  exact (hv p hp p' hp').imp fun k hk => hc _ _ _ _ h h' _ hk

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N}

/-- A class of discs and the degree of its ends. -/
theorem hasDegreeDifference_of_discClass (hk : D.k = 1) (m : Fin D.k) (hij : i ≠ j)
    {x y : D.Generator i j} {φ : D.DiscClass x y} {μ n : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ μ)
    (hn : IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) φ n) :
    (D.pair i j hij).HasDegreeDifference x y (μ - 2 * n) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Unique (Fin D.k) := ⟨⟨m⟩, fun _ => Subsingleton.elim _ _⟩
  refine ⟨φ, μ, fun _ => n, hμ, fun m' => Subsingleton.elim m m' ▸ hn, ?_⟩
  simp [maslovDifference]

/-- Strips of index zero and multiplicity zero keep the degree. -/
theorem hasDegreeDifference_of_strips (hk : D.k = 1) (hij : i ≠ j) {A : ℝ → D.PathOn}
    {x y : D.Generator i j} (h : strips m A x y 0 ≠ 0) :
    (D.pair i j hij).HasDegreeDifference x y 0 := by
  obtain ⟨u, φ, hμ, hn, -⟩ := nonempty_of_ncard_ne_zero fun h0 => h (by
    show ((ncard _ : ℕ) : ZMod 2) = 0
    rw [h0, Nat.cast_zero])
  simpa using hasDegreeDifference_of_discClass hk m hij ((hμ 0).2 rfl) ((hn 0).2 rfl)

/-- Continuation maps keep homogeneous chains. -/
theorem IsHomogeneousChain.joiningMap (hk : D.k = 1) (hij : i ≠ j) {n : ℕ}
    {S : Set (D.Generator i j)} (A : ℝ → D.PathOn) {v : S × Flavour.hat.levels →₀ ZMod 2}
    (hv : IsHomogeneousChain (D.pair i j hij) n v) :
    IsHomogeneousChain (D.pair i j hij) n (joiningMap m .hat S A v) :=
  hv.levelMap fun x y x' y' h h' d hd => by
    have h₁ := (hasDegreeDifference_of_strips hk hij h).symm
    have h₂ := hasDegreeDifference_of_strips hk hij h'
    simpa using (h₁.trans hd).trans h₂

/-- The inclusion of the hat chains in the chains on the levels `i ≥ 0`. -/
abbrev plusChain (S : Set (D.Generator i j)) :
    (S × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2] (S × Flavour.plus.levels →₀ ZMod 2) :=
  FloerTheory.LevelMap.levelShift (ZMod 2) S 0 Flavour.hat.levels Flavour.plus.levels

/-- The hat chain `x` for the path `P` is a cycle of generators of one degree, and every cycle of
the plus complex is a boundary or homologous to `x`. -/
structure IsPlusCycle (hij : i ≠ j) (m : Fin D.k) (S : Set (D.Generator i j)) (P : D.PathOn)
    (x : S × Flavour.hat.levels →₀ ZMod 2) : Prop where
  /-- It is a cycle. -/
  cycle : pathDifferential m .hat S P x = 0
  /-- Its generators have one degree. -/
  homogeneous : IsHomogeneousChain (D.pair i j hij) 0 x
  /-- The cycles of the plus complex. -/
  generates : ∀ u, pathDifferential m .plus S P u = 0 →
    u ∈ LinearMap.range (pathDifferential m .plus S P) ∨
      u - plusChain S x ∈ LinearMap.range (pathDifferential m .plus S P)

variable {n : ℕ} {hij : i ≠ j} {hil : i ≠ l} {S : Set (D.Generator i j)} {P P' R R' : D.PathOn}

/-- Some such cycle goes to a chain that is homologous to one with degrees that agree modulo `n`. -/
def HasHomogeneousImage (hij : i ≠ j) (hil : i ≠ l) (m : Fin D.k) (n : ℕ)
    {S : Set (D.Generator i j)} (P R : D.PathOn) (φ : (S × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(univ : Set (D.Generator i l)) × Flavour.hat.levels →₀ ZMod 2)) : Prop :=
  ∃ x h, IsPlusCycle hij m S P x ∧ IsHomogeneousChain (D.pair i l hil) n h ∧
    φ x - h ∈ LinearMap.range (pathDifferential m .hat (univ : Set (D.Generator i l)) R)

/-- Homotopic maps have this property together. -/
theorem HasHomogeneousImage.of_areHomotopicAt
    {φ φ' : (S × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(univ : Set (D.Generator i l)) × Flavour.hat.levels →₀ ZMod 2)}
    (h : HasHomogeneousImage hij hil m n P R φ) (H : AreHomotopicAt m P R φ φ') :
    HasHomogeneousImage hij hil m n P R φ' := by
  obtain ⟨x, v, hx, hv, hr⟩ := h
  refine ⟨x, v, hx, hv, ?_⟩
  have := sub_mem_range_of_areHomotopicAt H.symm hx.cycle
  have := add_mem this hr
  rwa [sub_add_sub_cancel] at this

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ Δ' : MultiAnalyticData D}

/-- Continuation maps commute with the inclusion in the plus complex. -/
theorem plusChain_joiningMap (hk : D.k = 1) (H : IsDiscSetting (D.pair i j hij) .plus S)
    {A : ℝ → D.PathOn} {T : ℝ} (hA : IsLowRegularJoining (Δ.pairData i j hij) 3 S A P P' T)
    (x : S × Flavour.hat.levels →₀ ZMod 2) :
    plusChain S (joiningMap m .hat S A x) = joiningMap m .plus S A (plusChain S x) := by
  have := (D.pair i j hij).finite_generator
  have hneg := (H.hasFlavour_strips (m := m) (by norm_num) ENNReal.ofNat_ne_top hk hA).neg
  have hs := FlavourLevels.isSummable_hat_plus hneg
  refine LinearMap.congr_fun (FloerTheory.LevelMap.levelShift_levelMap hs.1 hs.2 hneg 0
    fun a ha b hb => ?_) x
  have ha : a = 0 := ha
  have hb : 0 ≤ b := hb
  rcases hb.eq_or_lt with rfl | hb
  · exact .inl (iff_of_true rfl (by simp [ha, Flavour.plus]))
  · exact .inr (by omega)

/-- **Continuation maps keep these cycles.** -/
theorem IsPlusCycle.joiningMap (hk : D.k = 1) (H : IsDiscSetting (D.pair i j hij) .hat S)
    (H' : IsDiscSetting (D.pair i j hij) .plus S) {A : ℝ → D.PathOn} {T : ℝ}
    (hA : IsLowRegularJoining (Δ.pairData i j hij) 3 S A P P' T)
    {x : S × Flavour.hat.levels →₀ ZMod 2} (hx : IsPlusCycle hij m S P x) :
    IsPlusCycle hij m S P' (joiningMap m .hat S A x) := by
  obtain ⟨h, -⟩ := H.isEquivariantChainMap_joiningMap (m := m) hk hA
  obtain ⟨h', hb⟩ := H'.isEquivariantChainMap_joiningMap (m := m) hk hA
  refine ⟨?_, hx.homogeneous.joiningMap hk hij A, fun u hu => ?_⟩
  · exact (LinearMap.congr_fun h.2 x).symm.trans
      ((congrArg (FloerNaturality.joiningMap m .hat S A) hx.cycle).trans (map_zero _))
  · obtain ⟨u, rfl⟩ := hb.2 u
    have hu' : pathDifferential m .plus S P u = 0 :=
      hb.1 ((LinearMap.congr_fun h'.2 u).trans (hu.trans (map_zero _).symm))
    rcases hx.generates u hu' with ⟨w, hw⟩ | ⟨w, hw⟩
    · exact .inl ⟨_, (LinearMap.congr_fun h'.2 w).symm.trans
        (congrArg (FloerNaturality.joiningMap m .plus S A) hw)⟩
    · refine .inr ⟨_, (LinearMap.congr_fun h'.2 w).symm.trans
        ((congrArg (FloerNaturality.joiningMap m .plus S A) hw).trans ?_)⟩
      rw [map_sub, plusChain_joiningMap hk H' hA]

/-- Maps that continuation maps carry into each other have this property together. -/
theorem HasHomogeneousImage.of_joining (hk : D.k = 1) (H : IsDiscSetting (D.pair i j hij) .hat S)
    (H' : IsDiscSetting (D.pair i j hij) .plus S)
    (H₃ : IsDiscSetting (D.pair i l hil) .hat (univ : Set (D.Generator i l))) {A C : ℝ → D.PathOn}
    {T T' : ℝ} (hA : IsLowRegularJoining (Δ.pairData i j hij) 3 S A P P' T)
    (hC : IsLowRegularJoining (Δ.pairData i l hil) 3 univ C R R' T')
    {φ φ' : (S × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(univ : Set (D.Generator i l)) × Flavour.hat.levels →₀ ZMod 2)}
    (h : HasHomogeneousImage hij hil m n P R φ)
    (e : AreHomotopicAt m P R' (joiningMap m .hat univ C ∘ₗ φ) (φ' ∘ₗ joiningMap m .hat S A)) :
    HasHomogeneousImage hij hil m n P' R' φ' := by
  obtain ⟨x, v, hx, hv, w, hw⟩ := h
  refine ⟨_, _, hx.joiningMap hk H H' hA, hv.joiningMap (m := m) hk hil C, ?_⟩
  obtain ⟨h₃, -⟩ := H₃.isEquivariantChainMap_joiningMap (m := m) hk hC
  have h₁ := sub_mem_range_of_areHomotopicAt e hx.cycle
  have h₂ : joiningMap m .hat univ C (φ x - v) ∈
      LinearMap.range (pathDifferential m .hat (univ : Set (D.Generator i l)) R') :=
    ⟨_, (LinearMap.congr_fun h₃.2 w).symm.trans (congrArg (joiningMap m .hat univ C) hw)⟩
  rw [map_sub] at h₂
  have := sub_mem h₂ h₁
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, sub_sub_sub_cancel_left] at this

/-- **All data, regular paths and triangle maps** of three families have this property together. -/
theorem HasHomogeneousImage.of_isUpperMap (hk : D.k = 1) (hD : D.IsAdmissible)
    (hS : IsClassClosed (D.pair i j hij) S) {hjl : j ≠ l} (hP : Δ.IsRegularPath 3 i j hij P)
    (hR : Δ.IsRegularPath 3 i l hil R) (hP' : Δ'.IsRegularPath 3 i j hij P')
    (hR' : Δ'.IsRegularPath 3 i l hil R')
    {φ φ' : (S × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(univ : Set (D.Generator i l)) × Flavour.hat.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m .hat hjl P R φ) (hφ' : IsUpperMap Δ' m .hat hjl P' R' φ')
    (h : HasHomogeneousImage hij hil m n P R φ) : HasHomogeneousImage hij hil m n P' R' φ' := by
  have H := isProductSetting_of_isAdmissible hk hD m hij hjl hil hS (f := .hat) fun h =>
    absurd (show (-1 : ℤ) = 0 from h) (by norm_num)
  have H' := isProductSetting_of_isAdmissible hk hD m hij hjl hil hS (f := .plus) fun h =>
    absurd (show (0 : ℤ) ≤ -1 from h) (by norm_num)
  obtain ⟨P₀, hP₀, hP₀'⟩ := exists_isRegularPath_common Δ Δ' hij
  obtain ⟨R₀, hR₀, hR₀'⟩ := exists_isRegularPath_common Δ Δ' hil
  have hmap : ∀ {B : MultiAnalyticData D} {P R : D.PathOn} {φ : (S × Flavour.hat.levels →₀ ZMod 2)
      →ₗ[ZMod 2] (↥(univ : Set (D.Generator i l)) × Flavour.hat.levels →₀ ZMod 2)},
      IsUpperMap B m .hat hjl P R φ → B.IsRegularPath 3 i j hij P₀ → B.IsRegularPath 3 i l hil R₀ →
      ∃ ψ : (S × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2]
        (↥(univ : Set (D.Generator i l)) × Flavour.hat.levels →₀ ZMod 2),
        IsUpperMap B m .hat hjl P₀ R₀ ψ := by
    rintro B P R φ ⟨Q, θ, -, hQ, hθ, -⟩ hP₀ hR₀
    obtain ⟨K, hK⟩ := exists_trianglePaths hP₀ hQ hR₀
    have h := isUpperMap_rightProduct (m := m) (f := .hat) (S₁ := S)
      (S₃ := (univ : Set (D.Generator i l))) hij hjl hK
      (by rwa [trianglePaths_snd _ _ _ hij]) (by rwa [trianglePaths_snd _ _ _ hij])
    rw [trianglePaths_fst _ _ _ hjl, trianglePaths_top] at h
    exact ⟨_, h⟩
  obtain ⟨ψ, hψ⟩ := hmap hφ hP₀ hR₀
  obtain ⟨ψ', hψ'⟩ := hmap hφ' hP₀' hR₀'
  obtain ⟨A, hA⟩ := exists_joining S hP hP₀
  obtain ⟨C, hC⟩ := exists_joining univ hR hR₀
  obtain ⟨A', hA'⟩ := exists_joining S hP₀' hP'
  obtain ⟨C', hC'⟩ := exists_joining univ hR₀' hR'
  have h₁ := h.of_joining hk H.fst H'.fst H.top hA hC (hφ.comp_joining H hP hR hP₀ hR₀ hψ hA hC)
  have h₂ := h₁.of_areHomotopicAt (hψ.areHomotopicAt_common H (fun Q hQ => by
    obtain ⟨Q', θ, -, hQ', hθ, -⟩ := hψ
    exact exists_isTopGenerator_common hk H.snd hQ' hQ ⟨θ, hθ⟩) hP₀ hR₀ hP₀' hR₀' hψ')
  exact h₂.of_joining hk H.fst H'.fst H.top hA' hC'
    (hψ'.comp_joining H hP₀' hR₀' hP' hR' hφ' hA' hC')

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
