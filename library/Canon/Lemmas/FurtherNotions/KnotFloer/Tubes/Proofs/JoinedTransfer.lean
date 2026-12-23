/-
Lemmas only: hat homology of generators with given signs for joined systems.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.GradedHat

/-!
# Signs of generators for joined systems

When a lower system is replaced by a joined one, the triangle map is a homotopy equivalence between
the hat complexes of the generators with corresponding signs, and it keeps the absolute degree.  So
when the one complex has homology in a degree, so has the other.

## Main results

* `FurtherNotions.KnotFloer.hasHat_signSet_iff`: the replacement.
-/

open Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerTheory.AbsoluteGrading FloerAnalysis.FlavourLevels HeegaardFloer.MaslovParity
  FurtherProofs.FloerNaturality
open FloerTheory.TriangleEdges (cornerSum)
open scoped ENNReal

noncomputable section

namespace FurtherNotions.KnotFloer

/-- A map with a homotopy inverse is a chain map that is bijective in homology. -/
theorem bijective_of_hasHomotopyInverse {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] {U d : Module.End R M} {U' d' : Module.End R M'}
    {φ : M →ₗ[R] M'} (h : HasHomotopyInverse U d U' d' φ) :
    (∀ z, d' (φ z) = φ (d z)) ∧
      (∀ z, d z = 0 → φ z ∈ LinearMap.range d' → z ∈ LinearMap.range d) ∧
        ∀ w, d' w = 0 → ∃ z, d z = 0 ∧ φ z - w ∈ LinearMap.range d' := by
  obtain ⟨ψ, ⟨-, hφ⟩, ⟨-, hψ⟩, ⟨-, -, H, -, hH⟩, -, -, H', -, hH'⟩ := h
  replace hφ := fun z => LinearMap.congr_fun hφ z
  replace hψ := fun z => LinearMap.congr_fun hψ z
  replace hH := fun z => LinearMap.congr_fun hH z
  replace hH' := fun z => LinearMap.congr_fun hH' z
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.id_apply] at hφ hψ hH hH'
  refine ⟨fun z => (hφ z).symm, fun z hz ⟨w, hw⟩ => ⟨ψ w - H z, ?_⟩,
    fun w hw => ⟨ψ w, ?_, H' w, ?_⟩⟩
  · have e := hH z
    rw [hz, map_zero, add_zero] at e
    rw [map_sub, ← hψ, hw, ← e, sub_sub_cancel]
  · rw [← hψ, hw, map_zero]
  · have e := hH' w
    rw [hw, map_zero, add_zero] at e
    exact e.symm

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {δ : PointedDegree} {q r : ℚ} {ε η : ℤˣ}

/-- **The map of a replaced lower system keeps the degree.** -/
theorem mem_supported_of_isLowerMap (hδ : IsMoveDegree δ) (hp : HasProductDegree δ) (hk : D.k = 1)
    {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))] {m : Fin D.k} {T : Set (Fin N)}
    (h : IsSide D m T) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hi : i ∈ T) (hj : j ∈ T)
    {S : Set (D.Generator j l)} {S' : Set (D.Generator i l)} (hS : S ⊆ torsionGenerators D m j l)
    (hS' : S' ⊆ torsionGenerators D m i l) {P R : D.PathOn}
    {φ : (S × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × Flavour.hat.levels →₀ ZMod 2)}
    (hφ : IsLowerMap Δ m Flavour.hat hij P R φ) (x : S × Flavour.hat.levels) :
    φ (Finsupp.single x 1) ∈ Finsupp.supported (ZMod 2) (ZMod 2)
      {v | δ (D.pair i l hil) v.1.1 = δ (D.pair j l hjl) x.1.1} := by
  have := (D.pair i l hil).finite_generator
  have : Finite S' := Subtype.finite
  obtain ⟨Q, θ, c, hQ, hθ, hc, rfl⟩ := hφ
  obtain ⟨x, a, ha⟩ := x
  refine (Finsupp.mem_supported _ _).2 fun ⟨v, b, hb⟩ hv => ?_
  have hne := Finsupp.mem_support_iff.1 hv
  rw [levelMap_single_apply (L := Flavour.hat.levels) (fun _ _ _ _ =>
    (finite_singleton (0 : ℤ)).subset fun _ h => h.1), one_mul] at hne
  obtain rfl : a = 0 := ha
  obtain rfl : b = 0 := hb
  obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨K, ⟨-, _, -, hK⟩, he⟩ := hc 0
  have hne : c y.1 x v (0 - 0 + (y.2 : ℤ)) ≠ 0 := right_ne_zero_of_mul hne
  rw [sub_zero, zero_add, ← he y.1.1 y.1.2 x x.2 v v.2 _ y.2.2] at hne
  obtain ⟨ψ, hμ, hn, -⟩ := exists_class_of_triangles_ne_zero hK hne
  have e₁ := degree_of_triangle_left hp hk m hij hjl hil ψ hμ hn hδ (h.isBlock i hi j hj) y.1.2
    (hS x.2) (hS' v.2)
  have e₂ := degree_of_isTopGenerator hδ h hk hij hi hj hQ hθ y hy
  simp only [mem_ofPred_eq]
  push_cast at e₁
  linarith

/-- **A lower system replaced by a joined one.** -/
theorem hasHat_signSet_iff (hδ : IsMoveDegree δ) (hp : HasProductDegree δ) (hk : D.k = 1)
    (hA : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hT : ∀ m : Fin D.k, ∀ a ∈ ({i, j} : Set (Fin N)), ∀ b ∈ ({i, j} : Set (Fin N)),
      AreEquivalentFamilies (D.w m) (D.curve a) (D.curve b))
    (hε : {y | IsTorsionAt (D.pair i j hij) y} ⊆ signSet δ (D.pair i j hij) ((D.d : ℚ) / 2) ε) :
    HasHat δ (D.pair j l hjl) (signSet δ (D.pair j l hjl) q η) r ↔
      HasHat δ (D.pair i l hil) (signSet δ (D.pair i l hil) q (ε * η)) r := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  let m : Fin D.k := ⟨0, by omega⟩
  have ht := fun {a b : Fin N} (hab : a ≠ b) (z : D.Generator a b) =>
    isTorsionAt_iff_isTorsionGenerator (E := D.pair a b hab) hk m z
  have hside := isSide_of_isAdmissible hA (hT m)
  have hi : i ∈ ({i, j} : Set (Fin N)) := by simp
  have hj : j ∈ ({i, j} : Set (Fin N)) := by simp
  -- the sets of generators, with the fixed family first
  let S : ∀ b : Fin N, Set (D.Generator l b) := fun b =>
    {x | ∃ h : b ≠ l, swapGenerator x ∈ signSet δ (D.pair b l h) q (if b = i then ε * η else η)}
  have hSj : swapSet (S j) = signSet δ (D.pair j l hjl) q η := by
    ext x
    show (∃ h : j ≠ l, x ∈ signSet δ (D.pair j l h) q (if j = i then ε * η else η)) ↔ _
    rw [if_neg hij.symm]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hjl, h⟩⟩
  have hSi : swapSet (S i) = signSet δ (D.pair i l hil) q (ε * η) := by
    ext x
    show (∃ h : i ≠ l, x ∈ signSet δ (D.pair i l h) q (if i = i then ε * η else η)) ↔ _
    rw [if_pos rfl]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hil, h⟩⟩
  have hne : ∀ b ∈ ({i, j} : Set (Fin N)), l ≠ b := by
    rintro b (rfl | rfl)
    exacts [hil.symm, hjl.symm]
  have hsub : ∀ b ∈ ({i, j} : Set (Fin N)), S b ⊆ torsionGenerators D m l b :=
    fun b _ x ⟨h, hx⟩ =>
      (swapGenerator_mem_torsionGenerators_iff m h.symm).1 ((ht h _).1 hx.1)
  have H : IsHalfSetting D m Flavour.hat l {i, j} S :=
    { one := hk
      ne := hne
      side := hside
      closed := fun b hb hlb => by
        have h := isClassClosed_swap (D := D) hlb.symm (isClassClosed_signSet (q := q)
          (η := if b = i then ε * η else η) hδ (E := D.pair b l hlb.symm) hk)
        have e : S b = swapGenerator ⁻¹' signSet δ (D.pair b l hlb.symm) q
            (if b = i then ε * η else η) :=
          Set.ext fun x => ⟨fun ⟨_, h⟩ => h, fun h => ⟨hlb.symm, h⟩⟩
        rwa [e]
      guard := fun b hb => hasDomainGuard_of_isAdmissible hk m (hne b hb) hA
        (blockDomains_mono (subset_univ _)) _ (hsub b hb)
      strong := fun _ b hb => hasDomainGuard_of_isAdmissible hk m (hne b hb) hA
        (blockDomains_mono (subset_univ _)) _ (hsub b hb) }
  have hmatch : ∀ y ∈ torsionGenerators D m i j, MatchesAlong y (S i) (S j) := by
    rintro y hy x v ⟨ψ⟩
    have hy' := hε (a := y) ((ht hij y).2 hy)
    have key := mem_signSet_iff_of_triangle (q := q) (η := η) hδ hp hk hij hjl hil hside.isBlock hi
      hj hy' (x := swapGenerator v) (v := swapGenerator x) (rotateClass (rotateClass ψ))
    rw [← hSj, ← hSi] at key
    exact key.symm
  obtain ⟨Δ⟩ := D.nonempty_multiAnalyticData
  obtain ⟨P, hP⟩ := exists_regularPath Δ hjl
  obtain ⟨R, hR⟩ := exists_regularPath Δ hil
  obtain ⟨φ, hφ⟩ := hside.exists_isLowerMap (f := Flavour.hat) (hij := hij) hk hi hj (swapSet (S j))
    (swapSet (S i)) hP hR
  have htors := fun {a b : Fin N} (hab : a ≠ b) {ζ : ℤˣ} (x : D.Generator a b)
      (hx : x ∈ signSet δ (D.pair a b hab) q ζ) => hx.1
  have hcl := fun {a b : Fin N} (hab : a ≠ b) {ζ : ℤˣ} =>
    isClassClosed_signSet (q := q) (η := ζ) hδ (E := D.pair a b hab) hk
  have hinv := H.hasInverseAt_lower (hjl := hij) hi hj hmatch hP hR hφ
  have htj : ∀ x ∈ swapSet (S j), IsTorsionAt (D.pair j l hjl) x := hSj ▸ htors hjl
  have hti : ∀ x ∈ swapSet (S i), IsTorsionAt (D.pair i l hil) x := hSi ▸ htors hil
  obtain ⟨hcomm, hinj, hsurj⟩ := bijective_of_hasHomotopyInverse hinv
  have key := hasCycle_iff (r := r)
    (levelDifferential_mem_supported hδ (E := D.pair j l hjl) hk htj m P)
    (levelDifferential_mem_supported hδ (E := D.pair i l hil) hk hti m R)
    (mem_supported_of_isLowerMap hδ hp hk hside hij hjl hil hi hj
      (fun x hx => (ht hjl x).1 (htj x hx)) (fun x hx => (ht hil x).1 (hti x hx)) hφ)
    hcomm hinj hsurj
  rw [hSj, hSi] at key
  exact ⟨fun h => hasHat_of_hasCycle hδ hk (htors hil) (hA.pair hil) (hcl hil)
      (A := Δ.pairData i l hil) ⟨hR.path, hR.isMinusRegular⟩ (m := m)
        (key.1 (h (Δ.pairData j l hjl) P ⟨hP.path, hP.isMinusRegular⟩ m)),
    fun h => hasHat_of_hasCycle hδ hk (htors hjl) (hA.pair hjl) (hcl hjl)
      (A := Δ.pairData j l hjl) ⟨hP.path, hP.isMinusRegular⟩ (m := m)
        (key.2 (h (Δ.pairData i l hil) R ⟨hR.path, hR.isMinusRegular⟩ m))⟩

end FurtherNotions.KnotFloer
