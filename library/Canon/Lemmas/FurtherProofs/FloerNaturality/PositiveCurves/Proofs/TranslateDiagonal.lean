/-
The triangles at the top of a small translate to the copies do not depend on the family.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.SelfClassParity
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.TranslateCorner
import Canon.Lemmas.FurtherProofs.LightFloer.FloerTheory.Invariance.TriangularCone
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerApplications.Signs.Finger.FingerRegions

/-!
# The diagonal of the triangles at a small translate

In a triple of families of circles let the third be a small translate of the second.  The homotopy
between the triangle maps at the top of the translate, for two families with the same regular paths,
has no term from a generator to its copy: with the small triangle such a term is a loop of index
zero that is nowhere negative.  So the triangles to the copies are as many for all families, and all
these maps are bijective when one of them is.

## Main results

* `FurtherProofs.FloerNaturality.eq_zero_of_isNullHomotopy`: the homotopy.
* `FurtherProofs.FloerNaturality.bijective_of_bijective_hat`: bijective triangle maps.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerTheory FurtherTheory
  FloerAnalysis FurtherTheory.FloerNaturality FloerAnalysis.FlavourLevels
open FurtherTheory.FloerNaturality.Associativity (discs triangles)
open FloerAnalysis.Isotopy (IsBandFamily bandCurve topPoint)
open FloerAnalysis.HS (IsTriangleMultiplicities)
open FloerAnalysis.Degeneration (Cls)
open scoped Manifold ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The entries of the partners of an injective matrix are not zero, when the other entries make no
cycle. -/
theorem ne_zero_of_injective_of_steps {K : Type*} [Field K] {G G' : Type*} [Finite G] (e : G ≃ G')
    {f : G → G' → ℤ → K} (hb : Injective (levelMap f Flavour.hat.levels))
    (hc : ∀ a, ¬ Relation.TransGen (fun a b => b ≠ a ∧ f a (e b) 0 ≠ 0) a a) (x : G) :
    f x (e x) 0 ≠ 0 := by
  intro h0
  have : Finite G' := Finite.of_equiv _ e
  have hL : Finite Flavour.hat.levels := (finite_singleton (0 : ℤ)).to_subtype
  set r : G → G → Prop := fun a b => b ≠ a ∧ f a (e b) 0 ≠ 0 with hr
  set V : Set (G × Flavour.hat.levels) := {p | Relation.TransGen r x p.1} with hV
  set W : Set (G' × Flavour.hat.levels) := {p | Relation.TransGen r x (e.symm p.1)} with hW
  have hfin : IsSummable f Flavour.hat.levels := fun _ _ _ _ =>
    (finite_singleton (0 : ℤ)).subset fun k hk => hk.1
  have hmap : ∀ p : G × Flavour.hat.levels, (∀ b, f p.1 (e b) 0 ≠ 0 → Relation.TransGen r x b) →
      levelMap f Flavour.hat.levels (Finsupp.single p 1) ∈ Finsupp.supported K K W := by
    rintro ⟨a, i, hi⟩ h
    refine (Finsupp.mem_supported' _ _).2 fun ⟨y, k, hk⟩ hy => ?_
    rw [levelMap_single_apply hfin, one_mul]
    obtain rfl : i = 0 := hi
    obtain rfl : k = 0 := hk
    by_contra hne
    exact hy (h (e.symm y) (by rwa [e.apply_symm_apply]))
  have hle : (Finsupp.supported K K V).map (levelMap f Flavour.hat.levels) ≤
      Finsupp.supported K K W := by
    rw [Finsupp.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    refine hmap p fun b hb => ?_
    by_cases hbp : b = p.1
    · exact hbp ▸ hp
    · exact Relation.TransGen.tail hp ⟨hbp, hb⟩
  have hrank : Module.finrank K ((Finsupp.supported K K V).map (levelMap f Flavour.hat.levels)) =
      Module.finrank K (Finsupp.supported K K W) := by
    refine (Submodule.equivMapOfInjective _ hb _).symm.finrank_eq.trans ?_
    refine ((Finsupp.supportedEquivFinsupp V).trans ((Finsupp.domLCongr ?_).trans
      (Finsupp.supportedEquivFinsupp W).symm)).finrank_eq
    exact (e.prodCongr (Equiv.refl _)).subtypeEquiv fun p => by simp [hV, hW]
  have heq := Submodule.eq_of_le_of_finrank_eq hle hrank
  obtain ⟨w, hw, e'⟩ := heq.ge (hmap (x, ⟨0, rfl⟩) fun b hb => Relation.TransGen.single
    ⟨by rintro rfl; exact hb h0, hb⟩)
  have := hb e'
  subst this
  refine hc x (?_ : Relation.TransGen r x x)
  by_contra hx
  have h1 := (Finsupp.mem_supported' _ _).1 hw (x, ⟨0, rfl⟩) hx
  rw [Finsupp.single_eq_same] at h1
  exact one_ne_zero h1

/-- A class of odd index has a value that is not zero among points that meet every region. -/
theorem exists_ne_zero_of_odd {D : PointedDiagram} {Q : Set D.Surface}
    (hQ : MeetsEveryRegion (range ∘ D.lower) (range ∘ D.upper) Q) {x y : D.Generator}
    {φ : Cls D.lower D.upper x y} {μ : ℤ} {f : D.Surface → ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) (hodd : ¬ Even μ)
    (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) : ∃ p ∈ Q, f p ≠ 0 := by
  by_contra! h
  obtain rfl : x = y := Subtype.ext <| eq_of_isDomain_zero D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses x.2 y.2 hf fun p hp => by
      obtain ⟨q, hq, e⟩ := exists_mem_eq_of_meetsEveryRegion hQ hf hp
      exact e ▸ h q hq
  exact hodd (TorsionNonvanishing.even_maslov_self x hμ)

/-- A disc that is counted has a class of index one that is nowhere negative. -/
theorem exists_class_of_discs_ne_zero {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
    {i j : Fin N} (hij : i ≠ j) {m : Fin D.k} {P : D.PathOn} (hP : (Δ.pairData i j hij).IsPath P)
    {x y : D.Generator i j} {n : ℤ} (h : discs m P x y n ≠ 0) :
    ∃ (φ : D.DiscClass x y) (f : D.Surface → ℤ),
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ 1 ∧
        IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ f ∧
        f (D.w m) = n ∧ ∀ p ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve j), 0 ≤ f p := by
  simp only [levelCount] at h
  split_ifs at h with hn
  · exact absurd rfl h
  obtain ⟨φ, hμ, ⟨-, hk⟩, _, u, hu, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero h
  obtain ⟨f, hf⟩ := exists_isDomain φ
  exact ⟨φ, f, hμ, hf, ((hf _ (mem_offCurves_of_notMem (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m j)) n).1 ((hk n).2 rfl)).symm, fun p hp =>
      GLUA.isClassMultiplicity_nonneg (D := D.pair i j hij)
        (Δ.pairData i j hij).toNearlySymmetricData hP hu hp ((hf p hp _).2 rfl)⟩

section Homotopy

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {m : Fin D.k} {J : Fin N → Fin N → D.PathOn}
  {S : Set (D.Generator i j)} {S' : Set (D.Generator i l)} {θ : D.Generator j l}
  {Q : Set D.Surface} (hQ : ∀ p ∈ Q, ∀ a k, p ∉ range (D.curve a k))
  (hQ₁ : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve j) Q)
  (hQ₂ : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve l) Q)
  (hfree : ∀ n : Fin D.d → ℤ, ∃ (φ : WhitneyClass (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) θ.1 θ.1) (f : D.Surface → ℤ),
      IsDomain (range ∘ D.curve j) (range ∘ D.curve l) φ f ∧
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ 0 ∧ (∀ p ∈ Q, f p = 0) ∧
      ∀ k t, (∀ a, D.curve j k (Circle.exp t) ∉ range (D.curve l a)) →
        HasJump f (D.curve j k) t (n k))
  (hguard : HasLoopGuard (D.pair i l hil) ∅ Q S')
  (h₁ : (Δ.pairData i j hij).IsPath (J i j)) (h₃ : (Δ.pairData i l hil).IsPath (J i l))
  (hcyc : ∀ y k, discs m (J j l) θ y k = 0)
  {c h : D.Generator i j → D.Generator j l → D.Generator i l → ℤ → ZMod 2}
  (hh : IsNullHomotopy m J S univ S' c h) {x : D.Generator i j} (hx : x ∈ S)
  {y : D.Generator i l} (hy : y ∈ S') {ψ₀ : D.TriClass x θ y} {g₀ : D.Surface → ℤ}
  (hψ₀ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ₀ 0)
  (hg₀ : IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ₀ g₀)
  (hz : ∀ p ∈ Q, g₀ p = 0)

include hij hjl hil hQ hQ₁ hQ₂ hfree hguard h₁ h₃ hcyc hh hx hy hψ₀ hg₀ hz

/-- **A null homotopy does not see small triangles.** -/
theorem eq_zero_of_isNullHomotopy : c x θ y 0 = 0 := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hab := (D.pair i j hij).crosses
  have hbc := (D.pair j l hjl).crosses
  have hac := (D.pair i l hil).crosses
  have hQ' : ∀ p ∈ Q, (∀ k, p ∉ range (D.curve i k)) ∧ (∀ k, p ∉ range (D.curve j k)) ∧
      ∀ k, p ∉ range (D.curve l k) := fun p hp => ⟨hQ p hp i, hQ p hp j, hQ p hp l⟩
  have hval : ∀ {x y v n}, h x y v n ≠ 0 → ∃ (ψ : D.TriClass x y v) (g : D.Surface → ℤ),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ (-1) ∧
        IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ g ∧ ∀ p ∈ Q, 0 ≤ g p := by
    intro x y v n hne
    obtain ⟨ψ, hψ, -, h0⟩ := hh.exists_class x y v n hne
    obtain ⟨g, hg⟩ := HS.exists_isTriangleMultiplicities ψ
    refine ⟨ψ, g, hψ, hg, fun p hp => h0 p (fun h => ?_) _ (hg p (hQ p hp i) (hQ p hp j)
      (hQ p hp l))⟩
    obtain ⟨a, ha⟩ := mem_iUnion.1 h
    obtain ⟨k, hk⟩ := mem_iUnion.1 ha
    exact hQ p hp a k hk
  have e := hh.equation x hx θ trivial y hy 0
  have e₁ : convolve (discs m (J i j)) (fun x' v => h x' θ v) x y 0 = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun x' => Finset.sum_eq_zero fun k _ => ?_
    by_contra hne
    obtain ⟨hd, ht⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨φ, f, hμ, hf, -, hf0⟩ := exists_class_of_discs_ne_zero Δ hij h₁ hd
    obtain ⟨ψ, g, hψ, hg, hg0⟩ := hval ht
    have hfg : IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (spliceFirst φ ψ)
        (f + g) := fun p h₁ h₂ h₃ =>
      isTriangleMultiplicity_spliceFirst (a := range ∘ D.curve i) (b := range ∘ D.curve j)
        (c := range ∘ D.curve l) h₁ h₂ h₃ ((hf p (mem_offCurves_of_notMem h₁ h₂) _).2 rfl)
        (hg p h₁ h₂ h₃)
    obtain ⟨χ, g', hχ, hg', hgQ⟩ := exists_class_triangle_sub_source ha hb hc hab hbc hac hQ' x.2
      θ.2 y.2 y.2 hfree hψ₀ (Polygon.isTriangleIndex_spliceFirst ha hb hc hab hbc hac hμ hψ) hg₀ hfg
    obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_odd (D := D.pair i j hij) hQ₁ hμ (by decide) hf
    have hp0 := hguard y hy χ g' (by simpa using hχ) hg' (fun _ h => absurd h (notMem_empty _))
      (fun q hq => by
        rw [hgQ q hq, hz q hq, sub_zero]
        exact add_nonneg (hf0 q (mem_offCurves_of_notMem (hQ q hq i) (hQ q hq j))) (hg0 q hq)) p
      (mem_offCurves_of_notMem (hQ p hp i) (hQ p hp l))
    rw [hgQ p hp, hz p hp, sub_zero, Pi.add_apply] at hp0
    have := hf0 p (mem_offCurves_of_notMem (hQ p hp i) (hQ p hp j))
    have := hg0 p hp
    omega
  have e₂ : convolve (discs m (J j l)) (fun y' v => h x y' v) θ y 0 = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun k _ => by
      rw [hcyc y k, zero_mul]
  have e₃ : convolve (fun x v' => h x θ v') (discs m (J i l)) x y 0 = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v' => Finset.sum_eq_zero fun k _ => ?_
    by_contra hne
    obtain ⟨ht, hd⟩ := mul_ne_zero_iff.1 hne
    obtain ⟨φ, f, hμ, hf, -, hf0⟩ := exists_class_of_discs_ne_zero Δ hil h₃ hd
    obtain ⟨ψ, g, hψ, hg, hg0⟩ := hval ht
    obtain ⟨χ, g', hχ, hg', hgQ⟩ := exists_class_triangle_sub_source ha hb hc hab hbc hac hQ' x.2
      θ.2 y.2 v'.2 hfree hψ₀ hψ hg₀ hg
    obtain ⟨p, hp, hne⟩ := exists_ne_zero_of_odd (D := D.pair i l hil) hQ₂ hμ (by decide) hf
    have hp0 := hguard y hy (juxtapose χ φ) (g' + f)
      ((isMaslovIndex_juxtapose ha hc hac y.2 v'.2 y.2 hχ hμ _).2 (by norm_num))
      (isDomain_juxtapose y.2 v'.2 y.2 hg' hf) (fun _ h => absurd h (notMem_empty _))
      (fun q hq => by
        rw [Pi.add_apply, hgQ q hq, hz q hq, sub_zero]
        exact add_nonneg (hg0 q hq) (hf0 q (mem_offCurves_of_notMem (hQ q hq i) (hQ q hq l)))) p
      (mem_offCurves_of_notMem (hQ p hp i) (hQ p hp l))
    rw [Pi.add_apply, hgQ p hp, hz p hp, sub_zero] at hp0
    have := hf0 p (mem_offCurves_of_notMem (hQ p hp i) (hQ p hp l))
    have := hg0 p hp
    omega
  rwa [e₁, e₂, e₃, add_zero, add_zero, zero_add] at e

end Homotopy

section Translate

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {i j l : Fin 3}
  {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l} {G : Fin D.d → ℝ × ℝ → D.Surface} {v v' : ℝ × ℝ}
  (H : IsWaveTranslate D G v v' i j l) (hk : D.k = 1) {θ : D.Generator j l}
  (hθ : θ.1 = SymmetricProductSpace.mk (topPoint G v v')) {S : Set (D.Generator i j)}
  {S' : Set (D.Generator i l)} (hS : IsClassClosed (D.pair i j hij) S) (hSS : MatchesAlong θ S S')
  (hanti : HasStrongDomainAntichain (D.pair i j hij) S) {m : Fin D.k}
  {J : Fin 3 → Fin 3 → D.PathOn} (h₁ : Δ.IsRegularPath 3 i j hij (J i j))
  (h₂ : Δ.IsRegularPath 3 j l hjl (J j l)) (h₃ : Δ.IsRegularPath 3 i l hil (J i l))
  {K K' : D.FamilyOn} (hK : Δ.IsRegularFamily 3 J i j l K)
  (hK' : Δ.IsRegularFamily 3 J i j l K')

include H hk hθ hS hSS hanti h₁ h₂ h₃ hK hK'

/-- **Triangle maps at the top of a small translate are bijective** at all regular paths for which
one of them is, in the flavour hat. -/
theorem bijective_of_bijective_hat
    (hb : Injective (levelMap (restrictCoeff (fun x v => triangles m K x θ v) S S')
      Flavour.hat.levels)) (f : Flavour) :
    Bijective (levelMap (restrictCoeff (fun x v => triangles m K' x θ v) S S') f.levels) := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hall : ∀ a : Fin 3, a = i ∨ a = j ∨ a = l := by omega
  have C := isTriangleCorner_of_isWaveTranslate (f := Flavour.infinity) Δ hij hjl hil H hk hθ
    ⟨hS, hanti.hasDomainAntichain, fun _ => hanti⟩ hSS m h₁ h₂
  obtain ⟨Q, hQf, hwQ, hG, hoff, hQ₁, hQ₂⟩ := H.marks
  obtain ⟨ε, -, e, he⟩ := H.copies
  have hguard : HasLoopGuard (D.pair i l hil) ∅ Q S' :=
    hasLoopGuard_of_strongAntichain (D := D.pair i l hil) hQ₂
      (H.hasStrongDomainAntichain hij hjl hil hθ hSS hanti)
  have hoff' : ∀ p ∈ Q, ∀ a k, p ∉ range (D.curve a k) := by
    intro p hp a k
    have h0 := H.notMem_face hG hoff (injective_three hij hjl hil) p hp
    rcases hall a with rfl | rfl | rfl
    exacts [h0 0 k, h0 1 k, h0 2 k]
  have hw : D.w m ∈ Q := hwQ (mem_range_self m)
  have hfree := exists_loop_of_waves (D := D) hG H.lt_one H.lt_one' H.curve_eq H.curve_eq'
    subset_rfl H.ne θ
  have hsmall : ∀ x : D.Generator i j, ∃ (ψ : TriangleClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 θ.1 (e x).1)
      (g : D.Surface → ℤ),
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧
        IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ g ∧ ∀ p ∈ Q, g p = 0 :=
    fun x => by
      obtain ⟨τ, r, r', hx, hy, hr⟩ := he x
      exact exists_class_of_waveRegions hG H.lt_one H.lt_one' H.curve_eq H.curve_eq' subset_rfl hθ
        hoff' τ hx hy fun k => (hr k).1
  have hiff : ∀ x, x ∈ S ↔ e x ∈ S' := fun x => by
    obtain ⟨ψ, -⟩ := hsmall x
    exact hSS _ _ ⟨ψ⟩
  let e' : S ≃ S' := e.subtypeEquiv hiff
  have hsep : ∀ (y y' : S) (φ : WhitneyClass (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) (e' y).1.1 (e' y').1.1)
      (g : D.Surface → ℤ), IsDomain (range ∘ D.curve i) (range ∘ D.curve l) φ g →
        (∀ p ∈ Q, g p = 0) → y = y' := fun y y' φ g hg h0 => by
    refine Subtype.ext (e.injective (Subtype.ext ?_))
    refine eq_of_isDomain_zero (D.isCurveFamily_curve i) (D.isCurveFamily_curve l)
      (D.pair i l hil).crosses (e y).2 (e y').2 hg fun p hp => ?_
    obtain ⟨q, hq, e'⟩ := exists_mem_eq_of_meetsEveryRegion (D := D.pair i l hil) hQ₂ hg hp
    exact e' ▸ h0 q hq
  have := (D.pair i j hij).finite_generator
  have : Finite S := Subtype.finite
  have htri : ∀ {K : D.FamilyOn} {x : S} {y : S'} {n},
      restrictCoeff (fun x v => triangles m K x θ v) S S' x y n ≠ 0 →
        Nonempty (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x.1 θ
          y.1 n) := fun {K x y n} h => by
    have e := MinusTriangle.triangleLevelCount_eq_natCard (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
      (D.transverse j l hjl) (D.transverse i l hil) (K := K)
      (fun k => ⟨D.w_notMem_circle' m i k, D.w_notMem_circle' m j k, D.w_notMem_circle' m l k⟩)
      x.1 θ y.1 n
    exact (Nat.card_ne_zero.1 fun h0 => h (e.trans (by rw [h0, Nat.cast_zero]))).1
  have hcycle : ∀ {K : D.FamilyOn}, Δ.IsRegularFamily 3 J i j l K → ∀ a, ¬ Relation.TransGen
      (fun a b : S => ∃ n, (b ≠ a ∨ n ≠ 0) ∧
        restrictCoeff (fun x v => triangles m K x θ v) S S' a (e' b) n ≠ 0) a a := by
    rintro K ⟨-, T, -, hfam⟩ a ha
    let e'' : S ⊕ (Empty ⊕ Empty) ≃ S' := (Equiv.sumEmpty _ _).trans e'
    refine not_transGen_step (E := Empty) (c' := (0 : S' → S' → ℤ → ZMod 2)) Δ hij hjl hil m h₃.path
      hfam hoff' hw hfree e'' (fun x y n h => htri h) (fun y y' n h => absurd rfl h)
      (fun x => hsmall x) (fun q => q.elim) subset_rfl subset_rfl ?_ hguard (.inl a)
      (ha.lift Sum.inl fun a b ⟨n, h, h'⟩ => ⟨n, h.imp_left Sum.inl_injective.ne, h'⟩)
    rintro (y | y) (y' | y') φ g hg h0
    · exact congrArg _ (hsep y y' φ g hg h0)
    all_goals first | exact y.elim | exact y'.elim
  have hdiag : ∀ x : S, triangles m K x θ (e x) 0 + triangles m K' x θ (e x) 0 = 0 := by
    intro x
    obtain ⟨ψ, g, hψ, hg, hz⟩ := hsmall x
    obtain ⟨h, hh⟩ := FurtherTheory.FloerNaturality.exists_isNullHomotopy hp hp' hk m hij hjl hil h₁
      h₂ h₃ C.antichain₁ C.closed₁ C.antichain₂ C.closed₂ C.antichain₃ C.closed₃ C.triangles hK
      (c := triangles m K') fun b => ⟨K', hK', fun _ _ _ _ _ _ _ _ => rfl⟩
    exact eq_zero_of_isNullHomotopy hij hjl hil hoff' hQ₁ hQ₂ hfree hguard h₁.path h₃.path C.cycle
      hh x.2 ((hiff x).1 x.2) hψ hg hz
  have hunit : ∀ x : S, triangles m K' x θ (e x) 0 ≠ 0 := fun x h0 =>
    ne_zero_of_injective_of_steps e' hb (fun a ha => hcycle hK a
      (ha.lift id fun a b h => ⟨0, .inl h.1, h.2⟩)) x ((add_zero _).symm.trans (h0 ▸ hdiag x))
  have hfs : FlavourLevels.HasFiniteSupport
      (restrictCoeff (fun x v => triangles m K' x θ v) S S') := by
    obtain ⟨-, T, -, hfam⟩ := hK'
    refine ⟨fun x y n hn => ?_, fun x y => (C.finite trivial 0 x x.2 y y.2).subset fun n h => ?_⟩
    · by_contra h
      obtain ⟨t⟩ := htri h
      exact absurd (Δ.multiplicity_nonneg_of_triangle hfam t.1.2.2
        (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) t.2).1 hn.not_ge
    · obtain ⟨t⟩ := htri h
      exact ⟨t.1.1.1, t.1.1.2, t.2, fun q hq k hk' =>
        (Δ.multiplicity_nonneg_of_triangle hfam t.1.2.2 hq hk').1⟩
  exact bijective_levelMap_of_steps e' f hfs.neg (fun x => isUnit_iff_ne_zero.2 (hunit x))
    (.inl ⟨hfs, hcycle hK'⟩)

end Translate

end FurtherProofs.FloerNaturality
