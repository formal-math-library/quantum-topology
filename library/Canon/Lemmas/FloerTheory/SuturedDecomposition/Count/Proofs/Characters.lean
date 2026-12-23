/-
Characters of the functions on the regions that read the ratio of two systems.
-/
import Canon.Lemmas.FloerApplications.Based.CPT.AvoidDivisor
import Canon.Lemmas.FloerApplications.Based.NICE.CellsNiceDomain
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.HasDomainSigns
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.SplitSystems
import Canon.Lemmas.FloerAnalysis.HAT.CodeDomains
import Canon.Lemmas.FloerAnalysis.NICE.ModelEmbedded

/-!
# Characters that read the ratio of two systems

A sign of the functions with the corners of two generators is, on each set of generators joined by
such functions, one additive sign of the functions, changed at the generators: on the functions
with no corners it does not depend on the generator and is one on those even up to a constant.  So
two systems of a based diagram differ by such additive signs at the classes of discs off the
basepoints, and at all classes when there are two circles in each family.

## Main results

* `FarFloer.Sutured.isDomainBetween_iff_hasDefect`: the corners as defects of the cell pair.
* `FarFloer.Sutured.exists_characters_of_domainSign`: the additive signs of a sign of domains.
* `FarFloer.Sutured.exists_systemCharacters`: the additive signs of two systems.
* `FarFloer.Sutured.exists_diskSign_characters`: they read the signs of all counted discs.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis SymmetricProductSpace
open FloerAnalysis.Orientation

noncomputable section

namespace FarFloer.Sutured

open Based

variable {P : BasedDiagram}

/-- A function has the corners of two generators when it is constant on the regions with their
defects. -/
theorem isDomainBetween_iff_hasDefect {x y : P.Generator} {f : P.Surface → ℤ} :
    IsDomainBetween P x y f ↔ (Based.Cells.cellPair P).IsRegionConstant f ∧
      (Based.Cells.cellPair P).HasDefect x.1 y.1 f := by
  constructor
  · intro h
    refine ⟨h.eq_on_regions, fun p => ?_⟩
    obtain ⟨Ψ, hΨ, hax, hsum⟩ := h.hasCorners p p.2
    rw [CodeCells.alternatingSum_eq_dartValue (P := Based.Cells.cellPair P) h.eq_on_regions p hΨ
      hax] at hsum
    linarith
  · rintro ⟨hf, hd⟩
    refine ⟨hf, fun p hp => ?_⟩
    obtain ⟨i, θ, hθ⟩ := (Based.Cells.cellPair P).exists_path_eq (c := false) hp.1
    obtain ⟨j, φ, hφ⟩ := (Based.Cells.cellPair P).exists_path_eq (c := true) hp.2
    obtain ⟨r, s, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing (n := 1)
      one_ne_zero P.isCurveFamily_lower P.isCurveFamily_upper P.crosses
      P.isCurveFamily_lower.contMDiff P.isCurveFamily_upper.contMDiff
      (i := i) (j := j) (θ := θ) (φ := φ) (hθ.trans hφ.symm) (U := univ) Filter.univ_mem
    rw [show P.lower i (Circle.exp θ) = p from hθ] at hΨ
    refine ⟨Ψ, hΨ, hax, ?_⟩
    rw [CodeCells.alternatingSum_eq_dartValue (P := Based.Cells.cellPair P) hf ⟨p, hp⟩ hΨ hax]
    linarith [hd ⟨p, hp⟩]

/-- The function zero lies between a generator and itself. -/
theorem isDomainBetween_zero (x : P.Generator) : IsDomainBetween P x x 0 :=
  isDomainBetween_iff_hasDefect.2 ⟨fun _ _ _ _ => rfl, fun p => by
    simp [FloerAnalysis.Cells.CurvePair.dartValue]⟩

/-- Functions between consecutive generators add. -/
theorem isDomainBetween_add {x y z : P.Generator} {f g : P.Surface → ℤ}
    (hf : IsDomainBetween P x y f) (hg : IsDomainBetween P y z g) :
    IsDomainBetween P x z (f + g) := by
  rw [isDomainBetween_iff_hasDefect] at hf hg ⊢
  refine ⟨fun q hq r hr => by simp only [Pi.add_apply, hf.1 q hq r hr, hg.1 q hq r hr], fun p => ?_⟩
  have h1 := hf.2 p
  have h2 := hg.2 p
  simp only [FloerAnalysis.Cells.CurvePair.dartValue, Pi.add_apply] at h1 h2 ⊢
  linarith

/-- The opposite of a function lies between the generators in the other order. -/
theorem isDomainBetween_neg {x y : P.Generator} {f : P.Surface → ℤ}
    (hf : IsDomainBetween P x y f) : IsDomainBetween P y x (-f) := by
  rw [isDomainBetween_iff_hasDefect] at hf ⊢
  refine ⟨fun q hq r hr => by simp only [Pi.neg_apply, hf.1 q hq r hr], fun p => ?_⟩
  have h1 := hf.2 p
  simp only [FloerAnalysis.Cells.CurvePair.dartValue, Pi.neg_apply] at h1 ⊢
  linarith

/-- Half a function between a generator and itself, after an integer is taken away. -/
theorem isDomainBetween_half {x : P.Generator} {f : P.Surface → ℤ} {n : ℤ}
    (hf : IsDomainBetween P x x f)
    (hn : ∀ q ∈ offCurves (range ∘ P.lower) (range ∘ P.upper), (2 : ℤ) ∣ f q - n) :
    IsDomainBetween P x x fun q => (f q - n) / 2 := by
  rw [isDomainBetween_iff_hasDefect] at hf ⊢
  refine ⟨fun q hq r hr => by simp only [hf.1 q hq r hr], fun p => ?_⟩
  have h1 := hf.2 p
  have h := fun i : ZMod 4 => Int.mul_ediv_cancel'
    (hn _ ((Based.Cells.cellPair P).cornerPoint_mem_off (p, i)))
  simp only [FloerAnalysis.Cells.CurvePair.dartValue, sub_self] at h1 ⊢
  linarith [h 0, h 1, h 2, h 3]

variable {κ : P.Generator → P.Generator → (P.Surface → ℤ) → ℤˣ}

/-- A sign of domains is one on zero. -/
theorem domainSign_zero (hκ : IsDomainSign P κ) (x : P.Generator) : κ x x 0 = 1 := by
  have h := hκ.mul (isDomainBetween_zero x) (isDomainBetween_zero x)
  rw [add_zero] at h
  exact mul_eq_left.1 h.symm

/-- A sign of domains takes one value on a function and its opposite. -/
theorem domainSign_neg (hκ : IsDomainSign P κ) {x y : P.Generator} {f : P.Surface → ℤ}
    (hf : IsDomainBetween P x y f) : κ y x (-f) = κ x y f := by
  have h := hκ.mul hf (isDomainBetween_neg hf)
  rw [add_neg_cancel, domainSign_zero hκ] at h
  rw [← mul_right_inj (κ x y f), ← h, Int.units_mul_self]

/-- **One generator.**  On the functions between a generator and itself a sign of domains extends
to an additive sign of all functions off the circles, one on the constants. -/
theorem exists_character_at (hκ : IsDomainSign P κ) (x : P.Generator) :
    ∃ G : (↥(offCurves (range ∘ P.lower) (range ∘ P.upper)) → ℤ) → ℤˣ,
      (∀ f g, G (f + g) = G f * G g) ∧ (∀ n : ℤ, G (fun _ => n) = 1) ∧
      ∀ F, IsDomainBetween P x x F → κ x x F = G fun q => F q := by
  classical
  set U := offCurves (range ∘ P.lower) (range ∘ P.upper)
  let A : AddSubgroup (↥U → ℤ) :=
    { carrier := {f | ∃ F, IsDomainBetween P x x F ∧ (fun q : ↥U => F q) = f}
      add_mem' := by
        rintro _ _ ⟨F, hF, rfl⟩ ⟨F', hF', rfl⟩
        exact ⟨F + F', isDomainBetween_add hF hF', rfl⟩
      zero_mem' := ⟨0, isDomainBetween_zero x, rfl⟩
      neg_mem' := by
        rintro _ ⟨F, hF, rfl⟩
        exact ⟨-F, isDomainBetween_neg hF, rfl⟩ }
  choose FA hFA heA using fun f : A => f.2
  have hsame : ∀ (f : A) (F : P.Surface → ℤ), IsDomainBetween P x x F →
      (fun q : ↥U => F q) = f → κ x x F = κ x x (FA f) := fun f F hF he =>
    hκ.add_const 0 (hFA f) hF fun q hq =>
      (congrFun (he.trans (heA f).symm) ⟨q, hq⟩).trans (add_zero _).symm
  obtain ⟨G, hG, hG1, hGA, -⟩ := Signs.exists_common_extension A (⊥ : AddSubgroup (↥U → ℤ))
    (fun f => κ x x (FA f)) (fun _ => 1)
    (fun f g => by
      refine (hsame (f + g) _ (isDomainBetween_add (hFA f) (hFA g)) ?_).symm.trans
        (hκ.mul (hFA f) (hFA g))
      show (fun q : ↥U => FA f q) + (fun q : ↥U => FA g q) = _
      rw [heA f, heA g, AddSubgroup.coe_add])
    (fun _ _ => (one_mul 1).symm) fun f g n hn => by
      have hdvd : ∀ q ∈ U, (2 : ℤ) ∣ FA f q - n := fun q hq => by
        have := hn ⟨q, hq⟩
        rwa [AddSubgroup.mem_bot.1 g.2, ← heA f, Pi.zero_apply, sub_zero] at this
      have hH := isDomainBetween_half (hFA f) hdvd
      rw [hκ.add_const n (isDomainBetween_add hH hH) (hFA f) fun q hq => by
        have := Int.mul_ediv_cancel' (hdvd q hq)
        simp only [Pi.add_apply]
        linarith, hκ.mul hH hH, Int.units_mul_self]
  refine ⟨G, hG, hG1, fun F hF => ?_⟩
  exact (hsame ⟨_, F, hF, rfl⟩ F hF rfl).trans (hGA ⟨_, F, hF, rfl⟩).symm

/-- **The additive signs of a sign of domains.**  There is one additive sign of functions for each
set of generators joined by functions with their corners, which reads the sign of domains up to
signs of the generators. -/
theorem exists_characters_of_domainSign (hκ : IsDomainSign P κ) :
    ∃ (G : P.Generator → (P.Surface → ℤ) → ℤˣ) (k : P.Generator → ℤˣ),
      (∀ x f g, G x (f + g) = G x f * G x g) ∧
      (∀ x f g, EqOn f g (offCurves (range ∘ P.lower) (range ∘ P.upper)) → G x f = G x g) ∧
      (∀ x (c : ℤ), G x (fun _ => c) = 1) ∧
      (∀ x y f, (Based.Cells.cellPair P).IsRegionConstant f →
        (Based.Cells.cellPair P).HasDefect x.1 y.1 f → G x = G y) ∧
      ∀ x y F, IsDomainBetween P x y F → κ x y F = k x * k y * G x F := by
  classical
  set U := offCurves (range ∘ P.lower) (range ∘ P.upper)
  choose Γ hΓ hΓ1 hΓread using exists_character_at hκ
  let s : Setoid P.Generator :=
    ⟨fun x y => ∃ F, IsDomainBetween P x y F, fun x => ⟨0, isDomainBetween_zero x⟩,
      fun ⟨F, hF⟩ => ⟨-F, isDomainBetween_neg hF⟩,
      fun ⟨F, hF⟩ ⟨F', hF'⟩ => ⟨F + F', isDomainBetween_add hF hF'⟩⟩
  let rep : P.Generator → P.Generator := fun x => (Quotient.mk s x).out
  have hrep : ∀ x, ∃ F, IsDomainBetween P (rep x) x F := fun x => Quotient.mk_out (s := s) x
  choose D hD using hrep
  have heq : ∀ {x y : P.Generator} {F : P.Surface → ℤ}, IsDomainBetween P x y F → rep x = rep y :=
    fun {x y F} hF => congrArg Quotient.out (Quotient.sound (s := s) ⟨F, hF⟩)
  refine ⟨fun x f => Γ (rep x) fun q => f q,
    fun x => κ (rep x) x (D x) * Γ (rep x) fun q => D x q,
    fun x f g => hΓ _ _ _, fun x f g h => congrArg (Γ _) (funext fun q => h q.2),
    fun x c => hΓ1 _ c, fun x y f hf hd => ?_, fun x y F hF => ?_⟩
  · exact congrArg (fun r (f : P.Surface → ℤ) => Γ r fun q => f q)
      (heq (isDomainBetween_iff_hasDefect.2 ⟨hf, hd⟩))
  have hneg : ∀ (r : P.Generator) (f : ↥U → ℤ), Γ r (-f) = Γ r f := fun r f => by
    have e := hΓ r (-f) f
    rw [neg_add_cancel, show (0 : ↥U → ℤ) = fun _ => (0 : ℤ) from rfl, hΓ1] at e
    rw [← mul_right_inj (Γ r (-f)), Int.units_mul_self, e]
  -- close `F` to a loop at the representative
  have key : ∀ (r : P.Generator) (E E' : P.Surface → ℤ), IsDomainBetween P r x E →
      IsDomainBetween P r y E' → κ x y F = κ r x E * κ r y E' *
        (Γ r (fun q => E q) * Γ r (fun q => F q) * Γ r fun q => E' q) := by
    intro r E E' hE hE'
    have hloop := hΓread r _
      (isDomainBetween_add (isDomainBetween_add hE hF) (isDomainBetween_neg hE'))
    rw [hκ.mul (isDomainBetween_add hE hF) (isDomainBetween_neg hE'), hκ.mul hE hF,
      domainSign_neg hκ hE', show (fun q : ↥U => (E + F + -E') q) =
      (fun q : ↥U => E q) + (fun q : ↥U => F q) + -(fun q : ↥U => E' q) from rfl, hΓ, hΓ,
      hneg] at hloop
    rw [← hloop]
    calc κ x y F = κ r x E * κ r x E * (κ r y E' * κ r y E') * κ x y F := by
          simp [Int.units_mul_self]
      _ = _ := by ac_rfl
  have h := key (rep y) (D x) (D y) (heq hF ▸ hD x) (hD y)
  rw [← heq hF] at h
  rw [h]
  beta_reduce
  rw [← heq hF]
  ac_rfl

/-- **The additive signs of two systems.**  Two systems of a based diagram differ by one additive
sign of functions for each set of generators joined by functions with their corners, up to signs
of the generators, at all classes of discs off the basepoints, and at all classes when there are
two circles in each family. -/
theorem exists_systemCharacters {A : AnalyticData P} (o o₀ : Systems A) :
    ∃ (G : P.Generator → (P.Surface → ℤ) → ℤˣ) (k : P.Generator → ℤˣ),
      (∀ x f g, G x (f + g) = G x f * G x g) ∧
      (∀ x f g, EqOn f g (offCurves (range ∘ P.lower) (range ∘ P.upper)) → G x f = G x g) ∧
      (∀ x (c : ℤ), G x (fun _ => c) = 1) ∧
      (∀ x y f, (Based.Cells.cellPair P).IsRegionConstant f →
        (Based.Cells.cellPair P).HasDefect x.1 y.1 f → G x = G y) ∧
      ∀ (x y : P.Generator) (φ : WhitneyClass (torus (range ∘ P.lower)) (torus (range ∘ P.upper))
          (x : SymmetricProductSpace P.Surface P.d) y) (F : P.Surface → ℤ),
        IsDomain (range ∘ P.lower) (range ∘ P.upper) φ F →
        2 ≤ P.d ∨ OneCircle.HasAvoidingRep (range P.w) φ →
        HasSignRatio (x := x) (y := y) o o₀ φ (k x * k y * G x F) := by
  obtain ⟨χ, hχ, hratio⟩ := exists_classSign o o₀
  suffices h : ∃ κ, IsDomainSign P κ ∧ ∀ (x y : P.Generator)
      (φ : WhitneyClass (torus (range ∘ P.lower)) (torus (range ∘ P.upper))
        (x : SymmetricProductSpace P.Surface P.d) y) (F : P.Surface → ℤ),
      IsDomain (range ∘ P.lower) (range ∘ P.upper) φ F →
      2 ≤ P.d ∨ OneCircle.HasAvoidingRep (range P.w) φ → χ φ = κ x y F by
    obtain ⟨κ, hκ, hread⟩ := h
    obtain ⟨G, k, hG, hGeq, hG1, hrel, hk⟩ := exists_characters_of_domainSign hκ
    exact ⟨G, k, hG, hGeq, hG1, hrel, fun x y φ F hF hor =>
      hk x y F (isDomainBetween_of_isDomain hF) ▸ hread x y φ F hF hor ▸ hratio x y φ⟩
  by_cases hd : 2 ≤ P.d
  · obtain ⟨κ, hκ, hread⟩ := exists_isDomainSign_of_two_le hd hχ
    exact ⟨κ, hκ, fun x y φ F hF _ => hread φ F hF⟩
  · obtain ⟨κ, hκ, hread⟩ := hasDomainSigns P χ hχ
    refine ⟨κ, hκ, fun x y φ F hF hor => ?_⟩
    obtain ⟨⟨u, hu⟩, rfl, hav⟩ := hor.resolve_left hd
    exact hread u hu F hF fun z m => hav z _ (mem_range_self m)

/-- The discs of hat classes avoid the basepoints. -/
theorem hasAvoidingRep_of_isHatClass {A : AnalyticData P}
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
    (hJ : A.IsPath J) {x y : P.Generator}
    {φ : WhitneyClass (torus (range ∘ P.lower)) (torus (range ∘ P.upper))
      (x : SymmetricProductSpace P.Surface P.d) y} (hφ : IsHatClass P x y φ)
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace P.Surface P.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin P.d → ℂ) J (torus (range ∘ P.lower))
      (torus (range ∘ P.upper)) x.1 y.1 φ) :
    OneCircle.HasAvoidingRep (range P.w) φ := by
  obtain ⟨W, -, hwW, -, hW⟩ := A.exists_avoid_basepoints
  obtain ⟨-, hdisk, hcls, -⟩ := id hu
  refine ⟨⟨u, hdisk⟩, hcls, fun z w hw hmem => ?_⟩
  obtain ⟨m, rfl⟩ := hw
  obtain ⟨q, hq⟩ := mk_surjective (u z)
  obtain ⟨j, hj⟩ := mem_points_mk.1 (hq.symm ▸ hmem)
  exact hW J hJ x.1 y.1 φ hφ.2 u hu z q hq j (hj ▸ hwW m)

/-- **The signs of the counted discs.**  The additive signs of two systems read the signs of all
orbits of discs of hat classes from their domains. -/
theorem exists_diskSign_characters {A : AnalyticData P} (o o₀ : Systems A) :
    ∃ (G : P.Generator → (P.Surface → ℤ) → ℤˣ) (k : P.Generator → ℤˣ),
      (∀ x f g, G x (f + g) = G x f * G x g) ∧
      (∀ x f g, EqOn f g (offCurves (range ∘ P.lower) (range ∘ P.upper)) → G x f = G x g) ∧
      (∀ x (c : ℤ), G x (fun _ => c) = 1) ∧
      (∀ x y f, (Based.Cells.cellPair P).IsRegionConstant f →
        (Based.Cells.cellPair P).HasDefect x.1 y.1 f → G x = G y) ∧
      ∀ J, A.IsPath J → ∀ (x y : P.Generator)
        (φ : WhitneyClass (torus (range ∘ P.lower)) (torus (range ∘ P.upper))
          (x : SymmetricProductSpace P.Surface P.d) y) (F : P.Surface → ℤ),
        IsDomain (range ∘ P.lower) (range ∘ P.upper) φ F → IsHatClass P x y φ →
        ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) J (torus (range ∘ P.lower))
            (torus (range ∘ P.upper)) x.1 y.1 φ,
          o₀.diskSign (x := x) (y := y) J φ O =
            (k x * k y * G x F : ℤˣ) * o.diskSign (x := x) (y := y) J φ O := by
  obtain ⟨G, k, hG, hGeq, hG1, hrel, hk⟩ := exists_systemCharacters o o₀
  refine ⟨G, k, hG, hGeq, hG1, hrel, fun J hJ x y φ F hF hφ O hO => ?_⟩
  obtain ⟨u, hu, -⟩ := hO
  exact Signs.diskSign_eq_mul_of_hasSignRatio
    (hk x y φ F hF (Or.inr (hasAvoidingRep_of_isHatClass hJ hφ hu))) J O

end FarFloer.Sutured

end
