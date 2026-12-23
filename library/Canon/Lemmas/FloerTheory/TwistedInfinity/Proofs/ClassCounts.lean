/-
Lemmas only: the signed twisted matrix from the signed counts of the classes.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Isomorphisms
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Continuation

/-!
# Signed twisted matrices and classes of discs

The weight of a disc depends on its class only, so the signed differential with twisted coefficients
is determined by the signed counts of the classes of index one.  When the generators and the classes
of two diagrams correspond over a map of their surfaces, with the same signed counts for two systems
of orientations at two paths, the two differentials are one up to the names of the generators.

## Main definitions

* `FloerTheory.TwistedInfinity.ClassCorrespondence D D' σ`: such a correspondence.
* `FloerTheory.TwistedInfinity.ClassCorrespondence.HasSameCounts c G J J' os os'`: the signed counts
  agree.

## Main results

* `FloerTheory.TwistedInfinity.signedTwistedMatrix_apply_eq`: equal counts give equal entries.
* `FloerTheory.TwistedInfinity.ClassCorrespondence.HasSameCounts.hasOneLine_iff`: one line.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.FlavourLevels (IsClassClosed HasStrongDomainAntichain PlusPath)
open FloerAnalysis.Weighted (weight)
open scoped Manifold

noncomputable section

namespace FloerTheory.TwistedInfinity

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- A sum over the discs of a class of index one is a sum over its orbits. -/
theorem finsum_disc_eq {x y : Gen α β} {φ : Cls α β x y}
    (hφ : IsMaslovIndex (range ∘ α) (range ∘ β) φ 1)
    (f : Cls α β x y → Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d) → ℤ) :
    ∑ᶠ t : {t : Disc α β J x y // t.1.1 = φ}, f t.1.1.1 t.1.2.1 =
      ∑ᶠ O ∈ Orbits α β J φ, f φ O := by
  rw [← finsum_set_coe_eq_finsum_mem]
  let e : {t : Disc α β J x y // t.1.1 = φ} ≃ ↥(Orbits α β J φ) :=
    { toFun := fun t => ⟨t.1.2.1, by
        obtain ⟨⟨_, O⟩, rfl⟩ := t
        exact O.2⟩
      invFun := fun O => ⟨⟨⟨φ, hφ⟩, O⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨_, _⟩, _⟩, rfl⟩
        rfl
      right_inv := fun _ => rfl }
  exact finsum_eq_of_bijective e e.bijective fun t => congrArg (f · t.1.2.1) t.2

variable {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d' : ℕ} {α' β' : Fin d' → Circle → S'}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))}
  {os : CoherentOrientation 𝒥 (torus (range ∘ α)) (torus (range ∘ β))}
  {os' : CoherentOrientation 𝒥' (torus (range ∘ α')) (torus (range ∘ β'))}
  {R : Type*} [CommRing R] {l : ℕ} {q : Fin l → S} {q' : Fin l → S'}

/-- **Equal signed counts of the classes give equal entries.** -/
theorem signedTwistedMatrix_apply_eq (u : Fin l → R) {G : Set (Gen α β)} {G' : Set (Gen α' β')}
    {x y : G} {x' y' : G'} (cls : Cls α β x.1 y.1 ≃ Cls α' β' x'.1 y'.1)
    (hμ : ∀ φ, IsMaslovIndex (range ∘ α') (range ∘ β') (cls φ) 1 ↔
      IsMaslovIndex (range ∘ α) (range ∘ β) φ 1)
    (hq : ∀ φ, exponent α' β' q' (cls φ) = exponent α β q φ)
    (hfin : Finite (Disc α β J x.1 y.1)) (hfin' : Finite (Disc α' β' J' x'.1 y'.1))
    (hcount : ∀ φ, IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 →
      ∑ᶠ O ∈ Orbits α' β' J' (cls φ), os'.diskSign (x := x'.1) (y := y'.1) J' (cls φ) O =
        ∑ᶠ O ∈ Orbits α β J φ, os.diskSign (x := x.1) (y := y.1) J φ O) :
    signedTwistedMatrix os' J' q' u G' y' x' = signedTwistedMatrix os J q u G y x := by
  have := Fintype.ofFinite (Disc α β J x.1 y.1)
  have := Fintype.ofFinite (Disc α' β' J' x'.1 y'.1)
  rw [signedTwistedMatrix, signedTwistedMatrix, Matrix.of_apply, Matrix.of_apply,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  refine (sum_mul_eq_of_fibres (fun t : Disc α' β' J' x'.1 y'.1 =>
      os'.diskSign (x := x'.1) (y := y'.1) J' t.1.1 t.2.1) (fun t : Disc α β J x.1 y.1 =>
    os.diskSign (x := x.1) (y := y.1) J t.1.1 t.2.1) (fun t => t.1.1) (fun t => cls t.1.1)
    (fun ψ => weight u (exponent α' β' q' ψ)) fun ψ => ?_).trans
      (Finset.sum_congr rfl fun t _ => congrArg (_ * weight u ·) (hq t.1.1))
  obtain ⟨φ, rfl⟩ := cls.surjective ψ
  by_cases hφ : IsMaslovIndex (range ∘ α) (range ∘ β) φ 1
  · refine (finsum_disc_eq ((hμ φ).2 hφ) (os'.diskSign (x := x'.1) (y := y'.1) J')).trans
      ((hcount φ hφ).trans
        ((finsum_disc_eq hφ (os.diskSign (x := x.1) (y := y.1) J)).symm.trans ?_))
    exact finsum_eq_of_bijective (Equiv.subtypeEquivRight fun t => cls.injective.eq_iff.symm)
      (Equiv.bijective _) fun _ => rfl
  · have h : IsEmpty {t : Disc α β J x.1 y.1 // cls t.1.1 = cls φ} :=
      ⟨fun t => hφ (cls.injective t.2 ▸ t.1.1.2)⟩
    have h' : IsEmpty {t : Disc α' β' J' x'.1 y'.1 // t.1.1 = cls φ} :=
      ⟨fun t => hφ ((hμ φ).1 (t.2 ▸ t.1.1.2))⟩
    exact (@finsum_of_isEmpty _ _ _ h' _).trans (@finsum_of_isEmpty _ _ _ h _).symm

end

/-- A correspondence of the generators and the classes of discs of two diagrams over a map of their
surfaces. -/
structure ClassCorrespondence (D D' : PointedDiagram) (σ : D.Surface → D'.Surface) where
  /-- The map of generators. -/
  gen : D.Generator ≃ D'.Generator
  /-- The map of classes. -/
  cls (x y : D.Generator) : Cls D.lower D.upper x y ≃ Cls D'.lower D'.upper (gen x) (gen y)
  /-- The classes keep their Maslov index. -/
  isMaslovIndex_iff {x y : D.Generator} (φ : Cls D.lower D.upper x y) (μ : ℤ) :
    IsMaslovIndex (range ∘ D'.lower) (range ∘ D'.upper) (cls x y φ) μ ↔
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ
  /-- The classes keep their multiplicities. -/
  isClassMultiplicity_iff {x y : D.Generator} (φ : Cls D.lower D.upper x y) (p : D.Surface)
    (n : ℤ) : IsClassMultiplicity (range ∘ D'.lower) (range ∘ D'.upper) (σ p) (cls x y φ) n ↔
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n
  /-- The map of surfaces is onto. -/
  surjective : Surjective σ
  /-- The circles correspond. -/
  mem_offCurves_iff (p : D.Surface) : σ p ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper) ↔
    p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)

namespace ClassCorrespondence

variable {D D' : PointedDiagram} {σ : D.Surface → D'.Surface} (c : ClassCorrespondence D D' σ)
  {G : Set D.Generator} {G' : Set D'.Generator} (hG : ∀ x, x ∈ G ↔ c.gen x ∈ G')

include hG

/-- The image of a set closed under classes is closed. -/
theorem isClassClosed (h : IsClassClosed D G) : IsClassClosed D' G' := fun x' y' ⟨φ'⟩ => by
  obtain ⟨x, rfl⟩ := c.gen.surjective x'
  obtain ⟨y, rfl⟩ := c.gen.surjective y'
  rw [← hG, ← hG]
  exact h x y ⟨(c.cls x y).symm φ'⟩

/-- The image of a set with a strong antichain has one. -/
theorem hasStrongDomainAntichain (h : HasStrongDomainAntichain D G) :
    HasStrongDomainAntichain D' G' := by
  intro x' hx y' hy φ' ψ' f' g' μ hφ hψ hf hg hle q hq
  obtain ⟨x, rfl⟩ := c.gen.surjective x'
  obtain ⟨y, rfl⟩ := c.gen.surjective y'
  obtain ⟨φ, rfl⟩ := (c.cls x y).surjective φ'
  obtain ⟨ψ, rfl⟩ := (c.cls x y).surjective ψ'
  obtain ⟨p, rfl⟩ := c.surjective q
  have hdom {χ : Cls D.lower D.upper x y} {f : D'.Surface → ℤ}
      (hf : IsDomain (range ∘ D'.lower) (range ∘ D'.upper) (c.cls x y χ) f) :
      IsDomain (range ∘ D.lower) (range ∘ D.upper) χ (f ∘ σ) := fun p hp n =>
    (c.isClassMultiplicity_iff χ p n).symm.trans (hf _ ((c.mem_offCurves_iff p).2 hp) n)
  exact h x ((hG x).2 hx) y ((hG y).2 hy) φ ψ _ _ μ ((c.isMaslovIndex_iff φ μ).1 hφ)
    ((c.isMaslovIndex_iff ψ μ).1 hψ) (hdom hf) (hdom hg)
    (fun p hp => hle _ ((c.mem_offCurves_iff p).2 hp)) p ((c.mem_offCurves_iff p).1 hq)

omit hG

/-- The classes of index one between generators of a set have the signed counts of those that
correspond to them, for two systems at two paths. -/
def HasSameCounts (G : Set D.Generator) (J : PlusPath D) (J' : PlusPath D') (os : TamedSystem D)
    (os' : TamedSystem D') : Prop :=
  ∀ x ∈ G, ∀ y ∈ G, ∀ φ : Cls D.lower D.upper x y,
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∑ᶠ O ∈ Orbits D'.lower D'.upper J' (c.cls x y φ),
          os'.diskSign (x := c.gen x) (y := c.gen y) J' (c.cls x y φ) O =
        ∑ᶠ O ∈ Orbits D.lower D.upper J φ, os.diskSign (x := x) (y := y) J φ O

variable {c}

/-- **One line along a correspondence** with the same signed counts. -/
theorem HasSameCounts.hasOneLine_iff {R : Type*} [CommRing R] {l : ℕ} {q : Fin l → D.Surface}
    {u : Fin l → R} {J : PlusPath D} {J' : PlusPath D'} {os : TamedSystem D} {os' : TamedSystem D'}
    (h : c.HasSameCounts G J J' os os') (hG : ∀ x, x ∈ G ↔ c.gen x ∈ G')
    (hfin : ∀ x y : G, Finite (Disc D.lower D.upper J x.1 y.1))
    (hfin' : ∀ x y : G', Finite (Disc D'.lower D'.upper J' x.1 y.1)) {χ : R →+* ℤ} [Fintype G]
    [Fintype G'] : HasOneLine χ (signedTwistedMatrix os' J' (σ ∘ q) u G') ↔
      HasOneLine χ (signedTwistedMatrix os J q u G) := by
  have key (y x : G) : signedTwistedMatrix os' J' (σ ∘ q) u G' (c.gen.subtypeEquiv hG y)
      (c.gen.subtypeEquiv hG x) = signedTwistedMatrix os J q u G y x :=
    signedTwistedMatrix_apply_eq u (c.cls x.1 y.1) (fun φ => c.isMaslovIndex_iff φ 1)
      (fun φ => congrArg exponentOf (funext fun i => funext fun n =>
        propext (c.isClassMultiplicity_iff φ (q i) n))) (hfin x y) (hfin' _ _) (h x.1 x.2 y.1 y.2)
  exact ⟨fun h => h.of_equiv (c.gen.subtypeEquiv hG).symm fun y x => by
    rw [← key, Equiv.apply_symm_apply, Equiv.apply_symm_apply], fun h => h.of_equiv _ key⟩

end ClassCorrespondence

end FloerTheory.TwistedInfinity

end
