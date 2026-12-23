/-
Equivalence classes of systems of orientations of a diagram.
-/
import Canon.Lemmas.FurtherTheory.OrientationSystems.Ratio
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Diagram
import Canon.Lemmas.FloerAnalysis.Orientation.Twist

/-!
# The systems of orientations of a diagram

On a diagram of positive genus a system of orientations can be changed by any sign of the periodic
domains that multiplies and by any signs of the generators.  So a system is determined by its
sections over a complete set of paths and over periodic classes that form a basis, which can be
prescribed, and on joined generators there are as many equivalence classes as signs of a basis,
`2 ^ b` for a basis of `b` domains: Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, Definition 3.12 and §4.2.4.

## Main definitions

* `FurtherTheory.OrientationSystems.IsPeriodicBasis D P`: the domains `P` are a basis of the
  periodic domains.

## Main results

* `FurtherTheory.OrientationSystems.areEquivalent_iff_ratio`: equivalent systems agree over every
  class from a generator to itself.
* `FurtherTheory.OrientationSystems.exists_orientations_on_complete_paths`: sections over a
  complete set of paths and a basis are those of one system.
* `FurtherTheory.OrientationSystems.card_quot_areEquivalent`: there are `2 ^ b` classes.
* `FurtherTheory.OrientationSystems.not_exists_opposite`: the opposite signs are not coherent.
-/

open Set HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis FloerAnalysis.Orientation Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.OrientationSystems

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D : AnalyticDiagram o}

variable (D) in
/-- The periodic domains `P i` are a *basis*: off the curves every periodic domain is an integral
combination of them in exactly one way. -/
def IsPeriodicBasis {b : ℕ} (P : Fin b → D.Surface → ℤ) : Prop :=
  (∀ i, IsPeriodic D (P i)) ∧ ∀ f, IsPeriodic D f →
    ∃! n : Fin b → ℤ, ∀ p ∈ offDiagram D, f p = ∑ i, n i * P i p

variable (hg : 0 < D.genus) {x y : D.Generator} {G : Set D.Generator}
include hg

/-- The ratios of three systems. -/
theorem ratio_mul_ratio (or or₂ or₃ : D.Orientations) (φ : DiskClass D x y) :
    ratio or or₂ φ * ratio or₂ or₃ φ = ratio or or₃ φ := by
  refine (ratio_eq hg fun J r hJ hr b hb => ?_).symm
  rw [hasSignRatio_ratio hg or₂ or₃ φ J r hJ hr b hb, hasSignRatio_ratio hg or or₂ φ J r hJ hr b hb,
    ← mul_assoc, ← Units.val_mul, mul_comm (ratio or₂ or₃ φ)]

/-- A system has ratio one to itself. -/
theorem ratio_self (or : D.Orientations) (φ : DiskClass D x y) : ratio or or φ = 1 :=
  ratio_eq hg fun _ _ _ _ _ _ => by rw [Units.val_one, one_mul]

/-- The ratio of two systems does not depend on their order. -/
theorem ratio_comm (or or₂ : D.Orientations) (φ : DiskClass D x y) :
    ratio or or₂ φ = ratio or₂ or φ :=
  mul_right_cancel ((ratio_mul_ratio hg or or₂ or φ).trans
    ((ratio_self hg or φ).trans (Int.units_mul_self _).symm))

/-- **Equivalent systems** are those that agree over every class from a generator to itself. -/
theorem areEquivalent_iff_ratio {or or₂ : D.Orientations} :
    D.AreEquivalent or or₂ G ↔ ∀ x ∈ G, ∀ φ : DiskClass D x x, ratio or or₂ φ = 1 := by
  refine ⟨fun h x hx φ => ?_, fun h x hx φ J r b _ hJ hr hb => ?_⟩
  · obtain ⟨f, hf⟩ := exists_isDomain φ
    obtain ⟨ψ, c, hψ, hψd⟩ := exists_class_of_isPeriodicDomain hg x (isPeriodic_sub hf)
    rw [ratio_eq_of_isDomain hg φ hf hψd (c := f D.basepoint - c) fun p _ => by ring]
    obtain ⟨J, r, b, hJ, hr, hb⟩ := exists_framed_operator D hg ψ
    exact ratio_eq_of_sign hg hJ hr hb (by
      rw [Units.val_one, one_mul, h x hx ψ J r b hψ hJ hr hb])
  · have e := hasSignRatio_ratio hg or or₂ φ J r hJ hr b hb
    rw [h x hx φ, Units.val_one, one_mul] at e
    exact e.symm

/-- **Change by a sign of the periodic domains** that multiplies: a class whose domain is periodic
up to a constant has that ratio. -/
theorem exists_orientations_of_character (or : D.Orientations) (g : (D.Surface → ℤ) → ℤˣ)
    (hmul : ∀ P Q, IsPeriodic D P → IsPeriodic D Q → g (P + Q) = g P * g Q)
    (hcongr : ∀ P Q, IsPeriodic D P → IsPeriodic D Q → EqOn P Q (offDiagram D) → g P = g Q) :
    ∃ or₂ : D.Orientations, ∀ ⦃x y : D.Generator⦄ (φ : DiskClass D x y) (f : D.Surface → ℤ) (c : ℤ),
      IsPeriodic D f → IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (fun p => f p + c) →
        ratio or or₂ φ = g f := by
  obtain ⟨χ, hglue, hsphere, hχ⟩ := exists_class_character D g hmul fun P Q hP hQ h =>
    hcongr P Q hP hQ (by rwa [offDiagram, offCurves_eq_diff])
  refine ⟨twist or χ hglue hsphere, fun x y φ f c hf hφ => ?_⟩
  rw [← hχ φ _ f c hφ hf fun _ _ => rfl]
  exact ratio_eq hg fun _ _ _ _ _ _ => rfl

/-- **Change by signs of the generators.** -/
theorem exists_orientations_of_signs (or : D.Orientations) (σ : D.Generator → ℤˣ) :
    ∃ or₂ : D.Orientations, ∀ ⦃x y : D.Generator⦄ (φ : DiskClass D x y),
      ratio or or₂ φ = σ x * σ y :=
  ⟨twist or (fun x y _ => σ x * σ y)
      (fun x y z _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by
        rw [mul_assoc, ← mul_assoc (σ y), Int.units_mul_self, one_mul])
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ => ratio_eq hg fun _ _ _ _ _ _ => rfl⟩

section Basis

variable {b : ℕ} {P : Fin b → D.Surface → ℤ} (hP : IsPeriodicBasis D P)
include hP

/-- Signs of a basis give a system whose ratio to a given one is their product over each
combination of the basis. -/
theorem exists_orientations_prod (or : D.Orientations) (e : Fin b → ℤˣ) :
    ∃ or₂ : D.Orientations, ∀ ⦃x : D.Generator⦄ (φ : DiskClass D x x) (m : Fin b → ℤ) (c : ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (fun p => ∑ i, m i * P i p + c) →
        ratio or or₂ φ = ∏ i, e i ^ m i := by
  classical
  choose n hn hu using fun f : {f : D.Surface → ℤ // IsPeriodic D f} => hP.2 f f.2
  let g : (D.Surface → ℤ) → ℤˣ := fun f => if h : IsPeriodic D f then ∏ i, e i ^ n ⟨f, h⟩ i else 1
  have hgn : ∀ (f : D.Surface → ℤ) (_ : IsPeriodic D f) (m : Fin b → ℤ),
      (∀ p ∈ offDiagram D, f p = ∑ i, m i * P i p) → g f = ∏ i, e i ^ m i := fun f hf m hm => by
    simp only [g, dif_pos hf, hu ⟨f, hf⟩ m hm]
  have hadd : ∀ f h, IsPeriodic D f → IsPeriodic D h → IsPeriodic D (f + h) := fun f h hf hh =>
    IsPeriodicDomain.add (hf.mono (empty_subset _)) (hh.mono (empty_subset _))
      fun y hy => by rw [hf.2.1 y hy, hh.2.1 y hy, add_zero]
  obtain ⟨or₂, h⟩ := exists_orientations_of_character hg or g
    (fun f h hf hh => by
      rw [hgn _ (hadd f h hf hh) (n ⟨f, hf⟩ + n ⟨h, hh⟩) fun p hp => by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact congrArg₂ _ (hn ⟨f, hf⟩ p hp) (hn ⟨h, hh⟩ p hp),
        hgn f hf _ (hn ⟨f, hf⟩), hgn h hh _ (hn ⟨h, hh⟩), ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => zpow_add _ _ _)
    fun f h hf hh he => by
      rw [hgn f hf _ fun p hp => (he hp).trans (hn ⟨h, hh⟩ p hp), hgn h hh _ (hn ⟨h, hh⟩)]
  refine ⟨or₂, fun x φ m c hφ => ?_⟩
  have h0 : ∀ i, P i D.basepoint = 0 := fun i => (hP.1 i).2.1 _ rfl
  have hs : IsPeriodic D fun p => ∑ i, m i * P i p := by
    have := isPeriodic_sub hφ
    simpa only [h0, mul_zero, Finset.sum_const_zero, zero_add, add_sub_cancel_right] using this
  rw [h φ _ c hs hφ, hgn _ hs m fun _ _ => rfl]

/-- **Every choice of signs of a basis is a ratio** to a given system. -/
theorem exists_orientations_of_basis (or : D.Orientations) (e : Fin b → ℤˣ) :
    ∃ or₂ : D.Orientations, ∀ ⦃x : D.Generator⦄ (φ : DiskClass D x x) (i : Fin b) (c : ℤ),
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ (fun p => P i p + c) →
        ratio or or₂ φ = e i := by
  obtain ⟨or₂, h⟩ := exists_orientations_prod hg hP or e
  refine ⟨or₂, fun x φ i c hφ => ?_⟩
  rw [h φ (Pi.single i 1) c (by simpa [Pi.single_apply] using hφ),
    Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
      fun hi => absurd (Finset.mem_univ i) hi, Pi.single_eq_same, zpow_one]

/-- Two systems that agree over classes at one generator whose domains form a basis agree over
every class there. -/
theorem ratio_eq_one_of_basis {or or₂ : D.Orientations} {φ : Fin b → DiskClass D x x}
    {c : Fin b → ℤ}
    (hφ : ∀ i, IsDomain (range ∘ D.lower) (range ∘ D.upper) (φ i) fun p => P i p + c i)
    (h : ∀ i, ratio or or₂ (φ i) = 1) (ψ : DiskClass D x x) : ratio or or₂ ψ = 1 := by
  -- the classes over which the systems agree give a subgroup of domains
  let H : AddSubgroup (D.Surface → ℤ) :=
    { carrier := {f | ∃ (χ : DiskClass D x x) (c : ℤ),
        IsDomain (range ∘ D.lower) (range ∘ D.upper) χ (fun p => f p + c) ∧ ratio or or₂ χ = 1}
      zero_mem' := ⟨juxtapose (φ := ψ) (exists_inverse hg ψ).choose, 0, by
          obtain ⟨f, hf⟩ := exists_isDomain ψ
          convert isDomain_juxtapose x.2 x.2 x.2 hf ((exists_inverse hg ψ).choose_spec.1 f hf)
            using 1
          funext p
          simp, by
        rw [ratio_juxtapose hg, (exists_inverse hg ψ).choose_spec.2, Int.units_mul_self]⟩
      add_mem' := by
        rintro f h ⟨χ, c, hχ, e⟩ ⟨χ', c', hχ', e'⟩
        refine ⟨juxtapose χ χ', c + c', ?_, by rw [ratio_juxtapose hg, e, e', one_mul]⟩
        have h0 := isDomain_juxtapose x.2 x.2 x.2 hχ hχ'
        convert h0 using 1
        funext p
        simp only [Pi.add_apply]
        ring
      neg_mem' := by
        rintro f ⟨χ, c, hχ, e⟩
        obtain ⟨χ', hχ', he⟩ := exists_inverse hg χ
        refine ⟨χ', -c, ?_, (he or or₂).trans e⟩
        convert hχ' _ hχ using 1
        funext p
        simp only [Pi.neg_apply]
        ring }
  obtain ⟨f, hf⟩ := exists_isDomain ψ
  obtain ⟨n, hn, -⟩ := hP.2 _ (isPeriodic_sub hf)
  obtain ⟨χ, k, hχ, e⟩ : ∑ i, n i • P i ∈ H :=
    sum_mem fun i _ => H.zsmul_mem ⟨φ i, c i, hφ i, h i⟩ (n i)
  rw [ratio_eq_of_isDomain hg ψ hf hχ (c := f D.basepoint - k) fun p hp => ?_, e]
  have := hn p hp
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- **The ratio over a combination of a basis** is the product of the ratios over the basis. -/
theorem ratio_eq_prod {or or₂ : D.Orientations} {φ : Fin b → DiskClass D x x} {c : Fin b → ℤ}
    (hφ : ∀ i, IsDomain (range ∘ D.lower) (range ∘ D.upper) (φ i) fun p => P i p + c i)
    {ψ : DiskClass D x x} {m : Fin b → ℤ} {k : ℤ}
    (hψ : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ fun p => ∑ i, m i * P i p + k) :
    ratio or or₂ ψ = ∏ i, ratio or or₂ (φ i) ^ m i := by
  obtain ⟨or₃, h⟩ := exists_orientations_prod hg hP or fun i => ratio or or₂ (φ i)
  rw [← h ψ m k hψ, ← ratio_mul_ratio hg or or₂ or₃,
    ratio_eq_one_of_basis (or := or₂) (or₂ := or₃) hg hP hφ (fun i => ?_) ψ, mul_one]
  have e := h (φ i) (Pi.single i 1) (c i) (by simpa [Pi.single_apply] using hφ i)
  rw [Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zpow_zero])
      fun hi => absurd (Finset.mem_univ i) hi, Pi.single_eq_same, zpow_one,
    ← ratio_mul_ratio hg or or₂ or₃] at e
  exact mul_eq_left.1 e

/-- **Equivalence is seen at one generator on a basis**, when the generators are joined. -/
theorem areEquivalent_iff_of_basis {or or₂ : D.Orientations} (hx : x ∈ G)
    (hjoin : ∀ y ∈ G, Nonempty (DiskClass D x y)) {φ : Fin b → DiskClass D x x} {c : Fin b → ℤ}
    (hφ : ∀ i, IsDomain (range ∘ D.lower) (range ∘ D.upper) (φ i) fun p => P i p + c i) :
    D.AreEquivalent or or₂ G ↔ ∀ i, ratio or or₂ (φ i) = 1 := by
  rw [areEquivalent_iff_ratio hg]
  refine ⟨fun h i => h x hx (φ i), fun h y hy ψ => ?_⟩
  obtain ⟨η⟩ := hjoin y hy
  have e := ratio_eq_one_of_basis hg hP hφ h
    (juxtapose (juxtapose η ψ) (exists_inverse hg η).choose)
  rwa [ratio_juxtapose hg, ratio_juxtapose hg, (exists_inverse hg η).choose_spec.2,
    mul_right_comm, Int.units_mul_self, one_mul] at e

/-- **There are `2 ^ b` classes of systems** on joined generators, for a basis of `b` periodic
domains. -/
theorem card_quot_areEquivalent (hG : G.Nonempty)
    (hjoin : ∀ x ∈ G, ∀ y ∈ G, Nonempty (DiskClass D x y)) :
    Nat.card (Quot fun or or₂ : D.Orientations => D.AreEquivalent or or₂ G) = 2 ^ b := by
  obtain ⟨x, hx⟩ := hG
  obtain ⟨or₀⟩ := D.nonempty_orientations
  choose φ c _ hφ using fun i => exists_class_of_isPeriodicDomain hg x (hP.1 i)
  have key : ∀ or or₂ : D.Orientations, D.AreEquivalent or or₂ G ↔
      (fun i => ratio or₀ or (φ i)) = fun i => ratio or₀ or₂ (φ i) := fun or or₂ => by
    rw [areEquivalent_iff_of_basis hg hP hx (hjoin x hx) hφ, funext_iff]
    refine forall_congr' fun i => ?_
    rw [← ratio_mul_ratio hg or₀ or or₂ (φ i)]
    exact (mul_eq_left (a := ratio or₀ or (φ i))).symm.trans eq_comm
  refine (Nat.card_congr (Equiv.ofBijective (Quot.lift (fun or i => ratio or₀ or (φ i))
    fun or or₂ h => (key or or₂).1 h) ⟨?_, fun e => ?_⟩)).trans ?_
  · rintro ⟨or⟩ ⟨or₂⟩ h
    exact Quot.sound ((key or or₂).2 h)
  · obtain ⟨or, h⟩ := exists_orientations_of_basis hg hP or₀ e
    exact ⟨Quot.mk _ or, funext fun i => h (φ i) i (c i) (hφ i)⟩
  · simp

/-- **Sections over a complete set of paths and a basis are those of a system**: the signs over
classes `φ i` at a generator `x`, whose domains form a basis, and over one class from `x` to every
other generator of `G` can be prescribed. -/
theorem exists_orientations_on_complete_paths (or : D.Orientations)
    (θ : ∀ y ∈ G, y ≠ x → DiskClass D x y) {φ : Fin b → DiskClass D x x} {c : Fin b → ℤ}
    (hφ : ∀ i, IsDomain (range ∘ D.lower) (range ∘ D.upper) (φ i) fun p => P i p + c i)
    (e : Fin b → ℤˣ) (σ : D.Generator → ℤˣ) :
    ∃ or₂ : D.Orientations, (∀ i, ratio or or₂ (φ i) = e i) ∧
      ∀ y hy h, ratio or or₂ (θ y hy h) = σ y := by
  classical
  obtain ⟨or₁, h₁⟩ := exists_orientations_of_basis hg hP or e
  let τ : D.Generator → ℤˣ := fun y =>
    if h : y ∈ G ∧ y ≠ x then σ y * ratio or or₁ (θ y h.1 h.2) else 1
  have hτ : τ x = 1 := dif_neg fun h => h.2 rfl
  obtain ⟨or₂, h₂⟩ := exists_orientations_of_signs hg or₁ τ
  refine ⟨or₂, fun i => ?_, fun y hy h => ?_⟩
  · rw [← ratio_mul_ratio hg or or₁ or₂, h₁ (φ i) i (c i) (hφ i), h₂, Int.units_mul_self, mul_one]
  · rw [← ratio_mul_ratio hg or or₁ or₂, h₂, hτ, one_mul]
    simp only [τ, dif_pos (And.intro hy h)]
    rw [mul_left_comm, Int.units_mul_self, mul_one]

/-- **They determine the system**: two systems with the same sections there agree over every class
between the generators of `G`. -/
theorem ratio_eq_one_of_complete_paths {or or₂ : D.Orientations}
    (θ : ∀ y ∈ G, y ≠ x → DiskClass D x y) {φ : Fin b → DiskClass D x x} {c : Fin b → ℤ}
    (hφ : ∀ i, IsDomain (range ∘ D.lower) (range ∘ D.upper) (φ i) fun p => P i p + c i)
    (h : ∀ i, ratio or or₂ (φ i) = 1) (hθ : ∀ y hy h, ratio or or₂ (θ y hy h) = 1)
    {y z : D.Generator} (hy : y ∈ G) (hz : z ∈ G) (ψ : DiskClass D y z) : ratio or or₂ ψ = 1 := by
  have key : ∀ y ∈ G, ∃ η : DiskClass D x y, ratio or or₂ η = 1 := fun y hy => by
    by_cases hyx : y = x
    · subst hyx
      exact ⟨(classEquiv y.2 y.2).symm (Path.Homotopic.Quotient.refl _),
        ratio_eq_one_of_basis hg hP hφ h _⟩
    · exact ⟨θ y hy hyx, hθ y hy hyx⟩
  obtain ⟨η, hη⟩ := key y hy
  obtain ⟨ζ, hζ⟩ := key z hz
  have e := ratio_eq_one_of_basis hg hP hφ h
    (juxtapose (juxtapose η ψ) (exists_inverse hg ζ).choose)
  rwa [ratio_juxtapose hg, ratio_juxtapose hg, (exists_inverse hg ζ).choose_spec.2, hη, hζ,
    one_mul, mul_one] at e

end Basis

/-- **Incoherent signs are excluded**: signs of the classes that change a coherent system into
another one multiply under juxtaposition. -/
theorem map_juxtapose_of_hasSignRatio {or or₂ : D.Orientations}
    {χ : ∀ ⦃x y : D.Generator⦄, DiskClass D x y → ℤˣ}
    (h : ∀ ⦃x y : D.Generator⦄ (φ : DiskClass D x y), HasSignRatio or or₂ φ (χ φ))
    {z : D.Generator} (φ : DiskClass D x y) (ψ : DiskClass D y z) :
    χ (x := x) (y := z) (juxtapose φ ψ) = χ φ * χ ψ := by
  rw [← ratio_eq hg (h φ), ← ratio_eq hg (h ψ), ← ratio_juxtapose hg]
  exact (ratio_eq hg (h _)).symm

/-- **The opposite signs are not coherent**: no system is the opposite of a given one over every
class from a generator to itself. -/
theorem not_exists_opposite (or : D.Orientations) (x : D.Generator) :
    ¬ ∃ or₂ : D.Orientations, ∀ φ : DiskClass D x x, HasSignRatio or or₂ φ (-1) := by
  rintro ⟨or₂, h⟩
  have e := ratio_juxtapose hg (or := or) (or₂ := or₂)
    ((classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _) : DiskClass D x x)
    ((classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _))
  rw [ratio_eq hg (h _), ratio_eq hg (h _)] at e
  exact absurd e (by decide)

end FurtherTheory.OrientationSystems
