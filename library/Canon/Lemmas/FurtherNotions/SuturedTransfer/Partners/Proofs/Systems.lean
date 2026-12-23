/-
Systems of orientations of a based diagram for all tamed paths, their ratios and their groups.
-/
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.NeckCharacters
import Canon.Lemmas.FloerTheory.SuturedRefined.Diffeo.Proofs.CarriedSystems
import Canon.Lemmas.FloerTheory.SuturedRefined.Split.Proofs.SelectedPartners
import Canon.Lemmas.Sutured.OrientationChange

/-!
# Systems for tamed paths

A system of orientations of a based diagram for all tamed paths restricts to one for each choice of
data.  Two systems have a ratio over every class of discs, which multiplies and depends only on the
domain up to a constant.  On a set of generators closed under the hat classes a system has one
group up to isomorphism, at all regular paths of all data.  Two systems whose ratio is one over the
classes that miss the basepoints, from a generator of the set to itself, have the same group.

## Main definitions

* `FurtherNotions.SuturedTransfer.TamedSystems`: the systems.
* `FurtherNotions.SuturedTransfer.HasGroup`: the group of a system on a set of generators.

## Main results

* `FurtherNotions.SuturedTransfer.hasGroup_of_regular`: one regular path suffices.
* `FurtherNotions.SuturedTransfer.HasGroup.of_ratio_one`: systems with ratio one.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer HeegaardFloer.WhitneyPath FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Based FarFloer.Sutured
open FarFloer.Signs (restrictPaths)

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- The coherent systems of orientations of a based diagram for all tamed paths. -/
abbrev TamedSystems (D : BasedDiagram) : Type :=
  CoherentOrientation
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
      IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J}
    (torus (range ∘ D.lower)) (torus (range ∘ D.upper))

/-- The homotopy classes of discs between two generators. -/
abbrev DiskClass (D : BasedDiagram) (x y : D.Generator) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) y

/-- The function is the domain of the class. -/
abbrev HasDomain (D : BasedDiagram) {x y : D.Generator} (φ : DiskClass D x y)
    (F : D.Surface → ℤ) : Prop :=
  IsDomain (range ∘ D.lower) (range ∘ D.upper) φ F

variable {D : BasedDiagram}

/-- The complex structure is a tamed path. -/
theorem isTamedPath_complexStructurePath (D : BasedDiagram) :
    IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (complexStructurePath (SymmetricProductSpace D.Surface D.d) :
        EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) := by
  obtain ⟨A⟩ := nonempty_analyticData D
  exact isTamedPath_of_isPath A.toNearlySymmetricData.isPath_complexStructurePath

/-- A class has one ratio. -/
theorem hasSignRatio_unique {o o' : TamedSystems D} {x y : D.Generator} {φ : DiskClass D x y}
    {ε ε' : ℤˣ} (h : HasSignRatio (x := x) (y := y) o o' φ ε)
    (h' : HasSignRatio (x := x) (y := y) o o' φ ε') : ε = ε' := by
  have hl := fun k => contMDiff_circle_angle (D.lower_isSmoothEmbedding k)
  have hu := fun k => contMDiff_circle_angle (D.upper_isSmoothEmbedding k)
  obtain ⟨F, hF⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hl hu
  obtain ⟨k, R, r, -, hr, -⟩ := exists_isOver_static (hasFlatCharts_tori D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses hl hu) hF x.2 y.2 φ 0
  have hJ := isTamedPath_complexStructurePath D
  obtain ⟨b, hb⟩ := hJ.exists_framing hF hr
  exact (h _ r hJ hr).unique (h' _ r hJ hr) hJ hr hb

/-- Ratios from one system multiply to the ratio of the two others. -/
theorem hasSignRatio_mul {o₀ o o₂ : TamedSystems D} {x y : D.Generator} {φ : DiskClass D x y}
    {ε ε₂ : ℤˣ} (h : HasSignRatio (x := x) (y := y) o₀ o φ ε)
    (h₂ : HasSignRatio (x := x) (y := y) o₀ o₂ φ ε₂) :
    HasSignRatio (x := x) (y := y) o o₂ φ (ε * ε₂) := fun J r hJ hr b hb => by
  rw [h₂ J r hJ hr b hb, h J r hJ hr b hb, Units.val_mul]
  rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [mul_comm]

/-- **The ratio character** of two systems multiplies and sees the domain up to a constant. -/
theorem exists_ratioCharacter (o o' : TamedSystems D) :
    ∃ χ : ∀ ⦃x y : D.Generator⦄, DiskClass D x y → ℤˣ,
      (∀ (x y : D.Generator) (φ : DiskClass D x y),
        HasSignRatio (x := x) (y := y) o o' φ (χ φ)) ∧
      (∀ ⦃x y z : D.Generator⦄ (φ : DiskClass D x y) (φ' : DiskClass D y z),
        χ (x := x) (y := z) (juxtapose φ φ') = χ φ * χ φ') ∧
      ∀ ⦃x y : D.Generator⦄ (φ φ' : DiskClass D x y) (F F' : D.Surface → ℤ) (k : ℤ),
        HasDomain D φ F → HasDomain D φ' F' →
        (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), F' q = F q + k) → χ φ' = χ φ := by
  have : NeZero D.d := ⟨D.d_pos.ne'⟩
  obtain ⟨χ, hr, hmul, hconst⟩ := FarFloer.Signs.exists_ratio_character D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses
    (fun k => contMDiff_circle_angle (D.lower_isSmoothEmbedding k))
    (fun k => contMDiff_circle_angle (D.upper_isSmoothEmbedding k)) (fun _ h => h)
    (fun _ h₀ _ h₁ => FarFloer.Signs.exists_joiningPath_of_tamed h₀ h₁)
    (isTamedPath_complexStructurePath D) (fun _ _ _ => rfl) o o'
  exact ⟨χ, fun x y φ => hr φ, hmul, fun x y φ φ' F F' k hF hF' hk =>
    FarFloer.Signs.character_eq_of_isDomain D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      hmul hconst φ φ' F F' k hF hF' hk⟩

/-- The system has, on the set of generators, the group `G` at every regular path of any data. -/
def HasGroup (o : TamedSystems D) (S : Set D.Generator) (G : Type) [AddCommGroup G] : Prop :=
  ∀ (A : AnalyticData D) (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)), A.IsPath J → D.IsHatRegular 4 J →
    Nonempty (o.signedHomology J (IsHatClass D) S ≃+ G)

variable {o o' : TamedSystems D} {S : Set D.Generator} {G : Type} [AddCommGroup G]

/-- A system and its restriction to the paths of data give a disc at such a path one sign. -/
theorem diskSign_restrictPaths (A : AnalyticData D) {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
    (SymmetricProductSpace D.Surface D.d)} (hJ : A.IsPath J) (x y : D.Generator)
    (φ : DiskClass D x y)
    (O : Set C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) :
    o.diskSign (x := x) (y := y) J φ O =
      (restrictPaths o (paths_subset_tamed A)).diskSign (x := x) (y := y) J φ O :=
  FarFloer.Signs.diskSign_eq_of_sign_eq (o := restrictPaths o (paths_subset_tamed A)) hJ
    (paths_subset_tamed A hJ) (fun _ _ _ _ => rfl) O

/-- **One regular path suffices** for the group of a closed set. -/
theorem hasGroup_of_regular (hD : D.IsAdmissible) (hS : IsClassClosed S) (A : AnalyticData D)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsHatRegular 4 J)
    (h : Nonempty (o.signedHomology J (IsHatClass D) S ≃+ G)) : HasGroup o S G := by
  intro A' J' hJ' hr'
  obtain ⟨e⟩ := h
  obtain ⟨a⟩ := nonempty_hatGroupOn_equiv_of_diskSign_eq (restrictPaths o (paths_subset_tamed A)) o
    J S (diskSign_restrictPaths A hJ)
  obtain ⟨a'⟩ := nonempty_hatGroupOn_equiv_of_diskSign_eq
    (restrictPaths o (paths_subset_tamed A')) o J' S (diskSign_restrictPaths A' hJ')
  obtain ⟨b⟩ := nonempty_hatGroupOn_equiv_of_extension hD two_lt_four four_ne_top
    (restrictPaths o (paths_subset_tamed A')) (restrictPaths o (paths_subset_tamed A)) o hJ' hJ hr'
    hr (diskSign_restrictPaths A' hJ') (diskSign_restrictPaths A hJ) hS
  exact ⟨((a'.symm.trans b).trans a).trans e⟩

/-- **Signs at the generators.**  When the ratio of two systems is one over the classes that miss
the basepoints from a generator of a set to itself, it is `e x * e y` over those from `x` to `y`. -/
theorem exists_generatorSigns
    (h : ∀ x ∈ S, ∀ (φ : DiskClass D x x) (F : D.Surface → ℤ), HasDomain D φ F →
      (∀ i, F (D.w i) = 0) → HasSignRatio (x := x) (y := x) o o' φ 1) :
    ∃ e : D.Generator → ℤˣ, ∀ x ∈ S, ∀ y ∈ S, ∀ (φ : DiskClass D x y) (F : D.Surface → ℤ),
      HasDomain D φ F → (∀ i, F (D.w i) = 0) →
        HasSignRatio (x := x) (y := y) o o' φ (e x * e y) := by
  classical
  obtain ⟨χ, hχ, hmul, -⟩ := exists_ratioCharacter o o'
  have hone : ∀ x ∈ S, ∀ (φ : DiskClass D x x) F, HasDomain D φ F → (∀ i, F (D.w i) = 0) →
      χ (x := x) (y := x) φ = 1 := fun x hx φ F hF h0 =>
    hasSignRatio_unique (hχ x x φ) (h x hx φ F hF h0)
  let R : Setoid ↥S :=
    { r := fun x y => ∃ (φ : DiskClass D x.1 y.1) (F : D.Surface → ℤ), HasDomain D φ F ∧
        ∀ i, F (D.w i) = 0
      iseqv := ⟨fun x => ⟨_, 0, FarFloer.Signs.isDomain_refl x.1.2, fun _ => rfl⟩,
        fun {x y} ⟨φ, F, hF, h0⟩ => by
          obtain ⟨ψ, -, hψ⟩ := FarFloer.Signs.exists_inverse x.1.2 y.1.2 φ
          exact ⟨ψ, -F, hψ F hF, fun i => by rw [Pi.neg_apply, h0 i, neg_zero]⟩,
        fun {x y z} ⟨φ, F, hF, h0⟩ ⟨φ', F', hF', h0'⟩ =>
          ⟨juxtapose φ φ', F + F', isDomain_juxtapose x.1.2 y.1.2 z.1.2 hF hF', fun i => by
            rw [Pi.add_apply, h0 i, h0' i, add_zero]⟩⟩ }
  choose c G hG hG0 using fun x : ↥S => Quotient.mk_out (s := R) x
  refine ⟨fun x => if hx : x ∈ S then χ (c ⟨x, hx⟩) else 1, fun x hx y hy φ F hF h0 => ?_⟩
  simp only [dif_pos hx, dif_pos hy]
  have hq : (⟦⟨x, hx⟩⟧ : Quotient R) = ⟦⟨y, hy⟩⟧ := Quotient.sound ⟨φ, F, hF, h0⟩
  -- the loop at the chosen generator
  have key : ∀ (z z' : ↥S), z = z' → ∀ (a : DiskClass D z.1 x) (b : DiskClass D z'.1 y)
      (A B : D.Surface → ℤ), HasDomain D a A → HasDomain D b B → (∀ i, A (D.w i) = 0) →
      (∀ i, B (D.w i) = 0) → χ φ = χ a * χ b := by
    rintro z _ rfl a b A B hA hB hA0 hB0
    obtain ⟨ψ, -, hψ⟩ := FarFloer.Signs.exists_inverse z.1.2 y.2 b
    have h₁ := hone z.1 z.2 (juxtapose b ψ) _ (isDomain_juxtapose z.1.2 y.2 z.1.2 hB (hψ B hB))
      fun i => by rw [Pi.add_apply, Pi.neg_apply, hB0 i, neg_zero, add_zero]
    have h₂ := hone z.1 z.2 (juxtapose (juxtapose a φ) ψ) _ (isDomain_juxtapose z.1.2 y.2 z.1.2
      (isDomain_juxtapose z.1.2 x.2 y.2 hA hF) (hψ B hB)) fun i => by
        rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, hA0 i, h0 i, hB0 i, neg_zero, add_zero,
          add_zero]
    rw [hmul] at h₁
    rw [hmul, hmul] at h₂
    rw [← mul_right_cancel (h₂.trans h₁.symm), ← mul_assoc, Int.units_mul_self, one_mul]
  exact key _ _ (congrArg Quotient.out hq) _ _ _ _ (hG _) (hG _) (hG0 _) (hG0 _) ▸ hχ x y φ

/-- **Systems with ratio one** over the classes that miss the basepoints from a generator of a set
to itself have the same groups on the set. -/
theorem HasGroup.of_ratio_one
    (h : ∀ x ∈ S, ∀ (φ : DiskClass D x x) (F : D.Surface → ℤ), HasDomain D φ F →
      (∀ i, F (D.w i) = 0) → HasSignRatio (x := x) (y := x) o o' φ 1) (hG : HasGroup o S G) :
    HasGroup o' S G := by
  obtain ⟨e, he⟩ := exists_generatorSigns h
  obtain ⟨o'', ho⟩ := FarFloer.Signs.exists_orientation_of_character D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses o (κ := fun x y _ => e x * e y)
    (fun x y z _ _ => by rw [mul_assoc, ← mul_assoc (e y), Int.units_mul_self, one_mul])
    fun _ _ _ _ _ _ _ _ _ _ => rfl
  have hd : DiffersAtGenerators o o'' e := fun x y φ J r b hJ hr hb => ho φ J r hJ hr b hb
  intro A J hJ hr
  obtain ⟨a⟩ := hG A J hJ hr
  obtain ⟨b⟩ := hd.nonempty_signedHomology_equiv J (IsHatClass D) S
  have := D.finite_generator
  obtain ⟨c⟩ := nonempty_signedHomology_addEquiv_of_counts o'' o' (Equiv.refl ↥S)
    (J := J) (J' := J) (P := IsHatClass D) (P' := IsHatClass D) fun x y =>
    FarFloer.Signs.signedCount_congr J fun φ hφ => by
      obtain ⟨F, hF⟩ := exists_isDomain φ
      have h0 : ∀ i, F (D.w i) = 0 := fun i =>
        ((hF _ (D.w_notMem i) 0).1 ((hφ.2 i 0).2 rfl)).symm
      exact Int.units_mul_self (e x.1 * e y.1) ▸
        hasSignRatio_mul (ho φ) (he x.1 x.2 y.1 y.2 φ F hF h0)
  exact ⟨(c.symm.trans b.symm.toAddEquiv).trans a⟩

end FurtherNotions.SuturedTransfer

end
