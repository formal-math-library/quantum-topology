/-
The seam at generic choices of paths and families on common data.
-/
import Canon.Lemmas.FloerAnalysis.HS.GenericChoice
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SeamChain

/-!
# The seam at generic choices

On one choice of marked points, open set and metric, let each family of a chain have the counts of
a level at generic choices, each step the inputs of the move and the move back, and the top, in
every generic set of families, one with a class mapped bijectively onto the hook.  Then for paths
of the bottom in countably many generic sets near the complex structure there are two generic sets
of families at which every map with the counts is bijective on the homology of the hook.

## Main results

* `KnotFloer.SurgeryFormula.exists_generic_bijective_of_chain`: the seam at generic choices.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Function Set HeegaardFloer HeegaardFloer.CurveFamily KnotFloer FloerAnalysis
  FloerAnalysis.Weighted FloerAnalysis.Surgery FloerAnalysis.Surgery.LevelTriangles
  FloerAnalysis.FlavourLevels
open Finsupp hiding weight
open FloerAnalysis.Degeneration (Gen Cls)

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {d : ℕ} {α β : Fin d → Circle → S} {δ : ℕ → Fin d → Circle → S} {B : Set S}
  {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {w z : S} {A : SymmetricProductSpace S d → ℤ} {s : ℤ} {N P : ℕ}

/-- One family in countably many generic sets. -/
theorem exists_family_forall {a b c : Fin d → Set S}
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (hdab : ∃ J, IsNearlySymmetric a b B V g J) (hdbc : ∃ J, IsNearlySymmetric b c B V g J)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jac) {ι : Type*} [Countable ι]
    {F : ι → (ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hF : ∀ i, HoldsForGenericTriangleFamily a b c B V g Jab Jbc Jac (F i)) :
    ∃ K, ∀ i, F i K := by
  obtain ⟨⟨K, hK⟩, G, -, hG, hGP⟩ := holdsForGenericTriangleFamily_forall hdab.choose_spec.1
    hdbc.choose_spec.1 hab hbc hac hF 1 le_rfl
  obtain ⟨K', -, hK'⟩ := mem_closure_iff.1 (hG ⟨K, hK⟩) univ isOpen_univ trivial
  exact ⟨K'.1, hGP K' hK'⟩

/-- **The seam at generic choices on common data.** -/
theorem exists_generic_bijective_of_chain
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hαβ : Crosses α β)
    (hδ : ∀ p ≤ P, IsCurveFamily (δ p)) (hαδ : ∀ p ≤ P, Crosses α (δ p))
    (hδβ : ∀ p ≤ P, Crosses (δ p) β) (hδδ : ∀ p < P, Crosses (δ (p + 1)) (δ p))
    (hw : ∀ k, w ∉ range (α k) ∧ w ∉ range (β k) ∧ ∀ p ≤ P, w ∉ range (δ p k))
    (hz : ∀ k, z ∉ range (α k) ∧ z ∉ range (β k) ∧ ∀ p ≤ P, z ∉ range (δ p k))
    (h₁ : ∀ p ≤ P, ∃ J, IsNearlySymmetric (range ∘ α) (range ∘ δ p) B V g J)
    (h₂ : ∀ p ≤ P, ∃ J, IsNearlySymmetric (range ∘ δ p) (range ∘ β) B V g J)
    (h₃ : ∃ J, IsNearlySymmetric (range ∘ α) (range ∘ β) B V g J)
    (hP : 0 < P) (hN0 : 0 < N) (hN : ∀ v : Gen α β, ((A v.1 - s).toNat : ℤ) < N)
    {L : Type*} {l : L} {lab : ∀ p, Gen α (δ p) → L}
    (hdisc : ∀ p ≤ P, ∀ x y, Cls α (δ p) x y → lab p y = lab p x)
    (hdown : ∀ p < P, ∀ (x : Gen α (δ (p + 1))) (y : Gen (δ (p + 1)) (δ p)) (v : Gen α (δ p)),
      TriangleClass (torus (range ∘ α)) (torus (range ∘ δ (p + 1))) (torus (range ∘ δ p))
        x.1 y.1 v.1 → lab p v = lab (p + 1) x)
    (hup : ∀ p < P, ∀ (x : Gen α (δ p)) (y : Gen (δ p) (δ (p + 1))) (v : Gen α (δ (p + 1))),
      TriangleClass (torus (range ∘ α)) (torus (range ∘ δ p)) (torus (range ∘ δ (p + 1)))
        x.1 y.1 v.1 → lab (p + 1) v = lab p x)
    {θ : ∀ p, Gen (δ p) β}
    (hcnt : ∀ p (hp : p ≤ P), ∃ G₁ G₂ G₃,
      HoldsForGenericPath (h₁ p hp) G₁ ∧ HoldsForGenericPath (h₂ p hp) G₂ ∧
      HoldsForGenericPath h₃ G₃ ∧ ∀ J₁ J₂ J₃,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ → G₁ J₁ → G₂ J₂ → G₃ J₃ →
        HoldsForGenericTriangleFamily (range ∘ α) (range ∘ δ p) (range ∘ β) B V g J₁ J₂ J₃
          fun K => HasCounts (range ∘ α) (range ∘ δ p) (range ∘ β) w z A s J₁ J₂ J₃ K (θ p))
    (hfwd : ∀ p (hp : p < P), ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
      ∃ G₁ G₁' G₂ G₂' G₃,
      HoldsForGenericPath (h₁ (p + 1) hp) G₁ ∧ HoldsForGenericPath (h₁ p hp.le) G₁' ∧
      HoldsForGenericPath (h₂ (p + 1) hp) G₂ ∧ HoldsForGenericPath (h₂ p hp.le) G₂' ∧
      HoldsForGenericPath h₃ G₃ ∧ ∀ J₁ ∈ O, ∀ J₁' ∈ O, ∀ J₂ ∈ O, ∀ J₂' ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁' →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂' →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        G₁ J₁ → G₁' J₁' → G₂ J₂ → G₂' J₂' → G₃ J₃ → ∃ F F',
        HoldsForGenericTriangleFamily (range ∘ α) (range ∘ δ (p + 1)) (range ∘ β) B V g
          J₁ J₂ J₃ F ∧
        HoldsForGenericTriangleFamily (range ∘ α) (range ∘ δ p) (range ∘ β) B V g
          J₁' J₂' J₃ F' ∧
        ∀ K₄ K₂, F K₄ → F' K₂ → ∀ [Fintype (Gen (δ (p + 1)) (δ p))]
          [Fintype (Gen (δ (p + 1)) β)] [DecidableEq (Gen (δ (p + 1)) β)],
        ∃ (Jm : ℝ → ∀ x : SymmetricProductSpace S d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
          (K₁ K₃ : ℂ → ∀ x : SymmetricProductSpace S d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
          (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
          (μ : Gen (δ (p + 1)) (δ p)) (e : Unit → Gen (δ (p + 1)) β → TwistedRing N 0),
          MiddleMoveInputs N 0 α (δ (p + 1)) (δ p) β ![w, w, z] J₁ Jm J₂' J₁' J₂ J₃ K₁ K₂ K₃ K₄
            Jr (fun _ : Unit => μ) (fun _ => θ (p + 1)) (fun _ => θ p) (fun _ => 0) e ∧
          ∀ y, IsEffective (e () y))
    (hback : ∀ p (hp : p < P), ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)),
      ∃ G₁' G₁, HoldsForGenericPath (h₁ p hp.le) G₁' ∧ HoldsForGenericPath (h₁ (p + 1) hp) G₁ ∧
      ∀ J₁' ∈ O, ∀ J₁ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁' →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ → G₁' J₁' → G₁ J₁ →
        ∀ [Fintype (Gen α (δ p))] [Fintype (Gen α (δ (p + 1)))],
        ∃ (Jm : ℝ → ∀ x : SymmetricProductSpace S d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
          (Kr : ℂ → ∀ x : SymmetricProductSpace S d,
            TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
          (μ : Gen (δ p) (δ (p + 1))),
          TriangleEnds (baseValue N) α (δ p) (δ (p + 1)) ![w, w, z] J₁' Jm J₁ Kr ∧
          levelMap (coefficientsAt (middleMoveMap N 0 α (δ p) (δ (p + 1)) ![w, w, z] Kr
                fun _ : Unit => μ)) Flavour.hat.levels ∘ₗ
              levelMap (coefficientsAt (middleDifferential N 0 α (δ p) ![w, w, z] J₁'))
                Flavour.hat.levels =
            levelMap (coefficientsAt (middleDifferential N 0 α (δ (p + 1)) ![w, w, z] J₁))
                Flavour.hat.levels ∘ₗ
              levelMap (coefficientsAt (middleMoveMap N 0 α (δ p) (δ (p + 1)) ![w, w, z] Kr
                fun _ : Unit => μ)) Flavour.hat.levels ∧
          ∀ v, levelMap (coefficientsAt (middleDifferential N 0 α (δ p) ![w, w, z] J₁'))
              Flavour.hat.levels v = 0 →
            levelMap (coefficientsAt (middleMoveMap N 0 α (δ p) (δ (p + 1)) ![w, w, z] Kr
                fun _ : Unit => μ)) Flavour.hat.levels v ∈
              LinearMap.range (levelMap (coefficientsAt (middleDifferential N 0 α (δ (p + 1))
                ![w, w, z] J₁)) Flavour.hat.levels) →
            v ∈ LinearMap.range (levelMap (coefficientsAt (middleDifferential N 0 α (δ p)
              ![w, w, z] J₁')) Flavour.hat.levels))
    (htop : ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)), ∃ G₁ G₂ G₃,
      HoldsForGenericPath (h₁ P le_rfl) G₁ ∧ HoldsForGenericPath (h₂ P le_rfl) G₂ ∧
      HoldsForGenericPath h₃ G₃ ∧ ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ → G₁ J₁ → G₂ J₂ → G₃ J₃ →
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ α) (range ∘ δ P) (range ∘ β) B V g J₁ J₂ J₃ Q →
          ∃ K, Q K ∧
          (HasCounts (range ∘ α) (range ∘ δ P) (range ∘ β) w z A s J₁ J₂ J₃ K (θ P) →
            ∃ f : ({x // lab P x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] (Gen α β →₀ FU),
              (∀ x v (j : ℕ), (f (single x 1) v).coeff (single 0 j) =
                (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ δ P)
                    (range ∘ β) K (selection (range ∘ α) (range ∘ δ P) (range ∘ β) w z A s)
                    x.1.1 (θ P).1 v.1 //
                  IsTriangleMultiplicity w u.1.1.1 (j : ℤ)} : ZMod 2)) ∧
              Bijective (hookPart f (fun v => A v.1) s))) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)), ∃ G₁ G₂ G₃ : ℕ × Fin 3 → _,
      (∀ k, HoldsForGenericPath (h₁ 0 P.zero_le) (G₁ k)) ∧
      (∀ k, HoldsForGenericPath (h₂ 0 P.zero_le) (G₂ k)) ∧
      (∀ k, HoldsForGenericPath h₃ (G₃ k)) ∧ ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        (∀ k, G₁ k J₁) → (∀ k, G₂ k J₂) → (∀ k, G₃ k J₃) →
        ∃ F : Bool → _,
          (∀ b, HoldsForGenericTriangleFamily (range ∘ α) (range ∘ δ 0) (range ∘ β) B V g
            J₁ J₂ J₃ (F b)) ∧
          ∀ K, (∀ b, F b K) → ∀ {C : KnotComplex (Gen α β)},
            (∀ v, C.alexander v = A v.1) →
            C.differential = minusDifferential (range ∘ α) (range ∘ β) (fun _ : Fin 1 => w) J₃ →
            ∀ {f : ({x // lab 0 x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU] (Gen α β →₀ FU)}
              {δU : ({x // lab 0 x ∈ ({l} : Set L)} →₀ FU) →ₗ[FU]
                ({x // lab 0 x ∈ ({l} : Set L)} →₀ FU)},
            (∀ x y (j : ℕ), (δU (single x 1) y).coeff (single 0 j) =
              DiscLevels.count α (δ 0) w J₁ x.1 y.1 j) →
            ∀ (hlev : HasLevelLE f C.alexander s) (hfd : f ∘ₗ δU = C.differential ∘ₗ f),
            (∀ x v (j : ℕ), (f (single x 1) v).coeff (single 0 j) =
              (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ α) (range ∘ δ 0) (range ∘ β) K
                  (selection (range ∘ α) (range ∘ δ 0) (range ∘ β) w z A s) x.1.1 (θ 0).1 v.1 //
                IsTriangleMultiplicity w u.1.1.1 (j : ℤ)} : ZMod 2)) →
            Bijective (homologyMap (hookPart f C.alexander s) (hookPart_comm hlev hfd)) := by
  classical
  choose Gc₁ Gc₂ Gc₃ hGc₁ hGc₂ hGc₃ hc using hcnt
  choose Of hOf Gf₁ Gf₁' Gf₂ Gf₂' Gf₃ hGf₁ hGf₁' hGf₂ hGf₂' hGf₃ hf using hfwd
  choose Ob hOb Gb₁' Gb₁ hGb₁' hGb₁ hb using hback
  obtain ⟨Ot, hOt, Gt₁, Gt₂, Gt₃, hGt₁, hGt₂, hGt₃, ht⟩ := htop
  let q : ℕ → {p // p ≤ P} := fun p => ⟨min p P, min_le_right p P⟩
  let q' : ℕ → {p // p < P} := fun p => ⟨min p (P - 1), by omega⟩
  set O := Ot ∩ ⋂ p : {p // p < P}, Of p.1 p.2 ∩ Ob p.1 p.2 with hOdef
  have : Finite {p // p < P} := Finite.of_injective (fun p => (⟨p.1, p.2⟩ : Fin P))
    fun _ _ e => Subtype.ext (congrArg Fin.val e :)
  have hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) :=
    Filter.inter_mem hOt (Filter.iInter_mem.2 fun p => Filter.inter_mem (hOf _ _) (hOb _ _))
  refine ⟨O, hO, fun k => ![Gc₁ 0 P.zero_le, Gf₁' 0 hP, Gb₁' 0 hP] k.2,
    fun k => ![Gc₂ 0 P.zero_le, Gf₂' 0 hP, Gf₂' 0 hP] k.2,
    fun k => ![Gc₃ (q k.1).1 (q k.1).2, Gf₃ (q' k.1).1 (q' k.1).2, Gt₃] k.2,
    fun k => ?_, fun k => ?_, fun k => ?_, ?_⟩
  · obtain ⟨p, i⟩ := k
    fin_cases i
    exacts [hGc₁ _ _, hGf₁' _ _, hGb₁' _ _]
  · obtain ⟨p, i⟩ := k
    fin_cases i
    exacts [hGc₂ _ _, hGf₂' _ _, hGf₂' _ _]
  · obtain ⟨p, i⟩ := k
    fin_cases i
    exacts [hGc₃ _ _, hGf₃ _ _, hGt₃]
  intro J₁ o₁ J₂ o₂ J₃ o₃ p₁ p₂ p₃ g₁ g₂ g₃
  -- the other paths
  obtain ⟨hV, hdiag⟩ : IsOpen V ∧
      SymmetricProductSpace.mk '' {x : Fin d → S | ¬ Injective x} ⊆ V :=
    ⟨h₃.choose_spec.1.2.2.1, h₃.choose_spec.1.2.2.2.1⟩
  obtain ⟨J, hJ, hJP⟩ := HS.exists_paths_of_common_data hV hdiag hO
    (ι := ({p // p ≤ P} × Bool) ⊕ ({p // p < P} × Fin 6) ⊕ Bool)
    (fun k => match k with
      | .inl (p, b) => (b, p.1)
      | .inr (.inl (p, i)) => ![(false, p.1 + 1), (false, p.1), (true, p.1 + 1), (true, p.1),
          (false, p.1), (false, p.1 + 1)] i
      | .inr (.inr b) => (b, P))
    (a := fun k => match k with
      | .inl (p, b) => if b then range ∘ δ p.1 else range ∘ α
      | .inr (.inl (p, i)) => ![range ∘ α, range ∘ α, range ∘ δ (p.1 + 1), range ∘ δ p.1,
          range ∘ α, range ∘ α] i
      | .inr (.inr b) => if b then range ∘ δ P else range ∘ α)
    (b := fun k => match k with
      | .inl (p, b) => if b then range ∘ β else range ∘ δ p.1
      | .inr (.inl (p, i)) => ![range ∘ δ (p.1 + 1), range ∘ δ p.1, range ∘ β, range ∘ β,
          range ∘ δ p.1, range ∘ δ (p.1 + 1)] i
      | .inr (.inr b) => if b then range ∘ β else range ∘ δ P)
    (B := fun _ => B)
    (P := fun k => match k with
      | .inl (p, b) => if b then Gc₂ p.1 p.2 else Gc₁ p.1 p.2
      | .inr (.inl (p, i)) => ![Gf₁ p.1 p.2, Gf₁' p.1 p.2, Gf₂ p.1 p.2, Gf₂' p.1 p.2,
          Gb₁' p.1 p.2, Gb₁ p.1 p.2] i
      | .inr (.inr b) => if b then Gt₂ else Gt₁)
    (by
      rintro (⟨p, b⟩ | ⟨p, i⟩ | b)
      · cases b
        exacts [h₁ p.1 p.2, h₂ p.1 p.2]
      · fin_cases i
        exacts [h₁ _ p.2, h₁ _ p.2.le, h₂ _ p.2, h₂ _ p.2.le, h₁ _ p.2.le, h₁ _ p.2]
      · cases b
        exacts [h₁ _ le_rfl, h₂ _ le_rfl])
    (by
      rintro (⟨p, b⟩ | ⟨p, i⟩ | b)
      · cases b
        exacts [hGc₁ _ _, hGc₂ _ _]
      · fin_cases i
        exacts [hGf₁ _ _, hGf₁' _ _, hGf₂ _ _, hGf₂' _ _, hGb₁' _ _, hGb₁ _ _]
      · cases b
        exacts [hGt₁, hGt₂])
  let Ja : ℕ → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
    fun p => if p = 0 then J₁ else J (false, p)
  let Jb : ℕ → ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
    fun p => if p = 0 then J₂ else J (true, p)
  have ea : ∀ p, p ≠ 0 → Ja p = J (false, p) := fun p hp => if_neg hp
  have eb : ∀ p, p ≠ 0 → Jb p = J (true, p) := fun p hp => if_neg hp
  have ha : ∀ p, Ja p ∈ O ∧ IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (Ja p) :=
    fun p => by
      rcases eq_or_ne p 0 with rfl | hp
      · exact ⟨o₁, p₁⟩
      · rw [ea p hp]; exact hJ _
  have hb' : ∀ p, Jb p ∈ O ∧ IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (Jb p) :=
    fun p => by
      rcases eq_or_ne p 0 with rfl | hp
      · exact ⟨o₂, p₂⟩
      · rw [eb p hp]; exact hJ _
  -- the counts
  have counts : ∀ p (hp : p ≤ P), HoldsForGenericTriangleFamily (range ∘ α) (range ∘ δ p)
      (range ∘ β) B V g (Ja p) (Jb p) J₃ fun K =>
        HasCounts (range ∘ α) (range ∘ δ p) (range ∘ β) w z A s (Ja p) (Jb p) J₃ K (θ p) := by
    intro p hp
    have g₃' := g₃ (p, 0)
    have hq : q p = ⟨p, hp⟩ := Subtype.ext (min_eq_left hp)
    simp only [Matrix.cons_val_zero, hq] at g₃'
    refine hc p hp _ _ _ (ha p).2 (hb' p).2 p₃ ?_ ?_ g₃'
    · rcases eq_or_ne p 0 with rfl | hp0
      · exact g₁ (0, 0)
      · rw [ea p hp0]; exact hJP (.inl (⟨p, hp⟩, false))
    · rcases eq_or_ne p 0 with rfl | hp0
      · exact g₂ (0, 0)
      · rw [eb p hp0]; exact hJP (.inl (⟨p, hp⟩, true))
  -- the moves
  have fwd := fun p (hp : p < P) => by
    have hmem : ∀ {J}, J ∈ O → J ∈ Of p hp := fun h => (mem_iInter.1 h.2 ⟨p, hp⟩).1
    have g₃' := g₃ (p, 1)
    have hq : q' p = ⟨p, hp⟩ := Subtype.ext (min_eq_left (by omega))
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hq] at g₃'
    refine hf p hp (Ja (p + 1)) (hmem (ha _).1) (Ja p) (hmem (ha p).1) (Jb (p + 1))
      (hmem (hb' _).1) (Jb p) (hmem (hb' p).1) J₃ (hmem o₃) (ha _).2 (ha p).2 (hb' _).2 (hb' p).2
      p₃ ?_ ?_ ?_ ?_ g₃'
    · rw [ea _ p.succ_ne_zero]; exact hJP (.inr (.inl (⟨p, hp⟩, 0)))
    · rcases eq_or_ne p 0 with rfl | hp0
      · exact g₁ (0, 1)
      · rw [ea p hp0]; exact hJP (.inr (.inl (⟨p, hp⟩, 1)))
    · rw [eb _ p.succ_ne_zero]; exact hJP (.inr (.inl (⟨p, hp⟩, 2)))
    · rcases eq_or_ne p 0 with rfl | hp0
      · exact g₂ (0, 1)
      · rw [eb p hp0]; exact hJP (.inr (.inl (⟨p, hp⟩, 3)))
  choose F F' hF hF' hin using fwd
  refine ⟨fun b => bif b then fun K =>
      HasCounts (range ∘ α) (range ∘ δ 0) (range ∘ β) w z A s (Ja 0) (Jb 0) J₃ K (θ 0)
    else F' 0 hP, fun b => ?_, fun K hK C hA hC f δU hδU hlev hfd hcoeff => ?_⟩
  · cases b
    · exact hF' 0 hP
    · exact counts 0 P.zero_le
  -- the families
  have hmid : ∀ p, ∃ K', ∀ (hp0 : 0 < p) (hp : p < P),
      HasCounts (range ∘ α) (range ∘ δ p) (range ∘ β) w z A s (Ja p) (Jb p) J₃ K' (θ p) ∧
      F' p hp K' ∧ F (p - 1) (by omega) K' := by
    intro p
    by_cases hp : 0 < p ∧ p < P
    swap
    · exact ⟨K, fun a b => absurd ⟨a, b⟩ hp⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.1.ne'
    obtain ⟨K', hK'⟩ := exists_family_forall (h₁ _ hp.2.le) (h₂ _ hp.2.le) (ha _).2 (hb' _).2 p₃
      (F := ![fun K' => HasCounts (range ∘ α) (range ∘ δ (n + 1)) (range ∘ β) w z A s
          (Ja (n + 1)) (Jb (n + 1)) J₃ K' (θ (n + 1)), F' (n + 1) hp.2, F n (by omega)])
      (fun i => by
        fin_cases i
        exacts [counts _ hp.2.le, hF' _ _, hF n _])
    exact ⟨K', fun _ _ => ⟨hK' 0, hK' 1, hK' 2⟩⟩
  choose Km hKm using hmid
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hP.ne'
  obtain ⟨Kt, hKt, hKt'⟩ := ht _ (ha (n + 1)).1.1 _ (hb' (n + 1)).1.1 J₃ o₃.1 (ha _).2 (hb' _).2
    p₃ (by rw [ea _ n.succ_ne_zero]; exact hJP (.inr (.inr false)))
    (by rw [eb _ n.succ_ne_zero]; exact hJP (.inr (.inr true))) (g₃ (0, 2))
    _ (holdsForGenericTriangleFamily_forall (h₁ _ le_rfl).choose_spec.1
      (h₂ _ le_rfl).choose_spec.1 (ha (n + 1)).2 (hb' (n + 1)).2 p₃
      (P := ![fun K' => HasCounts (range ∘ α) (range ∘ δ (n + 1)) (range ∘ β) w z A s
          (Ja (n + 1)) (Jb (n + 1)) J₃ K' (θ (n + 1)), F n (by omega)])
      fun i => by
        fin_cases i
        exacts [counts _ le_rfl, hF n _])
  let Kc : ℕ → ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
    fun p => if p = 0 then K else if p = n + 1 then Kt else Km p
  have e0 : Kc 0 = K := if_pos rfl
  have eP : Kc (n + 1) = Kt := (if_neg n.succ_ne_zero).trans (if_pos rfl)
  have em : ∀ p, 0 < p → p < n + 1 → Kc p = Km p := fun p h h' =>
    (if_neg h.ne').trans (if_neg h'.ne)
  have hcounts : ∀ p ≤ n + 1, HasCounts (range ∘ α) (range ∘ δ p) (range ∘ β) w z A s
      (Ja p) (Jb p) J₃ (Kc p) (θ p) := fun p hp => by
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · rw [e0]; exact hK true
    rcases hp.lt_or_eq with hlt | rfl
    · rw [em p hp0 hlt]; exact (hKm p hp0 hlt).1
    · rw [eP]; exact hKt 0
  refine bijective_homologyMap_hookPart_of_chain (Jab := Ja) (Jbc := Jb) (K := Kc) (P := n + 1)
    hα hβ hαβ hδ hαδ hδβ hδδ hw hz hN0 hN hcounts hdisc hdown hup ?_ hA hC ?_ hδU hlev hfd
    (e0.symm ▸ hcoeff)
  · intro p hp _ _ _ _ _
    have h' : F' p hp (Kc p) := by
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · rw [e0]; exact hK false
      · rw [em p hp0 hp]; exact (hKm p hp0 hp).2.1
    have h : F p hp (Kc (p + 1)) := by
      rcases (Nat.succ_le_of_lt hp).lt_or_eq with hlt | he
      · rw [em _ p.succ_pos hlt]; exact (hKm _ p.succ_pos hlt).2.2
      · obtain rfl : p = n := Nat.succ_injective he
        rw [eP]; exact hKt 1
    obtain ⟨Jm, K₁, K₃, Jr, μ, e, hmv, he⟩ := hin p hp _ _ h h'
    have hmem : ∀ {J}, J ∈ O → J ∈ Ob p hp := fun h => (mem_iInter.1 h.2 ⟨p, hp⟩).2
    obtain ⟨Jm', Kr, μ', hr⟩ := hb p hp _ (hmem (ha p).1) _ (hmem (ha (p + 1)).1) (ha p).2
      (ha _).2
      (by
        rcases eq_or_ne p 0 with rfl | hp0
        · exact g₁ (0, 2)
        · rw [ea p hp0]; exact hJP (.inr (.inl (⟨p, hp⟩, 4))))
      (by rw [ea _ p.succ_ne_zero]; exact hJP (.inr (.inl (⟨p, hp⟩, 5))))
    exact ⟨Jm, Jm', K₁, K₃, Kr, Jr, μ, μ', e, hmv, he, hr⟩
  · obtain ⟨f', hf', hbij⟩ := hKt' (hKt 0)
    refine ⟨f', ?_, ?_⟩
    · rw [eP]; exact hf'
    · rwa [show C.alexander = fun v => A v.1 from funext hA]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
