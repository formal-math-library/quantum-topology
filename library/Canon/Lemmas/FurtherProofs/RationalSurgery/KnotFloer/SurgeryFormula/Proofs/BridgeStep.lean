/-
The inputs of one step of the bridge and the bijection of its move.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamGeometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepSymm

/-!
# One step of the bridge at prescribed paths

In a quadruple read at a far basepoint and the two label points whose corners are cycles with
labelled products, paths of the five pairs other than that of the move, in generic sets, leave
generic sets for the families of the two triples that end at the cores, and families in them give
the inputs of the move.  Where the corner of the move is also the one of a generically injective
map, the move reflects boundaries; with an injective move back it is bijective on hat homology.

## Main results

* `KnotFloer.SurgeryFormula.IsGenericallyInjective.exists_generic_move`: the move at its corner.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_bridgeMove`: a step on common data.
-/

open scoped Manifold ContDiff Topology Real ENNReal TensorProduct
open Set Function Filter Metric Finsupp HeegaardFloer HeegaardFloer.CurveFamily Manifold3
  Manifold3.TunnelFilling FloerAnalysis FurtherProofs.RationalSurgery.FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
  FloerAnalysis.FlavourLevels
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {M : MultiDiagram 4}

/-- Two properties of generic paths of a pair hold together. -/
private theorem generic_and (Δ : MultiAnalyticData M) {i j : Fin 4} (h : i ≠ j)
    {P P' : M.PathOn → Prop} (hP : (Δ.pairData i j h).HoldsForGenericPath P)
    (hP' : (Δ.pairData i j h).HoldsForGenericPath P') :
    (Δ.pairData i j h).HoldsForGenericPath fun J => P J ∧ P' J := by
  obtain ⟨U, hU, hd, hUP⟩ := (Δ.pairData i j h).holdsForGenericPath_forall (ι := Bool)
    (P := fun b => cond b P P') (Bool.forall_bool.2 ⟨hP', hP⟩)
  exact ⟨U, hU, hd, fun J hJ => ⟨hUP J hJ true, hUP J hJ false⟩⟩

/-- **The move at its corner**: the inputs with the zero homotopy of corners, and a map that
commutes with the differentials and reflects boundaries on hat homology. -/
theorem IsGenericallyInjective.exists_generic_move [Fact (1 ≤ (3 : ℝ≥0∞))]
    {Δ : MultiAnalyticData M} {μ : M.Generator 1 2} (hinj : IsGenericallyInjective Δ μ)
    (I : MinusParity.SystemInputs) (hk : M.k = 1) (hadm : M.IsAdmissible)
    (hfacts : Plus.HasPlusTriangleFacts) (m₀ : Fin M.k) {w z : M.Surface}
    (hw : ∀ i, w ∉ circleSet (M.curve i)) (hz : ∀ i, z ∉ circleSet (M.curve i))
    {T : Set M.Surface} (hT : IsPreconnected T) (hwT : w ∈ T) (hzT : z ∈ T)
    (hTd : ∀ i, i ≠ 3 → Disjoint T (circleSet (M.curve i))) {N m : ℕ} (hN : 0 < N) {ι : Type*}
    {θ' : ι → Gen (M.curve 1) (M.curve 3)} {θ'' : ι → Gen (M.curve 2) (M.curve 3)}
    {ℓ : ι → ZMod m}
    (hprod : ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∃ P₁₂ P₂₃ P₁₃ : M.PathOn → Prop,
      (Δ.pairData 1 2 (by decide)).HoldsForGenericPath P₁₂ ∧
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath P₂₃ ∧
      (Δ.pairData 1 3 (by decide)).HoldsForGenericPath P₁₃ ∧
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, (Δ.pairData 1 2 (by decide)).IsPath J₁ →
        (Δ.pairData 2 3 (by decide)).IsPath J₂ → (Δ.pairData 1 3 (by decide)).IsPath J₃ →
        P₁₂ J₁ → P₂₃ J₂ → P₁₃ J₃ →
        (∀ y, discSum (twistedValue N m) (M.curve 1) (M.curve 2) ![M.w m₀, w, z] J₁ μ y = 0) ∧
        (∀ k y, discSum (twistedValue N m) (M.curve 1) (M.curve 3) ![M.w m₀, w, z] J₃ (θ' k) y =
          0) ∧
        (∀ k y, discSum (twistedValue N m) (M.curve 2) (M.curve 3) ![M.w m₀, w, z] J₂ (θ'' k) y =
          0) ∧
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ M.curve 1) (range ∘ M.curve 2)
            (range ∘ M.curve 3) Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ Q →
          ∃ L, Q L ∧ ∀ [DecidableEq (Gen (M.curve 1) (M.curve 3))] k v,
            triangleSum (twistedValue N m) (M.curve 1) (M.curve 2) (M.curve 3) ![M.w m₀, w, z] L μ
              (θ'' k) v = if v = θ' k then AddMonoidAlgebra.single (ℓ k) 1 else 0) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
      ∃ G₁ G₁' G₂ G₂' G₃ : M.PathOn → Prop,
      (Δ.pairData 0 1 (by decide)).HoldsForGenericPath G₁ ∧
      (Δ.pairData 0 2 (by decide)).HoldsForGenericPath G₁' ∧
      (Δ.pairData 1 3 (by decide)).HoldsForGenericPath G₂ ∧
      (Δ.pairData 2 3 (by decide)).HoldsForGenericPath G₂' ∧
      (Δ.pairData 0 3 (by decide)).HoldsForGenericPath G₃ ∧
      ∀ J₁ ∈ O, ∀ J₁' ∈ O, ∀ J₂ ∈ O, ∀ J₂' ∈ O, ∀ J₃ ∈ O,
        (Δ.pairData 0 1 (by decide)).IsPath J₁ → (Δ.pairData 0 2 (by decide)).IsPath J₁' →
        (Δ.pairData 1 3 (by decide)).IsPath J₂ → (Δ.pairData 2 3 (by decide)).IsPath J₂' →
        (Δ.pairData 0 3 (by decide)).IsPath J₃ →
        G₁ J₁ → G₁' J₁' → G₂ J₂ → G₂' J₂' → G₃ J₃ → ∃ F F' : M.FamilyOn → Prop,
        HoldsForGenericTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric J₁ J₂ J₃ F ∧
        HoldsForGenericTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve 2) (range ∘ M.curve 3)
          Δ.marked Δ.nearDiagonal Δ.metric J₁' J₂' J₃ F' ∧
        ∀ K₄ K₂, F K₄ → F' K₂ →
        ∃ (Jm : M.PathOn) (K₁ K₃ : M.FamilyOn)
          (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
            TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x),
          ∀ [Fintype (Gen (M.curve 1) (M.curve 2))] [Fintype (Gen (M.curve 1) (M.curve 3))]
            [DecidableEq (Gen (M.curve 1) (M.curve 3))] [Fintype (Gen (M.curve 0) (M.curve 1))]
            [Fintype (Gen (M.curve 0) (M.curve 2))],
          MiddleMoveInputs N m (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) ![M.w m₀, w, z]
            J₁ Jm J₂' J₁' J₂ J₃ K₁ K₂ K₃ K₄ Jr (fun _ : Unit => μ) θ' θ'' ℓ (fun _ _ => 0) ∧
          levelMap (coefficientsAt (middleMoveMap N m (M.curve 0) (M.curve 1) (M.curve 2)
                ![M.w m₀, w, z] K₁ fun _ : Unit => μ)) Flavour.hat.levels ∘ₗ
              levelMap (coefficientsAt (middleDifferential N m (M.curve 0) (M.curve 1)
                ![M.w m₀, w, z] J₁)) Flavour.hat.levels =
            levelMap (coefficientsAt (middleDifferential N m (M.curve 0) (M.curve 2)
                ![M.w m₀, w, z] J₁')) Flavour.hat.levels ∘ₗ
              levelMap (coefficientsAt (middleMoveMap N m (M.curve 0) (M.curve 1) (M.curve 2)
                ![M.w m₀, w, z] K₁ fun _ : Unit => μ)) Flavour.hat.levels ∧
          ∀ v, levelMap (coefficientsAt (middleDifferential N m (M.curve 0) (M.curve 1)
              ![M.w m₀, w, z] J₁)) Flavour.hat.levels v = 0 →
            levelMap (coefficientsAt (middleMoveMap N m (M.curve 0) (M.curve 1) (M.curve 2)
                ![M.w m₀, w, z] K₁ fun _ : Unit => μ)) Flavour.hat.levels v ∈
              LinearMap.range (levelMap (coefficientsAt (middleDifferential N m (M.curve 0)
                (M.curve 2) ![M.w m₀, w, z] J₁')) Flavour.hat.levels) →
            v ∈ LinearMap.range (levelMap (coefficientsAt (middleDifferential N m (M.curve 0)
              (M.curve 1) ![M.w m₀, w, z] J₁)) Flavour.hat.levels) := by
  classical
  obtain ⟨S, hS, hT'⟩ := Plus.exists_generic_families Δ I hk hadm (hfacts _ Δ hk hadm) m₀
  obtain ⟨Oi, hOi, Gi₁, Gi, Gi₂, hi₁, hi, hi₂, hgen⟩ := hinj
  obtain ⟨Op, hOp, P₁₂, P₂₃, P₁₃, h₁₂, h₂₃, h₁₃, hP⟩ := hprod
  have hO : Oi ∩ Op ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)) :=
    inter_mem hOi hOp
  refine ⟨Oi ∩ Op, hO, fun J => S 0 1 (by decide) J ∧ Gi₁ J,
    fun J => S 0 2 (by decide) J ∧ Gi₂ J, fun J => S 1 3 (by decide) J ∧ P₁₃ J,
    fun J => S 2 3 (by decide) J ∧ P₂₃ J, S 0 3 (by decide),
    generic_and Δ (by decide) (hS 0 1 (by decide)) hi₁,
    generic_and Δ (by decide) (hS 0 2 (by decide)) hi₂,
    generic_and Δ (by decide) (hS 1 3 (by decide)) h₁₃,
    generic_and Δ (by decide) (hS 2 3 (by decide)) h₂₃, hS 0 3 (by decide), ?_⟩
  intro J₁ o₁ J₁' o₁' J₂ o₂ J₂' o₂' J₃ o₃ p₁ p₁' p₂ p₂' p₃ g₁ g₁' g₂ g₂' g₃
  -- the path of the move
  obtain ⟨J', hJ'⟩ := HS.exists_paths Δ hO
    (fun (_ : Unit) i j h J => S i j h J ∧ (i = 1 ∧ j = 2 → P₁₂ J ∧ Gi J)) fun _ i j h => by
    by_cases e : i = 1 ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := e
      obtain ⟨U, hU, hd, hUP⟩ :=
        generic_and Δ (by decide) (hS 1 2 h) (generic_and Δ (by decide) h₁₂ hi)
      exact ⟨U, hU, hd, fun J hJ => ⟨(hUP J hJ).1, fun _ => (hUP J hJ).2⟩⟩
    · obtain ⟨U, hU, hd, hUP⟩ := hS i j h
      exact ⟨U, hU, hd, fun J hJ => ⟨hUP J hJ, fun he => absurd he e⟩⟩
  obtain ⟨oJ, pJ, gJ⟩ := hJ' 1 2 (by decide)
  obtain ⟨gS, gJ'⟩ := gJ ()
  obtain ⟨gP, gI⟩ := gJ' ⟨rfl, rfl⟩
  let J : Fin 4 → Fin 4 → M.PathOn := fun i j =>
    if i = 0 ∧ j = 1 then J₁ else if i = 0 ∧ j = 2 then J₁' else if i = 0 ∧ j = 3 then J₃
    else if i = 1 ∧ j = 3 then J₂ else if i = 2 ∧ j = 3 then J₂' else J' i j
  have hJ : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j) ∧ S i j h (J i j) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact absurd h (by decide)
      | exact ⟨p₁, g₁.1⟩
      | exact ⟨p₁', g₁'.1⟩
      | exact ⟨p₃, g₃⟩
      | exact ⟨p₂, g₂.1⟩
      | exact ⟨p₂', g₂'.1⟩
      | exact ⟨pJ, gS⟩
  obtain ⟨F, hF, hfam, hd, hQ⟩ := hT' J hJ
  refine ⟨F 0 1 3, F 0 2 3, hF 0 1 3 (by decide) (by decide), hF 0 2 3 (by decide) (by decide),
    fun K₄ K₂ hK₄ hK₂ => ?_⟩
  obtain ⟨hμ, hθ', hθ'', hsum⟩ :=
    hP (J' 1 2) oJ.2 J₂' o₂'.2 J₂ o₂.2 pJ p₂' p₂ gP g₂'.2 g₂.2
  obtain ⟨L₃, hL₃, hsum⟩ := hsum (F 1 2 3) (hF 1 2 3 (by decide) (by decide))
  -- one family of the move in both generic sets
  have hU := hgen J₁ o₁.1 (J' 1 2) oJ.1 J₁' o₁'.1 p₁ pJ p₁' g₁.2 gI g₁'.2
  let Pc : M.FamilyOn → Prop := fun K =>
    (triangleMap (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2) M.w K ∘ₗ
        (TensorProduct.mk (ZMod 2) _ _).flip (single μ 1)) ∘ₗ
        (M.pair 0 1 (by decide)).hatDifferential J₁ =
      (M.pair 0 2 (by decide)).hatDifferential J₁' ∘ₗ
        triangleMap (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2) M.w K ∘ₗ
          (TensorProduct.mk (ZMod 2) _ _).flip (single μ 1) ∧
    ∀ v, (M.pair 0 1 (by decide)).hatDifferential J₁ v = 0 →
      (triangleMap (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2) M.w K ∘ₗ
          (TensorProduct.mk (ZMod 2) _ _).flip (single μ 1)) v ∈
        LinearMap.range ((M.pair 0 2 (by decide)).hatDifferential J₁') →
      v ∈ LinearMap.range ((M.pair 0 1 (by decide)).hatDifferential J₁)
  obtain ⟨L', hL'⟩ := HS.exists_families Δ (fun i j h => (hJ i j h).1)
    (fun (_ : Unit) i k l K => F i k l K ∧ ((i = 0 ∧ k = 1 ∧ l = 2) → Pc K))
    fun _ i k l hik hkl => by
      obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
      by_cases e : i = 0 ∧ k = 1 ∧ l = 2
      · obtain ⟨rfl, rfl, rfl⟩ := e
        intro τ hτ
        obtain ⟨hne, U, hU', hd', hUP⟩ := holdsForGenericTriangleFamily_forall (ι := Bool)
          (hJ₀ 0 1).1 (hJ₀ 1 2).1 (hJ 0 1 hik).1 (hJ 1 2 hkl).1 (hJ 0 2 (hik.trans hkl)).1
          (P := fun b => cond b (F 0 1 2) Pc) (Bool.forall_bool.2 ⟨hU, hF 0 1 2 hik hkl⟩) τ hτ
        exact ⟨hne, U, hU', hd', fun K hK => ⟨hUP K hK true, fun _ => hUP K hK false⟩⟩
      · exact fun τ hτ => ⟨(hF i k l hik hkl τ hτ).1, (hF i k l hik hkl τ hτ).2.imp fun U h =>
          ⟨h.1, h.2.1, fun K hK => ⟨h.2.2 K hK, fun he => absurd he e⟩⟩⟩
  let L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn := fun i j l =>
    if i = 0 ∧ j = 1 ∧ l = 3 then K₄ else if i = 0 ∧ j = 2 ∧ l = 3 then K₂
    else if i = 1 ∧ j = 2 ∧ l = 3 then L₃ else L' i j l
  have hL : ∀ i j l, i < j → j < l → F i j l (L i j l) := by
    intro i j l a b
    fin_cases i <;> fin_cases j <;> fin_cases l <;> first
      | exact absurd a (by decide)
      | exact absurd b (by decide)
      | exact hK₄
      | exact hK₂
      | exact hL₃
      | exact (hL' () 0 1 2 (by decide) (by decide)).1
  obtain ⟨hc, hr⟩ := (hL' () 0 1 2 (by decide) (by decide)).2 ⟨rfl, rfl, rfl⟩
  obtain ⟨ht, hrec⟩ := hQ L hL
  obtain ⟨Jr, hr', hnn⟩ := hrec N
  refine ⟨J' 1 2, L 0 1 2, L₃, Jr, fun {_} {_} {_} {_} {_} => ?_⟩
  have h : MiddleMoveInputs N m (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) ![M.w m₀, w, z]
      J₁ (J' 1 2) J₂' J₁' J₂ J₃ (L 0 1 2) K₂ L₃ K₄ Jr (fun _ : Unit => μ) θ' θ'' ℓ
      (fun _ _ => 0) :=
    MiddleMoveInputs.of_quadruple Δ m₀ hw hz hT hwT hzT hTd (fun i j h => (hJ i j h).1)
      (fun i j l a b => hfam i j l _ a b (hL i j l a b)) (fun i j l a b => ht i j l a b N) hr' hnn
      (fun y => by rw [Fintype.sum_unique]; exact hμ y) hθ' hθ'' fun k v => by
        rw [Fintype.sum_unique]
        refine (hsum k v).trans ?_
        simp
  refine ⟨h, ?_⟩
  have hoff := threePoints_offCurves m₀ hw hz
  have hJP : ∀ i k (hik : i < k), (Δ.pairData i k hik.ne).IsPath (J i k) := fun i k hik =>
    (hJ i k hik).1
  have hsub : Subsingleton (Fin M.k) := by
    rw [hk]
    infer_instance
  have hone : (∑ _i : Unit, single μ (1 : ZMod 2)) = single μ 1 := by simp
  refine reflects_middleMoveMap M.w m₀ hN h.family₀ h.family₁ h.family₂ h.crosses₀₁ h.crosses₁₂
    h.crosses₀₂ rfl
    ((hd N 1 (by decide)).add_points (f := fun _ => 0) (fun _ => rfl)
      (weight_baseValue_eq_zero (N := N)) (hoff 0 1) fun _ _ t a _ =>
        threePoints_disc_nonneg Δ m₀ hw hz (by decide) (hJP 0 1 (by decide)) t a)
    ((hd N 2 (by decide)).add_points (f := fun _ => 0) (fun _ => rfl)
      (weight_baseValue_eq_zero (N := N)) (hoff 0 2) fun _ _ t a _ =>
        threePoints_disc_nonneg Δ m₀ hw hz (by decide) (hJP 0 2 (by decide)) t a)
    h.triangles₁ h.label_old h.label_new h.label_move ?_ ?_
  · rw [hone]
    exact hc
  · intro v
    rw [hone]
    exact hr v

namespace IsStepSystem

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {Ns : ℤ} {ε b' b η : ℝ}
  {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}
  (D : IsStepSystem T φT ι F a₀ δ₀ σ q Ns ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)
  {B : Set S} {V : Set (SymmetricProductSpace S (t + 1))}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

include D

/-- **The move back of a step of the bridge** on common data, at some corner at which it is
injective. -/
theorem exists_bridgeBack [Fact (1 ≤ (3 : ℝ≥0∞))] {x₀ : S}
    {hx₀ : ∀ i, x₀ ∉ circleSet (stepFamilies F v' v γ' γ i)}
    (hseg : ∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i : Fin 4, (θ ≠ 0 ∨ i ≠ 3) →
      F.band F.μ (F.s₀, θ) ∉ circleSet (stepFamilies F v' v γ' γ i))
    (hadm : (D.quadruple x₀ hx₀).IsAdmissible)
    (Δ : MultiAnalyticData (D.quadruple x₀ hx₀)) (hB : Δ.marked = B) (hV : Δ.nearDiagonal = V)
    (hg : Δ.metric = g) (I : MinusParity.SystemInputs) (hfacts : Plus.HasPlusTriangleFacts)
    {N m : ℕ} (hN : 0 < N)
    {h₀₁ : ∃ J, IsNearlySymmetric (range ∘ F.lower) (range ∘ waveFamily F v' γ') B V g J}
    {h₁₂ : ∃ J, IsNearlySymmetric (range ∘ waveFamily F v' γ') (range ∘ waveFamily F v γ) B V g J}
    {h₀₂ : ∃ J, IsNearlySymmetric (range ∘ F.lower) (range ∘ waveFamily F v γ) B V g J}
    {θ : Gen (waveFamily F v' γ') (waveFamily F v γ)}
    (hinj : IsInjectiveTriangle (range ∘ F.lower) (range ∘ waveFamily F v' γ')
      (range ∘ waveFamily F v γ) (fun _ : Fin 1 => x₀) B V g h₀₁ h₁₂ h₀₂ θ) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S (t + 1))),
      ∃ G₁ G₂ : (ℝ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) → Prop,
      HoldsForGenericPath h₀₁ G₁ ∧ HoldsForGenericPath h₀₂ G₂ ∧
      ∀ J₁ ∈ O, ∀ J₂ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ → G₁ J₁ → G₂ J₂ →
        ∀ [Fintype (Gen F.lower (waveFamily F v' γ'))] [Fintype (Gen F.lower (waveFamily F v γ))],
        ∃ K : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x,
          levelMap (coefficientsAt (middleMoveMap N m F.lower (waveFamily F v' γ')
                (waveFamily F v γ) ![x₀, F.wPoint, F.zPoint] K fun _ : Unit => θ))
                Flavour.hat.levels ∘ₗ
              levelMap (coefficientsAt (middleDifferential N m F.lower (waveFamily F v' γ')
                ![x₀, F.wPoint, F.zPoint] J₁)) Flavour.hat.levels =
            levelMap (coefficientsAt (middleDifferential N m F.lower (waveFamily F v γ)
                ![x₀, F.wPoint, F.zPoint] J₂)) Flavour.hat.levels ∘ₗ
              levelMap (coefficientsAt (middleMoveMap N m F.lower (waveFamily F v' γ')
                (waveFamily F v γ) ![x₀, F.wPoint, F.zPoint] K fun _ : Unit => θ))
                Flavour.hat.levels ∧
          ∀ u, levelMap (coefficientsAt (middleDifferential N m F.lower (waveFamily F v' γ')
              ![x₀, F.wPoint, F.zPoint] J₁)) Flavour.hat.levels u = 0 →
            levelMap (coefficientsAt (middleMoveMap N m F.lower (waveFamily F v' γ')
                (waveFamily F v γ) ![x₀, F.wPoint, F.zPoint] K fun _ : Unit => θ))
                Flavour.hat.levels u ∈
              LinearMap.range (levelMap (coefficientsAt (middleDifferential N m F.lower
                (waveFamily F v γ) ![x₀, F.wPoint, F.zPoint] J₂)) Flavour.hat.levels) →
            u ∈ LinearMap.range (levelMap (coefficientsAt (middleDifferential N m F.lower
              (waveFamily F v' γ') ![x₀, F.wPoint, F.zPoint] J₁)) Flavour.hat.levels) := by
  obtain ⟨hw, hz, U, hU, hwU, hzU, hUd⟩ := segment_properties hseg
  subst hB hV hg
  have hgen : IsGenericallyInjective Δ θ := hinj
  obtain ⟨O, hO, G₁, G, G₂, h₁, h, h₂, hback⟩ := hgen.exists_backMove I rfl hadm hfacts
    (0 : Fin 1) (w := F.wPoint) (z := F.zPoint) hw hz hU hwU hzU hUd
  refine ⟨O, hO, G₁, G₂, h₁, h₂, fun J₁ o₁ J₂ o₂ p₁ p₂ g₁ g₂ i₁ i₂ => ?_⟩
  obtain ⟨J', hJ'⟩ := HS.exists_paths Δ hO (fun (_ : Unit) i j _ J => i = 1 ∧ j = 2 → G J)
    fun _ i j hij => by
    by_cases e : i = 1 ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := e
      obtain ⟨U', hU', hd', hUP⟩ := h
      exact ⟨U', hU', hd', fun J hJ _ => hUP J hJ⟩
    · exact HS.holdsForGenericPath_of_forall _ fun _ he => absurd he e
  obtain ⟨oJ, pJ, gJ⟩ := hJ' 1 2 (by decide)
  obtain ⟨Kr, -, hK⟩ := @hback J₁ o₁ (J' 1 2) oJ J₂ o₂ p₁ pJ p₂ g₁ (gJ () ⟨rfl, rfl⟩) g₂ N m hN
    i₁ i₂
  exact ⟨Kr, hK⟩

/-- **A step of the bridge** on common data: where the corners are cycles with labelled products
and the corners of the move and of some move back are injective, the move has its inputs and is
bijective on hat homology. -/
theorem exists_bridgeMove [Fact (1 ≤ (3 : ℝ≥0∞))] {x₀ : S}
    {hx₀ : ∀ i, x₀ ∉ circleSet (stepFamilies F v' v γ' γ i)}
    (hseg : ∀ θ ∈ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i : Fin 4, (θ ≠ 0 ∨ i ≠ 3) →
      F.band F.μ (F.s₀, θ) ∉ circleSet (stepFamilies F v' v γ' γ i))
    (hadm : (D.quadruple x₀ hx₀).IsAdmissible)
    (Δ : MultiAnalyticData (D.quadruple x₀ hx₀)) (hB : Δ.marked = B) (hV : Δ.nearDiagonal = V)
    (hg : Δ.metric = g)
    (Δ' : MultiAnalyticData (D.symm.quadruple x₀ (notMem_symm hx₀))) (hB' : Δ'.marked = B)
    (hV' : Δ'.nearDiagonal = V) (hg' : Δ'.metric = g)
    (I : MinusParity.SystemInputs) (hfacts : Plus.HasPlusTriangleFacts) {N m : ℕ} (hN : 0 < N)
    (hns : ∀ i j : Fin 4, ∃ J, IsNearlySymmetric (range ∘ stepFamilies F v' v γ' γ i)
      (range ∘ stepFamilies F v' v γ' γ j) B V g J)
    {h₂₁ : ∃ J, IsNearlySymmetric (range ∘ waveFamily F v γ) (range ∘ waveFamily F v' γ') B V g J}
    {μ : Gen (waveFamily F v' γ') (waveFamily F v γ)}
    (hinj : IsInjectiveTriangle (range ∘ F.lower) (range ∘ waveFamily F v' γ')
      (range ∘ waveFamily F v γ) (fun _ : Fin 1 => x₀) B V g (hns 0 1) (hns 1 2) (hns 0 2) μ)
    {μ' : Gen (waveFamily F v γ) (waveFamily F v' γ')}
    (hinj' : IsInjectiveTriangle (range ∘ F.lower) (range ∘ waveFamily F v γ)
      (range ∘ waveFamily F v' γ') (fun _ : Fin 1 => x₀) B V g (hns 0 2) h₂₁ (hns 0 1) μ')
    {ι' : Type*} {θ' : ι' → Gen (waveFamily F v' γ') F.core}
    {θ'' : ι' → Gen (waveFamily F v γ) F.core} {ℓ : ι' → ZMod m}
    (hprod : ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S (t + 1))),
      ∃ P₁₂ P₂₃ P₁₃ : (ℝ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) → Prop,
      HoldsForGenericPath (hns 1 2) P₁₂ ∧ HoldsForGenericPath (hns 2 3) P₂₃ ∧
      HoldsForGenericPath (hns 1 3) P₁₃ ∧
      ∀ J₁ ∈ O, ∀ J₂ ∈ O, ∀ J₃ ∈ O, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        P₁₂ J₁ → P₂₃ J₂ → P₁₃ J₃ →
        (∀ y, discSum (twistedValue N m) (waveFamily F v' γ') (waveFamily F v γ)
          ![x₀, F.wPoint, F.zPoint] J₁ μ y = 0) ∧
        (∀ k y, discSum (twistedValue N m) (waveFamily F v' γ') F.core
          ![x₀, F.wPoint, F.zPoint] J₃ (θ' k) y = 0) ∧
        (∀ k y, discSum (twistedValue N m) (waveFamily F v γ) F.core
          ![x₀, F.wPoint, F.zPoint] J₂ (θ'' k) y = 0) ∧
        ∀ Q, HoldsForGenericTriangleFamily (range ∘ waveFamily F v' γ')
            (range ∘ waveFamily F v γ) (range ∘ F.core) B V g J₁ J₂ J₃ Q →
          ∃ L, Q L ∧ ∀ [DecidableEq (Gen (waveFamily F v' γ') F.core)] k u,
            triangleSum (twistedValue N m) (waveFamily F v' γ') (waveFamily F v γ) F.core
              ![x₀, F.wPoint, F.zPoint] L μ (θ'' k) u =
              if u = θ' k then AddMonoidAlgebra.single (ℓ k) 1 else 0) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S (t + 1))),
      ∃ G₁ G₁' G₂ G₂' G₃ : (ℝ → ∀ x : SymmetricProductSpace S (t + 1),
        TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x) → Prop,
      HoldsForGenericPath (hns 0 1) G₁ ∧ HoldsForGenericPath (hns 0 2) G₁' ∧
      HoldsForGenericPath (hns 1 3) G₂ ∧ HoldsForGenericPath (hns 2 3) G₂' ∧
      HoldsForGenericPath (hns 0 3) G₃ ∧
      ∀ J₁ ∈ O, ∀ J₁' ∈ O, ∀ J₂ ∈ O, ∀ J₂' ∈ O, ∀ J₃ ∈ O,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁' →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂ →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₂' →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₃ →
        G₁ J₁ → G₁' J₁' → G₂ J₂ → G₂' J₂' → G₃ J₃ → ∃ F₁ F₂,
        HoldsForGenericTriangleFamily (range ∘ F.lower) (range ∘ waveFamily F v' γ')
          (range ∘ F.core) B V g J₁ J₂ J₃ F₁ ∧
        HoldsForGenericTriangleFamily (range ∘ F.lower) (range ∘ waveFamily F v γ)
          (range ∘ F.core) B V g J₁' J₂' J₃ F₂ ∧
        ∀ K₄ K₂, F₁ K₄ → F₂ K₂ →
        ∃ (Jm : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
          (K₁ K₃ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x)
          (Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
            TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x),
          (∀ [Fintype (Gen (waveFamily F v' γ') (waveFamily F v γ))]
            [Fintype (Gen (waveFamily F v' γ') F.core)]
            [DecidableEq (Gen (waveFamily F v' γ') F.core)],
            MiddleMoveInputs N m F.lower (waveFamily F v' γ') (waveFamily F v γ) F.core
              ![x₀, F.wPoint, F.zPoint] J₁ Jm J₂' J₁' J₂ J₃ K₁ K₂ K₃ K₄ Jr
              (fun _ : Unit => μ) θ' θ'' ℓ (fun _ _ => 0)) ∧
          IsHatBijective
            (coefficientsAt (middleDifferential N m F.lower (waveFamily F v' γ')
              ![x₀, F.wPoint, F.zPoint] J₁))
            (coefficientsAt (middleDifferential N m F.lower (waveFamily F v γ)
              ![x₀, F.wPoint, F.zPoint] J₁'))
            (coefficientsAt (middleMoveMap N m F.lower (waveFamily F v' γ') (waveFamily F v γ)
              ![x₀, F.wPoint, F.zPoint] K₁ fun _ : Unit => μ)) := by
  classical
  obtain ⟨O', hO', Gb', Gb, gb', gb, hback⟩ := D.symm.exists_bridgeBack
    (fun θ hθ i hi => by
      rw [stepFamilies_symm]
      refine hseg θ hθ _ (hi.imp_right fun hi e => hi ?_)
      exact (Equiv.swap (1 : Fin 4) 2).injective (e.trans (by decide)))
    (D.isAdmissible_symm hx₀ hadm) Δ' hB' hV' hg' I hfacts (m := m) hN hinj'
  obtain ⟨hw, hz, U, hU, hwU, hzU, hUd⟩ := segment_properties hseg
  -- only one system of data in what `subst` carries along, else the kernel compares the two
  clear hB' hV' hg' hinj'
  subst hB hV hg
  have hgen : IsGenericallyInjective Δ μ := hinj
  obtain ⟨O, hO, G₁, G₁', G₂, G₂', G₃, g₁, g₁', g₂, g₂', g₃, h⟩ :=
    hgen.exists_generic_move I rfl hadm hfacts (0 : Fin 1) (w := F.wPoint) (z := F.zPoint) hw hz
      hU hwU hzU hUd hN hprod
  refine ⟨O ∩ O', inter_mem hO hO', fun J => G₁ J ∧ Gb J, fun J => G₁' J ∧ Gb' J, G₂, G₂', G₃,
    generic_and Δ (i := 0) (j := 1) (by decide) g₁ gb,
    generic_and Δ (i := 0) (j := 2) (by decide) g₁' gb', g₂, g₂', g₃, ?_⟩
  intro J₁ o₁ J₁' o₁' J₂ o₂ J₂' o₂' J₃ o₃ p₁ p₁' p₂ p₂' p₃ q₁ q₁' q₂ q₂' q₃
  obtain ⟨F₁, F₂, hF₁, hF₂, hin⟩ :=
    h J₁ o₁.1 J₁' o₁'.1 J₂ o₂.1 J₂' o₂'.1 J₃ o₃.1 p₁ p₁' p₂ p₂' p₃ q₁.1 q₁'.1 q₂ q₂' q₃
  refine ⟨F₁, F₂, hF₁, hF₂, fun K₄ K₂ k₄ k₂ => ?_⟩
  obtain ⟨Jm, K₁, K₃, Jr, hK⟩ := hin K₄ K₂ k₄ k₂
  have hfin : ∀ i j : Fin 4, i ≠ j → Finite (Gen (stepFamilies F v' v γ' γ i)
      (stepFamilies F v' v γ' γ j)) := fun i j hij =>
    (finite_generators (D.isCurveFamily i) (D.isCurveFamily j) (D.crosses i j hij)).to_subtype
  have : Finite (Gen F.lower (waveFamily F v' γ')) := hfin 0 1 (by decide)
  have : Finite (Gen F.lower (waveFamily F v γ)) := hfin 0 2 (by decide)
  let f₀₁ := Fintype.ofFinite (Gen F.lower (waveFamily F v' γ'))
  let f₀₂ := Fintype.ofFinite (Gen F.lower (waveFamily F v γ))
  refine ⟨Jm, K₁, K₃, Jr, fun {i₁₂} {i₁₃} {d₁₃} => (@hK i₁₂ i₁₃ d₁₃ f₀₁ f₀₂).1, ?_⟩
  have : Finite (Gen (waveFamily F v' γ') (waveFamily F v γ)) := hfin 1 2 (by decide)
  have : Finite (Gen (waveFamily F v' γ') F.core) := hfin 1 3 (by decide)
  obtain ⟨-, hfc, hfr⟩ := @hK (Fintype.ofFinite (Gen (waveFamily F v' γ') (waveFamily F v γ)))
    (Fintype.ofFinite (Gen (waveFamily F v' γ') F.core)) (Classical.decEq _) f₀₁ f₀₂
  obtain ⟨Kr, hgc, hgr⟩ := @hback J₁' o₁'.2 J₁ o₁.2 p₁' p₁ q₁'.2 q₁.2 f₀₂ f₀₁
  exact isHatBijective_of_injective hfc hgc hfr hgr

end IsStepSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
