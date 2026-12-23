/-
The official maps of a cube of resolutions count the solutions over the passages between the walls.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.PointSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.CountedPassages
import Canon.Lemmas.FurtherProofs.SingularCube.DataSigns
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialMembers
import Canon.Lemmas.FurtherProofs.SingularCube.PairMap
import Canon.Lemmas.FurtherProofs.SingularCube.PassageForm

/-!
# The official maps count solutions over passages

The official map between two vertices of a cube of resolutions and the numbers of solutions over the
passage between the walls of these vertices agree up to a sign. The signs of the three sides of a
triangle of vertices have a fixed product.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_numbers`
-/

open Set Manifold Metric SingularInstanton TranslationFamily
open scoped Manifold ContDiff Topology Quaternion
open FurtherProofs.InstantonKnot (Slab lastSign productSign lineSign frameSign)

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace Bordism

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

private theorem isManifold_cylinder : IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (ℝ × S3) := inferInstance

attribute [local instance] isManifold_cylinder

variable {P : Diagram.PD} {o : P.Orientation} {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × S3) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × S3)}
  {χ : (P.Crossing → Fin 2) → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  {w : Set S3} {f₁ : R.ground.Space → ℍ[ℝ]}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch}
  {r : ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {L : Slab r} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}

variable [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]

/-- The number of differences of two vertices. -/
private theorem card_differing_add {N : ℕ} {v z u : Fin N → Fin 2} (h₁ : u ≤ z) (h₂ : z ≤ v) :
    (differing v u).card = (differing v z).card + (differing z u).card := by
  rw [differing_eq_union h₂ h₁, Finset.card_union_of_disjoint]
  refine Finset.disjoint_left.2 fun i hi hi' => ?_
  have key : ∀ a b c : Fin 2, c ≤ b → b ≤ a → a ≠ b → b ≠ c → False := by decide
  exact key _ _ _ (h₁ i) (h₂ i) (mem_differing.1 hi) (mem_differing.1 hi')

/-- The signs of the pairs of vertices of a cube, for given signs of the vertices. -/
private theorem exists_pairUnits {N : ℕ} {e : ℤ} (he : IsUnit e) (s : (Fin N → Fin 2) → ℤˣ) :
    ∃ κ : (Fin N → Fin 2) → (Fin N → Fin 2) → ℤˣ,
      (∀ ⦃v z u⦄, u < z → z < v → (κ v z * κ z u * κ v u : ℤ) = e) ∧
      ∀ ⦃v u⦄ (k : ℕ), k + 1 = (differing v u).card → (κ v u : ℤ) = e ^ k * (s v * s u) := by
  obtain ⟨e, rfl⟩ := he
  refine ⟨fun v u => e ^ ((differing v u).card - 1) * (s v * s u), fun v z u h₁ h₂ => ?_,
    fun v u k hk => by simp [← hk]⟩
  have h1 := card_differing_add h₁.le h₂.le
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_lt (differing_nonempty h₂).card_pos
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_lt (differing_nonempty h₁).card_pos
  rw [← Units.val_mul, ← Units.val_mul]
  congr 1
  beta_reduce
  rw [h1, ha, hb]
  have h2 (x : ℤˣ) : x * x = 1 := Int.units_mul_self x
  calc _ = e ^ a * e ^ b * e ^ (a + b + 1) * ((s v * s v) * (s z * s z) * (s u * s u)) := by
        rw [show 0 + a + 1 - 1 = a by omega, show 0 + b + 1 - 1 = b by omega,
          show 0 + a + 1 + (0 + b + 1) - 1 = a + b + 1 by omega]
        ac_rfl
    _ = e := by
        rw [h2 (s v), h2 (s z), h2 (s u), mul_one, mul_one, mul_one, ← pow_add, pow_succ,
          ← mul_assoc, h2, one_mul]

/-- Without critical points there are no chains. -/
private theorem subsingleton_floerChain {X : ResolutionCubeData P o} {v : P.Crossing → Fin 2}
    (h : ¬(criticalSet (X.ball v).arcLink.complement (X.aux v).metric (X.model v)
      (X.aux v).perturbation).Nonempty) : Subsingleton (FloerChain (X.aux v) (X.field v)) := by
  have : IsEmpty (Generator (X.ball v).arcLink.complement (X.aux v).metric (X.model v)
      (X.aux v).perturbation (unitField (X.aux v).metric (X.field v).toFun) (X.aux v).basepoint) :=
    ⟨fun p => h ⟨_, p.mem_criticalSet⟩⟩
  rw [FloerChain, AuxData.tame_eq (X.isTame v)]
  exact (QuotientAddGroup.mk_surjective (s := _)).subsingleton

/-- **The numbers of solutions** over the passages between the walls are those of the official maps,
up to signs. -/
theorem SaddleCube.Realization.HasMetrics.exists_numbers (h : R.HasMetrics X Ψ χ)
    (hf₁ : R.ground.IsMarkedBy w f₁) (hw : ∀ v, (Z.link v).arc '' Icc 0 1 = w)
    (hβ : Z.IsBaseClock β)
    (hG : ∀ p : ℝ × S3, (R.withSteps hs).graph 1 p.2 ≤ p.1 + 3 →
      G.toFun p = 1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1)
    (hr : 0 < r) (hf : L.IsNeckClock g f)
    (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
      (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
    (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
      ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
    -- the slices of the vertices and their perturbations
    {S : ∀ v : P.Crossing → Fin 2, VertexSlice X (R.vertex (raise _ v)) v}
    {k : ∀ v : P.Crossing → Fin 2, (R.vertex (raise _ v)).Space → ℍ[ℝ]}
    (hS : ∀ v, (S v).IsLiftedBy w f₁ (R.homeo _) (χ v) (k v))
    {V : ∀ v : lastLinks P.numCrossings 5, TermSpace (R.slice (pictures v.1)).datum}
    {Φ : (P.Crossing → Fin 2) → ℕ → Form → ℝ} {C : (P.Crossing → Fin 2) → ℕ → ℝ}
    (hV : ∀ v, (S v).HasTerms (V (lastLink v)) (Φ v) (C v))
    {d : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → PairTerm P.numCrossings} {T T' : ℝ}
    (hd : ∀ v u, u < v → (d v u).IsFor T' v u) (hT : 4 * (r + 5) + 2 ≤ T)
    -- the orientations
    {Ω : ℝ × S3 → PiLp 2 fun _ : Fin 3 => ℝ}
    {D : ∀ v : lastLinks P.numCrossings 5, (R.slice (pictures v.1)).datum.NormalSigns}
    {c : ∀ v : P.Crossing → Fin 2,
      FloerChain (X.aux v) (X.field v) ≃+ (R.slice (pictures (lastLink v).1)).Chain}
    {p : ∀ ⦃v u : lastLinks P.numCrossings 5⦄, u < v → Passage (K v) (K u)}
    (hD : AreDataSigns S Ψ Ω D c p)
    -- the families
    {Q : ∀ ⦃v u : lastLinks P.numCrossings 5⦄ (h : u < v),
      Family (p h).bundle (Times (changes v.1 u.1))}
    (hQ : ∀ ⦃v u⦄ (h : u < v) l, (p h).HasClock
      (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
      (cubeClock β f ((R.withSteps hs).place r) _ _ l) ((Q h).metric l))
    (hQd : ∀ ⦃v u⦄ (h : u < v), (p h).HasCubeTerms
      (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
      (S := fun v => R.slice (pictures v)) T V d (Q h))
    (hQi : ∀ ⦃v u⦄ (h : u < v),
      (Q h).IsIn (p h).ends (p h).late ((p h).dataOff (⋃ v, (K v).core)ᶜ))
    (hQc : ∀ ⦃v u⦄ (h : u < v), (p h).IsComplete (Q h) 3)
    -- the perturbations of the edges
    (hFe : ∀ v u (h : u < v), (differing v u).card = 1 → ∀ τ t,
      ∀ B ∈ sliceConnections (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric)
        X.model v u τ t,
        staticPerturbation (fun s => (X.ball s).arcLink.complement) (fun s => (X.aux s).metric) v u
          (familyFunction T (fun s => (X.aux s).perturbation) Φ C (collarTerm d) v u) τ t B =
            (X.cobordism v u h.le).perturbation (t - ∑ i ∈ differing v u, τ i) B)
    -- the functions of the pieces
    {φ : P.Crossing → ℍ[ℝ] → ℝ} (hφ : IsPieceFunctions (pieceBall X) φ)
    (hφc : ∀ i, ContDiff ℝ ∞ (φ i))
    (hφ' : ∀ i j, ∀ x ∈ pieceBall X j, ∀ᶠ y in 𝓝 x, φ i y = φ i x) :
    ∃ κ : (P.Crossing → Fin 2) → (P.Crossing → Fin 2) → ℤˣ,
      (∀ ⦃v z u⦄, u < z → z < v →
        (κ v z * κ z u * κ v u : ℤ) = -(productSign Unit ℝ * lastSign Unit)) ∧
      ∀ ⦃v u⦄ (h : u < v) (k : ℕ), k + 1 = (differing v u).card → ∀ x,
        c u (pairMap X (familyFunction T (fun s => (X.aux s).perturbation) Φ C (collarTerm d)) φ
          v u h x) = (κ v u * (quotientSign k * (-1) ^ (k * (k - 1) / 2)) *
            frameSign (timesBasis h) : ℤ) •
              ofMatrix ((p (lastLink_lt.2 h)).number (hQc (lastLink_lt.2 h))) (c v x) := by
  have h1 (v : P.Crossing → Fin 2) : ∃ ε : ℤˣ, (criticalSet (X.ball v).arcLink.complement
      (X.aux v).metric (X.model v) (X.aux v).perturbation).Nonempty → ∃ D' cls σ₀ σ,
        (S v).AreSigns D' (D (lastLink v)) ∧ (S v).HasFramedChains (c v) D' cls σ₀ σ ∧
          σ₀ (X.base v) = ε := by
    by_cases h1 : (criticalSet (X.ball v).arcLink.complement (X.aux v).metric (X.model v)
      (X.aux v).perturbation).Nonempty
    · obtain ⟨D', cls, σ₀, σ, h2, h3⟩ := (hD.isSignedBy v).exists_areSigns h1
      obtain ⟨ε, hε⟩ := h3.isUnit_base
      exact ⟨ε, fun _ => ⟨D', cls, σ₀, σ, h2, h3, hε.symm⟩⟩
    · exact ⟨1, fun h => (h1 h).elim⟩
  choose ε hε using h1
  have he : IsUnit (-lineSign) := by
    rcases InstantonKnot.lineSign_eq_one_or with h | h <;> simp [h]
  obtain ⟨κ, hκ, hκ'⟩ := exists_pairUnits he ε
  refine ⟨κ, fun v z u h₁ h₂ => (hκ h₁ h₂).trans
    (congrArg Neg.neg InstantonKnot.productSign_mul_lastSign.symm), fun v u hvu k hk x => ?_⟩
  by_cases h₁ : (criticalSet (X.ball v).arcLink.complement (X.aux v).metric (X.model v)
    (X.aux v).perturbation).Nonempty
  swap
  · have := subsingleton_floerChain h₁
    rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero, map_zero, smul_zero]
  by_cases h₀ : (criticalSet (X.ball u).arcLink.complement (X.aux u).metric (X.model u)
    (X.aux u).perturbation).Nonempty
  swap
  · have := subsingleton_floerChain h₀
    have := (c u).symm.toEquiv.subsingleton
    exact Subsingleton.elim _ _
  obtain ⟨D₁, cls₁, σ₀₁, σ₁, h1, h1', h1''⟩ := hε v h₁
  obtain ⟨D₀, cls₀, σ₀₀, σ₀, h0, h0', h0''⟩ := hε u h₀
  have hl := lastLink_lt.2 hvu
  have hψ := isPartition_completion (differing_nonempty hvu) hφ hφc
  obtain ⟨t, ht, hte, hts, B, b, hB, hBt⟩ := hD.belongsTo hl
  have hm (τ : parameterSpace (differing v u)) : ∃ m : PairMember (S v) (S u) hvu
      (familyFunction T (fun s => (X.aux s).perturbation) Φ C (collarTerm d) v u) φ
      (completion (differing v u) φ) (p hl).ends (Q hl) τ,
      m.IsOrientedBy D₁ D₀ ((p hl).signs.signs (hQc hl).isIn.toIsOver) := by
    have h2 := h.exists_pairMember hf₁ hw hβ hG hr hf hK hKm hS hV hd hT hvu (hQ hl)
      (hQd hl) (hQi hl) (hQc hl).isCylindricalAfter hφ hφ' hψ τ
    obtain ⟨m, hm⟩ := h2
    have h3 := h.isFormOver_passage hβ hG hr hf hK hKm hvu (hQ hl (pieceTimes hvu.le τ))
      hD.isDataForm
    have h4 : t.toFun = fun x : (p hl).part => Ω x.1 := funext ht
    exact ⟨m, hm.isOrientedBy ((p hl).signs.isCoherent (hQc hl).isIn.toIsOver) h1 h0
      hte hB hBt (by rw [h4]; exact h3) (hts (hQc hl).isIn.toIsOver)⟩
  have h3 := pairMap_apply
    (f := familyFunction T (fun s => (X.aux s).perturbation) Φ C (collarTerm d)) (χ := φ) hψ
    (isFamilyBetween_pair X hvu hψ (isPairFunction (fun s => (hV s).isPerturbationSpace)
      (isCollarTerm_collarTerm fun v u h => (hd v u h).mono (le_max_right T T')) (le_max_left T T')
        (by linarith) hvu.le))
    (fun h t B hB => (hFe v u hvu h 0 t B hB).trans (by simp)) hm
    ((p hl).isCounted ConeManifold.isLocallyDouble (hQc hl)) h1.gives h0.gives h1' h0' hk x
  refine h3.trans (congrArg₂ (· • ·) ?_ (congrArg (fun K => ofMatrix K (c v x))
    (funext₂ fun s t => ((p hl).number_eq (hQc hl) s t).symm)))
  rw [hκ' k hk, h1'', h0'']

end FurtherProofs.SingularCube
