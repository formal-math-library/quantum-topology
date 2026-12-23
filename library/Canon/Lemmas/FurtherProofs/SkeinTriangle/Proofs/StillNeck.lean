/-
A neck round three changes of a cube and of the example.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubeChange
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.TwoHosts
import Canon.Lemmas.FurtherProofs.SkeinTriangle.ExampleHost
import Canon.Lemmas.FurtherProofs.SkeinTriangle.InnerNeck
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Proofs.HostIso
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusFloerSlice

/-!
# A neck round three changes

Three successive changes in one ball of a cube lie inside of a neck.  The same neck lies round the
three changes of the example in the quotient of the three-torus.  Each combination of its maps which
is an isomorphism in the example is one in the cube.

## Main result

* `FurtherProofs.SkeinTriangle.exists_stillNeck`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SkeinTriangle

open SingularCube Orbifold OrbifoldSpace Bordism

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N : ℕ} {X : SaddleCube N} {R : X.Realization 5}
  {h : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {ι : Type}
  {U : ι → Set (ℂ × EuclideanSpace ℝ (Fin 3))} {f : ι → ℂ × EuclideanSpace ℝ (Fin 3) → ℂ}

/-- Without differential an isomorphism of the homology is an isomorphism. -/
private theorem isUnit_of_isHomologyIso {A : Type*} [AddCommGroup A] {φ : AddMonoid.End A}
    (h : IsHomologyIso (0 : A →+ A) 0 φ) : IsUnit φ := by
  have h1 : Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).2 fun a ha => ?_, fun b => ?_⟩
    · obtain ⟨_, h1⟩ := h.1 a 0 rfl ha.symm
      exact h1.symm
    · obtain ⟨a, _, -, h1⟩ := h.2 b rfl
      exact ⟨a, (add_zero _).symm.trans h1⟩
  let e := AddEquiv.ofBijective φ h1
  exact ⟨⟨φ, e.symm.toAddMonoidHom, AddMonoidHom.ext e.apply_symm_apply,
    AddMonoidHom.ext e.symm_apply_apply⟩, rfl⟩

private theorem boundary_torusFloer : torusFloer.boundary = 0 := by
  refine AddMonoidHom.ext fun c => Finsupp.ext fun y => (ofMatrix_apply _ c y).trans ?_
  simp [differential_torusFloer]

/-- **A neck round three changes** of a cube, which is also found round the three changes of the
example.  If a combination of its maps is an isomorphism in the example, then so it is in each
slice. -/
theorem exists_stillNeck (hR : IsAngular h U f R.saddles) {v u : Fin N → Fin 6} {k : Fin N}
    (hvu : (v k : ℕ) = u k + 3) (hvu' : ∀ i ≠ k, v i = u i) {τ : Fin 3 → ℝ}
    (hτ : ∀ i, τ i = eventTime k (⟨u k + i, by have := (v k).isLt; omega⟩ : Fin 5))
    {p₀ : Fin N → ZMod 3} (hp₀ : pictures v = p₀) {t₀ s β : ℝ} (hs : t₀ - s = τ 2 - 5)
    (hs' : t₀ + s = τ 0 + 6) (hβ : β = s + 1 / 2) :
    ∃ m₀ ≥ 5, ∀ m ≥ m₀, ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ {Ψ : Circle × ℂ → S3}
      {ρ : EuclideanSpace ℝ (Fin 3) → ℝ}, IsHost (R.slice p₀).bundle sphereFrame
        (R.equations.cone p₀) (R.homeo p₀) ε m Ψ →
      IsTongueEnd (X.ball k ∘ Knot.saddleTurn 0) ε m Ψ ρ →
      (∀ l ≠ k, Disjoint (range Ψ) (X.ball l '' closedBall 0 (3 / 2))) →
      -- the example
      ∃ (B : EuclideanSpace ℝ (Fin 3) → CircleSphere)
        (S : InstantonKnot.MetricFrame (𝓡 3) CircleSphere 3)
        (D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × CircleSphere))
        (R' : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4)
        (G : QuaternionBundle R')
        (j : OpenPartialHomeomorph (ℝ × torusSlice.Slice) (ConeManifold D))
        (C : ConeStructure (𝓡 3) CircleSphere) (Ψ' : Circle × ℂ → CircleSphere)
        (ρ' : EuclideanSpace ℝ (Fin 3) → ℝ)
        -- the neck
        (J : FloerSlice) (c : OpenPartialHomeomorph (ℝ × J.Space) (ℝ × (R.slice p₀).Space))
        (n : ℝ × J.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (g : ℝ × (R.slice p₀).Space → ℝ) (δ : ℝ)
        (K : Set (R.slice p₀).Space) (a : J.Generator → ℤ)
        (q : J.Generator → J.Generator → J.Generator → ℤ)
        -- the isomorphism
        (e : OpenPartialHomeomorph (R.slice p₀).Space torusFloer.Space)
        (W : (R.slice p₀).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (i : OpenPartialHomeomorph
          (ConeManifold (R.equations.surface X.isSaddleCube 5)) (ConeManifold D))
        (V : ConeManifold (R.equations.surface X.isSaddleCube 5) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
        IsTorusBall B ∧ (∀ q, IsConformalAt (𝓡 3) (torusEquation ∘ B) (R.saddles.still 2) q) ∧
        S.IsOriented torusOrientation ∧ IsTripleStep R.saddles B S τ G j ∧
        (∀ k, ∀ y ∈ C.source k, IsConformalAt (𝓡 3) (C.equation k) torusEquation y) ∧
        IsHost (X := torusSlice.Slice) torusSlice.bundle S C (.refl CircleSphere) ε m Ψ' ∧
        IsTongueEnd (B ∘ Knot.saddleTurn (-(u k : ℕ) - 1)) ε m Ψ' ρ' ∧
        -- properties of the neck
        IsInnerNeck (R.slice p₀) J c n g β δ ∧ J.IsEven ∧ IsCompact K ∧
        (∀ t, ∀ z ∉ K, 1 ≤ g (t, z)) ∧ (∀ z ∈ K, R.homeo p₀ z ∈ range Ψ) ∧
        (∀ x ∈ innerPlace ε, ∀ t, |t| ≤ s → g (t, (R.homeo p₀).symm (Ψ x)) ≤ -1) ∧
        (∀ {N' : FloerSlice} {κ : OpenPartialHomeomorph (R.slice p₀).Space N'.Space}
          {W : (R.slice p₀).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}, IsCopy (R.slice p₀) N' κ W K →
          ∀ {B : Bordism (Sum.elim (fun _ : Unit => N') fun _ : Unit => J)
            (Sum.elim (fun _ : Unit => N') noSlice)} {r r' b},
            B.IsOuter (c.trans ((OpenPartialHomeomorph.refl ℝ).prod κ))
              (fun p => (n p).trans (W (c p).2)) (copyLevel κ g) β →
            B.IsCount r r' b → IsNeckAction a q N'.boundary (neckMap b)) ∧
        (∀ {s : J.Generator → ℤ} {m}, IsNeckAction a q torusFloer.boundary m →
          IsHomologyIso torusFloer.boundary torusFloer.boundary
            (∑ θ, s θ • m θ : AddMonoid.End torusFloer.Chain) →
          ∀ {N' : FloerSlice} {m'}, IsNeckAction a q N'.boundary m' →
            IsHomologyIso N'.boundary N'.boundary (∑ θ, s θ • m' θ : AddMonoid.End N'.Chain)) ∧
        -- properties of the isomorphism
        IsCopy (R.slice p₀) torusFloer e W K ∧
        (∀ x, (R.homeo p₀).symm (Ψ x) ∈ K → e ((R.homeo p₀).symm (Ψ x)) = Ψ' x) ∧
        R.frame.IsPositive R' i ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
        R.bundle.IsCovered G.toMetricBundle i V ∧
        (∀ x ∈ i.source, (i x).1 ∈ Ioo (τ 2 - 6) (τ 0 + 7)) ∧
        ∀ t ∈ Icc (-β) β, ∀ z ∈ K, (t + t₀, R.homeo p₀ z) ∈ i.source ∧
          i (t + t₀, R.homeo p₀ z) = (t + t₀, e z) ∧
            (-1 < g (t, z) → V (t + t₀, R.homeo p₀ z) = W z) := by
  have h12 {a l : Fin 3} (hal : a < l) : τ l + 1 < τ a := by
    rw [hτ, hτ]
    linarith [twenty_le_period 5 k, eventTime_add_period_le (i := k)
      (j := (⟨u k + a, by have := (v k).isLt; omega⟩ : Fin 5))
      (k := (⟨u k + l, by have := (v k).isLt; omega⟩ : Fin 5))
      (Fin.lt_def.2 (Nat.add_lt_add_left hal _))]
  have h₁ : τ 2 + 1 < τ 1 := h12 (by decide)
  have h₀ : τ 1 + 1 < τ 0 := h12 (by decide)
  have hsp : 0 < s := by linarith
  obtain ⟨B, S, C', D, R', G, j, hB, hBQ, hS, hG, hCt, H₁⟩ := hR.exists_isTripleStep h₁ h₀ (u k : ℕ)
  obtain ⟨m₀, hm₀, H₂⟩ := exists_isInnerNeck_of_isHost R.saddles (u k : ℕ)
  refine ⟨m₀, hm₀, fun m hm => ?_⟩
  have hm5 : 5 ≤ m := hm₀.le.trans hm
  obtain ⟨ε₁, hε₁, H₁⟩ := H₁ m hm5
  obtain ⟨ε₂, hε₂, H₂⟩ := H₂ m hm
  obtain ⟨ε₃, hε₃, H₃⟩ := exists_isOpen_isHomologyIso R.saddles (u k : ℕ) hm5
  refine ⟨min (min ε₁ ε₂) (min ε₃ (1 / (4 * m))), by positivity, fun ε hε hεε {Ψ ρ} hΨ hρ hd => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ : (ε ≤ ε₁ ∧ ε ≤ ε₂) ∧ ε ≤ ε₃ ∧ ε ≤ 1 / (4 * m) := by
    simpa only [le_min_iff] using hεε
  have hεm : 2 * ε * m < 1 := by
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  obtain ⟨Ψ', ρ', hΨ', hρ', hC', hD', hG'⟩ := H₁ ε hε h1
  subst hp₀
  -- the changes of the cube
  obtain ⟨hC, hD⟩ := R.showsChanges hvu hΨ hρ hτ hR
  rw [sub_zero] at hC hD
  have hG₀ := R.isHostChange hvu hvu' (by linarith : 1 ≤ m) hΨ hρ hd hτ (a := τ 2 - 2)
    (b := τ 0 + 3) (by linarith) le_rfl (by linarith) le_rfl
  obtain ⟨e, W, i, V, O, he, hi, hV, hiV, hO, hpO, hiΨ, hO'⟩ :=
    hΨ.exists_isCovered_of_showsChanges hε (by linarith) hεm hΨ' hC hC' h₁ h₀ hD hD' hG₀
      (hG' _ _ (by linarith) (by linarith)) (s := τ 2 - 5) (s' := τ 0 + 6) (t := t₀ - β)
      (t' := t₀ + β) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨O₄, hO₄, hpO₄, H₃⟩ := H₃ ε hε h3 hΨ hC
  obtain ⟨O₅, hO₅, hpO₅, hO₅', hO₅c⟩ := exists_open_between_and_isCompact_closure
    (isCompact_place hε m) (hO.inter hO₄) (subset_inter hpO hpO₄)
  obtain ⟨J, c, n, g, δ, h, hJ, hJ4, hg, hgΨ⟩ := H₂ ε hε h2 hΨ hC hO₅ hpO₅ hsp
    (by linarith : s < β)
  let y := R.homeo (pictures v)
  let K : Set (R.slice (pictures v)).Space := y.symm '' (Ψ '' closure O₅)
  have hK : IsCompact K :=
    (hO₅c.image hΨ.isLocalDiffeomorph.contMDiff.continuous).image y.symm.continuous
  have hKx {z} (hz : z ∈ K) : ∃ x ∈ O ∩ O₄, y.symm (Ψ x) = z := by
    obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hz
    exact ⟨x, hO₅' hx, rfl⟩
  have hgK (t : ℝ) (z) (hz : z ∉ K) : 1 ≤ min (g (t, z)) 1 := le_min (hg t z fun h => hz
    ⟨_, image_mono subset_closure h, y.symm_apply_apply z⟩) le_rfl
  obtain ⟨a, q, hup, htr⟩ := H₃ h.min_one hJ hJ4 hK (fun z hz => by
      obtain ⟨x, hx, rfl⟩ := hKx hz
      exact ⟨x, hx.2, (y.apply_symm_apply _).symm⟩) hgK fun x hx t ht =>
    (min_le_left _ _).trans ((hgΨ x hx t (by linarith)).trans (by norm_num))
  have hei {x} (hx : y.symm (Ψ x) ∈ e.source) : e (y.symm (Ψ x)) = Ψ' x := by
    obtain ⟨x', h5, h6⟩ := he.exists_eq hx
    obtain rfl := hΨ.injective (h5.trans (y.apply_symm_apply _))
    exact h6.symm
  refine ⟨B, S, D, R', G, j, C', Ψ', ρ', J, c, n, fun x => min (g x) 1, δ, K, a, q, e, W,
    i.restrOpen {p : ℝ × S3 | p.1 ∈ Ioo (τ 2 - 6) (τ 0 + 7)} (isOpen_Ioo.preimage continuous_fst),
    V, hB, hBQ, hS, hG, hCt, hΨ', hρ', h.min_one, hJ, hK, hgK,
    fun z hz => ?_, fun x hx t ht => (min_le_left _ _).trans (hgΨ x hx t ht), hup,
    fun {s m} hm hs N' m' hm' => ?_, ⟨he.isPositive, he.map_mul, he.isCovered, fun z hz => ?_⟩,
    fun x hx => ?_, hi.restrOpen _, hV, ?_, fun p hp => ?_, fun t ht z hz => ?_⟩
  · obtain ⟨x, -, rfl⟩ := hKx hz
    exact ⟨x, (y.apply_symm_apply _).symm⟩
  · rw [boundary_torusFloer] at hm hs
    exact htr hm (isUnit_of_isHomologyIso hs) hm'
  · obtain ⟨x, hx, rfl⟩ := hKx hz
    exact (hO' x hx.1).1
  · obtain ⟨x', hx', h5⟩ := hKx hx
    exact hei (h5 ▸ (hO' x' hx'.1).1)
  · exact .of_forall fun p hp => ⟨V, .rfl, i, hp.1, .rfl, hiV⟩
  · obtain ⟨x, -, h5⟩ := hiΨ p hp.1
    exact (congrArg Prod.fst h5).symm ▸ hp.2
  · obtain ⟨x, hx, rfl⟩ := hKx hz
    have h5 := (hO' x hx.1).2 (t + t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h6 : y (y.symm (Ψ x)) = Ψ x := y.apply_symm_apply _
    obtain ⟨x', h7, h8⟩ := hiΨ _ h5.1
    obtain rfl := hΨ.injective h7
    refine ⟨⟨h6.symm ▸ h5.1, by linarith [ht.1], by linarith [ht.2]⟩, ?_, fun h9 => ?_⟩
    · exact (congrArg (fun w => i (t + t₀, w)) h6).trans (h8.trans
        (congrArg (Prod.mk (t + t₀)) (hei (hO' _ hx.1).1).symm))
    · refine (congrArg (fun w => V (t + t₀, w)) h6).trans (h5.2 fun h10 h11 => ?_)
      exact (hgΨ _ h11 t (abs_le.2 ⟨by linarith [h10.1], by linarith [h10.2]⟩)).not_gt
        (h9.trans_le (min_le_left _ _))

end FurtherProofs.SkeinTriangle
