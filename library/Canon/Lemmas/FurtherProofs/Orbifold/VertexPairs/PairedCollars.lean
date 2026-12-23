/-
Collars round all vertices of a three-orbifold, in pairs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.TimeInterval
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.BallComplement
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.CollarUnion
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.EvenVertices
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.FlatCollar
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverFlat

/-!
# Pairs of vertices

A closed three-orbifold has an even number of vertices.  They lie in disjoint balls.  The boundaries
of the balls have collars, which are two copies of the product of the line and a disjoint union of
two-spheres with three cone points.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_pairs_isVertexChart`: the balls.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isPair_isVertexChart`: their collars.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Metric Filter Function

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace
open WebHomology (Turnover)
open InstantonKnot (formMap)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [IsNearlyDouble I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T}

/-- **The vertices** of a closed three-orbifold lie in disjoint balls, in pairs. -/
theorem exists_pairs_isVertexChart [CompactSpace X] [T2Space X]
    (hF : ∀ x ∈ singularSet I X, F.IsTwistedAt x) {K : Set X} (hK : IsClosed K)
    (hKI : ∀ x ∈ K, IsDoubleAt I (lift x : Cover I X)) :
    ∃ (m : ℕ) (v : Bool × Fin m ≃ {x : X // ¬IsDoubleAt I (lift x : Cover I X)})
      (φ : Bool × Fin m → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I
        (EuclideanSpace ℝ (Fin 3)) (Cover I X) ∞) (R : Bool × Fin m → ℝ),
      (∀ k, F.IsVertexChart (φ k) (R k) ∧ proj (φ k 0) = (v k : X)) ∧
      Pairwise (onFun Disjoint fun k => (fun z => (proj (φ k z) : X)) '' ball 0 (R k)) ∧
      ∀ k, Disjoint ((fun z => (proj (φ k z) : X)) '' ball 0 (R k)) K := by
  obtain ⟨P, hP, hP'⟩ := IsNearlyDouble.exists_finite (I := I) (X := X)
  have hfin : {x : X | ¬IsDoubleAt I (lift x : Cover I X)}.Finite := hP.subset fun x hx => by
    by_contra h
    exact hx (hP' _ (by rwa [proj_lift]))
  obtain ⟨m, hm⟩ := T.even_ncard_setOf_not_isDoubleAt
  have : Finite {x : X // ¬IsDoubleAt I (lift x : Cover I X)} := hfin.to_subtype
  obtain ⟨v⟩ : Nonempty (Bool × Fin m ≃ {x : X // ¬IsDoubleAt I (lift x : Cover I X)}) := by
    refine Finite.card_eq.1 ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_fin, two_mul, ← hm]
    exact (Nat.card_coe_set_eq _).symm
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  have hd (x : X) : ∀ᶠ y in 𝓝[≠] x, IsDoubleAt I (lift y : Cover I X) := by
    refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [(hfin.subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds
      fun h => h.2 rfl] with y hy hyx
    by_contra h
    exact hy ⟨h, hyx⟩
  choose φ R h1 h2 h3 using fun k : Bool × Fin m => exists_isVertexChart F (x := (v k : X))
    (IsNearlyDouble.hasOrder _) (v k).2 (hd _) (.of_forall hF) (V := U (v k) ∩ Kᶜ)
    (inter_mem ((hU _).2.mem_nhds (hU _).1) (hK.isOpen_compl.mem_nhds fun h => (v k).2 (hKI _ h)))
  refine ⟨m, v, φ, R, fun k => ⟨h1 k, h2 k⟩, fun k l hkl => ?_, fun k => ?_⟩
  · refine (hUd (v k).2 (v l).2 fun h => hkl (v.injective (Subtype.ext h))).mono ?_ ?_
    all_goals rintro _ ⟨z, hz, rfl⟩
    exacts [(h3 k z hz).1, (h3 l z hz).1]
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (h3 k z hz).2

/-- **Collars of the balls round the vertices.**  In the collar `u false` the spheres grow with the
time, in `u true` they shrink.  Over the collars there are frames in which a connection that is flat
over the balls is zero. -/
theorem exists_isPair_isVertexChart {ι : Type} [Finite ι] [Nonempty ι]
    {φ : Bool × ι → PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I
      (EuclideanSpace ℝ (Fin 3)) (Cover I X) ∞} {R : Bool × ι → ℝ}
    (hφ : ∀ k, F.IsVertexChart (φ k) (R k))
    (hd : Pairwise (onFun Disjoint fun k => (fun z => (proj (φ k z) : X)) '' ball 0 (R k)))
    (hF : ∀ x ∈ singularSet I X, F.IsTwistedAt x) :
    ∃ (_ : OrbifoldSpace (𝓡 2) (Σ _ : ι, Turnover)) (S : MetricFrame (𝓡 2) (Σ _ : ι, Turnover) 2)
      (S₀ : MetricFrame (𝓡 2) Turnover 2) (G : QuaternionBundle S)
      (u : Bool → OpenPartialHomeomorph (ℝ × Σ _ : ι, Turnover) X) (r : ℝ → ℝ),
      (∀ i, S₀.IsPositive S (summand (fun _ => Turnover) i)) ∧ (∀ i j x, G.curvature 0 i j x = 0) ∧
      (∀ p, (lift p : Cover (𝓡 2) (Σ _ : ι, Turnover)) ∉ regular → G.IsTwistedAt p) ∧
      Join.IsPair u ∧ (∀ b, S.cylinder.IsPositive T (u b)) ∧
      (StrictMono r ∧ Continuous r ∧ r 0 = 1 / 2 ∧ ∀ t, r t ∈ Ioo 0 1) ∧
      (∀ b i t, range (fun s => u b (t, ⟨i, s⟩)) =
        (fun z => (proj (φ (b, i) z) : X)) '' sphere 0 (R (b, i) * r (cond b (-t) t))) ∧
      ∀ A, F.IsFlatOver (⋃ k, (fun z => (proj (φ k z) : X)) '' ball 0 (R k)) A → ∀ b,
        ∃ (m : ℝ × (Σ _ : ι, Turnover) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
          (B : ℝ × (Σ _ : ι, Turnover) → Matrix (Fin 3) (Fin 3) ℝ)
          (c : ℝ × (Σ _ : ι, Turnover) → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]),
          G.cylinder.IsBundleMap F (u b) m B c ∧
            ∀ p, formMap (B p) (m p).symm (A (u b p)) + c p = 0 := by
  let _ := Turnover.action
  obtain ⟨T₂, -⟩ := Turnover.exists_isTwistedAt
  obtain ⟨S₀, G₀, -, hG₀, h0⟩ :=
    Turnover.isFiniteQuotient_map.exists_isTwistedAt_of_curvature_eq_zero (I := 𝓡 2) T₂
  obtain ⟨_, S, G, hG⟩ := exists_sigma_isIdentification (ι := ι) fun _ => G₀
  have hXs := IsNearlyDouble.isSharp (I := I) (X := X)
  -- the long collars
  choose w hw hwc hws using fun k : Bool × ι => (hφ k).exists_collar hXs S₀ (c := cond k.1 1 (-1))
    (by cases k.1 <;> simp)
  have hw1 (k : Bool × ι) (p : ℝ × Turnover) : p ∈ (w k).source := (hwc k).source_eq.ge (mem_univ p)
  have hwb (k : Bool × ι) : (w k).target ⊆ (fun z => (proj (φ k z) : X)) '' ball 0 (R k) := by
    intro x hx
    rw [← (w k).right_inv hx]
    have h1 := (hws k ((w k).symm x).1).le (mem_image_of_mem _ (by rfl))
    refine image_mono (fun z hz => ?_) h1
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ball_zero_iff, hz]
    exact div_lt_self (hφ k).pos (by simp [Real.exp_pos])
  -- the short collars
  let κ : ℝ → ℝ := (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℝ ℝ)
  have hκ : ContDiff ℝ ∞ κ := OpenPartialHomeomorph.contDiff_univUnitBall
  have hκ' (t : ℝ) : 0 < deriv κ t := deriv_univUnitBall_pos t
  have hκ1 (t : ℝ) : |κ t| < 1 := mem_ball_zero_iff.1
    ((OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℝ ℝ).map_source (mem_univ t))
  have hκn (t : ℝ) : κ (-t) = -κ t := by simp [κ, OpenPartialHomeomorph.univUnitBall_apply]
  obtain ⟨σ, hσ, hσκ, -, hσ'⟩ := exists_openPartialHomeomorph_of_deriv_pos hκ hκ'
  let v (k : Bool × ι) : OpenPartialHomeomorph (ℝ × Turnover) X :=
    (σ.prod (.refl Turnover)).trans (w k)
  have hv (k : Bool × ι) (t : ℝ) (s : Turnover) : v k (t, s) = w k (κ t, s) := by
    rw [← hσκ]
    rfl
  have hvs (k : Bool × ι) : (v k).source = univ :=
    eq_univ_of_forall fun p => ⟨⟨hσ.ge (mem_univ p.1), mem_univ _⟩, hw1 k _⟩
  have hvb (k : Bool × ι) : (v k).target ⊆ (fun z => (proj (φ k z) : X)) '' ball 0 (R k) :=
    fun x hx => hwb k hx.1
  have hvT (k : Bool × ι) : S₀.cylinder.IsPositive T (v k) :=
    ((MetricBundle.AgreesAlong.refl G₀.toMetricBundle).prod (τ := σ) (hσκ ▸ hκ.contDiffOn) hσ'
      fun t _ => hσκ ▸ hκ' t).isPositive.trans (hw k)
  choose u hu hu' hu₁ hu₂ using fun b => exists_collar_sigma hG (F := F) (w := fun i => v (b, i))
    (fun i => hvs _) (fun i j hij => (hd fun h => hij (congrArg Prod.snd h)).mono (hvb _) (hvb _))
    fun i => hvT _
  refine ⟨_, S, S₀, G, u, fun t => (1 + Real.exp (-κ t))⁻¹, fun i => (hG i).agreesAlong.isPositive,
    fun i j x => ?_, fun x hx => ?_, ⟨hu, ?_⟩, hu₁,
    ⟨fun t t' ht => ?_, ?_, ?_, fun t => ⟨by positivity, ?_⟩⟩, fun b i t => ?_, fun A hA b => ?_⟩
  · exact (curvature_comp (hG x.1) (mem_univ x.2) (MetricBundle.isSmooth_zero.isDiffAt _)
      i j).symm.trans (h0 i j x.2)
  · have h1 := (hG x.1).agreesAlong
    have h2 : (summand (fun _ : ι => Turnover) x.1).symm x = x.2 :=
      (summand (fun _ : ι => Turnover) x.1).left_inv (mem_univ x.2)
    exact h1.isCovered.symm.isTwistedAt ((summand _ x.1).map_source (mem_univ x.2)) (h2 ▸ hG₀ x.2
      fun h3 => hx ((h1.isPositive.lift_mem_regular_iff (mem_univ x.2)).2 h3))
  · have h1 (b : Bool) (x : X) (hx : x ∈ (u b).target) :
        ∃ i, x ∈ (fun z => (proj (φ (b, i) z) : X)) '' ball 0 (R (b, i)) := by
      rw [← (u b).right_inv hx]
      exact ⟨_, hvb _ (hu' b _ _ _ ▸ (v _).map_source ((hvs _).ge (mem_univ _)))⟩
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨i, hi⟩ := h1 _ x hx
    obtain ⟨j, hj⟩ := h1 _ x hx'
    exact disjoint_left.1 (hd fun h => Bool.false_ne_true (congrArg Prod.fst h)) hi hj
  · have h1 := strictMono_of_deriv_pos hκ' ht
    dsimp only
    gcongr
  · exact Continuous.inv₀ (by fun_prop) fun t => by positivity
  · have h1 : κ 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero
    norm_num [h1]
  · exact inv_lt_one_of_one_lt₀ (by simp [Real.exp_pos])
  · have h1 : range (fun s => u b (t, ⟨i, s⟩)) = w (b, i) '' {p | p.1 = κ t} := by
      ext x
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨(κ t, s), rfl, ((hu' b t i s).trans (hv _ t s)).symm⟩
      · rintro ⟨⟨_, s⟩, rfl, rfl⟩
        exact ⟨s, (hu' b t i s).trans (hv _ t s)⟩
    rw [h1, hws]
    cases b <;> simp [div_eq_mul_inv, hκn]
  · have hB : G₀.cylinder.IsFlat 0 := ⟨isConnection_zero, curvature_cylinder_eq_zero h0⟩
    have hFw (k : Bool × ι) (p : ℝ × Turnover) (hp : (lift p.2 : Cover (𝓡 2) Turnover) ∉ regular) :
        F.IsTwistedAt (w k p) := hF _ fun W hW hW' =>
      hp (((hw k).lift_mem_regular_iff (hw1 k p)).1 (hXs _ ⟨W, hW, hW'⟩)).2
    choose v' m B c hvs' hv' _ hm h1 using fun i => Turnover.exists_isBundleMap_of_isFlatOver
      (fun p hp => (hG₀ p.2 hp).cylinder p.1) hB (hwc (b, i)).source_eq (hw _) (hFw _)
      ⟨hA.1, fun j l x hx => hA.2 j l x (mem_iUnion.2 ⟨(b, i), hwb _ hx⟩)⟩ hκ hκ' hκ1
    refine ⟨_, _, _, hu₂ b fun i => (hm i).of_eqOnSource ⟨(hvs _).trans (hvs' i).symm, fun p _ =>
      (hv (b, i) p.1 p.2).trans (hv' i p).symm⟩, fun p => ?_⟩
    have h2 : u b p = v' p.2.1 (p.1, p.2.2) :=
      (hu' b p.1 p.2.1 p.2.2).trans ((hv _ _ _).trans (hv' _ (p.1, p.2.2)).symm)
    rw [h2]
    exact h1 _ _

end FurtherProofs.Orbifold.QuaternionBundle
