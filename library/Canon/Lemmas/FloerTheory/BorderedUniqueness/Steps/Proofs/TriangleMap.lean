/-
Lemmas only: the mod-two triangle map of a based triple over good paths.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.HatTriangleMap
import Canon.Lemmas.FloerApplications.Based.Signs.Triangle.Proofs.Breakings
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.EvenBreakingsIncoming
import Canon.Lemmas.FloerTheory.BorderedUniqueness.UnitCycle

/-!
# The triangle map of a based triple modulo two

Over three good paths, wherever they are, every regular family of a based triple counts finitely
many rigid triangles and its breakings in each class of index one are evenly many.  So the count
of the rigid triangles through a cycle of the middle pair commutes with the hat differentials
modulo two (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 8.12).  No orientations enter.

## Main results

* `FloerTheory.BorderedUniqueness.exists_isRegularFamily`: regular families between good paths.
* `FloerTheory.BorderedUniqueness.finite_rigidTriangles`: they count finitely many triangles.
* `FloerTheory.BorderedUniqueness.natCast_card_breakings_eq_zero`: the breakings are evenly many.
* `FloerTheory.BorderedUniqueness.hatDifferential_comp_triangleMap`: the chain map on tensors.
* `FloerTheory.BorderedUniqueness.hatMatrix_mul_rigidCount`: the chain map through a cycle.
-/

open Set Metric Finsupp HeegaardFloer FloerAnalysis FarFloer.Based
open scoped Manifold ContDiff Topology TensorProduct ENNReal

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {n : ℕ} {N : FarFloer.Based.MultiDiagram n}
  (Δ : FarFloer.Based.MultiAnalyticData N) {i j l : Fin n}

/-- The entries of the hat differential of a pair are the counted discs. -/
theorem hatDifferential_pair_single_apply {J : N.PathOn} (hij : i ≠ j) (x y : N.Generator i j)
    [Finite (N.DiscPoints J x y)] :
    (N.pair i j hij).hatDifferential J (single x 1) y =
      (Nat.card (N.DiscPoints J x y) : ZMod 2) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ N.curve i) ∩
      torus.model SymmetricProductSpace.mk (range ∘ N.curve j)) :=
    (N.pair i j hij).finite_generator
  have hiff : ∀ φ : N.DiscClass x y,
      (HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ N.curve i) (range ∘ N.curve j) φ 1 ∧
        (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ N.curve i)
            (range ∘ N.curve j) φ μ → μ = 1) ∧
          ∀ m k, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ N.curve i)
            (range ∘ N.curve j) (N.w m) φ k ↔ k = 0) ↔
      (IsWFree (range ∘ N.curve i) (range ∘ N.curve j) N.w φ ∧
        IsMaslovIndex (range ∘ N.curve i) (range ∘ N.curve j) φ 1) := fun φ =>
    ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, fun _ hμ =>
      (DiagramClasses.existsUnique_hasClassMaslovIndex (N.isCurveFamily_curve i)
        (N.isCurveFamily_curve j) (N.transverse i j hij) φ).unique hμ h.2, h.1⟩⟩
  let e := Equiv.sigmaCongrLeft (Equiv.subtypeEquivRight hiff)
    (β := fun φ => ↥(unparametrizedModuli 𝓘(ℝ, Fin N.d → ℂ) J
      (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) x.1 y.1 φ.1))
  refine (HatDifferential.single_apply x y).trans ?_
  rw [HatDifferential.diskCount_eq_natCard (Finite.of_equiv (N.DiscPoints J x y) e.symm)]
  exact congrArg Nat.cast (Nat.card_congr e)

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
  (hp' : p ≠ ⊤) {J : Fin n → Fin n → N.PathOn}
  (hJij : Δ.IsGoodPath p i j hij (J i j)) (hJjl : Δ.IsGoodPath p j l hjl (J j l))
  (hJil : Δ.IsGoodPath p i l hil (J i l))

include hp hp' hJij hJjl hJil in
/-- **Regular families between good paths exist**, and are generic at every corner size. -/
theorem exists_isRegularFamily : ∃ K, Δ.IsRegularFamily p J i j l K := by
  obtain ⟨⟨K₀, hK₀⟩, G, -, hd, hG⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl
    hil hJij.path hJjl.path hJil.path hp hp'
    (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T)
    (fun T _ => Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T) 1 le_rfl
  obtain ⟨K, hK, -⟩ := hd.exists_mem_open isOpen_univ ⟨⟨K₀, hK₀⟩, mem_univ _⟩
  exact ⟨K.1, hG K hK, 1, le_rfl, K.2⟩

variable {K : N.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
include hij hjl hil hp hp' hJij hJjl hJil hK

/-- The counted triangles of a regular family of an admissible triple are finitely many. -/
theorem finite_countedTriangles (hadm : N.IsAdmissible) (x : N.Generator i j)
    (y : N.Generator j l) (v : N.Generator i l) :
    Finite (N.TrianglePoints (fun _ _ _ _ => True) 0 (N.ModuliPoints K) x y v) := by
  have : CompactSpace (SymmetricProductSpace N.Surface N.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace N.Surface N.d)
    (E := Fin N.d → ℂ)
  obtain ⟨-, T, -, hfam⟩ := id hK
  obtain ⟨b, hb⟩ := Δ.exists_multiplicity_bound_triangle hadm hij hjl hil x y v
  exact Δ.finite_trianglePoints x y v ⟨b, fun ψ hψ _ h0 => hb ψ hψ h0⟩
    (fun ψ hψ => Δ.multiplicity_nonneg_of_trianglePoint hfam ψ hψ)
    (fun b => (Δ.finite_triangleClasses g hij hjl hil hJij.path hJjl.path hJil.path hfam x y v
      b).subset fun ψ hψ => ⟨hψ.1, hψ.2.2.2.1, hψ.2.2.2.2⟩)
    fun ψ hw hμ _ => Δ.finite_triangleModuli_of_index_zero hij hjl hil hp hp' hJij hJjl hJil
      (fun T _ => Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
      (fun T _ => Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T)
      hK hw hμ

omit hp hp' hJij hJjl hJil hK in
/-- The rigid triangles are the points counted over their classes. -/
theorem natCard_trianglePoints (x : N.Generator i j) (y : N.Generator j l)
    (v : N.Generator i l) :
    Nat.card (N.TrianglePoints (fun _ _ _ _ => True) 0 (N.ModuliPoints K) x y v) =
      (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
        x.1 y.1 v.1).ncard := by
  have huniq := fun ψ : N.TriClass x y v => Polygon.existsUnique_isTriangleIndex
    (N.isCurveFamily_curve i) (N.isCurveFamily_curve j) (N.isCurveFamily_curve l)
    (N.transverse i j hij) (N.transverse j l hjl) (N.transverse i l hil) ψ
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective (fun t => ⟨t.2.1, t.1.1, t.1.2.1, fun μ =>
    ⟨fun hμ => (huniq t.1.1).unique hμ t.1.2.2.1, fun hμ => hμ ▸ t.1.2.2.1⟩, t.2.2⟩) ⟨?_, ?_⟩)
  · rintro ⟨⟨ψ, hψ⟩, u, hu⟩ ⟨⟨ψ', hψ'⟩, u', hu'⟩ h
    obtain rfl : u = u' := congrArg Subtype.val h
    obtain rfl : ψ = ψ' := hu.snd.1.symm.trans hu'.snd.1
    rfl
  · rintro ⟨u, ψ, hw, hμ, hu⟩
    exact ⟨⟨⟨ψ, hw, (hμ 0).2 rfl, trivial⟩, u, hu⟩, rfl⟩

/-- **A regular family counts finitely many rigid triangles.** -/
theorem finite_rigidTriangles (hadm : N.IsAdmissible) (x : N.Generator i j) (y : N.Generator j l)
    (v : N.Generator i l) :
    (rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
      x.1 y.1 v.1).Finite := by
  have := finite_countedTriangles Δ hij hjl hil hp hp' hJij hJjl hJil hK hadm x y v
  refine (finite_range fun t : N.TrianglePoints (fun _ _ _ _ => True) 0 (N.ModuliPoints K) x y v
    => t.2.1).subset ?_
  rintro u ⟨ψ, hw, hμ, hu⟩
  exact ⟨⟨⟨ψ, hw, (hμ 0).2 rfl, trivial⟩, u, hu⟩, rfl⟩

/-- **The breakings over a class of index one are evenly many.** -/
theorem natCast_card_breakings_eq_zero {x : N.Generator i j} {y : N.Generator j l}
    {v : N.Generator i l} {k : N.TriClass x y v} (hfree : IsWFreeTriangle N.w k)
    (hk : IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) k 1) :
    (Nat.card {t // N.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
      (N.ModuliPoints K) (x := x) (y := y) (v := v) t = k} : ZMod 2) = 0 := by
  have hfred := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholm hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have : CompactSpace (SymmetricProductSpace N.Surface N.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  have := Δ.finite_configurations hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK k
  let ev : ∀ q r m c, N.ModuliPoints (i := i) (j := j) (l := l) K q r m c →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d) := fun _ _ _ _ a => a.1
  have hev : ∀ q r m c a, ∃ h : IsWhitneyTriangle (torus (range ∘ N.curve i))
      (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) q.1 r.1 m.1 (ev q r m c a),
      Quot.mk _ ⟨ev q r m c a, h⟩ = c := fun _ _ _ _ a => ⟨a.2.fst, a.2.snd.1⟩
  have hspec := fun t : N.TriangleBreakings (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
    (N.ModuliPoints K) x y v => N.breakingDisc_spec ev hev hij hjl hil t
  refine natCast_card_eq_zero_of_configurations
    (A := triangleModuli 𝓘(ℝ, Fin N.d → ℂ) K k) (ev := Subtype.val) (fun a => ?_)
    continuous_subtype_val
    (k := fun t => N.breakingVertex t.1) (U := fun t => N.breakingPoint ev t.1)
    (D := fun t => N.breakingDisc t.1) (fun t => ?_) (fun t a => ?_) (fun t => (hspec t.1).2.2.1)
    (fun t a => ?_) (fun t => (hspec t.1).2.2.2.2) (fun t t' hk' hU' _ hτ => ?_) (fun t => ?_)
    (exists_subseq_tendsto_or_breaking Δ hij hjl hil hp hp' hJij hJjl hJil hK he hfree hk)
  · -- the space is a curve
    obtain ⟨c, hc⟩ := Δ.exists_chart_regularTriangle (J := ⟨K, hfam⟩) (n := 1) hij hjl hil
      hJij.path hJjl.path hJil.path he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T)
      (hfred T hT) (hindex T hT) hreg (by exact_mod_cast hk) a
    exact ⟨c.trans ((PiLp.homeomorph 2 fun _ : Fin 1 => ℝ).trans
      (Homeomorph.funUnique (Fin 1) ℝ)).toOpenPartialHomeomorph, by simpa using hc⟩
  · -- the triangle is not constant in the coordinates of its vertex
    obtain ⟨R, hR⟩ := (hasLimits_vertexReading (N.breakingPoint ev t.1)
      (N.breakingVertex t.1)).atTop _ (dist_pos.2 (hspec t.1).2.1)
    exact ⟨0, R, fun h => lt_irrefl _ (h ▸ hR 0 R le_rfl)⟩
  · rw [(hspec t.1).1, a.2.fst.apply_vertexPoint]
  · rw [(hspec t.1).2.2.2.1, a.2.fst.apply_vertexPoint]
  · obtain ⟨τ, hτ⟩ := hτ
    exact Subtype.ext (N.eq_of_breaking_data ev hev (par := fun _ _ _ _ _ => 0)
      (fun _ _ _ _ _ _ h _ => Subtype.ext h) hk' hU'
      (by rcases t.1 with ((_ | _) | _) <;> rcases t'.1 with ((_ | _) | _) <;> rfl)
      (GLUB.isTranslate_of_stripCurve_eq (e := id) Function.injective_id hτ))
  · obtain ⟨t, rfl⟩ := t
    rcases t with ((⟨x', O, ⟨c, hc⟩, a⟩ | ⟨y', O, ⟨c, hc⟩, a⟩) | ⟨v', ⟨⟨c, hc⟩, a⟩, O⟩)
    · exact Δ.isVertexGluable_breaking_first hij hjl hil hp hp' hJij.toIsRegularPath
        hJjl.toIsRegularPath hJil.toIsRegularPath hfred hindex hK he hc.2.1 a.2 O.1.2.2
        (N.discRep_spec O).1
    · exact Δ.isVertexGluable_breaking_second hij hjl hil hp hp' hJij.toIsRegularPath
        hJjl.toIsRegularPath hJil.toIsRegularPath hfred hindex hK he hc.2.1 a.2 O.1.2.2
        (N.discRep_spec O).1
    · exact Δ.isVertexGluable_breaking_top hij hjl hil hp hp' hJij.toIsRegularPath
        hJjl.toIsRegularPath hJil.toIsRegularPath hfred hindex hK (he i l hil) hc.2.1 a.2
        O.1.2.2 (N.discRep_spec O).1

/-- **The triangle map of a regular family is a chain map** on the tensor product of the hat
complexes. -/
theorem hatDifferential_comp_triangleMap (hadm : N.IsAdmissible) :
    (N.pair i l hil).hatDifferential (J i l) ∘ₗ triangleMap (range ∘ N.curve i) (range ∘ N.curve j)
        (range ∘ N.curve l) N.w K =
      triangleMap (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K ∘ₗ
        tensorDifferential ((N.pair i j hij).hatDifferential (J i j))
          ((N.pair j l hjl).hatDifferential (J j l)) := by
  have : Finite (N.Generator i j) := (N.pair i j hij).finite_generator
  have : Finite (N.Generator j l) := (N.pair j l hjl).finite_generator
  have : Finite (N.Generator i l) := (N.pair i l hil).finite_generator
  have := Fintype.ofFinite (N.Generator i j)
  have := Fintype.ofFinite (N.Generator j l)
  have := Fintype.ofFinite (N.Generator i l)
  have := hJij.finite
  have := hJjl.finite
  have := hJil.finite
  have := finite_countedTriangles Δ hij hjl hil hp hp' hJij hJjl hJil hK hadm
  refine chainMap_of_configurations
    (DA := N.DiscPoints (J i j)) (DB := N.DiscPoints (J j l)) (DC := N.DiscPoints (J i l))
    (N := N.TrianglePoints (fun _ _ _ _ => True) 0 (N.ModuliPoints K))
    (fun x x' => hatDifferential_pair_single_apply hij x x')
    (fun y y' => hatDifferential_pair_single_apply hjl y y')
    (fun v v' => hatDifferential_pair_single_apply hil v v')
    (fun x y v => ?_) (K := fun x y v => N.TriClass x y v)
    (fun x y v => N.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
      (N.ModuliPoints K)) fun x y v k => ?_
  · rw [natCard_trianglePoints hij hjl hil]
    exact triangleMap_single_tmul_single_apply _ _ _ N.w K x y v
  by_cases hk : IsWFreeTriangle N.w k ∧
      IsTriangleIndex (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) k 1
  · exact natCast_card_breakings_eq_zero Δ hij hjl hil hp hp' hJij hJjl hJil hK hk.1 hk.2
  · have : IsEmpty {t // N.breakingClass (J i j) (J j l) (J i l) (fun _ _ _ _ => True) 0
        (N.ModuliPoints K) t = k} := ⟨fun t => hk (by
      obtain ⟨h₁, h₂, -⟩ := N.selected_breakingClass hij hjl hil N.isSpliceInvariant_true t.1
      exact t.2 ▸ ⟨h₁, by simpa using h₂⟩)⟩
    simp

/-- **The chain map through a cycle.**  The counts of the rigid triangles through a cycle `θ` of
the middle pair commute with the hat differentials, as matrices modulo two. -/
theorem hatMatrix_mul_rigidCount (hadm : N.IsAdmissible) [Fintype (N.Generator i j)]
    [Fintype (N.Generator i l)] {θ : N.Generator j l}
    (hθ : (N.pair j l hjl).hatDifferential (J j l) (single θ 1) = 0) :
    hatMatrix (N.pair i j hij) (J i j) *
      (Matrix.of fun (x : N.Generator i j) (v : N.Generator i l) =>
        ((rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
          x.1 θ.1 v.1).ncard : ZMod 2)) =
      (Matrix.of fun (x : N.Generator i j) (v : N.Generator i l) =>
        ((rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) N.w K
          x.1 θ.1 v.1).ncard : ZMod 2)) * hatMatrix (N.pair i l hil) (J i l) := by
  obtain ⟨F, hF⟩ : ∃ F, F = (triangleMap (range ∘ N.curve i) (range ∘ N.curve j)
      (range ∘ N.curve l) N.w K).comp
        ((TensorProduct.mk (ZMod 2) _ _).flip (single θ (1 : ZMod 2))) := ⟨_, rfl⟩
  have hent : ∀ x v, F (single x 1) v = ((rigidTriangles (range ∘ N.curve i) (range ∘ N.curve j)
      (range ∘ N.curve l) N.w K x.1 θ.1 v.1).ncard : ZMod 2) := fun x v => by
    rw [hF]
    exact triangleMap_single_tmul_single_apply _ _ _ N.w K x θ v
  have hcomm : ∀ c, F ((N.pair i j hij).hatDifferential (J i j) c) =
      (N.pair i l hil).hatDifferential (J i l) (F c) := fun c => by
    have h := LinearMap.congr_fun
      (hatDifferential_comp_triangleMap Δ hij hjl hil hp hp' hJij hJjl hJil hK hadm)
      (c ⊗ₜ single θ 1)
    simpa [hF, tensorDifferential, hθ] using h.symm
  ext x v
  have hsum : ∀ {A B : Type} [Fintype A] (g : (A →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2))
      (c : A →₀ ZMod 2) (b : B), g c b = ∑ a, c a * g (single a 1) b := fun g c b => by
    conv_lhs => rw [← Finsupp.univ_sum_single c]
    simp only [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_one (c a), ← smul_single', map_smul, Finsupp.smul_apply, smul_eq_mul, mul_one]
  simp only [Matrix.mul_apply, Matrix.of_apply, hatMatrix, ← hent]
  rw [← hsum F, hcomm, hsum]

end FloerTheory.BorderedUniqueness

end
