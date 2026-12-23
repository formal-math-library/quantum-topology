/-
The number `(c₁² - 2 χ - 3 σ) / 4` of the triple of a circle of the torus and a small translate.
-/
import Canon.Lemmas.FurtherNotions.ChernSquare.NoSquare

/-!
# The number of a small translate on the torus

The circles `x = π / 2` and `y = 0` with the wave `y = sin x` over the second are the triple of the
product of the three-sphere with an interval.  Its number `(c₁² - 2 χ - 3 σ) / 4` is zero.

## Main results

* `FurtherNotions.ChernSquare.hasTriangleChernPairing_of_second_loop`: the first Chern class on the
  domain of a loop of disks of the last two families.
* `FurtherNotions.ChernSquare.nonempty_translateTriangle`: half of a bigon is a class of triangles.
* `FurtherNotions.ChernSquare.hasTriangleShift_translate_iff`: the number.
-/

open scoped Manifold Real Topology
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.TorusTranslate
open FloerAnalysis.FramedUnknot FloerAnalysis.TorusCircles Manifold3

noncomputable section

namespace FurtherNotions.ChernSquare

section Loop

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {x θ y : SymmetricProductSpace S d}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ y}
  {γ : WhitneyClass (torus (range ∘ b)) (torus (range ∘ c)) θ θ} {f : S → ℤ} {μ q : ℤ}

/-- Families whose crossings have nonzero signs cross transversely. -/
private theorem crosses_of_crossingSign_ne_zero
    (h : ∀ i j s t, a i s = b j t → crossingSign (a i) (b j) s t ≠ 0) :
    CurveFamily.Crosses a b := by
  intro i j s t e h₀
  refine h i j s t e ?_
  first
  | (rw [crossingSign, h₀]; simp; done)
  | (simp [crossingSign, h₀]; done)
  | (simp_all [crossingSign]; done)
  | (simp [crossingSign] at h₀ ⊢; linarith)

/-- **The value of the first Chern class** on the domain of a loop of disks of the last two
families, of index `μ` and zero at the basepoint, is `μ` less the square of the domain. -/
theorem hasTriangleChernPairing_of_second_loop (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (hf : IsDomain (range ∘ b) (range ∘ c) γ f) (hμ : IsMaslovIndex (range ∘ b) (range ∘ c) γ μ)
    (hq : HasIntersectionPairing a b c z f f q) : HasTriangleChernPairing z ψ f (μ - q) := by
  obtain ⟨hza, hzb, hzc⟩ := FloerTheory.AbsoluteGrading.notMem_range_of_isPointedTriple hT
  obtain ⟨-, ha₀, hb₀, hc₀, hab₀, hac₀, hbc₀, -⟩ := id hT
  have hA := Diag.isCurveFamily_of_isSmoothEmbedding ha₀.1 ha₀.2.1
  have hB := Diag.isCurveFamily_of_isSmoothEmbedding hb₀.1 hb₀.2.1
  have hC := Diag.isCurveFamily_of_isSmoothEmbedding hc₀.1 hc₀.2.1
  have hab := crosses_of_crossingSign_ne_zero hab₀
  have hac := crosses_of_crossingSign_ne_zero hac₀
  have hbc := crosses_of_crossingSign_ne_zero hbc₀
  obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex hA hB hC hab hbc hac ψ
  obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity hza hzb hzc ψ
  have hmult : ∀ {p : S}, p ∉ circleSet b → p ∉ circleSet c →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ b) (range ∘ c) p γ (f p) :=
    fun hpb hpc => (hf _ (fun h => h.elim hpb hpc) _).2 rfl
  have ht : IsTranslatedBy ψ (spliceSecond γ ψ) f := by
    refine ⟨0, fun p hp => ?_⟩
    have hpa : p ∉ circleSet a := fun h => hp (Or.inl (Or.inl h))
    have hpb : p ∉ circleSet b := fun h => hp (Or.inl (Or.inr h))
    have hpc : p ∉ circleSet c := fun h => hp (Or.inr h)
    have hfam : ∀ {g : Fin d → Circle → S}, p ∉ circleSet g → ∀ k, p ∉ (range ∘ g) k :=
      fun h k hk => h (mem_iUnion.2 ⟨k, hk⟩)
    obtain ⟨n, hn⟩ := exists_isTriangleMultiplicity (hfam hpa) (hfam hpb) (hfam hpc) ψ
    refine ⟨n, hn, ?_⟩
    rw [add_zero, add_comm]
    exact isTriangleMultiplicity_spliceSecond (hfam hpa) (hfam hpb) (hfam hpc) (hmult hpb hpc) hn
  have hz : f z = 0 := by
    obtain ⟨_, _, _, h⟩ := hq.isTriplyPeriodicDomain.1
    exact h.2.1
  have key := (FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos hd hT).hasTriangleChernPairing ht
    hq ⟨ν, m, hν, hm, rfl⟩ ⟨_, _, Polygon.isTriangleIndex_spliceSecond hA hB hC hab hbc hac hμ hν,
      isTriangleMultiplicity_spliceSecond hza hzb hzc (hmult hb₀.2.2.2 hc₀.2.2.2) hm, rfl⟩
  convert key using 1
  rw [hz]
  ring

end Loop

/-- **Half of the upper bigon is a class of triangles.** -/
theorem nonempty_translateTriangle : Nonempty (TriangleClass (torus (range ∘ dual))
    (torus (range ∘ curveA)) (torus (range ∘ wave)) (single (π / 2) 0) (single 0 0)
    (single (π / 2) 1)) := by
  obtain ⟨-, ha, hb, hc, -⟩ := TorusTranslate.isPointedTriple
  refine (Surgery.exists_triangleClass_of_arcs (S := AngleTorus) (x := single (π / 2) 0)
    (y := single 0 0) (v := single (π / 2) 1) Surface.isOfType_torus (Or.inr ⟨rfl, le_rfl⟩)
    (Diag.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2.1)
    (Diag.isCurveFamily_of_isSmoothEmbedding hc.1 hc.2.1)
    (sa := fun _ => 0) (ea := fun _ => 1)
    (sb := fun _ => 0) (eb := fun _ => π / 2) (sc := fun _ => π / 2) (ec := fun _ => 0) rfl rfl
    ((mk_wave _).trans (by rw [Real.sin_pi_div_two])) ((mk_wave 0).trans (by rw [Real.sin_zero]))
    (mk_curveA _) (mk_curveA _) fun g Ha Hb Hc hHa hHb hHc => ?_).elim fun ψ _ => ⟨ψ⟩
  -- a lift of the map to the plane
  obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (g.comp ⟨AngleTorus.proj, AngleTorus.continuous_proj⟩) 0 _ (Circle.exp_arg _)
  have hlift : ∀ (c : Circle → AngleTorus) {p : ℝ → ℂ}, Continuous p →
      (∀ t, AngleTorus.proj (p t) = c (Circle.exp t)) →
      Surgery.IsCircleLift g c fun t => G (p t) := fun c _ hp h =>
    ⟨G.continuous.comp hp, fun t => (congrFun hG _).trans (congrArg g (h t))⟩
  have ea := (hHa 0).sub_eq_sub (hlift (dual 0) (p := fun t => (π / 2 : ℝ) + t * Complex.I)
    (by fun_prop) fun t => by simp [AngleTorus.proj, dual, longitudeCurve]) 0 1
  have eb := (hHb 0).sub_eq_sub (hlift (curveA 0) (p := fun t => t) (by fun_prop) fun t => by
    simp [AngleTorus.proj, curveA, meridianCurve]) 0 (π / 2)
  have ec := (hHc 0).sub_eq_sub (hlift (wave 0) (p := fun t => t + (Real.sin t : ℝ) * Complex.I)
    (by fun_prop) fun t => Prod.ext (by simp [AngleTorus.proj, AngleTorus.mk, wave, graphCurve])
      ((by simp [AngleTorus.proj, AngleTorus.mk, -Complex.ofReal_sin] : _ = _).trans
        (wave_exp t).symm)) (π / 2) 0
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  simp at ea eb ec
  linarith

/-- **The first Chern class of a small translate is zero** on every periodic domain. -/
theorem hasTriangleChernPairing_translate {x y : SymmetricProductSpace AngleTorus 1}
    (ψ : TriangleClass (torus (range ∘ dual)) (torus (range ∘ curveA)) (torus (range ∘ wave)) x
      (single 0 0) y) {P : AngleTorus → ℤ}
    (hP : IsTriplyPeriodicDomain dual curveA wave point P) :
    HasTriangleChernPairing point ψ P 0 := by
  obtain ⟨ja, jb, jc, hP⟩ := hP
  have hT := TorusTranslate.isPointedTriple
  obtain ⟨γ, f, hf, hμ, -, h0, hj, hj'⟩ := exists_loop single_zero_mem.1 single_zero_mem.2
  have hF : HasPeriodicBoundary dual curveA wave point f 0 (fun _ => -1) fun _ => 1 :=
    FloerTheory.AbsoluteGrading.hasPeriodicBoundary_of_isDomain
      (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.1.1 hT.2.2.1.2.1)
      (Diag.isCurveFamily_of_isSmoothEmbedding hT.2.2.2.1.1 hT.2.2.2.1.2.1)
      hf h0 (fun k t h => Subsingleton.elim 0 k ▸ hj t (h 0))
      fun k t h => Subsingleton.elim 0 k ▸ hj' t (h 0)
  have hl := hasTriangleChernPairing_of_second_loop (ψ := ψ) hT one_pos hf hμ
    (q := 0) ⟨_, _, _, _, _, _, hF, hF, by simp [TorusTranslate.algebraicIntersection_eq_zero]⟩
  -- the domain is a multiple of that of the loop
  have hd := hP.combination 1 (-jc 0) hF
  have e₁ := hT.sum_boundary_left hP 0
  have e₂ := hT.sum_boundary_middle hP 0
  simp only [Fin.sum_univ_one, algebraicIntersection_swap (curveA 0) (dual 0),
    algebraicIntersection_curveA_dual, algebraicIntersection_dual_wave,
    TorusTranslate.algebraicIntersection_eq_zero] at e₁ e₂
  have hz : HasPeriodicBoundary dual curveA wave point ((1 : ℤ) • P + (-jc 0) • f) 0 0 0 := by
    convert hd using 1 <;> funext i <;> obtain rfl := Subsingleton.elim 0 i <;> simp <;> linarith
  have hQ := FloerTheory.AbsoluteGrading.hasQuadraticIndex_of_pos (x := x) (y := single 0 0) (v := y)
    one_pos hT
  obtain ⟨L, -, -, hL⟩ := hQ.exists_pairing ψ
  have e₃ := hQ.mul_pairing (m := 1) (r := jc 0) ((hL P ⟨_, _, _, hP⟩ _).2 rfl) hl
    ⟨_, _, _, hP⟩ ⟨_, _, _, hF⟩ fun p hp => by
      have := hT.eq_zero_of_boundary_zero hz p hp
      simp at this ⊢
      linarith
  refine (hL P ⟨_, _, _, hP⟩ _).2 ?_
  linarith

/-- **The number of a small translate is zero**, and no other number. -/
theorem hasTriangleShift_translate_iff {x y : SymmetricProductSpace AngleTorus 1}
    (ψ : TriangleClass (torus (range ∘ dual)) (torus (range ∘ curveA)) (torus (range ∘ wave)) x
      (single 0 0) y) (n : ℕ) (r : ℚ) : HasTriangleShift point n ψ r ↔ n = 0 ∧ r = 0 := by
  have h := FloerTheory.AbsoluteGrading.hasTriangleShift_of_pairing_zero (ψ := ψ)
    ((TorusTranslate.isTwoHandleTriple_iff 0).2 rfl)
    (fun _ _ _ _ _ _ _ _ _ _ => by simp [TorusTranslate.algebraicIntersection_eq_zero])
    fun _ => hasTriangleChernPairing_translate ψ
  rw [Nat.cast_zero, neg_zero, zero_div] at h
  constructor
  · intro h'
    obtain rfl := (TorusTranslate.isTwoHandleTriple_iff n).1 h'.1
    exact ⟨rfl, h'.unique h⟩
  · rintro ⟨rfl, rfl⟩
    exact h

end FurtherNotions.ChernSquare

end
