/-
Lemmas only: the signed twisted triangle map at a signed cycle is a chain map.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.Systems
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedBreakings
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Square
import Canon.Lemmas.FloerTheory.TwistedInfinity.SignedTriangle

/-!
# Signed twisted triangles are a chain map

When the signs of the configurations over each class of index one add up to zero, the signed
twisted triangle map at a generator of the middle pair commutes with the signed twisted
differentials, provided the signed weights of the discs from that generator add up to zero
(Ozsváth and Szabó, Theorem 8.12, with signs and twisted coefficients).  At regular paths and a
regular family of a diagram with one basepoint the signs of a system for triangles are such.

## Main results

* `FloerTheory.TwistedInfinity.signedTwistedMatrix_mul_signedTriangleMatrix`: the chain map.
* `FloerTheory.TwistedInfinity.exists_triangleSigns`: signs of the triangles.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Degeneration
open FloerTheory.TorsionNonvanishing
open FloerAnalysis.MinusTriangle (Configurations glue)
open FloerAnalysis.Weighted (weight weight_add)
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs (configurationSign restrictPaths restrictTriangle IsTamedTriangleFamily)
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {R : Type*} [CommRing R] {l : ℕ}
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β γ : Fin d → Circle → S} {q : Fin l → S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ α)) (torus (range ∘ β))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ β)) (torus (range ∘ γ))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ α)) (torus (range ∘ γ))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {A : Set (Gen α β)} {θ : Gen β γ} {C : Set (Gen α γ)}

/-- Discs of multiplicity zero at the points have weight one, so their signed weights add up to
zero as their signs do. -/
theorem finsum_sign_mul_discWeight_eq_zero {os : CoherentOrientation 𝒥ab (torus (range ∘ α))
      (torus (range ∘ β))} (hq : ∀ i, q i ∈ offCurves (range ∘ α) (range ∘ β)) {x y : Gen α β}
    [Finite (Disc α β Jab x y)]
    (h : ∀ (t : Disc α β Jab x y) i, IsClassMultiplicity (range ∘ α) (range ∘ β) (q i) t.1.1 0)
    (hsum : ∑ᶠ t : Disc α β Jab x y, os.diskSign (x := x) (y := y) Jab t.1.1 t.2.1 = 0)
    (u : Fin l → R) :
    ∑ᶠ t : Disc α β Jab x y, ((os.diskSign (x := x) (y := y) Jab t.1.1 t.2.1 : ℤ) : R) *
      Weighted.discWeight u α β q Jab t = 0 := by
  have := Fintype.ofFinite (Disc α β Jab x y)
  refine (finsum_eq_sum_of_fintype _).trans (Eq.trans (Finset.sum_congr rfl fun t _ => ?_)
    ((Int.cast_sum _ _).symm.trans
      ((congrArg Int.cast ((finsum_eq_sum_of_fintype _).symm.trans hsum)).trans Int.cast_zero)))
  have : weight u (exponent α β q t.1.1) = 1 := Finset.prod_eq_one fun i _ => by
    rw [exponent_apply hq (h t i), Int.toNat_zero, pow_zero]
  exact (congrArg (_ * ·) this).trans (mul_one _)

/-- **The signed twisted triangle map at a signed cycle is a chain map.** -/
theorem signedTwistedMatrix_mul_signedTriangleMatrix
    (h : TriangleInputs α β γ q Jab Jbc Jac K (fun _ _ _ _ => True) A θ C)
    (hα : IsCurveFamily α) (hβ : IsCurveFamily β) (hγ : IsCurveFamily γ)
    (hαβ : Crosses α β) (hβγ : Crosses β γ) (hαγ : Crosses α γ) [Fintype A] [Fintype C]
    [Finite (Gen β γ)] (σ : ∀ x y v, Weighted.Triangle α β γ K x y v → ℤˣ) (κ : Gen α β → ℤ)
    (hsum : ∀ x ∈ A, ∀ v ∈ C, ∀ ψ, IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1 →
      Finite {t // glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x θ v t = ψ} →
      ∑ᶠ t : {t // glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x θ v t = ψ},
        configurationSign
          (fun x x' (o : Disc α β Jab x x') => oab.diskSign (x := x) (y := x') Jab o.1.1 o.2.1)
          (fun y y' (o : Disc β γ Jbc y y') => obc.diskSign (x := y) (y := y') Jbc o.1.1 o.2.1)
          (fun v v' (o : Disc α γ Jac v v') => oac.diskSign (x := v) (y := v') Jac o.1.1 o.2.1)
          (fun x y v t => (σ x y v t : ℤ)) κ x θ v t.1 = 0)
    (u : Fin l → R)
    (hθ : ∀ y, ∑ᶠ o : Disc β γ Jbc θ y, ((obc.diskSign (x := θ) (y := y) Jbc o.1.1 o.2.1 : ℤ) : R) *
      Weighted.discWeight u β γ q Jbc o = 0) :
    signedTwistedMatrix oac Jac q u C *
        signedTriangleMatrix α β γ q K u A θ C (fun x v => σ x θ v) =
      signedTriangleMatrix α β γ q K u A θ C (fun x v => σ x θ v) *
        signedTwistedMatrix oab Jab q u A := by
  classical
  have := Fintype.ofFinite (Gen β γ)
  refine Matrix.ext fun v x => ?_
  have := fun a b : A => h.finite_ab a.1 a.2 b.1 b.2
  have := fun a b : A => Fintype.ofFinite (Disc α β Jab a.1 b.1)
  have := h.finite_bc
  have := fun y => Fintype.ofFinite (Disc β γ Jbc θ y)
  have := fun a b : C => h.finite_ac a.1 a.2 b.1 b.2
  have := fun a b : C => Fintype.ofFinite (Disc α γ Jac a.1 b.1)
  have hfin : ∀ (a : A) (y : Gen β γ) (c : C), (y = θ ∨ Nonempty (Disc β γ Jbc θ y)) →
      Finite (Weighted.Triangle α β γ K a.1 y c.1) := fun a y c hy =>
    have := h.finite a.1 a.2 y hy c.1 c.2
    Finite.of_injective (β := Selected α β γ K (fun _ _ _ _ => True) a.1 y c.1)
      (fun t => ⟨t, trivial⟩) fun _ _ e => congrArg Subtype.val e
  have := fun (a : A) (c : C) => hfin a θ c (.inl rfl)
  have := fun (a : A) (c : C) => Fintype.ofFinite (Weighted.Triangle α β γ K a.1 θ c.1)
  have := fun (a : A) (y : {y // Nonempty (Disc β γ Jbc θ y)}) (c : C) => hfin a y.1 c (.inr y.2)
  have := fun (a : A) (y : {y // Nonempty (Disc β γ Jbc θ y)}) (c : C) =>
    Fintype.ofFinite (Weighted.Triangle α β γ K a.1 y.1 c.1)
  simp only [Matrix.mul_apply, signedTwistedMatrix, signedTriangleMatrix, Matrix.of_apply]
  -- the configurations between members
  let T := ((Σ a : A, Disc α β Jab x.1 a.1 × Weighted.Triangle α β γ K a.1 θ v.1) ⊕
      (Σ y : {y // Nonempty (Disc β γ Jbc θ y)},
        Disc β γ Jbc θ y.1 × Weighted.Triangle α β γ K x.1 y.1 v.1)) ⊕
      (Σ c : C, Weighted.Triangle α β γ K x.1 θ c.1 × Disc α γ Jac c.1 v.1)
  let e : T ≃ Configurations (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x.1 θ v.1 :=
    { toFun := Sum.map (Sum.map (fun t => ⟨t.1.1, t.2⟩) fun t => ⟨t.1.1, t.2⟩)
        fun t => ⟨t.1.1, t.2⟩
      invFun := Sum.map (Sum.map (fun t => ⟨⟨t.1, h.closed_ab x.1 t.1 x.2 ⟨t.2.1⟩⟩, t.2⟩)
        fun t => ⟨⟨t.1, ⟨t.2.1⟩⟩, t.2⟩) fun t => ⟨⟨t.1, h.closed_ac t.1 v.1 v.2 ⟨t.2.2⟩⟩, t.2⟩
      left_inv := by rintro ((_ | _) | _) <;> rfl
      right_inv := by rintro ((_ | _) | _) <;> rfl }
  let f : T → ℤ := fun t => configurationSign
    (fun x x' (o : Disc α β Jab x x') => oab.diskSign (x := x) (y := x') Jab o.1.1 o.2.1)
    (fun y y' (o : Disc β γ Jbc y y') => obc.diskSign (x := y) (y := y') Jbc o.1.1 o.2.1)
    (fun v v' (o : Disc α γ Jac v v') => oac.diskSign (x := v) (y := v') Jac o.1.1 o.2.1)
    (fun x y v t => (σ x y v t : ℤ)) κ x.1 θ v.1 (e t)
  let g := fun t => glue (range ∘ α) (range ∘ β) (range ∘ γ) Jab Jbc Jac K x.1 θ v.1 (e t)
  let w := fun ψ => weight u
    (Weighted.triangleExponent α β γ q ψ (x := x.1) (y := θ) (v := v.1))
  have ha : ∀ i, ∀ k, q i ∉ (range ∘ α) k := fun i k => (h.off i k).1
  have hb : ∀ i, ∀ k, q i ∉ (range ∘ β) k := fun i k => (h.off i k).2.1
  have hc : ∀ i, ∀ k, q i ∉ (range ∘ γ) k := fun i k => (h.off i k).2.2
  have key : ∑ t : T, (f t : R) * w (g t) = 0 := sum_mul_eq_zero_of_fibres f g w fun ψ => by
    by_cases hψ : IsTriangleIndex (range ∘ α) (range ∘ β) (range ∘ γ) ψ 1
    · let e' := e.subtypeEquiv (p := fun t => g t = ψ) (q := fun t => glue (range ∘ α) (range ∘ β)
        (range ∘ γ) Jab Jbc Jac K x.1 θ v.1 t = ψ) fun _ => Iff.rfl
      refine Eq.trans ?_ (hsum x.1 x.2 v.1 v.2 ψ hψ (Finite.of_equiv _ e'))
      exact finsum_eq_of_bijective e' e'.bijective fun _ => rfl
    · refine @finsum_of_isEmpty _ _ _ ⟨fun ⟨t, ht⟩ => hψ (ht ▸ ?_)⟩ _
      rcases t with ((⟨a, o, s⟩ | ⟨y, o, s⟩) | ⟨c, s, o⟩)
      · exact Polygon.isTriangleIndex_spliceFirst hα hβ hγ hαβ hβγ hαγ o.1.2 s.1.2
      · exact Polygon.isTriangleIndex_spliceSecond hα hβ hγ hαβ hβγ hαγ o.1.2 s.1.2
      · exact Polygon.isTriangleIndex_spliceThird hα hβ hγ hαβ hβγ hαγ s.1.2 o.1.2
  have h₁ : ∀ (a : A) (o : Disc α β Jab x.1 a.1) (s : Weighted.Triangle α β γ K a.1 θ v.1),
      w (g (.inl (.inl ⟨a, o, s⟩))) = weight u (exponent α β q o.1.1) *
        Weighted.triangleWeight u α β γ q K s := fun a o s =>
    (congrArg (weight u) (exponentOf_add
      (fun i => CLS.existsUnique_hasClassMultiplicity (ha i) (hb i) o.1.1)
      (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) s.1.1)
      (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) _)
      (h.nonneg_ab _ _ o) (h.nonneg _ _ _ ⟨s, trivial⟩)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceFirst (ha i) (hb i) (hc i) hn hm)).trans
        (weight_add u _ _)
  have h₂ : ∀ (y : {y // Nonempty (Disc β γ Jbc θ y)}) (o : Disc β γ Jbc θ y.1)
      (s : Weighted.Triangle α β γ K x.1 y.1 v.1),
      w (g (.inl (.inr ⟨y, o, s⟩))) = Weighted.discWeight u β γ q Jbc o *
        Weighted.triangleWeight u α β γ q K s := fun y o s =>
    (congrArg (weight u) (exponentOf_add
      (fun i => CLS.existsUnique_hasClassMultiplicity (hb i) (hc i) o.1.1)
      (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) s.1.1)
      (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) _)
      (h.nonneg_bc _ _ o) (h.nonneg _ _ _ ⟨s, trivial⟩)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceSecond (ha i) (hb i) (hc i) hn hm)).trans
        (weight_add u _ _)
  have h₃ : ∀ (c : C) (s : Weighted.Triangle α β γ K x.1 θ c.1) (o : Disc α γ Jac c.1 v.1),
      w (g (.inr ⟨c, s, o⟩)) = Weighted.triangleWeight u α β γ q K s *
        weight u (exponent α γ q o.1.1) := fun c s o =>
    (congrArg (weight u) (exponentOf_add
      (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) s.1.1)
      (fun i => CLS.existsUnique_hasClassMultiplicity (ha i) (hc i) o.1.1)
      (fun i => existsUnique_isTriangleMultiplicity (ha i) (hb i) (hc i) _)
      (h.nonneg _ _ _ ⟨s, trivial⟩) (h.nonneg_ac _ _ o)
      fun i _ _ hn hm => isTriangleMultiplicity_spliceThird (ha i) (hb i) (hc i) hn hm)).trans
        (weight_add u _ _)
  have hmid : ∀ y : {y // Nonempty (Disc β γ Jbc θ y)},
      ∑ o : Disc β γ Jbc θ y.1, ∑ s : Weighted.Triangle α β γ K x.1 y.1 v.1,
        (f (.inl (.inr ⟨y, o, s⟩)) : R) * w (g (.inl (.inr ⟨y, o, s⟩))) = 0 := fun y => by
    have hy := (finsum_eq_sum_of_fintype _).symm.trans (hθ y.1)
    refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_)
      ((Finset.sum_mul Finset.univ _ ((κ x.1 : R) * ∑ s : Weighted.Triangle α β γ K x.1 y.1 v.1,
        ((σ x.1 y.1 v.1 s : ℤ) : R) * Weighted.triangleWeight u α β γ q K s)).symm.trans
          ((congrArg (· * _) hy).trans (zero_mul _)))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h₂]
    simp only [f, e, Equiv.coe_fn_mk, Sum.map_inl, Sum.map_inr, configurationSign, Int.cast_mul]
    ring
  have hfirst : ∀ a : A, ∑ o : Disc α β Jab x.1 a.1, ∑ s : Weighted.Triangle α β γ K a.1 θ v.1,
      (f (.inl (.inl ⟨a, o, s⟩)) : R) * w (g (.inl (.inl ⟨a, o, s⟩))) =
      (∑ s : Weighted.Triangle α β γ K a.1 θ v.1,
        ((σ a.1 θ v.1 s : ℤ) : R) * Weighted.triangleWeight u α β γ q K s) *
      ∑ o : Disc α β Jab x.1 a.1, ((oab.diskSign (x := x.1) (y := a.1) Jab o.1.1 o.2.1 : ℤ) : R) *
        weight u (exponent α β q o.1.1) := fun a => by
    rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun o _ => ?_
    rw [h₁]
    simp only [f, e, Equiv.coe_fn_mk, Sum.map_inl, configurationSign, Int.cast_mul]
    ring
  have hthird : ∀ c : C, ∑ s : Weighted.Triangle α β γ K x.1 θ c.1, ∑ o : Disc α γ Jac c.1 v.1,
      (f (.inr ⟨c, s, o⟩) : R) * w (g (.inr ⟨c, s, o⟩)) =
      -((∑ o : Disc α γ Jac c.1 v.1,
        ((oac.diskSign (x := c.1) (y := v.1) Jac o.1.1 o.2.1 : ℤ) : R) *
          weight u (exponent α γ q o.1.1)) * ∑ s : Weighted.Triangle α β γ K x.1 θ c.1,
        ((σ x.1 θ c.1 s : ℤ) : R) * Weighted.triangleWeight u α β γ q K s) := fun c => by
    rw [Finset.sum_mul_sum, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h₃]
    simp only [f, e, Equiv.coe_fn_mk, Sum.map_inr, configurationSign, Int.cast_mul, Int.cast_neg]
    ring
  simp only [T, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type, hmid, hfirst,
    hthird, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib] at key
  simp only [finsum_eq_sum_of_fintype]
  exact (add_neg_eq_zero.1 key).symm

section Regular

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
  (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K) (hk : D.k = 1)
  {oab : TamedSystem (D.pair i j hij)} {obc : TamedSystem (D.pair j l hjl)}
  {oac : TamedSystem (D.pair i l hil)} {G : Set (D.Generator i j)}
  (o : TriangleOrientation oab obc oac (J i j) (J j l) (J i l)
    {K | IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) K} G)

include hp hp' hJij hJjl hJil hK hk o in
/-- **The signs of the triangles.**  With them the signs of the configurations over each class of
index one add up to zero. -/
theorem exists_triangleSigns :
    ∃ (σ : ∀ x y v, Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v → ℤˣ)
      (κ : D.Generator i j → ℤ), ∀ x y v ψ,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 1 →
      Finite {t // glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (J i j) (J j l)
        (J i l) K x y v t = ψ} →
      ∑ᶠ t : {t // glue (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (J i j) (J j l)
          (J i l) K x y v t = ψ}, configurationSign
        (fun x x' (o : Disc (D.curve i) (D.curve j) (J i j) x x') =>
          oab.diskSign (x := x) (y := x') (J i j) o.1.1 o.2.1)
        (fun y y' (o : Disc (D.curve j) (D.curve l) (J j l) y y') =>
          obc.diskSign (x := y) (y := y') (J j l) o.1.1 o.2.1)
        (fun v v' (o : Disc (D.curve i) (D.curve l) (J i l) v v') =>
          oac.diskSign (x := v) (y := v') (J i l) o.1.1 o.2.1)
        (fun x y v t => (σ x y v t : ℤ)) κ x y v t.1 = 0 := by
  classical
  have hindex := fun T (_ : (1 : ℝ) ≤ T) =>
    Δ.hasTriangleFredholmIndex hij hjl hil hJij.path hJjl.path hJil.path hp hp' T
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨g⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  obtain ⟨q, e, he⟩ := Δ.exists_isStripTarget
  have m : Fin D.k := ⟨0, by omega⟩
  have hcharts := Δ.hasBoundedCharts_of_isRegularFamily m hij hjl hil hp hp' hJij
    hJjl hJil hindex hK g he le_rfl
  obtain ⟨-, T, -, hfam⟩ := id hK
  have t₁ := fun P (h : (Δ.pairData i j hij).IsPath P) => FarFloer.Signs.isTamedPath_of_isPath h
  have t₂ := fun P (h : (Δ.pairData j l hjl).IsPath P) => FarFloer.Signs.isTamedPath_of_isPath h
  have t₃ := fun P (h : (Δ.pairData i l hil).IsPath P) => FarFloer.Signs.isTamedPath_of_isPath h
  let o' := restrictTriangle o t₁ t₂ t₃
  have hang : ∀ a k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => D.curve a k (Circle.exp t) :=
    fun a k => (D.curve_isSmoothEmbedding a k).contMDiff.comp contMDiff_circleExp
  have hK𝒦 : IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) K :=
    FarFloer.Signs.isTamedTriangleFamily_of_isTriangleFamily (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (hang i) (hang j) (hang l) hfam
  have hunit : ∀ x y v (t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v),
      IsUnit (o'.triangleSign (x := x) (y := y) (v := v) K t.1.1 t.2.1) := fun x y v t =>
    Int.isUnit_iff.2 (FarFloer.Signs.triangleSign_eq_one_or o'
      (FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily Δ hij hjl hil hp hp' hJij hJjl hJil
        hK o' hK𝒦 t.1.2 t.2.2))
  refine ⟨fun x y v t => (hunit x y v t).unit, fun x => (-1) ^ (o'.degree x).val,
    fun x y v ψ hψ _ => ?_⟩
  obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity (D.w_notMem_circle' m i)
    (D.w_notMem_circle' m j) (D.w_notMem_circle' m l) ψ
  obtain ⟨C, hC⟩ := Δ.exists_energy_bound_class hij hjl hil hJij.path hJjl.path hJil.path hfam g ψ
  have hb : ∀ m' r, IsTriangleMultiplicity (D.w m') ψ r → r ≤ (n.toNat : ℤ) := fun m' r hr => by
    obtain rfl := Subsingleton.elim m' m
    exact ((existsUnique_isTriangleMultiplicity (D.w_notMem_circle' _ i) (D.w_notMem_circle' _ j)
      (D.w_notMem_circle' _ l) ψ).unique hr hn).trans_le (Int.self_le_toNat n)
  refine Eq.trans (finsum_congr fun t => ?_) (TriangleLevels.finsum_signOf_eq_zero Δ hij hjl hil hp
    hp' hJij hJjl hJil hK he o' hK𝒦 hψ fun u hu =>
      hcharts x y v (fun _ => ψ) u n.toNat C hu (fun _ => ⟨1, le_rfl, hψ⟩) (fun _ => hb)
        fun a => hC (u a) (hu a))
  -- the restricted systems have the tamed signs
  have hsign : ∀ {a b : Fin N} (h : a ≠ b) (os : TamedSystem (D.pair a b h))
      (ht : ∀ P, (Δ.pairData a b h).IsPath P → IsTamedPath (torus (range ∘ D.curve a))
        (torus (range ∘ D.curve b)) P) {P : D.PathOn} (_ : (Δ.pairData a b h).IsPath P)
      {x y : D.Generator a b} (t : Disc (D.curve a) (D.curve b) P x y),
      os.diskSign (x := x) (y := y) P t.1.1 t.2.1 =
        (restrictPaths os ht).diskSign (x := x) (y := y) P t.1.1 t.2.1 :=
    fun h os ht P hP x y t => (FarFloer.Signs.diskSign_eq_of_sign_eq (o := os)
      (o' := restrictPaths os ht) (ht _ hP) hP (fun _ _ _ _ => rfl) _).symm
  rcases t.1 with ((⟨a, r, s⟩ | ⟨a, r, s⟩) | ⟨a, s, r⟩)
  · exact congrArg (· * _) (hsign hij oab t₁ hJij.path r)
  · exact congrArg (fun z => _ * (z * _)) (hsign hjl obc t₂ hJjl.path r)
  · exact congrArg (fun z => -(_ * z)) (hsign hil oac t₃ hJil.path r)

end Regular

end FloerTheory.TwistedInfinity

end
