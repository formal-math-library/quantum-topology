import Canon.Lemmas.FurtherNotions.StableMap.ChartJets

/-!
# Three lines through a point have no étale chart to the union of the axes

Jets at a node go along one of two branches. So of three jets at a point with an étale chart to the
union of the axes two have proportional tangent vectors. This fails for three lines through a point
of the plane.

## Main definitions

* `FurtherNotions.StableMap.jetTangent`, `FurtherNotions.StableMap.jetValue`: the tangent vector and the
  value of a jet.
* `FurtherNotions.StableMap.ThreeLines`: the functions on three lines through a point of the plane.

## Main results

* `FurtherNotions.StableMap.exists_mul_eq_of_hasAxesChart`: of three jets two are proportional.
* `FurtherNotions.StableMap.not_hasAxesChart_threeLines`: the three lines have no chart at their common
  point.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial
open scoped DualNumber QuadraticAlgebra

namespace FurtherNotions.StableMap

variable {κ : Type} [Field κ]

/-- The tangent vector of a jet, multiplied by a number. -/
def jetTangent (c : κ) : Jet κ →ₐ[κ] κ[ε] where
  toFun z := .inl z.re.fst + .inr (c * z.im.fst)
  map_one' := by ext <;> simp
  map_mul' y z := by
    ext
    · simp
    · simp
      ring
  map_zero' := by ext <;> simp
  map_add' y z := by
    ext
    · simp
    · simp
      ring
  commutes' r := by
    ext
    · simp
      rfl
    · simp
      exact mul_zero c

/-- The scaled tangent vector of a jet has the value of the jet. -/
theorem fst_jetTangent (c : κ) (z : Jet κ) : (jetTangent c z).fst = z.re.fst := by
  change (TrivSqZeroExt.inl z.re.fst + TrivSqZeroExt.inr (c * z.im.fst) : κ[ε]).fst = _
  simp

/-- The vector part of the scaled tangent vector of a jet is the number `c` times the tangent
vector. -/
theorem snd_jetTangent (c : κ) (z : Jet κ) : (jetTangent c z).snd = c * z.im.fst := by
  change (TrivSqZeroExt.inl z.re.fst + TrivSqZeroExt.inr (c * z.im.fst) : κ[ε]).snd = _
  simp

/-- The value of a jet. -/
def jetValue : Jet κ →ₐ[κ] κ := (TrivSqZeroExt.fstHom κ κ κ).comp (jetTangent 0)

/-- The value of a jet is its constant coefficient. -/
theorem jetValue_apply (z : Jet κ) : jetValue z = z.re.fst := fst_jetTangent 0 z

/-- The product of four jets with value zero is zero. -/
theorem mul_eq_zero_of_jetValue {w x y z : Jet κ} (hw : jetValue w = 0) (hx : jetValue x = 0)
    (hy : jetValue y = 0) (hz : jetValue z = 0) : w * x * (y * z) = 0 := by
  rw [jetValue_apply] at hw hx hy hz
  refine QuadraticAlgebra.ext ?_ ?_ <;> ext <;> simp [hw, hx, hy, hz]

/-- If the product of two jets is zero, then one of them has no tangent vector. -/
theorem im_fst_eq_zero_of_mul_eq_zero {y z : Jet κ} (h : y * z = 0) :
    y.im.fst = 0 ∨ z.im.fst = 0 := by
  have h0 : y.re.fst * z.re.fst = 0 := by simpa using congrArg (fun w => w.re.fst) h
  have h1 : y.re.fst * z.im.fst + y.im.fst * z.re.fst = 0 := by
    simpa using congrArg (fun w => w.im.fst) h
  have h2 : y.re.fst * z.re.snd + y.re.snd * z.re.fst + y.im.fst * z.im.fst = 0 := by
    simpa using congrArg (fun w => w.re.snd) h
  by_cases hy : y.re.fst = 0
  · by_cases hz : z.re.fst = 0
    · simpa [hy, hz] using h2
    · left
      simpa [hy, hz] using h1
  · right
    simpa [hy, (mul_eq_zero.1 h0).resolve_left hy] using h1

/-- Two maps to the dual numbers agree if they agree on a ring over which theirs is unramified, and
have the same value. -/
theorem eq_of_formallyUnramified {A B : Type} [CommRing A] [CommRing B] {f : A →+* B}
    (hf : f.FormallyUnramified) {u v : B →+* κ[ε]} (h : u.comp f = v.comp f)
    (h' : ∀ b, (u b).fst = (v b).fst) : u = v := by
  algebraize [f, u.comp f]
  let u' : B →ₐ[A] κ[ε] := { u with commutes' := fun _ => rfl }
  let v' : B →ₐ[A] κ[ε] := { v with commutes' := fun a => (DFunLike.congr_fun h a).symm }
  have huv : u' = v' := Algebra.FormallyUnramified.ext' (TrivSqZeroExt.fstHom κ κ κ).toRingHom
    ⟨2, le_bot_iff.1 ((pow_two _).trans_le (Ideal.mul_le.2 fun a ha b hb => by
      have ha : a.fst = 0 := ha
      have hb : b.fst = 0 := hb
      refine (Submodule.mem_bot _).2 ?_
      ext <;> simp [ha, hb]))⟩ u' v' h'
  exact RingHom.ext fun b => DFunLike.congr_fun huv b

/-- **Of three jets at a point with an étale chart to the union of the axes two have proportional
tangent vectors.** -/
theorem exists_mul_eq_of_hasAxesChart {R : Type} [CommRing R] [Algebra ℂ R] {x : Spec (.of R)}
    (h : HasAxesChart (Spec.map (CommRingCat.ofHom (algebraMap ℂ R))) x) :
    ∃ (κ : Type) (_ : Field κ) (_ : Algebra ℂ κ) (e : R →ₐ[ℂ] κ), RingHom.ker e = x.asIdeal ∧
      ∀ σ : Fin 3 → R →ₐ[ℂ] Jet κ, (∀ k r, (σ k r).re.fst = e r) →
        ∃ i j, i ≠ j ∧ ∃ c : κ, ∀ r, (σ i r).im.fst = c * (σ j r).im.fst := by
  obtain ⟨B, _, _, f, g, y, hf, hg, hy, hx⟩ := exists_etale_of_chart h
  let κ := y.ResidueField
  let π : B →ₐ[ℂ] κ := IsScalarTower.toAlgHom ℂ B _
  refine ⟨κ, inferInstance, inferInstance, π.comp f, ?_, fun σ hσ => ?_⟩
  · rw [← hx]
    exact Ideal.ext fun r => Ideal.ext_iff.1 (Ideal.ker_algebraMap_residueField y) (f r)
  have hl (k) : ∃ τ : B →ₐ[ℂ] Jet κ, (∀ r, τ (f r) = σ k r) ∧ ∀ b, (τ b).re.fst = π b := by
    obtain ⟨τ, hτ, hτ'⟩ := exists_lift_of_formallySmooth (g := (jetValue (κ := κ)).toRingHom)
      ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 hf).2.1
      (fun z => ⟨⟨.inl z, 0⟩, jetValue_apply _⟩) (fun _ _ _ _ => mul_eq_zero_of_jetValue)
      (u := (σ k).toRingHom) (v := π.toRingHom)
      (RingHom.ext fun r => (jetValue_apply _).trans (hσ k r))
    have hτ (r) : τ (f r) = σ k r := DFunLike.congr_fun hτ r
    exact ⟨{ τ with
      commutes' := fun c =>
        (congrArg τ (f.commutes c)).symm.trans ((hτ _).trans ((σ k).commutes c)) }, hτ,
      fun b => (jetValue_apply _).symm.trans (DFunLike.congr_fun hτ' b)⟩
  choose τ hτ hτ' using hl
  have hc (k) : ∃ s : Fin 2, (τ k (g (axesCoord s))).im.fst = 0 := by
    have := im_fst_eq_zero_of_mul_eq_zero (y := τ k (g (axesCoord 0))) (z := τ k (g (axesCoord 1)))
      (by rw [← map_mul, ← map_mul, axesCoord_mul, map_zero, map_zero])
    exact this.elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  choose s hs using hc
  have key (i j : Fin 3) (c : κ)
      (h : ∀ s, (τ i (g (axesCoord s))).im.fst = c * (τ j (g (axesCoord s))).im.fst) (r : R) :
      (σ i r).im.fst = c * (σ j r).im.fst := by
    have hij := eq_of_formallyUnramified hg.formallyUnramified
      (u := (((jetTangent 1).restrictScalars ℂ).comp (τ i)).toRingHom)
      (v := (((jetTangent c).restrictScalars ℂ).comp (τ j)).toRingHom)
      (congrArg AlgHom.toRingHom (axesHom_ext
        (f := (((jetTangent 1).restrictScalars ℂ).comp (τ i)).comp g)
        (g := (((jetTangent c).restrictScalars ℂ).comp (τ j)).comp g) fun s =>
          TrivSqZeroExt.ext ((fst_jetTangent ..).trans (((hτ' i _).trans (hτ' j _).symm).trans
            (fst_jetTangent ..).symm)) ((snd_jetTangent ..).trans (((one_mul _).trans (h s)).trans
              (snd_jetTangent ..).symm))))
      fun b => (fst_jetTangent ..).trans (((hτ' i b).trans (hτ' j b).symm).trans
        (fst_jetTangent ..).symm)
    have h1 := congrArg TrivSqZeroExt.snd (DFunLike.congr_fun hij (f r))
    have h2 := (snd_jetTangent 1 (τ i (f r))).symm.trans (h1.trans (snd_jetTangent c (τ j (f r))))
    rwa [one_mul, hτ, hτ] at h2
  obtain ⟨i, j, hij, hsij⟩ := Fintype.exists_ne_map_eq_of_card_lt s (by simp)
  have ht (t : Fin 2) : t = s j ∨ t = s j + 1 := by
    generalize s j = u
    decide +revert
  by_cases hj : (τ j (g (axesCoord (s j + 1)))).im.fst = 0
  · refine ⟨j, i, hij.symm, 0, key j i 0 fun t => ?_⟩
    rw [zero_mul]
    obtain rfl | rfl := ht t
    exacts [hs j, hj]
  · refine ⟨i, j, hij, _, key i j ((τ i (g (axesCoord (s j + 1)))).im.fst /
      (τ j (g (axesCoord (s j + 1)))).im.fst) fun t => ?_⟩
    obtain rfl | rfl := ht t
    · rw [hs j, mul_zero, ← hsij, hs i]
    · rw [div_mul_cancel₀ _ hj]

/-- The ring of functions on three lines through a point of the plane. -/
abbrev ThreeLines : Type :=
  MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {(X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) ℂ)}

/-- A point of the three lines with values in an algebra. -/
def threeLinesPoint {B : Type} [CommRing B] [Algebra ℂ B] (a b : B) (h : a * b * (a - b) = 0) :
    ThreeLines →ₐ[ℂ] B :=
  Ideal.Quotient.liftₐ _ (aeval ![a, b]) fun x hx => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    simp [h]

/-- The coordinates of the point of the three lines given by `a` and `b` are `a` and `b`. -/
theorem threeLinesPoint_mk {B : Type} [CommRing B] [Algebra ℂ B] {a b : B}
    (h : a * b * (a - b) = 0) (i : Fin 2) :
    threeLinesPoint a b h (Ideal.Quotient.mk _ (X i)) = ![a, b] i :=
  (Ideal.Quotient.lift_mk ..).trans (aeval_X _ i)

/-- **Three lines through a point of the plane have no étale chart to the union of the axes there.**
-/
theorem not_hasAxesChart_threeLines {x : Spec (.of ThreeLines)}
    (hx : ∀ i, Ideal.Quotient.mk _ (X i) ∈ x.asIdeal) :
    ¬HasAxesChart (Spec.map (CommRingCat.ofHom (algebraMap ℂ ThreeLines))) x := by
  intro h
  obtain ⟨κ, _, _, e, he, h⟩ := exists_mul_eq_of_hasAxesChart h
  have he' (i) : e (Ideal.Quotient.mk _ (X i)) = 0 := he.ge (hx i)
  let v : Fin 3 → Fin 2 → Jet κ := ![![ω, 0], ![0, ω], ![ω, ω]]
  have hv (k) : v k 0 * v k 1 * (v k 0 - v k 1) = 0 := by
    fin_cases k <;> simp [v]
  have hv' (k i) : (v k i).re.fst = 0 := by
    fin_cases k <;> fin_cases i <;> simp [v]
  obtain ⟨i, j, hij, c, h⟩ := h (fun k => threeLinesPoint (v k 0) (v k 1) (hv k)) fun k r => by
    have : ((jetValue.restrictScalars ℂ).comp (threeLinesPoint (v k 0) (v k 1) (hv k))) = e :=
      Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => by
        refine (jetValue_apply _).trans (Eq.trans ?_ (he' i).symm)
        refine (congrArg (fun z => z.re.fst) (threeLinesPoint_mk (hv k) i)).trans ?_
        fin_cases i
        exacts [hv' k 0, hv' k 1])
    exact (jetValue_apply _).symm.trans (DFunLike.congr_fun this r)
  have h (t) : (v i t).im.fst = c * (v j t).im.fst := by
    have := h (Ideal.Quotient.mk _ (X t))
    rw [threeLinesPoint_mk, threeLinesPoint_mk] at this
    fin_cases t <;> exact this
  have h0 := h 0
  have h1 := h 1
  fin_cases i <;> fin_cases j <;> simp [v] at h0 h1 hij
  exacts [one_ne_zero (h0.trans h1.symm), one_ne_zero (h1.trans h0.symm)]

end FurtherNotions.StableMap
