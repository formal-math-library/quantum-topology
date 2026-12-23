/-
Inverse images of Zariski open sets under regular maps to a one-point compactification.
-/
import Canon.FurtherTheory.CompactSupportWeights
import Canon.Lemmas.FurtherTheory.Grassmannian.ClopenPart
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Connected
import Canon.Lemmas.FurtherNotions.WeightFiltration.CompactSupport.Scaling
import Canon.Lemmas.FurtherNotions.WeightFiltration.Pairs.Regular

/-!
# Inverse images of open sets under regular maps to the one-point compactification

Let `ε` be a continuous and regular map of a smooth projective variety `S` to the one-point
compactification of the complex points of a variety `X`.  The points of `S` that go to a Zariski
open subset `U` of `X` form a Zariski open set.  Indeed, near such a point the coordinates of an
affine open set are quotients of polynomials, so their values stay bounded; hence the inverse image
is open and closed off the zeros of the denominators.

## Main results

* `FurtherNotions.WeightFiltration.isClosed_preimage_pointsIn`
* `FurtherNotions.WeightFiltration.isZariskiClosedPair_notMem_pointsIn`
-/

open CategoryTheory MvPolynomial AlgebraicGeometry Module Module.Grassmannian Set FurtherTheory
  StatementNotions.SchemePoints Topology

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {X : Scheme.{0}} {π : X ⟶ Spec (.of ℂ)}

/-- Let `F` be a continuous map to the one-point compactification along which the coordinates of an
affine open set `U` are continuous functions `g`, defined everywhere.  Then the inverse image of
`U` is closed. -/
theorem isClosed_preimage_pointsIn [IsSeparated π] {E : Type*} [TopologicalSpace E]
    {F : E → OnePoint (analyticPoints (Over.mk π))} (hF : Continuous F) {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} {ϖ : MvPolynomial (Fin n) ℂ →+* Γ(X, U)}
    (hϖ : Function.Surjective ϖ) (hC : ϖ.comp C = constHom (X := Over.mk π) U)
    {g : E → Fin n → ℂ} (hg : Continuous g)
    (h : ∀ x (q : pointsIn (X := Over.mk π) U), F x = (q : analyticPoints (Over.mk π)) →
      coordinates ϖ q = g x) :
    IsClosed (F ⁻¹' (OnePoint.some '' pointsIn (X := Over.mk π) U)) := by
  have : IsSeparated (Over.mk π).hom := ‹IsSeparated π›
  have := t2Space_analyticPoints (X := Over.mk π)
  let e := chart (X := Over.mk π) hU hϖ hC
  have he : ∀ q, (e q).1 = coordinates ϖ q := fun _ => rfl
  refine isClosed_of_closure_subset fun x hx => ?_
  -- the points of `U` whose coordinates are near those of `x`
  let K : Set (analyticPoints (Over.mk π)) :=
    Subtype.val '' (e ⁻¹' (Subtype.val ⁻¹' Metric.closedBall (g x) 1))
  have hZ : IsClosed {a : Fin n → ℂ | ∀ q ∈ RingHom.ker ϖ, eval a q = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_eq (MvPolynomial.continuous_eval q) continuous_const
  have hK : IsCompact K := (e.isCompact_preimage.2
    (hZ.isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_closedBall _ _))).image
      continuous_subtype_val
  have hN : IsOpen (g ⁻¹' Metric.ball (g x) 1) := Metric.isOpen_ball.preimage hg
  have hx' := hN.inter_closure ⟨Metric.mem_ball_self one_pos, hx⟩
  have hsub : g ⁻¹' Metric.ball (g x) 1 ∩ F ⁻¹' (OnePoint.some '' pointsIn (X := Over.mk π) U) ⊆
      F ⁻¹' (OnePoint.some '' K) := by
    rintro y ⟨hy, q, hq, hqy⟩
    have hq' : (e ⟨q, hq⟩).1 ∈ Metric.closedBall (g x) 1 := by
      rw [he, h y ⟨q, hq⟩ hqy.symm]
      exact Metric.ball_subset_closedBall hy
    exact ⟨q, ⟨⟨q, hq⟩, hq', rfl⟩, hqy⟩
  obtain ⟨q, ⟨q', -, rfl⟩, hq⟩ := closure_minimal hsub
    ((OnePoint.isClosed_image_coe.2 ⟨hK.isClosed, hK⟩).preimage hF) hx'
  exact ⟨q', q'.2, hq⟩

/-- The rows of the Plücker coordinates that differ in one vector from the one at `v`. -/
noncomputable def pluckerRows {n c : ℕ} (v : Fin c → Fin n → ℂ) (φ : Fin c → Dual ℂ (Fin n → ℂ)) :
    Fin c → Fin n → ℂ := fun i j => pluckerCoord φ (Function.update v i (Pi.single j 1))

/-- The linear forms with these rows give the Plücker coordinates in which one vector of `v` is
replaced. -/
theorem rowForm_pluckerRows {n c : ℕ} (v : Fin c → Fin n → ℂ) (φ : Fin c → Dual ℂ (Fin n → ℂ)) :
    rowForm (pluckerRows v φ) = cramerForm φ v :=
  funext fun i => (Pi.basisFun ℂ (Fin n)).ext fun j => by
    rw [cramerForm_apply, Pi.basisFun_apply]
    simp [rowForm, Pi.single_apply, pluckerRows]

/-- Let `O` be a set of points of a closed set `Y` such that a connected family of coframes of
points of `Y` with `G ≠ 0` that meets `O` lies over `O`.  Then `O` is Zariski open in `Y` near its
points with `G ≠ 0`. -/
theorem exists_isZariskiClosedPair_notMem {n a b : ℕ}
    {Y : Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) b)}
    (hY : IsZariskiClosedPair Y) {G : MvPolynomial ((Fin a → Fin n → ℂ) ⊕ (Fin b → Fin n → ℂ)) ℂ}
    {O : Set Y} (hO : ∀ {E : Type} [TopologicalSpace E] [PreconnectedSpace E]
      (A : E → Fin a ⊕ Fin b → Fin n → ℂ) (r : E → Y), Continuous A → Continuous r →
      (∀ x, (r x).1.1.IsCoframe (rowForm (A x ∘ Sum.inl))) →
      (∀ x, (r x).1.2.IsCoframe (rowForm (A x ∘ Sum.inr))) →
      (∀ x, eval (pairCoord (rowForm (A x ∘ Sum.inl)) (rowForm (A x ∘ Sum.inr))) G ≠ 0) →
      (∃ x, r x ∈ O) → ∀ x, r x ∈ O) {y₀ : Y} (hy₀ : y₀ ∈ O)
    (hG : ∀ φ ψ, y₀.1.1.IsCoframe φ → y₀.1.2.IsCoframe ψ → eval (pairCoord φ ψ) G ≠ 0) :
    ∃ D, IsZariskiClosedPair D ∧ y₀.1 ∉ D ∧ ∀ y : Y, y.1 ∉ D → y ∈ O := by
  obtain ⟨φ₀, hφ₀⟩ := exists_isCoframe y₀.1.1
  obtain ⟨ψ₀, hψ₀⟩ := exists_isCoframe y₀.1.2
  obtain ⟨v, hv⟩ := hφ₀.exists_pluckerCoord_ne_zero
  obtain ⟨w, hw⟩ := hψ₀.exists_pluckerCoord_ne_zero
  choose m hm using exists_eval_pairCoord (n := n) (a := a) (b := b)
  obtain ⟨P, hP⟩ := hY
  -- the coframes of points of `Y` with `G ≠ 0`, as sets of rows
  let I : Set (MvPolynomial ((Fin a ⊕ Fin b) × Fin n) ℂ) := m '' P
  let f := m (G * (X (Sum.inl v) * X (Sum.inr w)))
  let A (x : (Fin a ⊕ Fin b) × Fin n → ℂ) : Fin a ⊕ Fin b → Fin n → ℂ := fun i j => x (i, j)
  have hA : ∀ x q, eval x (m q) =
    eval (pairCoord (rowForm (A x ∘ Sum.inl)) (rowForm (A x ∘ Sum.inr))) q := fun x q => hm q (A x)
  have hpt : ∀ x, (∀ p ∈ I, eval x p = 0) ∧ eval x f ≠ 0 → ∃ y : Y,
      y.1.1.IsCoframe (rowForm (A x ∘ Sum.inl)) ∧ y.1.2.IsCoframe (rowForm (A x ∘ Sum.inr)) := by
    rintro x ⟨hI, hf⟩
    rw [hA, map_mul, map_mul, eval_X, eval_X] at hf
    obtain ⟨W₁, h₁⟩ := exists_isCoframe_of_pluckerCoord_ne_zero
      (left_ne_zero_of_mul (right_ne_zero_of_mul hf))
    obtain ⟨W₂, h₂⟩ := exists_isCoframe_of_pluckerCoord_ne_zero
      (right_ne_zero_of_mul (right_ne_zero_of_mul hf))
    exact ⟨⟨(W₁, W₂), (hP (W₁, W₂) _ _ h₁ h₂).2 fun q hq =>
      (hA x q).symm.trans (hI _ ⟨q, hq, rfl⟩)⟩, h₁, h₂⟩
  let O' : Set ((Fin a ⊕ Fin b) × Fin n → ℂ) := {x | ∃ y ∈ O,
    y.1.1.IsCoframe (rowForm (A x ∘ Sum.inl)) ∧ y.1.2.IsCoframe (rowForm (A x ∘ Sum.inr))}
  have huniq : ∀ {x} {y z : Y}, y.1.1.IsCoframe (rowForm (A x ∘ Sum.inl)) →
      y.1.2.IsCoframe (rowForm (A x ∘ Sum.inr)) → z.1.1.IsCoframe (rowForm (A x ∘ Sum.inl)) →
      z.1.2.IsCoframe (rowForm (A x ∘ Sum.inr)) → y = z := fun h₁ h₂ h₃ h₄ =>
    Subtype.ext (Prod.ext (Grassmannian.ext (h₁.symm.trans h₃))
      (Grassmannian.ext (h₂.symm.trans h₄)))
  have hO' : ∀ s ⊆ {x | (∀ p ∈ I, eval x p = 0) ∧ eval x f ≠ 0}, IsPreconnected s →
      (s ∩ O').Nonempty → s ⊆ O' := by
    rintro s hs hsc ⟨x₀, hx₀, y, hy, h₁, h₂⟩ x hx
    have := isPreconnected_iff_preconnectedSpace.1 hsc
    choose r hr₁ hr₂ using fun x : s => hpt x (hs x.2)
    have hcA : Continuous fun x : s => A x := continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply (i, j)).comp continuous_subtype_val
    have hr : Continuous r := by
      refine Continuous.subtype_mk (f := fun x => (r x).1) ((continuous_of_isCoframe
        (A := fun x : s => Matrix.of (A x ∘ Sum.inl)) ?_ fun x => rowForm_eq_rowForms
          (A x ∘ Sum.inl) ▸ hr₁ x).prodMk (continuous_of_isCoframe
        (A := fun x : s => Matrix.of (A x ∘ Sum.inr)) ?_ fun x => rowForm_eq_rowForms
          (A x ∘ Sum.inr) ▸ hr₂ x)) fun x => (r x).2
      · exact continuous_pi fun i => (continuous_apply (Sum.inl i)).comp hcA
      · exact continuous_pi fun i => (continuous_apply (Sum.inr i)).comp hcA
    refine ⟨r ⟨x, hx⟩, hO (fun x : s => A x) r hcA hr hr₁ hr₂ (fun x => ?_)
      ⟨⟨x₀, hx₀⟩, huniq h₁ h₂ (hr₁ ⟨x₀, hx₀⟩) (hr₂ ⟨x₀, hx₀⟩) ▸ hy⟩ _, hr₁ _, hr₂ _⟩
    have := (hs x.2).2
    rw [hA, map_mul] at this
    exact left_ne_zero_of_mul this
  -- the rows of Plücker coordinates
  let x (φ : Fin a → Dual ℂ (Fin n → ℂ)) (ψ : Fin b → Dual ℂ (Fin n → ℂ))
      (s : (Fin a ⊕ Fin b) × Fin n) : ℂ :=
    Sum.elim (pluckerRows v φ) (pluckerRows w ψ) s.1 s.2
  have hx₁ : ∀ {φ ψ} {W : Grassmannian ℂ (Fin n → ℂ) a}, W.IsCoframe φ → pluckerCoord φ v ≠ 0 →
      W.IsCoframe (rowForm (A (x φ ψ) ∘ Sum.inl)) := fun {φ ψ W} hφ hv => by
    rw [show A (x φ ψ) ∘ Sum.inl = pluckerRows v φ from rfl, rowForm_pluckerRows]
    exact isCoframe_cramerForm hφ hv
  have hx₂ : ∀ {φ ψ} {W : Grassmannian ℂ (Fin n → ℂ) b}, W.IsCoframe ψ → pluckerCoord ψ w ≠ 0 →
      W.IsCoframe (rowForm (A (x φ ψ) ∘ Sum.inr)) := fun {φ ψ W} hψ hw => by
    rw [show A (x φ ψ) ∘ Sum.inr = pluckerRows w ψ from rfl, rowForm_pluckerRows]
    exact isCoframe_cramerForm hψ hw
  have hxI : ∀ {y : Y} {φ ψ}, y.1.1.IsCoframe φ → y.1.2.IsCoframe ψ → pluckerCoord φ v ≠ 0 →
      pluckerCoord ψ w ≠ 0 → ∀ p ∈ I, eval (x φ ψ) p = 0 := by
    rintro y φ ψ hφ hψ hv hw _ ⟨p, hp, rfl⟩
    rw [hA]
    exact (hP y.1 _ _ (hx₁ hφ hv) (hx₂ hψ hw)).1 y.2 p hp
  have hf₀ : eval (x φ₀ ψ₀) f ≠ 0 := by
    rw [hA, map_mul, map_mul, eval_X, eval_X]
    have h₁ := hx₁ (ψ := ψ₀) hφ₀ hv
    have h₂ := hx₂ (φ := φ₀) hψ₀ hw
    obtain ⟨c, hc⟩ := h₁.pluckerCoord_proportional hφ₀
    obtain ⟨d, hd⟩ := h₂.pluckerCoord_proportional hψ₀
    exact mul_ne_zero (hG _ _ h₁ h₂)
      (mul_ne_zero (right_ne_zero_of_mul (hc v ▸ hv)) (right_ne_zero_of_mul (hd w ▸ hw)))
  obtain ⟨h, hh, hhO⟩ := exists_eval_ne_zero_of_isPreconnected hO' (w := x φ₀ ψ₀)
    ⟨y₀, hy₀, hx₁ hφ₀ hv, hx₂ hψ₀ hw⟩ hf₀
  let g : MvPolynomial ((Fin a → Fin n → ℂ) ⊕ (Fin b → Fin n → ℂ)) ℂ := bind₁ (fun s => s.1.elim
      (fun i => X (Sum.inl (Function.update v i (Pi.single s.2 1))))
      fun i => X (Sum.inr (Function.update w i (Pi.single s.2 1)))) (f * h)
  have hg : ∀ φ ψ, eval (pairCoord φ ψ) g = eval (x φ ψ) f * eval (x φ ψ) h := fun φ ψ => by
    rw [← map_mul, ← aeval_eq_eval, aeval_bind₁, ← aeval_eq_eval]
    congr 2
    ext ⟨s | s, j⟩ <;> simp [pairCoord, x, pluckerRows]
  refine ⟨_, isZariskiClosedPair_forall_eval_eq_zero (g * (X (Sum.inl v) * X (Sum.inr w))),
    fun hD => ?_, fun y hy => ?_⟩
  · have := hD φ₀ ψ₀ hφ₀ hψ₀
    rw [map_mul, map_mul, eval_X, eval_X, hg] at this
    exact mul_ne_zero (mul_ne_zero hf₀ hh) (mul_ne_zero hv hw) this
  · rw [mem_ofPred_eq] at hy
    push Not at hy
    obtain ⟨φ, ψ, hφ, hψ, hy⟩ := hy
    rw [map_mul, map_mul, eval_X, eval_X, hg] at hy
    have hv := left_ne_zero_of_mul (right_ne_zero_of_mul hy)
    have hw := right_ne_zero_of_mul (right_ne_zero_of_mul hy)
    have hfh := left_ne_zero_of_mul hy
    obtain ⟨z, hz, h₁, h₂⟩ := hhO (x φ ψ) (hxI hφ hψ hv hw) (left_ne_zero_of_mul hfh)
      (right_ne_zero_of_mul hfh)
    exact huniq h₁ h₂ (hx₁ hφ hv) (hx₂ hψ hw) ▸ hz

/-- The values of a polynomial in the Plücker coordinates depend continuously on the coframes. -/
theorem continuous_eval_pairCoord {n a b : ℕ} {E : Type*} [TopologicalSpace E]
    {A : E → Fin a ⊕ Fin b → Fin n → ℂ} (hA : Continuous A)
    (q : MvPolynomial ((Fin a → Fin n → ℂ) ⊕ (Fin b → Fin n → ℂ)) ℂ) : Continuous fun x =>
      eval (pairCoord (rowForm (A x ∘ Sum.inl)) (rowForm (A x ∘ Sum.inr))) q := by
  obtain ⟨p, hp⟩ := exists_eval_pairCoord q
  simp only [← hp]
  exact (MvPolynomial.continuous_eval p).comp (continuous_pi fun s =>
    (continuous_apply s.2).comp ((continuous_apply s.1).comp hA))

variable [IsSeparated π] [LocallyOfFiniteType π] {S : SmoothProjectiveVariety}
  {ε : S.points → OnePoint (analyticPoints (Over.mk π))}

/-- Near a point that a regular map to the one-point compactification sends to an open set, all
points go to it. -/
theorem exists_isZariskiClosedPair_notMem_pointsIn (hε : IsRegularToOnePoint π S ε)
    (hc : Continuous ε) {U : X.Opens} {y₀ : S.points}
    (hy₀ : ε y₀ ∈ OnePoint.some '' pointsIn (X := Over.mk π) U) :
    ∃ D, IsZariskiClosedPair D ∧ y₀.1 ∉ D ∧
      ∀ y : S.points, y.1 ∉ D → ε y ∈ OnePoint.some '' pointsIn (X := Over.mk π) U := by
  have : LocallyOfFiniteType (Over.mk π).hom := ‹LocallyOfFiniteType π›
  obtain ⟨q₀, hq₀, hy₀⟩ := hy₀
  obtain ⟨V, hV, hq₀V, hVU⟩ := exists_isAffineOpen_mem_and_subset (X := X) (x := basePoint q₀)
    (U := U) (mem_pointsIn_iff.1 hq₀)
  obtain ⟨k, ϖ, hϖ, hC⟩ := exists_presentation (X := Over.mk π) hV
  -- the coordinates of the affine open set are quotients near the point
  choose P Q hQ hPQ using fun i : Fin k =>
    hε.2 y₀ q₀ hy₀.symm V (ϖ (MvPolynomial.X i)) (mem_pointsIn_iff.2 hq₀V)
  have hO : ∀ {E : Type} [TopologicalSpace E] [PreconnectedSpace E]
      (A : E → Fin S.codimFst ⊕ Fin S.codimSnd → Fin S.dim → ℂ) (r : E → S.points),
      Continuous A → Continuous r → (∀ x, (r x).1.1.IsCoframe (rowForm (A x ∘ Sum.inl))) →
      (∀ x, (r x).1.2.IsCoframe (rowForm (A x ∘ Sum.inr))) →
      (∀ x, eval (pairCoord (rowForm (A x ∘ Sum.inl)) (rowForm (A x ∘ Sum.inr))) (∏ i, Q i) ≠ 0) →
      (∃ x, r x ∈ {y | ε y ∈ OnePoint.some '' pointsIn (X := Over.mk π) V}) →
      ∀ x, r x ∈ {y | ε y ∈ OnePoint.some '' pointsIn (X := Over.mk π) V} := by
    intro E _ _ A r hA hr hr₁ hr₂ hG hne x
    have hG' : ∀ x i,
        eval (pairCoord (rowForm (A x ∘ Sum.inl)) (rowForm (A x ∘ Sum.inr))) (Q i) ≠ 0 := by
      simpa [Finset.prod_ne_zero_iff] using hG
    have hcl := isClosed_preimage_pointsIn (hc.comp hr) hV hϖ hC
      (continuous_pi fun i => (continuous_eval_pairCoord hA (P i)).div
        (continuous_eval_pairCoord hA (Q i)) fun x => hG' x i)
      fun x q hq => funext fun i => (eq_div_iff (hG' x i)).2
        ((mul_comm _ _).trans (hPQ i (r x) q hq q.2 _ _ (hr₁ x) (hr₂ x)))
    have hop := (OnePoint.isOpen_image_coe.2 (isOpen_pointsIn (X := Over.mk π) V)).preimage
      (hc.comp hr)
    exact (IsClopen.eq_univ ⟨hcl, hop⟩ hne).ge (mem_univ x)
  obtain ⟨D, hD, hy₀D, hDV⟩ := exists_isZariskiClosedPair_notMem S.isZariskiClosed hO
    ⟨q₀, mem_pointsIn_iff.2 hq₀V, hy₀⟩ fun φ ψ hφ hψ => by
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.2 fun i _ => hQ i φ ψ hφ hψ
  exact ⟨D, hD, hy₀D, fun y hy => image_mono (pointsIn_mono hVU) (hDV y hy)⟩

/-- The points that a regular map to the one-point compactification does not send to an open set
form a closed set. -/
theorem isZariskiClosedPair_notMem_pointsIn (hε : IsRegularToOnePoint π S ε) (hc : Continuous ε)
    (U : X.Opens) : IsZariskiClosedPair (Subtype.val ''
      {y : S.points | ε y ∉ OnePoint.some '' pointsIn (X := Over.mk π) U}) := by
  choose D hD hmem hD' using
    fun y₀ : {y : S.points // ε y ∈ OnePoint.some '' pointsIn (X := Over.mk π) U} =>
      exists_isZariskiClosedPair_notMem_pointsIn hε hc y₀.2
  convert isZariskiClosedPair_inter S.isZariskiClosed (isZariskiClosedPair_iInter hD) using 1
  ext W
  rw [mem_inter_iff, mem_iInter]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun y₀ => by_contra fun h => hy (hD' y₀ y h)⟩
  · rintro ⟨hW, h⟩
    exact ⟨⟨W, hW⟩, fun hy => hmem ⟨⟨W, hW⟩, hy⟩ (h _), rfl⟩

end FurtherNotions.WeightFiltration
