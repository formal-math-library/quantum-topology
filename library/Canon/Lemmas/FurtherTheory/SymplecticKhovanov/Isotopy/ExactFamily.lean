import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.ExactPath

/-!
# Families of exact diffeomorphisms

Transport along paths of the base and Hamiltonian flows are diffeomorphisms of the ambient space
that carry submanifolds onto submanifolds and change the Liouville form there by differentials,
smoothly in parameters.  Such families can be composed and inverted.

## Main definitions and results

* `FurtherTheory.SymplecticKhovanov.IsExactFamily`
* `FurtherTheory.SymplecticKhovanov.IsExactFamily.isExactPath`
-/

open Set Function EmbeddedKahler
open scoped ContDiff

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {P Q : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- For the parameters `p` in `S` the maps `g p`, with the inverses `g' p`, carry the submanifold
`Y p` onto `Y' p` and change the Liouville form on it by a differential. -/
structure IsExactFamily (S : Set P) (Y Y' : P → Set E) (g g' : P → E → E) : Prop where
  contDiff : ContDiff ℝ ∞ (uncurry g)
  contDiff_inv : ContDiff ℝ ∞ (uncurry g')
  leftInverse : ∀ p, LeftInverse (g' p) (g p)
  rightInverse : ∀ p, Function.RightInverse (g' p) (g p)
  mapsTo : ∀ p ∈ S, MapsTo (g p) (Y p) (Y' p)
  mapsTo_inv : ∀ p ∈ S, MapsTo (g' p) (Y' p) (Y p)
  exact : ∃ k : P → E → ℝ, ContDiff ℝ ∞ (uncurry k) ∧ ∀ p ∈ S, ∀ y ∈ Y p, ∀ v ∈ tangent (Y p) y,
    liouvilleForm (g p y) (fderiv ℝ (g p) y v) = liouvilleForm y v + fderiv ℝ (k p) y v

namespace IsExactFamily

variable {S : Set P} {Y Y' Y'' : P → Set E} {g g' f f' : P → E → E}

/-- The single maps are smooth. -/
theorem contDiff_map (h : IsExactFamily S Y Y' g g') (p : P) : ContDiff ℝ ∞ (g p) :=
  h.contDiff.comp (contDiff_prodMk_right p)

/-- The single inverses are smooth. -/
theorem contDiff_map_inv (h : IsExactFamily S Y Y' g g') (p : P) : ContDiff ℝ ∞ (g' p) :=
  h.contDiff_inv.comp (contDiff_prodMk_right p)

/-- The derivatives are continuous in all variables. -/
theorem continuous_fderiv (h : IsExactFamily S Y Y' g g') :
    Continuous fun q : P × E => fderiv ℝ (g q.1) q.2 :=
  (ContDiff.fderiv (f := fun (q : P × E) y => g q.1 y) (m := ∞) (n := 0)
    (h.contDiff.comp (f := fun q : (P × E) × E => (q.1.1, q.2)) (by fun_prop)) contDiff_snd
    (by simp)).continuous

/-- The derivatives have inverses. -/
theorem fderiv_fderiv (h : IsExactFamily S Y Y' g g') (p : P) (y v : E) :
    fderiv ℝ (g' p) (g p y) (fderiv ℝ (g p) y v) = v := by
  have h1 := (((h.contDiff_map_inv p).differentiable (by simp) (g p y)).hasFDerivAt.comp y
    ((h.contDiff_map p).differentiable (by simp) y).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (h.leftInverse p z).symm)
  exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id y)) v

/-- The derivatives have inverses. -/
theorem fderiv_fderiv' (h : IsExactFamily S Y Y' g g') (p : P) (y v : E) :
    fderiv ℝ (g p) (g' p y) (fderiv ℝ (g' p) y v) = v := by
  have h1 := (((h.contDiff_map p).differentiable (by simp) (g' p y)).hasFDerivAt.comp y
    ((h.contDiff_map_inv p).differentiable (by simp) y).hasFDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (h.rightInverse p z).symm)
  exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id y)) v

/-- The derivatives carry tangent vectors to such. -/
theorem fderiv_mem (h : IsExactFamily S Y Y' g g') {p : P} (hp : p ∈ S) {y v : E}
    (hv : v ∈ tangent (Y p) y) : fderiv ℝ (g p) y v ∈ tangent (Y' p) (g p y) :=
  fderiv_mem_tangent ((h.contDiff_map p).differentiable (by simp) y) (h.mapsTo p hp) hv

/-- A family with other parameters. -/
theorem reparametrise (h : IsExactFamily S Y Y' g g') {u : Q → P} (hu : ContDiff ℝ ∞ u) {T : Set Q}
    (hT : MapsTo u T S) : IsExactFamily T (fun q => Y (u q)) (fun q => Y' (u q)) (fun q => g (u q))
      fun q => g' (u q) := by
  obtain ⟨k, hk, hke⟩ := h.exact
  have hu' : ContDiff ℝ ∞ fun z : Q × E => (u z.1, z.2) :=
    (hu.comp contDiff_fst).prodMk contDiff_snd
  exact ⟨h.contDiff.comp hu', h.contDiff_inv.comp hu', fun q => h.leftInverse _,
    fun q => h.rightInverse _, fun q hq => h.mapsTo _ (hT hq), fun q hq => h.mapsTo_inv _ (hT hq),
    fun q => k (u q), hk.comp hu', fun q hq => hke _ (hT hq)⟩

/-- The inverses are such a family. -/
theorem symm (h : IsExactFamily S Y Y' g g') : IsExactFamily S Y' Y g' g := by
  obtain ⟨k, hk, hke⟩ := h.exact
  have hk' : ContDiff ℝ ∞ fun z : P × E => k z.1 (g' z.1 z.2) :=
    hk.comp (contDiff_fst.prodMk h.contDiff_inv)
  refine ⟨h.contDiff_inv, h.contDiff, h.rightInverse, h.leftInverse, h.mapsTo_inv, h.mapsTo,
    fun p y => -k p (g' p y), hk'.neg, fun p hp y hy v hv => ?_⟩
  have h1 : fderiv ℝ (g' p) y v ∈ tangent (Y p) (g' p y) := fderiv_mem_tangent
    ((h.contDiff_map_inv p).differentiable (by simp) y) (h.mapsTo_inv p hp) hv
  have h2 := hke p hp _ (h.mapsTo_inv p hp hy) _ h1
  have hkd : Differentiable ℝ (k p) := (hk.comp (contDiff_prodMk_right p)).differentiable (by simp)
  have h3 : HasFDerivAt (fun y => -k p (g' p y)) _ y := ((hkd (g' p y)).hasFDerivAt.comp y
      ((h.contDiff_map_inv p).differentiable (by simp) y).hasFDerivAt).neg
  rw [h.rightInverse p y, h.fderiv_fderiv'] at h2
  rw [h3.fderiv, h2]
  simp

/-- Families can be composed. -/
theorem trans (h : IsExactFamily S Y Y' g g') (h' : IsExactFamily S Y' Y'' f f') :
    IsExactFamily S Y Y'' (fun p y => f p (g p y)) fun p y => g' p (f' p y) := by
  obtain ⟨k, hk, hke⟩ := h.exact
  obtain ⟨l, hl, hle⟩ := h'.exact
  refine ⟨h'.contDiff.comp (contDiff_fst.prodMk h.contDiff),
    h.contDiff_inv.comp (contDiff_fst.prodMk h'.contDiff_inv),
    fun p => (h'.leftInverse p).comp (h.leftInverse p),
    fun p => (h'.rightInverse p).comp (h.rightInverse p),
    fun p hp => (h'.mapsTo p hp).comp (h.mapsTo p hp),
    fun p hp => (h.mapsTo_inv p hp).comp (h'.mapsTo_inv p hp), fun p y => k p y + l p (g p y),
    hk.add (hl.comp (contDiff_fst.prodMk h.contDiff)), fun p hp y hy v hv => ?_⟩
  have h1 := (h.contDiff_map p).differentiable (by simp) y
  have h2 : HasFDerivAt (fun y => f p (g p y)) _ y :=
    ((h'.contDiff_map p).differentiable (by simp) (g p y)).hasFDerivAt.comp y h1.hasFDerivAt
  have hkd : Differentiable ℝ (k p) := (hk.comp (contDiff_prodMk_right p)).differentiable (by simp)
  have hld : Differentiable ℝ (l p) := (hl.comp (contDiff_prodMk_right p)).differentiable (by simp)
  have h3 : HasFDerivAt (fun y => k p y + l p (g p y)) _ y :=
    (hkd y).hasFDerivAt.add ((hld (g p y)).hasFDerivAt.comp y h1.hasFDerivAt)
  rw [h2.fderiv, h3.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply]
  rw [hle p hp _ (h.mapsTo p hp hy) _ (h.fderiv_mem hp hv), hke p hp y hy v hv, add_assoc]

/-- **Exact families move paths of exact Lagrangians.** -/
theorem isExactPath_image [FiniteDimensional ℂ E] {d : ℕ} {Y Y' : ℝ → Set E} {g g' f : ℝ → E → E}
    {L : Set E} (h : IsExactFamily (Icc 0 1) Y Y' g g') (hf : IsExactPath d Y L f) :
    IsExactPath d Y' (g 0 '' L) fun r y => g r (f r (g' 0 y)) := by
  obtain ⟨k, hk, hke⟩ := h.exact
  exact hf.comp (Φ := g) (Ψ := g' 0) h.contDiff (h.contDiff_map_inv 0)
    (fun y _ => h.leftInverse 0 y) h.mapsTo (fun r _ => (h.leftInverse r).injective.injOn)
    (fun r _ y _ v _ hv => by rw [← h.fderiv_fderiv r y v, hv, map_zero]) (c := fun _ => 1)
    contDiff_const hk fun r hr y hy v hv => by rw [one_mul, hke r hr y hy v hv]

/-- A family that begins with the identity moves paths of exact Lagrangians to such. -/
theorem isExactPath [FiniteDimensional ℂ E] {d : ℕ} {Y Y' : ℝ → Set E} {g g' f : ℝ → E → E}
    {L : Set E} (h : IsExactFamily (Icc 0 1) Y Y' g g') (h0 : ∀ y, g 0 y = y)
    (hf : IsExactPath d Y L f) : IsExactPath d Y' L fun r y => g r (f r y) := by
  have h1 : g 0 = id := funext h0
  have h2 : g' 0 = id := funext fun y => (congrArg (g' 0) (h0 y).symm).trans (h.leftInverse 0 y)
  have h3 := h.isExactPath_image hf
  rw [h1, h2, image_id] at h3
  exact h3

end IsExactFamily

end FurtherTheory.SymplecticKhovanov
