/-
Isomorphisms carry borders and their signs.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.CompletionCongr
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSpaces

/-!
# Borders which are carried along

An invertible map of good sections, for example a gauge transformation, extends to the weak ones.
It carries borders of one operator to borders of another one, and the signs of the borders are those
before, for the signs of the operators which are carried along, too.

## Main definition

* `FurtherProofs.InstantonKnot.WeakSpaces.IsCarried W W' τ τ' a b`: the maps `τ` and `τ'` of good
  sections are the isomorphisms `a` and `b` of weak ones.

## Main results

* `FurtherProofs.InstantonKnot.WeakSpaces.HasSign.carried`: **the sign of a border** which is
  carried along.
* `FurtherProofs.InstantonKnot.IsSquareSpace.isCarried`: isometries of the sections over a slice
  act on paths.
-/

open scoped Manifold ContDiff
open Filter MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open SingularInstanton (Border)

namespace FurtherProofs.InstantonKnot

namespace WeakSpaces

variable {X E F E' F' : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] {U U' : Submodule ℝ X}

/-- The maps `τ` and `τ'` of good sections, inverse to each other, are realised by the isomorphisms
`a` and `b` of weak ones. -/
structure IsCarried (W : WeakSpaces U E F) (W' : WeakSpaces U' E' F') (τ τ' : X → X)
    (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') : Prop where
  incl (x : E) : W'.incl (a x) = b (W.incl x)
  exists_value (u : U) : ∃ v : U', v = τ u ∧ W'.value v = b (W.value u)
  exists_value_symm (v : U') : ∃ u : U, u = τ' v ∧ W'.value v = b (W.value u)

variable {W : WeakSpaces U E F} {W' : WeakSpaces U' E' F'} {τ τ' : X → X} {a : E ≃L[ℝ] E'}
  {b : F ≃L[ℝ] F'} {L : E →L[ℝ] F} {L' : E' →L[ℝ] F'} {σ : BorderFunction E F} {f : Border X X}
  {s : ℤ}

/-- **The sign of a border which is carried along.** -/
theorem HasSign.carried (hf : W.HasSign L σ f s) (h : W.IsCarried W' τ τ' a b)
    (hL : ∀ x, L' (a x) = b (L x)) : W'.HasSign L' (σ.carried a b) (f.transport τ τ') s := by
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain ⟨R, hR, rfl⟩ := hf
  have h1 (j : Fin m) : ∃ v : U', v = τ (ψ j) ∧ W'.value v = b (W.value ⟨ψ j, hR.mem j⟩) :=
    h.exists_value ⟨ψ j, hR.mem j⟩
  choose v hv hv' using h1
  have h2 (j : Fin m) : τ (ψ j) ∈ U' := hv j ▸ (v j).2
  obtain ⟨A, hA, hA'⟩ := hR.exists_lastMap
  refine ⟨InstantonKnot.carried a b R, ⟨⟨h2, fun x p => ?_⟩, isInvertible_carried hR.isInvertible,
    A, hA, fun z u y hz hy => ?_⟩, congrArg σ.toFun (carried_symm_carried R)⟩
  · have h3 (j : Fin m) : W'.value ⟨τ (ψ j), h2 j⟩ = b (W.value ⟨ψ j, hR.mem j⟩) :=
      (congrArg W'.value (Subtype.ext (hv j).symm)).trans (hv' j)
    have h4 : L' x = b (L (a.symm x)) := by rw [← hL, a.apply_symm_apply]
    refine (congrArg b (hR.fst_eq (a.symm x) p)).trans ?_
    rw [map_add, map_sum, h4]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => (map_smul b _ _).trans
      (congrArg (p j • ·) (h3 j).symm))
  · obtain ⟨w, hw, hw'⟩ := h.exists_value_symm u
    have h3 : W.incl (a.symm z.1) = W.value w := b.injective (by
      rw [← h.incl, a.apply_symm_apply, hz, hw'])
    have h4 : (R (a.symm z.1, z.2)).2 = y := congrArg Prod.snd hy
    have h5 : b (R (a.symm z.1, z.2)).1 = 0 := congrArg Prod.fst hy
    exact (congrArg (fun x => Q x + M.mulVec z.2) hw.symm).trans (hA' (a.symm z.1, z.2) w y h3
      (Prod.ext (b.map_eq_zero_iff.1 h5) h4))

/-- The sign of a border for other signs of the operators. -/
theorem HasSign.of_isMultiple (hf : W.HasSign L σ f s) {𝒟 : Set (E →L[ℝ] F)} (hL : L ∈ 𝒟)
    {σ' : BorderFunction E F} {c : ℤ} (h : IsMultiple c 𝒟 σ σ') : W.HasSign L σ' f (c * s) := by
  obtain ⟨R, hR, rfl⟩ := hf
  exact ⟨R, hR, h R (hR.corner_eq ▸ hL) hR.isInvertible⟩

/-- **The sign of a border which is carried along** by automorphisms which keep the signs of the
operators, in other coordinates. -/
theorem HasSign.carried_of_isMultiple {W : WeakSpaces U E F} {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
    {L L' : E →L[ℝ] F} {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H]
    [NormedSpace ℝ H] {σ σ' : BorderFunction G H} {α : G ≃L[ℝ] E} {β : H ≃L[ℝ] F}
    (hf : W.HasSign L (σ.carried α β) f s) (h : W.IsCarried W τ τ' a b)
    (hL : ∀ x, L' (a x) = b (L x)) {A : G ≃L[ℝ] G} {B : H ≃L[ℝ] H} (ha : ∀ x, a (α x) = α (A x))
    (hb : ∀ y, b (β y) = β (B y)) {𝒟 : Set (G →L[ℝ] H)}
    (hσ : IsMultiple 1 𝒟 σ (σ'.carried A.symm B.symm))
    (hL𝒟 : β.symm.toContinuousLinearMap ∘L L ∘L α.toContinuousLinearMap ∈ 𝒟) :
    W.HasSign L' (σ'.carried α β) (f.transport τ τ') s := by
  have h1 : IsMultiple 1 {L'} ((σ.carried α β).carried a b) (σ'.carried α β) := fun p q R hR i => by
    set S := InstantonKnot.carried α.symm β.symm (InstantonKnot.carried a.symm b.symm R)
    have h2 : corner S = β.symm.toContinuousLinearMap ∘L L ∘L α.toContinuousLinearMap := by
      rw [corner_carried, corner_carried, Set.mem_singleton_iff.1 hR]
      exact ContinuousLinearMap.ext fun x => congrArg β.symm (b.symm_apply_eq.2 (hL (α x)))
    have h3 : InstantonKnot.carried A B S = InstantonKnot.carried α.symm β.symm R := by
      refine ContinuousLinearMap.ext fun x => ?_
      have h4 : a (α (A.symm x.1)) = α x.1 := by rw [ha, A.apply_symm_apply]
      have h5 (y : F) : B (β.symm (b.symm y)) = β.symm y :=
        β.injective (by rw [← hb, β.apply_symm_apply, b.apply_symm_apply, β.apply_symm_apply])
      exact Prod.ext ((h5 _).trans (congrArg (fun y => β.symm (R (y, x.2)).1) h4))
        (congrArg (fun y => (R (y, x.2)).2) h4)
    exact (congrArg σ'.toFun h3).symm.trans
      (hσ S (h2 ▸ hL𝒟) (isInvertible_carried (isInvertible_carried i)))
  exact one_mul s ▸ (hf.carried h hL).of_isMultiple (Set.mem_singleton _) h1

end WeakSpaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
  {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F} {φ : ℝ → ℝ}

/-- **Isometries of the sections over a slice act on paths** and on square integrable sections over
the cylinder. -/
theorem IsSquareSpace.isCarried (h : IsSquareSpace Φ φ) (hφ : ContDiff ℝ ∞ φ)
    {U : SmoothSection F ≃ₗᵢ[ℝ] SmoothSection F} {a : F.cylinder.jets ≃L[ℝ] F.cylinder.jets}
    {b : Lp V 2 T.cylinder.volume ≃L[ℝ] Lp V 2 T.cylinder.volume}
    (hab : ∀ K, F.cylinder.jetValue (a K) = b (F.cylinder.jetValue K))
    (hb : ∀ f, F.sliceEquiv (b f) =
      (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume
        (F.sliceEquiv f)) {τ τ' : X → X}
    (hτ : ∀ u : U₀, ∃ v : U₀, v = τ u ∧ ∀ t, Φ v t = U (Φ u t))
    (hτ' : ∀ v : U₀, ∃ u : U₀, u = τ' v ∧ ∀ t, Φ v t = U (Φ u t)) :
    (h.weakSpaces hφ).IsCarried (h.weakSpaces hφ) τ τ' a b := by
  have h1 {u v : U₀} (huv : ∀ t, Φ v t = U (Φ u t)) :
      (h.weakSpaces hφ).value v = b ((h.weakSpaces hφ).value u) := by
    refine F.sliceEquiv.injective (Lp.ext ?_)
    rw [hb]
    filter_upwards [h.coeFn_sliceEquiv_value hφ v, h.coeFn_sliceEquiv_value hφ u,
      (completionCongr U).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL (p := 2)
        (F.sliceEquiv ((h.weakSpaces hφ).value u))] with t h2 h3 h4
    refine h2.trans (Eq.trans ?_ ((congrArg (completionCongr U) h3).symm.trans h4.symm))
    rw [map_smul, completionCongr_coe, huv]
  exact ⟨hab, fun u => (hτ u).imp fun v hv => ⟨hv.1, h1 hv.2⟩,
    fun v => (hτ' v).imp fun u hu => ⟨hu.1, h1 hu.2⟩⟩

end FurtherProofs.InstantonKnot
