/-
Square roots of canonical bundles of simply connected manifolds are isomorphic.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LineBundle
import Canon.Lemmas.FurtherTheory.SkeinFloer.VolumeRoot

/-!
# Isomorphisms of square roots of the canonical bundle

The isomorphisms of two square roots of the canonical bundle of a complex manifold form a double
cover.  So over a simply connected manifold all square roots are isomorphic.

## Main results

* `FurtherTheory.LagrangianFloer.CanonicalRoot.exists_hom_square_eq`
-/

open Bundle Topology Set Filter FurtherTheory.SkeinFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer.CanonicalRoot

variable {n : ℕ} {L : Type} [TopologicalSpace L] [ChartedSpace (Coord n) L]
  [IsManifold 𝓘(ℂ, Coord n) ω L] (S S' : CanonicalRoot n L)

variable {S} in
/-- An element whose square is not zero is not zero. -/
theorem ne_zero_of_square_ne_zero {x : L} {s : S.fibre x} (h : S.square x s ≠ 0) : s ≠ 0 := by
  rintro rfl
  rw [← zero_smul ℂ (0 : S.fibre x), S.square_smul, zero_pow two_ne_zero] at h
  exact h (zero_smul ℂ (S.square x 0))

/-- The quotient of the squares of two elements of square roots over the same point. -/
def squareQuotient {x : L} (s : S.fibre x) (s' : S'.fibre x) : ℂ :=
  S'.square x s' (Pi.basisFun ℂ (Fin n)) / S.square x s (Pi.basisFun ℂ (Fin n))

variable {S S'} in
/-- The defining property of the quotient. -/
theorem square_eq_squareQuotient_mul {x : L} {s : S.fibre x} (hs : s ≠ 0) (s' : S'.fibre x)
    (v : Fin n → TangentSpace 𝓘(ℂ, Coord n) x) :
    S'.square x s' v = squareQuotient S S' s s' * S.square x s v :=
  ((eq_div_iff (alternating_basis_ne_zero (S.square_ne_zero x s hs) _)).2
    (alternating_mul_comm (S'.square x s') (S.square x s) v _)).trans
      (div_mul_eq_mul_div _ _ _).symm

variable {S S'} in
/-- The quotient of the squares of continuous families of elements is continuous. -/
theorem continuousAt_squareQuotient {W : Type*} [TopologicalSpace W] {b : W → L}
    {s : ∀ w, S.fibre (b w)} {s' : ∀ w, S'.fibre (b w)} {w₀ : W}
    (hs : ContinuousAt (fun w => TotalSpace.mk' ℂ (b w) (s w)) w₀)
    (hs' : ContinuousAt (fun w => TotalSpace.mk' ℂ (b w) (s' w)) w₀)
    (h0 : ∀ᶠ w in 𝓝 w₀, s w ≠ 0) :
    ContinuousAt (fun w => squareQuotient S S' (s w) (s' w)) w₀ := by
  let e := trivializationAt (Coord n) (TangentSpace 𝓘(ℂ, Coord n) : L → Type _) (b w₀)
  have he : b w₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' (b w₀)
  have hb : ContinuousAt b w₀ := (FiberBundle.continuous_proj ℂ S.fibre).continuousAt.comp hs
  let v : ∀ x : L, Fin n → TangentSpace 𝓘(ℂ, Coord n) x := fun x i => e.symm x (Pi.single i 1)
  have hv : ContinuousAt (fun w i => (⟨b w, v (b w) i⟩ : TangentBundle 𝓘(ℂ, Coord n) L)) w₀ :=
    continuousAt_pi.2 fun i => (e.continuousOn_symm.continuousAt
      (x := (b w₀, (Pi.single i 1 : Coord n)))
      ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨he, trivial⟩)).comp
      (f := fun w => (b w, (Pi.single i 1 : Coord n))) (hb.prodMk continuousAt_const)
  have hv0 : ∀ x ∈ e.baseSet, ∀ s : S.fibre x, s ≠ 0 → S.square x s (v x) ≠ 0 := fun x hx s hs => by
    let f : Module.Basis (Fin n) ℂ (Coord n) := (Pi.basisFun ℂ (Fin n)).map
      (e.continuousLinearEquivAt ℂ x hx).symm.toLinearEquiv
    have hf : ⇑f = v x := funext fun i => ((Pi.basisFun ℂ (Fin n)).map_apply _ i).trans
      (congrArg (e.continuousLinearEquivAt ℂ x hx).symm (Pi.basisFun_apply ℂ _ i))
    exact hf ▸ alternating_basis_ne_zero (S.square_ne_zero x s hs) f
  have key : ∀ (T : CanonicalRoot n L) {t : ∀ w, T.fibre (b w)},
      ContinuousAt (fun w => TotalSpace.mk' ℂ (b w) (t w)) w₀ →
        ContinuousAt (fun w => T.square (b w) (t w) (v (b w))) w₀ := fun T t ht =>
    T.continuous_square.continuousAt.comp (f := fun w =>
      (⟨(⟨b w, t w⟩, fun i => ⟨b w, v (b w) i⟩), fun _ => rfl⟩ : {p : TotalSpace ℂ T.fibre ×
        (Fin n → TangentBundle 𝓘(ℂ, Coord n) L) // ∀ i, (p.2 i).proj = p.1.proj}))
      (IsInducing.subtypeVal.continuousAt_iff.2 (ht.prodMk hv))
  refine ((key S' hs').div (key S hs) (hv0 _ he _ h0.self_of_nhds)).congr ?_
  filter_upwards [h0, hb (e.open_baseSet.mem_nhds he)] with w hw hwe
  exact (div_eq_iff (hv0 _ hwe _ hw)).2 (square_eq_squareQuotient_mul hw _ _)

variable {S S'} in
/-- The quotient for multiples of the elements. -/
theorem squareQuotient_smul {x : L} (c c' : ℂ) (s : S.fibre x) (s' : S'.fibre x) :
    squareQuotient S S' (c • s) (c' • s') = c' ^ 2 / c ^ 2 * squareQuotient S S' s s' := by
  have h (T : CanonicalRoot n L) (c : ℂ) (t : T.fibre x) : T.square x (c • t)
      (Pi.basisFun ℂ (Fin n)) = c ^ 2 * T.square x t (Pi.basisFun ℂ (Fin n)) :=
    congrArg (fun α : Coord n [⋀^Fin n]→L[ℂ] ℂ => α (Pi.basisFun ℂ (Fin n))) (T.square_smul x c t)
  exact (congrArg₂ (· / ·) (h S' c' s') (h S c s)).trans (mul_div_mul_comm _ _ _ _)

/-- **Over a simply connected manifold all square roots of the canonical bundle are isomorphic.** -/
theorem exists_hom_square_eq [SimplyConnectedSpace L] :
    ∃ φ : ∀ x, S.fibre x →L[ℂ] S'.fibre x,
      (Continuous fun x => TotalSpace.mk' (ℂ →L[ℂ] ℂ) (E := fun x => S.fibre x →L[ℂ] S'.fibre x) x
        (φ x)) ∧ ∀ x s, S'.square x (φ x s) = S.square x s := by
  have : LocallyPathConnectedSpace L := ChartedSpace.locallyPathConnectedSpace (Coord n) L
  choose u U hU hxU hu using exists_section S.fibre
  let q : TotalSpace (ℂ →L[ℂ] ℂ) (fun x => S.fibre x →L[ℂ] S'.fibre x) → ℂ := fun p =>
    squareQuotient S S' (u p.proj p.proj) (p.snd (u p.proj p.proj))
  have hq : ∀ x (φ : S.fibre x →L[ℂ] S'.fibre x) (s : S.fibre x), s ≠ 0 →
      q ⟨x, φ⟩ = squareQuotient S S' s (φ s) := fun x φ s hs => by
    have h := lineRatio_smul_self s (hu x x (hxU x)).1
    have h0 : lineRatio S.fibre s (u x x) ≠ 0 := fun h0 => hs (by rw [← h, h0, zero_smul])
    rw [← h, map_smul, squareQuotient_smul, div_self (pow_ne_zero 2 h0), one_mul]
  have hc : Continuous q := continuous_iff_continuousAt.2 fun p => by
    have hp : ContinuousAt (fun p : TotalSpace (ℂ →L[ℂ] ℂ) fun x => S.fibre x →L[ℂ] S'.fibre x =>
        p.proj) p := (FiberBundle.continuous_proj _ _).continuousAt
    have hs : ContinuousAt (fun p' : TotalSpace (ℂ →L[ℂ] ℂ) fun x => S.fibre x →L[ℂ] S'.fibre x =>
        TotalSpace.mk' ℂ p'.proj (u p.proj p'.proj)) p := (hu p.proj p.proj (hxU _)).2.comp hp
    have hU' : ∀ᶠ p' : TotalSpace (ℂ →L[ℂ] ℂ) fun x => S.fibre x →L[ℂ] S'.fibre x in 𝓝 p,
        u p.proj p'.proj ≠ 0 :=
      (hp.eventually_mem ((hU p.proj).mem_nhds (hxU _))).mono fun p' hp' => (hu p.proj _ hp').1
    refine (continuousAt_squareQuotient hs (continuousAt_id.clm_bundle_apply (F₁ := ℂ) (F₂ := ℂ) hs)
      hU').congr (hU'.mono fun p' h => (hq _ p'.snd _ h).symm)
  have hsq : ∀ x (c : ℂ) (φ : S.fibre x →L[ℂ] S'.fibre x), q ⟨x, c • φ⟩ = c ^ 2 * q ⟨x, φ⟩ :=
    fun x c φ => by
      have h := squareQuotient_smul (S := S) (S' := S') 1 c (u x x) (φ (u x x))
      rw [one_smul, one_pow, div_one] at h
      exact h
  have h0 : ∀ x (φ : S.fibre x →L[ℂ] S'.fibre x), φ ≠ 0 → q ⟨x, φ⟩ ≠ 0 := fun x φ hφ => by
    have h := (hu x x (hxU x)).1
    refine div_ne_zero (alternating_basis_ne_zero (S'.square_ne_zero x _ fun h' => hφ ?_) _)
      (alternating_basis_ne_zero (S.square_ne_zero x _ h) _)
    exact hom_ext_of_ne_zero (E₁ := S.fibre) (E₂ := S'.fibre) h h'
  obtain ⟨φ, hφ, h⟩ := exists_section_quadratic
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := ℂ)).symm hc hsq h0
  refine ⟨φ, hφ, fun x s => ?_⟩
  obtain rfl | hs := eq_or_ne s 0
  · have hz (T : CanonicalRoot n L) : T.square x 0 = 0 :=
      not_not.1 fun h => ne_zero_of_square_ne_zero h rfl
    rw [map_zero, hz, hz]
  · ext v
    rw [square_eq_squareQuotient_mul hs, ← hq x _ s hs, h, one_mul]

end FurtherTheory.LagrangianFloer.CanonicalRoot

end
