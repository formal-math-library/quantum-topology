/-
Naturality of the Euler classes for linear actions on orbibundles.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.InverseEuler

/-!
# Naturality of Euler classes for linear actions

Let an equivariant map of two orbibundles of the same rank be linear and injective on every fibre.
Then the Euler class of the first one is the pull-back of that of the second one.  So the Euler
class of a direct sum is the product of those of the summands.

## Main definitions

* `GromovWitten.Orbibundle.IsFibrewise`: the maps.

## Main results

* `GromovWitten.Orbibundle.IsFibrewise.map_euler`: naturality.
* `GromovWitten.Orbibundle.euler_eq_mul`: direct sums.
-/

open Set Topology AlgebraicTopology StableMappingClass.Recon StableMappingClass.Moduli OpenCochains
  Polynomial

noncomputable section

namespace GromovWitten.Orbibundle

attribute [local instance] nonzeroSeqAction

/-- A linear automorphism keeps the class of the origin. -/
theorem map_linear_originCochain_sub_mem : ∀ {v : ℕ} {L : (Fin v → ℂ) →L[ℂ] (Fin v → ℂ)},
    Function.Injective L → singularCochainMap ℂ ℂ (2 * v) (L : C(Fin v → ℂ, Fin v → ℂ))
      (originCochain v) - originCochain v ∈
        relativeCoboundaries ℂ (Fin v → ℂ) ℂ ({0}ᶜ : Set (Fin v → ℂ)) (2 * v)
  | 0, _, _ => mem_of_eq_of_mem (sub_self _) (Submodule.zero_mem _)
  | m + 1, L, hL => by
    have h := mapsTo_linear_compl_zero hL
    refine (relativeCohomology.mk_eq_mk_iff (relativeCocycleMap ℂ ℂ (2 * (m + 1)) _ h
      (originClass ℂ m).out) (originClass ℂ m).out).1 ?_
    exact (relativeCohomology.map_mk ..).symm.trans ((congrArg _ (Quotient.out_eq _)).trans
      ((map_linear_eq ℂ hL h _).trans (Quotient.out_eq _).symm))

variable {B B₁ : Type} [TopologicalSpace B] [TopologicalSpace B₁] {D D₁ v v₁ : ℕ}
  {chart : B → OrbifoldChart D B} {chart₁ : B₁ → OrbifoldChart D₁ B₁} {w : Fin v → ℕ}
  {w₁ : Fin v₁ → ℕ}

/-- A map of the total spaces of two orbibundles is **linear on the fibres**: it is so in the
charts. -/
def IsFibreLinear (E : Orbibundle chart w) (E₁ : Orbibundle chart₁ w₁) (φ : E.Total → E₁.Total) :
    Prop :=
  ∀ b, ∀ u ∈ (E.chartAt b).source, ∃ b₁, ∃ u₁ ∈ (E₁.chartAt b₁).source,
    ∃ L : (Fin v → ℂ) →ₗ[ℂ] (Fin v₁ → ℂ), ∀ y,
      φ ((E.chartAt b).toFun (u, y)) = (E₁.chartAt b₁).toFun (u₁, L y)

/-- A map of the total spaces of two orbibundles of the same rank over a map of the bases is
**fibrewise** if it is linear and injective on every fibre. -/
structure IsFibrewise (E : Orbibundle chart w) (E₁ : Orbibundle chart₁ w₁) (f : C(B, B₁))
    (φ : C(E.Total, E₁.Total)) : Prop where
  rank_eq : v = v₁
  proj_apply : ∀ x, E₁.proj (φ x) = f (E.proj x)
  isFibreLinear : IsFibreLinear E E₁ φ
  mem_range_zero : ∀ x, φ x ∈ range E₁.zero → x ∈ range E.zero

variable {E : Orbibundle chart w} {E₁ : Orbibundle chart₁ w₁}

namespace IsFibreLinear

variable {B₂ B₃ : Type} [TopologicalSpace B₂] [TopologicalSpace B₃] {D₂ D₃ v₂ v₃ : ℕ}
  {chart₂ : B₂ → OrbifoldChart D₂ B₂} {chart₃ : B₃ → OrbifoldChart D₃ B₃} {w₂ : Fin v₂ → ℕ}
  {w₃ : Fin v₃ → ℕ} {E₂ : Orbibundle chart₂ w₂} {E₃ : Orbibundle chart₃ w₃}

/-- Two maps to the external sum. -/
theorem prodMk {φ₁ : E.Total → E₁.Total} {φ₂ : E.Total → E₂.Total} (h₁ : IsFibreLinear E E₁ φ₁)
    (h₂ : IsFibreLinear E E₂ φ₂) : IsFibreLinear E (E₁.prod E₂) fun x => (φ₁ x, φ₂ x) := by
  intro b u hu
  obtain ⟨b₁, u₁, hu₁, L₁, hL₁⟩ := h₁ b u hu
  obtain ⟨b₂, u₂, hu₂, L₂, hL₂⟩ := h₂ b u hu
  have h := (splitCoord D₁ D₂).apply_symm_apply (u₁, u₂)
  refine ⟨(b₁, b₂), (splitCoord D₁ D₂).symm (u₁, u₂), mem_of_eq_of_mem
    (s := (E₁.chartAt b₁).source ×ˢ (E₂.chartAt b₂).source) h ⟨hu₁, hu₂⟩,
    (splitCoord v₁ v₂).symm.toLinearMap ∘ₗ L₁.prod L₂, fun y => ?_⟩
  have h' := (splitCoord v₁ v₂).apply_symm_apply (L₁ y, L₂ y)
  exact Prod.ext ((hL₁ y).trans (congrArg₂ (fun a c => (E₁.chartAt b₁).toFun (a, c))
    (congrArg Prod.fst h) (congrArg Prod.fst h')).symm) ((hL₂ y).trans
      (congrArg₂ (fun a c => (E₂.chartAt b₂).toFun (a, c)) (congrArg Prod.snd h)
        (congrArg Prod.snd h')).symm)

/-- The composite of two maps. -/
theorem comp {ψ : E₁.Total → E₂.Total} {φ : E.Total → E₁.Total} (h : IsFibreLinear E₁ E₂ ψ)
    (h' : IsFibreLinear E E₁ φ) : IsFibreLinear E E₂ fun x => ψ (φ x) := by
  intro b u hu
  obtain ⟨b₁, u₁, hu₁, L₁, hL₁⟩ := h' b u hu
  obtain ⟨b₂, u₂, hu₂, L₂, hL₂⟩ := h b₁ u₁ hu₁
  exact ⟨b₂, u₂, hu₂, L₂ ∘ₗ L₁, fun y => (congrArg ψ (hL₁ y)).trans (hL₂ _)⟩

variable (E₁ E₂)

/-- The first vector of a pair. -/
theorem fst : IsFibreLinear (E₁.prod E₂) E₁ Prod.fst := fun b _ hu =>
  ⟨b.1, _, hu.1, LinearMap.fst ℂ _ _ ∘ₗ (splitCoord v₁ v₂).toLinearMap, fun _ => rfl⟩

/-- The second vector of a pair. -/
theorem snd : IsFibreLinear (E₁.prod E₂) E₂ Prod.snd := fun b _ hu =>
  ⟨b.2, _, hu.2, LinearMap.snd ℂ _ _ ∘ₗ (splitCoord v₁ v₂).toLinearMap, fun _ => rfl⟩

section pi

variable {N : ℕ} {D' r : Fin N → ℕ} {B' : Fin N → Type} [∀ i, TopologicalSpace (B' i)]
  {chart' : ∀ i, B' i → OrbifoldChart (D' i) (B' i)} {w' : ∀ i, Fin (r i) → ℕ}
  (E' : ∀ i, Orbibundle (chart' i) (w' i))

/-- One of the vectors of a family. -/
theorem eval (i : Fin N) : IsFibreLinear (Orbibundle.pi E') (E' i) fun x => x i := fun b _ hu =>
  ⟨b i, _, hu i trivial, LinearMap.proj i ∘ₗ (piCoord r).toLinearMap, fun _ => rfl⟩

variable {E'}

/-- A family of maps to the external sum. -/
theorem piMk {φ : ∀ i, E.Total → (E' i).Total} (h : ∀ i, IsFibreLinear E (E' i) (φ i)) :
    IsFibreLinear E (Orbibundle.pi E') fun x i => φ i x := by
  intro b u hu
  choose b' u' hu' L hL using fun i => h i b u hu
  have h1 := (piCoord D').apply_symm_apply u'
  refine ⟨b', (piCoord D').symm u', mem_of_eq_of_mem
    (s := univ.pi fun i => ((E' i).chartAt (b' i)).source) h1 fun i _ => hu' i,
    (piCoord r).symm.toLinearMap ∘ₗ LinearMap.pi L, fun y => funext fun i => ?_⟩
  exact (hL i y).trans (congrArg₂ (fun a c => ((E' i).chartAt (b' i)).toFun (a, c)) (congrFun h1 i)
    (congrFun ((piCoord r).apply_symm_apply fun i => L i y) i)).symm

end pi

end IsFibreLinear

namespace IsFibrewise

variable {f : C(B, B₁)} {φ : C(E.Total, E₁.Total)} (h : IsFibrewise E E₁ f φ)

include h

/-- Zero vectors go to zero vectors. -/
theorem map_zero (b : B) : φ (E.zero b) = E₁.zero (f b) := by
  obtain ⟨b₁, u₁, hu₁, L, hL⟩ := h.isFibreLinear b 0 (E.chartAt b).zero_mem
  have h1 := E.zero_apply b 0 (E.chartAt b).zero_mem
  rw [E.apply_zero] at h1
  have h2 : φ (E.zero b) = E₁.zero ((chart₁ b₁).toFun u₁) := by
    rw [h1, hL, _root_.map_zero, E₁.zero_apply b₁ u₁ hu₁]
  have h3 := h.proj_apply (E.zero b)
  rw [h2, E₁.proj_zero, E.proj_zero] at h3
  rw [h2, h3]

variable [CompactSpace B] [Nonempty B] [CompactSpace B₁] [Nonempty B₁]

/-- **The Euler class is natural.** -/
theorem map_euler {ρ : LinearAction E} {ρ₁ : LinearAction E₁}
    (hs : ∀ t x, φ (ρ.act t x) = ρ₁.act t (φ x)) :
    ρ₁.euler.map (ComplexCohomology.pullback f).toRingHom = ρ.euler := by
  obtain rfl := h.rank_eq
  let Φ := homotopyQuotientMap (P := ρ.Space) (P' := ρ₁.Space) id φ fun t x => hs (t ()) x
  have hΦ : MapsTo Φ (range ρ.borelZero)ᶜ (range ρ₁.borelZero)ᶜ := fun z hz h1 => by
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective z
    exact hz ((ρ.toHomotopyQuotient_mem_range p).2 (h.mem_range_zero _
      ((ρ₁.toHomotopyQuotient_mem_range (φ p.1, p.2)).1 h1)))
  have key : singularCochainMap ℂ ℂ (2 * v) Φ ρ₁.thomCochain - ρ.thomCochain ∈
      relativeCoboundaries ℂ (HomotopyQuotient Unit ρ.Space) ℂ (range ρ.borelZero)ᶜ (2 * v) := by
    refine ρ.mem_relativeCoboundaries_of_fibres (Submodule.sub_mem _ (relativeCocycleMap ℂ ℂ _ Φ
      hΦ ⟨_, ρ₁.thomCochain_mem⟩).2 ρ.thomCochain_mem) fun b u e => ?_
    obtain ⟨b₁, u₁, hu₁, L, hL⟩ := h.isFibreLinear b u.1 u.2
    have hi : Function.Injective L.toContinuousLinearMap :=
      (injective_iff_map_eq_zero L).2 fun y hy => (E.toFun_mem_range_zero u.2).1
        (h.mem_range_zero _ (by rw [hL, hy]; exact (E₁.toFun_mem_range_zero hu₁).2 rfl))
    have h1 := singularCochainMap_mem_relativeCoboundaries (mapsTo_linear_compl_zero hi)
      (ρ₁.map_thomCochain_sub_mem ⟨u₁, hu₁⟩ e)
    have h2 := Submodule.sub_mem _ (Submodule.add_mem _ h1 (map_linear_originCochain_sub_mem hi))
      (ρ.map_thomCochain_sub_mem u e)
    rw [map_sub, sub_add_sub_cancel, sub_sub_sub_cancel_right] at h2
    have h3 : Φ.comp (ρ.fibre u e) = (ρ₁.fibre ⟨u₁, hu₁⟩ e).comp
        (L.toContinuousLinearMap : C(Fin v → ℂ, Fin v → ℂ)) :=
      ContinuousMap.ext fun y => congrArg (fun x => toHomotopyQuotient (ι := Unit) (P := ρ₁.Space)
        (x, e)) (hL y)
    rw [map_sub, singularCochainMap_comm h3]
    exact h2
  have hz : Φ.comp ρ.borelZero = ρ₁.borelZero.comp (stillMap f) := homotopyQuotient_ext fun p =>
    congrArg (fun x => toHomotopyQuotient (ι := Unit) (P := ρ₁.Space) (x, p.2)) (h.map_zero p.1)
  rw [← toPolynomial_pullback_stillMap, LinearAction.euler, LinearAction.euler,
    ofPolynomial_toPolynomial]
  refine congrArg (toPolynomial B) ((singularCohomologyRingMap_of _ _ _ _).trans
    (congrArg (ComplexCohomology.of (2 * v)) (singularCohomologyB.mk_eq_mk_iff.2 ?_)))
  have h4 := singularCochainMap_mem_singularCoboundaries ρ.borelZero key
  rw [map_sub, singularCochainMap_comm hz] at h4
  exact h4

end IsFibrewise

variable [CompactSpace B] [Nonempty B] {D₂ v₂ s : ℕ} {chart₁ : B → OrbifoldChart D₁ B}
  {chart₂ : B → OrbifoldChart D₂ B} {w₂ : Fin v₂ → ℕ} {k : Fin s → ℕ} {S : Orbibundle chart k}
  {E₁ : Orbibundle chart₁ w₁} {E₂ : Orbibundle chart₂ w₂}

/-- **The Euler class of a direct sum** is the product of those of the summands. -/
theorem euler_eq_mul {σ : LinearAction S} {ρ₁ : LinearAction E₁} {ρ₂ : LinearAction E₂}
    {φ₁ : C(S.Total, E₁.Total)} {φ₂ : C(S.Total, E₂.Total)}
    (h : IsFibrewise S (E₁.prod E₂) ((ContinuousMap.id B).prodMk (.id B)) (φ₁.prodMk φ₂))
    (h₁ : ∀ t x, φ₁ (σ.act t x) = ρ₁.act t (φ₁ x)) (h₂ : ∀ t x, φ₂ (σ.act t x) = ρ₂.act t (φ₂ x)) :
    σ.euler = ρ₁.euler * ρ₂.euler := by
  rw [← h.map_euler (ρ := σ) (ρ₁ := ρ₁.prod ρ₂) fun t x => Prod.ext (h₁ t x) (h₂ t x),
    LinearAction.euler_prod, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map]
  have hid (p : C(B × B, B)) (hp : p.comp ((ContinuousMap.id B).prodMk (.id B)) = .id B) :
      ((ComplexCohomology.pullback ((ContinuousMap.id B).prodMk (.id B))).toRingHom.comp
        (ComplexCohomology.pullback p).toRingHom) = .id _ := by
    refine RingHom.ext fun a => ?_
    have h1 := DFunLike.congr_fun (singularCohomologyRingMap_comp (R := ℂ) p
      ((ContinuousMap.id B).prodMk (.id B))) a
    rw [hp] at h1
    exact h1.symm.trans (DFunLike.congr_fun (singularCohomologyRingMap_id (R := ℂ) (X := B)) a)
  rw [hid _ rfl, hid _ rfl, Polynomial.map_id, Polynomial.map_id]

end GromovWitten.Orbibundle
