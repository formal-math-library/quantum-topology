/-
Natural families of maps that do not see the transparent objects.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Finite.TransparentCover

/-!
# Families given by the small quantum group

Let `M` be a vector space.  A family of maps `V → V ⊗ M`, one on every object of finite rank of
`Rep_q(G)`, is *small* when it is natural and its map on `T ⊗ V`, for `T` fixed by the small
quantum group `u_q`, is that on `V`.  Such a family commutes with all maps of `u_q`-modules, and
since a faithful object generates the modules over the image of `u_q`, it is the action of an
element of `u_q ⊗ M`.

* `FurtherTheorems.PuncturedSurface.IsSmallFamily`: the small families.
* `FurtherTheorems.PuncturedSurface.IsSmallFamily.exists_eq_smallAct`: they come from `u_q ⊗ M`.
-/

open CategoryTheory TensorProduct QuantumGroup ChainFactorization

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The action of the small quantum group on a vector. -/
def smallAct (V : FreeLusztigRep G ℂ q) (v : V.obj.V) : G.smallSubalgebra q →ₗ[ℂ] V.obj.V :=
  LinearMap.applyₗ (R := ℂ) v ∘ₗ V.obj.ρ.toLinearMap ∘ₗ (G.smallSubalgebra q).val.toLinearMap

/-- The value of the orbit map of `v` at `a`. -/
@[simp]
theorem smallAct_apply (V : FreeLusztigRep G ℂ q) (v : V.obj.V) (a : G.smallSubalgebra q) :
    smallAct V v a = V.obj.ρ a v :=
  rfl

/-- A family of maps `V → V ⊗ M` is **small** when it is natural and does not see the objects fixed
by the small quantum group. -/
structure IsSmallFamily (X : ∀ V : FreeLusztigRep G ℂ q, V.obj.V →ₗ[ℂ] V.obj.V ⊗[ℂ] M) :
    Prop where
  /-- The maps commute with the morphisms. -/
  natural : ∀ {V W : FreeLusztigRep G ℂ q} (f : V ⟶ W) (v : V.obj.V),
    X W (f.hom.1 v) = f.hom.1.rTensor M (X V v)
  /-- The map on `T ⊗ V` is that on `V` if the small quantum group fixes `T`. -/
  transparent : ∀ T V : FreeLusztigRep G ℂ q, T.obj.smallInvariants = ⊤ →
    ∀ (t : T.obj.V) (v : V.obj.V), X (ModuliGenerators.tensorObj T V) (t ⊗ₜ[ℂ] v) =
      (TensorProduct.assoc ℂ T.obj.V V.obj.V M).symm (t ⊗ₜ[ℂ] X V v)

namespace IsSmallFamily

variable {X : ∀ V : FreeLusztigRep G ℂ q, V.obj.V →ₗ[ℂ] V.obj.V ⊗[ℂ] M} (hX : IsSmallFamily X)
  (hq : G.IsFrobeniusOrder q)

include hX hq

/-- A small family commutes with the maps that commute with the small quantum group. -/
theorem apply_map {P V : FreeLusztigRep G ℂ q} (f : P.obj.V →ₗ[ℂ] V.obj.V)
    (hf : ∀ a ∈ G.smallSubalgebra q, f ∘ₗ P.obj.ρ a = V.obj.ρ a ∘ₗ f) (p : P.obj.V) :
    X V (f p) = f.rTensor M (X P p) := by
  obtain ⟨F, _, m, hm⟩ := SmallImage.exists_hom_of_commute hq P V
  let T : FreeLusztigRep G ℂ q := IsFrobeniusMap.pullFree hq F
  obtain ⟨w, hw⟩ : ∃ w : T.obj.V, ∀ p, m.hom.1 (w ⊗ₜ[ℂ] p) = f p := hm f hf
  let m' : T.obj.V ⊗[ℂ] P.obj.V →ₗ[ℂ] V.obj.V := m.hom.1
  have key : ∀ z : P.obj.V ⊗[ℂ] M,
      m'.rTensor M ((TensorProduct.assoc ℂ T.obj.V P.obj.V M).symm (w ⊗ₜ[ℂ] z)) =
        f.rTensor M z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x c =>
      rw [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      exact congrArg (· ⊗ₜ[ℂ] c) (hw x)
    | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
  refine (congrArg (X V) (hw p).symm).trans ((hX.natural m _).trans ?_)
  exact (congrArg (m'.rTensor M) (hX.transparent T P
    (IsFrobeniusMap.smallInvariants_pullFree hq F) w p)).trans (key _)

/-- **A small family is the action of an element of `u_q ⊗ M`.** -/
theorem exists_eq_smallAct :
    ∃ t : G.smallSubalgebra q ⊗[ℂ] M, ∀ V v, X V v = (smallAct V v).rTensor M t := by
  obtain ⟨P, hP⟩ := SmallImage.exists_faithful_object hq
  let ρ : G.smallSubalgebra q →ₐ[ℂ] Module.End ℂ P.obj.V :=
    P.obj.ρ.comp (G.smallSubalgebra q).val
  let π : G.smallSubalgebra q →ₐ[ℂ] ρ.range := ρ.rangeRestrict
  have hker : ∀ a, π a = 0 ↔ P.obj.ρ a = 0 := fun a => Subtype.ext_iff
  obtain ⟨n, r, p, hr, hsum⟩ := SmallImage.exists_sum_apply_eq_of_faithful hP
    ((Algebra.lmul ℂ ρ.range).comp π)
    (fun a ha => by rw [AlgHom.comp_apply, (hker a).2 ha, map_zero]) 1
  obtain ⟨s, hs⟩ := π.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 ρ.rangeRestrict_surjective)
  have hs' : ∀ h, π (s h) = h := fun h => LinearMap.congr_fun hs h
  have heq : ∀ (V : FreeLusztigRep G ℂ q) (a b : G.smallSubalgebra q), π a = π b →
      V.obj.ρ a = V.obj.ρ b := fun V a b hab => by
    rw [← sub_eq_zero, ← map_sub]
    exact hP V _ (a - b).2 ((hker (a - b)).1 (by rw [map_sub, hab, sub_self]))
  refine ⟨∑ i, (s ∘ₗ r i).rTensor M (X P (p i)), fun V v => ?_⟩
  -- the maps `P → V` that the generation of `u_q` by `P` gives at `v`
  let f : Fin n → P.obj.V →ₗ[ℂ] V.obj.V := fun i => smallAct V v ∘ₗ s ∘ₗ r i
  have hf : ∀ i, ∀ a ∈ G.smallSubalgebra q, f i ∘ₗ P.obj.ρ a = V.obj.ρ a ∘ₗ f i :=
    fun i a ha => LinearMap.ext fun x => by
      have h1 : r i (P.obj.ρ a x) = π ⟨a, ha⟩ * r i x := LinearMap.congr_fun (hr i ⟨a, ha⟩) x
      have h2 := heq V (s (r i (P.obj.ρ a x))) (⟨a, ha⟩ * s (r i x)) (by
        rw [hs', h1, map_mul, hs'])
      exact (LinearMap.congr_fun h2 v).trans (LinearMap.congr_fun (map_mul V.obj.ρ a _) v)
  have hv : ∑ i, f i (p i) = v := by
    have h1 : ∑ i, f i (p i) = smallAct V v (s (∑ i, r i (p i))) := by
      rw [map_sum, map_sum]
      rfl
    rw [h1, hsum, smallAct_apply, heq V (s 1) 1 (by rw [hs', map_one])]
    exact LinearMap.congr_fun (map_one V.obj.ρ) v
  conv_lhs => rw [← hv]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hX.apply_map hq (f i) (hf i)]
  exact LinearMap.congr_fun (LinearMap.rTensor_comp M (smallAct V v) (s ∘ₗ r i)) _

end IsSmallFamily

end FurtherTheorems.PuncturedSurface

end
