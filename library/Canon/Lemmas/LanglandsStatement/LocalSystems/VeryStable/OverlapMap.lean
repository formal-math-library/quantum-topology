/-
Maps of families of torsors from inclusions on the overlap.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Smooth.HomMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Rigid.MapDescent

/-!
# Maps of families of torsors from maps on the overlap

Two families of torsors on a two-chart curve become equal over a larger ring of parameters. If the
functions of the first over the overlap are functions of the second one, then so are the functions
over the charts, and the first family maps to the second.

## Main result

* `ClassicalLanglands.BunG.TwoChartTorsor.Hom.exists_comp_maps_eq`.
-/

open TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor)

universe u

/-- A tensor that comes from both subspaces of the factors comes from their tensor product. -/
theorem TensorProduct.exists_map_eq_of_map_eq {k V K A₀ A : Type*} [Field k] [AddCommGroup V]
    [Module k V] [AddCommGroup K] [Module k K] [AddCommGroup A₀] [Module k A₀] [AddCommGroup A]
    [Module k A] {f : V →ₗ[k] K} {i : A₀ →ₗ[k] A} (hi : Function.Injective i) {x : K ⊗[k] A₀}
    {y : V ⊗[k] A} (h : i.lTensor K x = f.rTensor A y) : ∃ b, f.rTensor A₀ b = x := by
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  refine ⟨r.lTensor V y, ?_⟩
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply, ← h, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr,
    LinearMap.lTensor_id, LinearMap.id_apply]

/-- **A map of torsors descends along an injection** if it does so after a further map, when the
functions of the bases do. -/
theorem HopfAlgebra.AffineTorsor.Hom.exists_factor_of_comp {k H B B' D D' : Type u} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
    [CommRing D] [Algebra k D] [CommRing D'] [Algebra k D'] {φ : B →ₐ[k] B'} {χ : D →ₐ[k] D'}
    {r : B' →ₐ[k] D'} (hφ : Function.Injective φ) (hχ : Function.Injective χ)
    (hr : ∀ x y, r x = χ y → ∃ b, φ b = x) {U T : AffineTorsor k H B} {T' : AffineTorsor k H B'}
    {Q : AffineTorsor k H D} {Q' : AffineTorsor k H D'} (w : Hom φ T T') (u : Hom φ U T')
    (q : Hom χ Q Q') (p : Hom r T' Q')
    (hw : ∀ a, ∃ a', q.toAlgHom a' = p.toAlgHom (w.toAlgHom a))
    (hu : ∀ a, ∃ a', q.toAlgHom a' = p.toAlgHom (u.toAlgHom a)) :
    ∃ e : Hom (AlgHom.id k B) U T, ∀ a, w.toAlgHom (e.toAlgHom a) = u.toAlgHom a := by
  refine w.exists_factor_of_subring hφ (fun _ ↦ rfl) u
    (q.toAlgHom.toRingHom.range.comap p.toAlgHom.toRingHom) hw hu fun b ⟨a, ha⟩ ↦ ?_
  obtain ⟨y, hy⟩ := q.mem_range_of_eq_algebraMap hχ (ha.trans (p.map_algebraMap b))
  exact hr b y hy.symm

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {φ : R →ₐ[k] R'} {U T : TwoChartTorsor H C R}
  {T' : TwoChartTorsor H C R'}

/-- **A map of families from an inclusion on the overlap.** -/
theorem Hom.exists_comp_maps_eq (hφ : Function.Injective φ) (u : Hom φ U T') (w : Hom φ T T')
    (e : AffineTorsor.Hom (AlgHom.id k (R ⊗[k] C.A)) U.P T.P)
    (he : ∀ a, w.map (e.toAlgHom a) = u.map a) :
    ∃ h : Hom (AlgHom.id k R) U T, (w.comp h).maps = u.maps := by
  have h0 {B : Type u} [CommRing B] [Algebra k B] :
      Function.Injective (Algebra.TensorProduct.map φ (AlgHom.id k B)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := B) φ.toLinearMap hφ
  obtain ⟨e₀, h₀⟩ := w.hom₀.exists_factor_of_comp h0 h0 (fun x y h ↦
      TensorProduct.exists_map_eq_of_map_eq (f := φ.toLinearMap) C.injective₀ h)
    u.hom₀ w.homOverlap T'.ι₀ (fun a ↦ ⟨_, DFunLike.congr_fun w.comm₀ a⟩) fun a ↦
      ⟨e.toAlgHom (U.ι₀.toAlgHom a), (he _).trans (DFunLike.congr_fun u.comm₀ a)⟩
  obtain ⟨e₁, h₁⟩ := w.hom₁.exists_factor_of_comp h0 h0 (fun x y h ↦
      TensorProduct.exists_map_eq_of_map_eq (f := φ.toLinearMap) C.injective₁ h)
    u.hom₁ w.homOverlap T'.ι₁ (fun a ↦ ⟨_, DFunLike.congr_fun w.comm₁ a⟩) fun a ↦
      ⟨e.toAlgHom (U.ι₁.toAlgHom a), (he _).trans (DFunLike.congr_fun u.comm₁ a)⟩
  have hw := w.homOverlap.injective h0
  refine ⟨{
    map₀ := e₀.toAlgHom
    map₁ := e₁.toAlgHom
    map := e.toAlgHom
    map_algebraMap₀ := fun b ↦ by
      rw [Algebra.TensorProduct.map_id]
      exact e₀.map_algebraMap b
    map_algebraMap₁ := fun b ↦ by
      rw [Algebra.TensorProduct.map_id]
      exact e₁.map_algebraMap b
    map_algebraMap := fun b ↦ by
      rw [Algebra.TensorProduct.map_id]
      exact e.map_algebraMap b
    isEquivariant₀ := e₀.isEquivariant
    isEquivariant₁ := e₁.isEquivariant
    isEquivariant := e.isEquivariant
    comm₀ := AlgHom.ext fun a ↦ hw ?_
    comm₁ := AlgHom.ext fun a ↦ hw ?_ },
    Prod.ext (AlgHom.ext h₀) (Prod.ext (AlgHom.ext h₁) (AlgHom.ext he))⟩
  · exact (he _).trans ((DFunLike.congr_fun u.comm₀ a).trans
      ((congrArg T'.ι₀.toAlgHom (h₀ a)).symm.trans (DFunLike.congr_fun w.comm₀ _).symm))
  · exact (he _).trans ((DFunLike.congr_fun u.comm₁ a).trans
      ((congrArg T'.ι₁.toAlgHom (h₁ a)).symm.trans (DFunLike.congr_fun w.comm₁ _).symm))

end ClassicalLanglands.BunG.TwoChartTorsor
