import Canon.Lemmas.CoendAlgebra.Closed
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepAbelian
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.RepBraiding
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.Underlying

/-!
# The matrix units span the coend algebra of `Rep_q(G)`

The legs `Vᘁ ⊗ V ⟶ F` of the coend algebra are jointly surjective: their images span a subobject,
through which the universal property splits the identity of `F`.

## Main results

* `FurtherNotions.ModuliAlgebra.legSpan_eq_top`: the images of the legs span `F`.
* `FurtherNotions.ModuliAlgebra.linearMap_ext_legs`: linear maps out of `F` that agree on the legs are
  equal.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup BraidedCategory

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type u} [Fintype I] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}

variable [BraidedCategory (LocallyFiniteLusztigRep G k q)]
  (F : CoendAlgebra (LocallyFiniteLusztigRep G k q))

/-- The span of the matrix units in the coend algebra. -/
def legSpan : Submodule k F.X.obj.V :=
  ⨆ V : Σ V : LocallyFiniteLusztigRep G k q, HasRightDual V,
    LinearMap.range (lin (@CoendAlgebra.ι _ _ _ _ F V.1 V.2))

variable {F}

/-- The span of the matrix units is stable under the quantum group. -/
theorem legSpan_rho (a : RestrictedUq G.latticeDatum k q) {v : F.X.obj.V} (hv : v ∈ legSpan F) :
    F.X.obj.ρ a v ∈ legSpan F := by
  suffices h : legSpan F ≤ (legSpan F).comap (F.X.obj.ρ a) from h hv
  refine iSup_le fun V => ?_
  rintro _ ⟨t, rfl⟩
  exact Submodule.mem_iSup_of_mem V ⟨_, LinearMap.congr_fun
    ((@CoendAlgebra.ι _ _ _ _ F V.1 V.2).hom.2.1 a) t⟩

/-- The span of the matrix units contains the homogeneous components of its vectors. -/
theorem legSpan_proj (x : Λ) {v : F.X.obj.V} (hv : v ∈ legSpan F) :
    F.X.obj.proj x v ∈ legSpan F := by
  suffices h : legSpan F ≤ (legSpan F).comap (F.X.obj.proj x) from h hv
  refine iSup_le fun V => ?_
  rintro _ ⟨t, rfl⟩
  exact Submodule.mem_iSup_of_mem V ⟨_, LinearMap.congr_fun
    (LusztigRep.comp_proj _ (@CoendAlgebra.ι _ _ _ _ F V.1 V.2).hom.2.2 x) t⟩

/-- **The matrix units span the coend algebra.** -/
theorem legSpan_eq_top : legSpan F = ⊤ := by
  have hρ : ∀ a, ∀ v ∈ legSpan F, F.X.obj.ρ a v ∈ legSpan F := fun a _ => legSpan_rho a
  have hM : ∀ x, ∀ v ∈ legSpan F, F.X.obj.proj x v ∈ legSpan F := fun x _ => legSpan_proj x
  let N : LocallyFiniteLusztigRep G k q :=
    ⟨F.X.obj.restrict (legSpan F) hρ hM, isLocallyFiniteDim_of_injective
      (F.X.obj.restrictι (legSpan F) hρ hM) Subtype.val_injective F.X.property⟩
  let i : N ⟶ F.X := ObjectProperty.homMk (F.X.obj.restrictι (legSpan F) hρ hM)
  have hi : Function.Injective (lin i) := Subtype.val_injective
  have hmono : ∀ {Y : LocallyFiniteLusztigRep G k q} {a b : Y ⟶ N}, a ≫ i = b ≫ i → a = b :=
    fun {Y a b} h => lin_ext (LinearMap.ext fun v => hi (LinearMap.congr_fun (congrArg lin h) v))
  have hfac : ∀ (V : LocallyFiniteLusztigRep G k q) [HasRightDual V],
      ∃ j : (Vᘁ : LocallyFiniteLusztigRep G k q) ⊗ V ⟶ N, j ≫ i = F.ι V := fun V d => by
    obtain ⟨j, hj⟩ := exists_factor (F.ι V).hom i.hom hi (by
      rintro _ ⟨t, rfl⟩
      exact ⟨⟨_, Submodule.mem_iSup_of_mem ⟨V, d⟩ ⟨t, rfl⟩⟩, rfl⟩)
    exact ⟨ObjectProperty.homMk j, ObjectProperty.hom_ext _ hj⟩
  choose j hj using hfac
  obtain ⟨r, hr⟩ := F.exists_desc j fun V W _ _ f => hmono (by
    rw [Category.assoc, Category.assoc, hj, hj, F.dinatural])
  have h : r ≫ i = 𝟙 F.X := F.hom_ext fun V _ => by
    rw [← Category.assoc, hr, hj, Category.comp_id]
  refine eq_top_iff.2 fun v _ => ?_
  have hv : (lin r v).1 = v := LinearMap.congr_fun (congrArg lin h) v
  exact hv ▸ (lin r v).2

/-- Linear maps that agree on the matrix units of all objects are equal. -/
theorem linearMap_ext_legs {B : Type*} [AddCommGroup B] [Module k B] {f g : F.X.obj.V →ₗ[k] B}
    (h : ∀ (V : LocallyFiniteLusztigRep G k q) [HasRightDual V] (t),
      f (lin (F.ι V) t) = g (lin (F.ι V) t)) : f = g := by
  refine LinearMap.ext fun v => ?_
  have hv : legSpan F ≤ LinearMap.eqLocus f g := iSup_le fun V => by
    rintro _ ⟨t, rfl⟩
    exact @h V.1 V.2 t
  exact hv (legSpan_eq_top.ge Submodule.mem_top)

end FurtherNotions.ModuliAlgebra

end
