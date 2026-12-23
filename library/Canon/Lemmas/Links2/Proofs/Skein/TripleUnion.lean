/-
Unions of skeins in three disjoint pieces of a three-manifold, in the two parts of the library.
-/
import Canon.Lemmas.Links2.Proofs.Skein.UnionMap
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.TripleUnion
import Canon.Published2.SkeinUnion.Family
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# Unions of three skeins

Three embeddings of an oriented three-manifold in another one with disjoint images give a trilinear
map of skein modules.  In the proofs it is composed of two unions of two skeins; officially it is
the case of three pieces of the union of finitely many skeins.  The isomorphism of the skein modules
carries one to the other.

## Main results

* `Published2.Links.SkeinUnion.unionPairing_unionPairing`: the official union of three skeins, two
  after two.
* `Published2.Links.SkeinUnion.moduleEquiv_tripleUnion`: the unions of three skeins agree.
-/

open Set Function Skein
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinUnion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N} {R : Type*} [CommRing R] {A : Rˣ}
  {f : Fin 3 → M → N}

open Published2.SkeinUnion in
/-- The official union of three skeins is the union of the union of the first two in an open piece
with the third. -/
theorem unionPairing_unionPairing (hf : ∀ i, ContMDiff I J ∞ (f i)) (hinj : ∀ i, Injective (f i))
    (ho : ∀ i, o.Preserves o' (f i))
    (hd : ∀ i k, i ≠ k → ∀ x y, f i x = f k y → x ∈ I.boundary M) {U : TopologicalSpace.Opens N}
    {ρ : Manifold.Orientation J U} {g₀ g₁ : M → U} (h₀ : ∀ x, (g₀ x : N) = f 0 x)
    (h₁ : ∀ x, (g₁ x : N) = f 1 x) (hg₀ : ContMDiff I J ∞ g₀) (hi₀ : Injective g₀)
    (ho₀ : o.Preserves ρ g₀) (hg₁ : ContMDiff I J ∞ g₁) (hi₁ : Injective g₁)
    (ho₁ : o.Preserves ρ g₁) (hd₀₁ : ∀ x y, g₀ x = g₁ y → x ∈ I.boundary M ∧ y ∈ I.boundary M)
    (hv : ContMDiff J J ∞ (Subtype.val : U → N)) (hoU : ρ.Preserves o' Subtype.val)
    (hdU : ∀ (u : U) y, (u : N) = f 2 y → u ∈ J.boundary U ∧ y ∈ I.boundary M)
    (x : Fin 3 → SkeinModule o R A) :
    Published2.SkeinUnion.unionPairing R A hv Subtype.val_injective hoU (hf 2) (hinj 2) (ho 2) hdU
        (Published2.SkeinUnion.unionPairing R A hg₀ hi₀ ho₀ hg₁ hi₁ ho₁ hd₀₁ (x 0) (x 1)) (x 2) =
      Published2.SkeinUnion.unionFamily R A hf hinj ho hd x := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  let F : MultilinearMap R (fun _ : Fin 3 => SkeinModule o R A) (SkeinModule o' R A) :=
    { toFun := fun x => Published2.SkeinUnion.unionPairing R A hv Subtype.val_injective hoU (hf 2)
        (hinj 2) (ho 2) hdU (Published2.SkeinUnion.unionPairing R A hg₀ hi₀ ho₀ hg₁ hi₁ ho₁ hd₀₁
          (x 0) (x 1)) (x 2)
      map_update_add' := fun x i a b => by
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        all_goals simp only [update_self, update_of_ne h01, update_of_ne h01.symm, update_of_ne h02,
          update_of_ne h02.symm, update_of_ne h12, update_of_ne h12.symm, map_add,
          LinearMap.add_apply]
      map_update_smul' := fun x i a b => by
        obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        all_goals simp only [update_self, update_of_ne h01, update_of_ne h01.symm, update_of_ne h02,
          update_of_ne h02.symm, update_of_ne h12, update_of_ne h12.symm, map_smul,
          LinearMap.smul_apply] }
  refine DFunLike.congr_fun (f := F) (MultilinearMap.ext_of_span_eq_top
    (g := fun _ => SkeinModule.mk o R A) (fun _ => SkeinModule.span_range_mk o R A) fun L => ?_) x
  let u (L : Fin 3 → FramedLink I M) : FramedLink J N :=
    ⟨⋃ i, f i '' (L i : Set M), exists_bands_iUnion hf hinj ho hd L⟩
  have hF := liftFamily_mk (o := fun _ => o) (A := A) (fun L => SkeinModule.mk o' R A (u L))
    (isSkeinFunction_iUnion hf hinj ho hd (u := u) fun _ => rfl) L
  refine Eq.trans ?_ hF.symm
  change Published2.SkeinUnion.unionPairing R A hv Subtype.val_injective hoU (hf 2) (hinj 2) (ho 2)
    hdU (Published2.SkeinUnion.unionPairing R A hg₀ hi₀ ho₀ hg₁ hi₁ ho₁ hd₀₁ (SkeinModule.mk o R A
      (L 0)) (SkeinModule.mk o R A (L 1))) (SkeinModule.mk o R A (L 2)) = _
  rw [Published2.SkeinUnion.unionPairing, Published2.SkeinUnion.unionPairing, lift₂_mk_mk,
    lift₂_mk_mk]
  refine congrArg (SkeinModule.mk o' R A) (FramedLink.ext ?_)
  have e₀ : Subtype.val '' (g₀ '' (L 0 : Set M)) = f 0 '' (L 0 : Set M) := by
    rw [← image_comp]
    exact image_congr fun y _ => h₀ y
  have e₁ : Subtype.val '' (g₁ '' (L 1 : Set M)) = f 1 '' (L 1 : Set M) := by
    rw [← image_comp]
    exact image_congr fun y _ => h₁ y
  change Subtype.val '' (g₀ '' (L 0 : Set M) ∪ g₁ '' (L 1 : Set M)) ∪ f 2 '' (L 2 : Set M) =
    ⋃ i, f i '' (L i : Set M)
  rw [image_union, e₀, e₁]
  have hsub (i : Fin 3) := subset_iUnion (fun i => f i '' (L i : Set M)) i
  refine subset_antisymm (union_subset (union_subset (hsub 0) (hsub 1)) (hsub 2))
    (iUnion_subset fun i => ?_)
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  exacts [fun y hy => .inl (.inl hy), fun y hy => .inl (.inr hy), fun y hy => .inr hy]

variable [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M] [FiniteDimensional ℝ E']
  [SecondCountableTopology N]

/-- The union of two skeins in an open piece, followed by the union with a third skein, is in the
proofs also the official union of the three. -/
theorem moduleEquiv_union₂_union₂ (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 3)
    (hf : ∀ i, ContMDiff I J ∞ (f i)) (hinj : ∀ i, Injective (f i))
    (ho : ∀ i, o.Preserves o' (f i))
    (hd : ∀ i k, i ≠ k → ∀ x y, f i x = f k y → x ∈ I.boundary M) {U : TopologicalSpace.Opens N}
    {σ : Canon.ManifoldOrientation J U} {g₀ g₁ : M → U} (h₀ : ∀ x, (g₀ x : N) = f 0 x)
    (h₁ : ∀ x, (g₁ x : N) = f 1 x) (hg₀ : ContMDiff I J ∞ g₀) (hi₀ : Injective g₀)
    (ho₀ : Canon.IsOrientationPreserving o.toOther σ g₀) (hg₁ : ContMDiff I J ∞ g₁)
    (hi₁ : Injective g₁) (ho₁ : Canon.IsOrientationPreserving o.toOther σ g₁)
    (hd₀₁ : Disjoint (range g₀) (range g₁)) (hv : ContMDiff J J ∞ (Subtype.val : U → N))
    (hoU : Canon.IsOrientationPreserving σ o'.toOther (Subtype.val : U → N))
    (ho₂ : Canon.IsOrientationPreserving o.toOther o'.toOther (f 2))
    (hdU : Disjoint (range (Subtype.val : U → N)) (range (f 2)))
    (x y z : Canon.SkeinModule o.toOther R A) :
    SkeinModule.moduleEquiv o' hE' R A (Canon.SkeinModule.union₂ R A hv Subtype.val_injective hoU
        (hf 2) (hinj 2) ho₂ hdU (Canon.SkeinModule.union₂ R A hg₀ hi₀ ho₀ hg₁ hi₁ ho₁ hd₀₁ x y) z) =
      Published2.SkeinUnion.unionFamily R A hf hinj ho hd ![SkeinModule.moduleEquiv o hE R A x,
        SkeinModule.moduleEquiv o hE R A y, SkeinModule.moduleEquiv o hE R A z] := by
  obtain ⟨ρ, rfl⟩ : ∃ ρ : Manifold.Orientation J U, ρ.toOther = σ :=
    ⟨_, Manifold.Orientation.toOther_ofOther σ⟩
  refine (moduleEquiv_union₂ hE' hE hE' hv Subtype.val_injective hoU (hf 2) (hinj 2) ho₂ hdU _
    z).trans ?_
  rw [moduleEquiv_union₂ hE hE hE' hg₀ hi₀ ho₀ hg₁ hi₁ ho₁ hd₀₁ x y]
  exact unionPairing_unionPairing (R := R) (A := A) hf hinj ho hd h₀ h₁ hg₀ hi₀ _ hg₁ hi₁ _ _ hv _ _
    ![_, _, _]

/-- **The unions of three skeins agree**: for three orientation-preserving embeddings of a
three-manifold without boundary in another one, with disjoint images, the isomorphism of the skein
modules carries the trilinear map of the proofs to the official union of the family. -/
theorem moduleEquiv_tripleUnion [I.Boundaryless] [J.Boundaryless] [Nonempty M]
    (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 3)
    (h : Canon.Skein.IsDisjointTriple o.toOther o'.toOther f)
    (x y z : Canon.SkeinModule o.toOther R A) :
    SkeinModule.moduleEquiv o' hE' R A (h.tripleUnion R A x y z) =
      Published2.SkeinUnion.unionFamily R A h.smooth h.injective
        (fun i => (o.preserves_toOther_iff o' _).1 (h.oriented i))
        (fun _ _ hik x y e => absurd ⟨y, e.symm⟩ (disjoint_left.1 (h.disjoint hik) ⟨x, rfl⟩))
        ![SkeinModule.moduleEquiv o hE R A x, SkeinModule.moduleEquiv o hE R A y,
          SkeinModule.moduleEquiv o hE R A z] :=
  moduleEquiv_union₂_union₂ hE hE' h.smooth h.injective _ _ (fun _ => rfl) (fun _ => rfl)
    h.contMDiff_first h.first_injective
    (.codRestrict (h.smooth 0) (h.oriented 0) h.pairRange fun x => .inl ⟨x, rfl⟩)
    h.contMDiff_second h.second_injective
    (.codRestrict (h.smooth 1) (h.oriented 1) h.pairRange fun x => .inr ⟨x, rfl⟩)
    h.disjoint_range_first_second contMDiff_subtype_val
    (o'.toOther.isOrientationPreserving_restrict h.pairRange) (h.oriented 2) h.disjoint_range_val
    x y z

end Published2.Links.SkeinUnion
