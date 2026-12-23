import Canon.Lemmas.CategoryTheory.Preadditive.DirectSumMaps
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Components
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Proofs.MapsPresheaf
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.Proofs.SectionMaps
import Canon.Lemmas.LinearAlgebra.DirectSumBasis

/-!
# The solutions of a sum of pushforwards along sections

Let a crystal on the Beilinson–Drinfeld Grassmannian `Gr_{T,X²}` of a torus be a sum of pushforwards
of a shift of the structure sheaf along sections, as many for a pair `(a, b)` as the dimension of
`A_a ⊗ B_b` says.  Its maps to the same shift of the structure sheaf of the Grassmannian form the
fusion product of `A` and `B`.

## Main results

* `LanglandsStatement.exists_linearEquiv_maps`: the maps and their restrictions.
* `LanglandsStatement.nonempty_mapsPresheaf_iso`: the presheaf of these maps.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology DerivedGeometry InfinityCat
  MonoidalCategory Opposite
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsSatake LanglandsSatake.Torus
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)
open SatakeTheory (CoversLocus StableHomotopy)
open SatakeTheory.CoarseFunctor (hoPull)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (isStableCategory_qcoh structureSheaf)

attribute [local instance] zariskiTopologyPoints

/-- A disjoint union of finite types is finite if almost all of them are empty. -/
theorem Finite.sigma_of_finite_nonempty {α : Type*} {β : α → Type*} [∀ a, Finite (β a)]
    (h : {a | Nonempty (β a)}.Finite) : Finite (Σ a, β a) :=
  have := h.to_subtype
  .of_surjective (fun x : Σ a : {a | Nonempty (β a)}, β a => (⟨x.1, x.2⟩ : Σ a, β a))
    fun ⟨a, b⟩ => ⟨⟨⟨a, ⟨b⟩⟩, b⟩, rfl⟩

namespace LanglandsStatement

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- The tensor products of stalks of two objects are finite-dimensional. -/
theorem finite_tensor_stalks (A B : TorusSatakeCat k M)
    (q : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M) :
    Module.Finite k ((TorusSatakeCat.stalks.obj A) q.1 ⊗ (TorusSatakeCat.stalks.obj B) q.2 :
      ModuleCat.{u} k) := by
  have key (V W : ModuleCat.{u} k) [Module.Finite k V] [Module.Finite k W] :
      Module.Finite k (V ⊗ W : ModuleCat.{u} k) :=
    inferInstanceAs (Module.Finite k (TensorProduct k V W))
  have := ((familyEquivalence k M).inverse.obj A).property.1 q.1
  have := ((familyEquivalence k M).inverse.obj B).property.1 q.2
  exact key (((familyEquivalence k M).inverse.obj A).obj q.1)
    (((familyEquivalence k M).inverse.obj B).obj q.2)

/-- The dimensions of the tensor products of stalks of two objects have a finite sum. -/
theorem finite_sigma_tensor_stalks (A B : TorusSatakeCat k M) :
    Finite (Σ q : TorusGrassmannianPoints k M × TorusGrassmannianPoints k M, Fin (Module.finrank k
      ((TorusSatakeCat.stalks.obj A) q.1 ⊗ (TorusSatakeCat.stalks.obj B) q.2 :
        ModuleCat.{u} k))) := by
  refine Finite.sigma_of_finite_nonempty (((familyEquivalence k M).inverse.obj A).property.2.1.prod
    ((familyEquivalence k M).inverse.obj B).property.2.1 |>.subset fun q ⟨i⟩ => ?_)
  have h : Module.finrank k (TensorProduct k ((TorusSatakeCat.stalks.obj A) q.1)
    ((TorusSatakeCat.stalks.obj B) q.2)) ≠ 0 := i.pos.ne'
  rw [Module.finrank_tensorProduct] at h
  have hA : Nontrivial ((TorusSatakeCat.stalks.obj A) q.1) :=
    Module.nontrivial_of_finrank_pos (R := k) (Nat.pos_of_ne_zero (left_ne_zero_of_mul h))
  have hB : Nontrivial ((TorusSatakeCat.stalks.obj B) q.2) :=
    Module.nontrivial_of_finrank_pos (R := k) (Nat.pos_of_ne_zero (right_ne_zero_of_mul h))
  exact ⟨hA, hB⟩

variable [IsAlgClosed k] [CharZero k] [Module.Free ℤ M] [Module.Finite ℤ M]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [ConnectedSpace X.left] {A B : TorusSatakeCat k M} {ι : Type*} [Fintype ι]
  {p : ι → TorusGrassmannianPoints k M × TorusGrassmannianPoints k M}
  (hp : ∀ q, Nat.card {i // p i = q} = Module.finrank k
    ((TorusSatakeCat.stalks.obj A) q.1 ⊗ (TorusSatakeCat.stalks.obj B) q.2 : ModuleCat.{u} k))
  {N : ι → StableHomotopy (isStableCategory_qcoh (pairPrestack M X).deRham)} {b : Bicone N}
  (hb : b.IsBilimit) {n : ℤ} {J : StableHomotopy (isStableCategory_qcoh (pairPrestack M X).deRham)}
  (hJ : IsShift _ n (structureSheaf _) J.as.as)
  (hN : ∀ i, ∃ s S O, IsFusionSection (X := X) (p i).1 (p i).2 s ∧
    CutOut (pairPrestack M X) S O ∧ CoversLocus (pairSection s) S ∧
      (N i).as.as ∈ zeroCrystals (pairPrestack M X) O ∧
        IsShift _ n (structureSheaf _) ((hoPull (deRhamMap (pairSection s))).obj (N i)).as.as)

include hp hb hJ hN

/-- **The maps from a sum of pushforwards along sections** to the structure sheaf: over each open
part they are the restrictions of those on the whole, which are given by the vectors of
`H^*(A) ⊗ H^*(B)`, and the map of a vector vanishes there just when the vector has no component at
the strata whose closure meets the part. -/
theorem exists_linearEquiv_maps :
    ∃ e : pairCohomology A B ≃ₗ[k] (b.pt ⟶ J), ∀ V : Opens (PairPoint M X),
      Function.Surjective ((hoPull (deRhamMap (openPartι (V : Set (PairPoint M X))))).map :
        (b.pt ⟶ J) → _) ∧
      ∀ v, (hoPull (deRhamMap (openPartι (V : Set (PairPoint M X))))).map (e v) = 0 ↔
        ∀ q, ((V : Set (PairPoint M X)) ∩ closure (pairStratum q.1 q.2)).Nonempty → v q = 0 := by
  choose s S O hs hcut hΦ hN hN' using hN
  have := finite_tensor_stalks A B
  obtain ⟨β, hβ⟩ := DFinsupp.exists_basis_of_card (k := k) p hp
  obtain ⟨E, hE⟩ := b.exists_linearEquiv_hom hb fun i =>
    (nonempty_linearEquiv_hom_pairSection (hcut i) (hΦ i) (hN i) hJ (hN' i)).some
  refine ⟨β.equivFun ≪≫ₗ E.symm, fun V => ?_⟩
  let T : Set ι :=
    {i | ((V : Set (PairPoint M X)) ∩ closure (pairStratum (p i).1 (p i).2)).Nonempty}
  have hT (i) (hi : i ∈ T) := bijective_restriction_pairSection (hcut i) (hΦ i) (hN i) hJ (hN' i)
    (hs i) hi
  have hT' (i) (hi : i ∉ T) := isZero_restriction_pairSection (hcut i) (hΦ i) (hN i) (hs i) hi
  refine ⟨b.surjective_map hb _ hT' fun i hi => (hT i hi).2, fun v => ?_⟩
  have hv (i) : b.ι i ≫ (β.equivFun ≪≫ₗ E.symm) v = 0 ↔ β.repr v i = 0 := by
    rw [← hE, LinearEquiv.trans_apply, E.apply_symm_apply, Module.Basis.equivFun_apply]
  exact (b.map_eq_zero_iff hb _ hT' (fun i hi => (hT i hi).1) _).trans
    ⟨fun h q hq => (hβ v q).2 fun i hi => (hv i).1 (h i (by rwa [Set.mem_ofPred, hi])),
      fun h i hi => (hv i).2 ((hβ v _).1 (h _ hi) i rfl)⟩

/-- **The solutions of a sum of pushforwards along sections** are the fusion product. -/
theorem nonempty_mapsPresheaf_iso :
    Nonempty (mapsPresheaf b.pt J ≅ (fusionProduct X A B).obj) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_maps hp hb hJ hN
  let R : (b.pt ⟶ J) →ₗ[k] (mapsPresheaf b.pt J).obj (op ⊤) :=
    (hoPull (deRhamMap (openPartι ((⊤ : Opens (PairPoint M X)) :
      Set (PairPoint M X))))).mapLinearMap k
  have key (V : Opens (PairPoint M X)) (v : pairCohomology A B) :
      ((mapsPresheaf b.pt J).map (homOfLE (le_top : V ≤ ⊤)).op).hom ((R ∘ₗ e.toLinearMap) v) =
        (hoPull (deRhamMap (openPartι (V : Set (PairPoint M X))))).map (e v) :=
    mapsPresheaf_map_top V (e v)
  refine nonempty_iso_fusionProduct (R ∘ₗ e.toLinearMap) (fun V s => ?_) fun V v => ?_
  · obtain ⟨f, rfl⟩ := (he V).1 s
    refine ⟨e.symm f, (key V _).trans ?_⟩
    rw [e.apply_symm_apply]
  · rw [key]
    exact (he V).2 v

end LanglandsStatement

end
