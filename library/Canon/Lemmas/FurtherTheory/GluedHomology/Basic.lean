import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FactorizationHomology.Finitary
import Canon.Lemmas.InfinityCat.OperadicNerveSingle

/-!
# The symmetric monoidal ∞-category of a class of manifolds

A class `P` of topological manifolds of one dimension that contains the disks and is closed under
homeomorphism and finite disjoint union has a symmetric monoidal ∞-category of its members and
their embeddings, with disjoint union.  It is presented by the operadic nerve of the topological
category of members.

## Main definitions and results

* `FurtherTheory.GluedHomology.ManifoldClass n`: the classes of manifolds of dimension `n`.
* `FurtherTheory.GluedHomology.Mfld P`: the members of a class, with their embeddings.
* `FurtherTheory.GluedHomology.Mfld.forget P`: the functor of underlying sets.
* `FurtherTheory.GluedHomology.Mfld.continuous_comp`: composition is continuous.
* `FurtherTheory.GluedHomology.Mfld.IsDiskUnion`: being homeomorphic to `Fin m × ℝ^n` for some `m`.
* `FurtherTheory.GluedHomology.MfldOp P`: the operadic nerve, with its map
  `FurtherTheory.GluedHomology.MfldOp.proj P` to the nerve of pointed finite sets.
* `FurtherTheory.GluedHomology.MfldOp.pt M`, `FurtherTheory.GluedHomology.mfldVertex M`,
  `FurtherTheory.GluedHomology.MfldOp.ofNerve P`: the manifolds of the class and the chains of
  embeddings, through families with one member.
* `FurtherTheory.GluedHomology.DiskOp P`: its full part on the families of disjoint unions of
  disks.
-/

universe u

open CategoryTheory TopologicalSpace Topology Simplicial

noncomputable section

namespace FurtherTheory.GluedHomology

/-- A class of topological manifolds of dimension `n`, in the universe `u`, that contains `ℝ^n`
and is closed under homeomorphism and finite disjoint union. -/
structure ManifoldClass (n : ℕ) where
  /-- Being a member of the class. -/
  Mem : ∀ (M : Type u) [TopologicalSpace M], Prop
  t2Space : ∀ {M : Type u} [TopologicalSpace M], Mem M → T2Space M
  exists_chart : ∀ {M : Type u} [TopologicalSpace M], Mem M → ∀ x : M,
    ∃ g : EuclideanSpace ℝ (Fin n) → M, IsOpenEmbedding g ∧ x ∈ Set.range g
  of_homeomorph : ∀ {M N : Type u} [TopologicalSpace M] [TopologicalSpace N], Mem M → M ≃ₜ N →
    Mem N
  of_disjoint_cover : ∀ {M : Type u} [TopologicalSpace M] {k : ℕ} (W : Fin k → Set M),
    (∀ i, IsOpen (W i)) → Pairwise (Function.onFun Disjoint W) → ⋃ i, W i = Set.univ →
    (∀ i, Mem (W i)) → Mem M
  disk : Mem (ULift.{u} (EuclideanSpace ℝ (Fin n)))

namespace ManifoldClass

variable {n : ℕ} (P : ManifoldClass.{u} n) {M N : Type u} [TopologicalSpace M]
  [TopologicalSpace N]

/-- The members of a class of manifolds are locally compact. -/
theorem locallyCompactSpace (h : P.Mem M) : LocallyCompactSpace M := by
  refine LocallyCompactSum.of_forall_exists_isOpen fun x => ?_
  obtain ⟨g, hg, hx⟩ := P.exists_chart h x
  exact ⟨_, hg.isOpen_range, hx,
    hg.isEmbedding.toHomeomorph.symm.isClosedEmbedding.locallyCompactSpace⟩

/-- The empty space belongs to every class of manifolds. -/
theorem of_isEmpty [IsEmpty M] : P.Mem M :=
  P.of_disjoint_cover (k := 0) Fin.elim0 (fun i => i.elim0) (fun i => i.elim0)
    (Subsingleton.elim _ _) fun i => i.elim0

/-- The disjoint union of two members of a class of manifolds is a member. -/
theorem sum (hM : P.Mem M) (hN : P.Mem N) : P.Mem (M ⊕ N) := by
  refine P.of_disjoint_cover ![Set.range Sum.inl, Set.range Sum.inr]
    (Fin.forall_fin_two.2 ⟨isOpen_range_inl, isOpen_range_inr⟩) ?_ ?_
    (Fin.forall_fin_two.2 ⟨P.of_homeomorph hM IsEmbedding.inl.toHomeomorph,
      P.of_homeomorph hN IsEmbedding.inr.toHomeomorph⟩)
  · have h := Set.isCompl_range_inl_range_inr.disjoint (α := Set (M ⊕ N))
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [(hij rfl).elim, h, h.symm, (hij rfl).elim]
  · refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 (Fin.exists_fin_two.2 ?_)
    rcases x with x | x
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]

/-- A finite disjoint union of copies of `ℝ^n` belongs to every class of manifolds of dimension
`n`. -/
theorem of_homeomorph_fin_prod {m : ℕ} (e : M ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) :
    P.Mem M := by
  refine P.of_disjoint_cover (fun i => e ⁻¹' (Prod.fst ⁻¹' {i}))
    (fun i => ((isOpen_discrete {i}).preimage continuous_fst).preimage e.continuous)
    (fun i j hij => Set.disjoint_left.2 fun x hi hj => hij (hi.symm.trans hj))
    (Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ⟨(e x).1, rfl⟩) fun i => ?_
  have h : IsEmbedding fun x : ULift.{u} (EuclideanSpace ℝ (Fin n)) => e.symm (i, x.down) :=
    e.symm.isEmbedding.comp ((isEmbedding_prodMkRight i).comp Homeomorph.ulift.isEmbedding)
  refine P.of_homeomorph P.disk (h.toHomeomorph.trans (Homeomorph.setCongr (Set.ext fun x => ?_)))
  refine ⟨?_, fun hx => ⟨⟨(e x).2⟩, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    simp
  · have hx : (e x).1 = i := hx
    rw [← hx]
    exact e.symm_apply_apply x

/-- A member of a class of manifolds of dimension `n` has a chart in `ℝ^n` around each of its
points. -/
theorem exists_openPartialHomeomorph (h : P.Mem M) (p : M) :
    ∃ φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)), p ∈ φ.source := by
  obtain ⟨g, hg, hp⟩ := P.exists_chart h p
  exact ⟨hg.toOpenPartialHomeomorph.symm, by simpa using hp⟩

/-- A continuous injection between members of a class of manifolds is an open embedding: it is
open by invariance of domain. -/
theorem isOpenEmbedding_of_injective (hM : P.Mem M) (hN : P.Mem N) {f : M → N}
    (hf : Continuous f) (hinj : Function.Injective f) : IsOpenEmbedding f :=
  .of_continuous_injective_isOpenMap hf hinj
    (Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id Function.injective_id
      (P.exists_openPartialHomeomorph hM) (P.exists_openPartialHomeomorph hN) hf hinj)

end ManifoldClass

/-- The type of members of a class of manifolds. -/
def Mfld {n : ℕ} (P : ManifoldClass.{u} n) : Type (u + 1) :=
  {M : TopCat.{u} // P.Mem M}

namespace Mfld

variable {n : ℕ} {P : ManifoldClass.{u} n}

instance instCoeSort : CoeSort (Mfld P) (Type u) :=
  ⟨fun M => M.1⟩

/-- The set of embeddings of a member of the class in another. -/
protected def Hom (M N : Mfld P) : Type u :=
  {f : C(M, N) // IsEmbedding f}

/-- The category of members of a class of manifolds and topological embeddings. -/
instance instCategory : Category.{u} (Mfld P) where
  Hom := Mfld.Hom
  id M := ⟨ContinuousMap.id M, IsEmbedding.id⟩
  comp f g := ⟨g.1.comp f.1, g.2.comp f.2⟩

/-- The compact-open topology on the embeddings of one manifold in another. -/
instance instTopologicalSpaceHom (M N : Mfld P) : TopologicalSpace (M ⟶ N) :=
  TopologicalSpace.induced Subtype.val ContinuousMap.compactOpen

/-- Two embeddings with the same values are equal. -/
@[ext]
theorem Hom.ext {M N : Mfld P} {f g : M ⟶ N} (h : ∀ x, f.1 x = g.1 x) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

/-- A composite of embeddings is computed pointwise. -/
@[simp]
theorem comp_apply {M N L : Mfld P} (f : M ⟶ N) (g : N ⟶ L) (x : M) :
    (f ≫ g).1 x = g.1 (f.1 x) :=
  rfl

/-- The continuous map underlying an embedding depends continuously on the embedding. -/
theorem continuous_val (M N : Mfld P) : Continuous fun f : M ⟶ N => f.1 :=
  continuous_induced_dom

/-- A family of embeddings is continuous exactly when its maps form a continuous family for the
compact-open topology. -/
theorem continuous_iff {T : Type*} [TopologicalSpace T] {M N : Mfld P} {F : T → (M ⟶ N)} :
    Continuous F ↔ Continuous fun t => (F t).1 :=
  continuous_induced_rng

/-- A member of a class of manifolds is locally compact. -/
instance locallyCompactSpace (M : Mfld P) : LocallyCompactSpace M :=
  P.locallyCompactSpace M.2

/-- A member of a class of manifolds is Hausdorff. -/
instance t2Space (M : Mfld P) : T2Space M :=
  P.t2Space M.2

/-- Composition of embeddings is continuous. -/
theorem continuous_comp (M N L : Mfld P) :
    Continuous fun p : (M ⟶ N) × (N ⟶ L) => p.1 ≫ p.2 :=
  continuous_iff.2 (ContinuousMap.continuous_comp'.comp
    (((continuous_val M N).comp continuous_fst).prodMk ((continuous_val N L).comp continuous_snd)))

variable (P) in
/-- The functor that sends a manifold of the class to its set of points. -/
def forget : Mfld P ⥤ Type u where
  obj M := M
  map f := TypeCat.ofHom f.1

/-- The underlying map of an embedding is injective. -/
theorem injective_forget_map {M N : Mfld P} (f : M ⟶ N) :
    Function.Injective ((forget P).map f) :=
  f.2.injective

/-- An embedding of manifolds of the class is an open embedding. -/
theorem Hom.isOpenEmbedding {M N : Mfld P} (f : M ⟶ N) : IsOpenEmbedding f.1 :=
  P.isOpenEmbedding_of_injective M.2 N.2 f.1.continuous f.2.injective

/-- A continuous injection between manifolds of the class, as an embedding. -/
def homOfInjective {M N : Mfld P} (f : C(M, N)) (hf : Function.Injective f) : M ⟶ N :=
  ⟨f, (P.isOpenEmbedding_of_injective M.2 N.2 f.continuous hf).isEmbedding⟩

/-- An embedding with image in that of another factors through it. -/
theorem exists_comp_eq_of_range_subset {D N M : Mfld P} (g : N ⟶ M) (f : D ⟶ M)
    (h : Set.range f.1 ⊆ Set.range g.1) : ∃ j : D ⟶ N, j ≫ g = f := by
  choose j hj using fun x => h ⟨x, rfl⟩
  have hc : Continuous j := (g.2.isInducing.continuous_iff).2
    (f.1.continuous.congr fun x => (hj x).symm)
  refine ⟨homOfInjective ⟨j, hc⟩ fun x y e => f.2.injective ?_, Hom.ext hj⟩
  rw [← hj x, ← hj y]
  exact congrArg g.1 e

/-- A manifold is a disjoint union of disks when it is homeomorphic to `Fin m × ℝ^n` for some
`m`. -/
def IsDiskUnion (M : Mfld P) : Prop :=
  ∃ m : ℕ, Nonempty ((M : Type u) ≃ₜ Fin m × EuclideanSpace ℝ (Fin n))

end Mfld

variable {n : ℕ} (P : ManifoldClass.{u} n)

/-- The symmetric monoidal ∞-category of a class of manifolds: the operadic nerve of the
topological category of its members and their embeddings. -/
abbrev MfldOp : SSet.{u + 1} :=
  InfinityCat.OperadicNerve (Mfld.forget P) Mfld.continuous_comp

/-- The structure map of the symmetric monoidal ∞-category of a class of manifolds. -/
abbrev MfldOp.proj : MfldOp P ⟶ InfinityCat.NFin.{u + 1} :=
  InfinityCat.OperadicNerve.proj (Mfld.forget P) Mfld.continuous_comp

variable {P} in
/-- The vertex of `MfldOp P` given by the family with the one member `M`. -/
abbrev MfldOp.pt (M : Mfld P) : (MfldOp P) _⦋0⦌ :=
  InfinityCat.OperadicNerve.pt (Mfld.forget P) Mfld.continuous_comp M

/-- The map from the nerve of the ordinary category of manifolds of the class, through families
with one member. -/
def MfldOp.ofNerve : nerve (Mfld P) ⟶ MfldOp P :=
  nerveMap (InfinityCat.OperadicNerve.Fam.single fun _ _ => Mfld.injective_forget_map) ≫
    CoherentNerve.ofNerve _

/-- Chains of embeddings lie over the pointed set `⟨1⟩`. -/
theorem MfldOp.ofNerve_comp_proj :
    MfldOp.ofNerve P ≫ MfldOp.proj P = SSet.const (InfinityCat.NFin.pt 1) :=
  InfinityCat.OperadicNerve.nerveMap_single_comp_ofNerve_comp_proj _

variable {P} in
/-- The object of the underlying ∞-category of `MfldOp P` given by a manifold of the class. -/
def mfldVertex (M : Mfld P) : (InfinityCat.underlying (MfldOp.proj P) : SSet.{u + 1}) _⦋0⦌ :=
  (InfinityCat.OperadicNerve.ofNerveUnderlying fun _ _ => Mfld.injective_forget_map).app _
    (nerveEquiv.symm M)

/-- A vertex of `MfldOp P` all of whose members are disjoint unions of disks. -/
def IsDiskVertex (v : (MfldOp P) _⦋0⦌) : Prop :=
  ∀ i, ((InfinityCat.OperadicNerve.family v).2 i).IsDiskUnion

/-- The full simplicial subset of `MfldOp P` on the finite families of manifolds each of whose
members is homeomorphic to a disjoint union of finitely many copies of `ℝ^n`. -/
def DiskOp : (MfldOp P).Subcomplex :=
  InfinityCat.fullSubcomplex (MfldOp P) {v | IsDiskVertex P v}

end FurtherTheory.GluedHomology
