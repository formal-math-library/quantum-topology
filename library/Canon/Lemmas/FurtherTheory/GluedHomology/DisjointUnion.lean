import Canon.Lemmas.FactorizationHomology.SumTopology
import Canon.Lemmas.FurtherTheory.GluedHomology.Basic
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# Disjoint unions in a class of manifolds

The category of manifolds of a class has an empty object and binary disjoint unions, and the
disjoint unions of disks are closed under these.  So the families of manifolds and the families of
disjoint unions of disks form symmetric monoidal ∞-categories.

## Main results

* `FurtherTheory.GluedHomology.Mfld.exists_hom_of_cover`: embeddings with pairwise disjoint images,
  given on the members of a disjoint cover, form an embedding.
* `FurtherTheory.GluedHomology.Mfld.exists_empty`, `FurtherTheory.GluedHomology.Mfld.exists_sum`,
  `FurtherTheory.GluedHomology.Mfld.exists_sum_of_isDiskUnion`.
* `FurtherTheory.GluedHomology.isSymmetricMonoidal_proj`,
  `FurtherTheory.GluedHomology.isSymmetricMonoidal_diskOp`.
* `FurtherTheory.GluedHomology.exists_eq_mfldVertex`: the objects over the pointed set `⟨1⟩` are
  the manifolds.
-/

universe u

open CategoryTheory Set Topology FactorizationHomology InfinityCat Simplicial

noncomputable section

namespace FurtherTheory.GluedHomology

namespace Mfld

variable {n : ℕ} {P : ManifoldClass.{u} n}

/-- The disjoint union of two manifolds of the class. -/
def sum (A B : Mfld P) : Mfld P :=
  ⟨TopCat.of ((A : Type u) ⊕ (B : Type u)), P.sum A.2 B.2⟩

/-- The inclusion of the left summand. -/
def sumInl (A B : Mfld P) : A ⟶ A.sum B :=
  homOfInjective (M := A) (N := A.sum B) ⟨Sum.inl, continuous_inl⟩ Sum.inl_injective

/-- The inclusion of the right summand. -/
def sumInr (A B : Mfld P) : B ⟶ A.sum B :=
  homOfInjective (M := B) (N := A.sum B) ⟨Sum.inr, continuous_inr⟩ Sum.inr_injective

/-- An empty manifold has exactly one embedding in every manifold. -/
theorem nonempty_unique_hom_of_isEmpty (M Z : Mfld P) [IsEmpty M] :
    Nonempty (Unique (M ⟶ Z)) :=
  ⟨{ default := ⟨⟨fun x => isEmptyElim x, continuous_of_discreteTopology⟩,
      IsEmbedding.of_subsingleton _⟩
     uniq := fun _ => Hom.ext fun x => isEmptyElim x }⟩

/-- Let embeddings with pairwise disjoint images cover a manifold of the class.  Embeddings of their
sources in another manifold, with pairwise disjoint images, form an embedding. -/
theorem exists_hom_of_cover {ι : Type*} {M : ι → Mfld P} {S : Mfld P} (k : ∀ i, M i ⟶ S)
    (hd : Pairwise fun i j => Disjoint (range (k i).1) (range (k j).1))
    (hc : ⋃ i, range (k i).1 = univ) {Z : Mfld P} (f : ∀ i, M i ⟶ Z)
    (hf : Pairwise fun i j => Disjoint (range (f i).1) (range (f j).1)) :
    ∃ h : S ⟶ Z, ∀ i, k i ≫ h = f i := by
  let e : (Σ i, (M i : Type u)) ≃ₜ (S : Type u) :=
    (Equiv.ofBijective (fun p : Σ i, (M i : Type u) => (k p.1).1 p.2) ⟨by
        rintro ⟨i, x⟩ ⟨j, y⟩ h
        obtain rfl : i = j := by
          by_contra hij
          exact disjoint_left.1 (hd hij) ⟨x, rfl⟩ ⟨y, h.symm⟩
        exact congrArg (Sigma.mk i) ((k i).2.injective h),
      fun x => let ⟨i, y, h⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ x : x ∈ ⋃ i, range (k i).1)
        ⟨⟨i, y⟩, h⟩⟩).toHomeomorphOfContinuousOpen
      (continuous_sigma fun i => (k i).1.continuous)
      (isOpenMap_sigma.2 fun i => (Hom.isOpenEmbedding (k i)).isOpenMap)
  let h₀ : C(S, Z) := ⟨fun x => (f (e.symm x).1).1 (e.symm x).2,
    (continuous_sigma (f := fun p : Σ i, (M i : Type u) => (f p.1).1 p.2)
      fun i => (f i).1.continuous).comp e.symm.continuous⟩
  have key : ∀ p, h₀ (e p) = (f p.1).1 p.2 := fun p =>
    congrArg (fun q : Σ i, (M i : Type u) => (f q.1).1 q.2) (e.symm_apply_apply p)
  refine ⟨homOfInjective h₀ fun x y h => e.symm.injective ?_,
    fun i => Hom.ext fun x => key ⟨i, x⟩⟩
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective y
  rw [key, key] at h
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (hf hij) ⟨a, rfl⟩ ⟨b, h.symm⟩
  rw [show a = b from (f i).2.injective h]

/-- The disjoint union of two manifolds is one in the sense of the operadic nerve. -/
theorem isBinaryDisjointUnion_sum (A B : Mfld P) :
    IsBinaryDisjointUnion (forget P) A B (A.sum B) (A.sumInl B) (A.sumInr B) := by
  refine ⟨⟨(A.sumInl B).2.injective, (A.sumInr B).2.injective⟩,
    isCompl_range_inl_range_inr.disjoint, range_inl_union_range_inr, fun Z => ?_,
    fun Z f g hf hg hfg => ?_⟩
  · have hφ : Continuous fun k : A.sum B ⟶ Z => (A.sumInl B ≫ k, A.sumInr B ≫ k) :=
      ((continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id)).prodMk
        ((continuous_comp _ _ _).comp (continuous_const.prodMk continuous_id))
    refine ⟨IsInducing.of_comp hφ ((continuous_val A Z).prodMap (continuous_val B Z))
      ((isInducing_comp_inl_inr (A : Type u) (B : Type u) (Z : Type u)).comp ⟨rfl⟩),
      fun k k' h => Hom.ext ?_⟩
    rintro (x | y)
    · exact congrArg (fun u => u.1 x) (congrArg Prod.fst h)
    · exact congrArg (fun u => u.1 y) (congrArg Prod.snd h)
  · exact ⟨homOfInjective (M := A.sum B) ⟨Sum.elim f.1 g.1,
      f.1.continuous.sumElim g.1.continuous⟩
      (Function.Injective.sumElim hf hg fun a b h => disjoint_left.1 hfg ⟨a, rfl⟩ ⟨b, h.symm⟩),
      Hom.ext fun _ => rfl, Hom.ext fun _ => rfl⟩

/-- There is an empty manifold of the class; it has exactly one embedding in every other one, and it
is a disjoint union of no disks. -/
theorem exists_empty (P : ManifoldClass.{u} n) :
    ∃ S₀ : Mfld P, S₀.IsDiskUnion ∧ IsEmpty ((forget P).obj S₀) ∧
      ∀ Z : Mfld P, Nonempty (Unique (S₀ ⟶ Z)) :=
  let S₀ : Mfld P := ⟨TopCat.of PEmpty.{u + 1}, P.of_isEmpty⟩
  have : IsEmpty S₀ := inferInstanceAs (IsEmpty PEmpty)
  ⟨S₀, ⟨0, ⟨Homeomorph.empty⟩⟩, this, fun Z => nonempty_unique_hom_of_isEmpty S₀ Z⟩

/-- Two manifolds of the class have a disjoint union. -/
theorem exists_sum (A B : Mfld P) :
    ∃ (S : Mfld P) (inl : A ⟶ S) (inr : B ⟶ S),
      IsBinaryDisjointUnion (forget P) A B S inl inr :=
  ⟨_, _, _, isBinaryDisjointUnion_sum A B⟩

/-- Two disjoint unions of disks have a disjoint union, which is a disjoint union of disks. -/
theorem exists_sum_of_isDiskUnion (A B : Mfld P) (hA : A.IsDiskUnion)
    (hB : B.IsDiskUnion) :
    ∃ (S : Mfld P) (inl : A ⟶ S) (inr : B ⟶ S), S.IsDiskUnion ∧
      IsBinaryDisjointUnion (forget P) A B S inl inr :=
  let ⟨a, ⟨φ⟩⟩ := hA
  let ⟨b, ⟨ψ⟩⟩ := hB
  ⟨_, _, _, ⟨a + b, ⟨(φ.sumCongr ψ).trans (Homeomorph.sumProdDistrib.symm.trans
    (finSumFinEquiv.toHomeomorphOfDiscrete.prodCongr (Homeomorph.refl _)))⟩⟩,
    isBinaryDisjointUnion_sum A B⟩

end Mfld

variable {n : ℕ} (P : ManifoldClass.{u} n)

/-- The ∞-category of families of manifolds of a class, with disjoint union, is symmetric
monoidal. -/
instance isSymmetricMonoidal_proj : IsSymmetricMonoidal (MfldOp.proj P) :=
  OperadicNerve.isSymmetricMonoidal_proj _ _
    (let ⟨S₀, _, h, hu⟩ := Mfld.exists_empty P; ⟨S₀, h, hu⟩) Mfld.exists_sum

/-- The ∞-category of disks, with disjoint union, is symmetric monoidal. -/
instance isSymmetricMonoidal_diskOp : IsSymmetricMonoidal ((DiskOp P).ι ≫ MfldOp.proj P) :=
  OperadicNerve.isSymmetricMonoidal_memberSubcomplex _ _ _ (Mfld.exists_empty P)
    Mfld.exists_sum_of_isDiskUnion

variable {P}

/-- The index set of a vertex is that of its family. -/
theorem proj_app_eq (x : (MfldOp P) _⦋0⦌) :
    (MfldOp.proj P).app _ x = NFin.pt (OperadicNerve.family x).1 :=
  (congrArg _ (OperadicNerve.vertex_family x).symm).trans
    (OperadicNerve.proj_app_vertex (OperadicNerve.family x))

/-- The vertex of a family that lies over the pointed set `⟨1⟩` is the vertex of a manifold. -/
theorem exists_eq_mfldVertex (v : (underlying (MfldOp.proj P) : SSet.{u + 1}) _⦋0⦌) :
    ∃ D : Mfld P, v = mfldVertex D := by
  have h : (OperadicNerve.family v.1).1 = 1 := NFin.pt_injective.{u + 1}
    ((proj_app_eq v.1).symm.trans ((vertex_mem_fibre_iff _ _ _).1 v.2))
  obtain ⟨k, M, hk⟩ : ∃ (k : ℕ) (M : Fin k → Mfld P), OperadicNerve.family v.1 = ⟨k, M⟩ :=
    ⟨_, _, rfl⟩
  obtain rfl : k = 1 := (congrArg Sigma.fst hk).symm.trans h
  refine ⟨M 0, Subtype.ext (CoherentNerve.vertex_ext (hk.trans ?_))⟩
  exact congrArg (Sigma.mk 1) (funext fun i => congrArg M (Subsingleton.elim i 0))

end FurtherTheory.GluedHomology
