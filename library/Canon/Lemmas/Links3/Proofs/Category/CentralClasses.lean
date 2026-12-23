import Canon.Lemmas.DeligneProduct.Centralizer
import Canon.Other.Proofs.Lemmas.Category.Modular.CentralizingEmbeddings
import Canon.Other.Proofs.Lemmas.Category.Pivotal.UnitTrace

/-!
# The simple objects that centralize two subcategories

For two fully faithful functors `F` and `G` into a ribbon fusion category, the set
`Canon.centralClasses F G` consists of the classes of simple objects whose entries in the S-matrix
against the images are the products of the dimensions.  These are the simple objects in the official
centralizer of the two images, by a theorem of Müger.

## Main results

* `Published3.Links.CentralClasses.forall_sMatrix_iff`: the criterion for one functor.
* `Published3.Links.CentralClasses.mem_centralClasses_iff`
-/

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

namespace Published3.Links.CentralClasses

open Canon

universe w v v' u u'

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [Finite (SimpleClass C)] {M : Type u'} [Category.{v'} M] [Abelian M] [Linear k M]
  [MonoidalCategory M] [MonoidalPreadditive M] [MonoidalLinear k M] [RigidCategory M]
  [BraidedCategory M] [RibbonCategory M] [IsFusionCategory k M] [Finite (SimpleClass M)]
  (F G : C ⥤ M) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
  [G.Monoidal] [G.Additive] [G.Linear k] [G.Full] [G.Faithful]

omit [BraidedCategory C] [RibbonCategory C] in
/-- Every object is a direct sum of representatives of the classes of simple objects that occur in
it. -/
theorem exists_decomposition (X : C) :
    ∃ D : Decomposition (SimpleClass.rep : SimpleClass C → C) X,
      ∀ j, multiplicity k X (D.idx j) ≠ 0 := by
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  obtain ⟨α, _, c, p, q, ht, hd, hz⟩ :=
    (isSplittingFamily_simpleRep (C := C) k).exists_dual_decomposition X
  let e := (Fintype.equivFin α).symm
  refine ⟨⟨Fintype.card α, fun j => c (e j), fun j => q (e j), fun j => p (e j), fun j => hd _,
    fun i j hij => hz _ _ fun h => hij (e.injective h), ?_⟩, fun j => ?_⟩
  · rw [← ht]
    exact e.sum_comp fun a => p a ≫ q a
  · rw [multiplicity_eq_finrank_hom]
    intro h0
    have h := Module.finrank_zero_iff.1 h0
    refine id_nonzero (c (e j)).rep ?_
    rw [← hd, h.elim (q (e j)) 0, Limits.zero_comp]

/-- **The criterion for one functor**: the entries of a row of the S-matrix at the image of a
functor that preserves dimensions are the products of the dimensions exactly when the simple object
of the row centralizes the image. The global dimension must not be zero, as is always the case in
characteristic zero (`globalDim_ne_zero_of_charZero`). -/
theorem forall_sMatrix_iff (hC : globalDim k C ≠ 0) (hF : ∀ X : C, qdim k (F.obj X) = qdim k X)
    (w : SimpleClass M) :
    (∀ Z, sMatrix k M w (simpleImage k F Z) = qdim k w.rep * qdim k Z.rep) ↔
      ∀ X : C, TensorCat.Centralize w.rep (F.obj X) := by
  classical
  have := IsMultifusionCategory.toIsSemisimpleCategory k (C := M)
  let := Fintype.ofFinite (SimpleClass C)
  let := Fintype.ofFinite (SimpleClass M)
  constructor
  · intro h X
    let _ : ∀ s : SimpleClass M, ExactPairing (s.repᘁ : M) s.rep := fun s => pivotalPairing s.rep
    have key := Pivotal.sum_trace_mul_trace_monodromy (k := k) (SimpleClass.rep : SimpleClass M → M)
      (fun s => (s.repᘁ : M)) (scalarTrace k) (fun _ _ => scalarTrace_comm k)
      (fun i V h => (scalarTrace_rightPartialTrace k i.rep h).symm) (fun g => ?_) (fun i => ?_)
      (fun i j hij => ?_) (fun i f => ⟨endScalar k f, (endScalar_smul_id f).symm⟩)
      (fun i => id_nonzero i.rep) (unitClass k M) (nonempty_unitClass_iso (k := k)).some
      (GrothendieckRing.dualClass k) (fun i => (GrothendieckRing.dualClass_eq_iff k i _).1 rfl)
      (Finset.univ.image (simpleImage k F)) (Finset.univ.filter fun w =>
        ∀ i ∈ Finset.univ.image (simpleImage k F), Pivotal.monodromy w.rep i.rep = 𝟙 _) ?_ ?_ ?_
      (fun w => by simp) w
    · rw [Finset.sum_image fun _ _ _ _ h => simpleImage_injective (k := k) F h] at key
      have hsum : ∑ Z : SimpleClass C, scalarTrace k (simpleImage k F Z).rep (𝟙 _) *
          scalarTrace k (w.rep ⊗ (simpleImage k F Z).rep)
            (Pivotal.monodromy w.rep (simpleImage k F Z).rep) = qdim k w.rep * globalDim k C := by
        rw [globalDim_eq_sum_qdim_sq, Finset.mul_sum]
        refine Finset.sum_congr (by ext; simp) fun Z _ => ?_
        rw [scalarTrace_id, qdim_simpleImage F hF]
        change _ * sMatrix k M w (simpleImage k F Z) = _
        rw [h]
        ring
      rw [hsum] at key
      have hw : w ∈ Finset.univ.filter fun w : SimpleClass M =>
          ∀ i ∈ Finset.univ.image (simpleImage k F), Pivotal.monodromy w.rep i.rep = 𝟙 _ := by
        by_contra hw
        rw [if_neg hw] at key
        exact mul_ne_zero (qdim_simple_ne_zero w.rep) hC key
      obtain ⟨D, hD⟩ := exists_decomposition (k := k) (F.obj X)
      refine TensorCat.Centralize.of_decomposition D fun j => ?_
      obtain ⟨s, hs, -⟩ := exists_eq_simpleImage (k := k) F (hD j)
      exact (Finset.mem_filter.1 hw).2 _ (hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · change g = endScalar k (catTrace g) • 𝟙 (𝟙_ M)
      rw [endScalar_smul_id, catTrace_unit]
    · change _ = endScalar k (catTrace (𝟙 i.rep)) • 𝟙 (𝟙_ M)
      rw [endScalar_smul_id, IsSpherical.trace_eq, rightCatTrace, rightQuantumTrace,
        Category.comp_id, Pivotal.leftTrace, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      exact Category.assoc _ _ _
    · exact ⟨fun f g => ((isSplittingFamily_simpleRep k).eq_zero i j hij f).trans
        ((isSplittingFamily_simpleRep k).eq_zero i j hij g).symm⟩
    · rw [← simpleImage_unitClass (k := k) F]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      exact fun Z => ⟨_, simpleImage_dualClass F Z⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index,
        forall_apply_eq_imp_iff]
      intro Y Z
      obtain ⟨D, hD⟩ := exists_decomposition (k := k)
        ((simpleImage k F Y).rep ⊗ (simpleImage k F Z).rep)
      refine ⟨D, fun j => ?_⟩
      have hj := hD j
      rw [multiplicity_congr k (((nonempty_simpleImage_rep_iso (k := k) F Y).some ⊗ᵢ
        (nonempty_simpleImage_rep_iso (k := k) F Z).some) ≪≫
          Functor.Monoidal.μIso F Y.rep Z.rep)] at hj
      obtain ⟨s, hs, -⟩ := exists_eq_simpleImage (k := k) F hj
      exact ⟨s, hs.symm⟩
  · intro h Z
    have hZ : Centralizes w.rep (simpleImage k F Z).rep :=
      Centralizes.of_iso_right (nonempty_simpleImage_rep_iso (k := k) F Z).some.symm (h Z.rep)
    rw [sMatrix, Matrix.of_apply, hopfLinkScalar_of_centralizes (k := k) hZ, qdim_simpleImage F hF]

/-- **The central classes** are the classes of the simple objects in the centralizer of the two
images, for functors that preserve dimensions and a global dimension that is not zero. -/
theorem mem_centralClasses_iff (hC : globalDim k C ≠ 0)
    (hF : ∀ X : C, qdim k (F.obj X) = qdim k X)
    (hG : ∀ X : C, qdim k (G.obj X) = qdim k X) (w : SimpleClass M) :
    w ∈ centralClasses (k := k) F G ↔
      TensorCat.centralizer (F.essImage ⊔ G.essImage) w.rep := by
  classical
  simp only [centralClasses, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [forall_sMatrix_iff F hC hF, forall_sMatrix_iff G hC hG]
  constructor
  · rintro ⟨h1, h2⟩ Y (⟨X, ⟨e⟩⟩ | ⟨X, ⟨e⟩⟩)
    · exact Centralizes.of_iso_right e (h1 X)
    · exact Centralizes.of_iso_right e (h2 X)
  · exact fun h => ⟨fun X => h _ (.inl (F.obj_mem_essImage X)),
      fun X => h _ (.inr (G.obj_mem_essImage X))⟩

end Published3.Links.CentralClasses
