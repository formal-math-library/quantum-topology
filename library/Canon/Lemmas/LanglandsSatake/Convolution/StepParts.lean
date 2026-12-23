import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsSatake.Convolution.GraphDimension
import Canon.Lemmas.LanglandsSatake.Convolution.JetEmbedding
import Canon.Lemmas.LanglandsSatake.Convolution.PartBound
import Canon.Lemmas.LanglandsSatake.Convolution.PartClasses
import Canon.LanglandsSatake.GraphLift

/-!
# The part of the composition of graphs through the jets

Composing with a graph of a jet between the windows of levels `c` and `c + N` takes a graph of
dimension `d` to one of dimension `d + N s` in the windows of size `s`. So near the jets the
composition `graphComp ρ a c (c + N)` has one relative dimension, which is at least the dimension
of the jets for `a ≤ c`, and for modules living there the families of classes by codimension are
the families in one degree.

## Main results

* `LanglandsSatake.mem_codimensionClasses_iff_of_isZeroOn`: the classes on one part.
* `LanglandsSatake.finrank_kaehlerDifferential_le`: the matrix coefficients span the differentials.
* `LanglandsSatake.exists_codimensionLocus_jetEmbedding`: the part through the jets.
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian TopologicalSpace Opposite AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace LanglandsSatake

section Classes

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}

variable [Smooth X.hom] [Smooth Y.hom]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **For a module living on the part of relative dimension `δ + n₀` the families by codimension
are those that vanish outside the degree `n₀`.** -/
theorem mem_codimensionClasses_iff_of_isZeroOn {f : X ⟶ Y} {δ : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)} (n₀ : ℕ)
    (hN : IsZeroOn N ⟨(codimensionLocus f δ n₀ : Set X.left)ᶜ,
      (isClosed_codimensionLocus f δ n₀).isOpen_compl⟩)
    {x : ∀ n, Ext ((transferBimodule f).sheafTensorOnSheaves.obj M) N n} :
    x ∈ codimensionClasses f δ M N ↔ ∀ n, n ≠ n₀ → x n = 0 := by
  have hp := clopenProjection_app_eq_id_of_isZeroOn_compl (isClosed_codimensionLocus f δ n₀) hN
  rw [mem_codimensionClasses_iff_post]
  have hid : (x n₀).comp (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf X)
      (isClosed_codimensionLocus f δ n₀)).app N)) (add_zero n₀) = x n₀ := by
    erw [hp]
    exact Ext.comp_mk₀_id _
  refine ⟨fun h n hn => ?_, fun h n => ?_⟩
  · have hd : codimensionLocus f δ n₀ ⊓ codimensionLocus f δ n = ⊥ := by
      rw [codimensionLocus_eq_relativeDimensionPart, codimensionLocus_eq_relativeDimensionPart]
      exact pairwise_disjoint_relativeDimensionPart f (by omega)
    have h0 : (clopenProjection (differentialOperatorSheaf X)
        (isClosed_codimensionLocus f δ n)).app N = 0 := by
      have e := congrArg (fun t => t.app N) (clopenProjection_comp
        (R := differentialOperatorSheaf X) (isClosed_codimensionLocus f δ n₀)
        (isClosed_codimensionLocus f δ n))
      rw [clopenProjection_congr hd _ (by rw [Opens.coe_bot]; exact isClosed_empty),
        clopenProjection_bot] at e
      simp only [NatTrans.comp_app] at e
      erw [hp, Category.id_comp] at e
      exact e
    rw [← h n]
    erw [h0]
    rw [Ext.mk₀_zero, Ext.comp_zero]
  · by_cases hn : n = n₀
    · subst hn
      exact hid
    · rw [h n hn, Ext.zero_comp]

end Classes

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- **The differentials of the coefficients span those of `H`.** -/
theorem finrank_kaehlerDifferential_le :
    Module.finrank H (Ω[H⁄k]) ≤ ∑ j, ρ.size j * ρ.size j := by
  classical
  have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
  let v : (Σ j : Fin ρ.count, Fin (ρ.size j) × Fin (ρ.size j)) → Ω[H⁄k] :=
    fun p => KaehlerDifferential.D k H (ρ.coeff p.1 p.2.1 p.2.2)
  have hv : ∀ j a b, KaehlerDifferential.D k H (ρ.coeff j a b) ∈
      Submodule.span H (Set.range v) := fun j a b => Submodule.subset_span ⟨⟨j, a, b⟩, rfl⟩
  have hS : ∀ j i b, KaehlerDifferential.D k H (HopfAlgebra.antipode k (ρ.coeff j i b)) ∈
      Submodule.span H (Set.range v) := by
    intro j i b
    let C : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) H := Matrix.of fun a x => ρ.coeff j a x
    let C' : Matrix (Fin (ρ.size j)) (Fin (ρ.size j)) H :=
      Matrix.of fun a x => HopfAlgebra.antipode k (ρ.coeff j a x)
    have hC : C * C' = 1 := Matrix.ext fun a x => by
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact (ρ.isComatrix j).sum_mul_antipode a x
    have hC' : C' * C = 1 := mul_eq_one_comm.1 hC
    have hd : ∀ a, (∑ x, (C a x • KaehlerDifferential.D k H (C' x b))) ∈
        Submodule.span H (Set.range v) := fun a => by
      have e := congrArg (KaehlerDifferential.D k H) (congrFun (congrFun hC a) b)
      rw [Matrix.mul_apply, map_sum, Matrix.one_apply, apply_ite (KaehlerDifferential.D k H),
        Derivation.map_one_eq_zero, map_zero, ite_self] at e
      simp only [Derivation.leibniz, Finset.sum_add_distrib] at e
      rw [eq_neg_of_add_eq_zero_left e]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (hv j a x))
    have key : KaehlerDifferential.D k H (C' i b) =
        ∑ a, C' i a • ∑ x, C a x • KaehlerDifferential.D k H (C' x b) := by
      simp only [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, ← Matrix.mul_apply, hC', Matrix.one_apply, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    change KaehlerDifferential.D k H (C' i b) ∈ _
    rw [key]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hd a)
  have htop : Submodule.span H (Set.range v) = ⊤ := by
    rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    have hf : f ∈ Algebra.adjoin k (⋃ j, ⋃ a, ⋃ b,
        ({ρ.coeff j a b, HopfAlgebra.antipode k (ρ.coeff j a b)} : Set H)) :=
      ρ.generates ▸ Algebra.mem_top
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      obtain ⟨j, a, b, rfl | rfl⟩ := hx
      exacts [hv j a b, hS j a b]
    | algebraMap r => rw [Derivation.map_algebraMap]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy =>
      rw [Derivation.leibniz]
      exact add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx)
  calc Module.finrank H (Ω[H⁄k])
      = Module.finrank H (Submodule.span H (Set.range v)) := by rw [htop, finrank_top]
    _ ≤ Fintype.card (Σ j : Fin ρ.count, Fin (ρ.size j) × Fin (ρ.size j)) :=
        finrank_range_le_card v
    _ = _ := by simp [Fintype.card_sigma]

/-- On every factor the graphs of the jets lie in the Grassmannian of the middle dimension. -/
theorem mem_dimensionLocus_jetEmbedding (a N : ℕ) (j : Fin ρ.count)
    (p : (affineJetScheme k H (2 * a)).left) :
    (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j (a + N))) j).left
        ((jetEmbedding ρ a N).left p) ∈
      dimensionLocus (graphFactor k (ρ.Slots j a) (ρ.Slots j (a + N)))
        ((ρ.size j * (2 * a + N)) * (ρ.size j * (2 * a + N))) := by
  let C := fun j => ρ.jetMatrix j a
  let D := unitSlice ρ a N
  have e := congrArg (fun t => t p) (congrArg (fun t => t.base) (graphMatrixPoint_factor ρ a (a + N)
    (D.rows C) D.firstColumns D.secondColumns D.inl_mem_range_firstColumns
    (D.isUnit_det_firstMinor C) (D.isUnit_det_secondMinor C (isUnit_det_jetMatrix ρ a)) j))
  have h : (graphFactorι k (ρ.Slots j a) (ρ.Slots j (a + N))).left
      ((Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j (a + N))) j).left
        ((jetEmbedding ρ a N).left p)) =
      latticeFactorι k (ρ.Slots j a ⊕ ρ.Slots j (a + N)) (D.dim j)
        (Grassmannian.chartPoint (D.rows C j) (D.firstColumns j) (D.isUnit_det_firstMinor C j) p) :=
    e
  have h' := mem_dimensionLocus_graphFactor h
  have hd : (D.dim j : ℕ) = ρ.size j * (2 * a + N) := by
    change Fintype.card (ρ.Slots j a) + ρ.size j * N = _
    simp [mul_add]
  have hn : Fintype.card (ρ.Slots j a ⊕ ρ.Slots j (a + N)) - ρ.size j * (2 * a + N) =
      ρ.size j * (2 * a + N) := by
    simp only [Fintype.card_sum, Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.sub_eq_iff_eq_add (by nlinarith)]
    ring
  rw [hd, hn] at h'
  exact h'

/-- **The relative dimension of the composition of graphs over the first graphs of the middle
dimension.** -/
theorem mem_relativeDimensionPart_of_middle (a c N : ℕ) (hac : a ≤ c)
    {x : (graphAmbient ρ c (c + N) ⨯ graphAmbient ρ a c).left}
    (hx : (prod.fst : graphAmbient ρ c (c + N) ⨯ graphAmbient ρ a c ⟶ _).left x ∈
      dimensionLocus (graphAmbient ρ c (c + N))
        (∑ j, (ρ.size j * (2 * c + N)) * (ρ.size j * (2 * c + N)))) :
    x ∈ relativeDimensionPart (graphComp ρ a c (c + N))
      ((∑ j, ρ.size j * ρ.size j * (4 * c * c + 2 * N * (c - a)) : ℕ) : ℤ) := by
  have hsm := smooth_prod_hom (smooth_graphAmbient ρ c (c + N)) (smooth_graphAmbient ρ a c)
  let xj (j : Fin ρ.count) : (graphFactor k (ρ.Slots j c) (ρ.Slots j (c + N)) ⨯
      graphFactor k (ρ.Slots j a) (ρ.Slots j c)).left :=
    (prod.map (Pi.π (fun j => graphFactor k (ρ.Slots j c) (ρ.Slots j (c + N))) j)
      (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j c)) j)).left x
  choose d' d e hd' hd he hsum h₁ h₂ h₃ using fun j => exists_dimensions_compHom (xj j)
  let n' (j : Fin ρ.count) := d' j * (Fintype.card (ρ.Slots j c ⊕ ρ.Slots j (c + N)) - d' j)
  let n (j : Fin ρ.count) := d j * (Fintype.card (ρ.Slots j a ⊕ ρ.Slots j c) - d j)
  let m (j : Fin ρ.count) := e j * (Fintype.card (ρ.Slots j a ⊕ ρ.Slots j (c + N)) - e j)
  have hfst (j : Fin ρ.count) :
      (prod.fst : graphFactor k (ρ.Slots j c) (ρ.Slots j (c + N)) ⨯
          graphFactor k (ρ.Slots j a) (ρ.Slots j c) ⟶ _).left (xj j) =
        (Pi.π (fun j => graphFactor k (ρ.Slots j c) (ρ.Slots j (c + N))) j).left
          ((prod.fst : graphAmbient ρ c (c + N) ⨯ graphAmbient ρ a c ⟶ _).left x) :=
    left_apply_congr (prod.map_fst
      (Pi.π (fun j => graphFactor k (ρ.Slots j c) (ρ.Slots j (c + N))) j)
      (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j c)) j)) x
  have hn' : (prod.fst : graphAmbient ρ c (c + N) ⨯ graphAmbient ρ a c ⟶ _).left x ∈
      dimensionLocus (graphAmbient ρ c (c + N)) (∑ j, n' j) :=
    mem_dimensionLocus_graphAmbient ρ c (c + N) n' fun j => hfst j ▸ h₁ j
  have hn : (prod.snd : graphAmbient ρ c (c + N) ⨯ graphAmbient ρ a c ⟶ _).left x ∈
      dimensionLocus (graphAmbient ρ a c) (∑ j, n j) :=
    mem_dimensionLocus_graphAmbient ρ a c n fun j => by
      have := h₂ j
      exact Eq.subst (motive := fun y => y ∈ dimensionLocus _ _)
        (left_apply_congr (prod.map_snd
          (Pi.π (fun j => graphFactor k (ρ.Slots j c) (ρ.Slots j (c + N))) j)
          (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j c)) j)) x) this
  have hm : (graphComp ρ a c (c + N)).left x ∈
      dimensionLocus (graphAmbient ρ a (c + N)) (∑ j, m j) :=
    mem_dimensionLocus_graphAmbient ρ a (c + N) m fun j => by
      have := h₃ j
      have e : prod.map (Pi.π (fun j => graphFactor k (ρ.Slots j c) (ρ.Slots j (c + N))) j)
          (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j c)) j) ≫
            compHom k (ρ.Slots j a) (ρ.Slots j c) (ρ.Slots j (c + N)) =
          graphComp ρ a c (c + N) ≫
            Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j (c + N))) j :=
        (Pi.lift_π (fun j => prod.map
          (Pi.π (fun j => graphFactor k (ρ.Slots j c) (ρ.Slots j (c + N))) j)
          (Pi.π (fun j => graphFactor k (ρ.Slots j a) (ρ.Slots j c)) j) ≫
            compHom k (ρ.Slots j a) (ρ.Slots j c) (ρ.Slots j (c + N))) j).symm
      exact Eq.subst (motive := fun y => y ∈ dimensionLocus _ _) (left_apply_congr e x) this
  -- on every factor the first graph has the middle dimension
  have := smooth_graphAmbient ρ c (c + N)
  have hle : ∀ j ∈ Finset.univ, n' j ≤ (ρ.size j * (2 * c + N)) * (ρ.size j * (2 * c + N)) :=
    fun j _ => by
      have hd'j := hd' j
      simp only [n', Fintype.card_sum, Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin]
        at hd'j ⊢
      zify [hd'j]
      nlinarith [sq_nonneg ((d' j : ℤ) - ρ.size j * (2 * c + N))]
  have hmid := (Finset.sum_eq_sum_iff_of_le hle).1 (dimensionLocus_unique hn' hx)
  rw [mem_relativeDimensionPart_iff _ (mem_dimensionLocus_prod hn' hn) hm]
  have key (j : Fin ρ.count) :
      ((n' j : ℕ) : ℤ) + n j - m j =
        ((ρ.size j * ρ.size j * (4 * c * c + 2 * N * (c - a)) : ℕ) : ℤ) := by
    have h0 := hmid j (Finset.mem_univ j)
    have hd'j := hd' j
    have hdj := hd j
    have hej := he j
    have hsj := hsum j
    simp only [n', n, m]
    simp only [n', Fintype.card_sum, Fintype.card_ulift, Fintype.card_prod, Fintype.card_fin]
      at h0 hd'j hdj hej hsj ⊢
    set s := ρ.size j
    zify [hd'j, hdj, hej, hac] at h0 hsj ⊢
    have hmid : (d' j : ℤ) = s * (2 * c + N) := by
      nlinarith [sq_nonneg ((d' j : ℤ) - s * (2 * c + N))]
    rw [h0, show (e j : ℤ) = d j + s * N by linarith]
    ring
  have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => key j
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  push_cast at this ⊢
  linarith

/-- **The part through the jets.** The composition of graphs has on the jets beside any graph one
relative dimension, the dimension of the jets plus some `n`. -/
theorem exists_codimensionLocus_jetEmbedding (a c N : ℕ) (hac : a ≤ c) :
    haveI := smooth_prod_hom (smooth_graphAmbient ρ c (c + N)) (smooth_graphAmbient ρ a c)
    ∃ n : ℕ, SmoothOfRelativeDimension (jetsDimension k H (2 * c) + n)
        ((codimensionLocus (graphComp ρ a c (c + N)) (jetsDimension k H (2 * c)) n).ι ≫
          (graphComp ρ a c (c + N)).left) ∧
      Set.range (prod.map (jetEmbedding ρ c N) (𝟙 (graphAmbient ρ a c))).left ⊆
        (codimensionLocus (graphComp ρ a c (c + N)) (jetsDimension k H (2 * c)) n :
          Set (graphAmbient ρ c (c + N) ⨯ graphAmbient ρ a c).left) := by
  have hsm := smooth_prod_hom (smooth_graphAmbient ρ c (c + N)) (smooth_graphAmbient ρ a c)
  have := smooth_graphComp ρ a c (c + N)
  let D := ∑ j, ρ.size j * ρ.size j * (4 * c * c + 2 * N * (c - a))
  have hle : jetsDimension k H (2 * c) ≤ D := by
    refine (Nat.mul_le_mul_left _ (finrank_kaehlerDifferential_le ρ)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm (2 * c)]
    refine Nat.mul_le_mul_left _ ?_
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · exact le_add_right (by nlinarith)
  have hU : codimensionLocus (graphComp ρ a c (c + N)) (jetsDimension k H (2 * c))
      (D - jetsDimension k H (2 * c)) =
        relativeDimensionPart (graphComp ρ a c (c + N)) (D : ℤ) := by
    rw [codimensionLocus_eq_relativeDimensionPart]
    congr 1
    omega
  refine ⟨D - jetsDimension k H (2 * c), ?_, ?_⟩
  · rw [hU, Nat.add_sub_cancel' hle]
    exact smoothOfRelativeDimension_relativeDimensionPart _ D
  · rintro _ ⟨y, rfl⟩
    rw [hU]
    refine mem_relativeDimensionPart_of_middle ρ a c N hac (Eq.subst
      (motive := fun z => z ∈ dimensionLocus _ _)
      (left_apply_congr (prod.map_fst (jetEmbedding ρ c N) (𝟙 (graphAmbient ρ a c))) y).symm ?_)
    exact mem_dimensionLocus_graphAmbient ρ c (c + N) _ fun j =>
      mem_dimensionLocus_jetEmbedding ρ c N j _

end LanglandsSatake

end
