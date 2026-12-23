import Canon.Lemmas.KTheory.KrullSchmidtBasis
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Purity.Restriction

/-!
# The terms of the complex of graded pieces

Let `W` be a finite family of closed subsets for which the derived sections supported in one of them
take the constant sheaf of an intersection of others to the twisted constant sheaf of the smaller
intersection. Then each term of the complex of graded pieces of a twisted constant sheaf is a direct
sum of twisted constant sheaves of intersections.

## Main definition and result

* `FurtherNotions.WebsterWilliamson.interConstant`: the twisted constant sheaf of an intersection.
* `FurtherNotions.WebsterWilliamson.nonempty_term_iso_biproduct`
-/

open CategoryTheory Limits TopologicalSpace Finset
open StatementNotions.WebsterWilliamson WebsterWilliamson WebsterWilliamson.FrobeniusSheaf

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {ι : Type} [DecidableEq ι]

/-- A direct sum over the subsets of `insert a l` with a given sum of signs consists of the subsets
that contain `a` and those that do not. -/
theorem nonempty_biproduct_insert_iso [Finite ι] {D : Type*} [Category* D] [Preadditive D]
    [HasFiniteBiproducts D] [HasBinaryBiproducts D] (σ : ι → ℤ) {l : Finset ι} {a : ι} (ha : a ∉ l)
    {p q : ℤ} (hq : σ a + q = p) (R : Finset ι → D) :
    Nonempty (((⨁ fun K : {K : Finset ι // K ⊆ l ∧ ∑ b ∈ K, σ b = q} ↦ R (insert a K.1)) ⊞
        ⨁ fun K : {K : Finset ι // K ⊆ l ∧ ∑ b ∈ K, σ b = p} ↦ R K) ≅
      ⨁ fun K : {K : Finset ι // K ⊆ insert a l ∧ ∑ b ∈ K, σ b = p} ↦ R K) := by
  let A := {K : Finset ι // K ⊆ l ∧ ∑ b ∈ K, σ b = q}
  let B := {K : Finset ι // K ⊆ l ∧ ∑ b ∈ K, σ b = p}
  let g : A ⊕ B → {K : Finset ι // K ⊆ insert a l ∧ ∑ b ∈ K, σ b = p} := Sum.elim
    (fun K ↦ ⟨insert a K.1, insert_subset_insert a K.2.1, by
      rw [sum_insert fun h ↦ ha (K.2.1 h), K.2.2, hq]⟩)
    fun K ↦ ⟨K.1, K.2.1.trans (subset_insert a l), K.2.2⟩
  have hg : g.Bijective := by
    refine ⟨?_, fun K ↦ ?_⟩
    · rintro (K | K) (K' | K') h <;> have h := congrArg Subtype.val h
      · refine congrArg Sum.inl (Subtype.ext ?_)
        rw [← erase_insert fun h ↦ ha (K.2.1 h), ← erase_insert fun h ↦ ha (K'.2.1 h)]
        exact congrArg (erase · a) h
      · exact (ha (K'.2.1 (h ▸ mem_insert_self a K.1))).elim
      · exact (ha (K.2.1 (h ▸ mem_insert_self a K'.1))).elim
      · exact congrArg Sum.inr (Subtype.ext h)
    · by_cases h : a ∈ K.1
      · refine ⟨.inl ⟨K.1.erase a, subset_insert_iff.1 K.2.1, ?_⟩, Subtype.ext (insert_erase h)⟩
        have := add_sum_erase K.1 σ h
        lia
      · exact ⟨.inr ⟨K.1, (subset_insert_iff_of_notMem h).1 K.2.1, K.2.2⟩, rfl⟩
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  obtain ⟨i⟩ := nonempty_biprod_iso_biproduct_sum fun x : A ⊕ B ↦ R (g x)
  exact ⟨i ≪≫ biproduct.whiskerEquiv (g := fun K ↦ R K.1) (Equiv.ofBijective g hg) fun _ ↦
    Iso.refl _⟩

attribute [local instance] StatementNotions.EndofunctorCoalgebra.abelian
  StatementNotions.EndofunctorCoalgebra.enoughInjectives HasDerivedCategory.standard

variable {X : TopCat.{0}} {φ : X ⟶ X}

section Terms

variable (Z : InvariantClosed φ) (L : List (InvariantClosed φ × Bool))
  {E E' : DerivedCategory.Plus (FrobeniusSheaf φ)}

/-- The terms of the complex of graded pieces for a further closed subset of sign `true`. -/
theorem nonempty_term_iso_true
    (i : (kernel (restriction Z.compl)).rightDerivedFunctorPlus.obj E ≅ E') {p q : ℤ}
    (h : p + 1 = q) : Nonempty (((localComplex ((Z, true) :: L)).obj E).X p ≅
      ((localComplex L).obj E').X q ⊞ ((localComplex L).obj E).X p) :=
  ⟨HomologicalComplex.homotopyCofiber.XIsoBiprod ((localComplex L).map
    ((derivedMap (kernel.ι (restriction Z.compl))).app E)) p q h ≪≫ biprod.mapIso
    ((localComplex L ⋙ HomologicalComplex.eval _ _ q).mapIso i)
      ((localComplex L ⋙ HomologicalComplex.eval _ _ p).mapIso ((rightDerivedIdIso _).app E))⟩

/-- The terms of the complex of graded pieces for a further closed subset of sign `false`. -/
theorem nonempty_term_iso_false
    (i : (restrict Z.toSet).rightDerivedFunctorPlus.obj E ≅ E') {p q : ℤ}
    (h : q + 1 = p) : Nonempty (((localComplex ((Z, false) :: L)).obj E).X p ≅
      ((localComplex L).obj E').X q ⊞ ((localComplex L).obj E).X p) :=
  ⟨CochainComplex.shiftFunctorObjXIso _ (-1) p q (by lia) ≪≫
    HomologicalComplex.homotopyCofiber.XIsoBiprod ((localComplex L).map
      ((derivedMap (restriction Z.toSet)).app E)) q p h ≪≫ biprod.braiding _ _ ≪≫ biprod.mapIso
        ((localComplex L ⋙ HomologicalComplex.eval _ _ q).mapIso i)
          ((localComplex L ⋙ HomologicalComplex.eval _ _ p).mapIso ((rightDerivedIdIso _).app E))⟩

end Terms

variable (W : ι → InvariantClosed φ)

/-- The intersection of a finite family of closed subsets. -/
def interClosed (J : Finset ι) : InvariantClosed φ :=
  ⟨⨅ a ∈ J, (W a).1, by
    simp only [Closeds.coe_iInf, Set.preimage_iInter]
    exact Set.iInter₂_congr fun a _ ↦ (W a).2⟩

/-- The twisted constant sheaf of an intersection of closed subsets. -/
abbrev interConstant (J : Finset ι) (k : ℤ) : DerivedCategory.Plus (FrobeniusSheaf φ) :=
  (restrict (interClosed W J).toSet).rightDerivedFunctorPlus.obj (twistedConstant φ k)

/-- Restriction to one more closed subset. -/
theorem nonempty_restrict_interConstant_iso (J : Finset ι) (a : ι) (k : ℤ) :
    Nonempty ((restrict (W a).toSet).rightDerivedFunctorPlus.obj (interConstant W J k) ≅
      interConstant W (insert a J) k) :=
  (nonempty_restrict_restrict_iso (Z := interClosed W J) (S := interClosed W (insert a J))
    (T := W a) ((Finset.iInf_insert a J _).trans (inf_comm _ _)) _).map Iso.symm

omit [DecidableEq ι] in
/-- A twisted constant sheaf is its restriction to the empty intersection, which is the space. -/
theorem nonempty_interConstant_empty_iso (k : ℤ) :
    Nonempty (twistedConstant φ k ≅ interConstant W ∅ k) :=
  (nonempty_restrict_iso (interClosed W ∅) (𝟙 (twistedConstant φ k))
    (fun x hx ↦ (hx (by simp [interClosed])).elim) fun x _ ↦ by
      simp only [CategoryTheory.Functor.map_id]
      infer_instance).map Iso.symm

variable {W} [Finite ι] (h : ∀ (J : Finset ι), ∀ a ∉ J, ∀ k : ℤ,
    Nonempty ((kernel (restriction (W a).compl)).rightDerivedFunctorPlus.obj (interConstant W J k) ≅
      interConstant W (insert a J) (k - 2)))
  (s : ι → Bool) {l : List ι} (hl : l.Nodup)

include h hl

/-- The terms of the complex of graded pieces of the twisted constant sheaf of an intersection. -/
theorem nonempty_interConstant_term_iso {J : Finset ι} (hJ : ∀ a ∈ l, a ∉ J) (k p : ℤ) :
    Nonempty (((localComplex (l.map fun a ↦ (W a, s a))).obj (interConstant W J k)).X p ≅
      ⨁ fun K : {K : Finset ι // K ⊆ l.toFinset ∧ ∑ a ∈ K, (if s a then -1 else 1) = p} ↦
        interConstant W (J ∪ K.1) (k - 2 * #{a ∈ K.1 | s a})) := by
  induction l generalizing J k p with
  | nil =>
    by_cases hp : p = 0
    · subst hp
      let : Unique {K : Finset ι // K ⊆ ([] : List ι).toFinset ∧
          ∑ a ∈ K, (if s a then -1 else 1) = (0 : ℤ)} :=
        ⟨⟨⟨∅, by simp⟩⟩, fun K ↦ Subtype.ext (subset_empty.1 K.2.1)⟩
      refine ⟨HomologicalComplex.singleObjXSelf _ 0 _ ≪≫ eqToIso ?_ ≪≫
        (biproductUniqueIso _).symm⟩
      change _ = interConstant W (J ∪ ∅) (k - 2 * #{a ∈ ∅ | s a})
      simp
    · refine ⟨(HomologicalComplex.isZero_single_obj_X _ 0 _ p hp).iso
        ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun K ↦ (hp ?_).elim))⟩
      rw [← K.2.2, subset_empty.1 K.2.1, sum_empty]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.1 hl
    have haJ := hJ a List.mem_cons_self
    have hJ' (b : ι) (hb : b ∈ l) : b ∉ J := hJ b (List.mem_cons_of_mem a hb)
    have hal : a ∉ l.toFinset := fun h ↦ ha (List.mem_toFinset.1 h)
    let σ (b : ι) : ℤ := if s b then -1 else 1
    let k' : ℤ := if s a then k - 2 else k
    have hk (K : Finset ι) (hK : a ∉ K) :
        k - 2 * #{b ∈ insert a K | s b} = k' - 2 * #{b ∈ K | s b} := by
      rw [filter_insert]
      cases hs : s a
      · simp [k', hs]
      · simp only [k', hs, if_true]
        rw [card_insert_of_notMem fun h ↦ hK (mem_filter.1 h).1]
        push_cast
        ring
    obtain ⟨i⟩ : Nonempty (((localComplex ((W a, s a) :: l.map fun a ↦ (W a, s a))).obj
        (interConstant W J k)).X p ≅ ((localComplex (l.map fun a ↦ (W a, s a))).obj
          (interConstant W (insert a J) k')).X (p - σ a) ⊞
            ((localComplex (l.map fun a ↦ (W a, s a))).obj (interConstant W J k)).X p) := by
      cases hs : s a
      · simp only [σ, k', hs]
        exact (nonempty_restrict_interConstant_iso W J a k).elim fun i ↦
          nonempty_term_iso_false _ _ i (by simp)
      · simp only [σ, k', hs]
        exact (h J a haJ k).elim fun i ↦ nonempty_term_iso_true _ _ i (by simp)
    obtain ⟨i₁⟩ := ih hl (J := insert a J) (fun b hb h ↦ (mem_insert.1 h).elim
      (fun h ↦ ha (h ▸ hb)) (hJ' b hb)) k' (p - σ a)
    obtain ⟨i₂⟩ := ih hl hJ' k p
    obtain ⟨i₃⟩ := nonempty_biproduct_insert_iso σ hal (add_sub_cancel (σ a) p)
      fun K ↦ interConstant W (J ∪ K) (k - 2 * #{b ∈ K | s b})
    refine ⟨i ≪≫ biprod.mapIso (i₁ ≪≫ biproduct.mapIso fun K ↦ eqToIso ?_) i₂ ≪≫ i₃ ≪≫ ?_⟩
    · rw [hk K.1 fun h ↦ hal (K.2.1 h), union_insert, insert_union]
    · rw [List.toFinset_cons]

/-- Every term of the complex of graded pieces of a twisted constant sheaf is a direct sum of
twisted constant sheaves of intersections of the closed subsets. -/
theorem nonempty_term_iso_biproduct (m p : ℤ) :
    Nonempty (((localComplex (l.map fun a ↦ (W a, s a))).obj (twistedConstant φ m)).X p ≅
      ⨁ fun J : {J : Finset ι // J ⊆ l.toFinset ∧ ∑ a ∈ J, (if s a then -1 else 1) = p} ↦
        interConstant W J.1 (m - 2 * #{a ∈ J.1 | s a})) := by
  obtain ⟨i⟩ := nonempty_interConstant_empty_iso W m
  obtain ⟨j⟩ := nonempty_interConstant_term_iso h s hl (fun a _ ↦ notMem_empty a) m p
  exact ⟨(localComplex _ ⋙ HomologicalComplex.eval _ _ p).mapIso i ≪≫ j ≪≫
    biproduct.mapIso fun J ↦ eqToIso (by rw [empty_union])⟩

end FurtherNotions.WebsterWilliamson
