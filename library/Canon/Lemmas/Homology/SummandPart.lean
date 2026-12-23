/-
Complexes of formal direct sums cut into parts along a labelling of their summands.
-/
import Canon.Lemmas.Homology.ContractibleRange
import Canon.Lemmas.BarNatan.ComplexOperation

/-!
# Parts of a complex of formal direct sums

Let `K` be a complex over the additive closure `Mat_ A` and label every summand of every chain
object by an element of a type `κ` with a level in `ℤ`, so that every nonzero entry of the
differential either preserves the label or strictly raises the level (`IsFilteredLabel`).  Then
the summands with a fixed label form a complex `HomologicalComplex.summandPart`, and:

* `HomologicalComplex.isContractibleOn_of_summandPart`: if every part is contractible on a set of
  degrees closed under successors, so is `K`; this is how a total complex with contractible
  columns, finitely many in each degree, is contracted
  (`HomologicalComplex.isContractibleOn_of_summandPart'` for sets closed under predecessors);
* `HomologicalComplex.exists_homotopyEquiv_summandPart_false` and
  `HomologicalComplex.exists_homotopyEquiv_summandPart_true`: for two labels, if one part is
  contractible, `K` is homotopy equivalent to the other part, by the projection or the inclusion;
* `HomologicalComplex.isContractibleOn_summandPart_of_parts`: contracting a union of parts;
* `HomologicalComplex.isoOfSummandEquiv`: complexes whose summands correspond under bijections
  compatible with the entries of the differentials are isomorphic.
-/

open CategoryTheory Limits BarNatan

namespace HomologicalComplex

universe v u

variable {A : Type u} [Category.{v} A] [Preadditive A] {ι : Type*} {c : ComplexShape ι}
  {κ : Type*}

/-- The endomorphism of a formal direct sum that keeps the summands satisfying `p`. -/
noncomputable def keepSummands (M : Mat_ A) (p : M.ι → Prop) : M ⟶ M := fun a b =>
  haveI := Classical.propDecidable (p a)
  if p a then (𝟙 M : Mat_.Hom M M) a b else 0

/-- Keeping the summands that satisfy `p` and then applying `f` keeps the rows of `p` in `f`. -/
theorem keepSummands_comp_apply {M N : Mat_ A} (p : M.ι → Prop) [DecidablePred p] (f : M ⟶ N)
    (a : M.ι) (b : N.ι) : (keepSummands M p ≫ f) a b = if p a then f a b else 0 := by
  rw [Mat_.comp_apply]
  simp only [keepSummands]
  split_ifs with h
  · exact (Mat_.comp_apply (𝟙 M) f a b).symm.trans (by rw [Category.id_comp])
  · simp

/-- Applying `f` and then keeping the summands that satisfy `p` keeps the columns of `p` in
`f`. -/
theorem comp_keepSummands_apply {M N : Mat_ A} (p : N.ι → Prop) [DecidablePred p] (f : M ⟶ N)
    (a : M.ι) (b : N.ι) : (f ≫ keepSummands N p) a b = if p b then f a b else 0 := by
  rw [Mat_.comp_apply, Finset.sum_eq_single b]
  · simp only [keepSummands]
    split_ifs with h
    · simp
    · simp
  · intro j _ hj
    simp [keepSummands, Mat_.id_apply_of_ne _ j b hj]
  · simp

variable (K : HomologicalComplex (Mat_ A) c) (w : ∀ i, (K.X i).ι → κ) (lev : κ → ℤ)

/-- The labelling `w` with levels `lev` filters `K`: every nonzero entry of a differential keeps
the label or strictly raises the level. -/
def IsFilteredLabel : Prop :=
  ∀ i j a b, K.d i j a b ≠ 0 → w i a = w j b ∨ lev (w i a) < lev (w j b)

/-- The formal direct sum of the summands of degree `i` with label `k`. -/
noncomputable def partObj (k : κ) (i : ι) : Mat_ A :=
  haveI := Classical.decEq κ
  ⟨{a : (K.X i).ι // w i a = k}, fun a => (K.X i).X a.1⟩

variable {K w lev}

/-- A composite of two entries between summands with the same label vanishes unless the summand
in between has that label too. -/
theorem IsFilteredLabel.comp_eq_zero (hw : K.IsFilteredLabel w lev) {i j l : ι}
    {a : (K.X i).ι} {b : (K.X j).ι} {e : (K.X l).ι} (hae : w i a = w l e)
    (hb : w j b ≠ w i a) : K.d i j a b ≫ K.d j l b e = 0 := by
  by_cases h1 : K.d i j a b = 0
  · rw [h1, zero_comp]
  by_cases h2 : K.d j l b e = 0
  · rw [h2, comp_zero]
  rcases hw i j a b h1 with e1 | e1
  · exact absurd e1.symm hb
  rcases hw j l b e h2 with e2 | e2
  · exact absurd (e2.trans hae.symm) hb
  · rw [hae] at e1
    omega

variable (K w lev)

/-- The part of `K` with label `k`: the summands with that label and the entries between them. -/
noncomputable def summandPart (hw : K.IsFilteredLabel w lev) (k : κ) :
    HomologicalComplex (Mat_ A) c where
  X := K.partObj w k
  d i j := fun a b => K.d i j a.1 b.1
  shape i j h := by
    ext a b
    change K.d i j a.1 b.1 = 0
    rw [K.shape i j h]
    rfl
  d_comp_d' i j l _ _ := by
    classical
    ext a e
    have h : (K.d i j ≫ K.d j l) a.1 e.1 = 0 := by
      rw [K.d_comp_d]
      rfl
    rw [Mat_.comp_apply] at h
    change ∑ b : (K.partObj w k j).ι, K.d i j a.1 b.1 ≫ K.d j l b.1 e.1 = 0
    rw [← h]
    refine Fintype.sum_of_injective (fun b : (K.partObj w k j).ι => b.1) Subtype.val_injective _ _
      (fun b hb => hw.comp_eq_zero (a.2.trans e.2.symm) fun hb' => hb ⟨⟨b, hb'.trans a.2⟩, rfl⟩)
      fun b => rfl

variable {K w lev}

/-- The value of a null-homotopic map in a degree, entry by entry. -/
theorem nullHomotopicMap_entry {L : HomologicalComplex (Mat_ A) c}
    (h : ∀ i j, K.X i ⟶ L.X j) (i : ι) (a : (K.X i).ι) (b : (L.X i).ι) :
    (Homotopy.nullHomotopicMap h).f i a b =
      ∑ m, K.d i (c.next i) a m ≫ h (c.next i) i m b +
        ∑ m, h i (c.prev i) a m ≫ L.d (c.prev i) i m b := by
  rw [nullHomotopicMap_f_apply, Mat_.add_apply, Mat_.comp_apply, Mat_.comp_apply]

/-- If every part of a complex of formal direct sums is contractible on a set of degrees, then
some `d h + h d - 1` is nilpotent in these degrees. -/
theorem exists_isNilpotent_of_summandPart (hw : K.IsFilteredLabel w lev) {U : Set ι}
    (hpart : ∀ k, (K.summandPart w lev hw k).IsContractibleOn U) :
    ∃ h : ∀ i j, K.X i ⟶ K.X j, ∀ i ∈ U,
      IsNilpotent (End.of ((Homotopy.nullHomotopicMap h).f i - 𝟙 (K.X i))) := by
  classical
  choose s hs using hpart
  let h : ∀ i j, K.X i ⟶ K.X j := fun i j a b =>
    if e : w j b = w i a then s (w i a) i j ⟨a, rfl⟩ ⟨b, e⟩ else 0
  have h_eq : ∀ i j a b k (ha : w i a = k) (hb : w j b = k),
      h i j a b = s k i j ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro i j a b k ha hb
    subst ha
    exact dif_pos hb
  have h_zero : ∀ i j a b, w j b ≠ w i a → h i j a b = 0 := fun i j a b e => dif_neg e
  refine ⟨h, fun i hi => ?_⟩
  obtain ⟨lo, hlo⟩ := (Finset.univ.image fun a : (K.X i).ι => -lev (w i a)).bddBelow
  obtain ⟨up, hup⟩ := (Finset.univ.image fun a : (K.X i).ι => -lev (w i a)).bddAbove
  refine isNilpotent_of_lowering _
    (fun n => keepSummands (K.X i) fun a => -lev (w i a) ≤ n)
    (a := lo - 1) (k := (up - (lo - 1)).toNat) ?_ ?_ fun n _ _ => ?_
  · ext a b
    refine if_neg fun h => ?_
    have := hlo (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    omega
  · ext a b
    refine if_pos ?_
    have := hup (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    omega
  ext a b
  rw [keepSummands_comp_apply, keepSummands_comp_apply, comp_keepSummands_apply]
  split_ifs with ha hb
  · rfl
  · refine Eq.symm ?_
    have hlt : ¬ lev (w i a) < lev (w i b) := fun hlt => hb (by omega)
    change (Homotopy.nullHomotopicMap h).f i a b - (𝟙 (K.X i) : Mat_.Hom _ _) a b = 0
    rw [nullHomotopicMap_entry, sub_eq_zero]
    by_cases hab : w i b = w i a
    · have hk := congrFun (congrFun (hs (w i a) i hi) ⟨a, rfl⟩) ⟨b, hab⟩
      replace hk := (nullHomotopicMap_entry (s (w i a)) i ⟨a, rfl⟩ ⟨b, hab⟩).symm.trans hk
      refine Eq.trans ?_ (hk.trans ?_)
      · congr 1
        · refine (Fintype.sum_of_injective (fun m : (K.partObj w (w i a) (c.next i)).ι => m.1)
            Subtype.val_injective _ _ (fun m hm => ?_) fun m => ?_).symm
          · rw [h_zero _ _ _ _ (fun e => hm ⟨⟨m, e.symm.trans hab⟩, rfl⟩), comp_zero]
          · rw [h_eq _ _ m.1 b _ m.2 hab]
            rfl
        · refine (Fintype.sum_of_injective (fun m : (K.partObj w (w i a) (c.prev i)).ι => m.1)
            Subtype.val_injective _ _ (fun m hm => ?_) fun m => ?_).symm
          · rw [h_zero _ _ _ _ (fun e => hm ⟨⟨m, e⟩, rfl⟩), zero_comp]
          · rw [h_eq _ _ a m.1 _ rfl m.2]
            rfl
      · by_cases e : a = b
        · subst e
          exact (Mat_.id_apply_self (K.partObj w (w i a) i) ⟨a, rfl⟩).trans
            (Mat_.id_apply_self (K.X i) a).symm
        · exact (Mat_.id_apply_of_ne _ _ _ fun he => e (congrArg Subtype.val he)).trans
            (Mat_.id_apply_of_ne _ _ _ e).symm
    · rw [Mat_.id_apply_of_ne _ a b fun e => hab (by rw [e])]
      have hne : ∀ j m, w j m = w i b → K.d i j a m = 0 := fun j m e => by
        by_contra h0
        rcases hw i j a m h0 with h1 | h1
        · exact hab (e.symm.trans h1.symm)
        · exact hlt (e ▸ h1)
      have hne' : ∀ j m, w j m = w i a → K.d j i m b = 0 := fun j m e => by
        by_contra h0
        rcases hw j i m b h0 with h1 | h1
        · exact hab (h1.symm.trans e)
        · exact hlt (e ▸ h1)
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro m _
        by_cases e : w (c.prev i) m = w i a
        · rw [hne' _ m e, comp_zero]
        · rw [h_zero _ _ _ _ e, zero_comp]
      · intro m _
        by_cases e : w (c.next i) m = w i b
        · rw [hne _ m e, zero_comp]
        · rw [h_zero _ _ _ _ (Ne.symm e), comp_zero]
  · rfl

/-- If every part of a complex of formal direct sums is contractible on a set of degrees closed
under successors, the complex is contractible there. -/
theorem isContractibleOn_of_summandPart (hw : K.IsFilteredLabel w lev) {U : Set ι}
    (hU : ∀ i j, c.Rel i j → i ∈ U → j ∈ U)
    (hpart : ∀ k, (K.summandPart w lev hw k).IsContractibleOn U) : K.IsContractibleOn U := by
  obtain ⟨h, hh⟩ := exists_isNilpotent_of_summandPart hw hpart
  exact .of_isNilpotent hU h hh

/-- If every part of a complex of formal direct sums is contractible on a set of degrees closed
under predecessors, the complex is contractible there. -/
theorem isContractibleOn_of_summandPart' (hw : K.IsFilteredLabel w lev) {U : Set ι}
    (hU : ∀ i j, c.Rel i j → j ∈ U → i ∈ U)
    (hpart : ∀ k, (K.summandPart w lev hw k).IsContractibleOn U) : K.IsContractibleOn U := by
  obtain ⟨h, hh⟩ := exists_isNilpotent_of_summandPart hw hpart
  exact .of_isNilpotent' hU h hh

variable (K w lev)

/-- The inclusion of the summands of label `k` in degree `i`. -/
noncomputable def partIncl (k : κ) (i : ι) : K.partObj w k i ⟶ K.X i :=
  matOfMap (fun a : (K.partObj w k i).ι => a.1) fun a => 𝟙 ((K.X i).X a.1)

/-- The projection to the summands of label `k` in degree `i`. -/
noncomputable def partProj (k : κ) (i : ι) : K.X i ⟶ K.partObj w k i :=
  matOfMapInv (N := K.X i) (M := K.partObj w k i) (fun a => a.1) fun a => 𝟙 ((K.X i).X a.1)

variable {K w lev}

/-- Composing with the inclusion of a part on the left reads off the rows of that part. -/
theorem partIncl_comp_apply {N : Mat_ A} (k : κ) (i : ι) (f : K.X i ⟶ N)
    (a : (K.partObj w k i).ι) (b : N.ι) : (K.partIncl w k i ≫ f) a b = f a.1 b := by
  rw [Mat_.comp_apply, Finset.sum_eq_single a.1]
  · exact ((congrArg (· ≫ f a.1 b) (matOfMap_apply (M := K.partObj w k i) (N := K.X i)
      (fun a => a.1) (fun a => 𝟙 _) a)).trans (Category.id_comp _))
  · intro m _ hm
    exact (congrArg (· ≫ f m b) (matOfMap_apply_of_ne (M := K.partObj w k i) (N := K.X i)
      (fun a => a.1) (fun a => 𝟙 _) a m (Ne.symm hm))).trans zero_comp
  · simp

/-- Composing with the inclusion of a part on the right gives the columns of that part. -/
theorem comp_partIncl_apply {N : Mat_ A} (k : κ) (i : ι) (f : N ⟶ K.partObj w k i)
    (a : N.ι) (b : (K.X i).ι) (e : w i b = k) :
    (f ≫ K.partIncl w k i) a b = f a ⟨b, e⟩ := by
  refine (Mat_.comp_apply _ _ a b).trans ((Finset.sum_eq_single
    (s := (Finset.univ : Finset (K.partObj w k i).ι)) (⟨b, e⟩ : (K.partObj w k i).ι) ?_ ?_).trans ?_)
  · intro m _ hm
    exact (congrArg (f a m ≫ ·) (matOfMap_apply_of_ne (M := K.partObj w k i) (N := K.X i)
      (fun a => a.1) (fun a => 𝟙 _) m b fun h => hm (Subtype.ext h))).trans comp_zero
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact (congrArg (f a ⟨b, e⟩ ≫ ·) (matOfMap_apply (M := K.partObj w k i) (N := K.X i)
      (fun a => a.1) (fun a => 𝟙 _) ⟨b, e⟩)).trans (Category.comp_id _)

/-- Composing with the inclusion of a part on the right gives nothing in the other columns. -/
theorem comp_partIncl_apply_of_ne {N : Mat_ A} (k : κ) (i : ι) (f : N ⟶ K.partObj w k i)
    (a : N.ι) (b : (K.X i).ι) (e : w i b ≠ k) : (f ≫ K.partIncl w k i) a b = 0 := by
  refine (Mat_.comp_apply _ _ a b).trans (Finset.sum_eq_zero fun m _ => ?_)
  exact (congrArg (f a m ≫ ·) (matOfMap_apply_of_ne (M := K.partObj w k i) (N := K.X i)
    (fun a => a.1) (fun a => 𝟙 _) m b fun h => e (h ▸ m.2))).trans comp_zero

/-- Composing with the projection to a part on the right reads off the columns of that part. -/
theorem comp_partProj_apply {N : Mat_ A} (k : κ) (i : ι) (f : N ⟶ K.X i)
    (a : N.ι) (b : (K.partObj w k i).ι) : (f ≫ K.partProj w k i) a b = f a b.1 := by
  rw [Mat_.comp_apply, Finset.sum_eq_single b.1]
  · exact (congrArg (f a b.1 ≫ ·) (matOfMapInv_apply (M := K.partObj w k i) (N := K.X i)
      (fun a => a.1) (fun a => 𝟙 _) b)).trans (Category.comp_id _)
  · intro m _ hm
    exact (congrArg (f a m ≫ ·) (matOfMapInv_apply_of_ne (M := K.partObj w k i) (N := K.X i)
      (fun a => a.1) (fun a => 𝟙 _) b m (Ne.symm hm))).trans comp_zero
  · simp

/-- Composing with the projection to a part on the left gives the rows of that part. -/
theorem partProj_comp_apply {N : Mat_ A} (k : κ) (i : ι) (f : K.partObj w k i ⟶ N)
    (a : (K.X i).ι) (b : N.ι) (e : w i a = k) :
    (K.partProj w k i ≫ f) a b = f ⟨a, e⟩ b := by
  refine (Mat_.comp_apply _ _ a b).trans ((Finset.sum_eq_single
    (s := (Finset.univ : Finset (K.partObj w k i).ι)) (⟨a, e⟩ : (K.partObj w k i).ι) ?_ ?_).trans ?_)
  · intro m _ hm
    exact (congrArg (· ≫ f m b) (matOfMapInv_apply_of_ne (M := K.partObj w k i) (N := K.X i)
      (fun a => a.1) (fun a => 𝟙 _) m a fun h => hm (Subtype.ext h))).trans zero_comp
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact (congrArg (· ≫ f ⟨a, e⟩ b) (matOfMapInv_apply (M := K.partObj w k i) (N := K.X i)
      (fun a => a.1) (fun a => 𝟙 _) ⟨a, e⟩)).trans (Category.id_comp _)

/-- Composing with the projection to a part on the left gives nothing in the other rows. -/
theorem partProj_comp_apply_of_ne {N : Mat_ A} (k : κ) (i : ι) (f : K.partObj w k i ⟶ N)
    (a : (K.X i).ι) (b : N.ι) (e : w i a ≠ k) : (K.partProj w k i ≫ f) a b = 0 := by
  refine (Mat_.comp_apply _ _ a b).trans (Finset.sum_eq_zero fun m _ => ?_)
  exact (congrArg (· ≫ f m b) (matOfMapInv_apply_of_ne (M := K.partObj w k i) (N := K.X i)
    (fun a => a.1) (fun a => 𝟙 _) m a fun h => e (h ▸ m.2))).trans zero_comp

variable (K w lev)

/-- A part from which no entry leaves is a subcomplex. -/
noncomputable def inclPart (hw : K.IsFilteredLabel w lev) (k : κ)
    (hk : ∀ i j a b, w i a = k → w j b ≠ k → K.d i j a b = 0) :
    K.summandPart w lev hw k ⟶ K where
  f := K.partIncl w k
  comm' i j _ := by
    classical
    ext a b
    refine (partIncl_comp_apply k i (K.d i j) a b).trans ?_
    by_cases e : w j b = k
    · exact (comp_partIncl_apply k j ((K.summandPart w lev hw k).d i j) a b e).symm
    · exact (hk i j a.1 b a.2 e).trans
        (comp_partIncl_apply_of_ne k j ((K.summandPart w lev hw k).d i j) a b e).symm

/-- A part into which no entry goes is a quotient complex. -/
noncomputable def projPart (hw : K.IsFilteredLabel w lev) (k : κ)
    (hk : ∀ i j a b, w i a ≠ k → w j b = k → K.d i j a b = 0) :
    K ⟶ K.summandPart w lev hw k where
  f := K.partProj w k
  comm' i j _ := by
    classical
    ext a b
    refine Eq.trans ?_ (comp_partProj_apply k j (K.d i j) a b).symm
    by_cases e : w i a = k
    · exact partProj_comp_apply k i ((K.summandPart w lev hw k).d i j) a b e
    · exact (partProj_comp_apply_of_ne k i ((K.summandPart w lev hw k).d i j) a b e).trans
        (hk i j a b.1 e b.2).symm

/-- The levels of the two labels when `true` marks a subcomplex and `false` the quotient. -/
def subLevel : Bool → ℤ := fun b => cond b 1 0

variable (p : ∀ i, (K.X i).ι → Bool)

/-- A labelling with two labels filters `K` when no entry leads from the summands labelled `true`
to those labelled `false`. -/
theorem isFilteredLabel_of_bool
    (hp : ∀ i j a b, p i a = true → p j b = false → K.d i j a b = 0) :
    K.IsFilteredLabel p subLevel := by
  intro i j a b h
  cases ha : p i a <;> cases hb : p j b
  · exact Or.inl rfl
  · exact Or.inr (by decide)
  · exact absurd (hp i j a b ha hb) h
  · exact Or.inl rfl

/-- The inclusion and the projection of a complex with a two-valued labelling are those of a
degreewise split extension. -/
theorem bool_part_split (i : ι) :
    K.partIncl p true i ≫ K.partProj p true i = 𝟙 _ ∧
      K.partIncl p false i ≫ K.partProj p false i = 𝟙 _ ∧
      K.partIncl p true i ≫ K.partProj p false i = 0 ∧
      K.partProj p true i ≫ K.partIncl p true i +
        K.partProj p false i ≫ K.partIncl p false i = 𝟙 (K.X i) := by
  classical
  have hincl : ∀ (k : Bool) (a : (K.partObj p k i).ι) (b : (K.X i).ι),
      K.partIncl p k i a b = (𝟙 (K.X i) : Mat_.Hom _ _) a.1 b := fun k a b => by
    by_cases e : a.1 = b
    · subst e
      exact (matOfMap_apply (M := K.partObj p k i) (N := K.X i) (fun a => a.1)
        (fun a => 𝟙 _) a).trans (Mat_.id_apply_self (K.X i) a.1).symm
    · exact (matOfMap_apply_of_ne (M := K.partObj p k i) (N := K.X i) (fun a => a.1)
        (fun a => 𝟙 _) a b e).trans (Mat_.id_apply_of_ne _ _ _ e).symm
  have hid : ∀ k, K.partIncl p k i ≫ K.partProj p k i = 𝟙 _ := fun k => by
    ext a b
    rw [comp_partProj_apply, hincl]
    by_cases e : a = b
    · subst e
      exact (Mat_.id_apply_self (K.X i) a.1).trans (Mat_.id_apply_self (K.partObj p k i) a).symm
    · exact (Mat_.id_apply_of_ne _ _ _ fun h => e (Subtype.ext h)).trans
        (Mat_.id_apply_of_ne _ _ _ e).symm
  refine ⟨hid _, hid _, ?_, ?_⟩
  · ext a b
    rw [comp_partProj_apply, hincl]
    exact Mat_.id_apply_of_ne _ _ _ fun h =>
      Bool.noConfusion (a.2.symm.trans ((congrArg (p i) h).trans b.2))
  · ext a b
    rw [Mat_.add_apply]
    rcases Bool.eq_false_or_eq_true (p i a) with ha | ha
    · exact (congrArg₂ (· + ·) (partProj_comp_apply true i (K.partIncl p true i) a b ha)
        (partProj_comp_apply_of_ne false i (K.partIncl p false i) a b (by simp [ha]))).trans
        ((add_zero _).trans (hincl true ⟨a, ha⟩ b))
    · exact (congrArg₂ (· + ·)
        (partProj_comp_apply_of_ne true i (K.partIncl p true i) a b (by simp [ha]))
        (partProj_comp_apply false i (K.partIncl p false i) a b ha)).trans
        ((zero_add _).trans (hincl false ⟨a, ha⟩ b))

/-- If the subcomplex of the summands labelled `true` is contractible, the projection to the
quotient is a homotopy equivalence. -/
theorem exists_homotopyEquiv_summandPart_false
    (hp : ∀ i j a b, p i a = true → p j b = false → K.d i j a b = 0)
    (hc : (K.summandPart p subLevel (K.isFilteredLabel_of_bool p hp) true).IsContractibleOn
      Set.univ) :
    ∃ e : HomotopyEquiv K (K.summandPart p subLevel (K.isFilteredLabel_of_bool p hp) false),
      e.hom = K.projPart p subLevel (K.isFilteredLabel_of_bool p hp) false
        (fun i j a b ha hb => hp i j a b (eq_true_of_ne_false ha) hb) := by
  obtain ⟨H⟩ := hc.nonempty_homotopy
  exact nonempty_homotopyEquiv_of_sub
    (K.inclPart p subLevel (K.isFilteredLabel_of_bool p hp) true
      fun i j a b ha hb => hp i j a b ha (eq_false_of_ne_true hb))
    _ (fun i => K.partProj p true i) (fun i => K.partIncl p false i)
    (fun i => (K.bool_part_split p i).1) (fun i => (K.bool_part_split p i).2.1)
    (fun i => (K.bool_part_split p i).2.2.1) (fun i => (K.bool_part_split p i).2.2.2) H

/-- If the quotient of the summands labelled `false` is contractible, the inclusion of the
subcomplex is a homotopy equivalence. -/
theorem exists_homotopyEquiv_summandPart_true
    (hp : ∀ i j a b, p i a = true → p j b = false → K.d i j a b = 0)
    (hc : (K.summandPart p subLevel (K.isFilteredLabel_of_bool p hp) false).IsContractibleOn
      Set.univ) :
    ∃ e : HomotopyEquiv (K.summandPart p subLevel (K.isFilteredLabel_of_bool p hp) true) K,
      e.hom = K.inclPart p subLevel (K.isFilteredLabel_of_bool p hp) true
        (fun i j a b ha hb => hp i j a b ha (eq_false_of_ne_true hb)) := by
  obtain ⟨H⟩ := hc.nonempty_homotopy
  exact nonempty_homotopyEquiv_of_quotient _
    (K.projPart p subLevel (K.isFilteredLabel_of_bool p hp) false
      fun i j a b ha hb => hp i j a b (eq_true_of_ne_false ha) hb)
    (fun i => K.partProj p true i) (fun i => K.partIncl p false i)
    (fun i => (K.bool_part_split p i).1) (fun i => (K.bool_part_split p i).2.1)
    (fun i => (K.bool_part_split p i).2.2.1) (fun i => (K.bool_part_split p i).2.2.2) H

variable {K}

/-- Two complexes of formal direct sums of any shape are isomorphic when their summands
correspond under bijections and isomorphisms compatible with the entries of the differentials. -/
noncomputable def isoOfSummandEquiv {L : HomologicalComplex (Mat_ A) c}
    (φ : ∀ i, (K.X i).ι ≃ (L.X i).ι) (u : ∀ i a, (K.X i).X a ≅ (L.X i).X (φ i a))
    (h : ∀ i j, c.Rel i j → ∀ a b,
      K.d i j a b ≫ (u j b).hom = (u i a).hom ≫ L.d i j (φ i a) (φ j b)) : K ≅ L :=
  Hom.isoOfComponents (fun i => matIsoOfEquiv (φ i) (u i)) fun i j hij => by
    ext a e
    obtain ⟨b, rfl⟩ := (φ j).surjective e
    rw [Mat_.comp_apply, Mat_.comp_apply, Finset.sum_eq_single (φ i a), Finset.sum_eq_single b]
    · rw [matIsoOfEquiv_hom_apply, matIsoOfEquiv_hom_apply]
      exact (h i j hij a b).symm
    · intro m _ hm
      rw [matIsoOfEquiv_hom_apply_of_ne _ _ _ _ fun e' => hm ((φ j).injective e'), comp_zero]
    · simp
    · intro m _ hm
      rw [matIsoOfEquiv_hom_apply_of_ne _ _ _ _ (Ne.symm hm), zero_comp]
    · simp

/-- A part of a part, for a labelling coarser than a given one, is the part with that label. -/
theorem nonempty_summandPart_summandPart_iso {K : HomologicalComplex (Mat_ A) c}
    {w : ∀ i, (K.X i).ι → κ} {lev : κ → ℤ} (hw : K.IsFilteredLabel w lev) (q : κ → Bool)
    (hq : K.IsFilteredLabel (fun i a => q (w i a)) subLevel) (k : κ) (v : Bool) (hk : q k = v) :
    ∃ hw' : (K.summandPart (fun i a => q (w i a)) subLevel hq v).IsFilteredLabel
        (fun i a => w i a.1) lev,
      Nonempty ((K.summandPart (fun i a => q (w i a)) subLevel hq v).summandPart
        (fun i a => w i a.1) lev hw' k ≅ K.summandPart w lev hw k) := by
  refine ⟨fun i j a b h => hw i j a.1 b.1 h, ⟨isoOfSummandEquiv
    (fun i => Equiv.subtypeSubtypeEquivSubtype (p := fun a : (K.X i).ι => q (w i a) = v)
      (q := fun a => w i a = k) fun {a} (h : w i a = k) => by rw [h, hk])
    (fun i a => Iso.refl _) fun i j _ a b => ?_⟩⟩
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A part for a coarser labelling is contractible on a set closed under successors, or under
predecessors, when the parts with the labels in it are. -/
theorem isContractibleOn_summandPart_of_parts {K : HomologicalComplex (Mat_ A) c}
    {w : ∀ i, (K.X i).ι → κ} {lev : κ → ℤ} (hw : K.IsFilteredLabel w lev) (q : κ → Bool)
    (hq : K.IsFilteredLabel (fun i a => q (w i a)) subLevel) (v : Bool) {U : Set ι}
    (hU : (∀ i j, c.Rel i j → i ∈ U → j ∈ U) ∨ ∀ i j, c.Rel i j → j ∈ U → i ∈ U)
    (h : ∀ k, q k = v → (K.summandPart w lev hw k).IsContractibleOn U) :
    (K.summandPart (fun i a => q (w i a)) subLevel hq v).IsContractibleOn U := by
  have hw' : (K.summandPart (fun i a => q (w i a)) subLevel hq v).IsFilteredLabel
      (fun i a => w i a.1) lev := fun i j a b h' => hw i j a.1 b.1 h'
  have hparts : ∀ k, ((K.summandPart (fun i a => q (w i a)) subLevel hq v).summandPart
      (fun i a => w i a.1) lev hw' k).IsContractibleOn U := fun k => by
    by_cases hk : q k = v
    · obtain ⟨_, ⟨e⟩⟩ := nonempty_summandPart_summandPart_iso hw q hq k v hk
      exact (h k hk).of_homotopyEquiv (HomotopyEquiv.ofIso e.symm)
    · refine ⟨0, fun i _ => ?_⟩
      ext a
      exact absurd ((congrArg q a.2).symm.trans a.1.2) hk
  rcases hU with hU | hU
  · exact isContractibleOn_of_summandPart hw' hU hparts
  · exact isContractibleOn_of_summandPart' hw' hU hparts

end HomologicalComplex
