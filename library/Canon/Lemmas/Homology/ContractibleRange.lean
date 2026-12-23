/-
Complexes whose identity is null-homotopic on a range of degrees.
-/
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.Opposite
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.CategoryTheory.Preadditive.Basic
import Mathlib.CategoryTheory.Preadditive.Opposite
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Contractibility on a range of degrees

Let `K` be a complex in a preadditive category and `U` a set of degrees that is closed under
taking successors.  `HomologicalComplex.IsContractibleOn K U` says that the identity of `K` is
of the form `d h + h d` in the degrees of `U`.

* `HomologicalComplex.IsContractibleOn.of_isIso`: it is enough that `d h + h d` is invertible in
  the degrees of `U`, for instance that it differs from the identity by a nilpotent endomorphism.
  So a filtered complex whose layers are contractible on `U` is contractible on `U`, no
  projection or differential between the layers entering the argument.
* `HomologicalComplex.isNilpotent_of_lowering`: an endomorphism lowering a bounded filtration is
  nilpotent, which is how the previous criterion is applied.
* `HomologicalComplex.IsContractibleOn.of_isIso'`: the same for sets closed under predecessors.
* `CochainComplex.isContractibleOn_univ_of_windows`, `ChainComplex.isContractibleOn_univ_of_windows`:
  contractibility in all windows `≥ m` of a complex that vanishes in large degrees gives
  contractibility.
* `HomologicalComplex.IsContractibleOn.of_homotopyEquiv`: the property only depends on the
  homotopy type.
* `HomologicalComplex.exists_homotopyEquiv_isZero_step`: if `K` is zero on `U` but in the last
  degree `t`, and is contractible there, then it is homotopy equivalent to a complex which is zero
  on all of `U`; the object in degree `t` reappears two steps earlier.
* `CochainComplex.exists_homotopyEquiv_isZero_of_isContractibleOn`: a bounded above complex that
  is contractible in degrees `≥ m` is homotopy equivalent to a complex which is zero there; the
  corresponding statements for chain complexes are in the namespace `ChainComplex`.
* `HomologicalComplex.nonempty_homotopyEquiv_of_sub`,
  `HomologicalComplex.nonempty_homotopyEquiv_of_quotient`: in a degreewise split extension of
  complexes with a contractible term, the map between the other two is a homotopy equivalence.
-/

open CategoryTheory Limits Opposite

namespace HomologicalComplex

variable {ι : Type*} {C : Type*} [Category C] [Preadditive C] {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- The identity of `K` is of the form `d h + h d` in every degree of the set `U`. -/
def IsContractibleOn (K : HomologicalComplex C c) (U : Set ι) : Prop :=
  ∃ h : ∀ i j, K.X i ⟶ K.X j, ∀ i ∈ U, (Homotopy.nullHomotopicMap h).f i = 𝟙 (K.X i)

/-- The value of a null-homotopic map in a degree. -/
theorem nullHomotopicMap_f_apply (h : ∀ i j, K.X i ⟶ L.X j) (i : ι) :
    (Homotopy.nullHomotopicMap h).f i =
      K.d i (c.next i) ≫ h (c.next i) i + h i (c.prev i) ≫ L.d (c.prev i) i :=
  rfl

/-- A complex contractible on a set of degrees is contractible on any smaller set. -/
theorem IsContractibleOn.mono {U V : Set ι} (h : K.IsContractibleOn U) (hVU : V ⊆ U) :
    K.IsContractibleOn V := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, fun i hi => hs i (hVU hi)⟩

/-- A complex is contractible on any set of degrees in which its objects are zero. -/
theorem IsContractibleOn.of_isZero {U : Set ι} (h : ∀ i ∈ U, IsZero (K.X i)) :
    K.IsContractibleOn U :=
  ⟨0, fun i hi => (h i hi).eq_of_src _ _⟩

/-- If `d h + h d` is invertible in the degrees of a set closed under successors, the identity is
null-homotopic there: the inverses commute with the differentials. -/
theorem IsContractibleOn.of_isIso {U : Set ι} (hU : ∀ i j, c.Rel i j → i ∈ U → j ∈ U)
    (h : ∀ i j, K.X i ⟶ K.X j)
    (hiso : ∀ i ∈ U, IsIso ((Homotopy.nullHomotopicMap h).f i)) :
    K.IsContractibleOn U := by
  classical
  let u := Homotopy.nullHomotopicMap h
  let h' : ∀ i j, K.X i ⟶ K.X j := fun i j =>
    if hi : i ∈ U then (haveI := hiso i hi; inv (u.f i)) ≫ h i j else 0
  refine ⟨h', fun i hi => ?_⟩
  have := hiso i hi
  have h1 : K.d i (c.next i) ≫ h' (c.next i) i =
      inv (u.f i) ≫ K.d i (c.next i) ≫ h (c.next i) i := by
    by_cases hr : c.Rel i (c.next i)
    · have hn := hU _ _ hr hi
      have := hiso _ hn
      have e : inv (u.f i) ≫ K.d i (c.next i) = K.d i (c.next i) ≫ inv (u.f (c.next i)) := by
        rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
        exact (u.comm _ _).symm
      simp only [h', dif_pos hn]
      rw [← Category.assoc, ← e, Category.assoc]
    · rw [K.shape _ _ hr]
      simp
  rw [nullHomotopicMap_f_apply, h1]
  simp only [h', dif_pos hi, Category.assoc]
  rw [← Preadditive.comp_add, ← nullHomotopicMap_f_apply]
  exact IsIso.inv_hom_id _

/-- If `d h + h d - 1` is nilpotent in the degrees of a set closed under successors, the identity
is null-homotopic there. -/
theorem IsContractibleOn.of_isNilpotent {U : Set ι} (hU : ∀ i j, c.Rel i j → i ∈ U → j ∈ U)
    (h : ∀ i j, K.X i ⟶ K.X j)
    (hnil : ∀ i ∈ U,
      IsNilpotent (End.of ((Homotopy.nullHomotopicMap h).f i - 𝟙 (K.X i)))) :
    K.IsContractibleOn U := by
  refine .of_isIso hU h fun i hi => ?_
  rw [← isUnit_iff_isIso]
  have h1 := (hnil i hi).isUnit_one_add
  have e : End.of ((Homotopy.nullHomotopicMap h).f i) =
      1 + End.of ((Homotopy.nullHomotopicMap h).f i - 𝟙 (K.X i)) :=
    (add_sub_cancel (𝟙 (K.X i)) ((Homotopy.nullHomotopicMap h).f i)).symm
  rw [← e] at h1
  exact h1

/-- The opposite of a complex that is contractible on a set of degrees is contractible there. -/
theorem IsContractibleOn.op {U : Set ι} (h : K.IsContractibleOn U) :
    K.op.IsContractibleOn U := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun i j => (s j i).op, fun i hi => ?_⟩
  have e := congrArg Quiver.Hom.op (hs i hi)
  rw [nullHomotopicMap_f_apply] at e
  rw [op_add, op_comp, op_comp, op_id, add_comm] at e
  exact e

/-- A complex whose opposite is contractible on a set of degrees is contractible there. -/
theorem IsContractibleOn.of_op {U : Set ι} (h : K.op.IsContractibleOn U) :
    K.IsContractibleOn U := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun i j => (s j i).unop, fun i hi => ?_⟩
  have e := congrArg Quiver.Hom.unop (hs i hi)
  rw [nullHomotopicMap_f_apply] at e
  rw [unop_add, unop_comp, unop_comp, add_comm] at e
  exact e

/-- If `d h + h d` is invertible in the degrees of a set closed under predecessors, the identity
is null-homotopic there. -/
theorem IsContractibleOn.of_isIso' {U : Set ι} (hU : ∀ i j, c.Rel i j → j ∈ U → i ∈ U)
    (h : ∀ i j, K.X i ⟶ K.X j)
    (hiso : ∀ i ∈ U, IsIso ((Homotopy.nullHomotopicMap h).f i)) :
    K.IsContractibleOn U := by
  refine .of_op (.of_isIso (fun i j hij hi => hU j i hij hi) (fun i j => (h j i).op) fun i hi => ?_)
  have := hiso i hi
  have e : (Homotopy.nullHomotopicMap (C := K.op) (D := K.op) fun i j => (h j i).op).f i =
      ((Homotopy.nullHomotopicMap h).f i).op := by
    rw [nullHomotopicMap_f_apply h, op_add, op_comp, op_comp]
    exact add_comm _ _
  rw [e]
  exact isIso_op _

/-- If `d h + h d - 1` is nilpotent in the degrees of a set closed under predecessors, the
identity is null-homotopic there. -/
theorem IsContractibleOn.of_isNilpotent' {U : Set ι} (hU : ∀ i j, c.Rel i j → j ∈ U → i ∈ U)
    (h : ∀ i j, K.X i ⟶ K.X j)
    (hnil : ∀ i ∈ U,
      IsNilpotent (End.of ((Homotopy.nullHomotopicMap h).f i - 𝟙 (K.X i)))) :
    K.IsContractibleOn U := by
  refine .of_isIso' hU h fun i hi => ?_
  rw [← isUnit_iff_isIso]
  have h1 := (hnil i hi).isUnit_one_add
  have e : End.of ((Homotopy.nullHomotopicMap h).f i) =
      1 + End.of ((Homotopy.nullHomotopicMap h).f i - 𝟙 (K.X i)) :=
    (add_sub_cancel (𝟙 (K.X i)) ((Homotopy.nullHomotopicMap h).f i)).symm
  rw [← e] at h1
  exact h1

/-- Extending a contraction by one degree: if `K` is contractible on `U ∪ {t}`, and the
successors of `t` lie in `U`, which is closed under successors and does not contain `t`, a
contraction on `U` extends to one on `U ∪ {t}` with the same values out of the degrees of `U`. -/
theorem exists_extend_contraction {U : Set ι} {t : ι} (htU : t ∉ U)
    (hU : ∀ i j, c.Rel i j → i ∈ U → j ∈ U) (ht : ∀ j, c.Rel t j → j ∈ U)
    (hc : K.IsContractibleOn (insert t U)) (h : ∀ i j, K.X i ⟶ K.X j)
    (hh : ∀ i ∈ U, (Homotopy.nullHomotopicMap h).f i = 𝟙 (K.X i)) :
    ∃ h' : ∀ i j, K.X i ⟶ K.X j, (∀ i ∈ U, ∀ j, h' i j = h i j) ∧
      ∀ i ∈ insert t U, (Homotopy.nullHomotopicMap h').f i = 𝟙 (K.X i) := by
  classical
  obtain ⟨s, hs⟩ := hc
  let e : K.X t ⟶ K.X t := 𝟙 _ - K.d t (c.next t) ≫ h (c.next t) t
  let h' : ∀ i j, K.X i ⟶ K.X j := fun i j =>
    if hi : i = t then eqToHom (by rw [hi]) ≫ e ≫ s t j else h i j
  have hU' : ∀ i ∈ U, ∀ j, h' i j = h i j := fun i hi j => dif_neg fun e' : i = t => htU (e' ▸ hi)
  have htt : ∀ j, h' t j = e ≫ s t j := fun j => by simp [h']
  refine ⟨h', hU', ?_⟩
  have hdn : ∀ i, (c.Rel i (c.next i) → c.next i ∈ U) →
      K.d i (c.next i) ≫ h' (c.next i) i = K.d i (c.next i) ≫ h (c.next i) i := fun i hi => by
    by_cases hr : c.Rel i (c.next i)
    · rw [hU' _ (hi hr)]
    · rw [K.shape _ _ hr]
      simp
  rintro i (rfl | hi)
  · rw [nullHomotopicMap_f_apply, hdn i (ht _), htt]
    have he : e ≫ K.d i (c.next i) = 0 := by
      by_cases hr : c.Rel i (c.next i)
      · have h1 := congrArg (K.d i (c.next i) ≫ ·) (hh _ (ht _ hr))
        simp only [nullHomotopicMap_f_apply, Preadditive.comp_add, d_comp_d_assoc, zero_comp,
          zero_add, Category.comp_id] at h1
        have hp : c.prev (c.next i) = i := c.prev_eq' hr
        have h1' : K.d i (c.next i) ≫ h (c.next i) i ≫ K.d i (c.next i) = K.d i (c.next i) := by
          convert h1 using 4 <;> rw [hp]
        simp [e, Preadditive.sub_comp, h1']
      · rw [K.shape _ _ hr, comp_zero]
    have h2 : e ≫ (Homotopy.nullHomotopicMap s).f i = e := by
      rw [hs i (Set.mem_insert _ _), Category.comp_id]
    rw [nullHomotopicMap_f_apply, Preadditive.comp_add, ← Category.assoc, he, zero_comp,
      zero_add] at h2
    rw [Category.assoc, h2]
    simp [e]
  · rw [nullHomotopicMap_f_apply, hdn i fun hr => hU _ _ hr hi, hU' i hi,
      ← nullHomotopicMap_f_apply, hh i hi]

/-- Contractibility in every finite stage of an exhaustion gives contractibility: let `σ k`
(`k : ℕ`) be the degrees outside a set `U` of degrees in which `K` is zero, with the successors
of `σ k` among `U` and the `σ l`, `l < k`.  If `K` is contractible on each finite stage, it is
contractible in all degrees. -/
theorem isContractibleOn_univ_of_exhaustion {U : Set ι} (σ : ℕ → ι) (hinj : Function.Injective σ)
    (hdisj : ∀ k, σ k ∉ U) (hcov : ∀ i, i ∈ U ∨ ∃ k, σ k = i)
    (hU : ∀ i j, c.Rel i j → i ∈ U → j ∈ U)
    (hσ : ∀ k j, c.Rel (σ k) j → j ∈ U ∪ σ '' {l | l < k})
    (hK : ∀ i ∈ U, IsZero (K.X i))
    (hc : ∀ k, K.IsContractibleOn (σ '' {l | l < k})) : K.IsContractibleOn Set.univ := by
  classical
  let V : ℕ → Set ι := fun k => U ∪ σ '' {l | l < k}
  have hcl : ∀ k i j, c.Rel i j → i ∈ V k → j ∈ V k := by
    rintro k i j hij (hi | ⟨l, hl, rfl⟩)
    · exact Or.inl (hU i j hij hi)
    · rcases hσ l j hij with hj | ⟨m, hm, rfl⟩
      · exact Or.inl hj
      · exact Or.inr ⟨m, Nat.lt_trans (hm : m < l) hl, rfl⟩
  have hVc : ∀ k, K.IsContractibleOn (V k) := by
    intro k
    obtain ⟨s, hs⟩ := hc k
    exact ⟨s, fun i hi => hi.elim (fun hi => (hK i hi).eq_of_src _ _) (hs i)⟩
  have hV : ∀ k, insert (σ k) (V k) = V (k + 1) := by
    intro k
    ext i
    constructor
    · rintro (rfl | hi | ⟨l, hl, rfl⟩)
      · exact Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩
      · exact Or.inl hi
      · exact Or.inr ⟨l, Nat.lt_succ_of_lt hl, rfl⟩
    · rintro (hi | ⟨l, hl, rfl⟩)
      · exact Or.inr (Or.inl hi)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
        · exact Or.inr (Or.inr ⟨l, hl, rfl⟩)
        · exact Or.inl rfl
  have step : ∀ k (h : ∀ i j, K.X i ⟶ K.X j), ∃ h' : ∀ i j, K.X i ⟶ K.X j,
      (∀ i ∈ V k, (Homotopy.nullHomotopicMap h).f i = 𝟙 (K.X i)) →
      (∀ i ∈ V k, ∀ j, h' i j = h i j) ∧
        ∀ i ∈ V (k + 1), (Homotopy.nullHomotopicMap h').f i = 𝟙 (K.X i) := by
    intro k h
    by_cases hh : ∀ i ∈ V k, (Homotopy.nullHomotopicMap h).f i = 𝟙 (K.X i)
    · have hk : σ k ∉ V k := by
        rintro (hi | ⟨l, hl, he⟩)
        · exact hdisj k hi
        · exact absurd (hinj he) (Nat.ne_of_lt hl)
      obtain ⟨h', h1, h2⟩ := exists_extend_contraction hk (hcl k) (hσ k)
        (by rw [hV]; exact hVc (k + 1)) h hh
      exact ⟨h', fun _ => ⟨h1, by rw [← hV]; exact h2⟩⟩
    · exact ⟨h, fun hh' => absurd hh' hh⟩
  choose next hnext using step
  let H : ℕ → ∀ i j, K.X i ⟶ K.X j := fun k => Nat.rec (0 : ∀ i j, K.X i ⟶ K.X j) next k
  have hH : ∀ k, ∀ i ∈ V k, (Homotopy.nullHomotopicMap (H k)).f i = 𝟙 (K.X i) := by
    intro k
    induction k with
    | zero =>
      rintro i (hi | ⟨l, hl, rfl⟩)
      · exact (hK i hi).eq_of_src _ _
      · exact absurd hl (Nat.not_lt_zero l)
    | succ k ih => exact (hnext k (H k) ih).2
  have hstab : ∀ k l, k ≤ l → ∀ i ∈ V k, ∀ j, H l i j = H k i j := by
    intro k l hkl i hi j
    induction hkl with
    | refl => rfl
    | @step l hkl ih =>
      have hil : i ∈ V l := hi.imp (fun h => h) fun ⟨m, hm, e⟩ => ⟨m, Nat.lt_of_lt_of_le (hm : m < k) hkl, e⟩
      exact ((hnext l (H l) (hH l)).1 i hil j).trans ih
  have hpos : ∀ i, ∃ k, i ∈ V k := fun i => (hcov i).elim (fun hi => ⟨0, Or.inl hi⟩)
    fun ⟨k, hk⟩ => ⟨k + 1, Or.inr ⟨k, Nat.lt_succ_self k, hk⟩⟩
  choose pos hpos using hpos
  refine ⟨fun i j => H (pos i) i j, fun i _ => ?_⟩
  rw [nullHomotopicMap_f_apply]
  by_cases hr : c.Rel i (c.next i)
  · have hn : c.next i ∈ V (pos i) := hcl _ _ _ hr (hpos i)
    rw [← hstab _ _ (le_max_left (pos (c.next i)) (pos i)) _ (hpos _),
      hstab _ _ (le_max_right (pos (c.next i)) (pos i)) _ hn, ← nullHomotopicMap_f_apply,
      hH _ i (hpos i)]
  · have h := hH _ i (hpos i)
    rw [nullHomotopicMap_f_apply] at h
    rw [K.shape _ _ hr, zero_comp] at h ⊢
    exact h

/-- An endomorphism `f` of an object `X` is nilpotent if it lowers a bounded filtration of `X`,
given by endomorphisms `q n` (the projection to the part of level at most `n`), by one step: the
first member of the filtration is `0`, the last is `1`, and `f` maps the part of level `n` into the
part of level `n - 1`. -/
theorem isNilpotent_of_lowering {X : C} (f : X ⟶ X) (q : ℤ → (X ⟶ X)) {a : ℤ} {k : ℕ}
    (ha : q a = 0) (hk : q (a + k) = 𝟙 X)
    (hf : ∀ n, a < n → n ≤ a + k → q n ≫ f ≫ q (n - 1) = q n ≫ f) :
    IsNilpotent (End.of f) := by
  refine ⟨k, ?_⟩
  suffices H : ∀ l : ℕ, l ≤ k → End.asHom (End.of f ^ l) =
      End.asHom (End.of f ^ l) ≫ q (a + k - l) by
    have h := H k le_rfl
    rwa [add_sub_cancel_right, ha, Limits.comp_zero] at h
  intro l hl
  induction l with
  | zero =>
    rw [pow_zero, Nat.cast_zero, sub_zero, hk]
    exact (Category.comp_id _).symm
  | succ l ih =>
    have h := ih (Nat.le_of_succ_le hl)
    rw [pow_succ']
    change End.asHom (End.of f ^ l) ≫ f = (End.asHom (End.of f ^ l) ≫ f) ≫ _
    rw [h, Category.assoc, Category.assoc,
      show a + k - (l + 1 : ℕ) = a + k - l - 1 by push_cast; ring,
      Category.assoc, hf _ (by omega) (by omega)]

/-- A complex contractible in every degree is null-homotopic. -/
theorem IsContractibleOn.nonempty_homotopy (h : K.IsContractibleOn Set.univ) :
    Nonempty (Homotopy (𝟙 K) 0) := by
  classical
  obtain ⟨s, hs⟩ := h
  refine ⟨(Homotopy.ofEq ?_).trans
    (Homotopy.nullHomotopy' fun i j _ => s i j)⟩
  ext i
  rw [id_f, ← hs i trivial, Homotopy.nullHomotopicMap', nullHomotopicMap_f_apply,
    nullHomotopicMap_f_apply]
  congr 1
  · by_cases hr : c.Rel i (c.next i)
    · rw [dif_pos hr]
    · rw [K.shape _ _ hr]
      simp
  · by_cases hr : c.Rel (c.prev i) i
    · rw [dif_pos hr]
    · rw [K.shape _ _ hr]
      simp

/-- A complex with null-homotopic identity is contractible on every set of degrees. -/
theorem IsContractibleOn.of_homotopy (H : Homotopy (𝟙 K) 0) (U : Set ι) :
    K.IsContractibleOn U :=
  ⟨H.hom, fun i _ => by
    have h := (H.comm i).symm
    rw [zero_f, add_zero, id_f] at h
    exact h⟩

/-- Being contractible on a set of degrees is invariant under homotopy equivalence. -/
theorem IsContractibleOn.of_homotopyEquiv {U : Set ι} (h : K.IsContractibleOn U)
    (e : HomotopyEquiv K L) : L.IsContractibleOn U := by
  obtain ⟨s, hs⟩ := h
  refine ⟨(fun i j => e.inv.f i ≫ s i j ≫ e.hom.f j) - e.homotopyInvHomId.hom, fun i hi => ?_⟩
  have h1 : (Homotopy.nullHomotopicMap fun i j => e.inv.f i ≫ s i j ≫ e.hom.f j).f i =
      e.inv.f i ≫ e.hom.f i := by
    rw [← Homotopy.comp_nullHomotopicMap e.inv fun i j => s i j ≫ e.hom.f j,
      ← Homotopy.nullHomotopicMap_comp, comp_f, comp_f, hs i hi, Category.id_comp]
  have h2 := e.homotopyInvHomId.comm i
  simp only [comp_f, id_f] at h2
  simp only [Homotopy.nullHomotopicMap, map_sub] at h1 ⊢
  rw [sub_add_sub_comm, h1, h2, add_sub_cancel_left]

open scoped Classical in
/-- Removing the last degree: let `U` be closed under successors, let `r → s → t` be consecutive
degrees with `t` in `U` and `r`, `s` outside, and let `K` be zero on `U` but possibly in degree
`t`.  If `K` is contractible on `U`, it is homotopy equivalent to a complex that is zero on `U`,
which is `K` outside `U` but in degree `r`, where it is `K r ⊕ K t`. -/
theorem exists_homotopyEquiv_isZero_step [HasZeroObject C] [HasBinaryBiproducts C] {U : Set ι}
    (hU : ∀ i j, c.Rel i j → i ∈ U → j ∈ U) {r s t : ι} (hrs : c.Rel r s) (hst : c.Rel s t)
    (hr : r ∉ U) (hs : s ∉ U) (ht : t ∈ U) (hK : ∀ i ∈ U, i ≠ t → IsZero (K.X i))
    (hc : K.IsContractibleOn U) :
    ∃ X : HomologicalComplex C c, (∀ i ∈ U, IsZero (X.X i)) ∧
      (∀ i, IsZero (K.X i) → i ≠ r → IsZero (X.X i)) ∧ Nonempty (HomotopyEquiv K X) := by
  obtain ⟨k, hk⟩ := hc
  -- the last differential vanishes, so `k` splits the one before
  have hd : ∀ i, K.d t i = 0 := by
    intro i
    by_cases h : c.Rel t i
    · by_cases hit : i = t
      · subst hit
        rw [c.prev_eq h hst] at ht
        exact absurd ht hs
      · exact (hK i (hU _ _ h ht) hit).eq_of_tgt _ _
    · exact K.shape _ _ h
  have hkd : k t s ≫ K.d s t = 𝟙 (K.X t) := by
    have := hk t ht
    rw [nullHomotopicMap_f_apply, hd, c.prev_eq' hst] at this
    simpa using this
  -- the objects of the new complex, with their two pieces
  have split : ∀ i, ∃ (X : C) (a : X ⟶ K.X i) (a' : K.X i ⟶ X) (b : X ⟶ K.X t) (b' : K.X t ⟶ X),
      (a' ≫ a = if i ∈ U then 0 else 𝟙 _) ∧ (b' ≫ b = if i = r then 𝟙 _ else 0) ∧
      a' ≫ b = 0 ∧ b' ≫ a = 0 ∧ a ≫ a' + b ≫ b' = 𝟙 X ∧ (i ∈ U → IsZero X) ∧
      (IsZero (K.X i) → i ≠ r → IsZero X) := by
    intro i
    by_cases hi : i ∈ U
    · have hir : i ≠ r := fun e => hr (e ▸ hi)
      obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
      refine ⟨Z, 0, 0, 0, 0, ?_⟩
      simp [hi, hir, hZ.eq_of_src (𝟙 Z) 0, hZ]
    · by_cases hir : i = r
      · refine ⟨K.X i ⊞ K.X t, biprod.fst, biprod.inl, biprod.snd, biprod.inr, ?_⟩
        simp only [if_neg hi, if_pos hir]
        exact ⟨biprod.inl_fst, biprod.inr_snd, biprod.inl_snd, biprod.inr_fst, biprod.total,
          fun h => absurd h hi, fun _ h => absurd hir h⟩
      · refine ⟨K.X i, 𝟙 _, 𝟙 _, 0, 0, ?_⟩
        simp [hi, hir]
  choose Xo a a' b b' ha hb hab hba htot hzero hzero' using split
  have a'_eq : ∀ i, a' i = if i ∈ U then 0 else a' i := by
    intro i
    split_ifs with hi
    · exact (hzero i hi).eq_of_tgt _ _
    · rfl
  -- the new differential
  let δ : ∀ i j, Xo i ⟶ Xo j := fun i j =>
    a i ≫ K.d i j ≫ a' j + if c.Rel i j then b i ≫ k t j ≫ a' j else 0
  have hb0 : ∀ i, i ≠ r → b i = 0 := by
    intro i hi
    have h1 : (a i ≫ a' i + b i ≫ b' i) ≫ b i = b i := by rw [htot, Category.id_comp]
    rw [Preadditive.add_comp, Category.assoc, Category.assoc, hab, hb, if_neg hi] at h1
    simpa using h1.symm
  have hb'0 : ∀ i, i ≠ r → b' i = 0 := by
    intro i hi
    have h1 : b' i ≫ (a i ≫ a' i + b i ≫ b' i) = b' i := by rw [htot, Category.comp_id]
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, hba, hb, if_neg hi] at h1
    simpa using h1.symm
  let X : HomologicalComplex C c :=
    { X := Xo
      d := δ
      shape := fun i j hij => by simp [δ, hij]
      d_comp_d' := fun i j l hij hjl => by
        have hjr : (if c.Rel j l then b j ≫ k t l ≫ a' l else 0) = if j = r then
            b j ≫ k t l ≫ a' l else 0 := by
          rw [if_pos hjl]
          split_ifs with hj
          · rfl
          · simp [hb0 j hj]
        simp only [δ, if_pos hij, hjr, Preadditive.add_comp, Preadditive.comp_add,
          Category.assoc]
        rw [reassoc_of% (ha j)]
        by_cases hj : j = r
        · subst hj
          obtain rfl : l = s := c.next_eq hjl hrs
          have hij' : i ≠ j := fun e => by
            subst e
            have hil : i = l := c.next_eq hij hrs
            exact hr (c.next_eq (hil ▸ hij : c.Rel l i) hst ▸ ht)
          simp [hr, hb0 i hij', reassoc_of% (hab j)]
        · simp only [if_neg hj, comp_zero, add_zero]
          by_cases hjU : j ∈ U
          · simp [hjU]
          · simp only [if_neg hjU, Category.id_comp]
            by_cases hi : i = r
            · subst hi
              obtain rfl : j = s := c.next_eq hij hrs
              obtain rfl : l = t := c.next_eq hjl hst
              simp [a'_eq l, ht]
            · simp [hb0 i hi] }
  refine ⟨X, hzero, hzero', ⟨?_⟩⟩
  -- the projection killing the last degree
  let P : ∀ i, K.X i ⟶ K.X i := fun i => K.d i t ≫ k t i
  have hP : ∀ i, i ≠ s → P i = 0 := fun i hi => by
    simp [P, K.shape i t fun h => hi (c.prev_eq h hst)]
  refine
    { hom := ⟨fun i => (𝟙 _ - P i) ≫ a' i, ?comm⟩
      inv := ⟨fun i => a i ≫ (𝟙 _ - P i), ?comm'⟩
      homotopyHomInvId := ?h1
      homotopyInvHomId := ?h2 }
  case comm =>
    intro i j hij
    have e : (if c.Rel i j then b i ≫ k t j ≫ a' j else 0) = b i ≫ k t j ≫ a' j := if_pos hij
    change ((𝟙 _ - P i) ≫ a' i) ≫ δ i j = K.d i j ≫ (𝟙 _ - P j) ≫ a' j
    simp only [δ, e, Preadditive.comp_add, Category.assoc, reassoc_of% (hab i), zero_comp,
      comp_zero, add_zero, reassoc_of% (ha i)]
    have hdP : K.d i j ≫ P j = 0 := by simp [P]
    rw [← Category.assoc (K.d i j), Preadditive.comp_sub, hdP, sub_zero, Category.comp_id]
    by_cases hi : i ∈ U
    · simp [hi, a'_eq j, hU i j hij hi]
    · simp only [if_neg hi, Category.id_comp]
      by_cases his : i = s
      · subst his
        obtain rfl : j = t := c.next_eq hij hst
        simp [a'_eq j, ht]
      · simp [hP i his]
  case comm' =>
    intro i j hij
    have e : (if c.Rel i j then b i ≫ k t j ≫ a' j else 0) = b i ≫ k t j ≫ a' j := if_pos hij
    change (a i ≫ (𝟙 _ - P i)) ≫ K.d i j = δ i j ≫ a j ≫ (𝟙 _ - P j)
    simp only [δ, e, Preadditive.add_comp, Category.assoc, reassoc_of% (ha j)]
    by_cases hj : j ∈ U
    · simp only [if_pos hj, zero_comp, comp_zero, add_zero]
      by_cases hjt : j = t
      · subst hjt
        obtain rfl : i = s := c.prev_eq hij hst
        simp [P, Preadditive.sub_comp, hkd]
      · simp [(hK j hj hjt).eq_of_tgt (K.d i j) 0]
    · simp only [if_neg hj, Category.id_comp]
      have hi : i ≠ s := fun e => by subst e; exact hj ((c.next_eq hij hst) ▸ ht)
      rw [hP i hi, sub_zero, Category.id_comp]
      have hdP : K.d i j ≫ (𝟙 _ - P j) = K.d i j := by simp [P, Preadditive.comp_sub]
      rw [hdP]
      by_cases hir : i = r
      · subst hir
        obtain rfl : j = s := c.next_eq hij hrs
        simp [P, Preadditive.comp_sub, reassoc_of% hkd]
      · simp [hb0 i hir]
  case h1 =>
    refine
      { hom := fun i j => if i = t then (if c.Rel j i then -k i j else 0) else 0
        zero := fun i j h => by simp [h]
        comm := fun i => ?_ }
    simp only [comp_f, id_f]
    have hP2 : P i ≫ P i = P i := by
      by_cases hi : i = s
      · subst hi
        simp [P, reassoc_of% hkd]
      · simp [hP i hi]
    rw [Category.assoc, reassoc_of% (ha i)]
    have hdn : dNext i (fun i j => if i = t then (if c.Rel j i then -k i j else 0) else
        (0 : K.X i ⟶ K.X j)) = -P i := by
      by_cases hi : c.Rel i t
      · obtain rfl : i = s := c.prev_eq hi hst
        simp [dNext_eq _ hi, hi, P]
      · have hn : c.next i ≠ t ∨ ¬ c.Rel i (c.next i) :=
          or_iff_not_imp_right.mpr fun h e => hi (e ▸ not_not.mp h)
        rw [show P i = 0 by simp [P, K.shape i t hi], neg_zero]
        rcases hn with hn | hn
        · simp [dNext, hn]
        · exact dNext_eq_zero _ _ hn
    have hpr : prevD i (fun i j => if i = t then (if c.Rel j i then -k i j else 0) else
        (0 : K.X i ⟶ K.X j)) = if i = t then -𝟙 _ else 0 := by
      by_cases hi : i = t
      · subst hi
        simp [prevD_eq _ hst, hst, hkd]
      · simp [prevD, hi]
    rw [hdn, hpr]
    by_cases hi : i ∈ U
    · rw [if_pos hi]
      by_cases hit : i = t
      · subst hit
        simp [hP i (fun e => hs (e ▸ hi))]
      · exact (hK i hi hit).eq_of_src _ _
    · rw [if_neg hi, if_neg fun e : i = t => hi (e ▸ ht)]
      simp [Preadditive.sub_comp, Preadditive.comp_sub, hP2]
      abel
  case h2 =>
    refine
      { hom := fun i j => if c.Rel j i then -(a i ≫ K.d i t ≫ b' j) else 0
        zero := fun i j h => if_neg h
        comm := fun i => ?_ }
    simp only [comp_f, id_f]
    have hP2 : P i ≫ P i = P i := by
      by_cases hi : i = s
      · subst hi
        simp [P, reassoc_of% hkd]
      · simp [hP i hi]
    have hid : (a i ≫ (𝟙 _ - P i)) ≫ (𝟙 _ - P i) ≫ a' i = a i ≫ a' i - a i ≫ P i ≫ a' i := by
      simp [Preadditive.sub_comp, Preadditive.comp_sub, reassoc_of% hP2]
    rw [hid]
    have hdn : dNext i (fun i j => if c.Rel j i then -(a i ≫ K.d i t ≫ b' j) else
        (0 : X.X i ⟶ X.X j)) = -(b i ≫ b' i) := by
      change X.d i (c.next i) ≫ _ = _
      by_cases hn : c.Rel i (c.next i)
      · by_cases hir : i = r
        · subst hir
          have hns : c.next i = s := c.next_eq' hrs
          subst hns
          simp only [hrs, if_true, X, δ, Preadditive.add_comp, Category.assoc,
            Preadditive.comp_neg, reassoc_of% (ha (c.next i)), if_neg hs, Category.id_comp,
            d_comp_d_assoc, zero_comp, comp_zero, zero_add, reassoc_of% hkd]
        · simp [hn, hb0 i hir, hb'0 i hir]
      · have hir : i ≠ r := fun e => by subst e; exact hn (by rwa [c.next_eq' hrs])
        simp [hn, hb0 i hir]
    have hpr : prevD i (fun i j => if c.Rel j i then -(a i ≫ K.d i t ≫ b' j) else
        (0 : X.X i ⟶ X.X j)) = -(a i ≫ P i ≫ a' i) := by
      change _ ≫ X.d (c.prev i) i = _
      by_cases his : i = s
      · subst his
        have hns : c.prev i = r := c.prev_eq' hrs
        subst hns
        simp [hrs, X, δ, reassoc_of% (hba (c.prev i)), reassoc_of% (hb (c.prev i)), P]
      · have hit : K.d i t = 0 := K.shape _ _ fun h => his (c.prev_eq h hst)
        simp [hit, P]
    rw [hdn, hpr, ← htot i]
    abel

/-- In a degreewise split extension of complexes whose subcomplex is contractible, the projection
to the quotient is a homotopy equivalence. -/
theorem nonempty_homotopyEquiv_of_sub {A B : HomologicalComplex C c} (f : A ⟶ K) (g : K ⟶ B)
    (r : ∀ i, K.X i ⟶ A.X i) (σ : ∀ i, B.X i ⟶ K.X i) (hfr : ∀ i, f.f i ≫ r i = 𝟙 _)
    (hσg : ∀ i, σ i ≫ g.f i = 𝟙 _) (hfg : ∀ i, f.f i ≫ g.f i = 0)
    (htot : ∀ i, r i ≫ f.f i + g.f i ≫ σ i = 𝟙 _) (hA : Homotopy (𝟙 A) 0) :
    ∃ e : HomotopyEquiv K B, e.hom = g := by
  let H : ∀ i j, K.X i ⟶ K.X j := fun i j => r i ≫ hA.hom i j ≫ f.f j
  have hz : ∀ i j, ¬ c.Rel j i → H i j = 0 := fun i j h => by simp [H, hA.zero i j h]
  let u := Homotopy.nullHomotopicMap H
  have hfu : ∀ i, f.f i ≫ u.f i = f.f i := fun i => by
    have e : f ≫ u = f := by
      rw [Homotopy.comp_nullHomotopicMap]
      have e1 : (fun i j => f.f i ≫ H i j) = fun i j => hA.hom i j ≫ f.f j := by
        funext i j
        simp [H, reassoc_of% (hfr i)]
      rw [e1, ← Homotopy.nullHomotopicMap_comp]
      have e2 : Homotopy.nullHomotopicMap hA.hom = 𝟙 A := by
        ext i
        have h := (hA.comm i).symm
        rw [zero_f, add_zero, id_f] at h
        exact h
      rw [e2, Category.id_comp]
    exact congrArg (fun φ => φ.f i) e
  have hug : u ≫ g = 0 := by
    rw [Homotopy.nullHomotopicMap_comp]
    ext i
    simp [nullHomotopicMap_f_apply, H, hfg]
  have hkey : ∀ i, g.f i ≫ σ i ≫ (𝟙 K - u).f i = (𝟙 K - u).f i := by
    intro i
    have h1 : (r i ≫ f.f i + g.f i ≫ σ i) ≫ (𝟙 K - u).f i = (𝟙 K - u).f i := by
      rw [htot, Category.id_comp]
    rw [Preadditive.add_comp, Category.assoc] at h1
    simpa [Preadditive.comp_sub, hfu] using h1
  let v : B ⟶ K :=
    { f := fun i => σ i ≫ (𝟙 K - u).f i
      comm' := fun i j _ => by
        have h1 : g.f i ≫ (σ i ≫ (𝟙 K - u).f i) ≫ K.d i j =
            g.f i ≫ B.d i j ≫ σ j ≫ (𝟙 K - u).f j := by
          rw [← Category.assoc (g.f i) (σ i ≫ _), hkey i, ← Category.assoc (g.f i) (B.d i j),
            g.comm i j, Category.assoc, hkey, (𝟙 K - u).comm i j]
        have h2 := congrArg (σ i ≫ ·) h1
        simp only [← Category.assoc, hσg, Category.id_comp] at h2
        simpa [Category.assoc] using h2 }
  refine ⟨⟨g, v, ?_, Homotopy.ofEq ?_⟩, rfl⟩
  · refine Homotopy.symm (Homotopy.equivSubZero.symm ?_)
    refine (Homotopy.ofEq ?_).trans (Homotopy.nullHomotopy H hz)
    ext i
    simp only [sub_f_apply, id_f, comp_f]
    change 𝟙 _ - g.f i ≫ σ i ≫ (𝟙 K - u).f i = u.f i
    rw [hkey, sub_f_apply, id_f, sub_sub_cancel]
  · ext i
    change (σ i ≫ (𝟙 K - u).f i) ≫ g.f i = 𝟙 _
    have h0 : u.f i ≫ g.f i = 0 := congrArg (fun φ => φ.f i) hug
    simp [Preadditive.sub_comp, h0, hσg]

/-- In a degreewise split extension of complexes whose quotient is contractible, the inclusion
of the subcomplex is a homotopy equivalence. -/
theorem nonempty_homotopyEquiv_of_quotient {A B : HomologicalComplex C c} (f : A ⟶ K)
    (g : K ⟶ B) (r : ∀ i, K.X i ⟶ A.X i) (σ : ∀ i, B.X i ⟶ K.X i)
    (hfr : ∀ i, f.f i ≫ r i = 𝟙 _) (hσg : ∀ i, σ i ≫ g.f i = 𝟙 _)
    (hfg : ∀ i, f.f i ≫ g.f i = 0) (htot : ∀ i, r i ≫ f.f i + g.f i ≫ σ i = 𝟙 _)
    (hB : Homotopy (𝟙 B) 0) : ∃ e : HomotopyEquiv A K, e.hom = f := by
  let H : ∀ i j, K.X i ⟶ K.X j := fun i j => g.f i ≫ hB.hom i j ≫ σ j
  have hz : ∀ i j, ¬ c.Rel j i → H i j = 0 := fun i j h => by simp [H, hB.zero i j h]
  let u := Homotopy.nullHomotopicMap H
  have hug : u ≫ g = g := by
    rw [Homotopy.nullHomotopicMap_comp]
    have e1 : (fun i j => H i j ≫ g.f j) = fun i j => g.f i ≫ hB.hom i j := by
      funext i j
      simp [H, hσg]
    rw [e1, ← Homotopy.comp_nullHomotopicMap]
    have e2 : Homotopy.nullHomotopicMap hB.hom = 𝟙 B := by
      ext i
      have h := (hB.comm i).symm
      rw [zero_f, add_zero, id_f] at h
      exact h
    rw [e2, Category.comp_id]
  have hfu : f ≫ u = 0 := by
    rw [Homotopy.comp_nullHomotopicMap]
    ext i
    simp [nullHomotopicMap_f_apply, H, reassoc_of% hfg]
  have hkey : ∀ i, (𝟙 K - u).f i ≫ r i ≫ f.f i = (𝟙 K - u).f i := by
    intro i
    have h1 : (𝟙 K - u).f i ≫ (r i ≫ f.f i + g.f i ≫ σ i) = (𝟙 K - u).f i := by
      rw [htot, Category.comp_id]
    have h0 : u.f i ≫ g.f i = g.f i := congrArg (fun φ => φ.f i) hug
    rw [Preadditive.comp_add] at h1
    simpa [Preadditive.sub_comp, reassoc_of% h0] using h1
  let v : K ⟶ A :=
    { f := fun i => (𝟙 K - u).f i ≫ r i
      comm' := fun i j _ => by
        have h1 : (((𝟙 K - u).f i ≫ r i) ≫ A.d i j) ≫ f.f j =
            (K.d i j ≫ (𝟙 K - u).f j ≫ r j) ≫ f.f j := by
          simp only [Category.assoc]
          rw [hkey, ← f.comm i j, reassoc_of% (hkey i), (𝟙 K - u).comm i j]
        have h2 := congrArg (· ≫ r j) h1
        simpa only [Category.assoc, hfr, Category.comp_id] using h2 }
  refine ⟨⟨f, v, Homotopy.ofEq ?_, ?_⟩, rfl⟩
  · ext i
    change f.f i ≫ (𝟙 K - u).f i ≫ r i = 𝟙 _
    have h0 : f.f i ≫ u.f i = 0 := congrArg (fun φ => φ.f i) hfu
    simp [Preadditive.comp_sub, Preadditive.sub_comp, reassoc_of% h0, hfr]
  · refine Homotopy.symm (Homotopy.equivSubZero.symm ?_)
    refine (Homotopy.ofEq ?_).trans (Homotopy.nullHomotopy H hz)
    ext i
    simp only [sub_f_apply, id_f, comp_f]
    change 𝟙 _ - ((𝟙 K - u).f i ≫ r i) ≫ f.f i = u.f i
    rw [Category.assoc, hkey, sub_f_apply, id_f, sub_sub_cancel]

/-- Removing finitely many degrees: let `σ 0`, `σ 1`, … be degrees with `σ (k + 1) → σ k`, all
different and outside a set `U` of degrees in which `K` is zero, and suppose that the successors
of `σ 0` lie in `U`.  If `K` is contractible in `U` and in the first `n` of the degrees `σ k`, it
is homotopy equivalent to a complex which is zero there. -/
theorem exists_homotopyEquiv_isZero_of_chain [HasZeroObject C] [HasBinaryBiproducts C]
    {U : Set ι} (σ : ℕ → ι) (hσ : ∀ k, c.Rel (σ (k + 1)) (σ k)) (hinj : Function.Injective σ)
    (hdisj : ∀ k, σ k ∉ U) (hU : ∀ i j, c.Rel i j → i ∈ U → j ∈ U)
    (h0 : ∀ j, c.Rel (σ 0) j → j ∈ U) (hK : ∀ i ∈ U, IsZero (K.X i)) (n : ℕ)
    (hc : K.IsContractibleOn (U ∪ σ '' {k | k < n})) :
    ∃ X : HomologicalComplex C c, (∀ i ∈ U ∪ σ '' {k | k < n}, IsZero (X.X i)) ∧
      Nonempty (HomotopyEquiv K X) := by
  suffices H : ∀ k, k ≤ n → ∃ X : HomologicalComplex C c,
      (∀ i ∈ U ∪ σ '' {l | l < k}, IsZero (X.X i)) ∧ Nonempty (HomotopyEquiv K X) from H n le_rfl
  intro k hk
  induction k with
  | zero =>
    refine ⟨K, ?_, ⟨HomotopyEquiv.refl K⟩⟩
    rintro i (hi | ⟨l, hl, rfl⟩)
    · exact hK i hi
    · exact absurd hl (Nat.not_lt_zero l)
  | succ k ih =>
    obtain ⟨X, hX, ⟨e⟩⟩ := ih (Nat.le_of_succ_le hk)
    have hcl : ∀ i j, c.Rel i j → i ∈ U ∪ σ '' {l | l < k + 1} →
        j ∈ U ∪ σ '' {l | l < k + 1} := by
      rintro i j hij (hi | ⟨l, hl, rfl⟩)
      · exact Or.inl (hU i j hij hi)
      · cases l with
        | zero => exact Or.inl (h0 j hij)
        | succ l =>
          exact Or.inr ⟨l, Nat.lt_of_succ_lt hl, (c.next_eq hij (hσ l)).symm⟩
    have hout : ∀ l, k < l → σ l ∉ U ∪ σ '' {l | l < k + 1} := by
      rintro l hl (hi | ⟨l', hl', he⟩)
      · exact hdisj l hi
      · exact absurd (hinj he) (Nat.ne_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.1 hl') hl))
    obtain ⟨Y, hY, -, ⟨e'⟩⟩ := exists_homotopyEquiv_isZero_step (K := X) hcl (hσ (k + 1)) (hσ k)
      (hout _ (by omega)) (hout _ (by omega)) (Or.inr ⟨k, Nat.lt_succ_self k, rfl⟩)
      (by
        rintro i (hi | ⟨l, hl, rfl⟩) hne
        · exact hX i (Or.inl hi)
        · exact hX _ (Or.inr ⟨l, lt_of_le_of_ne (Nat.lt_succ_iff.1 hl) fun h => hne (h ▸ rfl),
            rfl⟩))
      ((hc.of_homotopyEquiv e).mono
        (Set.union_subset_union_right U (Set.image_mono fun l (hl : l < k + 1) =>
          lt_of_lt_of_le hl hk)))
    exact ⟨Y, hY, ⟨e.trans e'⟩⟩

/-- A homotopy equivalence between the opposite of `K` and a complex `Y` gives one between `K`
and `Y` read in the original category. -/
theorem nonempty_homotopyEquiv_unopSymm {Y : HomologicalComplex Cᵒᵖ c.symm}
    (e : HomotopyEquiv K.op Y) : Nonempty (HomotopyEquiv K Y.unopSymm) := by
  refine ⟨{
    hom := ⟨fun i => (e.inv.f i).unop, fun i j _ => ?_⟩
    inv := ⟨fun i => (e.hom.f i).unop, fun i j _ => ?_⟩
    homotopyHomInvId :=
      { hom := fun i j => (e.homotopyHomInvId.hom j i).unop
        zero := fun i j h => by rw [e.homotopyHomInvId.zero j i h, unop_zero]; rfl
        comm := fun i => ?_ }
    homotopyInvHomId :=
      { hom := fun i j => (e.homotopyInvHomId.hom j i).unop
        zero := fun i j h => by rw [e.homotopyInvHomId.zero j i h, unop_zero]; rfl
        comm := fun i => ?_ } }⟩
  · have h := congrArg Quiver.Hom.unop (e.inv.comm j i)
    rw [unop_comp, unop_comp] at h
    exact h.symm
  · have h := congrArg Quiver.Hom.unop (e.hom.comm j i)
    rw [unop_comp, unop_comp] at h
    exact h.symm
  · have h := congrArg Quiver.Hom.unop (e.homotopyHomInvId.comm i)
    simp only [comp_f, unop_comp, unop_add, id_f] at h
    exact h.trans (congrArg (· + _) (add_comm _ _))
  · have h := congrArg Quiver.Hom.unop (e.homotopyInvHomId.comm i)
    simp only [comp_f, unop_comp, unop_add, id_f] at h
    exact h.trans (congrArg (· + _) (add_comm _ _))

end HomologicalComplex

namespace CochainComplex

open HomologicalComplex

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A bounded above cochain complex whose identity is null-homotopic in degrees `≥ m` is homotopy
equivalent to a complex whose objects are zero in degrees `≥ m`. -/
theorem exists_homotopyEquiv_isZero_of_isContractibleOn (K : CochainComplex C ℤ) {t : ℤ}
    (hK : ∀ i, t < i → IsZero (K.X i)) {m : ℤ} (hc : K.IsContractibleOn (Set.Ici m)) :
    ∃ X : CochainComplex C ℤ, (∀ i, m ≤ i → IsZero (X.X i)) ∧
      Nonempty (HomotopyEquiv K X) := by
  rcases lt_or_ge t m with h | h
  · exact ⟨K, fun i hi => hK i (lt_of_lt_of_le h hi), ⟨HomotopyEquiv.refl K⟩⟩
  · have e : Set.Ioi t ∪ (fun k : ℕ => t - k) '' {k | k < (t + 1 - m).toNat} = Set.Ici m := by
      ext i
      constructor
      · rintro (hi | ⟨k, hk, rfl⟩)
        · exact le_trans h (le_of_lt hi)
        · simp only [Set.mem_ofPred_eq] at hk
          simp only [Set.mem_Ici]
          omega
      · intro hi
        simp only [Set.mem_Ici] at hi
        rcases lt_or_ge t i with hit | hit
        · exact Or.inl hit
        · exact Or.inr ⟨(t - i).toNat, by simp only [Set.mem_ofPred_eq]; omega, by simp; omega⟩
    obtain ⟨X, hX, eX⟩ := exists_homotopyEquiv_isZero_of_chain (U := Set.Ioi t) (fun k : ℕ => t - k)
      (fun k => by simp only [ComplexShape.up_Rel]; omega)
      (fun a b hab => by simpa using hab) (fun k => by simp)
      (fun i j hij hi => by simp only [ComplexShape.up_Rel] at hij; simp at hi ⊢; omega)
      (fun j hj => by simp only [ComplexShape.up_Rel] at hj; simp at hj ⊢; omega)
      (fun i hi => hK i hi) (t + 1 - m).toNat (by rw [e]; exact hc)
    exact ⟨X, fun i hi => hX i (by rw [e]; exact hi), eX⟩

end CochainComplex

namespace ChainComplex

open HomologicalComplex

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A chain complex that is zero in large degrees and whose identity is null-homotopic in degrees
`≥ m` is homotopy equivalent to a complex whose objects are zero in degrees `≥ m`. -/
theorem exists_homotopyEquiv_isZero_of_isContractibleOn (K : ChainComplex C ℤ) {t : ℤ}
    (hK : ∀ i, t < i → IsZero (K.X i)) {m : ℤ} (hc : K.IsContractibleOn (Set.Ici m)) :
    ∃ X : ChainComplex C ℤ, (∀ i, m ≤ i → IsZero (X.X i)) ∧
      Nonempty (HomotopyEquiv K X) := by
  rcases lt_or_ge t m with h | h
  · exact ⟨K, fun i hi => hK i (lt_of_lt_of_le h hi), ⟨HomotopyEquiv.refl K⟩⟩
  · have e : Set.Ioi t ∪ (fun k : ℕ => t - k) '' {k | k < (t + 1 - m).toNat} = Set.Ici m := by
      ext i
      constructor
      · rintro (hi | ⟨k, hk, rfl⟩)
        · exact le_trans h (le_of_lt hi)
        · simp only [Set.mem_ofPred_eq] at hk
          simp only [Set.mem_Ici]
          omega
      · intro hi
        simp only [Set.mem_Ici] at hi
        rcases lt_or_ge t i with hit | hit
        · exact Or.inl hit
        · exact Or.inr ⟨(t - i).toNat, by simp only [Set.mem_ofPred_eq]; omega, by simp; omega⟩
    obtain ⟨Y, hY, ⟨eY⟩⟩ := exists_homotopyEquiv_isZero_of_chain (K := K.op) (U := Set.Ioi t)
      (fun k : ℕ => t - k)
      (fun k => by simp only [ComplexShape.symm_Rel, ComplexShape.down_Rel]; omega)
      (fun a b hab => by simpa using hab) (fun k => by simp)
      (fun i j hij hi => by
        simp only [ComplexShape.symm_Rel, ComplexShape.down_Rel] at hij; simp at hi ⊢; omega)
      (fun j hj => by
        simp only [ComplexShape.symm_Rel, ComplexShape.down_Rel] at hj; simp at hj ⊢; omega)
      (fun i hi => (hK i hi).op) (t + 1 - m).toNat (by rw [e]; exact hc.op)
    exact ⟨Y.unopSymm, fun i hi => (hY i (by rw [e]; exact hi)).unop,
      nonempty_homotopyEquiv_unopSymm eY⟩

end ChainComplex

namespace CochainComplex

open HomologicalComplex

variable {C : Type*} [Category C] [Preadditive C]

/-- A bounded above cochain complex contractible in every window `≥ m` is contractible. -/
theorem isContractibleOn_univ_of_windows (K : CochainComplex C ℤ) {t : ℤ}
    (hK : ∀ i, t < i → IsZero (K.X i)) (hc : ∀ m, K.IsContractibleOn (Set.Ici m)) :
    K.IsContractibleOn Set.univ := by
  refine isContractibleOn_univ_of_exhaustion (U := Set.Ioi t) (fun k : ℕ => t - k)
    (fun a b hab => by simpa using hab) (fun k => by simp) (fun i => ?_)
    (fun i j hij hi => by simp only [ComplexShape.up_Rel] at hij; simp at hi ⊢; omega)
    (fun k j hj => ?_) hK (fun k => (hc (t - k)).mono ?_)
  · rcases lt_or_ge t i with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(t - i).toNat, by simp; omega⟩
  · simp only [ComplexShape.up_Rel] at hj
    cases k with
    | zero => exact Or.inl (by simp only [Nat.cast_zero, sub_zero] at hj; simp; omega)
    | succ k =>
      exact Or.inr ⟨k, Nat.lt_succ_self k, by simp only [Nat.cast_succ] at hj; simp; omega⟩
  · rintro i ⟨l, hl, rfl⟩
    simp only [Set.mem_ofPred_eq] at hl
    simp only [Set.mem_Ici]
    omega

end CochainComplex

namespace ChainComplex

open HomologicalComplex

variable {C : Type*} [Category C] [Preadditive C]

/-- A chain complex that is zero in large degrees and contractible in every window `≥ m` is
contractible. -/
theorem isContractibleOn_univ_of_windows (K : ChainComplex C ℤ) {t : ℤ}
    (hK : ∀ i, t < i → IsZero (K.X i)) (hc : ∀ m, K.IsContractibleOn (Set.Ici m)) :
    K.IsContractibleOn Set.univ := by
  refine .of_op (isContractibleOn_univ_of_exhaustion (K := K.op) (U := Set.Ioi t)
    (fun k : ℕ => t - k) (fun a b hab => by simpa using hab) (fun k => by simp) (fun i => ?_)
    (fun i j hij hi => by
      simp only [ComplexShape.symm_Rel, ComplexShape.down_Rel] at hij; simp at hi ⊢; omega)
    (fun k j hj => ?_) (fun i hi => (hK i hi).op) (fun k => ((hc (t - k)).mono ?_).op))
  · rcases lt_or_ge t i with h | h
    · exact Or.inl h
    · exact Or.inr ⟨(t - i).toNat, by simp; omega⟩
  · simp only [ComplexShape.symm_Rel, ComplexShape.down_Rel] at hj
    cases k with
    | zero => exact Or.inl (by simp only [Nat.cast_zero, sub_zero] at hj; simp; omega)
    | succ k =>
      exact Or.inr ⟨k, Nat.lt_succ_self k, by simp only [Nat.cast_succ] at hj; simp; omega⟩
  · rintro i ⟨l, hl, rfl⟩
    simp only [Set.mem_ofPred_eq] at hl
    simp only [Set.mem_Ici]
    omega

end ChainComplex
