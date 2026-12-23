import Canon.Lemmas.GarsideBaxter.AffineKPiOne.Complement

/-!
# The interval of a parabolic Coxeter element

For an ordering `l` of the index set, with Coxeter element `c`, and a set `T` of indices, the
product `c_T` of the letters of `l` in `T` lies below `c`, and the elements below `c_T` are the
images of those of the interval of the subsystem on `T`, with the same lengths.

* `GarsideBaxter.parabolicCoxeter`: the element `c_T`.
* `GarsideBaxter.parabolicCoxeter_mem`: it lies in the interval, and its length is `|T|`.
* `GarsideBaxter.intervalSpace_parabolicCoxeter_le`: its subspace is supported in `T`.
* `GarsideBaxter.reflectionLength_restrictHom_of_mem`, `GarsideBaxter.belowParabolic_eq_image`:
  the interval below it.
-/

namespace GarsideBaxter

open CoxeterSystem Module

/-- Deleting letters from a word costs one reflection for each letter. -/
theorem exists_reflections_of_filter {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (p : B → Bool) (ω : List B) :
    ∃ ts : List W, (∀ t ∈ ts, cs.IsReflection t) ∧ cs.wordProd (ω.filter p) * ts.prod =
      cs.wordProd ω ∧ ts.length + (ω.filter p).length = ω.length := by
  induction ω with
  | nil => exact ⟨[], by simp, by simp, rfl⟩
  | cons s ω ih =>
    obtain ⟨ts, hts, hprod, hlen⟩ := ih
    cases hs : p s with
    | true =>
      exact ⟨ts, hts, by simp [hs, wordProd_cons, mul_assoc, hprod],
        by simp [hs, ← Nat.add_assoc, hlen]⟩
    | false =>
      refine ⟨((cs.wordProd (ω.filter p))⁻¹ * cs.simple s * cs.wordProd (ω.filter p)) :: ts,
        fun t ht => ?_, ?_, by simp [hs, Nat.add_right_comm, hlen]⟩
      · rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨(cs.wordProd (ω.filter p))⁻¹, s, by simp⟩
        · exact hts t ht
      · simp [hs, wordProd_cons, ← hprod, mul_assoc]

variable {B : Type*} (M : CoxeterMatrix B)

open Classical in
/-- The product of the letters of an ordering that lie in `T`. -/
noncomputable def parabolicCoxeter (l : List B) (T : Set B) : M.Group :=
  M.toCoxeterSystem.wordProd (l.filter fun b => decide (b ∈ T))

/-- The elements of the interval of `c` below the parabolic Coxeter element of `T`. -/
def belowParabolic (l : List B) (T : Set B) : Set M.Group :=
  {u | reflectionLength M.toCoxeterSystem u +
    reflectionLength M.toCoxeterSystem (u⁻¹ * parabolicCoxeter M l T) =
      reflectionLength M.toCoxeterSystem (parabolicCoxeter M l T)}

/-- It is the image of the Coxeter element of the subsystem. -/
theorem restrictHom_wordProd_restrictList (l : List B) (T : Set B) :
    M.toCoxeterSystem.restrictHom T
        ((M.restrict T).toCoxeterSystem.wordProd (restrictList T l)) =
      parabolicCoxeter M l T := by
  classical
  rw [restrictHom_wordProd, map_val_restrictList, parabolicCoxeter]

variable {M}

/-- The product of the letters other than one is the parabolic Coxeter element of the others. -/
theorem parabolicCoxeter_compl_singleton [DecidableEq B] {l : List B} (hl : l.Nodup) (s : B) :
    parabolicCoxeter M l {s}ᶜ = M.toCoxeterSystem.wordProd (l.erase s) := by
  rw [parabolicCoxeter, hl.erase_eq_filter s]
  exact congrArg _ (List.filter_congr fun b _ => by by_cases h : b = s <;> simp [h])

variable [Fintype B] [DecidableEq B] {l : List B} (hl : l.Nodup) (hmem : ∀ b, b ∈ l)
variable (hker : finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1) (T : Set B)

include hl hmem hker in
/-- The parabolic Coxeter element lies in the interval and has as length its number of
letters. -/
theorem parabolicCoxeter_mem :
    parabolicCoxeter M l T ∈
        reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) ∧
      reflectionLength M.toCoxeterSystem (parabolicCoxeter M l T) =
        (restrictList T l).length := by
  classical
  obtain ⟨ts, hts, hprod, hlen⟩ :=
    exists_reflections_of_filter M.toCoxeterSystem (fun b => decide (b ∈ T)) l
  have e : (restrictList T l).length = (l.filter fun b => decide (b ∈ T)).length := by
    rw [← map_val_restrictList T l, List.length_map]
  have h1 : reflectionLength M.toCoxeterSystem (parabolicCoxeter M l T) ≤
      (l.filter fun b => decide (b ∈ T)).length := by
    rw [parabolicCoxeter]
    exact reflectionLength_wordProd_le _
  have h2 : (parabolicCoxeter M l T)⁻¹ * M.toCoxeterSystem.wordProd l = ts.prod := by
    rw [← hprod, parabolicCoxeter, inv_mul_cancel_left]
  have h3 := reflectionLength_prod_le M.toCoxeterSystem hts
  have h4 := reflectionLength_mul_le M.toCoxeterSystem (parabolicCoxeter M l T) ts.prod
  rw [← h2, mul_inv_cancel_left, reflectionLength_coxeter hl hmem hker] at h4
  rw [← h2] at h3
  have h5 := length_eq_card hl hmem
  rw [mem_reflectionInterval, reflectionLength_coxeter hl hmem hker]
  omega

include hl hmem hker in
/-- The elements below `c_T` lie in the interval. -/
theorem belowParabolic_subset :
    belowParabolic M l T ⊆
      reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) :=
  fun _ hu => mem_reflectionInterval_of_le hu (parabolicCoxeter_mem hl hmem hker T).1

include hl hmem hker in
/-- The subspace of `c_T` is supported in `T`. -/
theorem intervalSpace_parabolicCoxeter_le {x : B → ℝ}
    (hx : x ∈ intervalSpace M (parabolicCoxeter M l T)) : ∀ b ∉ T, x b = 0 := by
  classical
  set as : List (B → ℝ) :=
    (l.filter fun b => decide (b ∈ T)).map fun b => Pi.single b 1 with has_def
  have has : ∀ a ∈ as, IsRoot M a := fun a ha => by
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact isRoot_single M b
  have hp : rootProd M as = parabolicCoxeter M l T := by
    rw [rootProd, has_def, List.map_map, parabolicCoxeter, wordProd]
    congr 1
    exact List.map_congr_left fun b _ => by simp [reflectionOf_single, M.toCoxeterSystem_simple]
  obtain ⟨hc, hlen⟩ := parabolicCoxeter_mem hl hmem hker T
  have hla : as.length = reflectionLength M.toCoxeterSystem (parabolicCoxeter M l T) := by
    rw [hlen, has_def, List.length_map, ← map_val_restrictList T l, List.length_map]
  rw [intervalSpace_eq_span hl hmem hker hc has hp hla] at hx
  intro b hb
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
    have hiT : i ∈ T := of_decide_eq_true (List.mem_filter.1 hi).2
    exact Pi.single_eq_of_ne (fun h : b = i => hb (h ▸ hiT)) _
  | zero => rfl
  | add x y _ _ ihx ihy => simp [ihx, ihy]
  | smul c x _ ih => simp [ih]

include hl hmem hker in
/-- In the interval below `c_T` the subsystem has the lengths of the whole system. -/
theorem reflectionLength_restrictHom_of_mem {w : (M.restrict T).Group}
    (hw : w ∈ reflectionInterval (M.restrict T).toCoxeterSystem
      ((M.restrict T).toCoxeterSystem.wordProd (restrictList T l))) :
    reflectionLength M.toCoxeterSystem (M.toCoxeterSystem.restrictHom T w) =
        reflectionLength (M.restrict T).toCoxeterSystem w ∧
      M.toCoxeterSystem.restrictHom T w ∈ belowParabolic M l T := by
  classical
  set c' := (M.restrict T).toCoxeterSystem.wordProd (restrictList T l)
  have hc' : reflectionLength (M.restrict T).toCoxeterSystem c' ≤ (restrictList T l).length :=
    reflectionLength_wordProd_le _
  have h1 := reflectionLength_restrictHom_le T w
  have h2 := reflectionLength_restrictHom_le T (w⁻¹ * c')
  have h3 := reflectionLength_mul_le M.toCoxeterSystem (M.toCoxeterSystem.restrictHom T w)
    (M.toCoxeterSystem.restrictHom T (w⁻¹ * c'))
  rw [← map_mul, mul_inv_cancel_left, restrictHom_wordProd_restrictList] at h3
  have h4 := (parabolicCoxeter_mem hl hmem hker T).2
  rw [mem_reflectionInterval] at hw
  have e : M.toCoxeterSystem.restrictHom T (w⁻¹ * c') =
      (M.toCoxeterSystem.restrictHom T w)⁻¹ * parabolicCoxeter M l T := by
    rw [map_mul, map_inv, restrictHom_wordProd_restrictList]
  rw [e] at h2 h3
  simp only [belowParabolic, Set.mem_ofPred_eq]
  omega

include hl hmem hker in
/-- An element below `c_T` is the image of one of the subsystem, of the same length. -/
theorem exists_restrictHom_eq_of_mem {u : M.Group} (hu : u ∈ belowParabolic M l T) :
    ∃ w : (M.restrict T).Group, M.toCoxeterSystem.restrictHom T w = u ∧
      reflectionLength (M.restrict T).toCoxeterSystem w =
        reflectionLength M.toCoxeterSystem u := by
  classical
  obtain ⟨as, has, hlen, hp⟩ := exists_minimal_rootList u
  have hs : ∀ a ∈ as, ∃ t : (M.restrict T).Group, (M.restrict T).toCoxeterSystem.IsReflection t ∧
      M.toCoxeterSystem.restrictHom T t = reflectionOf M a := fun a ha => by
    have hmem' : a ∈ intervalSpace M u := Submodule.subset_span ⟨(has a ha).1, by
      rw [← hlen, ← hp]
      exact reflectionLength_reflectionOf_mul_rootProd (fun b hb => (has b hb).1) ha⟩
    obtain ⟨t, ht⟩ : reflectionOf M a ∈ (M.toCoxeterSystem.restrictHom T).range := by
      rw [M.range_restrictHom]
      exact (has a ha).1.reflectionOf_mem_parabolic
        (intervalSpace_parabolicCoxeter_le hl hmem hker T (intervalSpace_le hu hmem'))
    exact ⟨t, (isReflection_restrictHom_iff M T).1
      (ht ▸ isReflection_reflectionOf (has a ha).1), ht⟩
  choose t ht hta using hs
  have hts : ∀ r ∈ as.attach.map (fun a => t a.1 a.2),
      (M.restrict T).toCoxeterSystem.IsReflection r := fun r hr => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
    exact ht a.1 a.2
  have hmap : M.toCoxeterSystem.restrictHom T (as.attach.map fun a => t a.1 a.2).prod = u := by
    rw [map_list_prod, List.map_map, ← hp, rootProd]
    congr 1
    simp [Function.comp_def, hta]
  refine ⟨_, hmap, le_antisymm ?_ ?_⟩
  · exact (reflectionLength_prod_le _ hts).trans_eq (by simp [hlen])
  · exact (congrArg _ hmap.symm).trans_le (reflectionLength_restrictHom_le T _)

include hl hmem hker in
/-- **The interval below `c_T`** is the image of the interval of the subsystem. -/
theorem belowParabolic_eq_image :
    belowParabolic M l T = M.toCoxeterSystem.restrictHom T ''
      reflectionInterval (M.restrict T).toCoxeterSystem
        ((M.restrict T).toCoxeterSystem.wordProd (restrictList T l)) := by
  classical
  refine Set.Subset.antisymm (fun u hu => ?_) ?_
  swap
  · rintro _ ⟨w, hw, rfl⟩
    exact (reflectionLength_restrictHom_of_mem hl hmem hker T hw).2
  obtain ⟨w, rfl, hlen⟩ := exists_restrictHom_eq_of_mem hl hmem hker T hu
  refine ⟨w, ?_, rfl⟩
  set v := (M.toCoxeterSystem.restrictHom T w)⁻¹ * parabolicCoxeter M l T
  have hv : v ∈ belowParabolic M l T := by
    change _ + _ = _
    have e : v⁻¹ * parabolicCoxeter M l T = (parabolicCoxeter M l T)⁻¹ *
        M.toCoxeterSystem.restrictHom T w * ((parabolicCoxeter M l T)⁻¹)⁻¹ := by
      simp [v, mul_assoc]
    rw [e, reflectionLength_conj, Nat.add_comm]
    exact hu
  obtain ⟨w', hw', hlen'⟩ := exists_restrictHom_eq_of_mem hl hmem hker T hv
  have hww' : w⁻¹ * (M.restrict T).toCoxeterSystem.wordProd (restrictList T l) = w' := by
    apply M.restrictHom_injective T
    rw [hw', map_mul, map_inv, restrictHom_wordProd_restrictList]
  rw [mem_reflectionInterval, hww', hlen, hlen']
  refine le_antisymm (hu.le.trans ?_) ?_
  · rw [← restrictHom_wordProd_restrictList]
    exact reflectionLength_restrictHom_le T _
  · refine le_of_le_of_eq (le_trans ?_ (reflectionLength_mul_le _ w w')) (by rw [hlen, hlen'])
    rw [← hww', mul_inv_cancel_left]

end GarsideBaxter
