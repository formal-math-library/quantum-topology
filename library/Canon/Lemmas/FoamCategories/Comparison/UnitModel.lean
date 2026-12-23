/-
The homology of the identity web at the augmentation of its ends, and its closed foams.
-/
import Canon.Lemmas.FoamCategories.Comparison.FoamHomologyMap
import Canon.Lemmas.FoamCategories.Comparison.SegmentMap

/-!
# The values on the identity

The module of the identity web on a sequence is the ring of one of its ends, and so is that of
the web with one mark at each place and no inner segment.  Their factorizations thus have one
homology.  Modulo the augmentation ideal of the ends the second has the differential zero when
no label exceeds `N`, so a piece of the homology of the identity has as a basis the sets of rows
of the straight web of its parity and degree.  A foam of non-zero degree between identities
multiplies the module by a polynomial without constant term, so it kills this homology.

## Main definitions

* `FoamCat.straightWeb`: the web with one mark at each place.

## Main results

* `FoamCat.nonempty_wordHomologyPiece_equiv`: the pieces of the homology of the identity.
* `FoamCat.nonempty_wordHomology_equiv_degrees`: **the values on the identity**.
* `FoamCat.homologyMap_foamQuotMap_nil_eq_zero`: **foams of non-zero degree act by zero**.
* `FoamCat.foamHomologyMap_eq_zero_of_nil`: the same for classes of foams.
-/

noncomputable section

namespace FoamCat

open MvPolynomial

namespace Koszul.Stabilisation

variable {R : Type*} [CommRing R] {w : R} {C : Stabilisation w} (J : Ideal R)

/-- The ideal kills the homology. -/
theorem smul_homology_eq_zero {r : R} (hr : r ∈ J) (q : C.homology J) : r • q = 0 := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [← Submodule.Quotient.mk_smul]
  have h : r • (Submodule.Quotient.mk x : C.Fibre J) = 0 := by
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  exact (congrArg Submodule.Quotient.mk (Subtype.ext h)).trans (Submodule.Quotient.mk_zero _)

end Koszul.Stabilisation

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col) (k : Type) [Field k] {N : ℕ}

/-- Without inner segments every polynomial is one in the boundary. -/
theorem boundaryInclusion_surjective [IsEmpty W.Inner] :
    Function.Surjective (W.boundaryInclusion k) :=
  rename_surjective _ fun v => by
    obtain ⟨b | t, i⟩ := v
    · exact ⟨⟨b, i⟩, rfl⟩
    · exact ((isEmptyElim t : False)).elim

/-- The rows of a web whose vertices have at most `N` strands have no constant terms. -/
theorem constantCoeff_rows_eq_zero (hN : ∀ v, W.size v ≤ N) (r : Fin W.numRows) :
    constantCoeff (W.rowLeft k N r) = 0 ∧ constantCoeff (W.rowRight k r) = 0 := by
  have h := (W.row r).2.isLt
  have h' := hN (W.row r).1
  exact ⟨(W.isWeightedHomogeneous_rowLeft k N r).coeff_eq_zero 0 (by rw [map_zero]; omega),
    (W.isWeightedHomogeneous_rowRight k r).coeff_eq_zero 0 (by rw [map_zero]; omega)⟩

variable {k} {W} [IsEmpty W.Inner] {w : MvPolynomial W.BoundaryVar k}
  {hexact : Koszul.IsExact (W.rowRight k)}
  {hW : ∑ r, W.rowLeft k N r * W.rowRight k r = W.boundaryInclusion k w}

/-- Without inner segments the multiples by the augmentation ideal are the elements without
constant terms. -/
theorem mem_smul_top_iff {y : (W.stabilisation N w hexact hW).Space} :
    y ∈ (RingHom.ker constantCoeff : Ideal (MvPolynomial W.BoundaryVar k)) •
        (⊤ : Submodule (MvPolynomial W.BoundaryVar k) (W.stabilisation N w hexact hW).Space) ↔
      ∀ S, constantCoeff ((show W.Space k from y) S) = 0 := by
  constructor
  · intro hy
    induction hy using Submodule.smul_induction_on' with
    | smul r hr z _ =>
      intro S
      show constantCoeff (W.boundaryInclusion k r * (show W.Space k from z) S) = 0
      rw [map_mul, boundaryInclusion, constantCoeff_rename, RingHom.mem_ker.1 hr, zero_mul]
    | add y _ z _ hy hz =>
      intro S
      show constantCoeff ((show W.Space k from y) S + (show W.Space k from z) S) = 0
      rw [map_add, hy, hz, add_zero]
  · intro hy
    let y' : W.Space k := y
    have e : ∀ S, ∃ r ∈ (RingHom.ker constantCoeff : Ideal (MvPolynomial W.BoundaryVar k)),
        W.boundaryInclusion k r = y' S := fun S => by
      obtain ⟨r, hr⟩ := W.boundaryInclusion_surjective k (y' S)
      refine ⟨r, RingHom.mem_ker.2 ?_, hr⟩
      rw [← constantCoeff_rename (fun v : W.BoundaryVar => (⟨Sum.inl v.1, v.2⟩ : W.Var))]
      exact (congrArg constantCoeff hr).trans (hy S)
    choose r hr hre using e
    have hy' : y = ∑ S ∈ y'.support, r S •
        (show (W.stabilisation N w hexact hW).Space from Finsupp.single S 1) := by
      refine y'.sum_single.symm.trans (Finset.sum_congr rfl fun S _ => ?_)
      rw [← hre]
      exact Finsupp.ext fun T => by
        show _ = W.boundaryInclusion k (r S) * (Finsupp.single S 1 : W.Space k) T
        by_cases hT : S = T
        · subst hT
          simp
        · simp [hT]
    rw [hy']
    exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem_smul (hr S) Submodule.mem_top

/-- The differential is zero modulo the augmentation ideal. -/
theorem d_mem_smul_top (hN : ∀ v, W.size v ≤ N) (x : (W.stabilisation N w hexact hW).Space) :
    (W.stabilisation N w hexact hW).d x ∈
      (RingHom.ker constantCoeff : Ideal (MvPolynomial W.BoundaryVar k)) •
        (⊤ : Submodule (MvPolynomial W.BoundaryVar k) (W.stabilisation N w hexact hW).Space) := by
  classical
  refine mem_smul_top_iff.2 fun T => ?_
  obtain ⟨y, rfl⟩ : ∃ y : W.Space k, (show (W.stabilisation N w hexact hW).Space from y) = x :=
    ⟨x, rfl⟩
  show constantCoeff (Koszul.differential (W.rowLeft k N) (W.rowRight k) y T) = 0
  have h := fun r => W.constantCoeff_rows_eq_zero k hN r
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, Finsupp.add_apply, map_add, hy, hz, add_zero]
  | single S p =>
    rw [Koszul.differential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul,
      map_mul, Finsupp.finsetSum_apply, map_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
    rw [Finsupp.single_apply]
    split_ifs <;> simp [(h r).1, (h r).2]

/-- **Without inner segments a piece of the homology at the augmentation ideal has the sets of
rows of its parity and degree as a basis.** -/
theorem nonempty_homologyPiece_equiv (hN : ∀ v, W.size v ≤ N) (ε : ZMod 2) (j : ℤ) :
    Nonempty (W.homologyPiece N w hexact hW (RingHom.ker constantCoeff) ε j ≃ₗ[k]
      ({S : Finset (Fin W.numRows) // (S.card : ZMod 2) = ε ∧ W.genDegree N S = j} → k)) := by
  classical
  set C' := W.stabilisation N w hexact hW
  set J : Ideal (MvPolynomial W.BoundaryVar k) := RingHom.ker constantCoeff
  have hcyc : ∀ z, z ∈ C'.cycles J := fun z => by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.mk_eq_zero _).2 (d_mem_smul_top hN x)
  let L : C'.Space →ₗ[MvPolynomial W.BoundaryVar k] C'.homology J :=
    { toFun := fun x => Submodule.Quotient.mk ⟨Submodule.Quotient.mk x, hcyc _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hd : LinearMap.range C'.d ≤ J • ⊤ := by
    rintro _ ⟨y, rfl⟩
    exact d_mem_smul_top hN y
  have hL : ∀ x y : C'.Space, L x = L y ↔ ∀ T, constantCoeff ((show W.Space k from x) T) =
      constantCoeff ((show W.Space k from y) T) := fun x y => by
    rw [← sub_eq_zero, ← map_sub]
    refine (homologyClass_eq_zero_iff (hcyc _)).trans ?_
    rw [sup_eq_right.2 hd, mem_smul_top_iff]
    refine forall_congr' fun T => ?_
    show constantCoeff ((show W.Space k from x) T - (show W.Space k from y) T) = 0 ↔ _
    rw [map_sub, sub_eq_zero]
  let P : Finset (Fin W.numRows) → Prop := fun S =>
    (S.card : ZMod 2) = ε ∧ W.genDegree N S = j
  let ext : ({S // P S} → k) →ₗ[k] W.Space k := Fintype.linearCombination k fun S =>
    (Finsupp.single S.1 1 : W.Space k)
  have hext : ∀ c T, constantCoeff (ext c T) = if h : P T then c ⟨T, h⟩ else 0 := fun c T => by
    simp only [ext, Fintype.linearCombination_apply, Finsupp.finsetSum_apply, map_sum,
      Finsupp.smul_apply]
    split_ifs with hT
    · rw [Finset.sum_eq_single ⟨T, hT⟩ (fun S _ hS => ?_) (by simp)]
      · simp [Algebra.smul_def]
      · rw [Finsupp.single_eq_of_ne fun e => hS (Subtype.ext e.symm), smul_zero, map_zero]
    · refine Finset.sum_eq_zero fun S _ => ?_
      rw [Finsupp.single_eq_of_ne (fun e => hT (by rw [e]; exact S.2)), smul_zero, map_zero]
  have hmem : ∀ c, ext c ∈ W.piece k N ε j := fun c => by
    rw [show ext c = ∑ S, c S • (Finsupp.single S.1 1 : W.Space k) from
      Fintype.linearCombination_apply _ _ _]
    exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (single_mem_piece S.2.1
      (by rw [S.2.2, sub_self]; exact isWeightedHomogeneous_one k _))
  let Φ : ({S // P S} → k) →ₗ[k] W.homologyPiece N w hexact hW J ε j :=
    { toFun := fun c => ⟨L (show C'.Space from ext c), _, hcyc _, hmem c, rfl⟩
      map_add' := fun c c' => Subtype.ext
        ((congrArg L (map_add ext c c')).trans (map_add L _ _))
      map_smul' := fun c c' => Subtype.ext <| by
        refine (congrArg L ((map_smul ext c c').trans (Finsupp.ext fun T => ?_))).trans
          (map_smul L (C c) _)
        exact (Algebra.smul_def _ _).trans
          (congrArg (· * (ext c' T)) ((W.boundaryInclusion k).commutes c).symm) }
  refine ⟨(LinearEquiv.ofBijective Φ ⟨fun c c' e => ?_, fun q => ?_⟩).symm⟩
  · funext S
    have h := (hL _ _).1 (congrArg Subtype.val e) S.1
    rw [hext, hext, dif_pos S.2, dif_pos S.2] at h
    exact h
  · obtain ⟨x, hx, hxp, e⟩ := q.2
    refine ⟨fun S => constantCoeff ((show W.Space k from x) S.1), Subtype.ext ?_⟩
    refine ((hL _ _).2 fun T => ?_).trans e
    rw [hext]
    split_ifs with hT
    · rfl
    · by_cases hε : (T.card : ZMod 2) = ε
      · exact ((hxp T).2.coeff_eq_zero 0 (by
          rw [map_zero]
          exact fun e => hT ⟨hε, (sub_eq_zero.1 e.symm).symm⟩)).symm
      · rw [(hxp T).1 hε, map_zero]

end MarkedWeb

/-- The web with one mark at each place, from the source to the target. -/
def straightWeb (l : List ℕ) : MarkedWeb (Fin l.length ⊕ Fin l.length) (endColour l l) where
  Inner := Empty
  colInner := Empty.elim
  numVertices := l.length
  outs i := [Sum.inl (Sum.inr i)]
  ins i := [Sum.inl (Sum.inl i)]
  outs_ne_nil _ := List.cons_ne_nil _ _
  ins_ne_nil _ := List.cons_ne_nil _ _
  balanced i := rfl
  outs_nodup := by
    simp [List.nodup_flatten, List.pairwise_ofFn]
    exact fun i j hij => hij.ne'
  ins_nodup := by
    simp [List.nodup_flatten, List.pairwise_ofFn]
    exact fun i j hij => hij.ne'
  inner_mem s := s.elim
  boundary_mem b := by
    rcases b with i | i <;> simp [List.mem_flatten, List.mem_ofFn]

instance (l : List ℕ) : IsEmpty (straightWeb l).Inner :=
  inferInstanceAs (IsEmpty Empty)

variable {k : Type} [Field k] [CharZero k]

/-- The rows of the straight web are exact. -/
theorem isExact_rowRight_straightWeb (l : List ℕ) :
    Koszul.IsExact ((straightWeb l).rowRight k) := by
  refine (straightWeb l).isExact_of_rank (RingHom.id _)
    (Sum.elim (Sum.elim (fun _ => 1) fun _ => 0) Empty.elim) (fun v s hs t ht => ?_)
    (fun v s hs t ht => ?_) (fun _ _ _ => Polynomial.map_id) fun s => ?_
  · obtain rfl := List.mem_singleton.1 hs
    obtain rfl := List.mem_singleton.1 ht
    rfl
  · obtain rfl := List.mem_singleton.1 hs
    obtain rfl := List.mem_singleton.1 ht
    exact Nat.zero_lt_one
  · rw [Polynomial.map_id]
    exact (straightWeb l).segmentPoly_mem_coeffSub s fun v hv => hv

/-- The straight web has the potential of the ends. -/
theorem sum_rowLeft_mul_rowRight_straightWeb (l : List ℕ) (N : ℕ) :
    ∑ r, (straightWeb l).rowLeft k N r * (straightWeb l).rowRight k r =
      (straightWeb l).boundaryInclusion k (endPotential k l l N) := by
  rw [MarkedWeb.sum_rowLeft_mul_rowRight_eq_flatten, endPotential, map_sub, map_sum, map_sum]
  refine congrArg₂ (· - ·) ?_ ?_ <;>
  · rw [List.map_flatten, List.sum_flatten, List.map_map]
    refine (congrArg List.sum List.map_ofFn).trans (List.sum_ofFn.trans ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MarkedWeb.boundaryInclusion_boundaryPower]
    exact List.sum_singleton

omit [CharZero k] in
/-- The vertices of the straight web have the sizes of the labels. -/
theorem size_straightWeb {N : ℕ} {l : List ℕ} (hN : ∀ c ∈ l, c ≤ N) (v) :
    (straightWeb l).size v ≤ N := by
  show List.sum [endColour l l (Sum.inr v)] ≤ N
  rw [List.sum_singleton]
  exact hN _ (List.getElem_mem _)

section Identity

open PresentedBicategory SymModel

variable {M : ℕ} {l : List ℕ} (h : wordAct (webAct M) [] (some l) = some l) {N : ℕ}

omit [CharZero k] in
/-- The place of the only region of the identity. -/
theorem regionLabels_nil (r : ℕ) : regionLabels M [] l r = l := by
  simp [regionLabels]

/-- A pair of two lists of single segments. -/
theorem mem_zip_singletons {α β : Type*} {a b : ℕ} {f : Fin a → α} {g : Fin b → β}
    {p : List α × List β}
    (hp : p ∈ (singletons ((List.finRange a).map f)).zip
      (singletons ((List.finRange b).map g))) :
    ∃ (i : Fin a) (j : Fin b), (i : ℕ) = j ∧ p = ([f i], [g j]) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  simp only [singletons, List.length_zip, List.length_map, List.length_finRange,
    lt_min_iff] at hi
  exact ⟨⟨i, hi.1⟩, ⟨i, hi.2⟩, rfl, by simp [singletons]⟩

/-- The pairs of two lists of single segments at one place. -/
theorem singleton_mem_zip {α β : Type*} {a b : ℕ} (f : Fin a → α) (g : Fin b → β) {i : Fin a}
    {j : Fin b} (hij : (i : ℕ) = j) :
    ([f i], [g j]) ∈ (singletons ((List.finRange a).map f)).zip
      (singletons ((List.finRange b).map g)) :=
  List.mem_iff_getElem.2 ⟨i, by simp [singletons]; omega, by
    simp [singletons]
    exact congrArg g (Fin.ext hij)⟩

/-- A segment of the identity at its place at an end. -/
def nilEnd : WordSegment M [] l l → Fin l.length ⊕ Fin l.length :=
  Sum.elim id fun x => Sum.inr (Fin.cast (congrArg List.length (regionLabels_nil (M := M) x.1))
    x.2)

/-- The image of a list of one segment of positive colour. -/
theorem map_live_singleton {B β : Type} {col : B → ℕ} (W : MarkedWeb B col)
    (f : B ⊕ W.Inner → β) {s : B ⊕ W.Inner} {c : ℕ} (hc : W.colour s = c) :
    (W.live [s]).map f = if c = 0 then [] else [f s] := by
  subst hc
  by_cases h0 : W.colour s = 0 <;> simp [MarkedWeb.live, h0]

/-- Equal lists are joined. -/
theorem joinedLists_of_eq {B : Type} {col : B → ℕ} (W : MarkedWeb B col)
    {m m' : List (B ⊕ W.Inner)} (e : m = m') : W.JoinedLists m m' :=
  ⟨m, List.Perm.refl _, e ▸ List.forall₂_same.2 fun a _ => Relation.EqvGen.refl a⟩

/-- A vertex with one segment of positive colour on each side is a mark. -/
theorem straight_of_mem_wordVertices {s t : (Fin l.length ⊕ Fin l.length) ⊕ (wordWeb h).Inner}
    (hst : ([s], [t]) ∈ wordVertices M [] l l) (hs : (wordWeb h).colour s ≠ 0)
    (ht : (wordWeb h).colour t ≠ 0) : (wordWeb h).Straight s t := by
  obtain ⟨v, hv, e⟩ := List.mem_iff_getElem.1 hst
  refine ⟨⟨v, hv⟩, ?_, ?_⟩
  · refine (congrArg (fun q => (wordWeb h).live q.1) e).trans ?_
    exact ((List.map_id _).symm.trans (map_live_singleton _ id rfl)).trans (if_neg hs)
  · refine (congrArg (fun q => (wordWeb h).live q.2) e).trans ?_
    exact ((List.map_id _).symm.trans (map_live_singleton _ id rfl)).trans (if_neg ht)

/-- The segment of the region of the identity at a place. -/
def nilRegion (i : Fin l.length) : (wordWeb h).Inner :=
  ⟨0, Fin.cast (congrArg List.length (regionLabels_nil (M := M) _).symm) i⟩

/-- It has the colour of its place. -/
theorem colour_nilRegion (i : Fin l.length) :
    (wordWeb h).colour (Sum.inr (nilRegion h i)) = l[(i : ℕ)] :=
  ((List.getElem_of_eq (regionLabels_nil (M := M) 0) _).trans rfl :)

/-- At a place of positive colour the target, the region and the source are joined by marks. -/
theorem straight_nilRegion {i : Fin l.length} (hi : l[(i : ℕ)] ≠ 0) :
    (wordWeb h).Straight (Sum.inl (Sum.inr i)) (Sum.inr (nilRegion h i)) ∧
      (wordWeb h).Straight (Sum.inr (nilRegion h i)) (Sum.inl (Sum.inl i)) := by
  have hc := colour_nilRegion h i ▸ hi
  refine ⟨straight_of_mem_wordVertices h (List.mem_append_left _ (List.mem_append_left _
      (singleton_mem_zip _ _ (j := (nilRegion h i).2) rfl))) hi hc,
    straight_of_mem_wordVertices h (List.mem_append_right _
      (singleton_mem_zip _ _ (i := (nilRegion h i).2) rfl)) hc hi⟩

/-- **The identity and the straight web have the same vertices up to marks.** -/
def nilSegmentEquiv : MarkedWeb.SegmentEquiv (wordWeb h) (straightWeb l) where
  toMap :=
    { seg := fun s => Sum.inl (nilEnd s)
      seg_inl := fun b => rfl
      colour_seg := fun s _ => by
        rcases s with b | ⟨r, p⟩
        · rfl
        · exact (List.getElem_of_eq (regionLabels_nil (M := M) (r : ℕ)).symm _).trans rfl
      vertex := fun v => by
        have hv : ((wordWeb h).outs v, (wordWeb h).ins v) ∈ wordVertices M [] l l :=
          List.getElem_mem v.isLt
        rcases (List.mem_append.1 hv).imp_left List.mem_append.1 with (hv | hv) | hv
        · obtain ⟨i, j, hij, e⟩ := mem_zip_singletons hv
          obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
          have hc : (wordWeb h).colour (Sum.inr ⟨0, j⟩) = l[(i : ℕ)] :=
            ((List.getElem_of_eq (regionLabels_nil (M := M) 0) _).trans
              (getElem_congr rfl hij.symm _) :)
          refine Or.inl (joinedLists_of_eq _ ?_)
          rw [e₁, e₂]
          refine (map_live_singleton _ _ (c := l[(i : ℕ)]) rfl).trans
            (Eq.trans ?_ (map_live_singleton _ _ hc).symm)
          exact congrArg (fun b => if l[(i : ℕ)] = 0 then [] else [b])
            (congrArg (Sum.inl ∘ Sum.inr) (Fin.ext hij))
        · obtain ⟨i, -⟩ := List.mem_flatMap.1 hv
          exact i.elim0
        · obtain ⟨i, j, hij, e⟩ := mem_zip_singletons hv
          obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
          have hc : (wordWeb h).colour (Sum.inr ⟨Fin.last _, i⟩) = l[(j : ℕ)] :=
            ((List.getElem_of_eq (regionLabels_nil (M := M) _) _).trans
              (getElem_congr rfl hij _) :)
          refine Or.inr ⟨j, joinedLists_of_eq _ ?_, joinedLists_of_eq _ ?_⟩
          · rw [e₁]
            refine (map_live_singleton _ _ hc).trans (Eq.trans ?_
              ((List.map_id _).symm.trans (map_live_singleton (straightWeb l) id
                (c := l[(j : ℕ)]) (s := Sum.inl (Sum.inr j)) rfl)).symm)
            exact congrArg (fun b => if l[(j : ℕ)] = 0 then [] else [b])
              (congrArg (Sum.inl ∘ Sum.inr) (Fin.ext hij))
          · rw [e₂]
            exact (map_live_singleton _ _ (c := l[(j : ℕ)]) rfl).trans
              ((List.map_id _).symm.trans (map_live_singleton (straightWeb l) id
                (c := l[(j : ℕ)]) (s := Sum.inl (Sum.inl j)) rfl)).symm }
  invMap :=
    { seg := Sum.elim Sum.inl Empty.elim
      seg_inl := fun b => rfl
      colour_seg := fun s _ => by
        rcases s with b | t
        · rfl
        · exact t.elim
      vertex := fun v => Or.inl ⟨_, List.Perm.refl _, by
        have e₁ := map_live_singleton (straightWeb l)
          (Sum.elim (Sum.inl : _ → _ ⊕ (wordWeb h).Inner) Empty.elim)
          (s := Sum.inl (Sum.inr v)) (c := l[(v : ℕ)]) rfl
        have e₂ := map_live_singleton (straightWeb l)
          (Sum.elim (Sum.inl : _ → _ ⊕ (wordWeb h).Inner) Empty.elim)
          (s := Sum.inl (Sum.inl v)) (c := l[(v : ℕ)]) rfl
        by_cases h0 : l[(v : ℕ)] = 0
        · rw [if_pos h0] at e₁ e₂
          exact e₁.symm ▸ e₂.symm ▸ List.Forall₂.nil
        · rw [if_neg h0] at e₁ e₂
          exact e₁.symm ▸ e₂.symm ▸ List.Forall₂.cons
            (Relation.EqvGen.trans _ _ _ (.rel _ _ (straight_nilRegion h h0).1)
              (.rel _ _ (straight_nilRegion h h0).2)) .nil⟩ }
  left_joined s hs := by
    rcases s with b | ⟨r, p⟩
    · exact Relation.EqvGen.refl _
    · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (straight_nilRegion h
        (i := Fin.cast (congrArg List.length (regionLabels_nil (M := M) _)) p)
        (fun e => hs ((List.getElem_of_eq (regionLabels_nil (M := M) 0) _).trans e))).1)
  right_joined s _ := by
    rcases s with b | t
    · exact Relation.EqvGen.refl _
    · exact t.elim

variable (k) in
/-- A polynomial in the segments of the identity as one in its ends. -/
def nilRetraction : MvPolynomial (wordWeb h).Var k →ₐ[k]
    MvPolynomial (Σ b, Fin (endColour l l b)) k :=
  rename fun v => ⟨nilEnd v.1, ((nilSegmentEquiv h).toMap.varMap v).2⟩

omit [CharZero k] in
/-- **On the identity every polynomial is one in the ends modulo the rows.** -/
theorem sub_nilRetraction_mem (p : MvPolynomial (wordWeb h).Var k) :
    (wordWeb h).boundaryInclusion k (nilRetraction k h p) - p ∈
      Ideal.span (Set.range ((wordWeb h).rowRight k)) := by
  have e : (straightWeb l).boundaryInclusion k (nilRetraction k h p) =
      (nilSegmentEquiv h).toMap.polyMap k p := by
    rw [nilRetraction, MarkedWeb.boundaryInclusion, rename_rename]
    rfl
  have := (nilSegmentEquiv h).polyMap_sub_mem (k := k) p
  rwa [← e, MarkedWeb.SegmentMap.polyMap_boundaryInclusion] at this

omit [CharZero k] in
/-- The straight web has no shift. -/
theorem shift_straightWeb : (straightWeb l).shift = 0 :=
  neg_eq_zero.2 (Finset.sum_eq_zero fun v _ => by
    simp [straightWeb, MarkedWeb.pairProductSum])

variable (N) in
/-- **A piece of the homology of the identity at the augmentation ideal** has as a basis the sets
of rows of the straight web of its parity and degree. -/
theorem nonempty_wordHomologyPiece_equiv (hN : ∀ c ∈ l, c ≤ N) (ε : ZMod 2) (j : ℤ) :
    Nonempty ((wordWeb h).homologyPiece N (endPotential k l l N) (isExact_rowRight_wordWeb h)
        (sum_rowLeft_mul_rowRight_wordWeb h N) (RingHom.ker constantCoeff) ε j ≃ₗ[k]
      ({S : Finset (Fin (straightWeb l).numRows) //
        (S.card : ZMod 2) = ε ∧ (straightWeb l).genDegree N S = j} → k)) := by
  obtain ⟨e₀⟩ := MarkedWeb.nonempty_homologyPiece_equiv
    (W := straightWeb l) (k := k) (hexact := isExact_rowRight_straightWeb l)
    (hW := sum_rowLeft_mul_rowRight_straightWeb l N) (size_straightWeb hN) ε j
  let J := RingHom.ker (constantCoeff (R := k) (σ := Σ b, Fin (endColour l l b)))
  let e :=
    (nilSegmentEquiv h).homologyEquiv (hexact := isExact_rowRight_wordWeb h)
      (hW := sum_rowLeft_mul_rowRight_wordWeb h N) (hexact' := isExact_rowRight_straightWeb l)
      (hW' := sum_rowLeft_mul_rowRight_straightWeb l N) J
  have hshift : (wordWeb h).shift = 0 :=
    (shift_wordWeb h).trans (neg_eq_zero.2 rfl)
  let A := (wordWeb h).homologyPiece N (endPotential k l l N) (isExact_rowRight_wordWeb h)
    (sum_rowLeft_mul_rowRight_wordWeb h N) J ε j
  let A' := (straightWeb l).homologyPiece N (endPotential k l l N)
    (isExact_rowRight_straightWeb l) (sum_rowLeft_mul_rowRight_straightWeb l N) J ε j
  have hfwd : ∀ q ∈ A, e.toLinearMap q ∈ A' := fun q hq => by
    have := (nilSegmentEquiv h).toMap.homologyMap_quotMap_mem_homologyPiece
      (hexact' := isExact_rowRight_straightWeb l)
      (hW' := sum_rowLeft_mul_rowRight_straightWeb l N) hq
    rwa [shift_straightWeb, hshift, sub_self, add_zero] at this
  have hbwd : ∀ q ∈ A', e.symm.toLinearMap q ∈ A := fun q hq => by
    have := (nilSegmentEquiv h).invMap.homologyMap_quotMap_mem_homologyPiece
      (hexact' := isExact_rowRight_wordWeb h)
      (hW' := sum_rowLeft_mul_rowRight_wordWeb h N) hq
    rwa [shift_straightWeb, hshift, sub_self, add_zero] at this
  let φ : A ≃ₗ[k] A' :=
    { toFun := fun q => ⟨e.toLinearMap q.1, hfwd q.1 q.2⟩
      invFun := fun q => ⟨e.symm.toLinearMap q.1, hbwd q.1 q.2⟩
      left_inv := fun q => Subtype.ext (e.symm_apply_apply q.1)
      right_inv := fun q => Subtype.ext (e.apply_symm_apply q.1)
      map_add' := fun q q' => Subtype.ext (e.toLinearMap.map_add q.1 q'.1)
      map_smul' := fun c q => Subtype.ext (e.toLinearMap.map_smul (C c) q.1) }
  exact ⟨φ.trans e₀⟩

end Identity

section Values

open PresentedBicategory SymModel

variable {M : ℕ} {w w' : List WebStep} {l l' : List ℕ} {N : ℕ}
  (h : wordAct (webAct M) w (some l) = some l') (h' : wordAct (webAct M) w' (some l) = some l')

/-- **The values on the identity**: the two parities of the homology have the degrees of the sets
of rows of the straight web. -/
theorem nonempty_wordHomology_equiv_degrees (hw : w = []) (hN : ∀ c ∈ l, c ≤ N) (j : ℤ) :
    Nonempty
      (((wordWeb h).homologyPiece N (endPotential k l l' N) (isExact_rowRight_wordWeb h)
          (sum_rowLeft_mul_rowRight_wordWeb h N) (RingHom.ker constantCoeff) 0 j ×
        (wordWeb h).homologyPiece N (endPotential k l l' N) (isExact_rowRight_wordWeb h)
          (sum_rowLeft_mul_rowRight_wordWeb h N) (RingHom.ker constantCoeff) 1 j) ≃ₗ[k]
        ({b : Finset (Fin (straightWeb l).numRows) // (straightWeb l).genDegree N b = j} → k)) := by
  classical
  subst hw
  obtain rfl : l = l' := Option.some.inj h
  obtain ⟨e₀⟩ := nonempty_wordHomologyPiece_equiv (k := k) h N hN 0 j
  obtain ⟨e₁⟩ := nonempty_wordHomologyPiece_equiv (k := k) h N hN 1 j
  let g := fun S : {S // (straightWeb l).genDegree N S = j} => (S.1.card : ZMod 2) = 0
  let f : ∀ ε, (∀ z : ZMod 2, z = ε ↔ ((z = 0) ↔ ε = 0)) := by decide
  let s₀ : {S // g S} ≃ {S : Finset (Fin (straightWeb l).numRows) //
      (S.card : ZMod 2) = 0 ∧ (straightWeb l).genDegree N S = j} :=
    { toFun := fun S => ⟨S.1.1, S.2, S.1.2⟩, invFun := fun S => ⟨⟨S.1, S.2.2⟩, S.2.1⟩ }
  let s₁ : {S // ¬g S} ≃ {S : Finset (Fin (straightWeb l).numRows) //
      (S.card : ZMod 2) = 1 ∧ (straightWeb l).genDegree N S = j} :=
    { toFun := fun S => ⟨S.1.1, (f 1 _).2 (iff_of_false S.2 one_ne_zero), S.1.2⟩
      invFun := fun S => ⟨⟨S.1, S.2.2⟩, fun e => one_ne_zero (S.2.1.symm.trans e)⟩ }
  exact ⟨((e₀.prodCongr e₁).trans ((LinearEquiv.funCongrLeft k k s₀).prodCongr
    (LinearEquiv.funCongrLeft k k s₁))).trans
      ((LinearEquiv.sumArrowLequivProdArrow _ _ k k).symm.trans
        (LinearEquiv.funCongrLeft k k (Equiv.sumCompl g).symm))⟩

variable {K : Type} [Field K] [Algebra k K] {x : Fin M → K} {hx : AlgebraicIndependent k x}
  {hl : l.sum ≤ M}

/-- **Foams of non-zero degree between identities act by zero.** -/
theorem homologyMap_foamQuotMap_nil_eq_zero (hw : w = []) (hw' : w' = []) {m : FoamCell k}
    {d : ℤ} {hm : m ∈ cells k (webAct M) FoamGen.reg FoamGen.dom FoamGen.cod (some l) w w'}
    (hdeg : m ∈ PreCell.homogeneousPart k FoamGen.degree d) (hd : d ≠ 0) :
    Koszul.Stabilisation.homologyMap
      (RingHom.ker (constantCoeff (R := k) (σ := Σ b, Fin (endColour l l' b))))
      (foamQuotMap h h' hx hl N m hm) = 0 := by
  subst hw
  subst hw'
  obtain rfl : l = l' := Option.some.inj h
  obtain rfl : h' = h := rfl
  obtain ⟨Q, hQ, hQm⟩ := exists_homogeneous_foamQuotMap h' h' (hx := hx) (hl := hl) N (hm := hm)
    hdeg (P := 1) (j := (wordWeb h').shift) (by
      rw [sub_self]
      exact isWeightedHomogeneous_one k _)
  rw [add_sub_cancel_left] at hQ
  set r := nilRetraction k h' Q
  have hr : r ∈ RingHom.ker constantCoeff := by
    refine RingHom.mem_ker.2 ?_
    show constantCoeff (rename _ Q) = 0
    rw [constantCoeff_rename, constantCoeff_eq]
    exact hQ.coeff_eq_zero 0 (by simpa using hd.symm)
  have key : ∀ P : MvPolynomial (wordWeb h').Var k,
      bimoduleClass h' N P = nilRetraction k h' P • bimoduleClass h' N 1 := fun P => by
    rw [← bimoduleClass_boundaryInclusion_mul, mul_one]
    exact ((Submodule.Quotient.eq _).2 (sub_nilRetraction_mem h' P)).symm
  have e : foamQuotMap h' h' hx hl N m hm = r • LinearMap.id := ext_wordClass h' fun P => by
    show foamQuotMap h' h' hx hl N m hm (bimoduleClass h' N P) = r • bimoduleClass h' N P
    rw [key P, map_smul, hQm, key Q]
    exact smul_comm _ _ _
  refine LinearMap.ext fun q => ?_
  refine (LinearMap.congr_fun ((congrArg (Koszul.Stabilisation.homologyMap _) e).trans
    ((Koszul.Stabilisation.homologyMap_smul _ r _).trans
      (congrArg (r • ·) (Koszul.Stabilisation.homologyMap_id _)))) q).trans ?_
  exact Koszul.Stabilisation.smul_homology_eq_zero _ hr q

end Values

section Classes

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory SymModel FoamTwoCategory

variable {M : ℕ} {a b : NFoamDiagrams k M} {l l' : List ℕ}
  (ha : eraseObject (label a) = some l) (N : ℕ) {K : Type} [Field K] [Algebra k K] {x : Fin M → K}
  (hx : AlgebraicIndependent k x) (hl : l.sum ≤ M) {f g : a ⟶ b}
  (hf : wordAct (webAct M) (word f) (some l) = some l')
  (hg : wordAct (webAct M) (word g) (some l) = some l')

/-- **Classes of non-zero degree between identities act by zero.** -/
theorem foamHomologyMap_eq_zero_of_nil (wf : word f = []) (wg : word g = [])
    {η : f ⟶ g} {d : ℤ} (hη : η ∈ Grading.deg f g d) (hd : d ≠ 0) :
    foamHomologyMap ha N
      (RingHom.ker (constantCoeff (R := k) (σ := Σ b, Fin (endColour l l' b)))) hx hl hf hg η =
        0 := by
  obtain ⟨ρ, hρ, hdeg, e⟩ := Hom₂.mem_degree_iff.1 hη
  rw [show η = foam f g ρ from e.symm.trans (foam_eq_mk hρ).symm,
    foamHomologyMap_foam ha N _ hx hl hf hg hρ]
  exact homologyMap_foamQuotMap_nil_eq_zero _ _ wf wg hdeg hd

end Classes

end FoamCat

end
