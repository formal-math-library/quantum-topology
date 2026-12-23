import Canon.Lemmas.FloerLinks.Webster.CrossingRowMap

/-!
# The vectors of triples and the map of a positive crossing in rows of ends

The vector of a Stendhal triple is the vector of its groups of black strands, and the
Reshetikhin–Turaev map of a positive crossing is the braiding of two neighbouring ends beside the
others.

## Main results

* `FloerLinks.Webster.projectiveVector_eq_rowVec`
* `FloerLinks.Webster.rtHom_positive_eq`
-/

universe u

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup RibbonDiagramB

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I}

section Vectors

variable {q : ℤ[T;T⁻¹]ˣ} (col : Colouring C hC hN q w)

omit [DecidableEq I] in
/-- The rebracketing of one end and equalities of rows commute. -/
theorem rowJoin_rowCast (a : (I → ℕ) × Bool)
    {N N' : List (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] q × Bool)}
    (h : N = N') (x : (RibbonDiagramB.obj (listRow [signed col.obj a])).obj.V)
    (y : (RibbonDiagramB.obj (listRow N)).obj.V) :
    (rowJoin [signed col.obj a] N').hom.1 (x ⊗ₜ[ℤ[T;T⁻¹]] rowCast h y) =
      rowCast (congrArg (signed col.obj a :: ·) h)
        ((rowJoin [signed col.obj a] N).hom.1 (x ⊗ₜ[ℤ[T;T⁻¹]] y)) := by
  subst h
  rfl

omit [DecidableEq I] in
/-- The vector of a list of ends with their groups is that of the groups. -/
theorem rowCast_listVec : ∀ E : List (((I → ℕ) × Bool) × List I), E ≠ [] →
    rowCast (q := q) (List.map_map (g := signed col.obj) (f := Prod.fst) (l := E)).symm
        (listVec col E) = rowVec col (E.map Prod.fst) (E.map Prod.snd)
  | [a], _ => by
    show applyF (endRow col [a.1]).obj a.2 (col.signedVec a.1) = applyF (endRow col [a.1]).obj a.2
      ((endCons col a.1 []).hom.1 (col.signedVec a.1 ⊗ₜ[ℤ[T;T⁻¹]] (1 : ℤ[T;T⁻¹])))
    exact congrArg (applyF (endRow col [a.1]).obj a.2) (one_smul ℤ[T;T⁻¹] _).symm
  | a :: b :: E, _ => by
    have h := rowCast_listVec (b :: E) (by simp)
    show _ = applyF (endRow col (a.1 :: (b :: E).map Prod.fst)).obj a.2
      ((endCons col a.1 ((b :: E).map Prod.fst)).hom.1
        (col.signedVec a.1 ⊗ₜ[ℤ[T;T⁻¹]] rowVec col ((b :: E).map Prod.fst) ((b :: E).map Prod.snd)))
    rw [← h]
    refine Eq.trans ?_ (congrArg (applyF _ a.2) (rowJoin_rowCast col a.1
      (List.map_map (g := signed col.obj) (f := Prod.fst) (l := b :: E)).symm
      (col.signedVec a.1) (listVec col (b :: E)))).symm
    exact hom_applyF (eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J))
      (List.map_map (g := signed col.obj) (f := Prod.fst) (l := a :: b :: E)).symm)) a.2 _

variable {n : ℕ} (r : Fin n → (I → ℕ) × Bool)

/-- The ends of a row, from right to left. -/
abbrev endList : List ((I → ℕ) × Bool) :=
  List.ofFn fun a : Fin n => r a.rev

/-- The groups of black strands of a triple, from right to left. -/
abbrev groupList {ν : Multiset I} (t : StendhalTriple (labels C w r) ν) : List (List I) :=
  List.ofFn fun a : Fin n => blacksAfter t a.rev

omit [DecidableEq I] in
/-- The ends of a row as a row of ribbon graphs. -/
theorem map_endList : (endList r).map (signed col.obj) = rowList col.obj r :=
  List.map_ofFn

omit [DecidableEq I] in
/-- The vector of a triple without black strands left of all ends is that of its groups. -/
theorem projectiveVector_eq_rowVec {ν : Multiset I} (t : StendhalTriple (labels C w r) ν)
    (ht : kappaOrCard t 0 = 0) :
    projectiveVector col r t =
      rowCast (map_endList col r) (rowVec col (endList r) (groupList r t)) := by
  refine (if_pos ht).trans ?_
  have hK : (endsOf r t).map Prod.fst = endList r := by
    rw [endsOf, List.map_ofFn]
    rfl
  have hB : (endsOf r t).map Prod.snd = groupList r t := by
    rw [endsOf, List.map_ofFn]
    rfl
  have key : ∀ (E : List (((I → ℕ) × Bool) × List I)) (N : List _)
      (h₁ : E.map (fun e => signed col.obj e.1) = N)
      (h₂ : (E.map Prod.fst).map (signed col.obj) = N),
      rowCast (q := q) h₁ (listVec col E) =
        rowCast h₂ (rowVec col (E.map Prod.fst) (E.map Prod.snd)) := by
    intro E N h₁ h₂
    subst h₁
    cases E with
    | nil => rfl
    | cons e E =>
      rw [← rowCast_listVec col (e :: E) (by simp)]
      exact (congrArg (fun φ : RibbonDiagramB.obj (listRow ((e :: E).map fun e => signed col.obj e.1))
          ⟶ RibbonDiagramB.obj (listRow ((e :: E).map fun e => signed col.obj e.1)) =>
        φ.hom.1 (listVec col (e :: E))) ((eqToHom_trans _ _).trans (eqToHom_refl _ rfl))).symm
  refine (key (endsOf r t) (rowList col.obj r) (map_endsOf col r t)
    (by rw [hK, map_endList])).trans ?_
  clear key
  generalize (endsOf r t).map Prod.fst = K at hK ⊢
  generalize (endsOf r t).map Prod.snd = B at hB ⊢
  subst hK hB
  rfl

end Vectors

variable {S : STData C hC hN w} (col : Colouring C hC hN S.q w)

/-- The value of the slice of a crossing beside other ends. -/
theorem calculusMap_slice_crossing {L R : List (FreeLusztigRep
      (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q × Bool)}
    (x y : FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q × Bool)
    {K K' : List (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q × Bool)}
    (hK : K = L ++ ([x, y] ++ R)) (hK' : K' = L ++ ([y, x] ++ R)) :
    calculusMap S.datum S.qRoot_eq (slice (GraphCat.homMk (RibbonDiagramB.crossing
        (FreeMonoidalCategory.of x) (FreeMonoidalCategory.of y)) :
          graphRow [x, y] ⟶ graphRow [y, x]) hK hK') =
      (eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J)) hK) ≫
        (rowSplit L ([x, y] ++ R) ≫ RibbonDiagramB.obj (listRow L) ◁
          (rowSplit [x, y] R ≫
            (letI : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN)
                ℤ[T;T⁻¹] S.q) := (S.datum.laurentRibbon S.qRoot_eq).braided
            (β_ (RibbonDiagramB.signedObj x) (RibbonDiagramB.signedObj y)).hom) ▷
              RibbonDiagramB.obj (listRow R) ≫ rowJoin [y, x] R) ≫ rowJoin L ([y, x] ++ R)) ≫
        eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J)) hK'.symm)).hom.1 := by
  subst hK hK'
  let _ : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN)
    ℤ[T;T⁻¹] S.q) := (S.datum.laurentRibbon S.qRoot_eq).braided
  simp only [slice, eqToHom_refl, Category.id_comp, Category.comp_id]
  show (rowSplit L ([x, y] ++ R) ≫ (𝟙 (RibbonDiagramB.obj (listRow L)) ⊗ₘ
      (rowSplit [x, y] R ≫ ((β_ (RibbonDiagramB.signedObj x) (RibbonDiagramB.signedObj y)).hom ⊗ₘ
        𝟙 (RibbonDiagramB.obj (listRow R))) ≫ rowJoin [y, x] R)) ≫
          rowJoin L ([y, x] ++ R)).hom.1 = _
  rw [id_tensorHom]
  erw [tensorHom_id]
  rfl

omit [DecidableEq I] in
/-- A slice depends only on the rows beside it. -/
theorem slice_congr {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V]
    {K K' L L' R R' M M' : List (V × Bool)} (f : graphRow M ⟶ graphRow M') (hL : L = L')
    (hR : R = R') (h₁ : K = L ++ (M ++ R)) (h₂ : K' = L ++ (M' ++ R))
    (h₁' : K = L' ++ (M ++ R')) (h₂' : K' = L' ++ (M' ++ R')) :
    slice f h₁ h₂ = slice f h₁' h₂' := by
  subst hL hR
  rfl

variable {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i : Fin (n - 1))

/-- The ends on the right of a crossing. -/
abbrev crossingPre : List ((I → ℕ) × Bool) :=
  (endList r).take (n - 2 - i)

/-- The ends on the left of a crossing. -/
abbrev crossingPost : List ((I → ℕ) × Bool) :=
  (endList r).drop (n - 2 - i + 2)

/-- The row of the ends around a crossing. -/
theorem map_crossingEnds (x y : (I → ℕ) × Bool) :
    (crossingPre r i ++ x :: y :: crossingPost r i).map (signed col.obj) =
      (rowList col.obj r).take (n - 2 - i) ++
        ([signed col.obj x, signed col.obj y] ++ (rowList col.obj r).drop (n - 2 - i + 2)) := by
  rw [List.map_append, List.map_cons, List.map_cons, List.map_take, List.map_drop, map_endList]
  rfl

/-- **The map of a positive crossing** is the braiding of its two ends beside the others. -/
theorem rtHom_positive_eq (h : rowList col.obj r =
      (crossingPre r i ++ r (KLRAlgebra.hi i) :: r (KLRAlgebra.lo i) :: crossingPost r i).map
        (signed col.obj))
    (h' : (crossingPre r i ++ r (KLRAlgebra.lo i) :: r (KLRAlgebra.hi i) :: crossingPost r i).map
        (signed col.obj) = rowList col.obj (r ∘ ⇑(crossingPerm i)⁻¹)) :
    rtHom col (.positive r i (.nil _)) = rowCast h' ∘ₗ
      (rowBeside col (swapRow col (r (KLRAlgebra.hi i)) (r (KLRAlgebra.lo i)) (crossingPost r i))
        (crossingPre r i)).hom.1 ∘ₗ rowCast h := by
  have hL : (rowList col.obj r).take (n - 2 - i) = (crossingPre r i).map (signed col.obj) := by
    rw [List.map_take, map_endList]
  have hR : (rowList col.obj r).drop (n - 2 - i + 2) =
      (crossingPost r i).map (signed col.obj) := by
    rw [List.map_drop, map_endList]
  have hK := rowList_eq_append col.obj r (n - 2 - i) (KLRAlgebra.hi i) (KLRAlgebra.lo i)
    (by have := i.isLt; show (i : ℕ) + 1 + (n - 2 - i) + 1 = n; omega)
    (by have := i.isLt; show (i : ℕ) + (n - 2 - i) + 2 = n; omega)
  rw [hL, hR] at hK
  have hK' := rowList_crossingPerm col.obj r i
  rw [hL, hR] at hK'
  have key : rtHom col (.positive r i (.nil _)) = calculusMap S.datum S.qRoot_eq
      (slice (GraphCat.homMk (RibbonDiagramB.crossing
        (FreeMonoidalCategory.of (signed col.obj (r (KLRAlgebra.hi i))))
        (FreeMonoidalCategory.of (signed col.obj (r (KLRAlgebra.lo i))))) :
          graphRow [signed col.obj (r (KLRAlgebra.hi i)), signed col.obj (r (KLRAlgebra.lo i))] ⟶
            graphRow [signed col.obj (r (KLRAlgebra.lo i)), signed col.obj (r (KLRAlgebra.hi i))])
        hK hK') := by
    refine (congrArg (calculusMap S.datum S.qRoot_eq) (Category.comp_id _)).trans ?_
    exact congrArg (calculusMap S.datum S.qRoot_eq) (slice_congr _ hL hR _ _ hK hK')
  rw [key, calculusMap_slice_crossing]
  show (eqToHom _ ≫ (rowSplit _ _ ≫ _ ◁ swapRow col (r (KLRAlgebra.hi i)) (r (KLRAlgebra.lo i))
      (crossingPost r i) ≫ rowJoin _ _) ≫ eqToHom _).hom.1 = _
  rw [rowBeside_eq]
  exact congrArg (fun φ : RibbonDiagramB.obj (rowObj col.obj r) ⟶
      RibbonDiagramB.obj (rowObj col.obj (r ∘ ⇑(crossingPerm i)⁻¹)) => φ.hom.1)
    ((congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _)).trans
      ((eqToHom_trans_assoc _ _ _).trans
        (congrArg (eqToHom _ ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg (rowBeside col _ _ ≫ ·) (eqToHom_trans _ _))))))

end FloerLinks.Webster
