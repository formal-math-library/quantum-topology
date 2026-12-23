import Canon.Lemmas.FloerLinks.Webster.CrossingRows

/-!
# The map of a crossing of two neighbouring ends

The graphical calculus sends a positive crossing of two neighbouring ends to the braiding beside
the identities of the other ends, built up one end at a time.  So the functionals of the triples
after it have the values of the recursion.

## Main definitions

* `FloerLinks.Webster.rowBeside`: a map of rows with more ends on its right.
* `FloerLinks.Webster.swapRow`: the braiding of the two ends on the right of a row.

## Main results

* `FloerLinks.Webster.hasCrossingValues_id`: the identity has the values of the recursion.
* `FloerLinks.Webster.hasCrossingValues_rowBeside_swapRow`: the crossing has them.
* `FloerLinks.Webster.rowBeside_eq`: a map beside the ends of a list is the map beside their row.
-/

universe u

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR.CupCap QuantumGroup RibbonDiagramB

attribute [local instance high] instBEqOfDecidableEq

section Coherence

variable {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V]

/-- The projection of the free monoidal category commutes with tensoring from the left. -/
theorem project_map_whiskerLeft (X : FreeMonoidalCategory (V × Bool))
    {Y Z : FreeMonoidalCategory (V × Bool)} (f : Y ⟶ Z) :
    (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map (X ◁ f) =
      RibbonDiagramB.obj X ◁ (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map f := by
  induction f using Quotient.inductionOn
  rfl

/-- The projection of the free monoidal category commutes with tensoring from the right. -/
theorem project_map_whiskerRight {Y Z : FreeMonoidalCategory (V × Bool)} (f : Y ⟶ Z)
    (X : FreeMonoidalCategory (V × Bool)) :
    (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map (f ▷ X) =
      (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map f ▷ RibbonDiagramB.obj X := by
  induction f using Quotient.inductionOn
  rfl

/-- The rebracketing of a row with one more end in front. -/
theorem rowJoin_cons (x : V × Bool) (L M : List (V × Bool)) :
    rowJoin (x :: L) M = rowSplit [x] L ▷ RibbonDiagramB.obj (listRow M) ≫
      (α_ _ _ _).hom ≫ RibbonDiagramB.obj (listRow [x]) ◁ rowJoin L M ≫ rowJoin [x] (L ++ M) :=
  (congrArg (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map
    (Subsingleton.elim (joinRow (x :: L) M) (splitRow [x] L ▷ listRow M ≫
      (α_ (listRow [x]) (listRow L) (listRow M)).hom ≫
        listRow [x] ◁ joinRow L M ≫ joinRow [x] (L ++ M)))).trans
    (by simp only [CategoryTheory.Functor.map_comp, project_map_whiskerLeft,
      project_map_whiskerRight]; rfl)

/-- The rebracketing of two ends in front of a row. -/
theorem rowJoin_pair (x y : V × Bool) (M : List (V × Bool)) :
    rowJoin [x, y] M = (α_ _ _ _).hom ≫
      RibbonDiagramB.obj (listRow [x]) ◁ rowJoin [y] M ≫ rowJoin [x] (y :: M) :=
  (congrArg (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map
    (Subsingleton.elim (joinRow [x, y] M) ((α_ (listRow [x]) (listRow [y]) (listRow M)).hom ≫
      listRow [x] ◁ joinRow [y] M ≫ joinRow [x] (y :: M)))).trans
    (by erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      project_map_whiskerLeft]; rfl)

/-- The rebracketing of a row with one end in front taken apart. -/
theorem rowSplit_cons (x : V × Bool) (L M : List (V × Bool)) :
    rowSplit (x :: L) M = rowSplit [x] (L ++ M) ≫
      RibbonDiagramB.obj (listRow [x]) ◁ rowSplit L M ≫
        (α_ _ _ _).inv ≫ rowJoin [x] L ▷ RibbonDiagramB.obj (listRow M) :=
  (congrArg (FreeMonoidalCategory.project RibbonDiagramB.signedObj).map
    (Subsingleton.elim (splitRow (x :: L) M) (splitRow [x] (L ++ M) ≫
      listRow [x] ◁ splitRow L M ≫ (α_ (listRow [x]) (listRow L) (listRow M)).inv ≫
        joinRow [x] L ▷ listRow M))).trans
    (by simp only [CategoryTheory.Functor.map_comp, project_map_whiskerLeft,
      project_map_whiskerRight]; rfl)

/-- A map beside a row, with one more end in front. -/
theorem rowSplit_whiskerLeft_rowJoin_cons (x : V × Bool) (L : List (V × Bool))
    {M M' : List (V × Bool)}
    (f : RibbonDiagramB.obj (listRow M) ⟶ RibbonDiagramB.obj (listRow M')) :
    rowSplit (x :: L) M ≫ RibbonDiagramB.obj (listRow (x :: L)) ◁ f ≫ rowJoin (x :: L) M' =
      rowSplit [x] (L ++ M) ≫ RibbonDiagramB.obj (listRow [x]) ◁
        (rowSplit L M ≫ RibbonDiagramB.obj (listRow L) ◁ f ≫ rowJoin L M') ≫
          rowJoin [x] (L ++ M') := by
  rw [rowSplit_cons x L M, rowJoin_cons x L M', Category.assoc, Category.assoc, Category.assoc]
  congr 1
  rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    Category.assoc]
  congr 1
  erw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, rowJoin_comp_rowSplit,
    id_whiskerRight, Category.id_comp, tensor_whiskerLeft]
  simp

end Coherence

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {q : ℤ[T;T⁻¹]ˣ} {w : List I} (col : Colouring C hC hN q w)

/-- A map of rows with the ends of a list on its right. -/
def rowBeside {K K' : List ((I → ℕ) × Bool)} (f : endRow col K ⟶ endRow col K') :
    (P : List ((I → ℕ) × Bool)) → (endRow col (P ++ K) ⟶ endRow col (P ++ K'))
  | [] => f
  | a :: P => endUncons col a (P ++ K) ≫ endObj col a ◁ rowBeside f P ≫ endCons col a (P ++ K')

variable {ε : ∀ a, Module.Dual ℤ[T;T⁻¹] (endObj col a).obj.V} {L : ℕ → I → ℤ}
  {z : ℤ[T;T⁻¹]ˣ} {D : ℤ} (hε : IsTopFunctional col ε L) (hz : z ^ D = q)

include hε hz

/-- The ends of a list on the right of a map keep the values of the recursion. -/
theorem hasCrossingValues_rowBeside {K₀ K : List ((I → ℕ) × Bool)} {ns ms : List ℕ}
    (hns : List.Forall₂ (fun m a => L m = endWeight a (C := C) (w := w)) ns K₀)
    {f : endRow col K₀ ⟶ endRow col K} {c : ℤ[T;T⁻¹]}
    (h : HasCrossingValues col ε L z D f c ms ns) :
    ∀ {ps : List ℕ} {P : List ((I → ℕ) × Bool)},
      List.Forall₂ (fun m a => L m = endWeight a (C := C) (w := w)) ps P → (ps ++ ns).Nodup →
      HasCrossingValues col ε L z D (rowBeside col f P) c (ps ++ ms) (ps ++ ns)
  | _, _, .nil, _ => h
  | _, _, .cons (b := a) (l₂ := P) hm hps, hnd => by
    rw [List.cons_append, List.nodup_cons] at hnd
    refine hasCrossingValues_cons hε hz (List.rel_append hps hns)
      (hasCrossingValues_rowBeside hns h hps hnd.2) hm hnd.1 _ fun x y => ?_
    exact congrArg (fun t => (endCons col a (P ++ K)).hom.1
      ((endObj col a ◁ rowBeside col f P).hom.1 t)) (endUncons_endCons col a (P ++ K₀) _)

/-- The identity of a row has the values of the recursion. -/
theorem hasCrossingValues_id : ∀ {ns : List ℕ} {K : List ((I → ℕ) × Bool)},
    List.Forall₂ (fun m a => L m = endWeight a (C := C) (w := w)) ns K → ns.Nodup →
      HasCrossingValues col ε L z D (𝟙 (endRow col K)) 1 ns ns
  | _, _, .nil, _ => hasCrossingValues_nil
  | _, _, .cons hm hns, hnd => by
    rw [List.nodup_cons] at hnd
    exact hasCrossingValues_cons hε hz hns (hasCrossingValues_id hns hnd.2) hm hnd.1 _
      fun _ _ => rfl

omit hε hz

variable {S : STData C hC hN w} (col : Colouring C hC hN S.q w)

/-- The braiding of the two ends on the right of a row. -/
def swapRow (b a : (I → ℕ) × Bool) (K : List ((I → ℕ) × Bool)) :
    endRow col (b :: a :: K) ⟶ endRow col (a :: b :: K) :=
  letI : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q) :=
    (S.datum.laurentRibbon S.qRoot_eq).braided
  rowSplit [signed col.obj b, signed col.obj a] (K.map (signed col.obj)) ≫
    (β_ (endObj col b) (endObj col a)).hom ▷ endRow col K ≫
      rowJoin [signed col.obj a, signed col.obj b] (K.map (signed col.obj))

/-- The braiding exchanges a highest weight vector with a vector of a given weight. -/
theorem swapRow_apply {b a : (I → ℕ) × Bool} (K : List ((I → ℕ) × Bool))
    {v : (endObj col b).obj.V} {ξ₀ : I → ℤ} (hv : v ∈ (endObj col b).obj.weight ξ₀)
    (hE : ∀ (i : I) (n : ℕ), n ≠ 0 → (endObj col b).obj.ρ (RestrictedUq.E
      (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] S.q i n) v = 0)
    {ξ : I → ℤ} {x : (endObj col a).obj.V} (hx : x ∈ (endObj col a).obj.weight ξ)
    (y : (endRow col K).obj.V) :
    (swapRow col b a K).hom.1 ((endCons col b (a :: K)).hom.1
        (v ⊗ₜ[ℤ[T;T⁻¹]] (endCons col a K).hom.1 (x ⊗ₜ[ℤ[T;T⁻¹]] y))) =
      (S.datum.qRoot ^ S.datum.form ξ₀ ξ : ℤ[T;T⁻¹]ˣ).1 • (endCons col a (b :: K)).hom.1
        (x ⊗ₜ[ℤ[T;T⁻¹]] (endCons col b K).hom.1 (v ⊗ₜ[ℤ[T;T⁻¹]] y)) := by
  let _ : BraidedCategory (FreeLusztigRep (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q) :=
    (S.datum.laurentRibbon S.qRoot_eq).braided
  have hc : FreeLusztigRep.IsRMatrixBraiding S.datum :=
    (S.datum.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent S.qRoot_eq).exists.choose_spec.1
  let J := rowJoin [signed col.obj a, signed col.obj b] (K.map (signed col.obj))
  let J' := rowJoin [signed col.obj b, signed col.obj a] (K.map (signed col.obj))
  let Sp := rowSplit [signed col.obj b, signed col.obj a] (K.map (signed col.obj))
  have h1 : Sp.hom.1 (J'.hom.1 ((v ⊗ₜ[ℤ[T;T⁻¹]] x) ⊗ₜ[ℤ[T;T⁻¹]] y)) =
      (v ⊗ₜ[ℤ[T;T⁻¹]] x) ⊗ₜ[ℤ[T;T⁻¹]] y :=
    congrArg (fun φ : (endObj col b ⊗ endObj col a) ⊗ endRow col K ⟶
        (endObj col b ⊗ endObj col a) ⊗ endRow col K =>
          φ.hom.1 ((v ⊗ₜ[ℤ[T;T⁻¹]] x) ⊗ₜ[ℤ[T;T⁻¹]] y))
      (rowJoin_comp_rowSplit [signed col.obj b, signed col.obj a] (K.map (signed col.obj)))
  have hJ' : J'.hom.1 ((v ⊗ₜ[ℤ[T;T⁻¹]] x) ⊗ₜ[ℤ[T;T⁻¹]] y) =
      (endCons col b (a :: K)).hom.1 (v ⊗ₜ[ℤ[T;T⁻¹]] (endCons col a K).hom.1 (x ⊗ₜ[ℤ[T;T⁻¹]] y)) :=
    congrArg (fun φ : (endObj col b ⊗ endObj col a) ⊗ endRow col K ⟶ endRow col (b :: a :: K) =>
        φ.hom.1 ((v ⊗ₜ[ℤ[T;T⁻¹]] x) ⊗ₜ[ℤ[T;T⁻¹]] y))
      (rowJoin_pair (signed col.obj b) (signed col.obj a) (K.map (signed col.obj)))
  have hJ : J.hom.1 ((x ⊗ₜ[ℤ[T;T⁻¹]] v) ⊗ₜ[ℤ[T;T⁻¹]] y) =
      (endCons col a (b :: K)).hom.1 (x ⊗ₜ[ℤ[T;T⁻¹]] (endCons col b K).hom.1 (v ⊗ₜ[ℤ[T;T⁻¹]] y)) :=
    congrArg (fun φ : (endObj col a ⊗ endObj col b) ⊗ endRow col K ⟶ endRow col (a :: b :: K) =>
        φ.hom.1 ((x ⊗ₜ[ℤ[T;T⁻¹]] v) ⊗ₜ[ℤ[T;T⁻¹]] y))
      (rowJoin_pair (signed col.obj a) (signed col.obj b) (K.map (signed col.obj)))
  rw [← hJ', ← hJ]
  refine (congrArg (fun t => J.hom.1
    (((β_ (endObj col b) (endObj col a)).hom ▷ endRow col K).hom.1 t)) h1).trans ?_
  refine (congrArg (fun t => J.hom.1 (t ⊗ₜ[ℤ[T;T⁻¹]] y))
    (hc (endObj col b) (endObj col a) ξ₀ ξ v x hv hx hE)).trans ?_
  refine (congrArg J.hom.1 (TensorProduct.smul_tmul' _ _ _).symm).trans ?_
  exact map_smul J.hom.1 _ _

omit hε in
/-- **The crossing of two neighbouring ends** has the values of the recursion, up to the power
of the root of `q` of the two highest weights. -/
theorem hasCrossingValues_rowBeside_swapRow {D : ℤ} (hD : S.datum.qRoot ^ D = S.q)
    {ε : ∀ a, Module.Dual ℤ[T;T⁻¹] (endObj col a).obj.V} (hε : IsTopFunctional col ε L)
    (hE : ∀ a (i : I) (n : ℕ), n ≠ 0 → (endObj col a).obj.ρ (RestrictedUq.E
      (ReductiveDatum.simplyConnected C hC hN).latticeDatum ℤ[T;T⁻¹] S.q i n)
        (col.signedVec a) = 0)
    {a b : (I → ℕ) × Bool} {K P : List ((I → ℕ) × Bool)} {na nb : ℕ} {ns ps : List ℕ}
    (hns : List.Forall₂ (fun m a => L m = endWeight a (C := C) (w := w)) ns K)
    (hps : List.Forall₂ (fun m a => L m = endWeight a (C := C) (w := w)) ps P)
    (ha : L na = endWeight a (C := C) (w := w)) (hb : L nb = endWeight b (C := C) (w := w))
    (hnd : (ps ++ nb :: na :: ns).Nodup) :
    HasCrossingValues col ε L S.datum.qRoot D (rowBeside col (swapRow col b a K) P)
      (S.datum.qRoot ^ S.datum.form (endWeight b (C := C) (w := w))
        (endWeight a (C := C) (w := w)) : ℤ[T;T⁻¹]ˣ).1
      (ps ++ na :: nb :: ns) (ps ++ nb :: na :: ns) := by
  have h := (List.nodup_append.1 hnd).2.1
  rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or] at h
  have hid : HasCrossingValues col ε L S.datum.qRoot D (𝟙 (endRow col (b :: K))) 1 (nb :: ns)
      (nb :: ns) :=
    hasCrossingValues_id col hε hD (List.Forall₂.cons hb hns) (List.nodup_cons.2 ⟨h.1.2, h.2.2⟩)
  have hswap := hasCrossingValues_swap hε hD hns ha hb h.2.1
    (fun ξ => S.datum.form (endWeight b (C := C) (w := w)) ξ) hid (swapRow col b a K)
    fun ξ x hx y => swapRow_apply col K (hε.mem b) (hE b) hx y
  exact hasCrossingValues_rowBeside col hε hD (List.Forall₂.cons hb (List.Forall₂.cons ha hns))
    hswap hps hnd

omit [DecidableEq I] in
/-- A map beside an end between equal rows. -/
theorem rowSplit_eqToHom_rowJoin {V : Type*} [Category V] [MonoidalCategory V]
    [RightRigidCategory V] (x : V × Bool) {N₁ N₂ M₁ M₂ : List (V × Bool)} (h₁ : N₁ = M₁)
    (h₂ : M₂ = N₂)
    (g : RibbonDiagramB.obj (listRow M₁) ⟶ RibbonDiagramB.obj (listRow M₂)) :
    rowSplit [x] N₁ ≫ RibbonDiagramB.obj (listRow [x]) ◁
        (eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J)) h₁) ≫ g ≫
          eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J)) h₂)) ≫ rowJoin [x] N₂ =
      eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow (x :: J))) h₁) ≫
        (rowSplit [x] M₁ ≫ RibbonDiagramB.obj (listRow [x]) ◁ g ≫ rowJoin [x] M₂) ≫
          eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow (x :: J))) h₂) := by
  subst h₁ h₂
  simp

omit [DecidableEq I] in
/-- A map beside the ends of a list is the map beside their row. -/
theorem rowBeside_eq {q : ℤ[T;T⁻¹]ˣ} (col : Colouring C hC hN q w)
    {K K' : List ((I → ℕ) × Bool)} (f : endRow col K ⟶ endRow col K') :
    ∀ P : List ((I → ℕ) × Bool),
      rowSplit (P.map (signed col.obj)) (K.map (signed col.obj)) ≫
          RibbonDiagramB.obj (listRow (P.map (signed col.obj))) ◁ f ≫
            rowJoin (P.map (signed col.obj)) (K'.map (signed col.obj)) =
        eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J))
            (List.map_append (f := signed col.obj) (l₁ := P) (l₂ := K)).symm) ≫
          rowBeside col f P ≫ eqToHom (congrArg (fun J => RibbonDiagramB.obj (listRow J))
            (List.map_append (f := signed col.obj) (l₁ := P) (l₂ := K')))
  | [] => by
    show (λ_ (endRow col K)).inv ≫ 𝟙_ _ ◁ f ≫ (λ_ (endRow col K')).hom = _
    rw [id_whiskerLeft]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    exact ((Category.id_comp _).trans (Category.comp_id f)).symm
  | a :: P => by
    refine (rowSplit_whiskerLeft_rowJoin_cons (signed col.obj a) (P.map (signed col.obj)) f).trans ?_
    rw [rowBeside_eq col f P]
    exact rowSplit_eqToHom_rowJoin (signed col.obj a) List.map_append.symm List.map_append
      (rowBeside col f P)

end FloerLinks.Webster
