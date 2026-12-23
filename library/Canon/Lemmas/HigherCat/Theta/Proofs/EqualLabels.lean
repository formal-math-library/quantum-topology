import Canon.Bridge.Proofs.HigherCat.Theta.Gluing
import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.FreeMonoidNerve

/-!
# The same label on all edges

Let `G` be a diagram of spaces in two variables, a Segal space in the first with a zeroth level that
is constant up to weak equivalence.  If evaluation at `y` is a weak equivalence on the coherent
transformations from a diagram of sets `Y` to each level of `G`, then so is evaluation at the
simplex `Δ[m]` with all labels `y` on those from the simplices with labels in `Y` to `G`.

By the Segal condition it is enough to look at vertices and edges.  A vertex carries no label, and
an edge with labels is glued from `Δ[1] × Y` by collapsing `Y` over the two vertices.

## Main results

* `HigherCat.labelledSimplices.isWeakEquivalence_evalAt`
-/

open CategoryTheory Simplicial Opposite Limits

universe u

namespace HigherCat

open coherentNat

section General

variable {D : Type} [SmallCategory D] {G : D ⥤ SSet.{u}} {P Q : D ⥤ Type u} {c : D}

/-- The map out of a represented diagram that an element gives. -/
def ofElement (x : P.obj c) : corepresented.{u} c ⟶ P :=
  (uliftCoyonedaEquiv.{u} (X := op c) (F := P)).symm x

theorem ofElement_comp (x : P.obj c) (α : P ⟶ Q) : ofElement x ≫ α = ofElement (α.app c x) := by
  refine (uliftCoyonedaEquiv.{u} (X := op c) (F := Q)).injective ?_
  refine (uliftCoyonedaEquiv_comp _ _).trans ?_
  rw [ofElement, Equiv.apply_symm_apply, ofElement, Equiv.apply_symm_apply]

theorem ofElement_map {d : D} (f : c ⟶ d) (x : P.obj c) :
    ofElement (P.map f x) = corepresented.map f ≫ ofElement x :=
  uliftCoyonedaEquiv_symm_map f x

namespace coherentNat

theorem res_comp {S T U : D ⥤ Type u} (α : S ⟶ T) (β : T ⟶ U) (G : D ⥤ SSet.{u}) :
    res (α ≫ β) G = res β G ≫ res α G := by
  rw [← precomp_comp, ← Functor.whiskerRight_comp]

/-- Restriction along the map of an element is evaluation there, up to weak equivalence. -/
theorem isWeakEquivalence_res_ofElement_iff (x : P.obj c) :
    IsWeakEquivalence (res (ofElement x) G) ↔
      IsWeakEquivalence (evalAt (F := P ⋙ discrete) (G := G) c x) := by
  have h := (corepresented.universalElement.{u} c).isWeakEquivalence_evalAt G
  have e : res (ofElement x) G ≫ evalAt (F := corepresented.{u} c ⋙ discrete) c (ULift.up (𝟙 c)) =
      evalAt (F := P ⋙ discrete) c x :=
    (precomp_evalAt (F := P ⋙ discrete) _ c _).trans
      (congrArg (evalAt (F := P ⋙ discrete) c) (Functor.map_id_apply P c x))
  rw [← e]
  exact ⟨fun hx => hx.comp h, fun hx => h.of_comp_right hx⟩

variable (hG : ∀ d, SSet.KanComplex (G.obj d)) {U V W I : Subfunctor P}

include hG

/-- If `U` and `V` generate `W` together, the square of restrictions to them and to their
intersection is a homotopy pullback square. -/
theorem Generates.isHomotopyPullback (h : Generates G (U ⊔ V) W) (hI : U ⊓ V = I) (hU : U ≤ W)
    (hV : V ≤ W) (hIU : I ≤ U) (hIV : I ≤ V) :
    IsHomotopyPullback (res (Subfunctor.homOfLe hU) G) (res (Subfunctor.homOfLe hV) G)
      (res (Subfunctor.homOfLe hIU) G) (res (Subfunctor.homOfLe hIV) G) := by
  subst hI
  have hs := isHomotopyPullback_res_sup hG U V
  refine Iff.mpr (isHomotopyPullback_iff_of_isWeakEquivalence h.2 (isWeakEquivalence_id _)
    (isWeakEquivalence_id _) (isWeakEquivalence_id _) ?_ ?_ ?_ ?_ ?_ hs.w) hs
  all_goals rfl

/-- A map to a union of two disjoint subdiagrams that `G` sees as an equivalence over both of them
is an equivalence for `G`. -/
theorem isWeakEquivalence_res_of_disjoint {A : D ⥤ Type u} (hUV : Disjoint U V)
    (g : A ⟶ (U ⊔ V).toFunctor)
    (hU : IsWeakEquivalence (res (U.fromPreimage (g ≫ (U ⊔ V).ι)) G))
    (hV : IsWeakEquivalence (res (V.fromPreimage (g ≫ (U ⊔ V).ι)) G)) :
    IsWeakEquivalence (res g G) := by
  set f := g ≫ (U ⊔ V).ι
  have (d : D) : IsIso (((U ⊓ V).fromPreimage f).app d) := (isIso_iff_bijective _).2
    ⟨fun x => (hUV.le_bot d x.2).elim, fun x => (hUV.le_bot d x.2).elim⟩
  have := NatIso.isIso_of_isIso_app ((U ⊓ V).fromPreimage f)
  have := isIso_res (G := G) ((U ⊓ V).fromPreimage f)
  have hA : U.preimage f ⊔ V.preimage f = ⊤ := top_le_iff.1 fun d x _ => (g.app d x).2
  have := (Subfunctor.eq_top_iff_isIso _).1 hA
  have := isIso_res (G := G) (U.preimage f ⊔ V.preimage f).ι
  have h : IsWeakEquivalence (res ((U.preimage f ⊔ V.preimage f).ι ≫ g) G) :=
    (isHomotopyPullback_res_sup hG U V).isWeakEquivalence_of_map
      (isHomotopyPullback_res_sup hG (U.preimage f) (V.preimage f)) hU hV
      (isWeakEquivalence_of_isIso (res ((U ⊓ V).fromPreimage f) G)) rfl rfl rfl rfl
  rw [res_comp] at h
  exact (isWeakEquivalence_of_isIso _).of_comp_right h

end coherentNat

end General

namespace labelledSimplices

variable {E : Type} [SmallCategory E] {m : ℕ} {Y : E ⥤ Type u}
  {G : SimplexCategoryᵒᵖ × E ⥤ SSet.{u}} {e : E}

section Segal

/-- The simplices between the vertices `a` and `b` with labels in `Y`. -/
abbrev between (Y : E ⥤ Type u) (m a b : ℕ) : Subfunctor (labelledSimplices fun _ : Fin m => Y) :=
  part a b fun _ => ⊤

theorem between_le {a b a' b' : ℕ} (ha : a' ≤ a) (hb : b ≤ b') :
    between Y m a b ≤ between Y m a' b' :=
  fun _ _ hx => ⟨ha.trans hx.1, hx.2.1.trans hb, hx.2.2⟩

/-- The simplex `a, …, b` of `Δ[m]` with the label `y` on all edges. -/
def interval (y : Y.obj e) {a b n : ℕ} (hn : a + n = b) (hb : b ≤ m) :
    (between Y m a b).toFunctor.obj (op ⦋n⦌, e) :=
  ⟨{ simplex := SimplexCategory.subinterval a n (hn.trans_le hb), label := fun _ _ _ => y },
    Nat.le_add_left _ _, ((Nat.add_comm _ _).trans hn).le, fun _ _ _ => trivial⟩

/-- The faces of an interval are intervals. -/
theorem map_interval (y : Y.obj e) {a b n a' b' n' : ℕ} (hn : a + n = b) (hb : b ≤ m)
    (hn' : a' + n' = b') (hb' : b' ≤ m) (h : between Y m a' b' ≤ between Y m a b) (f : ⦋n'⦌ ⟶ ⦋n⦌)
    (hf : ∀ i : Fin (n' + 1), ((f.toOrderHom i : Fin (n + 1)) : ℕ) + a = i + a') :
    (between Y m a b).toFunctor.map
        ((f.op, 𝟙 e) : ((op ⦋n⦌, e) : SimplexCategoryᵒᵖ × E) ⟶ (op ⦋n'⦌, e)) (interval y hn hb) =
      (Subfunctor.homOfLe h).app _ (interval y hn' hb') := by
  refine Subtype.ext (LabelledSimplex.ext' ?_ fun _ _ _ _ _ => ?_)
  · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
    exact hf i
  · exact Functor.map_id_apply Y e y

theorem res_homOfLe_interval (y : Y.obj e) {a b n a' b' n' : ℕ} (hn : a + n = b) (hb : b ≤ m)
    (hn' : a' + n' = b') (hb' : b' ≤ m) (h : between Y m a' b' ≤ between Y m a b) (f : ⦋n'⦌ ⟶ ⦋n⦌)
    (hf : ∀ i : Fin (n' + 1), ((f.toOrderHom i : Fin (n + 1)) : ℕ) + a = i + a') :
    res (Subfunctor.homOfLe h) G ≫ res (ofElement (interval y hn' hb')) G =
      res (ofElement (interval y hn hb)) G ≫
        (CategoryTheory.Prod.sectL _ e ⋙ cobar G).map f.op := by
  refine (res_comp _ _ G).symm.trans (Eq.trans ?_ (res_comp _ _ G))
  rw [ofElement_comp, ← map_interval y hn hb hn' hb' h f hf, ofElement_map]
  rfl

/-- The coherent transformations out of represented diagrams satisfy the Segal condition of `G`. -/
theorem isHomotopyPullback_cobar (hS : IsSegalSpace (CategoryTheory.Prod.sectL _ e ⋙ G))
    (p q : ℕ) : IsHomotopyPullback
      ((CategoryTheory.Prod.sectL _ e ⋙ cobar G).map
        (SimplexCategory.subinterval (n := p + q) 0 p (by omega)).op)
      ((CategoryTheory.Prod.sectL _ e ⋙ cobar G).map
        (SimplexCategory.subinterval (n := p + q) p q le_rfl).op)
      ((CategoryTheory.Prod.sectL _ e ⋙ cobar G).map
        (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p)).op)
      ((CategoryTheory.Prod.sectL _ e ⋙ cobar G).map (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0).op) := by
  have h := hS.2 p q
  let η := Functor.whiskerLeft (CategoryTheory.Prod.sectL SimplexCategoryᵒᵖ e) (cobar.unit G)
  have hη : ∀ k, IsWeakEquivalence (η.app k) := fun k => cobar.isWeakEquivalence_unit_app G _
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (hη _) (hη _) (hη _) (hη _)
    (η.naturality _) (η.naturality _) (η.naturality _) (η.naturality _) h.w ?_).1 h
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
  exact congrArg (fun f => (CategoryTheory.Prod.sectL _ e ⋙ cobar G).map (Quiver.Hom.op f))
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => Fin.ext (Nat.zero_add p).symm)))

/-- If `G` sees two adjacent intervals as represented, it sees their union as represented. -/
theorem isWeakEquivalence_res_interval_add (hK : ∀ p, SSet.KanComplex (G.obj p))
    (hS : ∀ e, IsSegalSpace (CategoryTheory.Prod.sectL _ e ⋙ G)) (hY : ∀ e, Nonempty (Y.obj e))
    (y : Y.obj e) {a b c p q : ℕ} (hp : a + p = b) (hq : b + q = c) (hc : c ≤ m)
    (h₀ : IsWeakEquivalence (res (ofElement (interval y (add_zero b) (by omega : b ≤ m))) G))
    (h₁ : IsWeakEquivalence (res (ofElement (interval y hp (by omega : b ≤ m))) G))
    (h₂ : IsWeakEquivalence (res (ofElement (interval y hq hc)) G)) :
    IsWeakEquivalence (res (ofElement (interval y (by omega : a + (p + q) = c) hc)) G) := by
  have hab : a ≤ b := by omega
  have hbc : b ≤ c := by omega
  have hI : between Y m a b ⊓ between Y m b c = between Y m b b :=
    le_antisymm (fun _ _ hx => ⟨hx.2.1, hx.1.2⟩)
      (le_inf (between_le hab le_rfl) (between_le le_rfl hbc))
  have sq := Generates.isHomotopyPullback hK (generates_intervals (X := fun _ : Fin m => Y)
    (R := fun _ => ⊤) hK hS (fun _ e => (hY e).elim fun y => ⟨y, trivial⟩) hab le_rfl hbc) hI
      (between_le le_rfl hbc) (between_le hab le_rfl) (between_le hab le_rfl)
      (between_le le_rfl hbc)
  refine sq.isWeakEquivalence_of_map (isHomotopyPullback_cobar (hS e) p q) h₁ h₂ h₀
    (res_homOfLe_interval y _ _ _ _ _ _ fun i => rfl)
    (res_homOfLe_interval y _ _ _ _ _ _ fun i => ?_)
    (res_homOfLe_interval y _ _ _ _ _ _ fun i => ?_)
    (res_homOfLe_interval y _ _ _ _ _ _ fun i => ?_)
  · change (i : ℕ) + p + a = i + b
    omega
  · change p + a = i + b
    omega
  · change 0 + b = i + b
    omega

end Segal

variable {i₀ : E} (hi : IsInitial i₀) (hc : ∀ e, IsWeakEquivalence
  (G.map ((𝟙 (op ⦋0⦌), hi.to e) : ((op ⦋0⦌, i₀) : SimplexCategoryᵒᵖ × E) ⟶ (op ⦋0⦌, e))))

section Vertex

/-- A vertex of `Δ[m]` is represented by the initial object: it has no label. -/
def vertexUniversal (Y : E ⥤ Type u) {a : ℕ} (ha : a ≤ m) :
    UniversalElement (between Y m a a).toFunctor ((op ⦋0⦌, i₀) : SimplexCategoryᵒᵖ × E) where
  elt := ⟨{ simplex := SimplexCategory.subinterval a 0 ha
            label := fun j h h' => absurd (h'.trans_le (le_of_eq_of_le rfl h)) (lt_irrefl _) },
    (Nat.zero_add a).ge, (Nat.zero_add a).le, fun _ _ _ => trivial⟩
  arrow {d} _ := ((SimplexCategory.const d.1.unop ⦋0⦌ 0).op, hi.to d.2)
  map_arrow {d} p := by
    refine Subtype.ext (LabelledSimplex.ext' ?_ fun j _ _ h h' => ?_)
    · refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext ?_))
      refine (Nat.zero_add a).trans (le_antisymm (p.2.1.trans ?_) (le_trans ?_ p.2.2.1))
      · exact Fin.le_def.1 (p.1.simplex.toOrderHom.monotone (Fin.zero_le j))
      · exact Fin.le_def.1 (p.1.simplex.toOrderHom.monotone (Fin.le_last j))
    · exact absurd (h'.trans_le (p.2.2.1.trans (p.2.1.trans h))) (lt_irrefl _)
  arrow_map f := CategoryTheory.Prod.hom_ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
    (hi.hom_ext _ _)

include hc

/-- `G` does not see the difference between a vertex and the diagram represented by `0` and any
other object. -/
theorem isWeakEquivalence_res_vertex {a : ℕ} (ha : a ≤ m) {Q : SimplexCategoryᵒᵖ × E ⥤ Type u}
    (w : UniversalElement Q ((op ⦋0⦌, e) : SimplexCategoryᵒᵖ × E))
    (α : Q ⟶ (between Y m a a).toFunctor) : IsWeakEquivalence (res α G) := by
  have h := (vertexUniversal hi Y ha).coherentNatSection_res w α (f := (𝟙 _, hi.to e))
    (CategoryTheory.Prod.hom_ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _)) rfl) G
  refine IsWeakEquivalence.of_comp_left ((vertexUniversal hi Y ha).isWeakEquivalence_section G) ?_
  rw [h]
  exact (hc e).comp (w.isWeakEquivalence_section G)

end Vertex

open SSet.stdSimplex

section Edge

theorem subinterval_mem_face {a b n : ℕ} (hn : a + n = b) (hb : b ≤ m) {c d : Fin (m + 1)}
    (hc : (c : ℕ) ≤ a) (hd : b ≤ d) : objEquiv.symm (SimplexCategory.subinterval a n
      (hn.trans_le hb)) ∈ (face (Finset.Icc c d) : (Δ[m] : SSet.{u}).Subcomplex).obj (op ⦋n⦌) :=
  mem_face_Icc.2 ⟨Fin.le_def.2 (hc.trans (Nat.le_add_left _ _)),
    Fin.le_def.2 (((Nat.add_comm _ _).trans hn).le.trans hd)⟩

/-- The simplices between `a` and `b` with an arrow out of `e` are represented by their length
and `e`. -/
def intervalUniversal {A : (Δ[m] : SSet.{u}).Subcomplex}
    (B : Subfunctor (external A.toSSet (corepresented.{u} e))) {a b n : ℕ} (hn : a + n = b)
    (hb : b ≤ m) (hB : ∀ p x, x ∈ B.obj p ↔ a ≤ ((objEquiv x.1.1).toOrderHom 0 : ℕ) ∧
      ((objEquiv x.1.1).toOrderHom (Fin.last _) : ℕ) ≤ b)
    (hA : objEquiv.symm (SimplexCategory.subinterval a n (hn.trans_le hb)) ∈ A.obj (op ⦋n⦌)) :
    UniversalElement B.toFunctor ((op ⦋n⦌, e) : SimplexCategoryᵒᵖ × E) where
  elt := ⟨(⟨_, hA⟩, ⟨𝟙 e⟩), (hB _ _).2 ⟨Nat.le_add_left _ _, ((Nat.add_comm _ _).trans hn).le⟩⟩
  arrow {d} x := (Quiver.Hom.op (SimplexCategory.Hom.mk (b := ⦋n⦌) ⟨fun j =>
    ⟨(objEquiv x.1.1.1).toOrderHom j - a, Nat.lt_succ_of_le (Nat.sub_le_iff_le_add.2
      ((Fin.le_def.1 ((objEquiv x.1.1.1).toOrderHom.monotone (Fin.le_last j))).trans
        (((hB _ _).1 x.2).2.trans (hn.symm.trans (Nat.add_comm _ _)).le)))⟩,
    fun j j' h => Nat.sub_le_sub_right
      (Fin.le_def.1 ((objEquiv x.1.1.1).toOrderHom.monotone h)) a⟩), x.1.2.down)
  map_arrow x := by
    refine Subtype.ext (Prod.ext (Subtype.ext (objEquiv.injective ?_))
      (ULift.ext _ _ (Category.id_comp _)))
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext ?_))
    exact Nat.sub_add_cancel (((hB _ _).1 x.2).1.trans
      (Fin.le_def.1 ((objEquiv x.1.1.1).toOrderHom.monotone (Fin.zero_le j))))
  arrow_map f := by
    refine CategoryTheory.Prod.hom_ext (Quiver.Hom.unop_inj ?_) (Category.id_comp _)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j => Fin.ext ?_))
    exact Nat.add_sub_cancel _ a

variable (i : Fin m) (y : Y.obj e)

/-- The label `y` on a single edge. -/
abbrev edgeElement : (labels (X := fun _ : Fin m => Y) i.castSucc i.succ fun _ => ⊤).obj e :=
  fun _ _ _ => ⟨y, trivial⟩

theorem isWeakEquivalence_res_edgeElement (k : SimplexCategoryᵒᵖ)
    (hy : IsWeakEquivalence (evalAt (F := Y ⋙ discrete)
      (G := CategoryTheory.Prod.sectR k E ⋙ G) e y)) :
    IsWeakEquivalence (res (ofElement (edgeElement i y)) (CategoryTheory.Prod.sectR k E ⋙ G)) := by
  have := isIso_edgeLabel (X := fun _ : Fin m => Y) i fun _ => ⊤
  let ε : labels (X := fun _ : Fin m => Y) i.castSucc i.succ (fun _ => ⊤) ⟶ Y :=
    edgeLabel (X := fun _ : Fin m => Y) i (fun _ => ⊤) ≫ (⊤ : Subfunctor Y).ι
  have : IsIso ε := IsIso.comp_isIso
  have := isIso_res (G := CategoryTheory.Prod.sectR k E ⋙ G) ε
  have h := (isWeakEquivalence_res_ofElement_iff y).2 hy
  have e : ofElement y = ofElement (edgeElement i y) ≫ ε :=
    (ofElement_comp (edgeElement i y) ε).symm
  rw [e, res_comp] at h
  exact (isWeakEquivalence_of_isIso _).of_comp_left h

variable (hK : ∀ p, SSet.KanComplex (G.obj p)) (hy : ∀ k, IsWeakEquivalence
  (evalAt (F := Y ⋙ discrete) (G := CategoryTheory.Prod.sectR k E ⋙ G) e y))

include hc hK hy

/-- `G` does not see the labels over the two vertices of an edge. -/
theorem isWeakEquivalence_res_fillFacets : IsWeakEquivalence
    (res (fillFacets (X := fun _ : Fin m => Y) i.castSucc i.succ fun _ => ⊤) G) := by
  let A := facets.{u} i.castSucc i.succ
  have ht := isWeakEquivalence_res_external' hK A.toSSet (ofElement (edgeElement i y))
    fun k => isWeakEquivalence_res_edgeElement i y k (hy k)
  have hg : IsWeakEquivalence (res (external.map' A.toSSet (ofElement (edgeElement i y)) ≫
      fillFacets (X := fun _ : Fin m => Y) i.castSucc i.succ fun _ => ⊤) G) := by
    refine isWeakEquivalence_res_of_disjoint hK (disjoint_iff_inf_le.2 fun p x hx => ?_) _ ?_ ?_
    · exact absurd ((hx.2.1.trans (ends_le x)).trans hx.1.2.1) (Nat.lt_succ_self (i : ℕ)).not_ge
    · refine isWeakEquivalence_res_vertex hi hc i.isLt.le (intervalUniversal _ (add_zero (i : ℕ))
        i.isLt.le (fun p x => ?_) ?_) _
      · exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ _ _ => trivial⟩⟩
      · refine (mem_facets (subinterval_mem_face (add_zero (i : ℕ)) i.isLt.le le_rfl
          (Nat.le_succ _))).2 (Or.inr ?_)
        exact Fin.lt_def.2 ((Nat.zero_add (i : ℕ)).trans_lt (Nat.lt_succ_self _))
    · refine isWeakEquivalence_res_vertex hi hc i.isLt (intervalUniversal _ (add_zero (i + 1 : ℕ))
        i.isLt (fun p x => ?_) ?_) _
      · exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun _ _ _ => trivial⟩⟩
      · refine (mem_facets (subinterval_mem_face (add_zero (i + 1 : ℕ)) i.isLt
          (Nat.le_succ _) le_rfl)).2 (Or.inl ?_)
        exact Fin.lt_def.2 ((Nat.lt_succ_self _).trans_eq (Nat.zero_add (i + 1 : ℕ)).symm)
  rw [res_comp] at hg
  exact ht.of_comp_right hg

/-- `G` sees an edge with labels in `Y` as represented. -/
theorem isWeakEquivalence_res_interval_one (hY : ∀ e, Nonempty (Y.obj e)) :
    IsWeakEquivalence (res (ofElement (interval y (rfl : (i : ℕ) + 1 = i + 1) i.isLt)) G) := by
  let A := (face (Finset.Icc i.castSucc i.succ) : (Δ[m] : SSet.{u}).Subcomplex)
  have ht := isWeakEquivalence_res_external' hK A.toSSet (ofElement (edgeElement i y))
    fun k => isWeakEquivalence_res_edgeElement i y k (hy k)
  have sq := isHomotopyPullback_fillPart (X := fun _ : Fin m => Y) (R := fun _ => ⊤) hK
    i.castSucc_lt_succ fun _ _ _ e => (hY e).elim fun y => ⟨y, trivial⟩
  have hf := ((CobordismSingularities.Pullback.isHomotopyPullback_iff_of_isWeakEquivalence_right
    _ _ _ (isWeakEquivalence_res_fillFacets hi hc i y hK hy)).1 sq).2
  let w := intervalUniversal (⊤ : Subfunctor (external A.toSSet (corepresented.{u} e)))
    (rfl : (i : ℕ) + 1 = i + 1) i.isLt
    (fun p x => ⟨fun _ => mem_face_Icc.1 x.1.2, fun _ => trivial⟩)
    (subinterval_mem_face (rfl : (i : ℕ) + 1 = i + 1) i.isLt le_rfl le_rfl)
  have hw := (isWeakEquivalence_res_ofElement_iff w.elt).2 (w.isWeakEquivalence_evalAt G)
  have := isIso_res (G := G) (⊤ : Subfunctor (external A.toSSet (corepresented.{u} e))).ι
  have e₁ : interval y (rfl : (i : ℕ) + 1 = i + 1) i.isLt =
      ((⊤ : Subfunctor _).ι ≫ external.map' A.toSSet (ofElement (edgeElement i y)) ≫
        fillPart i.castSucc i.succ fun _ => ⊤).app _ w.elt :=
    Subtype.ext (LabelledSimplex.ext' rfl fun _ _ _ _ _ => (Functor.map_id_apply Y e y).symm)
  rw [e₁, ← ofElement_comp, res_comp, res_comp, res_comp]
  exact ((hf.comp ht).comp (isWeakEquivalence_of_isIso _)).comp hw

end Edge

include hc

/-- **Equal labels**: let `G` be a Segal space in the first variable, with a zeroth level that is
constant up to weak equivalence, and let evaluation at `y` be a weak equivalence on the coherent
transformations from `Y` to each level of `G`. Then so is evaluation at the simplex `Δ[m]` with all
labels `y` on those from the simplices with labels in `Y` to `G`. -/
theorem isWeakEquivalence_evalAt (hK : ∀ p, SSet.KanComplex (G.obj p))
    (hS : ∀ e, IsSegalSpace (CategoryTheory.Prod.sectL _ e ⋙ G)) (hY : ∀ e, Nonempty (Y.obj e))
    (y : Y.obj e) (hy : ∀ k, IsWeakEquivalence
      (evalAt (F := Y ⋙ discrete) (G := CategoryTheory.Prod.sectR k E ⋙ G) e y)) :
    IsWeakEquivalence (evalAt (F := labelledSimplices (fun _ : Fin m => Y) ⋙ discrete) (G := G)
      ((op ⦋m⦌, e) : SimplexCategoryᵒᵖ × E)
        ({ simplex := 𝟙 ⦋m⦌, label := fun _ _ _ => y } : LabelledSimplex _ _)) := by
  have h₀ (a : ℕ) (ha : a ≤ m) :
      IsWeakEquivalence (res (ofElement (interval y (add_zero a) ha)) G) :=
    isWeakEquivalence_res_vertex hi hc ha (corepresented.universalElement _) _
  have key : ∀ n (hn : n ≤ m),
      IsWeakEquivalence (res (ofElement (interval y (Nat.zero_add n) hn)) G) := fun n => by
    induction n with
    | zero => exact h₀ 0
    | succ n ih =>
      exact fun hn => isWeakEquivalence_res_interval_add hK hS hY y (Nat.zero_add n) rfl hn (h₀ _ _)
        (ih (by omega)) (isWeakEquivalence_res_interval_one hi hc ⟨n, hn⟩ y hK hy hY)
  have := (Subfunctor.eq_top_iff_isIso (between Y m 0 m)).1
    (top_le_iff.1 fun p x _ => ⟨Nat.zero_le _, Fin.is_le _, fun _ _ _ => trivial⟩)
  have := isIso_res (G := G) (between Y m 0 m).ι
  have h := (isWeakEquivalence_of_isIso (res (between Y m 0 m).ι G)).comp (key m le_rfl)
  rw [← res_comp, ofElement_comp] at h
  have e₁ : (between Y m 0 m).ι.app _ (interval y (Nat.zero_add m) le_rfl) =
      ({ simplex := 𝟙 ⦋m⦌, label := fun _ _ _ => y } : LabelledSimplex _ _) :=
    LabelledSimplex.ext' rfl fun _ _ _ _ _ => rfl
  rw [e₁] at h
  exact (isWeakEquivalence_res_ofElement_iff (P := labelledSimplices fun _ : Fin m => Y) _).1 h

end labelledSimplices

end HigherCat
