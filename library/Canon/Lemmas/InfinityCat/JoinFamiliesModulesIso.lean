import Canon.Lemmas.InfinityCat.JoinFamiliesModules
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Modules over commutative algebras in a join-semilattice are elements above the algebra

For a partial order with finite joins, with the join as tensor product, every commutative algebra
is the constant families at an element, every module over it lies above the element, and the
value of a family of modules at a semi-inert map is forced by the value at the identity.  So
`Mod(C)^⊗` is the nerve of the category of elements with families above them.

## Main results

* `InfinityCat.ModFam.modulesIso`: the isomorphism of the nerve of pairs with `Mod(C)^⊗`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open ChainFactorization.JoinFam

namespace InfinityCat

namespace ModFam

variable {L : Type u} [SemilatticeSup L] [OrderBot L]

/-- The maps `ρ^i` are inert. -/
theorem isInert_rho (n : ℕ) (i : Fin n) : FinPtd.IsInert (FinPtd.rho.{u} n i) := fun j =>
  ⟨i, (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _)), fun y hy => by
    by_contra hne
    exact nomatch hy.symm.trans (if_neg hne)⟩

/-- The element of a commutative algebra: its value at `⟨1⟩`. -/
noncomputable def algebraValue
    (a : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌) : L :=
  memOr (vertexFam ((algebraSection (JoinFam.proj L) a).app _ (NFin.pt 1))) ⊥ 0

/-- A commutative algebra is the section of the constant families at its element. -/
theorem algebraSection_eq
    (a : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌) :
    algebraSection (JoinFam.proj L) a = nerveMap (JoinFam.constSection (algebraValue a)) := by
  have h := isOperadMap_algebraSection (JoinFam.proj L) a
  refine hom_ext (h.1.trans (JoinFam.nerveMap_constSection_comp_proj _).symm) fun k => ?_
  obtain ⟨B, rfl⟩ : ∃ B, k = NFin.pt B :=
    ⟨(k : ComposableArrows FinPtd.{u} 0).left.card, ComposableArrows.ext₀ rfl⟩
  refine ComposableArrows.ext₀ ?_
  change vertexFam _ = (⟨B, fun _ => algebraValue a⟩ : JoinFam L)
  refine ext_memOr ?_ rfl ⊥ fun j => ?_
  · exact congrArg (fun y : ComposableArrows FinPtd.{u} 0 => y.left.card)
      (congrArg (fun φ => φ.app (op ⦋0⦌) (NFin.pt.{u} B)) h.1)
  · have he := memOr_edge (π := 𝟙 NFin.{u}) _ h.1 (NFin.rho.{u} B j).edge (FinPtd.rho B j) rfl
    have hj : FinPtd.rho.{u} B j j = some 0 := if_pos rfl
    rw [(NFin.rho.{u} B j).src_eq, (NFin.rho.{u} B j).tgt_eq] at he
    refine Eq.trans (le_antisymm (he.1 j 0 hj) (he.2 ((h.2 _ ?_).2) 0 _ fun x hx => ?_))
      (dif_pos j.2 : memOr (⟨B, fun _ => algebraValue a⟩ : JoinFam L) ⊥ j = _).symm
    · exact ⟨isInert_rho B j, isCoCartesianEdge_id _⟩
    · obtain rfl : x = j := by
        by_contra hne
        exact nomatch hx.symm.trans (if_neg hne)
      exact le_rfl

/-- A semi-inert map followed by `ρ^j` is semi-inert. -/
theorem isSemiInert_comp_rho {B : FinPtd.{u}} {k : ℕ} (f : B ⟶ FinPtd.of k)
    (hf : FinPtd.IsSemiInert f) (j : Fin k) :
    FinPtd.IsSemiInert (f ≫ FinPtd.rho k j) := by
  intro i i' h hi
  refine hf i i' ?_ fun h0 => hi ((congrArg (fun o => Option.bind o (FinPtd.rho k j)) h0).trans rfl)
  have key : ∀ i, (f ≫ FinPtd.rho k j) i ≠ none → f i = some j := fun i hi => by
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hi
    obtain ⟨a, ha, ha'⟩ := Option.bind_eq_some_iff.1 hz
    obtain rfl : a = j := by
      by_contra hne
      exact nomatch ha'.symm.trans (if_neg hne)
    exact ha
  exact (key i hi).trans (key i' (h ▸ hi)).symm

section Vertex

variable (x : CommutativeModuleSimplex (JoinFam.proj L) ⦋0⦌)

/-- The pointed set of a vertex. -/
abbrev chainSet : FinPtd.{u} := (yonedaEquiv x.chain : ComposableArrows FinPtd.{u} 0).left

/-- The algebra of a vertex. -/
noncomputable abbrev algebraVertex :
    (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌ :=
  yonedaEquiv x.algebra

omit [OrderBot L] in
/-- The chain of a vertex is constant. -/
theorem chain_eq : x.chain = SSet.const (NFin.pt (chainSet x).card) :=
  SSet.yonedaEquiv.injective <| by
    refine Eq.trans ?_ (yonedaEquiv_const _).symm
    exact ComposableArrows.ext₀ rfl

/-- A semi-inert map out of the pointed set of a vertex, as a point. -/
def point {R : FinPtd.{u}} (f : chainSet x ⟶ R) (hf : FinPtd.IsSemiInert f) :
    (matchedPairs x.chain semiInertArrows.source : SSet.{u}) _⦋0⦌ :=
  ⟨(stdSimplex.obj₀Equiv.symm 0, ComposableArrows.mk₀ (FinPtd.SemiInertArrow.mk f hf)), by
    change x.chain.app _ _ = _
    rw [chain_eq x]
    exact ComposableArrows.ext₀ rfl⟩

/-- The member at `j` of the value of a vertex at a semi-inert map. -/
def pointValue {R : FinPtd.{u}} (f : chainSet x ⟶ R) (hf : FinPtd.IsSemiInert f) (j : ℕ) : L :=
  memOr (vertexFam (x.map.app _ (point x f hf))) ⊥ j

/-- Along a square under the pointed set of a vertex the values increase, and over an inert map
the members of the target are the least possible. -/
theorem pointValue_edge {R R' : FinPtd.{u}} (f : chainSet x ⟶ R) (hf : FinPtd.IsSemiInert f)
    (g : chainSet x ⟶ R') (hg : FinPtd.IsSemiInert g) (β : R ⟶ R') (hβ : f ≫ β = g) :
    (∀ a b, β a = some b → pointValue x f hf a ≤ pointValue x g hg b) ∧
      (FinPtd.IsInert β → ∀ b l, (∀ a, β a = some b → pointValue x f hf a ≤ l) →
        pointValue x g hg b ≤ l) := by
  let φ : FinPtd.SemiInertArrow.mk f hf ⟶ FinPtd.SemiInertArrow.mk g hg :=
    ObjectProperty.homMk (Arrow.homMk (𝟙 _) β ((Category.id_comp g).trans hβ.symm))
  let v : (stdSimplex.{u}.obj ⦋0⦌) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let e : (matchedPairs x.chain semiInertArrows.source : SSet.{u}) _⦋1⦌ :=
    ⟨((stdSimplex.obj ⦋0⦌).σ 0 v, ComposableArrows.mk₁ φ), by
      change x.chain.app _ _ = _
      rw [chain_eq x]
      exact ComposableArrows.ext₁ rfl rfl (by rfl)⟩
  have h₁ : (matchedPairs x.chain semiInertArrows.source : SSet.{u}).δ 1 e = point x f hf :=
    Subtype.ext (Prod.ext (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
      (ComposableArrows.ext₀ rfl))
  have h₀ : (matchedPairs x.chain semiInertArrows.source : SSet.{u}).δ 0 e = point x g hg :=
    Subtype.ext (Prod.ext (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
      (ComposableArrows.ext₀ rfl))
  have he := memOr_edge x.map x.map_proj e β (nerveMap_app_mk₁ _ φ)
  rw [h₁, h₀] at he
  exact ⟨he.1, fun h => he.2 (x.map_inert v e rfl h)⟩

/-- At a null map the values are the element of the algebra. -/
theorem pointValue_null {R : FinPtd.{u}} (f : chainSet x ⟶ R) (hf : FinPtd.IsNull f)
    (j : Fin R.card) : pointValue x f hf.isSemiInert j = algebraValue (algebraVertex x) := by
  have h := x.map_null _ (point x f hf.isSemiInert) fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hf
  have e : lift (const (algebraVertex x)) (𝟙 NFin.{u}) ≫ algebraEval (JoinFam.proj L) =
      algebraSection (JoinFam.proj L) (algebraVertex x) := rfl
  have hA : x.algebra = SSet.const (algebraVertex x) :=
    yonedaEquiv.injective (yonedaEquiv_const _).symm
  have h' : x.map.app _ (point x f hf.isSemiInert) =
      (algebraSection (JoinFam.proj L) (algebraVertex x)).app (op ⦋0⦌) (NFin.pt R.card) := by
    rw [h, hA, ← e]
    rfl
  rw [pointValue, h', algebraSection_eq]
  exact dif_pos j.2

/-- The element of the algebra is below every member of a module. -/
theorem algebraValue_le (c : Fin (chainSet x).card) :
    algebraValue (algebraVertex x) ≤ pointValue x (𝟙 _) (FinPtd.isSemiInert_id _) c := by
  let ι : chainSet x ⟶ FinPtd.of ((chainSet x).card + 1) := fun i => some i.castSucc
  let β : FinPtd.of ((chainSet x).card + 1) ⟶ chainSet x := fun i => some (Fin.lastCases c id i)
  have hι : FinPtd.IsSemiInert ι := fun i i' h _ =>
    Fin.castSucc_injective _ (Option.some.inj h)
  let ρ : FinPtd.of.{u} ((chainSet x).card + 1) ⟶ FinPtd.of 1 :=
    FinPtd.rho _ (Fin.last _)
  have hnull : FinPtd.IsNull (ι ≫ ρ) := fun i => if_neg (Fin.castSucc_lt_last i).ne
  have h1 := (pointValue_edge x ι hι (ι ≫ ρ) hnull.isSemiInert ρ rfl).2
    (isInert_rho _ _) 0 (pointValue x ι hι (Fin.last _)) fun a ha => by
      obtain rfl : a = Fin.last _ := by
        by_contra hne
        exact nomatch ha.symm.trans (if_neg hne)
      exact le_rfl
  refine le_trans ((pointValue_null x (ι ≫ ρ) hnull (0 : Fin 1)).ge.trans h1) ?_
  refine (pointValue_edge x ι hι (𝟙 _) (FinPtd.isSemiInert_id _) β ?_).1 _ c
    (congrArg some Fin.lastCases_last)
  funext i
  exact congrArg some (Fin.lastCases_castSucc i)

/-- The values at a semi-inert map are determined by those at the identity and the algebra. -/
theorem pointValue_eq (M : ModFam L) (hM : M.base = algebraValue (algebraVertex x))
    (hM' : ∀ c : Fin (chainSet x).card,
      memOr M.fam ⊥ c = pointValue x (𝟙 _) (FinPtd.isSemiInert_id _) c)
    {R : FinPtd.{u}} (f : chainSet x ⟶ R) (hf : FinPtd.IsSemiInert f) (j : Fin R.card) :
    pointValue x f hf j = value M (Arrow.mk f) j := by
  let ρ : R ⟶ FinPtd.of 1 := FinPtd.rho R.card j
  have hg : FinPtd.IsSemiInert (f ≫ ρ) := isSemiInert_comp_rho f hf j
  have hρ : ∀ a, ρ a = some (0 : Fin 1) → a = j := fun a ha => by
    by_contra hne
    exact nomatch ha.symm.trans (if_neg hne)
  have hE := pointValue_edge x f hf (f ≫ ρ) hg ρ rfl
  have hj : pointValue x f hf j = pointValue x (f ≫ ρ) hg (0 : Fin 1) :=
    le_antisymm (hE.1 j 0 (if_pos rfl))
      (hE.2 (isInert_rho _ _) 0 _ fun a ha => (congrArg (pointValue x f hf ·)
        (congrArg Fin.val (hρ a ha))).le)
  rw [hj]
  by_cases hc : ∃ c, f c = some j
  · obtain ⟨c, hc⟩ := hc
    have hfc : f ≫ ρ = FinPtd.rho (chainSet x).card c := by
      funext i
      by_cases hi : i = c
      · subst hi
        exact ((congrArg (fun o => Option.bind o ρ) hc).trans (if_pos rfl)).trans (if_pos rfl).symm
      · refine Eq.trans (Option.eq_none_iff_forall_ne_some.2 fun z hz => hi ?_) (if_neg hi).symm
        obtain ⟨a, ha, ha'⟩ := Option.bind_eq_some_iff.1 hz
        obtain rfl : z = 0 := Subsingleton.elim (α := Fin 1) _ _
        obtain rfl := hρ a ha'
        exact hf i c (ha.trans hc.symm) (by rw [ha]; exact Option.some_ne_none _)
    have hC := pointValue_edge x (𝟙 _) (FinPtd.isSemiInert_id _) (f ≫ ρ) hg (f ≫ ρ)
      (Category.id_comp _)
    refine le_antisymm ?_ (value_le M (Arrow.mk f) j ?_ fun c' hc' => ?_)
    · refine le_trans (hC.2 (hfc ▸ isInert_rho _ _) 0 _ fun a ha => ?_)
        (le_of_eq_of_le (hM' c).symm (memOr_le_value M (Arrow.mk f) c j hc))
      obtain rfl : a = c := by
        rw [hfc] at ha
        by_contra hne
        exact nomatch ha.symm.trans (if_neg hne)
      exact le_rfl
    · refine le_trans (le_of_eq_of_le hM (algebraValue_le x c)) (hC.1 c 0 ?_)
      rw [hfc]
      exact if_pos rfl
    · obtain rfl : c' = c := hf c' c (hc'.trans hc.symm) (hc'.trans_ne (Option.some_ne_none _))
      refine le_of_eq_of_le (hM' c') (hC.1 c' 0 ?_)
      rw [hfc]
      exact if_pos rfl
  · have hnull : FinPtd.IsNull (f ≫ ρ) := fun i =>
      Option.eq_none_iff_forall_ne_some.2 fun z hz => hc ⟨i, by
        obtain ⟨a, ha, ha'⟩ := Option.bind_eq_some_iff.1 hz
        obtain rfl : z = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact ha.trans (congrArg some (hρ a ha'))⟩
    refine (pointValue_null x (f ≫ ρ) hnull (0 : Fin 1)).trans (hM.symm.trans ?_)
    exact (le_antisymm (value_le M (Arrow.mk f) j le_rfl fun c hc' => absurd ⟨c, hc'⟩ hc)
      le_sup_left).symm

omit [OrderBot L] in
/-- The value of a vertex at a semi-inert map lies over the target. -/
theorem card_map (w : (matchedPairs x.chain semiInertArrows.source : SSet.{u}) _⦋0⦌) :
    (vertexFam (x.map.app _ w)).card =
      (w.1.2 : ComposableArrows FinPtd.SemiInertArrow.{u} 0).left.obj.right.card :=
  congrArg (fun y : ComposableArrows FinPtd.{u} 0 => y.left.card)
    (congrArg (fun φ => φ.app _ w) x.map_proj)

/-- A vertex of `Mod(C)^⊗` takes the values of the pair of its algebra and its underlying
family. -/
theorem map_vertex_eq (M : ModFam L) (hM : M.base = algebraValue (algebraVertex x))
    (hM' : ∀ c : Fin (chainSet x).card,
      memOr M.fam ⊥ c = pointValue x (𝟙 _) (FinPtd.isSemiInert_id _) c)
    (w : (matchedPairs x.chain semiInertArrows.source : SSet.{u}) _⦋0⦌) :
    vertexFam (x.map.app _ w) =
      ⟨(w.1.2 : ComposableArrows FinPtd.SemiInertArrow.{u} 0).left.obj.right.card,
        fun j => value M (w.1.2 : ComposableArrows FinPtd.SemiInertArrow.{u} 0).left.obj j⟩ := by
  obtain ⟨⟨t, K⟩, h⟩ := w
  obtain ⟨⟨⟨l, r, f⟩, hf⟩, rfl⟩ := ComposableArrows.mk₀_surjective K
  have hl : chainSet x = l := by
    have h' : x.chain.app _ t = semiInertArrows.source.app (op ⦋0⦌)
        (ComposableArrows.mk₀ (FinPtd.SemiInertArrow.mk f hf)) := h
    rw [chain_eq x] at h'
    exact congrArg (fun y : ComposableArrows FinPtd.{u} 0 => y.left) h'
  subst hl
  obtain rfl : t = stdSimplex.obj₀Equiv.symm 0 :=
    stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  refine ext_memOr (card_map x _) rfl ⊥ fun j => ?_
  have e : memOr (⟨r.card, fun j => value M (Arrow.mk f) j⟩ : JoinFam L) ⊥ j =
      value M (Arrow.mk f) j := dif_pos j.2
  exact (pointValue_eq x M hM hM' f hf j).trans e.symm

omit [OrderBot L] in
/-- A simplex of a nerve of pairs with given families and elements. -/
def simplexOf {m : ℕ} (s : ComposableArrows (JoinFam L) m) (b : Fin (m + 1) → L)
    (hb : Monotone b) (h : ∀ i a, b i ≤ (s.obj i).mem a) : ComposableArrows (ModFam L) m where
  obj i := ⟨b i, s.obj i, h i⟩
  map f := ⟨s.map f, hb (leOfHom f)⟩
  map_id i := Subtype.ext (s.map_id i)
  map_comp f g := Subtype.ext (s.map_comp f g)

end Vertex

omit [OrderBot L] in
/-- Two simplices of `Mod(C)^⊗` with the same chain and algebras and the same values on vertices
are equal. -/
theorem ext_vertices {n : SimplexCategory} {x y : CommutativeModuleSimplex (JoinFam.proj L) n}
    (h : x.chain = y.chain) (h' : x.algebra = y.algebra)
    (h'' : ∀ (p : (matchedPairs x.chain semiInertArrows.source : SSet.{u}) _⦋0⦌)
      (p' : (matchedPairs y.chain semiInertArrows.source : SSet.{u}) _⦋0⦌),
      p.1 = p'.1 → vertexFam (x.map.app _ p) = vertexFam (y.map.app _ p')) : x = y := by
  obtain ⟨c, a, f, hf, _, _⟩ := x
  obtain ⟨c', a', f', hf', _, _⟩ := y
  obtain rfl : c = c' := h
  obtain rfl : a = a' := h'
  obtain rfl : f = f' :=
    hom_ext (hf.trans hf'.symm) fun p => ComposableArrows.ext₀ (h'' p p rfl)
  rfl

/-- The value of a pair at an identity is its family. -/
theorem value_id (M : ModFam L) (c : Fin M.fam.card) :
    value M (Arrow.mk (𝟙 (FinPtd.of.{u} M.fam.card))) c = M.fam.mem c := by
  have e : memOr M.fam ⊥ c = M.fam.mem c := dif_pos c.2
  refine le_antisymm (value_le (l := M.fam.mem c) M (Arrow.mk (𝟙 (FinPtd.of.{u} M.fam.card))) c
    (M.base_le c) fun c' hc' => ?_)
    (le_of_eq_of_le e.symm (memOr_le_value M (Arrow.mk (𝟙 (FinPtd.of.{u} M.fam.card))) c c rfl))
  obtain rfl : c' = c := Option.some.inj (hc' : (some c' : Option (Fin M.fam.card)) = some c)
  exact e.le

omit [OrderBot L] in
/-- The underlying family of a vertex of `Mod(C)^⊗` is its value at the identity. -/
theorem forget_eq_map_point (x : CommutativeModuleSimplex (JoinFam.proj L) ⦋0⦌) :
    (commutativeModules.forget (JoinFam.proj L)).app (op ⦋0⦌) x =
      x.map.app _ (point x (𝟙 _) (FinPtd.isSemiInert_id _)) :=
  congrArg (x.map.app _) (Subtype.ext (Prod.ext
    (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
    (ComposableArrows.ext₀ rfl)))

/-- The `i`-th vertex of a simplex of `Mod(C)^⊗`. -/
noncomputable abbrev vertexAt {n : SimplexCategory}
    (x : CommutativeModuleSimplex (JoinFam.proj L) n) (i : Fin (n.len + 1)) :
    CommutativeModuleSimplex (JoinFam.proj L) ⦋0⦌ :=
  x.restrict (SimplexCategory.const ⦋0⦌ n i)

omit [OrderBot L] in
/-- The underlying family of a simplex of `Mod(C)^⊗` at its `i`-th vertex. -/
theorem forget_obj {n : SimplexCategory} (x : CommutativeModuleSimplex (JoinFam.proj L) n)
    (i : Fin (n.len + 1)) :
    ((commutativeModules.forget (JoinFam.proj L)).app (op n) x :
        ComposableArrows (JoinFam L) n.len).obj i =
      vertexFam ((vertexAt x i).map.app _ (point (vertexAt x i) (𝟙 _) (FinPtd.isSemiInert_id _))) :=
  (vertexFam_app (A := commutativeModules (JoinFam.proj L)) (Δ := op n)
    (commutativeModules.forget (JoinFam.proj L)) x i).symm.trans
    (congrArg vertexFam (forget_eq_map_point (vertexAt x i)))

/-- The elements of the algebras along a simplex increase. -/
theorem monotone_algebraValue {n : SimplexCategory}
    (x : CommutativeModuleSimplex (JoinFam.proj L) n) :
    Monotone fun i => algebraValue (algebraVertex (vertexAt x i)) := by
  intro i j hij
  let e : ⦋1⦌ ⟶ n := SimplexCategory.mkOfLe i j hij
  let E : Δ[1] ⟶ (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) :=
    stdSimplex.map e ≫ x.algebra
  have hE : ∀ (k : Fin 2) (l : Fin (n.len + 1)), e.toOrderHom k = l →
      E.app _ (SSet.InitialVertex.V k) = algebraVertex (vertexAt x l) := by
    intro k l hl
    refine congrArg (x.algebra.app _) (stdSimplex.objEquiv.injective ?_)
    ext z
    exact congrArg Fin.val hl
  have hcard : 0 < (vertexFam ((algebraSection (JoinFam.proj L)
      (E.app _ (SSet.InitialVertex.V 0))).app _ (NFin.pt 1))).card := by
    rw [algebraSection_eq]
    exact Nat.one_pos
  have h := le_of_edge (inf_le_left : operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) ≤ _) E
    (NFin.pt 1) 0 ⊥ hcard
  exact le_of_eq_of_le (congrArg algebraValue (hE 0 i rfl)).symm
    (le_of_le_of_eq h (congrArg algebraValue (hE 1 j rfl)))

/-- The chain of pairs of a simplex of `Mod(C)^⊗`. -/
noncomputable def pairsOf {n : SimplexCategory} (x : CommutativeModuleSimplex (JoinFam.proj L) n) :
    (nerve (ModFam L)).obj (op n) :=
  simplexOf ((commutativeModules.forget (JoinFam.proj L)).app (op n) x)
    (fun i => algebraValue (algebraVertex (vertexAt x i))) (monotone_algebraValue x) fun i => by
      rw [forget_obj x i]
      intro a
      refine le_of_le_of_eq (algebraValue_le (vertexAt x i) (Fin.cast
        (card_map (vertexAt x i) (point (vertexAt x i) (𝟙 _) (FinPtd.isSemiInert_id _))) a)) ?_
      exact dif_pos a.2

/-- Every simplex of `Mod(C)^⊗` is the simplex of its chain of pairs. -/
theorem moduleSimplex_pairsOf {n : SimplexCategory}
    (x : CommutativeModuleSimplex (JoinFam.proj L) n) : moduleSimplex (pairsOf x) = x := by
  have hφ : ∀ i, (yonedaEquiv.symm (pairsOf x)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      (nerve (ModFam L)).map (SimplexCategory.const ⦋0⦌ n i).op (pairsOf x) := fun _ => rfl
  have hchain : (moduleSimplex (pairsOf x)).chain = x.chain := by
    refine SSet.yonedaEquiv.injective ?_
    refine Eq.trans ?_ (congrArg (fun φ => φ.app (op n) (commutativeModules.diagonalPoint x))
      x.map_proj)
    exact congrArg ((nerveMap (index L)).app (op n)) (Equiv.apply_symm_apply SSet.yonedaEquiv _)
  refine ext_vertices hchain ?_ fun p p' hp => ?_
  · refine vertexSeparated inf_le_left _ _ fun t => ?_
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    refine Subtype.ext ((homVertexEquiv NFin.{u} (nerve (JoinFam L))).symm.injective ?_)
    exact (homVertexEquiv_symm_algebraFamilies _).trans
      (algebraSection_eq (algebraVertex (vertexAt x i))).symm
  · obtain ⟨⟨t, K⟩, h⟩ := p'
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    obtain ⟨⟨t', K'⟩, h₀⟩ := p
    obtain ⟨rfl, rfl⟩ : t' = stdSimplex.obj₀Equiv.symm i ∧ K' = K := Prod.ext_iff.1 hp
    let w : (matchedPairs (vertexAt x i).chain semiInertArrows.source : SSet.{u}) _⦋0⦌ :=
      ⟨(stdSimplex.obj₀Equiv.symm 0, K'), by
        refine Eq.trans ?_ h
        exact congrArg (x.chain.app _) (stdSimplex.obj₀Equiv.injective rfl)⟩
    have hw : x.map.app _ ⟨(stdSimplex.obj₀Equiv.symm i, K'), h⟩ = (vertexAt x i).map.app _ w :=
      congrArg (x.map.app _) (Subtype.ext (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) rfl))
    let M : ModFam L := (pairsOf x : ComposableArrows (ModFam L) n.len).obj i
    rw [hw, map_vertex_eq (vertexAt x i) M rfl
      (fun c => congrArg (fun Y => memOr Y ⊥ (c : ℕ)) (forget_obj x i)) w]
    exact (vertexFam_evalMap _).trans rfl

/-- The underlying families of the simplex of a chain of pairs are its families. -/
theorem forget_moduleSimplex_obj {n : SimplexCategory} (s : (nerve (ModFam L)).obj (op n))
    (i : Fin (n.len + 1)) :
    ((commutativeModules.forget (JoinFam.proj L)).app (op n) (moduleSimplex s) :
        ComposableArrows (JoinFam L) n.len).obj i =
      ((s : ComposableArrows (ModFam L) n.len).obj i).fam := by
  refine (vertexFam_app (A := matchedPairs (nerveMap (index L)) semiInertArrows.source)
    (Δ := op n) (evalMap L) _ i).symm.trans ((vertexFam_evalMap _).trans ?_)
  obtain ⟨m, hm⟩ : ∃ M : ModFam L, (s : ComposableArrows (ModFam L) n.len).obj i = M := ⟨_, rfl⟩
  rw [hm]
  subst hm
  exact congrArg (JoinFam.mk _) (funext (value_id _))

/-- The element of the algebra of the simplex of a chain of pairs is its element. -/
theorem algebraValue_moduleSimplex {n : SimplexCategory} (s : (nerve (ModFam L)).obj (op n))
    (i : Fin (n.len + 1)) :
    algebraValue (algebraVertex (vertexAt (moduleSimplex s) i)) =
      ((s : ComposableArrows (ModFam L) n.len).obj i).base := by
  rw [algebraValue, algebraSection,
    show (homVertexEquiv NFin.{u} (nerve (JoinFam L))).symm
      (algebraVertex (vertexAt (moduleSimplex s) i)).1 = _ from
        homVertexEquiv_symm_algebraFamilies _]
  exact dif_pos Nat.one_pos

/-- Chains of pairs with the same simplex of `Mod(C)^⊗` are equal. -/
theorem moduleSimplex_injective {n : SimplexCategory} :
    Function.Injective (moduleSimplex (L := L) (n := n)) := by
  intro s s' h
  have hc : (nerveMap (index L)).app (op n) s = (nerveMap (index L)).app (op n) s' := by
    have := congrArg (fun x => SSet.yonedaEquiv (CommutativeModuleSimplex.chain x)) h
    simp only [moduleSimplex, moduleSimplexOfMap] at this
    exact this
  refine CategoryTheory.Functor.ext (fun i => ?_) fun i j f => (index L).map_injective ?_
  · have h1 := (algebraValue_moduleSimplex s i).symm.trans
      ((congrArg (fun x => algebraValue (algebraVertex (vertexAt x i))) h).trans
        (algebraValue_moduleSimplex s' i))
    have h2 := (forget_moduleSimplex_obj s i).symm.trans
      ((congrArg (fun x => ((commutativeModules.forget (JoinFam.proj L)).app (op n) x :
        ComposableArrows (JoinFam L) n.len).obj i) h).trans (forget_moduleSimplex_obj s' i))
    cases hM : (s : ComposableArrows (ModFam L) n.len).obj i
    cases hM' : (s' : ComposableArrows (ModFam L) n.len).obj i
    rw [hM, hM'] at h1 h2
    obtain rfl := h1
    obtain rfl := h2
    rfl
  · rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom hc f

variable (L) in
/-- The nerve of pairs is `Mod(C)^⊗`. -/
noncomputable def modulesIso : nerve (ModFam L) ≅ commutativeModules (JoinFam.proj L) :=
  NatIso.ofComponents (fun n => (Equiv.ofBijective ((toModules L).app n)
    ⟨moduleSimplex_injective, fun x => ⟨pairsOf x, moduleSimplex_pairsOf x⟩⟩).toIso)
    (fun α => (toModules L).naturality α)

end ModFam

end InfinityCat
