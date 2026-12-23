import Canon.Lemmas.HigherCat.AdjunctionUnit
import Canon.Lemmas.HigherCat.BarCells
import Canon.Lemmas.HigherCat.BicharacterDelooping
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherFusion.Ribbon.Examples.Flux

/-!
# The ribbon category of an abelian group

For an abelian group `A` the twice delooped group `A` is a rigid braided monoidal category with
identity morphisms only: its values on a cell are the labellings of the gaps of the first two
directions by elements of `A`.  A picture pulls a labelling back by the fluxes through the gaps,
which do not see the framing, so this is a ribbon category with trivial twist.

## Main definitions and results

* `HigherFusion.GroupExample.category`: the twice delooped group.
* `HigherFusion.GroupExample.boxes`: the labellings pulled back along tubes by fluxes.
* `HigherFusion.GroupExample.ribbon`: the ribbon category.
* `HigherFusion.GroupExample.hasAdjoints_category`: it is rigid.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion.GroupExample

variable (A : Type) [AddCommGroup A]

/-- The twice delooped group, constant in the direction of morphisms. -/
def category : NUpleSimplicialSpace.{0} 3 :=
  (bar 2 A).extension

/-- The twice delooped group is a 2-monoidal category. -/
theorem isKMonoidal_category : IsKMonoidal 2 0 (category A) :=
  isKMonoidal_extension (bar_isNUpleSegal A) (bar_kanComplex A) fun x i h => by
    have hx : (x i).len = 0 := by simp [h]
    have : ∀ d, IsIso ((CartesianMonoidalCategory.toUnit ((bar 2 A).obj (op x))).app d) :=
      fun _ => (isIso_iff_bijective _).2 ⟨fun f g _ => (barSet.eq_zero_of_len_eq_zero hx f).trans
        (barSet.eq_zero_of_len_eq_zero hx g).symm, fun _ => ⟨barSet.zero A x, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _

variable {A} in
/-- The inclusion of an operator pulls a labelling back along the maps of the intervals. -/
theorem sum_flux_tube_smul {J K : Cell} (e : CellOperator J K)
    (β : (barSet 2 A).obj (op fun i : Fin 2 => ⦋K.len i.castSucc⦌)) (P Q : J.GridPoint) :
    ∑ q : K.GapIndex, TubeMap.flux e.tube q P Q • β.1 q.lo q.hi =
      β.1 (fun i => e.1.2 i.castSucc (P i)) (fun i => e.1.2 i.castSucc (Q i)) := by
  refine Eq.trans ?_ (barSet.apply_eq_sum β _ _).symm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [CellOperator.flux_tube]
  simp only [ite_smul, one_smul, zero_smul]
  rfl

/-- The labellings of the boxes of a cell, pulled back along tubes by their fluxes. -/
def boxes : Cellᵒᵖ ⥤ Type where
  obj J := (barSet 2 A).obj (op fun i : Fin 2 => ⦋J.unop.len i.castSucc⦌)
  map {J K} f := TypeCat.ofHom fun β =>
    ⟨fun P Q => ∑ q : J.unop.GapIndex, TubeMap.flux f.unop q P Q • β.1 q.lo q.hi,
      fun P Q ⟨i, hi⟩ => Finset.sum_eq_zero fun q _ => by
        rw [TubeMap.flux_eq_zero f.unop q P Q i hi, zero_smul],
      fun i P Q y hP hQ => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => by
          rw [← add_smul, ← TubeMap.flux_split f.unop q P Q i y hP hQ]⟩
  map_id J := by
    refine ConcreteCategory.hom_ext _ _ fun β => Subtype.ext (funext fun P => funext fun Q => ?_)
    change ∑ q : J.unop.GapIndex, TubeMap.flux (𝟙 J.unop) q P Q • β.1 q.lo q.hi = β.1 P Q
    have ht : CellOperator.tube (J := J.unop) (K := J.unop)
        (𝟙 (show BoxCell from J.unop)) = 𝟙 J.unop :=
      congrArg Picture.tube (CellOperator.picture_id (show BoxCell from J.unop))
    rw [← ht]
    exact sum_flux_tube_smul _ β P Q
  map_comp {J K N} f g := by
    refine ConcreteCategory.hom_ext _ _ fun β => Subtype.ext (funext fun P => funext fun Q => ?_)
    change ∑ q, TubeMap.flux (TubeMap.comp g.unop f.unop) q P Q • β.1 q.lo q.hi =
      ∑ r : K.unop.GapIndex, TubeMap.flux g.unop r P Q •
        ∑ q, TubeMap.flux f.unop q r.lo r.hi • β.1 q.lo q.hi
    simp only [TubeMap.flux_comp, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]

/-- The labellings on the operators of cells are those of the twice delooped group. -/
def boxesIso : BoxCell.toPicture.op ⋙ Picture.forget.op ⋙ boxes A ≅
    BoxCell.toIndex.op ⋙ (initFunctor 2).op ⋙ barSet 2 A :=
  NatIso.ofComponents (fun J => Iso.refl _) fun {J K} e => by
    exact ConcreteCategory.hom_ext _ _ fun β => Subtype.ext (funext fun P => funext fun Q =>
      sum_flux_tube_smul e.unop β P Q)

/-! ### Adjoints -/

variable {A}

/-- The chain of 2-morphisms with a potential. -/
def chain {n : ℕ} (φ : Fin (n + 1) → A) :
    ((((category A).cells 2) _⦋n⦌) _⦋0⦌) _⦋0⦌ :=
  ⟨fun P Q => if P 0 < Q 0 ∧ P 1 < Q 1 then φ (Q 1) - φ (P 1) else 0,
    fun P Q ⟨i, hi⟩ => if_neg fun h => by
      fin_cases i
      · exact not_lt.2 hi h.1
      · exact not_lt.2 hi h.2,
    fun i P Q y hP hQ => by
      fin_cases i
      · have hy : y = P 0 ∨ y = Q 0 := by
          have h1 : (P 0 : ℕ) ≤ (y : ℕ) := hP
          have h2 : (y : ℕ) ≤ (Q 0 : ℕ) := hQ
          have h3 : (Q 0 : ℕ) < 1 + 1 := (Q 0).2
          rcases Nat.lt_or_ge (P 0 : ℕ) y with h | h
          · exact Or.inr (Fin.ext (by omega))
          · exact Or.inl (Fin.ext (by omega))
        rcases hy with rfl | rfl <;> simp
      · simp only [Function.update_self, ne_eq, Fin.zero_ne_one, not_false_eq_true,
          Function.update_of_ne, Fin.mk_one]
        by_cases h0 : P 0 < Q 0
        · rcases eq_or_lt_of_le (show P 1 ≤ y from hP) with h | h
          · subst h; simp
          · rcases eq_or_lt_of_le (show y ≤ Q 1 from hQ) with h' | h'
            · subst h'; simp
            · simp [h0, h, h', h.trans h']
        · simp [h0]⟩

/-- A chain only depends on the differences of its potential. -/
theorem chain_congr {n : ℕ} {φ ψ : Fin (n + 1) → A} (h : ∀ i j, φ j - φ i = ψ j - ψ i) :
    chain φ = chain ψ :=
  Subtype.ext (funext fun _ => funext fun _ => if_congr Iff.rfl (h _ _) rfl)

/-- An operator takes a chain to the chain of the composite potential. -/
theorem map_chain {n k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (φ : Fin (n + 1) → A) :
    ((((category A).cells 2).map θ.op).app (op ⦋0⦌)).app (op ⦋0⦌) (chain φ) =
      chain (φ ∘ θ.toOrderHom) := by
  refine Subtype.ext (funext fun P => funext fun Q => ?_)
  change (if P 0 < Q 0 ∧ θ.toOrderHom (P 1) < θ.toOrderHom (Q 1) then
      φ (θ.toOrderHom (Q 1)) - φ (θ.toOrderHom (P 1)) else 0) =
    if P 0 < Q 0 ∧ P 1 < Q 1 then φ (θ.toOrderHom (Q 1)) - φ (θ.toOrderHom (P 1)) else 0
  by_cases h0 : P 0 < Q 0
  · by_cases h1 : P 1 < Q 1
    · rcases (θ.toOrderHom.monotone h1.le).eq_or_lt with h | h
      · simp [h0, h1, h]
      · simp [h0, h1, h]
    · simp [h0, h1, not_lt.2 (θ.toOrderHom.monotone (not_lt.1 h1))]
  · simp [h0]

/-- The 2-morphism of an element. -/
def arrow (x : A) : ((((category A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌ :=
  chain ![0, x]

/-- Every 2-morphism is the one of an element. -/
theorem exists_arrow (f : ((((category A).cells 2) _⦋1⦌) _⦋0⦌) _⦋0⦌) : ∃ x, f = arrow x := by
  refine ⟨f.1 (fun _ => 0) (fun i => Fin.last _), Subtype.ext
    (IsBoxFunction.ext_of_cells f.2 (chain _).2 fun c => ?_)⟩
  have hlow : c.low = fun _ => 0 := funext fun i => Fin.ext (by
    have := (c i).2
    fin_cases i <;> exact Nat.lt_one_iff.1 this)
  have hhigh : c.high = fun i => Fin.last _ := funext fun i => Fin.ext (by
    have := (c i).2
    fin_cases i <;> exact congrArg (· + 1) (Nat.lt_one_iff.1 this))
  rw [hlow, hhigh]
  have key : ∀ x : A, x = if (0 : Fin 2) < Fin.last 1 ∧ (0 : Fin 2) < Fin.last 1 then
      ![0, x] (Fin.last 1) - ![0, x] 0 else 0 := fun x => by simp
  exact key _

/-- Inverse elements give adjoint 2-morphisms. -/
theorem isAdjointPair_arrow (x : A) :
    AdmitsAdjoints.IsAdjointPair ((category A).cells 2) (arrow x) (arrow (-x)) := by
  let φ : Fin 5 → A := ![0, -x, 0, -x, 0]
  let C := (category A).cells 2
  have hedge : ∀ a b : Fin 5, a ≤ b → edgeOf C (chain φ) a b = chain ![φ a, φ b] := fun a b h => by
    unfold edgeOf
    rw [map_chain]
    exact congrArg chain (funext fun i => by
      fin_cases i <;> simp [SimplexCategory.mkOfLe, sup_of_le_right h])
  have htri : ∀ a b c : Fin 5, a ≤ b → b ≤ c →
      triangleOf C (chain φ) a b c = chain ![φ a, φ b, φ c] := fun a b c h h' => by
    unfold triangleOf
    rw [map_chain]
    exact congrArg chain (funext fun i => by
      fin_cases i <;> simp [SimplexCategory.mkOfLeComp, sup_of_le_right h, sup_of_le_right h'])
  have hδ0 : ∀ p q r : A, ((C.δ 0).app (op ⦋0⦌)).app (op ⦋0⦌) (chain ![p, q, r]) = chain ![q, r] :=
    fun p q r => (map_chain _ _).trans (congrArg chain (funext fun i => by fin_cases i <;> rfl))
  have hδ1 : ∀ p q r : A, ((C.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (chain ![p, q, r]) = chain ![p, r] :=
    fun p q r => (map_chain _ _).trans (congrArg chain (funext fun i => by fin_cases i <;> rfl))
  have hδ2 : ∀ p q r : A, ((C.δ 2).app (op ⦋0⦌)).app (op ⦋0⦌) (chain ![p, q, r]) = chain ![p, q] :=
    fun p q r => (map_chain _ _).trans (congrArg chain (funext fun i => by fin_cases i <;> rfl))
  have hδσ : ∀ p q : A, ((C.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((C.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) (chain ![p, q])) = chain ![p, p] := fun p q =>
    ((congrArg (((C.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)) (map_chain _ _)).trans
      (map_chain _ _)).trans (congrArg chain (funext fun i => by fin_cases i <;> rfl))
  refine ⟨chain φ, (unitCounitCell_iff_adjunctionArrows _).2 ?_,
    ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, ?_⟩, ⟨HoArrow.id _, HoArrow.isIso_id _, rfl, ?_⟩⟩
  · rw [htri 3 3 4 (by decide) (by decide), htri 1 3 4 (by decide) (by decide),
      htri 1 2 4 (by decide) (by decide), htri 1 2 2 (by decide) (by decide),
      htri 0 1 1 (by decide) (by decide), htri 0 1 3 (by decide) (by decide),
      htri 0 2 3 (by decide) (by decide), htri 2 2 3 (by decide) (by decide),
      htri 0 1 2 (by decide) (by decide), htri 2 3 4 (by decide) (by decide),
      hedge 3 4 (by decide), hedge 1 2 (by decide), hedge 0 1 (by decide), hedge 2 3 (by decide)]
    exact adjunctionArrows_of_faces C _ _ _ _ _ _ _ _ _ _ _ (chain ![-x, -x]) (chain ![0, 0])
      (hδ0 _ _ _) (hδ2 _ _ _) (hδ2 _ _ _) (hδ0 _ _ _)
      ((congrArg (fun t => ((C.σ 0).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((C.δ 1).app (op ⦋0⦌)).app (op ⦋0⦌) t)) (hδ0 _ _ _)).trans (hδσ _ _))
      (hδ0 _ _ _) (hδ2 _ _ _) (hδ1 _ _ _) (hδ2 _ _ _) (hδ0 _ _ _) (hδ1 _ _ _) (hδ1 _ _ _)
      (hδ0 _ _ _) (hδ1 _ _ _) (hδ1 _ _ _) (hδ2 _ _ _)
  · refine ((hedge 1 2 (by decide)).trans (chain_congr fun i j => ?_)).symm
    fin_cases i <;> fin_cases j <;> simp [φ]
  · refine ((hedge 2 3 (by decide)).trans (chain_congr fun i j => ?_)).symm
    fin_cases i <;> fin_cases j <;> simp [φ]

variable (A)

/-- The twice delooped group has adjoints. -/
theorem hasAdjoints_category : HasAdjoints (category A) := by
  intro j hj hj' f
  obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
  · let C := (category A).cells 1
    have hsub : ∀ a b : ((C _⦋1⦌) _⦋0⦌) _⦋0⦌, a = b := fun a b =>
      (barSet.eq_zero_of_len_eq_zero (i := (1 : Fin 2)) rfl a).trans
        (barSet.eq_zero_of_len_eq_zero (i := (1 : Fin 2)) rfl b).symm
    let x : ((C _⦋0⦌) _⦋0⦌) _⦋0⦌ := barSet.zero A _
    have hx : AdmitsAdjoints.IsAdjointPair C f f := by
      rw [hsub f (degenerateSimplex C 1 x)]
      exact exists_simplex_edges_degenerateSimplex C x (unitCounitCell_degenerateSimplex x) 1 2 2 3
    exact ⟨⟨f, hx⟩, ⟨f, hx⟩⟩
  · obtain ⟨x, rfl⟩ := exists_arrow f
    refine ⟨⟨arrow (-x), ?_⟩, ⟨_, isAdjointPair_arrow x⟩⟩
    have := isAdjointPair_arrow (-x)
    rwa [neg_neg] at this

/-- The ribbon category of an abelian group. -/
def ribbon : RotatedPictureExtension where
  Y := category A
  isPresentation := ⟨(isKMonoidal_category A).1.1, (isKMonoidal_category A).2 1 rfl, category A,
    𝟙 _, isDwyerKanEquivalence_id_hom _, isKMonoidal_category A, hasAdjoints_category A⟩
  G := Picture.forget.op ⋙ boxes A ⋙ discrete
  kanComplex _ := discrete_kanComplex _
  comparison := coherentNat.ofNatTrans (Functor.whiskerRight (boxesIso A).hom discrete)
  isWeakEquivalence_comparison J := by
    have : IsIso ((Functor.whiskerRight (boxesIso A).hom discrete).app J) :=
      inferInstanceAs (IsIso (discrete.map ((boxesIso A).hom.app J)))
    have h : coherentNat.component
        (coherentNat.ofNatTrans (Functor.whiskerRight (boxesIso A).hom discrete)) J =
        (Functor.whiskerRight (boxesIso A).hom discrete).app J := by
      let F := BoxCell.toPicture.op ⋙ Picture.forget.op ⋙ boxes A ⋙ discrete
      ext c x
      exact congrArg (fun f : F.obj J ⟶ F.obj J =>
        ((Functor.whiskerRight (boxesIso A).hom discrete).app J).app c (f.app c x)) (F.map_id J)
    exact h ▸ @isWeakEquivalence_of_isIso _ _ _ this

end HigherFusion.GroupExample
