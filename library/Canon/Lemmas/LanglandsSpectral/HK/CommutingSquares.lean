import Canon.InfinityCat.AssociatedSquare
import Canon.LanglandsStatement.HeckeActionOperad.Composition
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# Associated functors along commutative squares of Hecke operations

For a coCartesian fibration over the nerve of a category the associated functors along the two
sides of a commutative square commute.  Over the operations of Hecke actions this gives the three
composition laws: restriction along a diagonal before or after acting, convolution against acting
in turn, and convolution on the disjoint locus against the exterior product.

## Main results

* `LanglandsSpectral.associatedFunctorsCommute_of_comp_eq`: the general statement.
* `LanglandsSpectral.associatedFunctorsCommute_diagonal`,
  `LanglandsSpectral.associatedFunctorsCommute_convolve`,
  `LanglandsSpectral.associatedFunctorsCommute_disjoint`: the three laws of Hecke actions.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace LanglandsSpectral

/-- Naturally equivalent maps into a fibre are naturally equivalent over the base. -/
theorem areNaturallyEquivalentOver_ι_of_areNaturallyEquivalent {D B K : SSet.{u}} {p : D ⟶ B}
    [InnerFibration p] {b : B _⦋0⦌} {F G : K ⟶ (fibre p b : SSet.{u})}
    (h : AreNaturallyEquivalent F G) :
    AreNaturallyEquivalentOver p (F ≫ (fibre p b).ι) (G ≫ (fibre p b).ι) := by
  obtain ⟨η, h₀, h₁, hη⟩ := h
  refine areNaturallyEquivalentOver_of_transformation (η ≫ (fibre p b).ι) ?_ ?_ ?_ fun k => ?_
  · rw [← Category.assoc, h₀]
  · rw [← Category.assoc, h₁]
  · simp only [Category.assoc, fibre_ι_comp, SSet.comp_const]
  · obtain ⟨g, l, ⟨σ⟩, ⟨τ⟩⟩ := hη k
    exact isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map (fibre p b).ι)
      (((yonedaEquiv_comp (lift (SSet.const k) (𝟙 Δ[1]) ≫ η) (fibre p b).ι).symm.trans
        (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))))
      ⟨g.map _, l.map _, ⟨(σ.map (fibre p b).ι).ofEq rfl rfl (by rw [Edge.map_id])⟩,
        ⟨(τ.map (fibre p b).ι).ofEq rfl rfl (by rw [Edge.map_id])⟩⟩

/-- For a coCartesian fibration over the nerve of a category, the associated functors along the
two sides of a commutative square commute. -/
theorem associatedFunctorsCommute_of_comp_eq {C : Type max u v} [Category.{v} C]
    {E : SSet.{max u v}} {p : E ⟶ nerve C} (hp : IsCoCartesianFibration p) {a b b' c : C}
    {f : a ⟶ b} {g : b ⟶ c} {f' : a ⟶ b'} {g' : b' ⟶ c} (h : f ≫ g = f' ≫ g') :
    AssociatedFunctorsCommute p (nerve.edgeMk f) (nerve.edgeMk g) (nerve.edgeMk f')
      (nerve.edgeMk g') := by
  have := hp.1
  have := quasicategory_fibre p (nerveEquiv.symm c)
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk (f ≫ g))
  obtain ⟨F, hF⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk f)
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk g)
  obtain ⟨F', hF'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk f')
  obtain ⟨G', hG'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp (nerve.edgeMk g')
  refine ⟨⟨F, G, F', G', hF, hG, hF', hG'⟩, fun P Q P' Q' hP hQ hP' hQ' => ?_⟩
  rw [← Category.assoc P, ← Category.assoc P']
  exact areNaturallyEquivalentOver_ι_of_areNaturallyEquivalent
    ((hP.areNaturallyEquivalent_comp hp rfl hQ hH).trans
      (hP'.areNaturallyEquivalent_comp hp h.symm hQ' hH).symm)

open LanglandsStatement LanglandsStatement.HeckeActionOperad

/-- A colour that acts and restriction of the module along `p` is restriction of the colour along
`p` and then the action. -/
theorem heckeMap_comp_moduleDiagonal {n m : ℕ} (p : Fin (n + 1) → Fin (m + 1))
    (hp : Function.Surjective p) :
    HeckeActionOperad.heckeMap.{v} n ≫ moduleDiagonal p = colourDiagonal p hp ≫ heckeMap m := by
  refine HeckeActionOperad.Hom.ext_of
    (FactorisationOperad.Hom.ext_of rfl (fun _ b => Fin.elim0 b) fun b => Fin.elim0 b)
    (funext fun i => Fin.elim0 i) (fun (a : Fin 1) => ?_) (funext fun i => Fin.elim0 i)
    fun (a : Fin 1) (a' : Fin 1) => ?_
  · exact (compAct_of_none (heckeMap n) (moduleDiagonal p) (a := a) rfl).trans
      (compAct_of_index (colourDiagonal p hp) (heckeMap m) (a := a) (b := (0 : Fin 1)) rfl).symm
  · rw [Subsingleton.elim a' a]
    exact iff_of_false ((heckeMap.{v} n ≫ moduleDiagonal p).before_irrefl a)
      ((colourDiagonal.{v} p hp ≫ heckeMap m).before_irrefl a)

/-- The two colours of a pair are Hecke colours. -/
theorem isHecke_pairObject (n m : ℕ) (a : Fin 2) :
    ((pairObject.{v} n m).points.colour a).isHecke = true :=
  isHecke_pair n m a

/-- Two colours convolved and then acting act in turn. -/
theorem convolveMap_comp_heckeMap (n m : ℕ) :
    convolveMap.{v} n m ≫ heckeMap (n + m + 1) = actFirstMap n m ≫ actSecondMap n m := by
  have hL : ∀ x : Fin 2,
      IsActingHecke (compAct (convolveMap.{v} n m) (heckeMap (n + m + 1))) x := fun x =>
    ⟨(isSome_compAct _ _ _).2 (Or.inr ⟨(0 : Fin 1), rfl, rfl⟩), isHecke_pairObject n m x⟩
  have hR : ∀ x : Fin 2, IsActingHecke (compAct (actFirstMap.{v} n m) (actSecondMap n m)) x :=
    fun x => ⟨(isSome_compAct _ _ _).2
      (match x with
        | 0 => Or.inl rfl
        | 1 => Or.inr ⟨(0 : Fin 1), rfl, rfl⟩), isHecke_pairObject n m x⟩
  refine HeckeActionOperad.Hom.ext_of
    (FactorisationOperad.Hom.ext_of (funext fun (a : Fin 2) => match a with
      | 0 => rfl
      | 1 => rfl) (fun _ b => Fin.elim0 b) fun b => Fin.elim0 b)
    (funext fun i => Fin.elim0 i) (fun (a : Fin 2) => ?_) (funext fun i => Fin.elim0 i)
    fun (a : Fin 2) (a' : Fin 2) => ?_
  · refine (compAct_of_index (convolveMap n m) (heckeMap _) (a := a) (b := (0 : Fin 1)) rfl).trans
      ?_
    match a with
    | 0 => exact (compAct_of_none (actFirstMap n m) (actSecondMap n m) (a := (0 : Fin 2)) rfl).symm
    | 1 =>
      exact (compAct_of_index (actFirstMap n m) (actSecondMap n m) (a := (1 : Fin 2))
        (b := (0 : Fin 1)) rfl).symm
  · match a, a' with
    | 0, 0 =>
      exact iff_of_false ((convolveMap.{v} n m ≫ heckeMap _).before_irrefl _)
        ((actFirstMap.{v} n m ≫ actSecondMap n m).before_irrefl _)
    | 1, 1 =>
      exact iff_of_false ((convolveMap.{v} n m ≫ heckeMap _).before_irrefl _)
        ((actFirstMap.{v} n m ≫ actSecondMap n m).before_irrefl _)
    | 0, 1 =>
      exact iff_of_true
        ⟨hL 0, hL 1, Or.inr (Or.inr ⟨(0 : Fin 1), (0 : Fin 1), rfl, rfl,
          Or.inr ⟨rfl, (0 : Fin (n + m + 1 + 1)), ⟨(0 : Fin (n + 1)), trivial⟩,
            ⟨(0 : Fin (m + 1)), trivial⟩, Nat.zero_lt_one⟩⟩)⟩
        ⟨hR 0, hR 1, Or.inr (Or.inl ⟨rfl, fun h => nomatch h⟩)⟩
    | 1, 0 =>
      refine iff_of_false ?_ ?_
      · rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', -, -, h | ⟨-, j, -, -, h⟩⟩⟩
        · exact nomatch h
        · exact nomatch h
        · exact h.elim
        · exact absurd h (Nat.not_lt_zero _)
      · rintro ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩ | ⟨b, b', -, h', -⟩⟩
        · exact nomatch h
        · exact nomatch h
        · exact nomatch h'

/-- Labels of different colours of a pair lie in different clusters of the disjoint colour. -/
theorem eq_of_cluster_unionLabel (n m : ℕ) {a a' : Fin 2}
    {i : ((pairObject.{v} n m).points.colour a).Label}
    {i' : ((pairObject.{v} n m).points.colour a').Label}
    (h : (disjointColour.{v} n m).cluster (unionLabel n m a i) (unionLabel n m a' i')) :
      a = a' := by
  have h' : decide ((unionLabel.{v} n m a i).val < n + 1) =
      decide ((unionLabel.{v} n m a' i').val < n + 1) := h
  have key : ∀ (b : Fin 2) (l : ((pairObject.{v} n m).points.colour b).Label),
      decide ((unionLabel.{v} n m b l).val < n + 1) = decide (b = 0) := by
    intro b l
    match b with
    | 0 =>
      have : ((unionLabel.{v} n m 0 l).val < n + 1) := Fin.is_lt (show Fin (n + 1) from l)
      rw [decide_eq_true this, decide_eq_true rfl]
    | 1 =>
      have : ¬ ((unionLabel.{v} n m 1 l).val < n + 1) :=
        (Nat.le_add_right (n + 1) (show Fin (m + 1) from l).val).not_gt
      rw [decide_eq_false this, decide_eq_false (by decide)]
  rw [key, key] at h'
  revert h'
  revert a a'
  intro a a'
  fin_cases a <;> fin_cases a' <;> simp

/-- Convolution restricted to the disjoint locus is the exterior product. -/
theorem convolveMap_comp_disjointMap (n m : ℕ) :
    convolveMap.{v} n m ≫ disjointMap n m = exteriorMap n m ≫ 𝟙 _ := by
  rw [Category.comp_id]
  have hl : ∀ (a : Fin 2) (b : Fin 1) h (i : ((pairObject.{v} n m).points.colour a).Label),
      ((convolveMap.{v} n m).points ≫ (disjointMap n m).points).label a b h i =
        unionLabel n m a i := fun a b h i =>
    (FactorisationOperad.compLabel_eq (convolveMap n m).points (disjointMap n m).points
      (a := a) (b := (0 : Fin 1)) rfl (congrArg some (Subsingleton.elim (α := Fin 1) 0 b)) i).trans
      rfl
  refine HeckeActionOperad.Hom.ext_of (FactorisationOperad.Hom.ext_of rfl
      (fun (a : Fin 2) (b : Fin 1) h _ i => hl a b h i)
        fun (b : Fin 1) j (a : Fin 2) (a' : Fin 2) =>
        iff_of_false (fun hb => ?_) fun hb => ?_)
    (funext fun i => Fin.elim0 i)
    (fun (a : Fin 2) => compAct_of_index (convolveMap n m) (disjointMap n m) (a := a)
      (b := (0 : Fin 1)) rfl)
    rfl fun (a : Fin 2) (a' : Fin 2) => iff_of_false (fun h => nomatch h.1.1) fun h => h
  · obtain ⟨⟨-, h, i, hi⟩, -, h', i', hi'⟩ :=
      ((convolveMap.{v} n m).points ≫ (disjointMap n m).points).meets_of_before b j a a' hb
    rw [hl] at hi hi'
    obtain rfl := eq_of_cluster_unionLabel n m
      (Setoid.trans' _ hi (Setoid.symm' _ hi') : (disjointColour.{v} n m).cluster _ _)
    exact ((convolveMap.{v} n m).points ≫ (disjointMap n m).points).acyclic a
      (Relation.TransGen.single ⟨b, j, hb⟩)
  · obtain ⟨⟨i, hi⟩, ⟨i', hi'⟩, hlt⟩ := hb
    obtain rfl := eq_of_cluster_unionLabel n m
      (Setoid.trans' _ hi (Setoid.symm' _ hi') : (disjointColour.{v} n m).cluster _ _)
    exact lt_irrefl _ hlt

variable {E : SSet.{u + 1}}

/-- In an action, a colour that acts followed by a restriction of the module agrees with the
restriction of the colour followed by its action. -/
theorem associatedFunctorsCommute_diagonal {p : E ⟶ nerve HeckeActionOperad.{u + 1}}
    (hp : IsCoCartesianFibration p) {n m : ℕ} (q : Fin (n + 1) → Fin (m + 1))
    (hq : Function.Surjective q) :
    AssociatedFunctorsCommute p (nerve.edgeMk (heckeMap n)) (nerve.edgeMk (moduleDiagonal q))
      (nerve.edgeMk (colourDiagonal q hq)) (nerve.edgeMk (heckeMap m)) :=
  associatedFunctorsCommute_of_comp_eq hp (heckeMap_comp_moduleDiagonal q hq)

/-- In an action, convolving two colours and acting agrees with acting by one after the other. -/
theorem associatedFunctorsCommute_convolve {p : E ⟶ nerve HeckeActionOperad.{u + 1}}
    (hp : IsCoCartesianFibration p) (n m : ℕ) :
    AssociatedFunctorsCommute p (nerve.edgeMk (convolveMap n m))
      (nerve.edgeMk (heckeMap (n + m + 1))) (nerve.edgeMk (actFirstMap n m))
      (nerve.edgeMk (actSecondMap n m)) :=
  associatedFunctorsCommute_of_comp_eq hp (convolveMap_comp_heckeMap n m)

/-- In an action, convolution on the disjoint locus agrees with the exterior product. -/
theorem associatedFunctorsCommute_disjoint {p : E ⟶ nerve HeckeActionOperad.{u + 1}}
    (hp : IsCoCartesianFibration p) (n m : ℕ) :
    AssociatedFunctorsCommute p (nerve.edgeMk (convolveMap n m))
      (nerve.edgeMk (disjointMap n m)) (nerve.edgeMk (exteriorMap n m))
      (nerve.edgeMk (𝟙 (disjointObject n m))) :=
  associatedFunctorsCommute_of_comp_eq hp (convolveMap_comp_disjointMap n m)

end LanglandsSpectral
