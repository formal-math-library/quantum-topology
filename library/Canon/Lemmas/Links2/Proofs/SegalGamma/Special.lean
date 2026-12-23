import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal.Widening.CheckSpecialSegalMap
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.CobordismLow.Structured.Proofs.Semiadditive.MappingSpace
import Canon.HigherCat.SpecialGamma.Witnesses.AddedBasePoint
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Retract
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.TwoOutOfSix

/-!
# Special diagrams on finite pointed sets

A diagram of simplicial sets on finite pointed sets and a category of parameters is special for a
finite set `ι` (`CobordismLow.Semiadditive.IsSpecial`) when its value at every wedge over `ι` is
weakly equivalent to the product of its values at the members.  Segal's condition on a `Γ`-space
(`CategoryTheory.GammaObject.IsSpecial`) asks the same for the wedges of two sets, and that the
value at the point be weakly contractible.

## Main results

* `isSpecial_iff`: for a set `ι` with at least two elements the first condition says that, at each
  parameter, the `Γ`-space is special in the second sense or empty.
* `isSpecial_of_gammaSpaceAt`: the second condition at every parameter implies the first for every
  finite set `ι`.
-/

open CategoryTheory Limits Simplicial HigherCat CobordismLow.Semiadditive
open HigherCat.SpecialGammaSanity (ofFinPointed toFinPointed)

namespace Published2.Links.SegalGamma

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [SmallCategory K]

/-- The `Γ`-space at an object of the category of parameters. -/
abbrev gammaSpaceAt (G : HigherCat.SegalGamma × K ⥤ SSet.{0}) (κ : K) : GammaObject SSet.{0} :=
  ofFinPointed ⋙ Prod.sectL HigherCat.SegalGamma κ ⋙ G

/-- The values of a map of finite pointed sets at the elements other than the base point. -/
theorem ofFinPointed_map_ofPartial {m n : ℕ} (f : Fin m → Option (Fin n)) (x : Fin m) :
    (ofFinPointed.map (FinPointed.ofPartial f)).hom.toFun x.succ = (finSuccEquiv n).symm (f x) := by
  change (finSuccEquiv n).symm ((finSuccEquiv m x.succ).bind f) = _
  rw [finSuccEquiv_succ]
  rfl

/-- The value of a Segal map at an element other than the base point. -/
theorem ofFinPointed_map_proj (m : ℕ) (β γ : Fin m) :
    (ofFinPointed.map (FinPointed.proj m β)).hom.toFun γ.succ =
      if γ = β then (1 : Fin 2) else 0 := by
  refine (ofFinPointed_map_ofPartial _ γ).trans ?_
  split_ifs <;> rfl

omit [DecidableEq ι] in
/-- Morphisms out of a wedge agree when they agree on the members. -/
theorem wedge_hom_ext (S : ι → HigherCat.SegalGamma) {U : HigherCat.SegalGamma}
    {f g : wedgeObj S ⟶ U} (h : ∀ i (β : Fin (rank (S i))),
      f.hom.toFun ((summand S).symm ⟨i, β⟩).succ = g.hom.toFun ((summand S).symm ⟨i, β⟩).succ) :
    f = g :=
  (valuesEquiv _ _).injective (funext fun x => by
    obtain ⟨⟨i, β⟩, rfl⟩ := (summand S).symm.surjective x
    exact h i β)

/-- The projection of a wedge to a member followed by the Segal map of an element of the member is
the Segal map of that element of the wedge. -/
theorem wedgeProj_comp_proj (S : ι → HigherCat.SegalGamma) (i : ι) (β : Fin (rank (S i))) :
    (wedgeProj i).app S ≫ ofFinPointed.map (FinPointed.proj (rank (S i)) β) =
      ofFinPointed.map (FinPointed.proj (rank (wedgeObj S)) ((summand S).symm ⟨i, β⟩)) := by
  refine wedge_hom_ext S fun j γ => ?_
  rw [ofFinPointed_map_proj]
  change (ofFinPointed.map (FinPointed.proj (rank (S i)) β)).hom.toFun
    (((wedgeProj i).app S).hom.toFun ((summand S).symm ⟨j, γ⟩).succ) = _
  rw [wedgeProj_apply]
  by_cases h : j = i
  · subst h
    have h0 : toMember j S j = 𝟙 (S j) := dif_pos rfl
    rw [h0]
    refine (ofFinPointed_map_proj _ β γ).trans (if_congr ?_ rfl rfl)
    simp
  · have h0 : toMember i S j = zeroMap _ _ := dif_neg h
    rw [h0, if_neg (by simp [h])]
    exact (ofFinPointed.map (FinPointed.proj (rank (S i)) β)).hom.map_point

/-- The official weak equivalences are those of the diagrams. -/
theorem weakEquivalences_iff {X Y : SSet.{0}} (f : X ⟶ Y) :
    SSet.weakEquivalences f ↔ Canon.IsWeakEquivalence f :=
  (SpecialGammaSanity.weakEquivalences_iff_isWeakEquivalence f).trans
    (Bridge.isWeakEquivalence_iff f).symm

variable {G : HigherCat.SegalGamma × K ⥤ SSet.{0}}

/-- The value of a special `Γ`-space at a wedge is the product of its values at the members. -/
theorem isWeakEquivalence_lift {κ : K} (h : (gammaSpaceAt G κ).IsSpecial)
    (S : ι → HigherCat.SegalGamma) :
    Canon.IsWeakEquivalence (Pi.lift fun i ↦ G.map ((wedgeProjAt i K).app (S, κ))) := by
  let A := (gammaSpaceAt G κ).obj (FinPointed.of 1)
  let s (m : HigherCat.SegalGamma) : G.obj (m, κ) ⟶ ∏ᶜ fun _ : Fin (rank m) => A :=
    (gammaSpaceAt G κ).segalMap m
  have hs (m : HigherCat.SegalGamma) : Canon.IsWeakEquivalence (s m) :=
    (weakEquivalences_iff _).1 (SpecialGammaSegalMap.weakEquivalences_segalMap h m)
  have hπ (m : HigherCat.SegalGamma) (β : Fin (rank m)) : s m ≫ Pi.π _ β =
      G.map ((ofFinPointed.map (FinPointed.proj (rank m) β), 𝟙 κ) : (m, κ) ⟶ ((1 : ℕ), κ)) :=
    Pi.lift_π _ _
  let e : (∏ᶜ fun _ : Fin (rank (wedgeObj S)) => A) ⟶
      ∏ᶜ fun i => ∏ᶜ fun _ : Fin (rank (S i)) => A :=
    Pi.lift fun i => Pi.lift fun β => Pi.π _ ((summand S).symm ⟨i, β⟩)
  have he : IsIso e := by
    refine ⟨Pi.lift fun x => Pi.π _ (summand S x).1 ≫ Pi.π _ (summand S x).2, ?_, ?_⟩
    · refine Pi.hom_ext _ _ fun x => ?_
      simp [e]
    · refine Pi.hom_ext _ _ fun i => Pi.hom_ext _ _ fun β => ?_
      have h' : ∀ x : Σ i, Fin (rank (S i)), x = ⟨i, β⟩ →
          Pi.π (fun i => ∏ᶜ fun _ : Fin (rank (S i)) => A) x.1 ≫ Pi.π _ x.2 =
            Pi.π _ i ≫ Pi.π _ β := by
        rintro _ rfl
        rfl
      simpa [e] using h' _ ((summand S).apply_symm_apply _)
  let p : G.obj (wedgeObj S, κ) ⟶ ∏ᶜ fun i => G.obj (S i, κ) := Pi.lift fun i =>
    G.map (((wedgeProj i).app S, 𝟙 κ) : (wedgeObj S, κ) ⟶ (S i, κ))
  change Canon.IsWeakEquivalence p
  have key : p ≫ Limits.Pi.map (fun i => s (S i)) = s (wedgeObj S) ≫ e := by
    refine Pi.hom_ext _ _ fun i => Pi.hom_ext _ _ fun β => ?_
    have h₂ : e ≫ Pi.π _ i ≫ Pi.π _ β = Pi.π _ ((summand S).symm ⟨i, β⟩) := by simp [e]
    rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₂, hπ,
      Limits.Pi.map_π_assoc, Pi.lift_π_assoc, hπ]
    exact (G.map_comp _ _).symm.trans
      (congrArg G.map (Prod.ext (wedgeProj_comp_proj S i β) (Category.id_comp _)))
  have h₁ := (hs (wedgeObj S)).comp (Canon.IsWeakEquivalence.of_isIso e)
  rw [← key] at h₁
  exact (Canon.IsWeakEquivalence.comp_iff_left
    (Canon.isWeakEquivalence_piMap _ fun i => hs (S i))).1 h₁

/-- A diagram whose `Γ`-space at every parameter is special is special for the wedges over every
finite set. -/
theorem isSpecial_of_gammaSpaceAt (h : ∀ κ, (gammaSpaceAt G κ).IsSpecial) : IsSpecial ι G :=
  fun ⟨S, κ⟩ => isWeakEquivalence_lift (h κ) S

/-- The map of a simplicial set to the point. -/
abbrev toPoint (A : SSet.{0}) : A ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from A

omit [Fintype ι] in
/-- A simplicial set with a vertex whose diagonal into a power with at least two factors is a weak
equivalence is weakly contractible. -/
theorem isWeakEquivalence_toPoint [Nontrivial ι] {A : SSet.{0}} (x : Δ[0] ⟶ A)
    (h : Canon.IsWeakEquivalence (Pi.lift fun _ : ι => 𝟙 A)) :
    Canon.IsWeakEquivalence (toPoint A) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hj : Canon.IsWeakEquivalence (Pi.π (fun _ : ι => A) j) :=
    (Canon.IsWeakEquivalence.comp_iff_right h).1 (by
      rw [Pi.lift_π]
      exact .of_isIso _)
  refine Canon.IsWeakEquivalence.of_weakRetract (g' := Pi.π (fun _ : ι => A) j)
    (i := Pi.lift fun l => if l = i then 𝟙 A else toPoint A ≫ x) (r := Pi.π _ i) (i' := x)
    (r' := toPoint A) ?_ ?_ ?_ ?_ hj
  · rw [Pi.lift_π, if_pos rfl]
    exact .of_isIso _
  · rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (x ≫ toPoint A) (𝟙 _)]
    exact .of_isIso _
  · rw [Pi.lift_π, if_neg hij.symm]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A product of simplicial sets with vertices of which all but two are weakly contractible is
weakly equivalent to the product of those two. -/
theorem isWeakEquivalence_prod_lift (A : ι → SSet.{0}) (a : ∀ x, Δ[0] ⟶ A x) {i j : ι} (hij : i ≠ j)
    (h : ∀ x, x ≠ i → x ≠ j → Canon.IsWeakEquivalence (toPoint (A x))) :
    Canon.IsWeakEquivalence (prod.lift (Pi.π A i) (Pi.π A j)) := by
  let θ (x : ι) : A x ⟶ A x := if x = i ∨ x = j then 𝟙 _ else toPoint _ ≫ a x
  have hθ (x : ι) : Canon.IsWeakEquivalence (θ x) := by
    by_cases hx : x = i ∨ x = j
    · rw [show θ x = 𝟙 _ from if_pos hx]
      exact .of_isIso _
    · rw [show θ x = toPoint _ ≫ a x from if_neg hx]
      have h' := h x (fun e => hx (.inl e)) fun e => hx (.inr e)
      refine h'.comp ((Canon.IsWeakEquivalence.comp_iff_left h').1 ?_)
      rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (a x ≫ toPoint (A x)) (𝟙 _)]
      exact .of_isIso _
  have key (x : ι) : ∃ f : A i ⨯ A j ⟶ A x, (∀ e : i = x, f = prod.fst ≫ eqToHom (congrArg A e)) ∧
      (∀ e : j = x, f = prod.snd ≫ eqToHom (congrArg A e)) ∧
        prod.lift (Pi.π A i) (Pi.π A j) ≫ f = Pi.π A x ≫ θ x := by
    by_cases hi : x = i
    · subst hi
      exact ⟨prod.fst, by simp, fun e => absurd e.symm hij, by simp [θ, prod.lift_fst]⟩
    by_cases hj : x = j
    · subst hj
      exact ⟨prod.snd, fun e => absurd e hij, by simp, by simp [θ, prod.lift_snd]⟩
    refine ⟨toPoint _ ≫ a x, fun e => absurd e.symm hi, fun e => absurd e.symm hj, ?_⟩
    rw [show θ x = toPoint _ ≫ a x from if_neg (by simp [hi, hj]), ← Category.assoc,
      ← Category.assoc]
    exact congrArg (· ≫ a x) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  choose f hfi hfj hf using key
  refine Canon.IsWeakEquivalence.of_comp_comp (g := Pi.lift f)
    (h := prod.lift (Pi.π A i) (Pi.π A j)) ?_ ?_
  · rw [show prod.lift (Pi.π A i) (Pi.π A j) ≫ Pi.lift f = Limits.Pi.map θ from
      Pi.hom_ext _ _ fun x => by simp [hf]]
    exact Canon.isWeakEquivalence_piMap _ hθ
  · rw [show Pi.lift f ≫ prod.lift (Pi.π A i) (Pi.π A j) = 𝟙 _ from
      prod.hom_ext (by simp [prod.lift_fst, hfi i rfl]) (by simp [prod.lift_snd, hfj j rfl])]
    exact .of_isIso _

/-- The elements of a wedge all of whose members but two are points. -/
noncomputable def pairEquiv (S : ι → HigherCat.SegalGamma) {i j : ι} (hij : i ≠ j)
    (h : ∀ x, x ≠ i → x ≠ j → rank (S x) = 0) :
    Fin (rank (S i) + rank (S j)) ≃ Fin (rank (wedgeObj S)) :=
  finSumFinEquiv.symm.trans ((Equiv.ofBijective (Sum.elim (Sigma.mk i) (Sigma.mk j)) (by
    constructor
    · rintro (a | a) (b | b) e
      · simpa using e
      · exact absurd (congrArg Sigma.fst e) hij
      · exact absurd (congrArg Sigma.fst e) hij.symm
      · simpa using e
    · rintro ⟨x, β⟩
      by_cases hi : x = i
      · subst hi
        exact ⟨.inl β, rfl⟩
      by_cases hj : x = j
      · subst hj
        exact ⟨.inr β, rfl⟩
      exact (Fin.cast (h x hi hj) β).elim0)).trans (summand S).symm)

/-- The elements of the first member. -/
theorem pairEquiv_castAdd (S : ι → HigherCat.SegalGamma) {i j : ι} (hij : i ≠ j)
    (h : ∀ x, x ≠ i → x ≠ j → rank (S x) = 0) (β : Fin (rank (S i))) :
    pairEquiv S hij h (Fin.castAdd _ β) = (summand S).symm ⟨i, β⟩ := by
  simp only [pairEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- The elements of the second member. -/
theorem pairEquiv_natAdd (S : ι → HigherCat.SegalGamma) {i j : ι} (hij : i ≠ j)
    (h : ∀ x, x ≠ i → x ≠ j → rank (S x) = 0) (β : Fin (rank (S j))) :
    pairEquiv S hij h (Fin.natAdd _ β) = (summand S).symm ⟨j, β⟩ := by
  simp only [pairEquiv, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- The wedge of two pointed finite sets. -/
abbrev pairObj (U V : HigherCat.SegalGamma) : HigherCat.SegalGamma :=
  (rank U + rank V : ℕ)

/-- A wedge all of whose members but two are points is the wedge of these two. -/
noncomputable def pairIso (S : ι → HigherCat.SegalGamma) {i j : ι} (hij : i ≠ j)
    (h : ∀ x, x ≠ i → x ≠ j → rank (S x) = 0) : pairObj (S i) (S j) ≅ wedgeObj S where
  hom := SegalGamma.ofFun fun x => (pairEquiv S hij h x).succ
  inv := SegalGamma.ofFun fun x => ((pairEquiv S hij h).symm x).succ
  hom_inv_id := (valuesEquiv _ _).injective (funext fun x =>
    congrArg Fin.succ ((pairEquiv S hij h).symm_apply_apply x))
  inv_hom_id := (valuesEquiv _ _).injective (funext fun x =>
    congrArg Fin.succ ((pairEquiv S hij h).apply_symm_apply x))

/-- The projection to the first of the two members collapses the second. -/
theorem pairIso_hom_comp_left (S : ι → HigherCat.SegalGamma) {i j : ι} (hij : i ≠ j)
    (h : ∀ x, x ≠ i → x ≠ j → rank (S x) = 0) :
    (pairIso S hij h).hom ≫ (wedgeProj i).app S =
      ofFinPointed.map (FinPointed.collapseLeft (rank (S i)) (rank (S j))) := by
  refine (valuesEquiv _ _).injective (funext fun x => ?_)
  refine Eq.trans ?_ (ofFinPointed_map_ofPartial _ x).symm
  change ((wedgeProj i).app S).hom.toFun (pairEquiv S hij h x).succ = _
  induction x using Fin.addCases with
  | left β =>
    rw [pairEquiv_castAdd, wedgeProj_apply, Fin.addCases_left]
    exact (congrArg (fun f : S i ⟶ S i => f.hom.toFun β.succ) (dif_pos rfl)).trans
      (finSuccEquiv_symm_some _).symm
  | right β =>
    rw [pairEquiv_natAdd, wedgeProj_apply, Fin.addCases_right]
    exact (congrArg (fun f : S j ⟶ S i => f.hom.toFun β.succ) (dif_neg hij.symm)).trans
      finSuccEquiv_symm_none.symm

/-- The projection to the second of the two members collapses the first. -/
theorem pairIso_hom_comp_right (S : ι → HigherCat.SegalGamma) {i j : ι} (hij : i ≠ j)
    (h : ∀ x, x ≠ i → x ≠ j → rank (S x) = 0) :
    (pairIso S hij h).hom ≫ (wedgeProj j).app S =
      ofFinPointed.map (FinPointed.collapseRight (rank (S i)) (rank (S j))) := by
  refine (valuesEquiv _ _).injective (funext fun x => ?_)
  refine Eq.trans ?_ (ofFinPointed_map_ofPartial _ x).symm
  change ((wedgeProj j).app S).hom.toFun (pairEquiv S hij h x).succ = _
  induction x using Fin.addCases with
  | left β =>
    rw [pairEquiv_castAdd, wedgeProj_apply, Fin.addCases_left]
    exact (congrArg (fun f : S i ⟶ S j => f.hom.toFun β.succ) (dif_neg hij)).trans
      finSuccEquiv_symm_none.symm
  | right β =>
    rw [pairEquiv_natAdd, wedgeProj_apply, Fin.addCases_right]
    exact (congrArg (fun f : S j ⟶ S j => f.hom.toFun β.succ) (dif_pos rfl)).trans
      (finSuccEquiv_symm_some _).symm

/-- A diagram that is special at a parameter for the wedges over a set with at least two elements
has a special `Γ`-space there, provided that its value at the point has a vertex. -/
theorem isSpecial_gammaSpaceAt [Nontrivial ι] {κ : K} (x : Δ[0] ⟶ G.obj (origin, κ))
    (h : ∀ S : ι → HigherCat.SegalGamma,
      Canon.IsWeakEquivalence (Pi.lift fun i ↦ G.map ((wedgeProjAt i K).app (S, κ)))) :
    (gammaSpaceAt G κ).IsSpecial := by
  have h₀ : Canon.IsWeakEquivalence (toPoint (G.obj (origin, κ))) := by
    refine isWeakEquivalence_toPoint (ι := ι) x ?_
    let e : wedgeObj (fun _ : ι => origin) ≅ origin :=
      { hom := zeroMap _ _
        inv := zeroMap _ _
        hom_inv_id := wedge_hom_ext _ fun _ β => β.elim0
        inv_hom_id := Subsingleton.elim _ _ }
    let e' : (wedgeObj (fun _ : ι => origin), κ) ≅ (origin, κ) := e.prod (Iso.refl κ)
    let p : G.obj (wedgeObj fun _ : ι => origin, κ) ⟶ ∏ᶜ fun _ : ι => G.obj (origin, κ) :=
      Pi.lift fun i => G.map (((wedgeProj i).app fun _ => origin, 𝟙 κ) :
        (wedgeObj fun _ : ι => origin, κ) ⟶ (origin, κ))
    have hp : Canon.IsWeakEquivalence p := h fun _ => origin
    have he : G.map e'.hom ≫ (Pi.lift fun _ : ι => 𝟙 (G.obj (origin, κ))) = p :=
      Pi.hom_ext _ _ fun i => by
        rw [Category.assoc, Pi.lift_π, Pi.lift_π, Category.comp_id]
        exact congrArg G.map (Prod.ext (Subsingleton.elim (α := (_ ⟶ origin)) _ _) rfl)
    exact (Canon.IsWeakEquivalence.comp_iff_right (.of_isIso (G.map e'.hom))).1 (he ▸ hp)
  refine ⟨fun k l => ?_, (weakEquivalences_iff _).2 h₀⟩
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨S, rfl, rfl, hS⟩ : ∃ S : ι → HigherCat.SegalGamma, rank (S i) = k ∧ rank (S j) = l ∧
      ∀ x, x ≠ i → x ≠ j → rank (S x) = 0 :=
    ⟨fun x => (if x = i then k else if x = j then l else 0 : ℕ), if_pos rfl,
      (if_neg hij.symm).trans (if_pos rfl), fun x hi hj => (if_neg hi).trans (if_neg hj)⟩
  let p : G.obj (wedgeObj S, κ) ⟶ ∏ᶜ fun i => G.obj (S i, κ) := Pi.lift fun i =>
    G.map (((wedgeProj i).app S, 𝟙 κ) : (wedgeObj S, κ) ⟶ (S i, κ))
  have hp : Canon.IsWeakEquivalence p := h S
  let e : (pairObj (S i) (S j), κ) ≅ (wedgeObj S, κ) := (pairIso S hij hS).prod (Iso.refl κ)
  have hS' (y : ι) (hi : y ≠ i) (hj : y ≠ j) :
      Canon.IsWeakEquivalence (toPoint (G.obj (S y, κ))) := by
    rw [show S y = origin from hS y hi hj]
    exact h₀
  have key := (hp.comp (isWeakEquivalence_prod_lift (fun y => G.obj (S y, κ))
    (fun y => x ≫ G.map (((zeroMap origin (S y)), 𝟙 κ) : (origin, κ) ⟶ (S y, κ))) hij hS'))
  let l₁ : G.obj (pairObj (S i) (S j), κ) ⟶ G.obj (S i, κ) := G.map
    ((ofFinPointed.map (FinPointed.collapseLeft (rank (S i)) (rank (S j))), 𝟙 κ) :
      (pairObj (S i) (S j), κ) ⟶ (S i, κ))
  let l₂ : G.obj (pairObj (S i) (S j), κ) ⟶ G.obj (S j, κ) := G.map
    ((ofFinPointed.map (FinPointed.collapseRight (rank (S i)) (rank (S j))), 𝟙 κ) :
      (pairObj (S i) (S j), κ) ⟶ (S j, κ))
  refine (weakEquivalences_iff _).2 ?_
  change Canon.IsWeakEquivalence (prod.lift l₁ l₂)
  have he : prod.lift l₁ l₂ = G.map e.hom ≫ p ≫ prod.lift (Pi.π _ i) (Pi.π _ j) := by
    refine prod.hom_ext ?_ ?_
    · rw [prod.lift_fst, Category.assoc, Category.assoc, prod.lift_fst, Pi.lift_π]
      exact (congrArg G.map (Prod.ext (pairIso_hom_comp_left S hij hS).symm
        (Category.id_comp _).symm)).trans (G.map_comp _ _)
    · rw [prod.lift_snd, Category.assoc, Category.assoc, prod.lift_snd, Pi.lift_π]
      exact (congrArg G.map (Prod.ext (pairIso_hom_comp_right S hij hS).symm
        (Category.id_comp _).symm)).trans (G.map_comp _ _)
  rw [he]
  exact (Canon.IsWeakEquivalence.of_isIso (G.map e.hom)).comp key

/-- A map to a simplicial set without points is an isomorphism. -/
theorem isIso_of_isEmpty {X Y : SSet.{0}} (f : X ⟶ Y) (h : IsEmpty (Δ[0] ⟶ Y)) : IsIso f := by
  have hY (n : SimplexCategoryᵒᵖ) : IsEmpty (Y.obj n) :=
    ⟨fun y => h.false (SSet.yonedaEquiv.symm
      (Y.map (SimplexCategory.const ⦋0⦌ n.unop 0).op y))⟩
  have (n : SimplexCategoryᵒᵖ) : IsIso (f.app n) :=
    (isIso_iff_bijective _).2 ⟨fun x => ((hY n).false (f.app n x)).elim, fun y => (hY n).elim y⟩
  exact NatIso.isIso_of_isIso_app f

/-- **The two special conditions.** For a finite set `ι` with at least two elements, a diagram `G`
of simplicial sets on finite pointed sets and parameters takes wedges over `ι` to products, up to
weak equivalence, exactly when at each parameter its `Γ`-space is special in the official sense or
has no points at all. -/
theorem isSpecial_iff [Nontrivial ι] : IsSpecial ι G ↔
    ∀ κ, (gammaSpaceAt G κ).IsSpecial ∨ IsEmpty (Δ[0] ⟶ G.obj (origin, κ)) := by
  refine ⟨fun h κ => ?_, ?_⟩
  · rw [or_iff_not_imp_right, not_isEmpty_iff]
    exact fun ⟨x⟩ => isSpecial_gammaSpaceAt (ι := ι) x fun S => h (S, κ)
  · rintro h ⟨S, κ⟩
    obtain h | h := h κ
    · exact isWeakEquivalence_lift h S
    · obtain ⟨i⟩ := (inferInstance : Nonempty ι)
      have := isIso_of_isEmpty (Pi.lift fun i ↦ G.map ((wedgeProjAt i K).app (S, κ)))
        ⟨fun y => h.false (y ≫ Pi.π _ i ≫
          G.map (((zeroMap (S i) origin), 𝟙 κ) : (S i, κ) ⟶ (origin, κ)))⟩
      exact .of_isIso _

end Published2.Links.SegalGamma
