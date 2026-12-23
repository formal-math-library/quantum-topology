/-
The complex of a diagram without unbounded weights over the tuples of states of its layers.
-/
import Canon.Lemmas.FoamCategories.Comparison.LayerStates

/-!
# The complex of a diagram as a complex of states

Without the unbounded weights the complex of a sequence of layers with forward crossings has one
summand for each tuple of states of the layers: the horizontal composite of their terms, in the
sum of their degrees.  Its differential between two tuples changes one layer by the differential
of that layer, with the sign of the degrees of the layers before, and keeps the others.

* `FoamCat.pathTerm`, `FoamCat.pathMap`: composites of terms and of maps between them.
* `FoamCat.pathStep`: the differential between two tuples.
* `FoamCat.exists_pathSplitting`: **the splitting**.
* `FoamCat.pathStep_eq_smul`, `FoamCat.pathStep_eq_zero`: its entries.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits KacMoody Diagram.Layered
  MatrixFactorization

noncomputable section

namespace FoamCat

variable {n : ℕ}

instance : ∀ l : LinkLayer n, DecidableEq (LayerState l)
  | (_, .inr (.inr (.inr (x, y, _))), _) =>
    inferInstanceAs (DecidableEq (CrossingState y.colour x.colour))
  | (_, .inl _, _) => inferInstanceAs (DecidableEq Unit)
  | (_, .inr (.inl _), _) => inferInstanceAs (DecidableEq Unit)
  | (_, .inr (.inr (.inl _)), _) => inferInstanceAs (DecidableEq Unit)

/-- A state for every layer of a sequence. -/
abbrev PathState (ls : List (LinkLayer n)) : Type :=
  ∀ i : Fin ls.length, LayerState ls[(i : ℕ)]

/-- A tuple of states is one of the first layer and a tuple of the others. -/
def pathStateEquiv (l : LinkLayer n) (ls : List (LinkLayer n)) :
    LayerState l × PathState ls ≃ PathState (l :: ls) where
  toFun x := fun i => match i with
    | ⟨0, _⟩ => x.1
    | ⟨j + 1, h⟩ => x.2 ⟨j, Nat.lt_of_succ_lt_succ h⟩
  invFun τ := (τ ⟨0, Nat.succ_pos _⟩, fun i => τ i.succ)
  left_inv _ := rfl
  right_inv _ := funext fun i => match i with
    | ⟨0, _⟩ => rfl
    | ⟨_ + 1, _⟩ => rfl

/-- The degree of a tuple of states. -/
def pathDegree {ls : List (LinkLayer n)} (τ : PathState ls) : ℤ :=
  ∑ i, layerDegree _ (τ i)

/-- The degrees of the layers before one. -/
def degreeBefore {ls : List (LinkLayer n)} (τ : PathState ls) (i : Fin ls.length) : ℤ :=
  ∑ l, if l < i then layerDegree _ (τ l) else 0

/-- The letters of a sequence of layers at a tuple of states, the last layer first. -/
def pathLetters (s : ℕ) : ∀ ls : List (LinkLayer n), PathState ls → List (ℤˣ × ℕ × ℕ)
  | [], _ => []
  | l :: ls, τ =>
    pathLetters s ls (fun i => τ i.succ) ++ layerLetters s l (τ ⟨0, Nat.succ_pos _⟩)

variable (k : Type u) [Field k] (s : ℕ)

/-- The identity between the terms of one state of a layer, zero between two different ones. -/
def layerDelta (l : LinkLayer n) (t t' : LayerState l) :
    layerTerm k s l t ⟶ layerTerm k s l t' :=
  if h : t = t' then eqToHom (congrArg (layerTerm k s l) h) else 0

/-- The composite of the terms of a tuple of states. -/
def pathTerm : ∀ (ls : List (LinkLayer n)) (u v : List (Strand n)), IsTanglePath u ls v →
    PathState ls → (killedWeight (k := k) n (stageWeight s u) ⟶ killedWeight n (stageWeight s v))
  | [], _, _, rfl, _ => 𝟙 _
  | l :: ls, _, v, ⟨rfl, hp⟩, τ =>
    layerTerm k s l (τ ⟨0, Nat.succ_pos _⟩) ≫ pathTerm ls _ v hp fun i => τ i.succ

/-- The composite of maps between the terms of two tuples of states. -/
def pathMap : ∀ (ls : List (LinkLayer n)) (u v : List (Strand n)) (h : IsTanglePath u ls v)
    (τ τ' : PathState ls), (∀ i, layerTerm k s _ (τ i) ⟶ layerTerm k s _ (τ' i)) →
    (pathTerm k s ls u v h τ ⟶ pathTerm k s ls u v h τ')
  | [], _, _, rfl, _, _, _ => 𝟙 _
  | _ :: ls, _, v, ⟨rfl, hp⟩, τ, τ', f =>
    hcomp₂ (f ⟨0, Nat.succ_pos _⟩)
      (pathMap ls _ v hp (fun i => τ i.succ) (fun i => τ' i.succ) fun i => f i.succ)

variable {k s}

/-- The maps that change one layer by its differential and keep the others. -/
def layerStepFamily {ls : List (LinkLayer n)} (τ τ' : PathState ls) (i l : Fin ls.length) :
    layerTerm k s _ (τ l) ⟶ layerTerm k s _ (τ' l) :=
  if l = i then layerDiff k s _ (τ l) (τ' l) else layerDelta k s _ (τ l) (τ' l)

variable (k s) in
/-- The differential between the terms of two tuples of states. -/
def pathStep (ls : List (LinkLayer n)) (u v : List (Strand n)) (h : IsTanglePath u ls v)
    (τ τ' : PathState ls) : pathTerm k s ls u v h τ ⟶ pathTerm k s ls u v h τ' :=
  ∑ i, (degreeBefore τ i).negOnePow • pathMap k s ls u v h τ τ' (layerStepFamily τ τ' i)

/-- The comparison of two summands of the complex of a layer. -/
theorem delta_layerSplitting (l : LinkLayer n) (hl : IsForwardLayer l) (t t' : LayerState l) :
    (layerSplitting (k := k) (s := s) l hl).delta t t' = layerDelta k s l t t' := by
  by_cases h : t = t'
  · subst h
    rw [Splitting.delta_self, layerDelta, dif_pos rfl]
    rfl
  · rw [Splitting.delta_of_ne _ h, layerDelta, dif_neg h]
    rfl

/-- An isomorphism of the second factor can be moved into it. -/
theorem whiskerLeft_hcomp₂_whiskerLeft {B : Type*} [Bicategory B] {a b c : B} {f f' : a ⟶ b}
    {g g' h h' : b ⟶ c} (η : f ⟶ f') (α : h ⟶ g) (θ : g ⟶ g') (β : g' ⟶ h') :
    (f ◁ α) ≫ hcomp₂ η θ ≫ (f' ◁ β) = hcomp₂ η (α ≫ θ ≫ β) := by
  simp only [hcomp₂, whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]

/-- A composite with zero in the first factor. -/
theorem hcomp₂_zero_left {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [LocallyPreadditive B] {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (θ : g ⟶ g') :
    hcomp₂ (0 : f ⟶ f') θ = 0 :=
  haveI := precomposing_additive a b c
  Splitting.tensorHom_zero_left (precomposing a b c) θ

/-- A composite with zero in the second factor. -/
theorem hcomp₂_zero_right {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [LocallyPreadditive B] {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') :
    hcomp₂ η (0 : g ⟶ g') = 0 :=
  haveI : ∀ f : a ⟶ b, ((precomposing a b c).obj f).Additive := precomposing_obj_additive a b c
  Splitting.tensorHom_zero_right (precomposing a b c) η

/-- Signed sums in the second factor of a composite. -/
theorem hcomp₂_sum_smul {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [LocallyPreadditive B] {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') {ι : Type*}
    (I : Finset ι) (r : ι → ℤˣ) (θ : ι → (g ⟶ g')) :
    hcomp₂ η (∑ i ∈ I, r i • θ i) = ∑ i ∈ I, r i • hcomp₂ η (θ i) := by
  let F : (g ⟶ g') →+ (f ≫ g ⟶ f' ≫ g') := AddMonoidHom.mk' (hcomp₂ η) fun x y => by
    simp only [hcomp₂, LocallyPreadditive.whiskerLeft_add, Preadditive.comp_add]
  refine (map_sum F _ I).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Units.smul_def, map_zsmul]
  rfl

/-- An isomorphism of the second factor moved into a sum of two signed composites. -/
theorem whiskerLeft_conj_add {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    {a b c : B} {f f' : a ⟶ b} {g g' h h' : b ⟶ c} (η η' : f ⟶ f') (α : h ⟶ g)
    (θ θ' : g ⟶ g') (β : g' ⟶ h') (r : ℤˣ) :
    (f ◁ α) ≫ (hcomp₂ η θ + r • hcomp₂ η' θ') ≫ (f' ◁ β) =
      hcomp₂ η (α ≫ θ ≫ β) + r • hcomp₂ η' (α ≫ θ' ≫ β) := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, Units.smul_def, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, whiskerLeft_hcomp₂_whiskerLeft]

/-- The matrix of a composite seen at isomorphic second factors. -/
theorem conj_mat_hcompSplitting {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {a b c : B}
    {K : BoundedHomComplex a b} {L : BoundedHomComplex b c} {S T : Type} [Fintype S] [Fintype T]
    (A : Splitting K.1 S) (A' : Splitting L.1 T) {O : T → (b ⟶ c)} (e : ∀ t, A'.obj t ≅ O t)
    (x y : S × T) :
    (A.obj x.1 ◁ (e x.2).inv) ≫ (hcompSplitting A A').mat x y ≫ (A.obj y.1 ◁ (e y.2).hom) =
      hcomp₂ (A.mat x.1 y.1) ((e x.2).inv ≫ A'.delta x.2 y.2 ≫ (e y.2).hom) +
        (A.deg x.1).negOnePow •
          hcomp₂ (A.delta x.1 y.1) ((e x.2).inv ≫ A'.mat x.2 y.2 ≫ (e y.2).hom) := by
  rw [mat_hcompSplitting]
  exact whiskerLeft_conj_add _ _ _ _ _ _ _

/-- The differential between two tuples, split at the first layer. -/
theorem pathStep_cons (l : LinkLayer n) (ls : List (LinkLayer n)) (v : List (Strand n))
    (hp : IsTanglePath (l.cod Strand.reverse PEmpty.elim) ls v) (τ τ' : PathState (l :: ls)) :
    pathStep k s (l :: ls) _ v ⟨rfl, hp⟩ τ τ' =
      hcomp₂ (layerDiff k s l (τ ⟨0, Nat.succ_pos _⟩) (τ' ⟨0, Nat.succ_pos _⟩))
          (pathMap k s ls _ v hp (fun i => τ i.succ) (fun i => τ' i.succ)
            fun i => layerDelta k s _ (τ i.succ) (τ' i.succ)) +
        (layerDegree l (τ ⟨0, Nat.succ_pos _⟩)).negOnePow •
          hcomp₂ (layerDelta k s l (τ ⟨0, Nat.succ_pos _⟩) (τ' ⟨0, Nat.succ_pos _⟩))
            (pathStep k s ls _ v hp (fun i => τ i.succ) fun i => τ' i.succ) := by
  refine (Fin.sum_univ_succ fun i : Fin (ls.length + 1) =>
    (degreeBefore τ i).negOnePow •
      pathMap k s (l :: ls) _ v ⟨rfl, hp⟩ τ τ' (layerStepFamily τ τ' i)).trans ?_
  have hsucc : ∀ i : Fin ls.length, degreeBefore τ i.succ =
      layerDegree l (τ ⟨0, Nat.succ_pos _⟩) + degreeBefore (fun i => τ i.succ) i := by
    intro i
    refine (Fin.sum_univ_succ fun j : Fin (ls.length + 1) =>
      if j < i.succ then layerDegree _ (τ j) else 0).trans ?_
    refine congrArg₂ HAdd.hAdd (if_pos i.succ_pos) (Finset.sum_congr rfl fun j _ => ?_)
    exact if_congr Fin.succ_lt_succ_iff rfl rfl
  refine congrArg₂ HAdd.hAdd ?_ ?_
  · rw [show degreeBefore τ (0 : Fin (ls.length + 1)) = 0 from
      Finset.sum_eq_zero fun i _ => if_neg (Nat.not_lt_zero _), Int.negOnePow_zero, one_smul]
    rfl
  · refine Eq.trans ?_ (congrArg (HSMul.hSMul _) (hcomp₂_sum_smul _ _ _ _)).symm
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) Finset.smul_sum.symm
    refine Eq.trans ?_ (smul_smul _ _ _).symm
    rw [hsucc, Int.negOnePow_add]
    refine congrArg (HSMul.hSMul _) (congrArg₂ hcomp₂ (if_neg i.succ_ne_zero.symm) ?_)
    exact congrArg (pathMap k s ls _ v hp _ _) (funext fun j => if_congr (Fin.succ_inj) rfl rfl)

/-- **The complex of a sequence of layers split over the tuples of states.** -/
theorem exists_pathSplitting : ∀ (ls : List (LinkLayer n)) (u v : List (Strand n))
    (h : IsTanglePath u ls v), (∀ l ∈ ls, IsForwardLayer l) →
    ∃ (S : Splitting (pathComplex (fun u => killedWeight (k := k) n (stageWeight s u))
        (killedLayer k s) ls u v h).1 (PathState ls))
      (e : ∀ τ, S.obj τ ≅ pathTerm k s ls u v h τ),
      (∀ τ, S.deg τ = pathDegree τ) ∧
      (∀ τ τ', (e τ).inv ≫ S.delta τ τ' ≫ (e τ').hom =
        pathMap k s ls u v h τ τ' fun l => layerDelta k s _ (τ l) (τ' l)) ∧
      ∀ τ τ', (e τ).inv ≫ S.mat τ τ' ≫ (e τ').hom = pathStep k s ls u v h τ τ'
  | [], u, _, rfl, _ => by
    have : HasZeroObject (killedWeight (k := k) n (stageWeight s u) ⟶
        killedWeight n (stageWeight s u)) := hasZeroObject_of_hasFiniteBiproducts _
    let e₀ : Unit ≃ PathState ([] : List (LinkLayer n)) :=
      { toFun := fun _ i => i.elim0
        invFun := fun _ => ()
        left_inv := fun _ => rfl
        right_inv := fun _ => funext fun i => i.elim0 }
    refine ⟨(Splitting.single (𝟙 (killedWeight (k := k) n (stageWeight s u))) 0).reindex e₀,
      fun _ => Iso.refl _, fun τ => ?_, fun τ τ' => ?_, fun τ τ' => ?_⟩
    · exact Finset.sum_empty.symm
    · obtain rfl : τ = τ' := funext fun i => i.elim0
      exact ((Category.id_comp _).trans (Category.comp_id _)).trans (Splitting.delta_self _ τ)
    · refine ((Category.id_comp _).trans (Category.comp_id _)).trans ?_
      exact (Splitting.mat_eq_zero _ (by simp [Splitting.reindex, Splitting.single])).trans
        Finset.sum_empty.symm
  | l :: ls, _, v, ⟨rfl, hp⟩, hf => by
    obtain ⟨S, e, hdeg, hdelta, hmat⟩ := exists_pathSplitting ls _ v hp
      fun l' h' => hf l' (List.mem_cons_of_mem l h')
    let A := layerSplitting (k := k) (s := s) l (hf l List.mem_cons_self)
    refine ⟨(hcompSplitting A S).reindex (pathStateEquiv l ls),
      fun τ => whiskerLeftIso _ (e fun i => τ i.succ), fun τ => ?_, fun τ τ' => ?_,
      fun τ τ' => ?_⟩
    · show A.deg (τ ⟨0, Nat.succ_pos _⟩) + S.deg (fun i => τ i.succ) = _
      rw [hdeg]
      exact (Fin.sum_univ_succ fun i : Fin (ls.length + 1) => layerDegree _ (τ i)).symm
    · show (layerTerm k s l _ ◁ (e _).inv) ≫ (hcompSplitting A S).delta _ _ ≫
        (layerTerm k s l _ ◁ (e _).hom) = _
      refine ((congrArg (fun φ => _ ≫ φ ≫ _) (delta_hcompSplitting A S _ _)).trans
        (whiskerLeft_hcomp₂_whiskerLeft _ _ _ _)).trans ?_
      exact congrArg₂ hcomp₂ (delta_layerSplitting l _ _ _) (hdelta _ _)
    · refine (congrArg (fun φ => _ ≫ φ ≫ _)
        (Splitting.mat_reindex (hcompSplitting A S) (pathStateEquiv l ls) τ τ')).trans ?_
      refine (conj_mat_hcompSplitting A S e ((pathStateEquiv l ls).symm τ)
        ((pathStateEquiv l ls).symm τ')).trans ?_
      refine Eq.trans ?_ (pathStep_cons l ls v hp τ τ').symm
      exact congrArg₂ HAdd.hAdd
        (congrArg₂ hcomp₂ (Splitting.mat_ofIsZero _ _ _ _ _) (hdelta _ _))
        (congrArg (HSMul.hSMul _)
          (congrArg₂ hcomp₂ (delta_layerSplitting l _ _ _) (hmat _ _)))

/-- A composite of maps one of which is zero. -/
theorem pathMap_eq_zero : ∀ (ls : List (LinkLayer n)) (u v : List (Strand n))
    (h : IsTanglePath u ls v) (τ τ' : PathState ls)
    (f : ∀ i, layerTerm k s _ (τ i) ⟶ layerTerm k s _ (τ' i)) (i : Fin ls.length),
    f i = 0 → pathMap k s ls u v h τ τ' f = 0
  | [], _, _, _, _, _, _, i, _ => i.elim0
  | _ :: _, _, _, ⟨rfl, _⟩, _, _, _, ⟨0, _⟩, h0 =>
    (congrArg (fun φ => hcomp₂ φ _) h0).trans (hcomp₂_zero_left _)
  | _ :: ls, _, v, ⟨rfl, hp⟩, τ, τ', f, ⟨j + 1, hj⟩, h0 =>
    (congrArg (hcomp₂ _) (pathMap_eq_zero ls _ v hp (fun i => τ i.succ) (fun i => τ' i.succ)
      (fun i => f i.succ) ⟨j, Nat.lt_of_succ_lt_succ hj⟩ h0)).trans (hcomp₂_zero_right _)

/-- **Tuples that differ at one layer** are joined by the signed differential of that layer. -/
theorem pathStep_eq_smul {ls : List (LinkLayer n)} {u v : List (Strand n)}
    {h : IsTanglePath u ls v} {τ τ' : PathState ls} {i : Fin ls.length} (hne : τ' i ≠ τ i) :
    pathStep k s ls u v h τ τ' =
      (degreeBefore τ i).negOnePow • pathMap k s ls u v h τ τ' (layerStepFamily τ τ' i) := by
  refine Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)
  rw [pathMap_eq_zero ls u v h τ τ' _ i
    ((if_neg (Ne.symm hj)).trans (dif_neg (Ne.symm hne))), smul_zero]

/-- Tuples that do not differ at exactly one layer by one degree are not joined. -/
theorem pathStep_eq_zero {ls : List (LinkLayer n)} {u v : List (Strand n)}
    {h : IsTanglePath u ls v} {τ τ' : PathState ls}
    (hne : ¬ ∃ i, (∀ l ≠ i, τ' l = τ l) ∧
      layerDegree _ (τ' i) = layerDegree _ (τ i) + 1) :
    pathStep k s ls u v h τ τ' = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : ∀ l ≠ i, τ' l = τ l
  · rw [pathMap_eq_zero ls u v h τ τ' _ i ((if_pos rfl).trans
      ((killedLayer k s _).1.shape _ _ fun e => hne ⟨i, hi, e.symm⟩)), smul_zero]
  · simp only [not_forall] at hi
    obtain ⟨l, hl, hτ⟩ := hi
    rw [pathMap_eq_zero ls u v h τ τ' _ l ((if_neg hl).trans (dif_neg (Ne.symm hτ))), smul_zero]

end FoamCat

end
