import Canon.InfinityCat.GoodDeltaMonoidal
import Canon.Lemmas.FoundationalLemmas.GoodDelta.OneAxisSuffices
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.ConstantDiagram
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.PairedColimits
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.PrLLimits.ProductColimit
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Sifted colimits in the fibres of a good infinity-category

An infinity-category with several compatible tensor products is good exactly when all fibres over
the products of simplices have small sifted colimits and all functors associated to edges of the
base preserve them (the analogue of Lurie, *Higher algebra*, Proposition 3.2.3.1).

## Main results

* `InfinityCat.isGoodDeltaMonoidal_iff_transports`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
open FoundationalLemmas FoundationalLemmas.GoodDelta

namespace InfinityCat

variable {K X Z A : SSet.{u}}

section Power

variable {ι : Type} [Quasicategory A] {F : ι → (Z ⟶ A)} (hF : IsEquivalence (Pi.lift F))

include hF

/-- In a quasicategory with an equivalence onto a power the colimits exist and are computed
componentwise. -/
theorem exists_isColimitCocone_of_isEquivalence_pi (hA : HasColimitsOfShape K A) (d : K ⟶ Z) :
    ∃ (h : K ⊗ Δ[1] ⟶ Z) (x : Z _⦋0⦌), ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
      ∀ i, IsColimitCocone (h ≫ F i) ((F i).app _ x) := by
  obtain ⟨h₁, h₂, G, hη, hε⟩ := id hF
  obtain ⟨h, x, hd, hh, hi⟩ := exists_isColimitCocone_fan (productIsProduct fun _ : ι => A)
    (fun _ => hA) (d ≫ Pi.lift F)
  have hx := hh.1
  have e : AreNaturallyEquivalent (ι₀ ≫ h ≫ G) d := by
    have k := hη.comp_left d
    rw [Category.comp_id, ← Category.assoc, ← hd, Category.assoc] at k
    exact k.symm
  have hG : IsColimitCocone (h ≫ G) (G.app _ x) :=
    (hF.isColimitCocone_comp_iff (ι₁_comp_comp_eq_const G hx)).1 (by
      have k := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hε hx).2 (by
        simpa using hh)
      simpa using k)
  obtain ⟨h', x', hd', hh', hY⟩ := hG.exists_of_areNaturallyEquivalent e
  refine ⟨h', x', hd', hh', fun i => hY A (F i) ?_⟩
  have k := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent
    (hε.comp_right (Pi.π _ i)) hx).2 (by simpa using hi i)
  simpa using k

/-- A map to a quasicategory with an equivalence onto a power preserves the colimits that its
components preserve. -/
theorem preservesColimitsOfShape_of_isEquivalence_pi {G : X ⟶ Z}
    (hG : ∀ i, PreservesColimitsOfShape K (G ≫ F i)) : PreservesColimitsOfShape K G :=
  fun h x hh => by
    have hx := ι₁_comp_comp_eq_const G hh.1
    refine (hF.isColimitCocone_comp_iff hx).1 (IsColimitCocone.of_isLimit_fan
      (productIsProduct fun _ : ι => A) (ι₁_comp_comp_eq_const _ hx) fun i => ?_)
    have k := hG i h x hh
    rw [← Pi.lift_π F i, ← Category.assoc, ← Category.assoc] at k
    exact k

end Power

/-- A functor of two variables that preserves colimits may be composed with two functors that
do. -/
theorem preservesColimitsOfShape_comp_lift_comp {B C : SSet.{u}} {P : X ⟶ Z} {F : Z ⟶ A}
    {G : Z ⟶ B} {T : A ⊗ B ⟶ C} (hF : PreservesColimitsOfShape K (P ≫ F))
    (hG : PreservesColimitsOfShape K (P ≫ G)) (hT : PreservesColimitsOfShape K T) :
    PreservesColimitsOfShape K (P ≫ lift F G ≫ T) := fun h x hh => by
  have k := hT _ _ (isColimitCocone_lift (hF h x hh) (hG h x hh))
  rw [← comp_lift, ← comp_lift, Category.assoc, Category.assoc] at k
  exact k

namespace DeltaN

variable {n : ℕ} {I J : Fin n → SimplexCategory}

/-- The number of elementary intervals between the ends of the image of a morphism in the
coordinate `j`. -/
def width (φ : of.{u} I ⟶ of J) (j : Fin n) : ℕ :=
  ((φ j).toOrderHom (Fin.last _) : ℕ) - (φ j).toOrderHom 0

/-- A morphism factors through the interval that its image spans. -/
theorem exists_eq_comp_of_width (φ : of.{u} I ⟶ of J) :
    ∃ (α : of.{u} I ⟶ of fun j => ⦋width φ j⦌) (β : (of fun j => ⦋width φ j⦌) ⟶ of.{u} J),
      α ≫ β = φ := by
  have h₀ : ∀ j x, (φ j).toOrderHom 0 ≤ (φ j).toOrderHom x := fun j x =>
    (φ j).toOrderHom.monotone (Fin.zero_le x)
  have h₁ : ∀ j x, (φ j).toOrderHom x ≤ (φ j).toOrderHom (Fin.last _) := fun j x =>
    (φ j).toOrderHom.monotone (Fin.le_last x)
  refine ⟨fun j => SimplexCategory.mkHom
      ⟨fun x => ⟨((φ j).toOrderHom x : ℕ) - (φ j).toOrderHom 0, ?_⟩, fun x y h => ?_⟩,
    fun j => SimplexCategory.mkHom
      ⟨fun x => ⟨((φ j).toOrderHom 0 : ℕ) + x, ?_⟩, fun x y h => ?_⟩, ?_⟩
  · have := Fin.le_def.1 (h₁ j x)
    unfold width
    omega
  · have := Fin.le_def.1 ((φ j).toOrderHom.monotone h)
    exact Fin.le_def.2 (Nat.sub_le_sub_right this _)
  · have := Fin.le_def.1 (h₀ j (Fin.last _))
    have := x.2
    have := ((φ j).toOrderHom (Fin.last _)).2
    simp only [width] at *
    omega
  · exact Fin.le_def.2 (Nat.add_le_add_left (Fin.le_def.1 h) _)
  · funext j
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => Fin.ext ?_))
    exact Nat.add_sub_cancel' (Fin.le_def.1 (h₀ j x))

/-- The active morphism from the corolla to `[2]`. -/
abbrev merge : corolla.{u} 1 ⟶ of fun _ : Fin 1 => ⦋2⦌ := fun _ => SimplexCategory.δ (1 : Fin 3)

/-- Morphisms of the simplex category from an interval are determined by their ends. -/
theorem hom_ext_of_len_eq_one {a b : SimplexCategory} (ha : a.len = 1) {f g : a ⟶ b}
    (h₀ : f.toOrderHom 0 = g.toOrderHom 0)
    (h₁ : f.toOrderHom (Fin.last _) = g.toOrderHom (Fin.last _)) : f = g := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => ?_))
  have hx : x = 0 ∨ x = Fin.last _ := by
    have := x.2
    rw [Fin.ext_iff, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    omega
  rcases hx with rfl | rfl
  · exact h₀
  · exact h₁

/-- A morphism from the corolla whose image spans at least two elementary intervals on an axis is
the active morphism of that axis followed by a morphism with narrower cells. -/
theorem exists_axes_map_comp_eq (σ : Fin 1 ↪ Fin n)
    (φ : (axes.{u} σ).obj (corolla 1) ⟶ of J) (h : 2 ≤ width φ (σ 0)) :
    ∃ ψ : (axes.{u} σ).obj (of fun _ => ⦋2⦌) ⟶ of J, (axes.{u} σ).map merge ≫ ψ = φ ∧
      ∀ c : Fin 2, ∑ j, width ((axes.{u} σ).map (cellHom (fun _ : Fin 1 => ⦋2⦌) fun _ => c) ≫ ψ) j <
        ∑ j, width φ j := by
  let X : DeltaN.{u} 1 := of fun _ => ⦋2⦌
  let a : Fin n → ℕ := fun j => (φ j).toOrderHom 0
  let b : Fin n → ℕ := fun j => (φ j).toOrderHom (Fin.last _)
  have hab : ∀ j, a j ≤ b j := fun j => Fin.le_def.1 ((φ j).toOrderHom.monotone (Fin.zero_le _))
  have hb : ∀ j, b j < (J j).len + 1 := fun j => ((φ j).toOrderHom (Fin.last _)).2
  let v : ∀ j, ℕ → ℕ := fun j x =>
    if x = 0 then a j else if x = (((axes.{u} σ).obj X).shape j).len then b j
      else min (a j + 1) (b j)
  let ψ : (axes.{u} σ).obj X ⟶ of J := fun j => SimplexCategory.mkHom
    ⟨fun x => ⟨v j x, by
      have := hab j
      have := hb j
      simp only [v]
      split_ifs <;> omega⟩, fun x y hxy => Fin.le_def.2 (by
      have := hab j
      have := Fin.le_def.1 hxy
      have hy : (y : ℕ) ≤ (((axes.{u} σ).obj X).shape j).len := Nat.lt_succ_iff.1 y.2
      simp only [v]
      split_ifs <;> omega)⟩
  have hne : ∀ j : Fin n, j ≠ σ 0 → ∀ i, σ i ≠ j := fun j hj i hi =>
    hj (by rw [← hi, Subsingleton.elim i 0])
  have l₁ : ∀ j, (((axes.{u} σ).obj (corolla 1)).shape j).len = 1 := fun j => by
    rw [axes_obj_corolla_eq]
    rfl
  have l₂ : (((axes.{u} σ).obj X).shape (σ 0)).len = 2 := len_axes_obj_apply σ X 0
  have l₂' : ∀ j, j ≠ σ 0 → (((axes.{u} σ).obj X).shape j).len = 1 := fun j hj =>
    len_axes_obj_of_forall_ne σ X (hne j hj)
  -- the ends of the image of a morphism followed by `ψ`
  have h₀ : ∀ (f : corolla.{u} 1 ⟶ X), ((((axes.{u} σ).map f ≫ ψ) (σ 0)).toOrderHom 0 : ℕ) =
      v (σ 0) ((f 0).toOrderHom 0) := fun f =>
    congrArg (v (σ 0)) (val_axes_map_apply σ 0 f 0 0 rfl)
  have h₁ : ∀ (f : corolla.{u} 1 ⟶ X),
      ((((axes.{u} σ).map f ≫ ψ) (σ 0)).toOrderHom (Fin.last _) : ℕ) =
        v (σ 0) ((f 0).toOrderHom 1) := fun f =>
    congrArg (v (σ 0)) (val_axes_map_apply σ 0 f _ 1 (l₁ _))
  have h₀' : ∀ (f : corolla.{u} 1 ⟶ X) (j) (_ : j ≠ σ 0),
      ((((axes.{u} σ).map f ≫ ψ) j).toOrderHom 0 : ℕ) = a j := fun f j hj =>
    (congrArg (v j) (val_axes_map_of_forall_ne σ (hne j hj) f 0)).trans (if_pos rfl)
  have h₁' : ∀ (f : corolla.{u} 1 ⟶ X) (j) (_ : j ≠ σ 0),
      ((((axes.{u} σ).map f ≫ ψ) j).toOrderHom (Fin.last _) : ℕ) = b j := fun f j hj => by
    refine (congrArg (v j) ((val_axes_map_of_forall_ne σ (hne j hj) f (Fin.last _)).trans
      (l₁ j))).trans ?_
    simp [v, l₂' j hj]
  refine ⟨ψ, ?_, fun c => ?_⟩
  · funext j
    refine hom_ext_of_len_eq_one (l₁ j) (Fin.ext ?_) (Fin.ext ?_)
    · by_cases hj : j = σ 0
      · subst hj
        exact (h₀ _).trans (if_pos rfl)
      · exact h₀' _ j hj
    · by_cases hj : j = σ 0
      · subst hj
        refine (h₁ _).trans ?_
        change v (σ 0) 2 = b (σ 0)
        simp [v, l₂]
      · exact h₁' _ j hj
  · have hc : ∀ j, j ≠ σ 0 → width ((axes.{u} σ).map
        (cellHom (fun _ : Fin 1 => ⦋2⦌) fun _ => c) ≫ ψ) j = width φ j := fun j hj =>
      congrArg₂ (fun x y : ℕ => x - y) (h₁' _ j hj) (h₀' _ j hj)
    have hc' : width ((axes.{u} σ).map (cellHom (fun _ : Fin 1 => ⦋2⦌) fun _ => c) ≫ ψ) (σ 0) <
        width φ (σ 0) := by
      have h2 : a (σ 0) + 2 ≤ b (σ 0) := by
        have := hab (σ 0)
        change 2 ≤ b (σ 0) - a (σ 0) at h
        omega
      refine lt_of_eq_of_lt (congrArg₂ (fun x y : ℕ => x - y) (h₁ _) (h₀ _)) ?_
      change _ < b (σ 0) - a (σ 0)
      fin_cases c
      · change v (σ 0) 1 - v (σ 0) 0 < _
        simp only [v, l₂]
        simp
        omega
      · change v (σ 0) 2 - v (σ 0) 1 < _
        simp only [v, l₂]
        simp
        omega
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨σ 0, Finset.mem_univ _, hc'⟩
    by_cases hj : j = σ 0
    · exact hj ▸ hc'.le
    · exact (hc j hj).le

end DeltaN

variable {n : ℕ} {V : SSet.{u}} {p : V ⟶ NDelta.{u} n}

/-- Two maps to a fibre over an object without cells are naturally equivalent. -/
theorem areNaturallyEquivalent_of_isEmpty_cell (hp : IsDeltaMonoidal n p)
    {I : Fin n → SimplexCategory} [IsEmpty (DeltaN.Cell I)]
    (a b : K ⟶ (fibre p (NDelta.pt I) : SSet.{u})) : AreNaturallyEquivalent a b := by
  have := hp.isCoCartesianFibration.1
  obtain ⟨F, -, -, -, G, h₁, -⟩ := hp.segal I
  have ha := h₁.comp_left a
  have hb := h₁.comp_left b
  rw [Category.comp_id] at ha hb
  rw [show a ≫ Pi.lift F ≫ G = b ≫ Pi.lift F ≫ G by
    rw [← Category.assoc, ← Category.assoc,
      show a ≫ Pi.lift F = b ≫ Pi.lift F from Pi.hom_ext _ _ isEmptyElim]] at ha
  exact ha.trans hb.symm

/-- The functor of a morphism that factors through an object without cells is constant, and so it
preserves the colimits of sifted shapes. -/
theorem preservesColimitsOfShape_of_isEmpty_cell (hp : IsDeltaMonoidal n p) (hK : IsSifted K)
    {I J L : Fin n → SimplexCategory} [IsEmpty (DeltaN.Cell L)] {α : DeltaN.of.{u} I ⟶ DeltaN.of L}
    {β : DeltaN.of L ⟶ DeltaN.of.{u} J} {φ : DeltaN.of.{u} I ⟶ DeltaN.of J} (hφ : α ≫ β = φ)
    {F : (fibre p (NDelta.pt J) : SSet.{u}) ⟶ fibre p (NDelta.pt I)}
    (hF : IsAssociatedFunctor p (arrowEdge φ) F) : PreservesColimitsOfShape K F := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  obtain ⟨B, hB⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc (arrowEdge β)
  obtain ⟨A, hA⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc (arrowEdge α)
  intro h x hh
  have e := ((areNaturallyEquivalent_of_isEmpty_cell hp (SSet.const (B.app _ x)) B).comp_right
    A).trans (areNaturallyEquivalent_arrowEdge_comp hc hφ hB hA hF)
  refine (IsColimitCocone.comp_iff_of_areNaturallyEquivalent e hh.1).1 ?_
  rw [SSet.const_comp, SSet.comp_const, SSet.const_app_vertex]
  exact isColimitCocone_const_of_isSifted hK _

/-- The inclusion of an axis on edges. -/
theorem axes_app_edgeMk (σ : Fin 1 ↪ Fin n) {X Y : DeltaN.{u} 1} (f : X ⟶ Y) :
    (arrowEdge (I := ((DeltaN.axes.{u} σ).obj X).shape) (J := ((DeltaN.axes.{u} σ).obj Y).shape)
      ((DeltaN.axes.{u} σ).map f)).edge =
        (NDelta.axes.{u} σ).app _ (nerve.edgeMk f.op).edge :=
  (nerveMap_app_mk₁ (DeltaN.axes.{u} σ).op f.op).symm

/-- The tensor product of an axis, read in the whole infinity-category. -/
theorem exists_axis_tensor (hp : IsDeltaMonoidal n p) (σ : Fin 1 ↪ Fin n)
    (hT : ∀ (W : SSet.{u}) (q : W ⟶ NDelta.{u} 1), IsDeltaRestriction σ p q →
      ∀ T, IsMonoidalProduct q T → PreservesColimitsOfShape K T) :
    ∃ T : (fibre p (NDelta.pt ((DeltaN.axes.{u} σ).obj (DeltaN.corolla 1)).shape) : SSet.{u}) ⊗
        (fibre p (NDelta.pt ((DeltaN.axes.{u} σ).obj (DeltaN.corolla 1)).shape) : SSet.{u}) ⟶
          fibre p (NDelta.pt ((DeltaN.axes.{u} σ).obj (DeltaN.corolla 1)).shape),
      PreservesColimitsOfShape K T ∧ IsProductOf p
        (arrowEdge (J := ((DeltaN.axes.{u} σ).obj (DeltaN.of fun _ => ⦋2⦌)).shape)
          ((DeltaN.axes.{u} σ).map (DeltaN.cellHom (fun _ => ⦋2⦌) fun _ => (0 : Fin 2))))
        (arrowEdge ((DeltaN.axes.{u} σ).map (DeltaN.cellHom (fun _ => ⦋2⦌) fun _ => (1 : Fin 2))))
        (arrowEdge ((DeltaN.axes.{u} σ).map DeltaN.merge)) T := by
  have hpull : IsDeltaRestriction σ p (pullback.snd p (NDelta.axes.{u} σ)) :=
    ⟨pullback.fst _ _, IsPullback.of_hasPullback _ _⟩
  have hq := isDeltaMonoidal_restriction hp hpull
  obtain ⟨φ, T, e, h, -, hprod⟩ := exists_axisProduct (IsPullback.of_hasPullback p _)
    hp.isCoCartesianFibration hq (nerveMap_app_mk₀ _ _) (nerveMap_app_mk₀ _ _) _ _ _
    (axes_app_edgeMk σ (DeltaN.cellHom (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)))
    (axes_app_edgeMk σ (DeltaN.cellHom (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)))
    (axes_app_edgeMk σ DeltaN.merge)
  exact ⟨T, preservesColimitsOfShape_of_conj φ (hT _ _ hpull _ h), hprod⟩

/-- The functors of the cells preserve the colimits which the underlying infinity-category has. -/
theorem preservesColimitsOfShape_cell (hp : IsDeltaMonoidal n p)
    (hA : HasColimitsOfShape K (deltaUnderlying n p : SSet.{u})) {J : Fin n → SimplexCategory}
    (c : DeltaN.Cell J) {F : (fibre p (NDelta.pt J) : SSet.{u}) ⟶ fibre p (NDelta.corolla n)}
    (hF : IsAssociatedFunctor p (NDelta.cellEdge J c) F) : PreservesColimitsOfShape K F := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  obtain ⟨G, hG, hG'⟩ := hp.segal J
  refine (GoodTypes.preservesColimitsOfShape_iff_of_areNaturallyEquivalent
    (hF.areNaturallyEquivalent hc rfl (hG c))).2 (preservesColimitsOfShape_of_exists _ fun d => ?_)
  obtain ⟨h, x, hd, hh, hi⟩ := exists_isColimitCocone_of_isEquivalence_pi hG' hA d
  exact ⟨h, x, hd, hh, hi c⟩

section Transports

variable (hp : IsDeltaMonoidal n p) (hK : IsSifted K)
  (hA : HasColimitsOfShape K (deltaUnderlying n p : SSet.{u}))
  (hT : ∀ (σ : Fin 1 ↪ Fin n) (W : SSet.{u}) (q : W ⟶ NDelta.{u} 1), IsDeltaRestriction σ p q →
    ∀ T, IsMonoidalProduct q T → PreservesColimitsOfShape K T)

include hp hK hA hT

/-- The functor of a morphism from the corolla preserves the colimits of a sifted shape that the
tensor products preserve. -/
theorem preservesColimitsOfShape_of_corolla {J : Fin n → SimplexCategory} (m : ℕ) :
    ∀ {I : Fin n → SimplexCategory} (_ : ∀ j, (I j).len = 1) (φ : DeltaN.of.{u} I ⟶ DeltaN.of J)
      (_ : ∑ j, DeltaN.width φ j = m)
      {F : (fibre p (NDelta.pt J) : SSet.{u}) ⟶ fibre p (NDelta.pt I)}
      (_ : IsAssociatedFunctor p (arrowEdge φ) F), PreservesColimitsOfShape K F := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  induction m using Nat.strong_induction_on with
  | h m ih =>
  intro I hI φ hm F hF
  by_cases h₀ : ∃ j, DeltaN.width φ j = 0
  · obtain ⟨j, hj⟩ := h₀
    obtain ⟨α, β, hαβ⟩ := DeltaN.exists_eq_comp_of_width φ
    have : IsEmpty (DeltaN.Cell fun j => ⦋DeltaN.width φ j⦌) :=
      ⟨fun c => absurd (lt_of_lt_of_eq (c j).2 hj) (Nat.not_lt_zero _)⟩
    exact preservesColimitsOfShape_of_isEmpty_cell hp hK hαβ hF
  by_cases h₂ : ∃ j, 2 ≤ DeltaN.width φ j
  · obtain ⟨k, hk⟩ := h₂
    let σ : Fin 1 ↪ Fin n := ⟨fun _ => k, fun i j _ => Subsingleton.elim i j⟩
    obtain rfl : I = ((DeltaN.axes.{u} σ).obj (DeltaN.corolla 1)).shape := by
      rw [DeltaN.axes_obj_corolla_eq]
      exact funext fun j => SimplexCategory.ext (hI j)
    obtain ⟨ψ, hψ, hlt⟩ := DeltaN.exists_axes_map_comp_eq σ φ hk
    obtain ⟨T, hT', hprod⟩ := exists_axis_tensor hp σ (hT σ)
    have ex := fun {I J : Fin n → SimplexCategory} (f : DeltaN.of.{u} I ⟶ DeltaN.of J) =>
      IsAssociatedFunctor.exists_of_isCoCartesianFibration hc (arrowEdge f)
    obtain ⟨P, hP⟩ := ex ψ
    have half : ∀ (c : Fin 2) G, IsAssociatedFunctor p (arrowEdge ((DeltaN.axes.{u} σ).map
        (DeltaN.cellHom (fun _ => ⦋2⦌) fun _ => c))) G → PreservesColimitsOfShape K (P ≫ G) :=
      fun c G hG => by
        obtain ⟨H, hH⟩ := ex ((DeltaN.axes.{u} σ).map
          (DeltaN.cellHom (fun _ => ⦋2⦌) fun _ => c) ≫ ψ)
        exact (GoodTypes.preservesColimitsOfShape_iff_of_areNaturallyEquivalent
          (areNaturallyEquivalent_arrowEdge_comp hc rfl hP hG hH)).2
            (ih _ (hm ▸ hlt c) hI _ rfl hH)
    obtain ⟨F₀, h₀⟩ := ex ((DeltaN.axes.{u} σ).map
      (DeltaN.cellHom (fun _ : Fin 1 => ⦋2⦌) fun _ => (0 : Fin 2)))
    obtain ⟨F₁, h₁⟩ := ex ((DeltaN.axes.{u} σ).map
      (DeltaN.cellHom (fun _ : Fin 1 => ⦋2⦌) fun _ => (1 : Fin 2)))
    obtain ⟨D, hD⟩ := ex ((DeltaN.axes.{u} σ).map DeltaN.merge)
    have e : AreNaturallyEquivalent F (P ≫ lift F₀ F₁ ≫ T) :=
      (areNaturallyEquivalent_arrowEdge_comp hc hψ hP hD hF).symm.trans
        ((hprod F₀ F₁ D h₀ h₁ hD).comp_left P)
    exact (GoodTypes.preservesColimitsOfShape_iff_of_areNaturallyEquivalent e).2
      (preservesColimitsOfShape_comp_lift_comp (half 0 F₀ h₀) (half 1 F₁ h₁) hT')
  · obtain rfl : I = fun _ => ⦋1⦌ := funext fun j => SimplexCategory.ext (hI j)
    have hw : ∀ j, ((φ j).toOrderHom 1 : ℕ) = (φ j).toOrderHom 0 + 1 := fun j => by
      have h1 : DeltaN.width φ j ≠ 0 := fun h => h₀ ⟨j, h⟩
      have h2 : ¬ 2 ≤ DeltaN.width φ j := fun h => h₂ ⟨j, h⟩
      have e : DeltaN.width φ j = ((φ j).toOrderHom 1 : ℕ) - (φ j).toOrderHom 0 := rfl
      omega
    obtain ⟨c, rfl⟩ : ∃ c : DeltaN.Cell J, φ = DeltaN.cellHom J c := by
      refine ⟨fun j => ⟨(φ j).toOrderHom 0, ?_⟩, funext fun j =>
        DeltaN.hom_ext_of_len_eq_one rfl (Fin.ext rfl) (Fin.ext (hw j))⟩
      exact Nat.lt_of_succ_le ((hw j).symm.le.trans (Nat.lt_succ_iff.1 ((φ j).toOrderHom 1).2))
    exact preservesColimitsOfShape_cell hp hA c hF

/-- All functors associated to edges of the base preserve the colimits of a sifted shape that the
tensor products preserve. -/
theorem preservesColimitsOfShape_of_isAssociatedFunctor_delta {s t : (NDelta.{u} n) _⦋0⦌}
    (f : Edge s t) {F : (fibre p s : SSet.{u}) ⟶ fibre p t} (hF : IsAssociatedFunctor p f F) :
    PreservesColimitsOfShape K F := by
  have hc := hp.isCoCartesianFibration
  have := hc.1
  obtain ⟨J, rfl⟩ : ∃ J, s = NDelta.pt J :=
    ⟨(nerveEquiv s).unop.shape, (nerveEquiv.symm_apply_apply s).symm⟩
  obtain ⟨I, rfl⟩ : ∃ I, t = NDelta.pt I :=
    ⟨(nerveEquiv t).unop.shape, (nerveEquiv.symm_apply_apply t).symm⟩
  obtain ⟨φ, rfl⟩ : ∃ φ : DeltaN.of.{u} I ⟶ DeltaN.of J, f = arrowEdge φ :=
    ⟨(nerve.homEquiv f).unop, (nerve.homEquiv.symm_apply_apply f).symm⟩
  obtain ⟨G, hG, hG'⟩ := hp.segal I
  refine preservesColimitsOfShape_of_isEquivalence_pi hG' fun c => ?_
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (arrowEdge (DeltaN.cellHom I c ≫ φ))
  exact (GoodTypes.preservesColimitsOfShape_iff_of_areNaturallyEquivalent
    (areNaturallyEquivalent_arrowEdge_comp hc rfl hF (hG c) hH)).2
      (preservesColimitsOfShape_of_corolla hp hK hA hT _ (fun _ => rfl) _ rfl hH)

end Transports

/-- All fibres have the colimits which the underlying infinity-category has. -/
theorem hasColimitsOfShape_fibre_delta (hp : IsDeltaMonoidal n p)
    (hA : HasColimitsOfShape K (deltaUnderlying n p : SSet.{u})) (s : (NDelta.{u} n) _⦋0⦌) :
    HasColimitsOfShape K (fibre p s : SSet.{u}) := fun d => by
  have := hp.isCoCartesianFibration.1
  obtain ⟨I, rfl⟩ : ∃ I, s = NDelta.pt I :=
    ⟨(nerveEquiv s).unop.shape, (nerveEquiv.symm_apply_apply s).symm⟩
  obtain ⟨G, -, hG⟩ := hp.segal I
  obtain ⟨h, x, hd, hh, -⟩ := exists_isColimitCocone_of_isEquivalence_pi hG hA d
  exact ⟨h, x, hd, hh⟩

/-- If all functors associated to edges preserve the colimits of a shape, so do the tensor
products of the axes. -/
theorem IsMonoidalProduct.preservesColimitsOfShape_of_transports {σ : Fin 1 ↪ Fin n}
    (hp : IsDeltaMonoidal n p) {W : SSet.{u}} {q : W ⟶ NDelta.{u} 1} (hq : IsDeltaRestriction σ p q)
    (h : ∀ {s t : (NDelta.{u} n) _⦋0⦌} (f : Edge s t) (F : (fibre p s : SSet.{u}) ⟶ fibre p t),
      IsAssociatedFunctor p f F → PreservesColimitsOfShape K F)
    {T : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      (deltaUnderlying 1 q : SSet.{u})} (hT : IsMonoidalProduct q T) :
    PreservesColimitsOfShape K T := by
  obtain ⟨hq', F₀, F₁, D, G, -, -, hD, hη, hε, hT⟩ := hT
  have := hq'.isCoCartesianFibration.1
  have := quasicategory_tensorObj (deltaUnderlying 1 q : SSet.{u}) (deltaUnderlying 1 q : SSet.{u})
  obtain ⟨t, sq⟩ := hq
  obtain ⟨D', hD'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hp.isCoCartesianFibration
    ((NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 3))).map (NDelta.axes.{u} σ))
  have eD := hD.areNaturallyEquivalent hq'.isCoCartesianFibration rfl (hD'.of_isPullback sq _)
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, lift F₀ F₁, hε.symm, hη.symm⟩
  refine (GoodTypes.preservesColimitsOfShape_iff_of_areNaturallyEquivalent
    ((eD.comp_left G).symm.trans hT)).1 fun c x hc => ?_
  have k := ((h _ D' hD' _ _ (((hG.isColimitCocone_comp_iff hc.1).2 hc).comp_iso
    (fibreIsoOfIsPullback sq _))).comp_iso (fibreIsoOfIsPullback sq _).symm)
  simp only [Category.assoc] at k
  exact k

/-- **Good infinity-categories by their transports**: an infinity-category with `n > 0` compatible
tensor products is good exactly when its fibres have small sifted colimits and the functors
associated to edges of the base preserve them. -/
theorem isGoodDeltaMonoidal_iff_transports (hn : n ≠ 0) {V : SSet.{u + 1}}
    {p : V ⟶ NDelta.{u + 1} n} :
    IsGoodDeltaMonoidal.{u} n p ↔ IsDeltaMonoidal n p ∧
      ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        (∀ s, HasColimitsOfShape K (fibre p s : SSet.{u + 1})) ∧
          ∀ {s t : (NDelta.{u + 1} n) _⦋0⦌} (f : Edge s t)
            (F : (fibre p s : SSet.{u + 1}) ⟶ fibre p t),
              IsAssociatedFunctor p f F → PreservesColimitsOfShape K F := by
  refine ⟨fun h => ⟨h.1, fun K hK hs => ?_⟩, fun ⟨hp, h⟩ => ⟨hp, fun σ W q hq => ?_,
    fun h0 => absurd h0 hn⟩⟩
  · let σ : Fin 1 ↪ Fin n :=
      ⟨fun _ => ⟨0, Nat.pos_of_ne_zero hn⟩, fun i j _ => Subsingleton.elim i j⟩
    have sq := IsPullback.of_hasPullback p (NDelta.axes.{u + 1} σ)
    have hA := (((h.2.1 σ _ _ ⟨_, sq⟩).2 K hK hs).1).of_iso (fibreIsoOfIsPullback sq _)
    rw [NDelta.axes_app_corolla_eq] at hA
    exact ⟨hasColimitsOfShape_fibre_delta h.1 hA, fun f F hF =>
      preservesColimitsOfShape_of_isAssociatedFunctor_delta h.1 hs hA
        (fun σ W q hq => ((h.2.1 σ W q hq).2 K hK hs).2) f hF⟩
  · refine ⟨isDeltaMonoidal_restriction hp hq, fun K hK hs => ⟨?_, fun T hT =>
      IsMonoidalProduct.preservesColimitsOfShape_of_transports hp hq (h K hK hs).2 hT⟩⟩
    obtain ⟨t, sq⟩ := hq
    exact ((h K hK hs).1 _).of_iso (fibreIsoOfIsPullback sq _).symm

end InfinityCat
