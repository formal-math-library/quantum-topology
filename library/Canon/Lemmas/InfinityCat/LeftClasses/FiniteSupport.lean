import Canon.Lemmas.InfinityCat.ColimitSkeleta.Skeleta
import Canon.Lemmas.InfinityCat.LeftClasses.Sequence
import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Morphisms into colimits have finite support

In a quasicategory with a zero object and small colimits, a morphism to the colimit of a small
diagram out of an object that meets coproducts finitely, and lifts along a map whenever
everything that kills the map kills it, comes from the colimit over a finite shape: the diagram
is the union of its skeleta, and of the cells of one dimension finitely many matter.

## Main results

* `InfinityCat.LeftClass.exists_finite_lift_of_excess`: diagrams of bounded dimension up to a
  finite subcomplex.
* `InfinityCat.LeftClass.exists_finite_lift`: the statement.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.LeftClass

open altSlice

variable {C : SSet.{u}} [Quasicategory C]
  [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory]
  {o : C _⦋0⦌} (ho : IsStronglyInitial o) (ho' : IsZero (hoObj o))

omit [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] in
/-- Lifts along restrictions compose. -/
theorem comp_cls_trans {A L₁ L : SSet.{u}} (k' : A ⟶ L₁) (k : L₁ ⟶ L) {p : L ⟶ C}
    {p₁ : L₁ ⟶ C} {pA : A ⟶ C} (h₁ : k ≫ p = p₁) (h' : k' ≫ p₁ = pA) (h : (k' ≫ k) ≫ p = pA)
    {c : (altSlice p) _⦋0⦌} {c₁ : (altSlice p₁) _⦋0⦌} (hc₁ : IsStronglyInitial c₁)
    {cA : (altSlice pA) _⦋0⦌} (hcA : IsStronglyInitial cA)
    {X : ((truncation 2).obj C).HomotopyCategory}
    (β : X ⟶ hoObj ((altSlice.forget pA).app _ cA)) :
    β ≫ cls hcA (app_map (restrictTo k' h') (restrictTo_forget k' h') c₁) ≫
        cls hc₁ (app_map (restrictTo k h₁) (restrictTo_forget k h₁) c) =
      β ≫ cls hcA (app_map (restrictTo (k' ≫ k) h) (restrictTo_forget _ h) c) := by
  have e : (restrictTo k' h').app _ ((restrictTo k h₁).app _ c) =
      (restrictTo (k' ≫ k) h).app _ c :=
    congrArg (fun φ : altSlice p ⟶ altSlice pA => φ.app _ c) (restrictTo_comp k k' h₁ h')
  refine congrArg (β ≫ ·) ?_
  rw [← cls_map (leftFibrations_forget pA) hc₁ hcA (restrictTo k' h') (restrictTo_forget k' h')
    (app_map (restrictTo k h₁) (restrictTo_forget k h₁) c)
    (app_map (restrictTo k' h') (restrictTo_forget k' h') c₁)
    ((app_map (restrictTo k' h') (restrictTo_forget k' h') _).trans
      (app_map (restrictTo k h₁) (restrictTo_forget k h₁) c))]
  exact cls_congr hcA e _ _

include ho ho' in
/-- A morphism to a colimit lifts along the identity of the shape, however it is written. -/
theorem exists_lift_id {L : SSet.{u}} {p pA : L ⟶ C} (h : 𝟙 L ≫ p = pA)
    {c : (altSlice p) _⦋0⦌} (hc : IsStronglyInitial c) {cA : (altSlice pA) _⦋0⦌}
    (hcA : IsStronglyInitial cA) {X : ((truncation 2).obj C).HomotopyCategory}
    (hX' : LiftsAlong X) (α : X ⟶ hoObj ((altSlice.forget p).app _ c)) :
    ∃ β : X ⟶ hoObj ((altSlice.forget pA).app _ cA),
      β ≫ cls hcA (app_map (restrictTo (𝟙 L) h) (restrictTo_forget _ h) c) = α := by
  refine exists_lift_of_cls (leftFibrations_forget p) hc hX' _ α fun z τ hτ hf => ?_
  obtain rfl : p = pA := (Category.id_comp p).symm.trans h
  obtain ⟨t₀, ht₀, -⟩ := exists_cls_eq (leftFibrations_forget p) hc (z := o) 0
  obtain ⟨σ, hσ, -⟩ := exists_section (leftFibrations_forget p) ho ht₀
  have hr : (restrictTo (𝟙 L) h).app _ τ = τ :=
    congrArg (fun φ : altSlice p ⟶ altSlice p => φ.app _ τ) (restrictTo_eq_id rfl h)
  have hτ₁ := (app_map (restrictTo (𝟙 L) h) (restrictTo_forget _ h) τ).trans hτ
  have hσz : (altSlice.forget p).app _ (σ.app _ z) = z :=
    congrArg (fun φ : C ⟶ C => φ.app _ z) hσ
  obtain ⟨d, hd⟩ := exists_edge_of_cls_eq (leftFibrations_forget p) hcA hτ hσz
    ((cls_congr hcA hr hτ₁ hτ).symm.trans
      (((cls_map (leftFibrations_forget p) hc hcA _ (restrictTo_forget _ h) hτ
        (app_map _ (restrictTo_forget _ h) c) hτ₁).trans hf).trans
          (cls_section (leftFibrations_forget p) hcA σ hσ ho ho' z hσz).symm))
  rw [cls_eq_of_edge (leftFibrations_forget p) hc hτ hσz d hd,
    cls_section (leftFibrations_forget p) hc σ hσ ho ho' z hσz, comp_zero]

variable (hcoprod : ∀ (J : Type u) [Small.{w} J],
    Limits.HasColimitsOfShape (Discrete J) ((truncation 2).obj C).HomotopyCategory)
  (hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C,
    ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c)
  (hcolim : ∀ (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)] (p : K ⟶ C),
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c)
  {X : ((truncation 2).obj C).HomotopyCategory} (hX : MeetsFinitely.{w} X) (hX' : LiftsAlong X)

include ho ho' hcoprod hpush hcolim hX hX' in
/-- A diagram whose shape has dimension `< n` outside a finite subcomplex: a morphism to its
colimit comes from the colimit over a finite shape. -/
theorem exists_finite_lift_of_excess (n : ℕ) : ∀ (L : SSet.{u}) [∀ m, Small.{w} (L.obj m)]
    (E : L.Subcomplex) [SSet.Finite (E : SSet.{u})], L.skeleton n ⊔ E = ⊤ →
    ∀ (p : L ⟶ C) {c : (altSlice p) _⦋0⦌} (_ : IsStronglyInitial c)
      (α : X ⟶ hoObj ((altSlice.forget p).app _ c)),
    ∃ (A : SSet.{u}) (_ : A.Finite) (k : A ⟶ L) (_ : Mono k),
      ∀ (pA : A ⟶ C) (h : k ≫ p = pA) (cA : (altSlice pA) _⦋0⦌) (hcA : IsStronglyInitial cA),
        ∃ β : X ⟶ hoObj ((altSlice.forget pA).app _ cA),
          β ≫ cls hcA (app_map (restrictTo k h) (restrictTo_forget k h) c) = α := by
  induction n with
  | zero =>
    intro L _ E _ hE p c hc α
    rw [skeleton_zero, bot_sup_eq] at hE
    subst hE
    exact ⟨L, (finite_subcomplex_top_iff L).1 inferInstance, 𝟙 L, inferInstance,
      fun pA h cA hcA => exists_lift_id ho ho' h hc hcA hX' α⟩
  | succ n ih =>
    intro L _ E _ hE p c hc α
    let i : ((L.skeleton n ⊔ E : L.Subcomplex) : SSet.{u}) ⟶ L := Subcomplex.ι _
    have hS : skeletonOfMono i n = L.skeleton n ⊔ E := by
      exact (congrArg (· ⊔ L.skeleton n) (Subfunctor.range_ι _)).trans (sup_eq_left.2 le_sup_left)
    have htop : skeletonOfMono i (n + 1) = ⊤ := by
      refine top_le_iff.1 (hE.ge.trans (sup_le le_sup_right ?_))
      exact le_sup_left.trans' ((le_sup_right : E ≤ L.skeleton n ⊔ E).trans
        (Subfunctor.range_ι _).ge)
    let top := (skeletonOfMono i (n + 1)).ι
    have : IsIso top := by
      rw [NatTrans.isIso_iff_isIso_app]
      intro m
      rw [isIso_iff_bijective]
      refine ⟨Subtype.val_injective, fun x => ⟨⟨x, ?_⟩, rfl⟩⟩
      rw [htop]
      trivial
    have sq : IsPushout (relativeCellComplexOfMono.t i n) (relativeCellComplexOfMono.l i n)
        (skeletonOfMono i n).ι (relativeCellComplexOfMono.b i n ≫ top) :=
      (relativeCellComplexOfMono.isPushout i n).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (asIso top) (by simp) (by simp) (by simp; rfl) (by simp)
    let J := relativeCellComplexOfMono.Cell i n
    have : Small.{w} J := small_of_injective (f := fun c : J => c.simplex)
      fun c c' h => relativeCellComplexOfMono.Cell.ext h
    have := hcoprod J
    obtain ⟨a, ha⟩ := hcolim _ ((skeletonOfMono i n).ι ≫ p)
    obtain ⟨s, hs⟩ := exists_finset_lift_of_pieces ho ho' hpush
      (fun _ : J => (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) (fun _ q => hcolim _ q)
      (fun _ q => hcolim _ q) sq p hc ha hX hX' α
    -- the part with the chosen cells
    let R : L.Subcomplex := ⨆ j : Option s,
      Option.elim j E fun j => Subcomplex.range j.1.map
    have : SSet.Finite (R : SSet.{u}) := (finite_iSup_iff _).2 fun j => by
      cases j <;> dsimp [Option.elim] <;> infer_instance
    let L₁ : L.Subcomplex := skeletonOfMono i n ⊔ R
    obtain ⟨c₁, hc₁⟩ := hcolim _ (L₁.ι ≫ p)
    obtain ⟨β₁, hβ₁⟩ := hs _ (Subcomplex.homOfLE le_sup_left) L₁.ι inferInstance
      (Subcomplex.homOfLE_ι _) (fun j hj => ⟨Subcomplex.lift j.map
        ((le_iSup (fun j : Option s => Option.elim j E fun j => Subcomplex.range j.1.map)
          (some ⟨j, hj⟩)).trans le_sup_right),
        (Subcomplex.lift_ι _ _).trans (relativeCellComplexOfMono.Cell.ι_b_ι j).symm⟩) c₁ hc₁
    let E₁ : (L₁ : SSet.{u}).Subcomplex := R.preimage L₁.ι
    let g : (E₁ : SSet.{u}) ⟶ R := Subcomplex.lift (E₁.ι ≫ L₁.ι)
      ((Subcomplex.range_comp _ _).le.trans
        ((Subcomplex.image_le_iff _ _ _).2 (Subfunctor.range_ι _).le))
    have : Mono g := mono_of_mono_fac (Subcomplex.lift_ι (E₁.ι ≫ L₁.ι) _)
    have : SSet.Finite (E₁ : SSet.{u}) := finite_of_mono g
    have hE₁ : (L₁ : SSet.{u}).skeleton n ⊔ E₁ = ⊤ := by
      rw [← top_le_iff, Subcomplex.le_iff_contains_nonDegenerate]
      intro d x _
      have hx : x.1.1 ∈ (L.skeleton n).obj _ ∨ x.1.1 ∈ R.obj _ := by
        rcases x.1.2 with h | h
        · rw [hS] at h
          rcases h with h | h
          · exact .inl h
          · exact .inr (le_iSup (fun j : Option s => Option.elim j E fun j =>
              Subcomplex.range j.1.map) none _ h)
        · exact .inr h
      rcases hx with h | h
      · exact Or.inl (mem_skeleton _ _ ((L.mem_skeleton_obj_iff_of_nonDegenerate
          ⟨x.1.1, (L₁.mem_nonDegenerate_iff x.1).1 x.2⟩ n).1 h))
      · exact Or.inr h
    obtain ⟨A, hA, k', hk', hlift⟩ := ih _ E₁ hE₁ (L₁.ι ≫ p) hc₁ β₁
    refine ⟨A, hA, k' ≫ L₁.ι, inferInstance, fun pA h cA hcA => ?_⟩
    obtain ⟨β, hβ⟩ := hlift pA ((Category.assoc _ _ _).symm.trans h) cA hcA
    refine ⟨β, ?_⟩
    rw [← comp_cls_trans k' L₁.ι rfl ((Category.assoc _ _ _).symm.trans h) h hc₁ hcA β,
      ← Category.assoc, hβ, hβ₁]

include ho ho' hcoprod hpush hcolim hX hX' in
/-- **Finite support.**  A morphism to the colimit of a small diagram comes from the colimit over
a finite shape. -/
theorem exists_finite_lift [Small.{w} (ULift.{u} ℕ)] (L : SSet.{u}) [∀ m, Small.{w} (L.obj m)]
    (p : L ⟶ C) {c : (altSlice p) _⦋0⦌} (hc : IsStronglyInitial c)
    (α : X ⟶ hoObj ((altSlice.forget p).app _ c)) :
    ∃ (A : SSet.{u}) (_ : A.Finite) (k : A ⟶ L) (_ : Mono k),
      ∀ (pA : A ⟶ C) (h : k ≫ p = pA) (cA : (altSlice pA) _⦋0⦌) (hcA : IsStronglyInitial cA),
        ∃ β : X ⟶ hoObj ((altSlice.forget pA).app _ cA),
          β ≫ cls hcA (app_map (restrictTo k h) (restrictTo_forget k h) c) = α := by
  let Y := relativeCellComplex L
  let cF : Cocone Y.F := ⟨L, Y.incl⟩
  have := hcoprod (ULift.{u} ℕ)
  have : ∀ n m, Small.{w} ((Y.F.obj n).obj m) := fun n m =>
    inferInstanceAs (Small.{w}
      ((skeletonOfMono (Subcomplex.ι (⊥ : L.Subcomplex)) n : SSet.{u}).obj m))
  have : ∀ n, Mono (cF.ι.app n) := fun n =>
    inferInstanceAs (Mono (skeletonOfMono (Subcomplex.ι (⊥ : L.Subcomplex)) n).ι)
  obtain ⟨n, hn⟩ := exists_lift_of_sequence ho ho' hpush hcolim (cF := cF) Y.isColimit p hc hX hX' α
  obtain ⟨cn, hcn⟩ := hcolim _ (cF.ι.app n ≫ p)
  obtain ⟨β₁, hβ₁⟩ := hn cn hcn
  have := hasDimensionLT_skeletonOfMono_bot L n
  have hE : (skeletonOfMono (Subcomplex.ι (⊥ : L.Subcomplex)) n : SSet.{u}).skeleton n ⊔ ⊥ = ⊤ := by
    rw [sup_bot_eq, ← top_le_iff, Subcomplex.le_iff_contains_nonDegenerate]
    intro d x _
    exact mem_skeleton _ _ (dim_lt_of_nonDegenerate _ x n)
  have : SSet.Finite ((⊥ : (skeletonOfMono (Subcomplex.ι (⊥ : L.Subcomplex)) n :
      SSet.{u}).Subcomplex) : SSet.{u}) :=
    { finite :=
        have : IsEmpty ((⊥ : (skeletonOfMono (Subcomplex.ι (⊥ : L.Subcomplex)) n :
          SSet.{u}).Subcomplex) : SSet.{u}).N := ⟨fun x => x.simplex.2⟩
        inferInstance }
  obtain ⟨A, hA, k', hk', hlift⟩ := exists_finite_lift_of_excess ho ho' hcoprod hpush hcolim hX hX'
    n _ ⊥ hE _ hcn β₁
  have hn' : Mono (cF.ι.app n) :=
    inferInstanceAs (Mono (skeletonOfMono (Subcomplex.ι (⊥ : L.Subcomplex)) n).ι)
  refine ⟨A, hA, k' ≫ cF.ι.app n, @mono_comp _ _ _ _ _ k' hk' _ hn', fun pA h cA hcA => ?_⟩
  obtain ⟨β, hβ⟩ := hlift pA ((Category.assoc _ _ _).symm.trans h) cA hcA
  refine ⟨β, ?_⟩
  exact (comp_cls_trans k' (cF.ι.app n) rfl ((Category.assoc _ _ _).symm.trans h) h hcn hcA β
    (c := c)).symm.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hβ).trans hβ₁))

end InfinityCat.LeftClass
