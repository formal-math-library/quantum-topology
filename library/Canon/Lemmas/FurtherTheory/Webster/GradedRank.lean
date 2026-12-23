import Canon.Lemmas.Bicategory.GradedDecategorification
import Canon.Lemmas.Bicategory.Indecomposable
import Canon.Lemmas.FurtherTheory.Webster.IdempotentExchange

/-!
# Graded ranks on split Grothendieck groups

Let the 2-morphisms between the 1-morphisms from `a` to `b` of a graded bicategory act on a
finite-dimensional space with a family of subspaces, such that degrees add up. The ranks of an
idempotent on these subspaces give a linear map from the split Grothendieck group of shifted
1-morphisms to the Laurent polynomials.

## Main definitions

* `FurtherTheory.Webster.GradedAction`: the action of the 2-morphisms.
* `FurtherTheory.Webster.GradedAction.value`: the generating function of the ranks, on classes.

## Main results

* `FurtherTheory.Webster.GradedAction.value_smul`: it is linear.
* `FurtherTheory.Webster.GradedAction.value_classOfShiftedIdem`: the class of an idempotent.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Idempotents CategoryTheory.Limits
  KTheory LaurentPolynomial
open scoped LaurentPolynomial

noncomputable section

namespace FurtherTheory.Webster

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]

/-- An action of the 2-morphisms between 1-morphisms from `a` to `b` on a space with subspaces
in all degrees. -/
structure GradedAction (a b : B) (k W : Type*) [Field k] [AddCommGroup W] [Module k W] where
  /-- The operator of a 2-morphism. -/
  op {f g : a ⟶ b} : (f ⟶ g) →+ Module.End k W
  /-- Composites act by the product. -/
  op_comp {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) : op (η ≫ θ) = op θ ∘ₗ op η
  /-- The subspaces. -/
  piece : ℤ → Submodule k W
  /-- Degrees add up. -/
  op_mem {f g : a ⟶ b} {d n m : ℤ} {η : f ⟶ g} (h : η ∈ Grading.deg f g d) {x : W}
    (hx : x ∈ piece n) (hm : n + d = m) : op η x ∈ piece m
  /-- Almost all subspaces are zero. -/
  finite : {n | piece n ≠ ⊥}.Finite

namespace GradedAction

variable {a b : B} {k W : Type*} [Field k] [AddCommGroup W] [Module k W] [Module.Finite k W]
  (φ : GradedAction a b k W)

/-- The operator of a matrix of 2-morphisms. -/
def matrix {ι κ : Type} [Fintype ι] {F : ι → (a ⟶ b)} {G : κ → (a ⟶ b)}
    (η : ∀ p q, F p ⟶ G q) : (ι → W) →ₗ[k] κ → W :=
  LinearMap.pi fun q => ∑ p, φ.op (η p q) ∘ₗ LinearMap.proj p

omit [Module.Finite k W] in
/-- The entries of the operator of a matrix. -/
theorem matrix_apply {ι κ : Type} [Fintype ι] {F : ι → (a ⟶ b)} {G : κ → (a ⟶ b)}
    (η : ∀ p q, F p ⟶ G q) (x : ι → W) (q : κ) : φ.matrix η x q = ∑ p, φ.op (η p q) (x p) := by
  simp [matrix]

omit [Module.Finite k W] in
/-- The operator of a product of matrices. -/
theorem matrix_comp {ι κ μ : Type} [Fintype ι] [Fintype κ] {F : ι → (a ⟶ b)} {G : κ → (a ⟶ b)}
    {H : μ → (a ⟶ b)} (η : ∀ p q, F p ⟶ G q) (θ : ∀ q r, G q ⟶ H r) :
    φ.matrix θ ∘ₗ φ.matrix η = φ.matrix fun p r => ∑ q, η p q ≫ θ q r := by
  refine LinearMap.ext fun x => funext fun r => ?_
  simp only [LinearMap.comp_apply, matrix_apply, map_sum, op_comp, LinearMap.sum_apply]
  exact Finset.sum_comm

/-- The vectors of a formal sum in one degree. -/
def vectors {ι : Type} (t : ι → ℤ) (n : ℤ) : Submodule k (ι → W) :=
  Submodule.pi Set.univ fun p => φ.piece (n - t p)

omit [Module.Finite k W] in
/-- The operator of a homogeneous matrix shifts the degrees. -/
theorem matrix_mem {ι κ : Type} [Fintype ι] {F : ι → (a ⟶ b)} {G : κ → (a ⟶ b)} {t : ι → ℤ}
    {t' : κ → ℤ} {n n' : ℤ} {η : ∀ p q, F p ⟶ G q} {d : ι → κ → ℤ}
    (h : ∀ p q, η p q ∈ Grading.deg (F p) (G q) (d p q)) (hd : ∀ p q, n - t p + d p q = n' - t' q)
    {x : ι → W} (hx : x ∈ φ.vectors t n) : φ.matrix η x ∈ φ.vectors t' n' := by
  intro q _
  rw [matrix_apply]
  exact sum_mem fun p _ => φ.op_mem (h p q) (hx p trivial) (hd p q)

/-- Formal sums of shifted 1-morphisms from `a` to `b`, with idempotents. -/
abbrev Completed (a b : B) :=
  Karoubi (Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b))

section Rank

variable {M N L : Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)}

/-- The operator of a matrix that preserves degrees. -/
def act (η : M ⟶ N) : (M.ι → W) →ₗ[k] N.ι → W :=
  φ.matrix fun p q => (η p q).1

omit [Module.Finite k W] in
/-- The operator of a composite. -/
theorem act_comp (η : M ⟶ N) (θ : N ⟶ L) : φ.act (η ≫ θ) = φ.act θ ∘ₗ φ.act η := by
  refine Eq.trans ?_ (φ.matrix_comp _ _).symm
  refine congrArg φ.matrix (funext fun p => funext fun r => ?_)
  exact (congrArg Subtype.val (Mat_.comp_apply η θ p r)).trans (map_sum (AddSubgroup.subtype _) _ _)

omit [Module.Finite k W] in
/-- The operator of a sum. -/
theorem act_add (η θ : M ⟶ N) : φ.act (η + θ) = φ.act η + φ.act θ := by
  refine LinearMap.ext fun x => funext fun q => ?_
  rw [LinearMap.add_apply, Pi.add_apply]
  simp only [act, matrix_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  show φ.op ((η p q).1 + (θ p q).1) _ = _
  rw [map_add, LinearMap.add_apply]

omit [Module.Finite k W] in
/-- The operator of zero. -/
theorem act_zero : φ.act (0 : M ⟶ N) = 0 := by
  have h := φ.act_add (0 : M ⟶ N) 0
  rw [add_zero] at h
  exact left_eq_add.1 h

omit [Module.Finite k W] in
/-- The operator of a matrix that preserves degrees preserves them. -/
theorem act_mem (η : M ⟶ N) {n : ℤ} {x : M.ι → W} (hx : x ∈ φ.vectors (fun p => (M.X p).2) n) :
    φ.act η x ∈ φ.vectors (fun p => (N.X p).2) n :=
  φ.matrix_mem (fun p q => (η p q).2) (fun p q => by ring) hx

end Rank

/-- The rank of a completed formal sum in one degree. -/
def rank (P : Completed a b) (n : ℤ) : ℕ :=
  Module.finrank k ((φ.vectors (fun p => (P.X.X p).2) n).map (φ.act P.p))

/-- Factors of an idempotent in both orders have the same rank. -/
theorem finrank_map_act_eq {M N : Mat_ ((Shifted.mk a : Shifted B) ⟶ Shifted.mk b)} {α : M ⟶ N}
    {β : N ⟶ M} (h : α ≫ β ≫ α = α) (n : ℤ) :
    Module.finrank k ((φ.vectors (fun p => (M.X p).2) n).map (φ.act (α ≫ β))) =
      Module.finrank k ((φ.vectors (fun p => (N.X p).2) n).map (φ.act (β ≫ α))) := by
  have h1 : (β ≫ α) ≫ β ≫ α = β ≫ α := by rw [Category.assoc, h]
  have h2 : (α ≫ β) ≫ α ≫ β = α ≫ β := by
    rw [← Category.assoc, Category.assoc α β α, h]
  refine le_antisymm ?_ ?_
  · have := congrArg φ.act h2
    rw [φ.act_comp, φ.act_comp α β] at this
    rw [φ.act_comp α β, φ.act_comp β α]
    exact finrank_map_comp_le this fun x hx => φ.act_mem α hx
  · have := congrArg φ.act h1
    rw [φ.act_comp, φ.act_comp β α] at this
    rw [φ.act_comp α β, φ.act_comp β α]
    exact finrank_map_comp_le this fun x hx => φ.act_mem β hx

/-- Ranks are additive. -/
theorem rank_of_iso_biprod {P Q Q' : Completed a b} (e : P ≅ Q ⊞ Q') (n : ℤ) :
    φ.rank P n = φ.rank Q n + φ.rank Q' n := by
  set α := e.hom ≫ biprod.fst
  set α' := e.hom ≫ biprod.snd
  set β := biprod.inl ≫ e.inv
  set β' := biprod.inr ≫ e.inv
  have h1 : α ≫ β + α' ≫ β' = 𝟙 P := by
    simp only [α, α', β, β', Category.assoc, ← Preadditive.comp_add]
    simp only [← Category.assoc, ← Preadditive.add_comp]
    simp [biprod.total]
  have h2 : β ≫ α = 𝟙 Q := by simp [α, β]
  have h3 : β' ≫ α' = 𝟙 Q' := by simp [α', β']
  have h4 : β ≫ α' = 0 := by simp [α', β]
  have h5 : β' ≫ α = 0 := by simp [α, β']
  have e1 : α.f ≫ β.f + α'.f ≫ β'.f = P.p := congrArg Karoubi.Hom.f h1
  have e2 : β.f ≫ α.f = Q.p := congrArg Karoubi.Hom.f h2
  have e3 : β'.f ≫ α'.f = Q'.p := congrArg Karoubi.Hom.f h3
  have e4 : β.f ≫ α'.f = 0 := congrArg Karoubi.Hom.f h4
  have e5 : β'.f ≫ α.f = 0 := congrArg Karoubi.Hom.f h5
  have e6 : α.f ≫ β.f ≫ α.f = α.f :=
    congrArg Karoubi.Hom.f (show α ≫ β ≫ α = α by rw [h2, Category.comp_id])
  have e7 : α'.f ≫ β'.f ≫ α'.f = α'.f :=
    congrArg Karoubi.Hom.f (show α' ≫ β' ≫ α' = α' by rw [h3, Category.comp_id])
  rw [rank, rank, rank, ← e2, ← e3, ← φ.finrank_map_act_eq e6, ← φ.finrank_map_act_eq e7, ← e1,
    act_add]
  refine finrank_map_add ?_ ?_ ?_ ?_ (fun x hx => φ.act_mem _ hx) fun x hx => φ.act_mem _ hx
  all_goals rw [← φ.act_comp]
  · rw [← Category.assoc, Category.assoc α.f, e6]
  · rw [← Category.assoc, Category.assoc α'.f, e7]
  · rw [Category.assoc, ← Category.assoc β'.f, e5, zero_comp, comp_zero, act_zero]
  · rw [Category.assoc, ← Category.assoc β.f, e4, zero_comp, comp_zero, act_zero]

/-- A shift of the identity in front shifts the degree of the rank. -/
theorem rank_karIdShift (P : Completed a b) (s n : ℤ) :
    φ.rank (karComp (Shifted.karIdShift (Shifted.mk a) s) P) n = φ.rank P (n - s) := by
  have hp : ∀ p r, ∑ q, (P.p p q).1 ≫ (P.p q r).1 = (P.p p r).1 := fun p r => by
    conv_rhs => rw [← P.idem]
    exact ((congrArg Subtype.val (Mat_.comp_apply P.p P.p p r)).trans
      (map_sum (AddSubgroup.subtype _) _ _)).symm
  let α : ∀ (p : PUnit × P.X.ι) (q : P.X.ι), 𝟙 a ≫ (P.X.X p.2).1 ⟶ (P.X.X q).1 :=
    fun p q => (λ_ _).hom ≫ (P.p p.2 q).1
  let β : ∀ (p : P.X.ι) (q : PUnit × P.X.ι), (P.X.X p).1 ⟶ 𝟙 a ≫ (P.X.X q.2).1 :=
    fun p q => (P.p p q.2).1 ≫ (λ_ _).inv
  have h1 : φ.matrix α ∘ₗ φ.matrix β = φ.act P.p := by
    refine (φ.matrix_comp _ _).trans (congrArg φ.matrix (funext fun p => funext fun r => ?_))
    rw [Fintype.sum_prod_type, Fintype.sum_unique, ← hp]
    exact Finset.sum_congr rfl fun q _ => by simp [α, β]
  have h2 : φ.matrix β ∘ₗ φ.matrix α =
      φ.act (karComp (Shifted.karIdShift (Shifted.mk a) s) P).p := by
    refine (φ.matrix_comp _ _).trans (congrArg φ.matrix (funext fun p => funext fun r => ?_))
    show _ = (𝟙 (𝟙 a) ▷ (P.X.X p.2).1) ≫ 𝟙 a ◁ (P.p p.2 r.2).1
    rw [id_whiskerRight, Category.id_comp, id_whiskerLeft, ← hp, Preadditive.sum_comp,
      Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun q _ => by simp [α, β]
  have hα' : ∀ p q, α p q ∈ Grading.deg (𝟙 a ≫ (P.X.X p.2).1) (P.X.X q).1
      (0 + ((P.X.X p.2).2 - (P.X.X q).2)) := fun p q =>
    Grading.comp_mem (Grading.leftUnitor_hom_mem _) (P.p p.2 q).2
  have hβ' : ∀ p q, β p q ∈ Grading.deg (P.X.X p).1 (𝟙 a ≫ (P.X.X q.2).1)
      ((P.X.X p).2 - (P.X.X q.2).2 + 0) := fun p q =>
    Grading.comp_mem (P.p p q.2).2 (Grading.leftUnitor_inv_mem _)
  have hα : ∀ x ∈ φ.vectors (fun p : PUnit × P.X.ι => s + (P.X.X p.2).2) n,
      φ.matrix α x ∈ φ.vectors (fun p => (P.X.X p).2) (n - s) := fun x hx =>
    φ.matrix_mem hα' (fun p q => by ring) hx
  have hβ : ∀ x ∈ φ.vectors (fun p => (P.X.X p).2) (n - s),
      φ.matrix β x ∈ φ.vectors (fun p : PUnit × P.X.ι => s + (P.X.X p.2).2) n := fun x hx =>
    φ.matrix_mem hβ' (fun p q => by ring) hx
  have h3 : φ.act P.p ∘ₗ φ.act P.p = φ.act P.p := by rw [← φ.act_comp, P.idem]
  have h4 := congrArg φ.act (karComp (Shifted.karIdShift (Shifted.mk a) s) P).idem
  rw [φ.act_comp] at h4
  rw [rank, rank, ← h1]
  rw [← h1] at h3
  rw [← h2] at h4 ⊢
  exact le_antisymm (finrank_map_comp_le h4 hα) (finrank_map_comp_le h3 hβ)

omit [Module.Finite k W] in
/-- Almost all ranks are zero. -/
theorem finite_support_rank (P : Completed a b) : (Function.support (φ.rank P)).Finite := by
  refine Set.Finite.subset (Set.finite_iUnion fun p : P.X.ι =>
    φ.finite.preimage (Set.injOn_of_injective (f := fun n : ℤ => n - (P.X.X p).2)
      fun _ _ h => sub_left_injective h)) fun n hn => ?_
  by_contra h
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_not] at h
  refine hn ?_
  have h1 : φ.vectors (fun p => (P.X.X p).2) n = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx =>
    funext fun p => by
      have h2 : x p ∈ φ.piece (n - (P.X.X p).2) := hx p trivial
      rwa [h p, Submodule.mem_bot] at h2
  rw [rank, h1, Submodule.map_bot, finrank_bot]

/-- The generating function of the ranks. -/
def series (P : Completed a b) : ℤ[T;T⁻¹] :=
  ∑ᶠ n : ℤ, (φ.rank P n : ℤ[T;T⁻¹]) * T n

omit [Module.Finite k W] in
/-- Almost all terms of the generating function are zero. -/
theorem finite_support (P : Completed a b) :
    (Function.support fun n : ℤ => (φ.rank P n : ℤ[T;T⁻¹]) * T n).Finite :=
  (φ.finite_support_rank P).subset fun n hn h0 => hn (by simp [h0])

/-- The generating function of the ranks, on classes. -/
def value : SplitK0 (Completed a b) →+ ℤ[T;T⁻¹] :=
  SplitK0.lift φ.series fun P Q Q' ⟨e⟩ => by
    rw [series, series, series, ← finsum_add_distrib (φ.finite_support Q) (φ.finite_support Q')]
    exact finsum_congr fun n => by rw [φ.rank_of_iso_biprod e n, Nat.cast_add, add_mul]

/-- The value of the class of an object. -/
theorem value_of (P : Completed a b) : φ.value (SplitK0.of P) = φ.series P :=
  SplitK0.lift_of _ _ P

/-- The shift acts on values by the variable. -/
theorem value_T_smul (s : ℤ)
    (x : (SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk b)) :
    φ.value ((T s : ℤ[T;T⁻¹]) • x) = T s * φ.value x := by
  change φ.value ((SplitGrothendieck.laurentToCenter B (T s)).app _ ≫ x) = _
  rw [SplitGrothendieck.laurentToCenter_T]
  induction x using SplitK0.induction_on with
  | h0 => simp [Limits.comp_zero]
  | hneg x hx =>
    change φ.value (splitK0Comp _ _ _ _ x) = _ at hx
    show φ.value (splitK0Comp _ _ _ _ (-x)) = _
    rw [map_neg, map_neg, hx, map_neg, mul_neg]
  | hadd x y hx hy =>
    change φ.value (splitK0Comp _ _ _ _ x) = _ at hx
    change φ.value (splitK0Comp _ _ _ _ y) = _ at hy
    show φ.value (splitK0Comp _ _ _ _ (x + y)) = _
    rw [map_add, map_add, hx, hy, map_add, mul_add]
  | hof P =>
    refine ((congrArg φ.value (splitK0Comp_of_of _ P)).trans (φ.value_of _)).trans ?_
    rw [φ.value_of, series, series, mul_finsum' _ _ (φ.finite_support P),
      ← finsum_comp_equiv (Equiv.addRight s)]
    refine finsum_congr fun n => ?_
    have h := φ.rank_karIdShift P s (n + s)
    rw [add_sub_cancel_right] at h
    rw [Equiv.coe_addRight, T_add, ← h]
    exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)

/-- Values are linear. -/
theorem value_smul (r : ℤ[T;T⁻¹])
    (x : (SplitGrothendieck.mk (Shifted.mk a) : SplitGrothendieck (Shifted B)) ⟶
      SplitGrothendieck.mk (Shifted.mk b)) : φ.value (r • x) = r * φ.value x := by
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, add_mul, ← hp, ← hq]; exact map_add φ.value _ _
  | C_mul_T n a =>
    rw [eq_intCast C a, mul_smul, mul_assoc, ← value_T_smul, Int.cast_smul_eq_zsmul,
      ← zsmul_eq_mul]
    exact map_zsmul φ.value _ _

/-- The value of a 1-morphism with an idempotent. -/
theorem value_classOfShiftedIdem (f : a ⟶ b) (e : f ⟶ f) (he : e ≫ e = e)
    (hdeg : e ∈ Grading.deg f f 0) :
    φ.value (SplitGrothendieck.classOfShiftedIdem f 0 e he hdeg) =
      ∑ᶠ n : ℤ, (Module.finrank k ((φ.piece n).map (φ.op e)) : ℤ[T;T⁻¹]) * T n := by
  refine (φ.value_of _).trans (finsum_congr fun n => ?_)
  have h : ((φ.vectors (fun _ : PUnit => 0) n).map (φ.matrix fun _ _ : PUnit => e)).map
      (LinearEquiv.funUnique PUnit k W : (PUnit → W) →ₗ[k] W) = (φ.piece n).map (φ.op e) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx' : x default ∈ φ.piece (n - 0) := hx default trivial
      rw [sub_zero] at hx'
      exact ⟨x default, hx', by simp [matrix_apply]⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ φ.piece (n - 0) := by rwa [sub_zero]
      exact ⟨_, ⟨fun _ => x, fun _ _ => hx', rfl⟩, by simp [matrix_apply]⟩
  rw [← h, LinearEquiv.finrank_map_eq]
  rfl

end GradedAction

end FurtherTheory.Webster
