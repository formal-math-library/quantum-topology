import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KnorrerCorrections

/-!
# The projection of the extension from the upper space

The extension of a factorization from the upper space to `𝒳_2` is the product with a Koszul complex.
Restricted to the upper space it projects to the factorization, by the part without generators.
Every map from a restriction to the factorization comes from exactly one map to the extension, up to
homotopy.

## Main definitions

* `FurtherNotions.KnorrerPush.IsUniversalProjection`: a linear map is such a projection.
* `FurtherNotions.KnorrerPush.upperPart`: the projection of `𝒳_2` to the upper space.

## Main results

* `FurtherNotions.KnorrerPush.exists_universalProjection`: the extension with its projection.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory FurtherTheory.EquivariantSplitting
open FurtherTheory.UpperPart (part)
open LinearAlgebraicGroup (regularFunctions)
open EquivariantFactorization (IsConstantMap)
open FurtherNotions.OblomkovRozansky
open scoped TensorProduct

namespace FurtherNotions.KnorrerPush

/-- Universal maps to the values of two functors in succession compose. -/
theorem bijective_map_comp {C D E : Type*} [Category* C] [Category* D] [Category* E] {L : C ⥤ D}
    {L' : D ⥤ E} {L'' : C ⥤ E} (e : L ⋙ L' ≅ L'') {P : C} {Q : D} {Y : E} {c : L.obj P ⟶ Q}
    {d : L'.obj Q ⟶ Y} {c' : L''.obj P ⟶ Y} (h : e.hom.app P ≫ c' = L'.map c ≫ d)
    (hc : ∀ X, Function.Bijective fun f : X ⟶ P => L.map f ≫ c)
    (hd : ∀ X, Function.Bijective fun f : X ⟶ Q => L'.map f ≫ d) (X : C) :
    Function.Bijective fun f : X ⟶ P => L''.map f ≫ c' := by
  have key (f : X ⟶ P) : L''.map f ≫ c' = e.inv.app X ≫ L'.map (L.map f ≫ c) ≫ d := by
    rw [Functor.map_comp, Category.assoc, ← h, ← Functor.comp_map, e.hom.naturality_assoc,
      Iso.inv_hom_id_app_assoc]
  simp only [key]
  exact (Iso.homFromEquiv (e.symm.app X)).symm.bijective.comp ((hd _).comp (hc X))

section

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S U : BorelSpace G R₀ n ℓ}

/-- A linear map of the values is a map from the restriction of `P` along `i` to `M`, and every map
from a restriction to `M` comes from exactly one map to `P`, up to homotopy. -/
def IsUniversalProjection (i : Morphism Z S) {F : S.Point → ℂ} (P : MixedFactorization S F)
    (M : MixedFactorization Z fun z => F (i.toFun z)) (q : P.carrier →ₗ[ℂ] M.carrier) :
    Prop :=
  ∃ h : IsConstantMap (i.pullbackObj P) M q, ∀ N : LargeHomotopyCategory (split := false) S F,
    Function.Bijective fun f : N ⟶ (CategoryTheory.Quotient.functor _).obj P =>
      i.pullbackHomotopy.map f ≫ (CategoryTheory.Quotient.functor _).map h.hom

/-- Being a universal projection depends only on the values. -/
theorem IsUniversalProjection.congr {i : Morphism Z S} {F : S.Point → ℂ}
    {P : MixedFactorization S F} {M : MixedFactorization Z fun z => F (i.toFun z)}
    {q q' : P.carrier →ₗ[ℂ] M.carrier} (h : IsUniversalProjection i P M q)
    (e : ∀ v, q v = q' v) : IsUniversalProjection i P M q' :=
  LinearMap.ext e ▸ h

/-- Universal projections along two maps in succession compose. -/
theorem IsUniversalProjection.comp {i : Morphism Z S} {j : Morphism S U} {F : U.Point → ℂ}
    {P : MixedFactorization U F} {M : MixedFactorization S fun s => F (j.toFun s)}
    {N : MixedFactorization Z fun z => F (j.toFun (i.toFun z))}
    {q : P.carrier →ₗ[ℂ] M.carrier} {q' : M.carrier →ₗ[ℂ] N.carrier}
    (h : IsUniversalProjection j P M q) (h' : IsUniversalProjection i M N q') :
    IsUniversalProjection (i.comp j) P N (q' ∘ₗ q) := by
  obtain ⟨h, hc⟩ := h
  obtain ⟨h', hc'⟩ := h'
  let e := ConstantIso.pullbackPullback P i j (i.comp j) (fun _ => rfl) fun _ => rfl
  have hk := (h.pullback i).comp h'
  refine ⟨e.symm.isConstant.comp hk, bijective_map_comp (pullbackHomotopyComp i j) ?_ hc hc'⟩
  exact congrArg (CategoryTheory.Quotient.functor _).map
    ((IsConstantMap.hom_comp e.isConstant (e.symm.isConstant.comp hk)).trans
      ((IsConstantMap.hom_congr _ hk fun _ => rfl).trans ((IsConstantMap.hom_comp _ h').symm.trans
        (congrArg (· ≫ h'.hom) (h.pullbackMap_eq i).symm))))

/-- A map of factorizations that applies a linear map to the values has constant coefficients. -/
theorem isConstantMap_of_cochainMap {F : S.Point → ℂ} {X Y : MixedFactorization S F}
    {q : X.carrier →ₗ[ℂ] Y.carrier} {f : X ⟶ Y} (hf : ∀ m, cochainMap f m = valueC q m)
    (hr : ∀ h v, q (X.rep h v) = Y.rep h (q v)) (hs : ∀ v, q (X.sign v) = Y.sign (q v)) :
    ∃ h : IsConstantMap X Y q, h.hom = f := by
  have h : IsConstantMap X Y q := ⟨hr, hs, fun v T z => by
    have e := cochainMap_cochainTotal f (constC v)
    rw [hf, hf, Equation.valueC_constC] at e
    have e' := congrFun (congrFun (congrArg Subtype.val e) T) z
    exact e'⟩
  refine ⟨h, cochainMap_injective fun m => ?_⟩
  rw [hf]
  exact Subtype.ext (h.act_eq m.1)

/-- The projection of the push-forward from the zeros of an equation. -/
theorem isUniversalProjection_koszulFst (E : Equation Z S) {F : S.Point → ℂ}
    (M : MixedFactorization Z fun z => F (E.toFun z)) (hF : F ∈ S.ring)
    (hF' : ∀ (h : EquivGroup G n ℓ) z, F (h • z) = (h.2.2.2 : ℂ) ^ 2 * F z) :
    IsUniversalProjection E.incl (E.koszul M hF hF') M (E.koszulFst M hF hF') := by
  obtain ⟨h, e⟩ := isConstantMap_of_cochainMap (f := E.counit hF hF' M)
    (q := E.koszulFst M hF hF') (fun m => by
      obtain ⟨m, rfl⟩ := E.resObj_surjective _ m
      exact (E.cochainMap_counit hF hF' M m).trans (E.res_valueC _ m))
    (fun h v => congrArg (fun g => M.rep g _) (restrictHom_copies E.incl h)) fun _ => rfl
  refine ⟨h, fun N => ⟨fun f f' hf => ?_, fun g => ?_⟩⟩
  · obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f
    obtain ⟨f', rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective f'
    rw [e] at hf
    exact CategoryTheory.Quotient.sound _ (E.homotopic_of_comp_counit hF hF'
      ((CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1 hf))
  · obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective g
    obtain ⟨f, rfl⟩ := E.exists_comp_counit hF hF' g
    exact ⟨(CategoryTheory.Quotient.functor _).map f, by rw [e]; rfl⟩

/-- If a subspace contains all points, the values of a factorization on it project to themselves. -/
theorem isUniversalProjection_whole {V : SubMulAction (EquivGroup G n ℓ) S.Point}
    [Fact (S.IsClosedLocus V)] (hV : ∀ z, z ∈ V) {F : S.Point → ℂ}
    (M : MixedFactorization (S.restrictSpace V) fun z => F z.1) :
    IsUniversalProjection (S.inclusion V) ((toWhole S hV).pullbackObj M) M LinearMap.id := by
  let e : ConstantIso ((S.inclusion V).pullbackObj ((toWhole S hV).pullbackObj M)) M :=
    (ConstantIso.pullbackPullback M (S.inclusion V) (toWhole S hV)
      ((S.inclusion V).comp (toWhole S hV)) (fun _ => rfl) fun _ => rfl).trans
        (pullbackSelf _ (fun _ => rfl) M)
  refine ⟨e.isConstant, fun N => ?_⟩
  have h := (wholeEquivalence S hV F).fullyFaithfulFunctor.map_bijective N
    ((CategoryTheory.Quotient.functor _).obj ((toWhole S hV).pullbackObj M))
  exact (Iso.homToEquiv ((CategoryTheory.Quotient.functor _).mapIso e.iso)).bijective.comp h

end

variable {n : ℕ}

section

variable {G₀ : Type} [Group G₀] {R₀ : Subalgebra ℂ (G₀ → ℂ)} {Z : BorelSpace G₀ R₀ n 2}
  [UpperPart Z] {F₀ : Z.Point → ℂ} {E : MixedFactorization Z F₀}

section Step

variable {A : Finset (Root n 1)} {hA : IsWideClosed A} {a : Root n 1} (ha : a ∈ A)
  (hB : IsWideClosed (A.erase a))
  {M : MixedFactorization (entrySpace A hA) fun z => potential n z.1}
  (f : KoszulForm E Aᶜ Subtype.val M)
  (hF : (fun z : (entrySpace (A.erase a) hB).Point => potential n z.1) ∈
    (entrySpace (A.erase a) hB).ring)
  (hF' : ∀ (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : (entrySpace (A.erase a) hB).Point),
    potential n (h • z).1 = (h.2.2.2 : ℂ) ^ 2 * potential n z.1)

/-- The projection of the push-forward fixes the vectors without generators. -/
theorem koszulFst_incl (w : E.carrier) :
    (entryStep (hA := hA) ha hB).koszulFst (F := fun z => potential n z.1) M hF hF'
      ((f.step ha hB hF hF').incl w) = f.incl w :=
  rfl

/-- The projection of the push-forward commutes with the products with generators. -/
theorem koszulFst_pair (x : Root n 1 → ℂ) (v) :
    (entryStep (hA := hA) ha hB).koszulFst (F := fun z => potential n z.1) M hF hF'
        ((f.step ha hB hF hF').pair (x, 0) v) =
      f.pair (x, 0) ((entryStep (hA := hA) ha hB).koszulFst (F := fun z => potential n z.1) M hF hF'
        v) := by
  refine (congrArg Prod.fst (f.stepPair_apply (x, 0) v)).trans ?_
  show f.pair (x, 0) _ + (0 : ℂ) • _ = _
  rw [zero_smul, add_zero]
  rfl

end Step

/-- The extension to `𝒳_2` of a factorization with the rows away from `A`, with its projection. -/
theorem exists_projection (A : Finset (Root n 1)) (hA : IsWideClosed A)
    {V : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    [Fact ((configurationSpace n 2).IsClosedLocus V)] (hV : V = entryLocus A hA)
    {M : MixedFactorization ((configurationSpace n 2).restrictSpace V)
      fun z => potential n z.1} {f : KoszulForm E Aᶜ Subtype.val M} (hf : HasCorrections f) :
    ∃ (P : MixedFactorization (configurationSpace n 2) (potential n))
      (g : KoszulForm E Finset.univ id P) (q : P.carrier →ₗ[ℂ] M.carrier), HasCorrections g ∧
        (∀ w, q (g.incl w) = f.incl w) ∧ (∀ x v, q (g.pair (x, 0) v) = f.pair (x, 0) (q v)) ∧
          IsUniversalProjection ((configurationSpace n 2).inclusion V) P M q := by
  induction A using Finset.strongInduction generalizing V with
  | _ A ih =>
    subst hV
    rcases A.eq_empty_or_nonempty with rfl | hne
    · have hV : ∀ z, z ∈ entryLocus (n := n) ∅ hA := fun z a ha => absurd ha (Finset.notMem_empty a)
      let P := (toWhole (configurationSpace n 2) hV).pullbackObj M
      have h (B) (hB : B = ∅ᶜ) : ∃ g : KoszulForm E B id P, HasCorrections g ∧
          (∀ w, g.incl w = f.incl w) ∧ ∀ x v, g.pair (x, 0) v = f.pair (x, 0) v := by
        subst hB
        exact ⟨f.whole hV, hf.whole hV, fun _ => rfl, fun _ _ => rfl⟩
      obtain ⟨g, hg, hi, hp⟩ := h _ Finset.compl_empty.symm
      exact ⟨P, g, LinearMap.id, hg, hi, hp, isUniversalProjection_whole hV M⟩
    · obtain ⟨a, ha, hB⟩ := exists_isWideClosed_erase hA hne
      let e := entryStep (hA := hA) ha hB
      have hF : (fun z : (entrySpace (A.erase a) hB).Point => potential n z.1) ∈
          (entrySpace (A.erase a) hB).ring := ⟨_, potential_mem n, rfl⟩
      have hF' : ∀ (h : EquivGroup (GL (Fin n) ℂ) n 2) (z : (entrySpace (A.erase a) hB).Point),
          potential n (h • z).1 = (h.2.2.2 : ℂ) ^ 2 * potential n z.1 := fun h z =>
        potential_smul h z.1
      obtain ⟨P, g, q, hg, hi, hp, hq⟩ :=
        ih _ (Finset.erase_ssubset ha) hB rfl (hf.step ha hB hF hF')
      let p := e.koszulFst (F := fun z => potential n z.1) M hF hF'
      have h : IsUniversalProjection (e.incl.comp ((configurationSpace n 2).inclusion _)) P M
          (p ∘ₗ q) := IsUniversalProjection.comp (F := potential n) hq
        (isUniversalProjection_koszulFst e.toEquation (F := fun z => potential n z.1) M hF hF')
      exact ⟨P, g, p ∘ₗ q, hg, fun w => (congrArg p (hi w)).trans (koszulFst_incl ha hB f hF hF' w),
        fun x v => (congrArg p (hp x v)).trans (koszulFst_pair ha hB f hF hF' x (q v)), h⟩

end

/-! ### Factorizations on the upper space -/

/-- The entries of `Ad_{g₁}⁻¹ X` below the diagonal are put to zero. -/
def clearBelow (z : ConfigPoint n 2) : ConfigPoint n 2 :=
  { z with X := (z.g 0).val * Matrix.of (fun i j => if j < i then 0 else slicedMatrix z i j) *
      ((z.g 0)⁻¹).val }

theorem slicedMatrix_clearBelow (z : ConfigPoint n 2) :
    slicedMatrix (clearBelow z) = Matrix.of fun i j => if j < i then 0 else slicedMatrix z i j := by
  show (z.g 0)⁻¹.val * ((z.g 0).val * _ * ((z.g 0)⁻¹).val) * (z.g 0).val = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
    Units.inv_mul_cancel_left]

theorem clearBelow_dropEntry (a : Root n 1) (z : ConfigPoint n 2) :
    clearBelow (dropEntry a z) = clearBelow z := by
  refine eq_of_slicedMatrix (Matrix.ext fun i j => ?_) rfl rfl
  rw [slicedMatrix_clearBelow, slicedMatrix_clearBelow]
  exact congrFun (congrFun (congrArg ReducedPoint.X (reducedPart_dropEntry a z)) i) j

/-- The projection of `𝒳_2` to the upper space. -/
def upperPart (z : ConfigPoint n 2) : (upperSpace n).Point :=
  ⟨clearBelow z, fun i j h => by
    rw [slicedMatrix_clearBelow]
    exact if_pos h⟩

theorem upperPart_coe (z : (upperSpace n).Point) : upperPart z.1 = z := by
  refine Subtype.ext (eq_of_slicedMatrix (Matrix.ext fun i j => ?_) rfl rfl)
  refine (congrFun (congrFun (slicedMatrix_clearBelow _) i) j).trans ?_
  show (if j < i then 0 else slicedMatrix z.1 i j) = slicedMatrix z.1 i j
  split_ifs with h
  · exact (z.2 h).symm
  · rfl

/-- The projection `π̄` is the one to the upper space, followed by `π_y`. -/
theorem reducedPoint_upperPart (z : ConfigPoint n 2) : reducedPoint (upperPart z) = reducedPart z :=
  ReducedPoint.ext (slicedMatrix_clearBelow z) rfl rfl

instance : UpperPart (upperSpace n) where
  part := upperPart
  hom h := h
  part_dropEntry a z := Subtype.ext (clearBelow_dropEntry a z)

/-- The extension of a factorization `M` from the upper space to `𝒳_2`: the product of its pullback
with an exterior algebra, with the Koszul differential and up to corrections.  Every map from a
restriction to `M` comes from exactly one map to this extension, up to homotopy. -/
theorem exists_universalProjection
    (M : MixedFactorization (upperSpace n) fun z => potential n z.1) :
    ∃ (P : MixedFactorization (configurationSpace n 2) (potential n))
      (gens : ExteriorAlgebra ℂ (Root n 1 → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] P.carrier),
      (∀ z ω w, P.diff ∅ z (gens (ω ⊗ₜ w)) = gens (exteriorPair (knorrerColumns z) ω ⊗ₜ w +
        CliffordAlgebra.involute ω ⊗ₜ M.diff ∅ (upperPart z) w)) ∧
      (∀ ω w, P.sign (gens (ω ⊗ₜ w)) = gens (CliffordAlgebra.involute ω ⊗ₜ M.sign w)) ∧
      (∀ h ω w, P.rep h (gens (ω ⊗ₜ w)) = gens (ExteriorAlgebra.map (LinearMap.mulLeft ℂ
        fun a => (((normalWeight a h)⁻¹ : ℂˣ) : ℂ)) ω ⊗ₜ M.rep h w)) ∧
      (∀ T ≠ ∅, ∀ z v, scalarPart _ _ (gens.symm (P.diff T z v)) =
        M.diff T (upperPart z) (scalarPart _ _ (gens.symm v))) ∧
      IsUniversalProjection (upperInclusion n) P M
        (scalarPart _ _ ∘ₗ gens.symm.toLinearMap) := by
  have h₀ (B) (hB : B = ∅) : ∃ f : KoszulForm M B Subtype.val M,
      HasCorrections f ∧ (∀ w, f.incl w = w) ∧ ∀ u v, f.pair u v = 0 := by
    subst hB
    exact ⟨_, HasCorrections.ofEquiv (P := M) (pt := Subtype.val) (LinearEquiv.refl ℂ M.carrier)
      (fun _ => rfl) (fun T s v => congrArg (fun x => M.diff T x v) (upperPart_coe s).symm)
      fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨f, hf, hi, hp⟩ := h₀ _ Finset.compl_univ
  obtain ⟨P, g, q, hg, hi', hp', hq⟩ :=
    exists_projection Finset.univ isWideClosed_univ entryLocus_univ.symm hf
  obtain ⟨gens, hd, hs, hr, hc, h⟩ := hg.exists_gens
  exact ⟨P, gens, hd, hs, hr, fun T hT z => (hc T hT z).1,
    hq.congr (h q (fun w => (hi' w).trans (hi w)) fun x v => (hp' x v).trans (hp _ _))⟩

end FurtherNotions.KnorrerPush
