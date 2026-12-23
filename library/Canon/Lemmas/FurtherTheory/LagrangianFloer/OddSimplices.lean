/-
Odd cochains of a double cover as cochains of the base, by lifts of simplices.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Complex
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.SheetCovers
import Canon.Manifold.SpinCovering

/-!
# Odd cochains and lifts of simplices

A singular simplex of the base of a double cover has two lifts, which the exchange of the sheets
permutes.  Once a lift of every simplex is chosen, the cochains of the cover which change their sign
under the exchange are the cochains of the base, compatibly with restriction to open sets.

## Main results

* `FurtherTheory.LagrangianFloer.isIso_restrictToLifts`: this identification of presheaves.
-/

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology Simplicial

noncomputable section

namespace FurtherTheory.LagrangianFloer

open FarTopology FarTopology.SkeinFloer

/-- Functions which an involution of their domain negates are given by their values on
representatives of the orbits of a free involution. -/
theorem bijective_comp_representatives {E B A : Type*} [AddCommGroup A] {p : E → B} {τ : E → E}
    {L : B → E} (hpL : ∀ b, p (L b) = b) (hpτ : ∀ e, p (τ e) = p e) (hττ : ∀ e, τ (τ e) = e)
    (hcov : ∀ e, e = L (p e) ∨ e = τ (L (p e))) (hfree : ∀ b, τ (L b) ≠ L b) :
    Function.Bijective fun (φ : {φ : E → A // ∀ e, φ (τ e) = -φ e}) b => φ.1 (L b) := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩ h
    refine Subtype.ext (funext fun e => ?_)
    have hb : φ (L (p e)) = ψ (L (p e)) := congrFun h (p e)
    rcases hcov e with he | he
    · exact (congrArg φ he).trans (hb.trans (congrArg ψ he).symm)
    · exact (congrArg φ he).trans ((hφ _).trans
        ((congrArg Neg.neg hb).trans ((hψ _).symm.trans (congrArg ψ he).symm)))
  · intro ψ
    refine ⟨⟨fun e => if e = L (p e) then ψ (p e) else -ψ (p e), fun e => ?_⟩, funext fun b => ?_⟩
    · have he : τ e = L (p e) ↔ ¬ e = L (p e) :=
        ⟨fun h h' => hfree (p e) ((congrArg τ h').symm.trans h),
          fun h => (congrArg τ ((hcov e).resolve_left h)).trans (hττ _)⟩
      simp only [hpτ, he]
      split_ifs <;> simp
    · simp [hpL]

variable {k : Type} [Field k] {Y : TopCat.{0}} {r : Over Y} {σ : r ⟶ r}

/-- The space `r` over `Y` is a double cover with exchange of sheets `σ`. -/
structure IsCover (r : Over Y) (σ : r ⟶ r) : Prop where
  isDoubleCovering : IsDoubleCovering r.hom
  apply_ne : ∀ e, σ.left e ≠ e

namespace IsCover

variable (h : IsCover r σ)
include h

omit h in
/-- The exchange of the sheets preserves the fibres. -/
theorem hom_apply (e : r.left) : r.hom (σ.left e) = r.hom e :=
  ConcreteCategory.congr_hom (Over.w σ) e

/-- Two different points of a fibre are exchanged. -/
theorem apply_eq_of_ne {e e' : r.left} (hne : e' ≠ e) (he : r.hom e' = r.hom e) : σ.left e = e' :=
  Set.eq_of_ne_of_ncard_preimage_eq_two h.isDoubleCovering.2 (h.apply_ne e) (hom_apply e) hne he

/-- The exchange of the sheets is an involution. -/
theorem apply_apply (e : r.left) : σ.left (σ.left e) = e :=
  h.apply_eq_of_ne (h.apply_ne e).symm (hom_apply e).symm

/-- A simplex of the base has a lift. -/
theorem exists_lift {n : ℕ} (f : C(stdSimplex ℝ (Fin (n + 1)), Y)) :
    ∃ g : C(stdSimplex ℝ (Fin (n + 1)), r.left), ∀ t, r.hom (g t) = f t := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩
  have : LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    (convex_stdSimplex ℝ (Fin (n + 1))).locallyPathConnectedSpace
  obtain ⟨e₀, he₀⟩ := Set.nonempty_of_ncard_ne_zero
    ((h.isDoubleCovering.2 (f (stdSimplex.vertex 0))).trans_ne two_ne_zero)
  obtain ⟨g, ⟨-, hg⟩, -⟩ :=
    h.isDoubleCovering.1.existsUnique_continuousMap_lifts f (stdSimplex.vertex 0) e₀ he₀
  exact ⟨g, congrFun hg⟩

/-- Two lifts of a map of a connected space agree or are exchanged. -/
theorem eq_or_eq_of_comp_eq {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z] [Nonempty Z]
    (f g : C(Z, r.left)) (hfg : ∀ z, r.hom (f z) = r.hom (g z)) :
    (∀ z, f z = g z) ∨ ∀ z, f z = σ.left (g z) := by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  by_cases h₀ : f z₀ = g z₀
  · exact .inl (congrFun (h.isDoubleCovering.1.eq_of_comp_eq f.continuous g.continuous
      (funext hfg) z₀ h₀))
  · exact .inr (congrFun (h.isDoubleCovering.1.eq_of_comp_eq f.continuous
      (σ.left.hom.continuous.comp g.continuous)
      (funext fun z => (hfg z).trans (hom_apply (g z)).symm) z₀
      (h.apply_eq_of_ne h₀ (hfg z₀)).symm))

end IsCover

variable (k) in
/-- The complex of presheaves of odd cochains. -/
abbrev oddCochainPresheaf (r : Over Y) (σ : r ⟶ r) :
    CochainComplex (Y.Presheaf (ModuleCat.{0} k)) ℤ :=
  oddPart (cochainPresheaf k Y) r σ

section Cochain

variable (k r σ) in
/-- The inclusion of the odd cochains. -/
abbrev oddCochainPresheafι : oddCochainPresheaf k r σ ⟶ (cochainPresheaf k Y).obj (op r) :=
  kernel.ι (𝟙 ((cochainPresheaf k Y).obj (op r)) + (cochainPresheaf k Y).map σ.op)

/-- The inclusion of the odd cochains over `V` is injective and its image consists of the cochains
which the exchange of the sheets negates. -/
theorem oddCochainPresheafι_app (i : ℤ) (V : Opens Y) :
    Function.Injective (((oddCochainPresheafι k r σ).f i).app (op V)) ∧
      ∀ x, x ∈ Set.range (((oddCochainPresheafι k r σ).f i).app (op V)) ↔
        ((cochainFunctor k).map (mapOver σ V).op).f i x = -x := by
  let φ := 𝟙 ((cochainPresheaf k Y).obj (op r)) + (cochainPresheaf k Y).map σ.op
  let F := HomologicalComplex.eval (Y.Presheaf (ModuleCat.{0} k)) (ComplexShape.up ℤ) i ⋙
    valueAt k V
  let S := ShortComplex.mk (kernel.ι φ) φ (kernel.condition φ)
  have hex := (S.exact_of_f_is_kernel (kernelIsKernel φ)).map F
  have hmono : Mono (F.map (kernel.ι φ)) := inferInstance
  refine ⟨(ModuleCat.mono_iff_injective _).1 hmono, fun x => ⟨?_, fun hx => ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact eq_neg_of_add_eq_zero_right (ConcreteCategory.congr_hom (S.map F).zero y)
  · refine (ShortComplex.moduleCat_exact_iff _).1 hex x ?_
    exact (congrArg (x + ·) hx).trans (add_neg_cancel x)

variable (k r σ) in
/-- There are no odd cochains in negative degrees. -/
theorem isZero_oddCochainPresheaf_X {i : ℤ} (hi : i < 0) :
    IsZero ((oddCochainPresheaf k r σ).X i) :=
  Functor.isZero _ fun V => by
    have := ModuleCat.subsingleton_of_isZero (isZero_cochainFunctor_X k (spaceOver r V.unop) hi)
    have : Subsingleton (((oddCochainPresheaf k r σ).X i).obj V) :=
      ⟨fun a b => (oddCochainPresheafι_app i V.unop).1 (this.elim _ _)⟩
    exact ModuleCat.isZero_of_subsingleton _

variable {n : ℕ}

/-- The singular cochain of an odd cochain. -/
def cochainOf (V : Opens Y) :
    ((oddCochainPresheaf k r σ).X (n : ℤ)).obj (op V) →ₗ[k] singularCochain (spaceOver r V) k n :=
  (cochainFunctorXEquiv k (spaceOver r V) n).toLinearMap ∘ₗ
    (((oddCochainPresheafι k r σ).f (n : ℤ)).app (op V)).hom

/-- The cochain of a restriction. -/
theorem cochainOf_map {V W : Opens Y} (h : W ≤ V)
    (a : ((oddCochainPresheaf k r σ).X (n : ℤ)).obj (op V)) :
    cochainOf W (((oddCochainPresheaf k r σ).X (n : ℤ)).map (homOfLE h).op a) =
      singularCochainMap k k n (spaceOverRestrict r h).hom (cochainOf V a) := by
  refine Eq.trans ?_ (cochainFunctorXEquiv_map k (spaceOverRestrict r h).hom n _)
  exact congrArg (cochainFunctorXEquiv k (spaceOver r W) n) (ConcreteCategory.congr_hom
    (((oddCochainPresheafι k r σ).f (n : ℤ)).naturality (homOfLE h).op) a)

/-- An odd cochain is determined by its singular cochain. -/
theorem cochainOf_injective (V : Opens Y) :
    Function.Injective (cochainOf (k := k) (σ := σ) (n := n) V) :=
  (cochainFunctorXEquiv k (spaceOver r V) n).injective.comp (oddCochainPresheafι_app _ V).1

/-- The singular cochains which the exchange of the sheets negates are those of odd cochains. -/
theorem mem_range_cochainOf_iff {V : Opens Y} {φ : singularCochain (spaceOver r V) k n} :
    φ ∈ Set.range (cochainOf (k := k) (σ := σ) (n := n) V) ↔
      singularCochainMap k k n (mapOver σ V).hom φ = -φ := by
  let e := cochainFunctorXEquiv k (spaceOver r V) n
  obtain ⟨x, rfl⟩ := e.surjective φ
  refine Iff.trans ?_ (((oddCochainPresheafι_app (k := k) (σ := σ) (n : ℤ) V).2 x).trans ?_)
  · exact ⟨fun ⟨a, ha⟩ => ⟨a, e.injective ha⟩, fun ⟨a, ha⟩ => ⟨a, congrArg e ha⟩⟩
  · rw [← map_neg, ← cochainFunctorXEquiv_map]
    exact e.injective.eq_iff.symm

end Cochain

section Lifts

variable {n : ℕ}
  {L : C(stdSimplex ℝ (Fin (n + 1)), Y) → C(stdSimplex ℝ (Fin (n + 1)), r.left)}
  (hL : ∀ f t, r.hom (L f t) = f t)

/-- The chosen lift of a simplex of an open set. -/
def liftOver (V : Opens Y) (ρ : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌) :
    (TopCat.toSSet.obj (TopCat.of (spaceOver r V))) _⦋n⦌ :=
  SingularSimplex.ofMap
    ⟨fun t => ⟨L ⟨fun t => (SingularSimplex.toMap ρ t).1, by fun_prop⟩ t, by
      change r.hom _ ∈ V
      rw [hL]
      exact (SingularSimplex.toMap ρ t).2⟩, by fun_prop⟩

variable (k σ) in
/-- The values of an odd cochain on the chosen lifts. -/
def restrictToLifts :
    (oddCochainPresheaf k r σ).X (n : ℤ) ⟶ CochainSheaf.cochainPresheaf k Y n where
  app V := ModuleCat.ofHom ((LinearMap.funLeft k k (liftOver hL V.unop)) ∘ₗ cochainOf V.unop)
  naturality V W i := by
    ext a
    funext ρ
    exact congrFun (cochainOf_map i.unop.le a) (liftOver hL W.unop ρ)

variable (r) in
/-- The projection of the part of `r` over `V`. -/
def projOver (V : Opens Y) : C(spaceOver r V, V) := ⟨fun e => ⟨r.hom e.1, e.2⟩, by fun_prop⟩

/-- Simplices with the same points are equal. -/
theorem simplex_ext {X : Type} [TopologicalSpace X] {ρ ρ' : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌}
    (h : ∀ t, SingularSimplex.toMap ρ t = SingularSimplex.toMap ρ' t) : ρ = ρ' := by
  rw [← SingularSimplex.ofMap_toMap ρ, ← SingularSimplex.ofMap_toMap ρ', ContinuousMap.ext h]

/-- The chosen lift of a simplex lies over the simplex. -/
theorem map_projOver_liftOver (V : Opens Y) (ρ : (TopCat.toSSet.obj (TopCat.of V)) _⦋n⦌) :
    singularSimplexMap n (projOver r V) (liftOver hL V ρ) = ρ :=
  simplex_ext fun t => Subtype.ext (by
    rw [toMap_singularSimplexMap, liftOver, SingularSimplex.toMap_ofMap]
    exact hL _ t)

variable (h : IsCover r σ)
include h

/-- A simplex of the cover is the chosen lift of its projection or is exchanged with it. -/
theorem eq_liftOver_or (V : Opens Y) (e : (TopCat.toSSet.obj (TopCat.of (spaceOver r V))) _⦋n⦌) :
    e = liftOver hL V (singularSimplexMap n (projOver r V) e) ∨
      e = singularSimplexMap n (mapOver σ V).hom
        (liftOver hL V (singularSimplexMap n (projOver r V) e)) := by
  let f : C(stdSimplex ℝ (Fin (n + 1)), Y) :=
    ⟨fun t => r.hom (SingularSimplex.toMap e t).1, by fun_prop⟩
  refine (h.eq_or_eq_of_comp_eq ⟨fun t => (SingularSimplex.toMap e t).1, by fun_prop⟩ (L f)
    fun t => (hL f t).symm).imp (fun he => ?_) fun he => ?_
  · exact simplex_ext fun t => Subtype.ext ((he t).trans (by
      rw [liftOver, SingularSimplex.toMap_ofMap]; rfl))
  · exact simplex_ext fun t => Subtype.ext ((he t).trans (by
      rw [toMap_singularSimplexMap, liftOver, SingularSimplex.toMap_ofMap]; rfl))

/-- **Odd cochains are the cochains of the base**, by their values on chosen lifts. -/
theorem bijective_restrictToLifts (V : Opens Y) :
    Function.Bijective ((restrictToLifts k σ hL).app (op V)) := by
  obtain ⟨hi, hs⟩ := bijective_comp_representatives (A := k)
    (p := singularSimplexMap n (projOver r V)) (τ := singularSimplexMap n (mapOver σ V).hom)
    (map_projOver_liftOver hL V)
    (fun e => simplex_ext fun t => Subtype.ext (IsCover.hom_apply _))
    (fun e => simplex_ext fun t => Subtype.ext (h.apply_apply _)) (eq_liftOver_or hL h V)
    fun ρ hρ => h.apply_ne _
      (congrArg (fun e => (SingularSimplex.toMap e (stdSimplex.vertex 0)).1) hρ)
  have hodd : ∀ φ : singularCochain (spaceOver r V) k n,
      (∀ e, φ (singularSimplexMap n (mapOver σ V).hom e) = -φ e) ↔
        φ ∈ Set.range (cochainOf (k := k) (σ := σ) (n := n) V) := fun φ =>
    (mem_range_cochainOf_iff.trans funext_iff).symm
  refine ⟨fun a b hab => cochainOf_injective V ?_, fun φ => ?_⟩
  · exact congrArg Subtype.val (@hi ⟨_, (hodd _).2 ⟨a, rfl⟩⟩ ⟨_, (hodd _).2 ⟨b, rfl⟩⟩ hab)
  · obtain ⟨⟨ψ, hψ⟩, rfl⟩ := hs φ
    obtain ⟨a, rfl⟩ := (hodd _).1 hψ
    exact ⟨a, rfl⟩

/-- The identification of presheaves of odd cochains with presheaves of cochains. -/
theorem isIso_restrictToLifts : IsIso (restrictToLifts k σ hL) :=
  have : ∀ V, IsIso ((restrictToLifts k σ hL).app V) := fun V =>
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_restrictToLifts hL h V.unop)
  NatIso.isIso_of_isIso_app _

end Lifts

end FurtherTheory.LagrangianFloer

end
