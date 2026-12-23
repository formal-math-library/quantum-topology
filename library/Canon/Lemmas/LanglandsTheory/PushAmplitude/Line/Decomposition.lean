import Canon.Lemmas.CategoryTheory.Triangulated.IsoDetection
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.Coefficients

/-!
# Objects on a chart with polynomial values

Let a functor `G` have polynomial values in `t` on the morphisms out of `U`, let the image of `U`
be compact and detect zero objects, and let the endomorphisms of `U` be a skew field commuting
with `t` and its other translates receive no morphisms from it.  Then every object is the sum over
the degrees of translates of the cokernels of `t - T`, for the operators `T` by which `t` acts on
bases of its classes.

## Main results

* `LanglandsTheory.LineStep.isIso_of_bijective_classes`: isomorphisms are detected by classes.
* `LanglandsTheory.LineStep.exists_sigma_iso`: objects are sums of cokernels.
-/

universe w

namespace LanglandsTheory.LineStep

open CategoryTheory Category Limits Pretriangulated CategoryTheory.Triangulated CompactThick
open scoped ZeroObject

variable {E : Type*} [Category* E] [Preadditive E] [HasShift E ℤ] [HasZeroObject E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

/-- **Isomorphisms are detected by classes** out of an object that detects zero objects. -/
theorem isIso_of_bijective_classes {O : E}
    (hdet : ∀ Z : E, (∀ (n : ℤ) (x : O ⟶ Z⟦n⟧), x = 0) → IsZero Z) {X Y : E} (f : X ⟶ Y)
    (hf : ∀ n : ℤ, Function.Bijective fun x : O ⟶ X⟦n⟧ => x ≫ (shiftFunctor E n).map f) :
    IsIso f := by
  refine isIso_of_bijective_of_detects (fun n : ℤ => O⟦n⟧)
    (fun i n => ⟨i + n, ⟨(shiftFunctorAdd E i n).app O⟩⟩)
    (fun Z hZ => hdet Z fun n x => ?_) f fun i => ?_
  · let a := (shiftEquiv' E (-n) n (neg_add_cancel n)).toAdjunction
    exact (a.homEquiv O Z).symm.injective ((hZ (-n) _).trans (hZ (-n) _).symm)
  · let a := (shiftEquiv' E i (-i) (add_neg_cancel i)).toAdjunction
    have e : (fun γ : O⟦i⟧ ⟶ X => γ ≫ f) =
        (a.homEquiv O Y).symm ∘ (fun x : O ⟶ X⟦-i⟧ => x ≫ (shiftFunctor E (-i)).map f) ∘
          a.homEquiv O X :=
      funext fun γ => ((a.homEquiv O Y).symm_apply_apply _).symm.trans
        (congrArg (a.homEquiv O Y).symm (a.homEquiv_naturality_right γ f))
    exact e ▸ (a.homEquiv O Y).symm.bijective.comp ((hf (-i)).comp (a.homEquiv O X).bijective)

variable {D : Type*} [Category* D] [Preadditive D] {G : D ⥤ E} [G.Additive] {U : D}
  [HasShift D ℤ] [G.CommShift ℤ] [HasCoproducts.{w} D] [HasCoproducts.{w} E]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) G] [LocallySmall.{w} E]

/-- **Objects are sums of translates of cokernels of `t - T`**, with no coefficients in the degrees
in which they have no classes. -/
theorem exists_sigma_iso {t : End (G.obj U)} (h : G.PolynomialAt t)
    (hO : factorsFiniteSums.{w} E (G.obj U))
    (hdet : ∀ Z : E, (∀ (n : ℤ) (x : G.obj U ⟶ Z⟦n⟧), x = 0) → IsZero Z)
    (hc : ∀ a : U ⟶ U, (t : _ ⟶ _) ≫ G.map a = G.map a ≫ t)
    (hU : ∀ m : ℤ, m ≠ 0 → ∀ f : U ⟶ U⟦m⟧, f = 0) [Nontrivial (End U)]
    (hdiv : ∀ a : U ⟶ U, a ≠ 0 → IsIso a) (M : E) :
    ∃ (J : ℤ → Type w) (T : ∀ i, (∐ fun _ : J i => U) ⟶ ∐ fun _ : J i => U)
      (τ : ∀ i, G.obj (∐ fun _ : J i => U) ⟶ G.obj (∐ fun _ : J i => U)) (N : ℤ → E),
      (∀ i f, G.map f ≫ τ i = (t : _ ⟶ _) ≫ G.map f) ∧
      (∀ i, ∃ p δ, Triangle.mk (τ i - G.map (T i)) (p : _ ⟶ N i) δ ∈ distTriang E) ∧
      (∀ i, (∀ x : G.obj U ⟶ M⟦i⟧, x = 0) → IsEmpty (J i)) ∧
      Nonempty ((∐ fun i : ULift.{w} ℤ => (N i.down)⟦-i.down⟧) ≅ M) := by
  have hUc := factorsFiniteSums_of_polynomialAt h hO
  choose J β hβ using fun i : ℤ => exists_coefficients_of_basis (G := G) hdiv hUc (M⟦i⟧)
  choose τ hτ using fun i => exists_extend h hO hc (J i)
  choose v hv using fun i (j : J i) =>
    (hβ i).2 ((t : _ ⟶ _) ≫ G.map (Sigma.ι (fun _ : J i => U) j) ≫ β i)
  let T i : (∐ fun _ : J i => U) ⟶ ∐ fun _ : J i => U := Sigma.desc (v i)
  choose N p δ hN using fun i => distinguished_cocone_triangle (τ i - G.map (T i))
  have hT : ∀ i, (τ i - G.map (T i)) ≫ β i = 0 := fun i => hom_ext_map_ι G fun j => by
    rw [Preadditive.sub_comp, Preadditive.comp_sub, ← assoc, hτ, assoc, ← assoc _ (G.map (T i)),
      ← G.map_comp, Sigma.ι_desc, comp_zero, sub_eq_zero]
    exact (hv i j).symm
  choose φ hφ using fun i => Triangle.yoneda_exact₂ _ (hN i) (β i) (hT i)
  replace hφ : ∀ i, β i = p i ≫ φ i := hφ
  have hz := fun i (m : ℤ) (hm : m ≠ 0) (x : G.obj U ⟶ (G.obj (∐ fun _ : J i => U))⟦m⟧) =>
    eq_zero_of_shift h hO hU (J i) hm x
  have hp : ∀ i (a : U ⟶ ∐ fun _ : J i => U), (G.map a ≫ p i) ≫ φ i = G.map a ≫ β i := fun i a =>
    (assoc _ _ _).trans (congrArg (G.map a ≫ ·) (hφ i).symm)
  have hclass : ∀ i, Function.Bijective fun x : G.obj U ⟶ N i => x ≫ φ i := fun i => by
    refine ⟨fun x x' e => ?_, fun y => ?_⟩
    · obtain ⟨a, rfl⟩ := exists_eq_map_comp_of_triangle h (T i) (hτ i) (hz i) (hN i) x
      obtain ⟨b, rfl⟩ := exists_eq_map_comp_of_triangle h (T i) (hτ i) (hz i) (hN i) x'
      exact congrArg (fun a => G.map a ≫ p i)
        ((hβ i).1 ((hp i a).symm.trans (Eq.trans e (hp i b))))
    · obtain ⟨a, ha⟩ := (hβ i).2 y
      exact ⟨G.map a ≫ p i, (hp i a).trans ha⟩
  have hzero : ∀ i (n : ℤ), n ≠ 0 → ∀ x : G.obj U ⟶ (N i)⟦n⟧, x = 0 := fun i n hn x =>
    eq_zero_of_triangle (hN i) (hz i)
      (fun y hy => eq_zero_of_comp_sub_eq_zero h (T i) (hτ i) hy) hn x
  let a i := (shiftEquiv' E (-i) i (neg_add_cancel i)).toAdjunction
  let K (i : ULift.{w} ℤ) : E := (N i.down)⟦-i.down⟧
  let ψ (i : ULift.{w} ℤ) : K i ⟶ M := ((a i.down).homEquiv _ _).symm (φ i.down)
  let Ψ : ∐ K ⟶ M := Sigma.desc ψ
  have hψ : ∀ n : ℤ,
      Function.Bijective fun x : G.obj U ⟶ (K ⟨n⟩)⟦n⟧ => x ≫ (ψ ⟨n⟩)⟦n⟧' := fun n => by
    let u : (G.obj U ⟶ N n) ≃ (G.obj U ⟶ (K ⟨n⟩)⟦n⟧) :=
      ((shiftEquiv' E (-n) n (neg_add_cancel n)).unitIso.app (N n)).homToEquiv
    have hu : (fun x : G.obj U ⟶ (K ⟨n⟩)⟦n⟧ => x ≫ (shiftFunctor E n).map (ψ ⟨n⟩)) ∘ u =
        fun x => x ≫ φ n :=
      funext fun x => (assoc _ _ _).trans (congrArg (x ≫ ·)
        (((a n).homEquiv_unit _ _ _).symm.trans (((a n).homEquiv _ _).apply_symm_apply (φ n))))
    exact (Function.Bijective.of_comp_iff _ u.bijective).1 (hu ▸ hclass n)
  have hι : ∀ (n : ℤ) (x : G.obj U ⟶ (∐ K)⟦n⟧), ∃ y, y ≫ (Sigma.ι K ⟨n⟩)⟦n⟧' = x := fun n x => by
    classical
    let e : (∐ fun i => (K i)⟦n⟧) ≅ (∐ K)⟦n⟧ :=
      (PreservesCoproduct.iso (shiftFunctor E n) K).symm
    obtain ⟨s, hs⟩ := hO (fun i => (K i)⟦n⟧) (x ≫ e.inv)
    refine ⟨(x ≫ e.inv) ≫ sigmaProj (fun i => (K i)⟦n⟧) ⟨n⟩, ?_⟩
    have hne : ∀ i, i ≠ ⟨n⟩ → (x ≫ e.inv) ≫ sigmaProj (fun i => (K i)⟦n⟧) i = 0 := fun i hi => by
      rw [← cancel_mono ((shiftFunctorAdd E (-i.down) n).inv.app (N i.down)), zero_comp]
      exact hzero i.down (-i.down + n) (fun h => hi (ULift.ext _ _ (by change i.down = n; omega))) _
    have hx : ((x ≫ e.inv) ≫ sigmaProj (fun i => (K i)⟦n⟧) ⟨n⟩) ≫
        Sigma.ι (fun i => (K i)⟦n⟧) ⟨n⟩ = x ≫ e.inv := by
      conv_rhs => rw [← hs, sigmaRestrict, Preadditive.comp_sum]
      rw [Finset.sum_eq_single (⟨n⟩ : ULift.{w} ℤ)]
      · rw [assoc]
      · intro i _ hi
        rw [← assoc, hne i hi, zero_comp]
      · intro hn
        conv_lhs => rw [← hs]
        rw [assoc, sigmaRestrict, Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [assoc]
        rw [ι_sigmaProj_of_ne_assoc _ (fun h : i = ⟨n⟩ => hn (h ▸ hi)), zero_comp]
        simp only [comp_zero]
    rw [← ι_comp_sigmaComparison (shiftFunctor E n) K ⟨n⟩, ← assoc]
    exact (congrArg (· ≫ e.hom) hx).trans ((assoc _ _ _).trans (by rw [e.inv_hom_id, comp_id]))
  have hbij : ∀ n : ℤ, Function.Bijective fun x : G.obj U ⟶ (∐ K)⟦n⟧ => x ≫ Ψ⟦n⟧' := fun n => by
    have hcomp : ∀ y : G.obj U ⟶ (K ⟨n⟩)⟦n⟧,
        (y ≫ (shiftFunctor E n).map (Sigma.ι K ⟨n⟩)) ≫ Ψ⟦n⟧' = y ≫ (ψ ⟨n⟩)⟦n⟧' := fun y => by
      rw [assoc, ← Functor.map_comp, Sigma.ι_desc]
    refine ⟨fun x x' e => ?_, fun z => ?_⟩
    · obtain ⟨y, rfl⟩ := hι n x
      obtain ⟨y', rfl⟩ := hι n x'
      exact congrArg (· ≫ _) ((hψ n).1 ((hcomp y).symm.trans (Eq.trans e (hcomp y'))))
    · obtain ⟨y, hy⟩ := (hψ n).2 z
      exact ⟨_, (hcomp y).trans hy⟩
  refine ⟨J, T, τ, N, hτ, fun i => ⟨p i, δ i, hN i⟩, fun i hi => ⟨fun j => ?_⟩,
    ⟨@asIso _ _ _ _ Ψ (isIso_of_bijective_classes hdet Ψ hbij)⟩⟩
  have e : Sigma.ι (fun _ : J i => U) j = 0 := (hβ i).1 ((hi _).trans (hi _).symm)
  exact one_ne_zero (α := End U) ((ι_sigmaProj_self (fun _ : J i => U) j).symm.trans
    ((congrArg (· ≫ _) e).trans zero_comp))

end LanglandsTheory.LineStep
