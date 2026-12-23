import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Lift
import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.RootSystem
import Canon.Lemmas.LanglandsSpectral.HK.Segal.RootCover

/-!
# Roots of a map to discs from those of initial runs

Let all labels of the output of a chain on discs be near every run.  Then a run with steps before
it is the later part of exactly one initial run, so maps of roots given on the initial runs, with
the squares of `χ`, extend to all runs as a map of chains with roots.

## Main results

* `LanglandsTheory.SegalSquare.exists_roots_of_initial`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry MonoidalCategory ClassicalLanglands LanglandsStatement
open LanglandsSpectral
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SegalSquare

section Lines

variable (R : Type u) [CommRing R] (M N : Type u) [AddCommGroup M] [Module R M]
  [Module.Invertible R M] [AddCommGroup N] [Module R N]

/-- An element times those of an invertible module is every map out of the invertible module. -/
theorem bijective_mk_flip : Function.Bijective (TensorProduct.mk R M N).flip := by
  obtain ⟨n, ξ, e, he⟩ := exists_sum_dual_eq_one R M
  let back : Fin n → M ⊗[R] N →ₗ[R] N := fun i =>
    TensorProduct.lift ((LinearMap.lsmul R N).comp (ξ i))
  have hback : ∀ i y z, back i (y ⊗ₜ z) = ξ i y • z := fun i y z => TensorProduct.lift.tmul _ _
  have key : ∀ x t i, x ⊗ₜ[R] back i t = ξ i x • t := fun x t i => by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, TensorProduct.tmul_zero, smul_zero]
    | add p q hp hq => rw [map_add, TensorProduct.tmul_add, hp, hq, smul_add]
    | tmul y z =>
      rw [hback, ← TensorProduct.smul_tmul, dual_smul_comm (ξ i) y x, ← TensorProduct.smul_tmul']
  refine ⟨fun z z' h => ?_, fun f => ⟨∑ i, back i (f (e i)), LinearMap.ext fun x => ?_⟩⟩
  · have hz : ∀ z, ∑ i, back i (e i ⊗ₜ z) = z := fun z => by
      simp only [hback, ← Finset.sum_smul, he, one_smul]
    rw [← hz z, ← hz z']
    exact Finset.sum_congr rfl fun i _ => congrArg (back i) (LinearMap.congr_fun h (e i) :)
  · change x ⊗ₜ[R] _ = f x
    rw [TensorProduct.tmul_sum, Finset.sum_congr rfl fun i _ => (key x (f (e i)) i).trans
      (show ξ i x • f (e i) = ξ i (e i) • f x by rw [← map_smul, ← map_smul, dual_smul_comm]),
      ← Finset.sum_smul, he, one_smul]

variable {R M N} {P : Type u} [AddCommGroup P] [Module R P]

/-- An element is determined by its products with a spanning part of an invertible module. -/
theorem eq_of_tmul_left {α : Type u} (s : α → M) (hs : Submodule.span R (Set.range s) = ⊤)
    {μ : M ⊗[R] N →ₗ[R] P} (hμ : Function.Injective μ) {z z' : N}
    (h : ∀ p, μ (s p ⊗ₜ z) = μ (s p ⊗ₜ z')) : z = z' := by
  refine (bijective_mk_flip R M N).1 (LinearMap.ext_on hs ?_)
  rintro _ ⟨p, rfl⟩
  exact hμ (h p)

variable {R₀ : Type u} [CommRing R₀] {σ : R₀ →+* R} {U V W : Type u} [AddCommGroup U]
  [Module R₀ U] [Module.Invertible R₀ U] [AddCommGroup V] [Module R₀ V] [AddCommGroup W]
  [Module R₀ W]

/-- A bilinear law with a spanning first part has a second part through a product of lines. -/
theorem exists_secondFactor {μ : M ⊗[R] N →ₗ[R] P} (hμ : Function.Bijective μ)
    (c : V →ₗ[R₀] U →ₗ[R₀] W) {s : U →ₛₗ[σ] M} (hs : Submodule.span R (Set.range s) = ⊤)
    (t : W →ₛₗ[σ] P) : ∃ r : V →ₛₗ[σ] N, ∀ p u, μ (s p ⊗ₜ r u) = t (c u p) := by
  let K := (LinearEquiv.ofBijective _ (bijective_mk_flip R M N)).trans
    ((LinearEquiv.ofBijective μ hμ).congrRight (M := M))
  refine ⟨compSemilinear (τ := RingHom.id R) (fun _ => rfl) K.symm.toLinearMap
    (compSemilinear (σ := RingHom.id R₀) (fun _ => rfl) (transfer hs t) c), fun p u => ?_⟩
  exact (LinearMap.congr_fun (K.apply_symm_apply (transfer hs t (c u))) (s p) :).trans
    (transfer_apply hs t (c u) p)

variable {A B C : Type u} [AddCommGroup A] [Module R A] [Module.Invertible R A] [AddCommGroup B]
  [Module R B] [Module.Invertible R B] [AddCommGroup C] [Module R C] [Module.Invertible R C]

omit [Module.Invertible R M] in
/-- A product of lines under which squares multiply is injective. -/
theorem injective_of_square_mul {μ : M ⊗[R] N →ₗ[R] P} (hμ : Function.Surjective μ)
    {a : M ⊗[R] M →ₗ[R] A} {b : N ⊗[R] N →ₗ[R] B} {e : P ⊗[R] P →ₗ[R] C}
    (he : Function.Surjective e) {c : A ⊗[R] B →ₗ[R] C}
    (h : ∀ x₁ y₁ x₂ y₂, e (μ (x₁ ⊗ₜ x₂) ⊗ₜ μ (y₁ ⊗ₜ y₂)) = c (a (x₁ ⊗ₜ y₁) ⊗ₜ b (x₂ ⊗ₜ y₂))) :
    Function.Injective c := by
  refine (Module.Invertible.bijective_of_surjective fun z => ?_).1
  obtain ⟨s, rfl⟩ := he z
  obtain ⟨s, rfl⟩ := TensorProduct.map_surjective hμ hμ s
  have key : c ∘ₗ TensorProduct.map a b ∘ₗ
      (TensorProduct.tensorTensorTensorComm R M N M N).toLinearMap =
      e.comp (TensorProduct.map μ μ) :=
    TensorProduct.ext_fourfold' fun x₁ x₂ y₁ y₂ => (h x₁ y₁ x₂ y₂).symm
  exact ⟨_, LinearMap.congr_fun key s⟩

omit [Module.Invertible R M] [Module.Invertible R B] [Module.Invertible R C] [AddCommGroup N]
  [Module R N] [Module.Invertible R₀ U] in
/-- An element is determined by its products with squares of a spanning part. -/
theorem eq_of_square_tmul {α : Type u} (s : α → M) (hs : Submodule.span R (Set.range s) = ⊤)
    {a : M ⊗[R] M →ₗ[R] A} (ha : Function.Surjective a) {c : A ⊗[R] B →ₗ[R] C}
    (hc : Function.Injective c) {z z' : B}
    (h : ∀ p q, c (a (s p ⊗ₜ s q) ⊗ₜ z) = c (a (s p ⊗ₜ s q) ⊗ₜ z')) : z = z' := by
  let F : B → M ⊗[R] M →ₗ[R] C := fun z => c ∘ₗ (TensorProduct.mk R A B).flip z ∘ₗ a
  have hF : TensorProduct.curry (F z) = TensorProduct.curry (F z') := by
    refine LinearMap.ext_on hs ?_
    rintro _ ⟨p, rfl⟩
    refine LinearMap.ext_on hs ?_
    rintro _ ⟨q, rfl⟩
    exact h p q
  refine eq_of_tmul_left (fun x => a x) ?_ hc fun x =>
    LinearMap.congr_fun (TensorProduct.curry_injective hF) x
  rw [Set.range_eq_univ.2 ha, Submodule.span_univ]

end Lines

/-- Where all labels of the output are near every run, the two parts of a split start with the
inputs before it and with these and the first part. -/
theorem before_inputs_of_split {ρ : FactorisationOperation.{w}}
    (hnear : ∀ (D : RootSet ρ) j, FactorisationOperation.Near ρ D.labels j)
    {X Y Z : RootSet ρ} (h : RootSet.IsSplit X Y Z) :
    X.before.inputs = Z.before.inputs ∧ Y.before.inputs = Z.before.inputs ∪ X.carrier := by
  have key : ∀ (D : RootSet ρ) {U}, D.IsBefore U → D.before.inputs = U := by
    intro D U hU
    refine Set.ext fun a => ?_
    by_cases ha : a ∈ FactorisationOperation.heckeInputs ρ
    · exact D.isBefore_before.mem_iff hU ⟨ha.2, 0, rfl⟩ (hnear D _)
    · exact iff_of_false (fun h => ha (D.before.inputs_subset h)) fun h => ha (hU.subset h)
  exact ⟨key X h.isBefore_left, key Y h.isBefore_right⟩

/-- A run without steps before it and with the inputs before another as its steps is the initial
part of that one. -/
theorem carrier_eq_of_split {ρ : FactorisationOperation.{w}}
    (hnear : ∀ (D : RootSet ρ) j, FactorisationOperation.Near ρ D.labels j)
    {X Y Z : RootSet ρ} (h : RootSet.IsSplit X Y Z) (hX : X.before.inputs = ∅) :
    Z.before.inputs = ∅ ∧ Y.before.inputs = X.carrier := by
  obtain ⟨h₁, h₂⟩ := before_inputs_of_split hnear h
  exact ⟨h₁ ▸ hX, by rw [h₂, ← h₁, hX, Set.empty_union]⟩

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
  {A : RootedGlobalChain.{u, w} L} {B₀ : RootedColourChain.{u, w} k H X}

/-- A map from the ratios of roots of a run with the square of `χ` spans. -/
theorem span_of_rootSquaresTo (hχ : IsDetRatio χ) (f : CrossChain A.chain B₀.colourChain)
    {D : RootSet B₀.colourChain.chain.operation}
    {r : f.RootRatio D →ₛₗ[f.map.hom.toRingHom] B₀.rootModule D}
    (hr : f.RootSquaresTo r (B₀.square D) (χ f D)) :
    Submodule.span B₀.colourChain.chain.algebra (Set.range r) = ⊤ := by
  obtain ⟨P, hP, hP'⟩ := exists_productRatio f D
  have := invertible_runDet B₀ D
  exact LanglandsTheory.Hecke.span_range_of_square
    (M := f.RootRatio D) (N := B₀.rootModule D) (L := f.LineRatio L D.before D.after rfl rfl)
    (L' := B₀.colourChain.chain.RunDet D) (s := P) (s' := B₀.square D) (q := χ f D) (f := r)
    hP (B₀.point.square_bijective D).2 (hχ.span_range f D) fun x y => hr x y _ (hP' x y)

variable {P D PD : RootSet B₀.colourChain.chain.operation}

/-- The root of a later run is determined by its products with a spanning part of that of the
earlier one. -/
theorem eq_of_mul_left (hs : RootSet.IsSplit P D PD) {α : Type u} (s : α → B₀.rootModule P)
    (hspan : Submodule.span B₀.colourChain.chain.algebra (Set.range s) = ⊤)
    {z z' : B₀.rootModule D}
    (h : ∀ p, B₀.point.mul hs (s p ⊗ₜ z) = B₀.point.mul hs (s p ⊗ₜ z')) : z = z' := by
  exact eq_of_tmul_left s hspan (μ := B₀.point.mul hs) (B₀.point.mul_bijective hs).1 h

variable (f : CrossChain A.chain B₀.colourChain)

/-- The map of roots of a later run from those of an earlier one and of their union. -/
theorem exists_laterRoot (hs : RootSet.IsSplit P D PD)
    {tP : f.RootRatio P →ₛₗ[f.map.hom.toRingHom] B₀.rootModule P}
    (hspan : Submodule.span B₀.colourChain.chain.algebra (Set.range tP) = ⊤)
    (tPD : f.RootRatio PD →ₛₗ[f.map.hom.toRingHom] B₀.rootModule PD) :
    ∃ r : f.RootRatio D →ₛₗ[f.map.hom.toRingHom] B₀.rootModule D,
      ∀ p u, B₀.point.mul hs (tP p ⊗ₜ r u) = tPD (f.composeRatio hs p u) := by
  have := invertible_rootRatio f P
  let comp : f.RootRatio D →ₗ[A.chain.algebra]
      f.RootRatio P →ₗ[A.chain.algebra] f.RootRatio PD :=
    LinearMap.mk₂ A.chain.algebra (fun u p => f.composeRatio hs p u)
      (fun _ _ _ => LinearMap.ext fun _ => by simp [CrossChain.composeRatio])
      (fun _ _ _ => LinearMap.ext fun _ => by simp [CrossChain.composeRatio])
      (fun _ _ _ => LinearMap.ext fun _ => by simp [CrossChain.composeRatio])
      (fun _ _ _ => LinearMap.ext fun _ => by simp [CrossChain.composeRatio])
  exact exists_secondFactor (μ := B₀.point.mul hs) (B₀.point.mul_bijective hs) comp hspan tPD

/-- If earlier parts and unions square to `χ`, so do later parts that multiply to them. -/
theorem rootSquaresTo_of_mul (hχ : IsDetRatio χ) (hs : RootSet.IsSplit P D PD)
    (hmul : ∃ c : B₀.colourChain.chain.RunDet P ⊗[B₀.colourChain.chain.algebra]
        B₀.colourChain.chain.RunDet D →ₗ[B₀.colourChain.chain.algebra]
          B₀.colourChain.chain.RunDet PD,
      ∀ a₁ a₂ a₃, B₀.colourChain.chain.IsRunComposite hs a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    {tP : f.RootRatio P →ₛₗ[f.map.hom.toRingHom] B₀.rootModule P}
    {tPD : f.RootRatio PD →ₛₗ[f.map.hom.toRingHom] B₀.rootModule PD}
    {r : f.RootRatio D →ₛₗ[f.map.hom.toRingHom] B₀.rootModule D}
    (hP : f.RootSquaresTo tP (B₀.square P) (χ f P))
    (hPD : f.RootSquaresTo tPD (B₀.square PD) (χ f PD))
    (hr : ∀ p u, B₀.point.mul hs (tP p ⊗ₜ r u) = tPD (f.composeRatio hs p u)) :
    f.RootSquaresTo r (B₀.square D) (χ f D) := by
  let S := B₀.colourChain.chain.algebra
  obtain ⟨c, hc⟩ := hmul
  have := fun E => invertible_runDet B₀ E
  have hsq : ∀ x₁ y₁ x₂ y₂,
      B₀.square PD (B₀.point.mul hs (x₁ ⊗ₜ x₂) ⊗ₜ B₀.point.mul hs (y₁ ⊗ₜ y₂)) =
        c (B₀.square P (x₁ ⊗ₜ y₁) ⊗ₜ B₀.square D (x₂ ⊗ₜ y₂)) := fun x₁ y₁ x₂ y₂ =>
    (hc _ _ _).1 (B₀.point.square_mul hs x₁ y₁ x₂ y₂)
  have hcb : Function.Injective c :=
    injective_of_square_mul (μ := B₀.point.mul hs) (B₀.point.mul_bijective hs).2
      (a := B₀.square P) (b := B₀.square D) (e := B₀.square PD)
      (B₀.point.square_bijective PD).2 hsq
  intro u v w hw
  obtain ⟨Pr, -, hPr'⟩ := exists_productRatio f P
  obtain ⟨PrD, -, hPrD'⟩ := exists_productRatio f PD
  refine eq_of_square_tmul tP (span_of_rootSquaresTo hχ f hP) (a := B₀.square P)
    (B₀.point.square_bijective P).2 hcb fun a b => ?_
  refine (hsq _ _ _ _).symm.trans ((congrArg₂ (fun x y => B₀.square PD (x ⊗ₜ[S] y))
    (hr a u) (hr b v)).trans ((hPD _ _ _ (hPrD' _ _)).trans ?_))
  refine ((hc _ _ _).1 (isRunComposite_ratio hχ f hs (hPr' a b) hw (hPrD' _ _))).trans ?_
  exact congrArg c (congrArg (fun x => x ⊗ₜ[S] χ f D w) (hP a b _ (hPr' a b)).symm)

omit f

/-- **Roots given on the initial runs extend to all runs**, when all labels of the output are near
every run and composites of relative determinants are given by linear maps. -/
theorem exists_roots_of_initial (hχ : IsDetRatio χ) (f : CrossChain A.chain B₀.colourChain)
    (hnear : ∀ (D : RootSet B₀.colourChain.chain.operation) j,
      FactorisationOperation.Near _ D.labels j)
    (hmul : ∀ {D₁ D₂ D₃ : RootSet B₀.colourChain.chain.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃),
      ∃ c : B₀.colourChain.chain.RunDet D₁ ⊗[B₀.colourChain.chain.algebra]
          B₀.colourChain.chain.RunDet D₂ →ₗ[B₀.colourChain.chain.algebra]
            B₀.colourChain.chain.RunDet D₃,
        ∀ a₁ a₂ a₃, B₀.colourChain.chain.IsRunComposite h a₁ a₂ a₃ ↔ a₃ = c (a₁ ⊗ₜ a₂))
    (t : ∀ D, D.before.inputs = ∅ → f.RootRatio D →ₛₗ[f.map.hom.toRingHom] B₀.rootModule D)
    (ht : ∀ D hD, f.RootSquaresTo (t D hD) (B₀.square D) (χ f D)) :
    ∃ (r : ∀ D, f.RootRatio D →ₛₗ[f.map.hom.toRingHom] B₀.rootModule D)
      (_ : ∀ D, Submodule.span B₀.colourChain.chain.algebra (Set.range (r D)) = ⊤)
      (_ : ∀ D u v w, f.IsRatioProduct D u v w → B₀.square D (r D u ⊗ₜ r D v) = χ f D w)
      (_ : ∀ {D₁ D₂ D₃} (h : RootSet.IsSplit D₁ D₂ D₃) u₁ u₂,
        r D₃ (f.composeRatio h u₁ u₂) = B₀.point.mul h (r D₁ u₁ ⊗ₜ r D₂ u₂)),
      ∀ D hD, r D = t D hD := by
  classical
  choose P PD hs hP hPD using fun (D : RootSet B₀.colourChain.chain.operation)
    (hD : D.before.inputs ≠ ∅) => exists_initial_split D (Set.nonempty_iff_ne_empty.2 hD)
  choose q hq using fun D hD => exists_laterRoot f (hs D hD)
    (span_of_rootSquaresTo hχ f (ht _ (hP D hD))) (t _ (hPD D hD))
  let r : ∀ D, f.RootRatio D →ₛₗ[f.map.hom.toRingHom] B₀.rootModule D := fun D =>
    if hD : D.before.inputs = ∅ then t D hD else q D hD
  have hrt : ∀ D hD, r D = t D hD := fun D hD => dif_pos hD
  have hrq : ∀ D hD, r D = q D hD := fun D hD => dif_neg hD
  -- the law for an initial first part
  have hfirst : ∀ {X Y Z : RootSet B₀.colourChain.chain.operation} (h : RootSet.IsSplit X Y Z)
      (hX : X.before.inputs = ∅) (hZ : Z.before.inputs = ∅) (a : f.RootRatio X)
      (b : f.RootRatio Y),
      B₀.point.mul h (t X hX a ⊗ₜ r Y b) = t Z hZ (f.composeRatio h a b) := by
    intro X Y Z h hX hZ a b
    have hY : Y.before.inputs = X.carrier := (carrier_eq_of_split hnear h hX).2
    have hY' : Y.before.inputs ≠ ∅ := hY ▸ X.nonempty.ne_empty
    obtain rfl : X = P Y hY' :=
      RootSet.ext (hY.symm.trans (carrier_eq_of_split hnear (hs Y hY') (hP Y hY')).2)
    obtain rfl : Z = PD Y hY' := RootSet.ext (h.union_eq.symm.trans (hs Y hY').union_eq)
    rw [hrq Y hY']
    exact hq Y hY' a b
  have hsquare : ∀ D, f.RootSquaresTo (r D) (B₀.square D) (χ f D) := fun D => by
    by_cases hD : D.before.inputs = ∅
    · rw [hrt D hD]
      exact ht D hD
    · rw [hrq D hD]
      exact rootSquaresTo_of_mul f hχ (hs D hD) (hmul _) (ht _ _) (ht _ _) (hq D hD)
  refine ⟨r, fun D => span_of_rootSquaresTo hχ f (hsquare D), hsquare,
    fun {X Y Z} h u v => ?_, hrt⟩
  by_cases hX : X.before.inputs = ∅
  · have hZ : Z.before.inputs = ∅ := (carrier_eq_of_split hnear h hX).1
    rw [hrt X hX, hrt Z hZ]
    exact (hfirst h hX hZ u v).symm
  obtain ⟨Q, QZ, hQ, hQ₀, hQZ⟩ := exists_initial_split Z
    (Set.nonempty_iff_ne_empty.2 ((before_inputs_of_split hnear h).1 ▸ hX))
  obtain ⟨Q', QX, hQ', hQ₀', hQX⟩ := exists_initial_split X (Set.nonempty_iff_ne_empty.2 hX)
  obtain rfl : Q = Q' := RootSet.ext ((carrier_eq_of_split hnear hQ hQ₀).2.symm.trans
    ((before_inputs_of_split hnear h).1.symm.trans (carrier_eq_of_split hnear hQ' hQ₀').2))
  have hlast : RootSet.IsSplit QX Y QZ := by
    refine ⟨by rw [← hQ'.union_eq, ← hQ.union_eq, ← h.union_eq, Set.union_assoc],
      Set.disjoint_left.2 fun a ha hy => ?_, fun {a b} ha hb hba => ?_⟩
    · rcases hQ'.mem_or_mem ha with ha | ha
      · exact Set.disjoint_left.1 hQ.disjoint ha (h.subset_right hy)
      · exact Set.disjoint_left.1 h.disjoint ha hy
    · rcases hQ'.mem_or_mem ha with ha | ha
      · exact hQ.not_precedes ha (h.subset_right hb) hba
      · exact h.not_precedes ha hb hba
  refine eq_of_mul_left hQ (t Q hQ₀) (span_of_rootSquaresTo hχ f (ht Q hQ₀)) fun p => ?_
  rw [← B₀.point.mul_mul hQ' hlast h hQ (t Q hQ₀ p) (r X u) (r Y v), hfirst hQ hQ₀ hQZ,
    hfirst hQ' hQ₀ hQX, hfirst hlast hQX hQZ, composeRatio_assoc f hQ' hlast h hQ p u v]

end LanglandsTheory.SegalSquare

end
