import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Factor
import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.RootExtension

/-!
# A root after a run and the root of the run of all steps

A root at the cut before a run and the root of the run give one at the cut after it whose ratio
with the first is that of the run.  And when a map of chains on discs takes a run to one whose
ratios of roots are given, the ratios of the run itself go to its root compatibly with them.

## Main results

* `LanglandsTheory.SegalSquare.exists_root_after`
* `LanglandsTheory.SegalSquare.exists_root_under`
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

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S}

/-- A semilinear map through a bijective one is another one followed by it. -/
theorem exists_semilinear_lift {T : Type u} [CommRing T] {τ : S →+* T} {ν : R →+* T}
    (hν : ∀ r, ν r = τ (σ r)) {M N N' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module S N] [AddCommGroup N'] [Module T N'] {φ : N →ₛₗ[τ] N'} (hφ : Function.Bijective φ)
    (g : M →ₛₗ[ν] N') : ∃ t : M →ₛₗ[σ] N, ∀ x, φ (t x) = g x := by
  choose t ht using fun x => hφ.2 (g x)
  exact ⟨{ toFun := t
           map_add' := fun x y => hφ.1 (by rw [map_add φ, ht, ht, ht, map_add])
           map_smul' := fun r x => hφ.1 (by rw [map_smulₛₗ φ, ht, ht, map_smulₛₗ g, hν]) }, ht⟩

/-- **A root after given one by a root of the ratio.** -/
theorem exists_root_after (hσ : Function.Bijective σ) (N₁ : ModuleCat.{u} R)
    [Module.Invertible R N₁] {L₁ L₂ : Type u} [AddCommGroup L₁] [Module R L₁]
    [Module.Invertible R L₁] [AddCommGroup L₂] [Module R L₂] (s₁ : N₁ →ₗ[R] N₁ →ₗ[R] L₁)
    (hs₁ : Function.Surjective (TensorProduct.lift s₁)) (N : ModuleCat.{u} S)
    [Module.Invertible S N] {Q : Type u} [AddCommGroup Q] [Module S Q] (sq : N ⊗[S] N →ₗ[S] Q)
    (hsq : Function.Surjective sq) (χ : (L₁ →ₗ[R] L₂) →ₛₗ[σ] Q) (hχ : Function.Bijective χ) :
    ∃ (N₂ : ModuleCat.{u} R) (_ : Module.Invertible R N₂) (s₂ : N₂ →ₗ[R] N₂ →ₗ[R] L₂)
      (_ : Function.Surjective (TensorProduct.lift s₂)) (t : (N₁ →ₗ[R] N₂) →ₛₗ[σ] N),
      ∀ u v w, (∀ x y, w (s₁ x y) = s₂ (u x) (v y)) → sq (t u ⊗ₜ t v) = χ w := by
  let e := (RingEquiv.ofBijective σ hσ).symm
  obtain ⟨M, j, hM, hj⟩ := exists_baseChange_line e.toRingHom N
  have hjb : Function.Bijective j := bijective_of_span_range e.bijective j hj
  obtain ⟨i, hi⟩ := exists_semilinear_lift (σ := σ) (τ := e.toRingHom) (ν := RingHom.id R)
    (fun r => ((RingEquiv.ofBijective σ hσ).symm_apply_apply r).symm) hjb (LinearMap.id : M →ₗ[R] M)
  have hib : Function.Surjective i := fun z => ⟨j z, hjb.1 (hi (j z))⟩
  obtain ⟨W, hW⟩ := exists_semilinear_lift (σ := RingHom.id R) (τ := σ) (ν := σ) (fun _ => rfl) hχ
    (sq.comp (TensorProduct.map i i))
  have hWs : Function.Surjective W := fun w => by
    obtain ⟨t, ht⟩ := hsq (χ w)
    obtain ⟨t', rfl⟩ : ∃ t', TensorProduct.map i i t' = t := by
      clear ht
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, map_zero _⟩
      | add a b ha hb =>
        obtain ⟨a', rfl⟩ := ha
        obtain ⟨b', rfl⟩ := hb
        exact ⟨a' + b', map_add _ a' b'⟩
      | tmul x y =>
        obtain ⟨x', rfl⟩ := hib x
        obtain ⟨y', rfl⟩ := hib y
        exact ⟨x' ⊗ₜ y', TensorProduct.map_tmul _ _ _ _⟩
    exact ⟨t', hχ.1 ((hW t').trans ht)⟩
  let ev : L₁ ⊗[R] (L₁ →ₗ[R] L₂) →ₗ[R] L₂ := TensorProduct.lift LinearMap.applyₗ
  have hev : Function.Surjective ev := fun z => by
    obtain ⟨n, ξ, l, hl⟩ := exists_sum_dual_eq_one R L₁
    refine ⟨∑ i, l i ⊗ₜ (ξ i).smulRight z, ?_⟩
    simp [ev, ← Finset.sum_smul, hl]
  let G : (N₁ ⊗[R] M) ⊗[R] (N₁ ⊗[R] M) →ₗ[R] L₂ := ev ∘ₗ
    TensorProduct.map (TensorProduct.lift s₁) W ∘ₗ
      (TensorProduct.tensorTensorTensorComm R N₁ M N₁ M).toLinearMap
  let s₂ := TensorProduct.curry G
  have hs₂ : TensorProduct.lift s₂ = G := TensorProduct.ext' fun _ _ => rfl
  let K := LinearEquiv.ofBijective _ (bijective_mk_flip R N₁ M)
  refine ⟨ModuleCat.of R (N₁ ⊗[R] M), inferInstanceAs (Module.Invertible R (N₁ ⊗[R] M)), s₂,
    hs₂ ▸ hev.comp ((TensorProduct.map_surjective hs₁ hWs).comp
      (TensorProduct.tensorTensorTensorComm R N₁ M N₁ M).surjective),
    compSemilinear (σ := RingHom.id R) (fun _ => rfl) i K.symm.toLinearMap,
    fun u v w hw => ?_⟩
  obtain ⟨a, rfl⟩ := K.surjective u
  obtain ⟨b, rfl⟩ := K.surjective v
  have ht : w = W (a ⊗ₜ b) := LinearMap.ext fun z => by
    obtain ⟨p, rfl⟩ := hs₁ z
    induction p using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul x y =>
      refine (congrArg w (TensorProduct.lift.tmul x y)).trans ((hw x y).trans ?_)
      simp [K, s₂, G, ev]
  change sq (i (K.symm (K a)) ⊗ₜ i (K.symm (K b))) = χ w
  rw [K.symm_apply_apply, K.symm_apply_apply, ht, hW]
  rfl

end Lines

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
  {A : RootedGlobalChain.{u, w} L} {B₀ E₀ : RootedColourChain.{u, w} k H X}

omit [Algebra.FiniteType k H] in
/-- Maps of lines at equal cuts correspond to those carried along the identity. -/
theorem carries_bijective {c c' d d' : GlobalCut A.chain.operation} (e : c = c') (e' : d = d')
    (hc : c.1 ≤ c'.1.lift (GlobalChain.Hom.id A.chain).operation)
    (hd : d.1 ≤ d'.1.lift (GlobalChain.Hom.id A.chain).operation) :
    (∀ a : A.lineModule c →ₗ[A.chain.algebra] A.lineModule d,
      ∃ a' : A.lineModule c' →ₗ[A.chain.algebra] A.lineModule d',
        L.Carries (GlobalChain.cutMap (GlobalChain.Hom.id A.chain) hc)
          (GlobalChain.cutMap (GlobalChain.Hom.id A.chain) hd) a a') ∧
      ∀ (a b : A.lineModule c →ₗ[A.chain.algebra] A.lineModule d)
        (a' : A.lineModule c' →ₗ[A.chain.algebra] A.lineModule d'),
        L.Carries (GlobalChain.cutMap (GlobalChain.Hom.id A.chain) hc)
            (GlobalChain.cutMap (GlobalChain.Hom.id A.chain) hd) a a' →
          L.Carries (GlobalChain.cutMap (GlobalChain.Hom.id A.chain) hc)
              (GlobalChain.cutMap (GlobalChain.Hom.id A.chain) hd) b a' → a = b := by
  subst e e'
  have key : ∀ {c : GlobalCut A.chain.operation}
      (h : c.1 ≤ c.1.lift (GlobalChain.Hom.id A.chain).operation) (z : A.lineModule c),
      L.map (GlobalChain.cutMap (GlobalChain.Hom.id A.chain) h) z = z := fun h z => by
    rw [GlobalChain.cutMap_id]
    exact L.map_id _ _
  refine ⟨fun a => ⟨a, fun z => ?_⟩, fun a b a' ha hb => LinearMap.ext fun z => ?_⟩
  · exact (congrArg a (key hc z)).trans (key hd _).symm
  · exact (key hd (a z)).symm.trans (((ha z).symm.trans (hb z)).trans (key hd (b z)))

/-- **The ratios of a run go to its root compatibly with given ones of the run below it.** -/
theorem exists_root_under (hχ : IsDetRatio χ) (f : CrossChain A.chain B₀.colourChain)
    (hσ : Function.Bijective f.map.hom.toRingHom) (qc : B₀ ⟶ E₀)
    (hτ : Function.Bijective
      (ChainPoint.Hom.map (RootedColourChain.Hom.colourChain qc).chain).hom.toRingHom)
    (x : RootedCrossChain χ A E₀)
    (hx : x.chain = f.postcomp (RootedColourChain.Hom.colourChain qc))
    {D₀ : RootSet B₀.colourChain.chain.operation} {D₁ : RootSet E₀.colourChain.chain.operation}
    (hD : RootSet.IsComap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain qc).chain) D₀ D₁) :
    ∃ t : f.RootRatio D₀ →ₛₗ[f.map.hom.toRingHom] B₀.rootModule D₀,
      f.RootSquaresTo t (B₀.square D₀) (χ f D₀) ∧
      ∀ r h₁ h₂ h₃, r D₀ = t → (∀ D : RootSet E₀.colourChain.chain.operation, D = D₁) →
        (⟨f, r, h₁, h₂, h₃, hχ⟩ : RootedCrossChain χ A B₀).postcomp hχ qc = x := by
  obtain ⟨c, rx, hx₁, hx₂, hx₃⟩ := x
  dsimp only at hx
  subst hx
  let h := RootedColourChain.Hom.colourChain qc
  let φ := RootedChainPoint.Hom.root (RootedColourChain.Hom.point qc) hD
  have hφ : Function.Bijective φ :=
    bijective_of_span_range (M := B₀.rootModule D₀) (N := E₀.rootModule D₁) hτ φ
      (RootedChainPoint.Hom.span_root (RootedColourChain.Hom.point qc) hD)
  let E := LinearEquiv.ofBijective (f.pullRatio h hD) (bijective_pullRatio f h hD)
  let back : f.RootRatio D₀ →ₗ[A.chain.algebra] (f.postcomp h).RootRatio D₁ :=
    E.symm.toLinearMap
  have hback : ∀ u, f.pullRatio h hD (back u) = u := E.apply_symm_apply
  have hback' : ∀ u, back (f.pullRatio h hD u) = u := E.symm_apply_apply
  obtain ⟨t, ht⟩ := exists_semilinear_lift (σ := f.map.hom.toRingHom) (φ := φ) (fun _ => rfl) hφ
    (compSemilinear (σ := RingHom.id A.chain.algebra) (fun _ => rfl) (rx D₁) back)
  refine ⟨t, fun u v w hw => ?_, fun r _ _ _ hr hone => ?_⟩
  · obtain ⟨w', hw'⟩ := exists_isRatioProduct (f.postcomp h) D₁ (back u) (back v)
    obtain ⟨w₂, hw₂, hc₂⟩ := f.exists_isRatioProduct_postcomp h hD hw'
    rw [hback, hback] at hw₂
    obtain rfl : w₂ = w := LinearMap.ext fun z => by
      obtain ⟨p, rfl⟩ := A.square_surjective (f.cutBefore D₀) z
      induction p using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add p q hp hq => simp only [map_add, hp, hq]
      | tmul p q =>
        rw [TensorProduct.lift.tmul]
        exact (hw₂ p q).trans (hw p q).symm
    have := invertible_runDet B₀ D₀
    have := invertible_runDet E₀ D₁
    have : Module.Invertible A.chain.algebra (f.LineRatio L D₀.before D₀.after rfl rfl) :=
      invertible_linearMap (M := A.lineModule (f.cutBefore D₀))
        (M' := A.lineModule (f.cutAfter D₀))
    have : Module.Invertible A.chain.algebra
        ((f.postcomp h).LineRatio L D₁.before D₁.after rfl rfl) :=
      invertible_linearMap (M := A.lineModule ((f.postcomp h).cutBefore D₁))
        (M' := A.lineModule ((f.postcomp h).cutAfter D₁))
    have hb := bijective_of_span_range hσ (χ f D₀) (hχ.span_range f D₀)
    have hν : Function.Bijective (f.postcomp h).map.hom.toRingHom := hτ.comp hσ
    have hb' := bijective_of_span_range hν (χ (f.postcomp h) D₁)
      (hχ.span_range (f.postcomp h) D₁)
    obtain ⟨w₃, hw₃⟩ := hb.2 (B₀.square D₀ (t u ⊗ₜ t v))
    obtain ⟨hex, huniq⟩ := carries_bijective (A := A) (f.cutBefore_postcomp h hD)
      (f.cutAfter_postcomp h hD)
      ((congrArg Subtype.val (f.cutBefore_postcomp h hD)).le.trans (GlobalNode.lift_id _).ge)
      ((congrArg Subtype.val (f.cutAfter_postcomp h hD)).le.trans (GlobalNode.lift_id _).ge)
    obtain ⟨w₃', hc₃⟩ := hex w₃
    have hpush : ChainPoint.IsRunPushed h.chain hD (χ f D₀ w₃)
        (χ (f.postcomp h) D₁ w') := by
      rw [hw₃, ← hx₂ D₁ (back u) (back v) w' hw']
      exact (congrArg₂ (fun p q => ChainPoint.IsRunPushed _ hD _ (E₀.square D₁ (p ⊗ₜ q))) (ht u)
        (ht v)).mp
        (RootedChainPoint.Hom.root_square (RootedColourChain.Hom.point qc) hD (t u) (t v))
    obtain rfl : w' = w₃' := hb'.1 ((hχ.postcomp f h hD w₃ w₃' hc₃ _).1 hpush)
    rw [← hw₃, huniq w₃ w₂ w' hc₃ hc₂]
  · refine postcomp_eq_of_root ⟨f, r, _, _, _, hχ⟩ hχ qc fun D u => ?_
    obtain rfl := hone D
    obtain rfl := hD.eq_comap
    refine Eq.trans ?_ ((ht _).trans (congrArg (rx D) (hback' u)))
    exact congrArg φ (LinearMap.congr_fun hr _)

end LanglandsTheory.SegalSquare

end
