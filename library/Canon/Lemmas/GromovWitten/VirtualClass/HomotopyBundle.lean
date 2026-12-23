/-
Homotopy quotients of complex vector bundles over orbifolds.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Slice
import Canon.FurtherNotions.ChernClass

/-!
# Homotopy quotients of vector bundles

Let the multiplicative group act on the base and on the total space of a complex vector bundle over
an orbifold, linearly on the fibres.  The homotopy quotients then form a complex vector bundle, whose
Chern classes are the equivariant Chern classes of the bundle.

## Main definitions

* `GromovWitten.VirtualClass.scalarAction`: the numbers act on the homotopy quotient of the total
  space.
* `GromovWitten.VirtualClass.quotientProj`: the projection of the homotopy quotients.

## Main result

* `GromovWitten.VirtualClass.isComplexOrbibundle_quotientProj`.
-/

open Set AlgebraicTopology StableMappingClass.Recon

noncomputable section

namespace GromovWitten.VirtualClass

attribute [local instance] nonzeroSeqAction

section Slice

variable {V W B A H U : Type} [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace B]
  [TopologicalSpace A] [TopologicalSpace H] [TopologicalSpace U] [MulAction ℂ V] [MulAction ℂ W]
  {r : ℕ} {p : C(V, B)} {q : C(W, A)} {φ : C(U, B)} {ψ : C(U × (Fin r → ℂ), V)}

/-- A chart of the bundle times a space, in a bundle that contains the product of the bundle with
this space. -/
def totalChart (i : C(V × H, W)) (ψ : C(U × (Fin r → ℂ), V)) : C((U × H) × (Fin r → ℂ), W) :=
  i.comp ⟨fun x => (ψ (x.1.1, x.2), x.1.2), by fun_prop⟩

/-- A chart of a bundle times a space is a chart of every bundle that contains the product as an open
part. -/
theorem isOrbibundleChart_totalChart {i : C(V × H, W)} {j : C(B × H, A)} (hi : IsOpenMap i)
    (hi' : i.toFun.Injective) (hj : IsOpenMap j) (hj' : j.toFun.Injective)
    (hs : ∀ (a : ℂ) x h, i (a • x, h) = a • i (x, h)) (hq : ∀ x h, q (i (x, h)) = j (p x, h))
    (hr : ∀ w b h, q w = j (b, h) → ∃ x, i (x, h) = w) (h : IsOrbibundleChart p φ ψ) :
    IsOrbibundleChart q (j.comp (φ.prodMap (.id H))) (totalChart i ψ) := by
  obtain ⟨hφ, hψ, hrψ, hpr, hsψ, G, _, _, _, _, ρ, hU, hV⟩ := h
  let _ : MulAction G (U × H) :=
    { smul g x := (g • x.1, x.2)
      one_smul x := Prod.ext (one_smul G x.1) rfl
      mul_smul g g' x := Prod.ext (mul_smul g g' x.1) rfl }
  let e : (U × H) × (Fin r → ℂ) ≃ₜ (U × (Fin r → ℂ)) × H :=
    { toFun x := ((x.1.1, x.2), x.1.2)
      invFun x := ((x.1.1, x.2), x.1.2)
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨hj.comp (hφ.prodMap .id), hi.comp ((hψ.prodMap .id).comp e.isOpenMap),
    Subset.antisymm ?_ fun y hy => ?_, fun x y => (hq _ _).trans (congrArg (fun b => j (b, x.2))
      (hpr x.1 y)), fun a x y => (congrArg (fun v => i (v, x.2)) (hsψ a x.1 y)).trans (hs _ _ _),
    G, inferInstance, inferInstance, inferInstance,
    ⟨fun g => ((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd⟩, ρ,
    fun x y => ?_, fun x y a b => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨x.1, (congrArg (fun b => j (b, x.1.2)) (hpr x.1.1 x.2)).symm.trans (hq _ _).symm⟩
  · obtain ⟨x, hx⟩ := hy
    obtain ⟨v, rfl⟩ := hr y _ _ hx.symm
    obtain ⟨⟨u, y⟩, rfl⟩ := hrψ.symm.subset (mem_range.2
      ⟨x.1, (Prod.ext_iff.1 (hj' ((hq v x.2).symm.trans hx.symm))).1.symm⟩)
    exact ⟨((u, x.2), y), rfl⟩
  · refine hj'.eq_iff.trans (Prod.ext_iff.trans ((and_congr_left fun _ => hU x.1 y.1).trans ?_))
    exact ⟨fun ⟨⟨g, h1⟩, h2⟩ => ⟨g, Prod.ext h1 h2⟩,
      fun ⟨g, h⟩ => ⟨⟨g, congrArg Prod.fst h⟩, (Prod.ext_iff.1 h).2⟩⟩
  · refine hi'.eq_iff.trans (Prod.ext_iff.trans ((and_congr_left fun _ => hV x.1 y.1 a b).trans ?_))
    exact ⟨fun ⟨⟨g, h1, h3⟩, h2⟩ => ⟨g, Prod.ext h1 h2, h3⟩,
      fun ⟨g, h, h3⟩ => ⟨⟨g, congrArg Prod.fst h, h3⟩, (Prod.ext_iff.1 h).2⟩⟩

end Slice

variable {V B : Type} [TopologicalSpace V] [TopologicalSpace B] [MulAction (Unit → ℂˣ) V]
  [MulAction (Unit → ℂˣ) B] [ContinuousSMul (Unit → ℂˣ) V] [ContinuousSMul (Unit → ℂˣ) B]
  [MulAction ℂ V]

variable (V) in
omit [TopologicalSpace V] [ContinuousSMul (Unit → ℂˣ) V] in
/-- The numbers act on the homotopy quotient of a total space. -/
@[reducible]
def scalarAction [SMulCommClass (Unit → ℂˣ) ℂ V] : MulAction ℂ (HomotopyQuotient Unit V) where
  smul a := Quotient.map (fun x : V × (Unit → NonzeroSeq) => (a • x.1, x.2)) fun x y ⟨t, h⟩ => by
    refine ⟨t, ?_⟩
    rw [← h]
    exact Prod.ext (smul_comm t.1 a y.1) rfl
  one_smul := Quotient.ind fun x => congrArg (Quotient.mk _) (Prod.ext (one_smul ℂ x.1) rfl)
  mul_smul a b :=
    Quotient.ind fun x => congrArg (Quotient.mk _) (Prod.ext (mul_smul a b x.1) rfl)

/-- The projection of the homotopy quotients. -/
def quotientProj (p : C(V, B)) (hp : ∀ (t : Unit → ℂˣ) x, p (t • x) = t • p x) :
    C(HomotopyQuotient Unit V, HomotopyQuotient Unit B) :=
  homotopyQuotientMap id p hp

section

variable {p : C(V, B)} (hp : ∀ (t : Unit → ℂˣ) x, p (t • x) = t • p x)

omit [MulAction ℂ V] in
@[simp]
theorem quotientProj_sliceMap (k : ℕ) (x : V) (h : Hyperplane k) :
    quotientProj p hp (sliceMap V k (x, h)) = sliceMap B k (p x, h) :=
  rfl

variable [SMulCommClass (Unit → ℂˣ) ℂ V] {r : ℕ}

/-- **The homotopy quotients of a complex vector bundle** form a complex vector bundle, when the
group acts linearly on the fibres, in the charts of the bundle. -/
theorem isComplexOrbibundle_quotientProj {U : B → Type} [∀ b, TopologicalSpace (U b)]
    {φ : ∀ b, C(U b, B)} {ψ : ∀ b, C(U b × (Fin r → ℂ), V)}
    (h : ∀ b, T2Space (U b) ∧ b ∈ range (φ b) ∧ IsOrbibundleChart p (φ b) (ψ b))
    (hA : ∀ (t : Unit → ℂˣ) b b' u u', t • φ b u = φ b' u' →
      ∃ A : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ), ∀ y, t • ψ b (u, y) = ψ b' (u', A y)) :
    let _ := scalarAction V
    IsComplexOrbibundle (quotientProj p hp) r := by
  intro _
  choose k q hq using exists_sliceMap (P := B)
  refine ⟨fun z => U (q z).1 × Hyperplane (k z), fun _ => inferInstance,
    fun z => (sliceMap B (k z)).comp ((φ (q z).1).prodMap (.id _)),
    fun z => totalChart (sliceMap V (k z)) (ψ (q z).1), fun z => ?_, fun z z' x x' hx => ?_⟩
  · obtain ⟨_, ⟨u, hu⟩, hc⟩ := h (q z).1
    refine ⟨inferInstance, ⟨(u, (q z).2), (congrArg (fun b => sliceMap B (k z) (b, (q z).2))
      hu).trans (hq z)⟩, isOrbibundleChart_totalChart (isOpenMap_sliceMap _) (injective_sliceMap _)
        (isOpenMap_sliceMap _) (injective_sliceMap _) (fun _ _ _ => rfl) (fun _ _ => rfl)
          (fun w b n hw => ?_) hc⟩
    obtain ⟨⟨v, f⟩, rfl⟩ := Quotient.mk_surjective w
    obtain ⟨t, ht⟩ := toOrbitSpace_eq_iff.1 hw.symm
    have h2 : t.1 • f = fun _ => hyperplaneSeq n := congrArg Prod.snd ht
    exact ⟨t.1 • v, toOrbitSpace_eq_iff.2 ⟨t, Prod.ext rfl h2⟩⟩
  · obtain ⟨t, h1, h2⟩ := sliceMap_eq_iff.1 hx
    obtain ⟨A, hA⟩ := hA _ _ _ _ _ h1
    exact ⟨A, fun y => sliceMap_eq_iff.2 ⟨t, hA y, h2⟩⟩

end

end GromovWitten.VirtualClass
