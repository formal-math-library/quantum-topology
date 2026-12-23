/-
The maps of cobordisms in a unitary theory given by vectors are monoidal, symmetric and unitary.
-/
import Canon.Bordism.UnitaryTQFT3
import Canon.Lemmas.Bordism.UnitaryTQFT3.BordismMaps
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The maps of cobordisms in a unitary theory form a symmetric monoidal projective functor

`BordismB.UnitaryTQFT3.bordismMap` gives every cobordism a linear map, functorially up to a phase.
We show that these maps respect the rest of the structure, each law up to one phase: a disjoint
union of cobordisms has the tensor product of the maps, the associator and the right unitor of
the bordism category have the regrouping of three factors and the multiplication by a number, the
braiding exchanges two factors, and the cobordism with the opposite orientation has the adjoint
map.  So the vectors of a theory give back the symmetric monoidal projective functor, with values
in Hilbert spaces and unitary.

## Main results

* `FurtherTheory.bordismMap_tensorHom`, `FurtherTheory.bordismMap_associator`,
  `FurtherTheory.bordismMap_rightUnitor`: the monoidal laws.
* `FurtherTheory.bordismMap_braiding`: the symmetry.
* `FurtherTheory.bordismMap_reverse`: the adjoint.
-/

open CategoryTheory MonoidalCategory BordismB BordismB.ClosedOrientedManifold
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FurtherTheory

variable (T : UnitaryTQFT3) {M N P A B A' B' : ClosedOrientedManifold 2}

/-- A complex number of modulus one is not zero. -/
theorem phase_ne_zero {c : ℂ} (hc : ‖c‖ = 1) : c ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [hc]; exact one_ne_zero)

/-- The antiunitary map of the orientation reversal turns inner products round. -/
theorem inner_conj_map (x y : T.H M) :
    inner ℂ (T.conj M x) (T.conj M y) = inner ℂ y x := by
  have hre : ∀ u v : T.H M, (inner ℂ (T.conj M u) (T.conj M v)).re = (inner ℂ u v).re := by
    intro u v
    have h := norm_add_sq (𝕜 := ℂ) (T.conj M u) (T.conj M v)
    rw [← map_add, (T.conj M).norm_map, (T.conj M).norm_map, (T.conj M).norm_map,
      norm_add_sq (𝕜 := ℂ) u v] at h
    simpa using h.symm
  refine Complex.ext ((hre x y).trans (inner_re_symm (𝕜 := ℂ) x y)) ?_
  have h := hre x (Complex.I • y)
  rw [map_smulₛₗ, inner_smul_right, inner_smul_right] at h
  simp at h
  rw [h, ← inner_conj_symm x y, Complex.conj_im]
  simp

/-- If `U f` carries `a` to `b` and `U g` carries `b` to `c`, then `U (g ∘ f)` carries `a` to `c`,
up to phases. -/
theorem eqUpToPhase_U_trans {α : Type*} {f : SurfaceDiffeo M N}
    {hf : M.orientation.Preserves N.orientation f} {g : SurfaceDiffeo N P}
    {hg : N.orientation.Preserves P.orientation g} {a : α → T.H M} {b : α → T.H N}
    {c : α → T.H P} (h : EqUpToPhase (fun p => T.U f hf (a p)) b)
    (h' : EqUpToPhase (fun p => T.U g hg (b p)) c) :
    EqUpToPhase (fun p => T.U (f.trans g) (preserves_trans hf hg) (a p)) c := by
  obtain ⟨k, hk, hk'⟩ := T.U_trans f hf g hg
  obtain ⟨u, hu, hu'⟩ := h
  obtain ⟨v, hv, hv'⟩ := h'
  refine ⟨k * u * v, by simp [hk, hu, hv], funext fun p => ?_⟩
  have h1 : T.U f hf (a p) = u • b p := congrFun hu' p
  have h2 : T.U g hg (b p) = v • c p := congrFun hv' p
  have h3 : T.U (f.trans g) (preserves_trans hf hg) (a p) = k • T.U g hg (T.U f hf (a p)) :=
    congrFun hk' (a p)
  change T.U (f.trans g) (preserves_trans hf hg) (a p) = (k * u * v) • c p
  rw [h3, h1, map_smul, h2, smul_smul, smul_smul, mul_assoc]

/-- The unitary map of an identity diffeomorphism carries everything to itself, up to one
phase. -/
theorem eqUpToPhase_U_refl {α : Type*} (a : α → T.H M) :
    EqUpToPhase (fun p => T.U (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) (a p)) a :=
  let ⟨c, hc, h⟩ := T.exists_U_refl M
  ⟨c, hc, funext fun p => h (a p)⟩

/-- If `U f` carries `a` to `b`, then the map of the inverse diffeomorphism carries `b` to `a`, up
to phases. -/
theorem eqUpToPhase_U_symm {α : Type*} {f : SurfaceDiffeo M N}
    {hf : M.orientation.Preserves N.orientation f} {a : α → T.H M} {b : α → T.H N}
    (h : EqUpToPhase (fun p => T.U f hf (a p)) b) :
    EqUpToPhase (fun p => T.U f.symm (preserves_symm f hf) (b p)) a := by
  obtain ⟨k, hk, hk'⟩ := T.U_trans f hf f.symm (preserves_symm f hf)
  obtain ⟨u, hu, hu'⟩ := h
  obtain ⟨e, he, he'⟩ := T.exists_U_refl M
  simp only [Diffeomorph.self_trans_symm] at hk'
  refine ⟨(k * u)⁻¹ * e, by simp [hk, hu, he], funext fun p => ?_⟩
  have h1 : T.U f hf (a p) = u • b p := congrFun hu' p
  have h3 : T.U (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) (a p) =
      k • T.U f.symm (preserves_symm f hf) (T.U f hf (a p)) := congrFun hk' (a p)
  rw [he', h1, map_smul, smul_smul] at h3
  change T.U f.symm (preserves_symm f hf) (b p) = ((k * u)⁻¹ * e) • a p
  rw [mul_smul, h3, inv_smul_smul₀ (mul_ne_zero (phase_ne_zero hk) (phase_ne_zero hu))]

/-- A disjoint union of diffeomorphisms acts on two factors separately, up to phases. -/
theorem eqUpToPhase_U_sumCongr {α : Type*} {f : SurfaceDiffeo M N}
    {hf : M.orientation.Preserves N.orientation f} {g : SurfaceDiffeo A B}
    {hg : A.orientation.Preserves B.orientation g} {a : α → T.H M} {b : α → T.H N}
    {c : α → T.H A} {d : α → T.H B} (h : EqUpToPhase (fun p => T.U f hf (a p)) b)
    (h' : EqUpToPhase (fun p => T.U g hg (c p)) d) :
    EqUpToPhase
      (fun p => T.U (sumCongr f g) (preserves_sumCongr hf hg) (T.tensor M A (a p ⊗ₜ[ℂ] c p)))
      (fun p => T.tensor N B (b p ⊗ₜ[ℂ] d p)) := by
  obtain ⟨k, hk, hk'⟩ := T.U_sumCongr f hf g hg
  obtain ⟨u, hu, hu'⟩ := h
  obtain ⟨v, hv, hv'⟩ := h'
  refine ⟨k * u * v, by simp [hk, hu, hv], funext fun p => ?_⟩
  have h1 : T.U f hf (a p) = u • b p := congrFun hu' p
  have h2 : T.U g hg (c p) = v • d p := congrFun hv' p
  have h3 : T.U (sumCongr f g) (preserves_sumCongr hf hg) (T.tensor M A (a p ⊗ₜ[ℂ] c p)) =
      k • T.tensor N B (T.U f hf (a p) ⊗ₜ[ℂ] T.U g hg (c p)) := congrFun hk' (a p, c p)
  change _ = (k * u * v) • T.tensor N B (b p ⊗ₜ[ℂ] d p)
  rw [h3, h1, h2, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
    smul_smul, smul_smul]

/-- The regrouping diffeomorphism acts on three factors by regrouping, up to one phase. -/
theorem eqUpToPhase_U_sumAssoc {α : Type*} (a : α → T.H M) (b : α → T.H N) (c : α → T.H P) :
    EqUpToPhase
      (fun p => T.U (sumAssoc M N P) (preserves_sumAssoc M N P)
        (T.tensor (M.sum N) P (T.tensor M N (a p ⊗ₜ[ℂ] b p) ⊗ₜ[ℂ] c p)))
      (fun p => T.tensor M (N.sum P) (a p ⊗ₜ[ℂ] T.tensor N P (b p ⊗ₜ[ℂ] c p))) :=
  let ⟨k, hk, h⟩ := T.U_sumAssoc M N P
  ⟨k, hk, funext fun p => congrFun h (a p, b p, c p)⟩

/-- The exchanging diffeomorphism acts on two factors by exchanging them, up to one phase. -/
theorem eqUpToPhase_U_sumComm {α : Type*} (a : α → T.H M) (b : α → T.H N) :
    EqUpToPhase
      (fun p => T.U (sumComm M N) (preserves_sumComm M N) (T.tensor M N (a p ⊗ₜ[ℂ] b p)))
      (fun p => T.tensor N M (b p ⊗ₜ[ℂ] a p)) :=
  let ⟨k, hk, h⟩ := T.U_sumComm M N
  ⟨k, hk, funext fun p => congrFun h (a p, b p)⟩

/-- **Exchange of the middle factors.**  The diffeomorphism `(M ⊔ N) ⊔ (A ⊔ B) → (M ⊔ A) ⊔ (N ⊔ B)`
that exchanges the two middle parts exchanges the two middle factors, up to one phase. -/
theorem exists_U_exchange {α : Type*} (a : α → T.H M) (b : α → T.H N) (c : α → T.H A)
    (d : α → T.H B) :
    ∃ (f : SurfaceDiffeo ((M.sum N).sum (A.sum B)) ((M.sum A).sum (N.sum B)))
      (hf : ((M.sum N).sum (A.sum B)).orientation.Preserves
        ((M.sum A).sum (N.sum B)).orientation f),
      (∀ x, f x = Equiv.sumSumSumComm M.carrier N.carrier A.carrier B.carrier x) ∧
      EqUpToPhase
        (fun p => T.U f hf (T.tensor (M.sum N) (A.sum B)
          (T.tensor M N (a p ⊗ₜ[ℂ] b p) ⊗ₜ[ℂ] T.tensor A B (c p ⊗ₜ[ℂ] d p))))
        (fun p => T.tensor (M.sum A) (N.sum B)
          (T.tensor M A (a p ⊗ₜ[ℂ] c p) ⊗ₜ[ℂ] T.tensor N B (b p ⊗ₜ[ℂ] d p))) := by
  have inner := eqUpToPhase_U_trans T
    (eqUpToPhase_U_symm T (eqUpToPhase_U_sumAssoc T b c d))
    (eqUpToPhase_U_trans T
      (eqUpToPhase_U_sumCongr T (eqUpToPhase_U_sumComm T b c) (eqUpToPhase_U_refl T d))
      (eqUpToPhase_U_sumAssoc T c b d))
  have outer := eqUpToPhase_U_trans T
    (eqUpToPhase_U_sumAssoc T a b fun p => T.tensor A B (c p ⊗ₜ[ℂ] d p))
    (eqUpToPhase_U_trans T
      (eqUpToPhase_U_sumCongr T (eqUpToPhase_U_refl T a) inner)
      (eqUpToPhase_U_symm T
        (eqUpToPhase_U_sumAssoc T a c fun p => T.tensor N B (b p ⊗ₜ[ℂ] d p))))
  refine ⟨_, _, ?_, outer⟩
  rintro ((x | x) | (x | x)) <;> rfl

/-- The identity from a disjoint union of reversed surfaces to the reversed disjoint union carries
a tensor product of conjugates to the conjugate of the tensor product, up to one phase. -/
theorem eqUpToPhase_U_reverse_sum {α : Type*} (a : α → T.H M) (b : α → T.H N) :
    EqUpToPhase
      (fun p => T.U (M := M.reverse.sum N.reverse) (N := (M.sum N).reverse)
        (Diffeomorph.refl (𝓡 2) (M.carrier ⊕ N.carrier) ∞) (preserves_refl_reverse_sum M N)
        (T.tensor M.reverse N.reverse (T.conj M (a p) ⊗ₜ[ℂ] T.conj N (b p))))
      (fun p => T.conj (M.sum N) (T.tensor M N (a p ⊗ₜ[ℂ] b p))) := by
  obtain ⟨k, hk, h⟩ := T.conj_tensor M N
  refine ⟨k⁻¹, by simp [hk], funext fun p => ?_⟩
  have h' : T.conj (M.sum N) (T.tensor M N (a p ⊗ₜ[ℂ] b p)) = _ := congrFun h (a p, b p)
  change _ = k⁻¹ • T.conj (M.sum N) (T.tensor M N (a p ⊗ₜ[ℂ] b p))
  rw [h', Pi.smul_apply, inv_smul_smul₀ (phase_ne_zero hk)]

/-- The identity onto the surface with the orientation reversed twice carries a vector to its
double conjugate, up to one phase. -/
theorem eqUpToPhase_U_reverse_reverse {α : Type*} (a : α → T.H M) :
    EqUpToPhase
      (fun p => T.U (M := M) (N := M.reverse.reverse) (Diffeomorph.refl (𝓡 2) M.carrier ∞)
        (preserves_refl_reverse_reverse M) (a p))
      (fun p => T.conj M.reverse (T.conj M (a p))) := by
  obtain ⟨k, hk, h⟩ := T.conj_conj M
  refine ⟨k⁻¹, by simp [hk], funext fun p => ?_⟩
  have h' : T.conj M.reverse (T.conj M (a p)) = _ := congrFun h (a p)
  change _ = k⁻¹ • T.conj M.reverse (T.conj M (a p))
  rw [h', Pi.smul_apply, inv_smul_smul₀ (phase_ne_zero hk)]

/-- **Disjoint unions.**  The map of a disjoint union of cobordisms is the tensor product of their
maps, up to one phase. -/
theorem bordismMap_tensorHom (s : A ⟶ B) (t : A' ⟶ B') :
    EqUpToPhase (fun p : T.H A × T.H A' =>
        T.bordismMap (s ⊗ₘ t : A ⊗ A' ⟶ B ⊗ B') (T.tensor A A' (p.1 ⊗ₜ[ℂ] p.2)))
      (fun p : T.H A × T.H A' =>
        T.tensor B B' (T.bordismMap s p.1 ⊗ₜ[ℂ] T.bordismMap t p.2)) := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep s
  obtain ⟨W', rfl⟩ := Hom.exists_rep t
  let α := (T.H B × T.H B') × (T.H A × T.H A')
  obtain ⟨e, he, hex, hU⟩ := exists_U_exchange T (α := α) (fun p => p.1.1)
    (fun p => T.conj A p.2.1) (fun p => p.1.2) (fun p => T.conj A' p.2.2)
  obtain ⟨u, hu, hf'⟩ := eqUpToPhase_U_trans T hU
    (eqUpToPhase_U_sumCongr T (eqUpToPhase_U_refl T fun p : α => T.tensor B B' (p.1.1 ⊗ₜ[ℂ] p.1.2))
      (eqUpToPhase_U_reverse_sum T (fun p : α => p.2.1) (fun p : α => p.2.2)))
  set F := e.trans (sumCongr (Diffeomorph.refl (𝓡 2) (B.sum B').carrier ∞)
    (Diffeomorph.refl (𝓡 2) (A.carrier ⊕ A'.carrier) ∞) :
      SurfaceDiffeo ((B.sum B').sum (A.reverse.sum A'.reverse))
        ((B.sum B').sum (A.sum A').reverse))
  have hF : ((B.sum A.reverse).sum (B'.sum A'.reverse)).orientation.Preserves
      ((B.sum B').sum (A.sum A').reverse).orientation F :=
    preserves_trans he (preserves_sumCongr (preserves_refl _) (preserves_refl_reverse_sum A A'))
  set X : BordismB (empty 2) ((B.sum A.reverse).sum (B'.sum A'.reverse)) :=
    (W.bendIn.sum W'.bendIn).relabelIn (emptySum (empty 2)).symm
      (preserves_emptySum _).diffeomorph_symm
  have hX : CategoryStruct.comp (λ_ (𝟙_ (ClosedOrientedManifold 2))).inv
      ((Hom.mk W.bendIn : 𝟙_ (ClosedOrientedManifold 2) ⟶ B ⊗ A.reverse) ⊗ₘ
        (Hom.mk W'.bendIn : 𝟙_ (ClosedOrientedManifold 2) ⟶ B' ⊗ A'.reverse)) = Hom.mk X := by
    rw [leftUnitor_eq, mk_tensorHom_mk]
    exact Hom.mk_ofDiffeo_comp_mk _ (preserves_emptySum _).diffeomorph_symm _
  obtain ⟨k, hk, hk'⟩ := T.vec_sum (Hom.mk W.bendIn) (Hom.mk W'.bendIn)
  rw [hX] at hk'
  obtain ⟨l, hl, hl'⟩ := T.U_vec F hF
    X (W.sum W').bendIn (Diffeomorph.refl (𝓡∂ (2 + 1)) (W.carrier ⊕ W'.carrier) ∞)
    (fun x => Manifold.Orientation.preservesAt_id _ x) (by
      rintro ((x | x) | (x | x)) <;>
      · change _ = (W.sum W').bendIn.outCollar (_, sumCongr _ _ (e _))
        erw [hex]
        rfl)
  refine ⟨starRingEnd ℂ u⁻¹ * (l⁻¹ * k), by simp [hu, hl, hk], funext fun p => ?_⟩
  refine ext_inner_left ℂ fun z => ?_
  change inner ℂ z (T.bordismMap (Hom.mk (W.sum W')) (T.tensor A A' (p.1 ⊗ₜ[ℂ] p.2))) =
    inner ℂ z ((starRingEnd ℂ u⁻¹ * (l⁻¹ * k)) •
      T.tensor B B' (T.bordismMap (Hom.mk W) p.1 ⊗ₜ[ℂ] T.bordismMap (Hom.mk W') p.2))
  obtain ⟨z, rfl⟩ := (T.tensor B B').surjective z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z z' hz hz' => simp only [map_add, inner_add_left, hz, hz']
  | tmul y y' =>
    have h1 := congrFun hf' ((y, y'), p)
    simp only [Pi.smul_apply] at h1
    rw [T.inner_bordismMap, inner_smul_right, T.inner_tensor, T.inner_bordismMap,
      T.inner_bordismMap]
    have h2 : T.tensor (B.sum B') (A.sum A').reverse (T.tensor B B' (y ⊗ₜ[ℂ] y') ⊗ₜ[ℂ]
        T.conj (A.sum A') (T.tensor A A' (p.1 ⊗ₜ[ℂ] p.2))) = u⁻¹ • T.U F hF
          (T.tensor _ _ (T.tensor B A.reverse (y ⊗ₜ[ℂ] T.conj A p.1) ⊗ₜ[ℂ]
            T.tensor B' A'.reverse (y' ⊗ₜ[ℂ] T.conj A' p.2))) :=
      (inv_smul_smul₀ (phase_ne_zero hu) _).symm.trans (congrArg (u⁻¹ • ·) h1.symm)
    have h3 : T.vec (Hom.mk (W.sum W').bendIn) = (l⁻¹ * k) • T.U F hF
        (T.tensor _ _ (T.vec (Hom.mk W.bendIn) ⊗ₜ[ℂ] T.vec (Hom.mk W'.bendIn))) := by
      rw [hk', map_smul] at hl'
      rw [mul_smul, hl', inv_smul_smul₀ (phase_ne_zero hl)]
    rw [h2, h3, inner_smul_left, inner_smul_right, LinearIsometryEquiv.inner_map_map,
      T.inner_tensor]
    ring

/-- **Symmetry.**  The braiding of the bordism category has the exchange of the factors, up to one
phase. -/
theorem bordismMap_braiding (A B : ClosedOrientedManifold 2) :
    EqUpToPhase (fun p : T.H A × T.H B =>
        T.bordismMap (β_ A B).hom (T.tensor A B (p.1 ⊗ₜ[ℂ] p.2)))
      (fun p : T.H A × T.H B => T.tensor B A (p.2 ⊗ₜ[ℂ] p.1)) := by
  obtain ⟨k, hk, hk'⟩ := T.bordismMap_ofDiffeo (sumComm A B) (preserves_sumComm A B)
  obtain ⟨l, hl, hl'⟩ := T.U_sumComm A B
  refine ⟨k * l, by simp [hk, hl], funext fun p => ?_⟩
  have h1 : T.U (sumComm A B) _ (T.tensor A B (p.1 ⊗ₜ[ℂ] p.2)) =
      l • T.tensor B A (p.2 ⊗ₜ[ℂ] p.1) := congrFun hl' p
  refine (congrFun hk' (T.tensor A B (p.1 ⊗ₜ[ℂ] p.2))).trans ?_
  simp only [Pi.smul_apply]
  rw [h1, smul_smul]

/-- **Associator.**  The associator of the bordism category has the regrouping of the factors, up
to one phase. -/
theorem bordismMap_associator (A B P : ClosedOrientedManifold 2) :
    EqUpToPhase (fun p : T.H A × T.H B × T.H P => T.bordismMap (α_ A B P).hom
        (T.tensor (A.sum B) P (T.tensor A B (p.1 ⊗ₜ[ℂ] p.2.1) ⊗ₜ[ℂ] p.2.2)))
      (fun p : T.H A × T.H B × T.H P =>
        T.tensor A (B.sum P) (p.1 ⊗ₜ[ℂ] T.tensor B P (p.2.1 ⊗ₜ[ℂ] p.2.2))) := by
  obtain ⟨k, hk, hk'⟩ := T.bordismMap_ofDiffeo (sumAssoc A B P) (preserves_sumAssoc A B P)
  obtain ⟨l, hl, hl'⟩ := T.U_sumAssoc A B P
  refine ⟨k * l, by simp [hk, hl], funext fun p => ?_⟩
  have h1 : T.U (sumAssoc A B P) _
      (T.tensor (A.sum B) P (T.tensor A B (p.1 ⊗ₜ[ℂ] p.2.1) ⊗ₜ[ℂ] p.2.2)) =
      l • T.tensor A (B.sum P) (p.1 ⊗ₜ[ℂ] T.tensor B P (p.2.1 ⊗ₜ[ℂ] p.2.2)) := congrFun hl' p
  refine (congrFun hk' _).trans ?_
  simp only [Pi.smul_apply]
  rw [h1, smul_smul]

/-- **Unit.**  The right unitor of the bordism category multiplies by the number of the empty
factor, up to one phase. -/
theorem bordismMap_rightUnitor (A : ClosedOrientedManifold 2) :
    EqUpToPhase (fun p : T.H A × T.H (empty 2) =>
        T.bordismMap (ρ_ A).hom (T.tensor A (empty 2) (p.1 ⊗ₜ[ℂ] p.2)))
      (fun p : T.H A × T.H (empty 2) => T.unit p.2 • p.1) := by
  obtain ⟨k, hk, hk'⟩ := T.bordismMap_ofDiffeo (sumEmpty A) (preserves_sumEmpty A)
  obtain ⟨l, hl, hl'⟩ := T.U_sumEmpty A
  refine ⟨k * l, by simp [hk, hl], funext fun p => ?_⟩
  have h1 : T.U (sumEmpty A) _ (T.tensor A (empty 2) (p.1 ⊗ₜ[ℂ] p.2)) =
      l • T.unit p.2 • p.1 := congrFun hl' p
  refine (congrFun hk' _).trans ?_
  simp only [Pi.smul_apply]
  rw [h1, smul_smul k l]

/-- **Unitarity.**  The map of the cobordism with the opposite orientation is the adjoint map, up
to one phase. -/
theorem bordismMap_reverse (s : Hom A B) :
    EqUpToPhase (fun y : T.H B => T.bordismMap s.reverse y)
      (fun y : T.H B => LinearMap.adjoint (T.bordismMap s) y) := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep s
  let α := T.H A × T.H B
  obtain ⟨u, hu, hf'⟩ := eqUpToPhase_U_trans T
    (eqUpToPhase_U_trans T
      (eqUpToPhase_U_sumCongr T (eqUpToPhase_U_reverse_reverse T fun p : α => p.1)
        (eqUpToPhase_U_refl T fun p : α => T.conj B p.2))
      (eqUpToPhase_U_sumComm T (fun p : α => T.conj A.reverse (T.conj A p.1))
        fun p : α => T.conj B p.2))
    (eqUpToPhase_U_reverse_sum T (fun p : α => p.2) fun p : α => T.conj A p.1)
  set F := ((sumCongr (Diffeomorph.refl (𝓡 2) A.carrier ∞)
      (Diffeomorph.refl (𝓡 2) B.carrier ∞) :
        SurfaceDiffeo (A.sum B.reverse) (A.reverse.reverse.sum B.reverse)).trans
      (sumComm A.reverse.reverse B.reverse)).trans
    (Diffeomorph.refl (𝓡 2) (B.carrier ⊕ A.carrier) ∞ :
      SurfaceDiffeo (B.reverse.sum A.reverse.reverse) (B.sum A.reverse).reverse)
  have hF : (A.sum B.reverse).orientation.Preserves (B.sum A.reverse).reverse.orientation F :=
    preserves_trans (preserves_trans
      (preserves_sumCongr (preserves_refl_reverse_reverse A) (preserves_refl B.reverse))
      (preserves_sumComm _ _)) (preserves_refl_reverse_sum B A.reverse)
  obtain ⟨l, hl, hl'⟩ := T.U_vec F hF
    W.reverse.bendIn W.bendIn.opposite (Diffeomorph.refl (𝓡∂ (2 + 1)) W.carrier ∞)
    (fun x => Manifold.Orientation.preservesAt_id _ x) (by rintro (x | x) <;> rfl)
  obtain ⟨m, hm, hm'⟩ := T.vec_opposite (Hom.mk W.bendIn)
  refine ⟨l * m * starRingEnd ℂ u, by simp [hu, hl, hm], funext fun y => ?_⟩
  refine ext_inner_left ℂ fun x => ?_
  change inner ℂ x (T.bordismMap (Hom.mk W.reverse) y) =
    inner ℂ x ((l * m * starRingEnd ℂ u) • LinearMap.adjoint (T.bordismMap (Hom.mk W)) y)
  rw [inner_smul_right, LinearMap.adjoint_inner_right, T.inner_bordismMap]
  have h1 : T.U F hF (T.tensor A B.reverse (x ⊗ₜ[ℂ] T.conj B y)) =
      u • T.conj (B.sum A.reverse) (T.tensor B A.reverse (y ⊗ₜ[ℂ] T.conj A x)) :=
    congrFun hf' (x, y)
  have h2 : T.U F hF (T.vec (Hom.mk W.reverse.bendIn)) =
      (l * m) • T.conj (B.sum A.reverse) (T.vec (Hom.mk W.bendIn)) := by
    rw [hl', mul_smul]
    exact congrArg (l • ·) hm'
  generalize hV : T.U (M := A.sum B.reverse) (N := (B.sum A.reverse).reverse) F hF = V at h1 h2
  generalize hv : T.vec (Hom.mk W.reverse.bendIn) = v at h2 ⊢
  generalize hw : T.tensor A B.reverse (x ⊗ₜ[ℂ] T.conj B y) = w at h1 ⊢
  have h3 : inner ℂ (V w) (V v) = inner ℂ w v := V.inner_map_map _ _
  have h4 : inner ℂ (T.bordismMap (Hom.mk W) x) y = inner ℂ (T.vec (Hom.mk W.bendIn))
      (T.tensor B A.reverse (y ⊗ₜ[ℂ] T.conj A x)) := by
    rw [← inner_conj_symm, T.inner_bordismMap, inner_conj_symm]
  rw [← h3, h1, h2, inner_smul_left, inner_smul_right, inner_conj_map, h4]
  ring

end FurtherTheory
