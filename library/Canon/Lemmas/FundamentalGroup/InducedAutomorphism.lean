/-
Automorphisms induced by homeomorphisms in a marked fundamental group.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopValue

/-!
# Automorphisms induced in a marking

Let `θ` be a homomorphism from a group `F` to the fundamental group of a space at a point `x`. A
homeomorphism induces an automorphism `φ` of `F` when, after a change of base point back to `x`
along some path, it acts on the values of `θ` as `φ` acts on `F`.

## Main definition

* `Homeomorph.Induces`

## Main results

* `Homeomorph.Induces.mul`, `Homeomorph.Induces.of_homotopic`, `Homeomorph.Induces.push`
* `Homeomorph.Induces.conj_mul`, `Homeomorph.exists_induces`, `Homeomorph.Induces.isConj`
* `Homeomorph.Induces.exists_conj`: for a bijective marking the automorphism is unique up to
  conjugation.
-/

open FundamentalGroup

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {F : Type*} [Group F]

/-- The homeomorphism `f` induces the automorphism `φ` in the marking `θ`: along some path from
`f x` back to `x` it acts on the values of `θ` as `φ`. -/
def Induces (f : X ≃ₜ X) {x : X} (θ : F →* FundamentalGroup X x) (φ : MulAut F) : Prop :=
  ∃ p : Path (f x) x,
    ∀ z : F, θ (φ z) = fundamentalGroupMulEquivOfPath p (map (f : C(X, X)) x (θ z))

variable {x : X} {θ : F →* FundamentalGroup X x} {f g : X ≃ₜ X} {φ ψ : MulAut F}

/-- The identity induces the identity. -/
theorem induces_one : (1 : X ≃ₜ X).Induces θ 1 :=
  ⟨Path.refl x, fun _ => ((fundamentalGroupMulEquivOfPath_refl _).trans (map_id_apply x _)).symm⟩

/-- A composite induces the product. -/
theorem Induces.mul (hf : f.Induces θ φ) (hg : g.Induces θ ψ) : (f * g).Induces θ (φ * ψ) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨(q.map f.continuous).trans p, fun z => ?_⟩
  show θ (φ (ψ z)) = _
  rw [hp, hq, map_fundamentalGroupMulEquivOfPath]
  refine (fundamentalGroupMulEquivOfPath_trans _ _ _).symm.trans ?_
  exact congrArg (fundamentalGroupMulEquivOfPath _)
    (map_comp_apply (f : C(X, X)) (g : C(X, X)) x (θ z)).symm

/-- Homotopic homeomorphisms induce the same automorphisms. -/
theorem Induces.of_homotopic (hf : f.Induces θ φ)
    (h : ContinuousMap.Homotopic (g : C(X, X)) (f : C(X, X))) : g.Induces θ φ := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨H⟩ := h
  refine ⟨(H.evalAt x).trans p, fun z => ?_⟩
  rw [hp, map_eq_mulEquivOfPath_evalAt H x]
  exact (fundamentalGroupMulEquivOfPath_trans _ _ _).symm

/-- A map that intertwines two homeomorphisms carries induced automorphisms along. -/
theorem Induces.push {k : C(X, Y)} {f' : Y ≃ₜ Y} (hk : ∀ y, f' (k y) = k (f y))
    (hf : f.Induces θ φ) : f'.Induces ((map k x).comp θ) φ := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨(p.map k.continuous).cast (hk x) rfl, fun z => ?_⟩
  simp only [MonoidHom.comp_apply]
  rw [hp, map_fundamentalGroupMulEquivOfPath]
  have key : ∀ (a b : C(X, Y)) (hab : a = b) (r : Path (b x) (k x)) (hx : a x = b x) (u),
      fundamentalGroupMulEquivOfPath (r.cast hx rfl) (map a x u) =
        fundamentalGroupMulEquivOfPath r (map b x u) := by
    rintro a _ rfl r hx u
    rfl
  refine (congrArg (fundamentalGroupMulEquivOfPath _)
    (map_comp_apply k (f : C(X, X)) x (θ z)).symm).trans ?_
  refine ((key ((f' : C(Y, Y)).comp k) (k.comp (f : C(X, X))) (ContinuousMap.ext hk)
    (p.map k.continuous) (hk x) (θ z)).symm).trans ?_
  exact congrArg (fundamentalGroupMulEquivOfPath _) (map_comp_apply _ _ x (θ z))

/-- In a bijective marking two automorphisms induced by one homeomorphism differ by a
conjugation. -/
theorem Induces.exists_conj (hθ : Function.Bijective θ) (hf : f.Induces θ φ)
    (hf' : f.Induces θ ψ) : ∃ c : F, ψ = MulAut.conj c * φ := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hf'
  obtain ⟨c, hc⟩ := hθ.2 (fromPath (.mk (p.symm.trans q)))
  refine ⟨c, MulEquiv.ext fun z => hθ.1 ?_⟩
  show θ (ψ z) = θ (MulAut.conj c (φ z))
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, hc, ← MulAut.conj_apply,
    ← fundamentalGroupMulEquivOfPath_loop, fundamentalGroupMulEquivOfPath_trans, hp,
    fundamentalGroupMulEquivOfPath_symm_apply, hq]

/-- A homeomorphism that induces an automorphism induces its products with all conjugations. -/
theorem Induces.conj_mul (hf : f.Induces θ φ) (c : F) : f.Induces θ (MulAut.conj c * φ) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath (θ c))
  refine ⟨p.trans l, fun z => ?_⟩
  show θ (MulAut.conj c (φ z)) = _
  rw [fundamentalGroupMulEquivOfPath_trans, ← hp, fundamentalGroupMulEquivOfPath_loop,
    show fromPath (Path.Homotopic.Quotient.mk l) = θ c from congrArg fromPath hl,
    MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]

/-- In a bijective marking of a path-connected space every homeomorphism induces an
automorphism. -/
theorem exists_induces [PathConnectedSpace X] (θ : F ≃* FundamentalGroup X x) (f : X ≃ₜ X) :
    ∃ φ : MulAut F, f.Induces θ.toMonoidHom φ := by
  let p := PathConnectedSpace.somePath (f x) x
  refine ⟨((θ.trans (MulEquiv.ofBijective (map (f : C(X, X)) x) (map_homeomorph_bijective f x))).trans
    (fundamentalGroupMulEquivOfPath p)).trans θ.symm, p, fun z => θ.apply_symm_apply _⟩

/-- An element whose value is carried to itself, along some path, goes to a conjugate of
itself. -/
theorem Induces.isConj (hθ : Function.Bijective θ) (hf : f.Induces θ φ) {z : F}
    (hz : ∃ r : Path (f x) x, θ z = fundamentalGroupMulEquivOfPath r (map (f : C(X, X)) x (θ z))) :
    IsConj (φ z) z := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨r, hr⟩ := hz
  obtain ⟨c, hc⟩ := hθ.2 (fromPath (.mk (p.symm.trans r)))
  refine isConj_iff.2 ⟨c, hθ.1 ?_⟩
  rw [map_mul, map_mul, map_inv, hc, hp, ← MulAut.conj_apply,
    ← fundamentalGroupMulEquivOfPath_loop, fundamentalGroupMulEquivOfPath_trans,
    fundamentalGroupMulEquivOfPath_symm_apply, ← hr]

end Homeomorph
