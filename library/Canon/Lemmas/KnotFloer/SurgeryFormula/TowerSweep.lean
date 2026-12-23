/-
Two maps to one tower over the sphere compare maps to the two sources.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.SphereFlip

/-!
# Sweeping from one tower to another

Moving the curves across a basepoint in the two possible ways gives maps `a`, `b` from towers `T`,
`T'` over the sphere to a third one, and associativity gives that for two maps `p`, `q` from any
complex `a ∘ p` and `b ∘ q` are homotopic.  If neither class goes to a boundary both maps have
degree zero and `p` is homotopic to the flip after `q`.  If only the class of `T` survives then
`p` is zero on hat homology, which the count of hat classes rules out for the far labels of a
twisted triangle.

## Main results

* `KnotFloer.SurgeryFormula.Tower.degree_eq_zero`: a map seeing the class has degree zero.
* `KnotFloer.SurgeryFormula.Tower.exists_homotopy_comp_of_sweep`: the comparison through the flip.
* `KnotFloer.SurgeryFormula.Tower.functional_eq_zero_of_sweep`: the degenerate case.
* `KnotFloer.SurgeryFormula.exists_flip_homotopy_of_sweep`: the map `h` from a sweep.
-/

noncomputable section

open Finsupp

namespace KnotFloer.SurgeryFormula

namespace Tower

variable {B B' B'' A : Type*} {T : Tower B} {T' : Tower B'} {T'' : Tower B''} {c : B →₀ ZMod 2}
  {r : B' →₀ ZMod 2} {c'' : B'' →₀ ZMod 2} {a : (B →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2)}
  {b : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2)}
  {e : (B' →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)} {dA UA : Module.End (ZMod 2) (A →₀ ZMod 2)}
  {p : (A →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2)} {q : (A →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)}
  {K : (A →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2)}

/-- **A map seeing the class has degree zero.**  A chain map between towers over the sphere
under which the class does not go to a boundary has degree zero. -/
theorem degree_eq_zero (hc : T.IsSphereClass c) (hc'' : T''.IsSphereClass c'') {k : ℤ}
    (ha : T.IsChainMap T'' k a) (hne : ∀ v, T''.d v ≠ a c) : k = 0 := by
  by_contra hk
  obtain ⟨w, -, -, hw⟩ := exists_boundary_of_ne_zero hc'' (e := 0 + k) (by omega)
    (apply_mem_supported ha.hom hc.mem_deg) (by rw [← ha.map_U, hc.U_eq, map_zero])
    (by rw [← ha.map_d, hc.d_eq, map_zero])
  exact hne w hw

/-- A map of degree zero under which the class does not go to a boundary carries it to the class
up to a boundary. -/
theorem exists_add_eq_of_ne_boundary (hc : T.IsSphereClass c) (hc'' : T''.IsSphereClass c'')
    (ha : T.IsChainMap T'' 0 a) (hne : ∀ v, T''.d v ≠ a c) :
    ∃ w, T''.U w = 0 ∧ a c + c'' = T''.d w :=
  hc''.exists_eq (by rw [← ha.map_U, hc.U_eq, map_zero]) (by rw [← ha.map_d, hc.d_eq, map_zero])
    fun w _ => hne w

/-- **The comparison through the flip.**  If `a ∘ p` and `b ∘ q` are homotopic by `K` and both
`a` and `b` see the classes, then `p` and `e ∘ q` are homotopic for every `e` carrying class to
class, by an equivariant homotopy of the degree of `p` plus one. -/
theorem exists_homotopy_comp_of_sweep (hc : T.IsSphereClass c) (hr : T'.IsSphereClass r)
    (hc'' : T''.IsSphereClass c'') (ha : T.IsChainMap T'' 0 a) (hne : ∀ v, T''.d v ≠ a c)
    (hb : T'.IsChainMap T'' 0 b) (hne' : ∀ v, T''.d v ≠ b r) (he : T'.IsChainMap T 0 e)
    (her : ∃ w, T.U w = 0 ∧ e r + c = T.d w) {gr : A → ℤ} {k : ℤ}
    (hp : ∀ u, p (dA u) = T.d (p u)) (hpU : ∀ u, p (UA u) = T.U (p u))
    (hph : IsHomogeneous gr T.gr k p) (hq : ∀ u, q (dA u) = T'.d (q u))
    (hqU : ∀ u, q (UA u) = T'.U (q u)) (hqh : IsHomogeneous gr T'.gr k q)
    (hKU : ∀ u, K (UA u) = T''.U (K u)) (hKh : IsHomogeneous gr T''.gr (k + 1) K)
    (hK : ∀ u, a (p u) + b (q u) = K (dA u) + T''.d (K u)) :
    ∃ H, (∀ u, H (UA u) = T.U (H u)) ∧ IsHomogeneous gr T.gr (k + 1) H ∧
      ∀ u, e (q u) + p u = H (dA u) + T.d (H u) := by
  obtain ⟨f, hf, hfc⟩ := exists_chainMap hc'' hc
  obtain ⟨wa, hwa, hwa'⟩ := exists_add_eq_of_ne_boundary hc hc'' ha hne
  obtain ⟨wb, hwb, hwb'⟩ := exists_add_eq_of_ne_boundary hr hc'' hb hne'
  obtain ⟨we, hwe, hwe'⟩ := her
  obtain ⟨H₁, hH₁U, hH₁h, hH₁⟩ := exists_homotopy hc hc (hf.comp ha) isChainMap_id
    ⟨f wa, by rw [← hf.map_U, hwa, map_zero], by
      rw [← hf.map_d, ← hwa', map_add, hfc]; rfl⟩
  obtain ⟨H₂, hH₂U, hH₂h, hH₂⟩ := exists_homotopy hr hc (hf.comp hb) he
    ⟨f wb + we, by rw [map_add, ← hf.map_U, hwb, map_zero, zero_add, hwe], by
      rw [map_add, ← hf.map_d, ← hwb', ← hwe', map_add, hfc, LinearMap.comp_apply,
        add_add_add_comm, ZModModule.add_self, add_zero]⟩
  refine ⟨H₁ ∘ₗ p + H₂ ∘ₗ q + f ∘ₗ K, fun u => ?_, ?_, fun u => ?_⟩
  · have h₁ := LinearMap.congr_fun hH₁U (p u)
    have h₂ := LinearMap.congr_fun hH₂U (q u)
    simp only [LinearMap.comp_apply] at h₁ h₂
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hpU, hqU, hKU, h₁, h₂,
      hf.map_U]
  · exact IsHomogeneous.add' (IsHomogeneous.add' (IsHomogeneous.comp' hH₁h hph (by ring))
      (IsHomogeneous.comp' hH₂h hqh (by ring))) (IsHomogeneous.comp' hf.hom hKh (by ring))
  · have e₁ := LinearMap.congr_fun hH₁ (p u)
    have e₂ := LinearMap.congr_fun hH₂ (q u)
    have e₃ := congrArg f (hK u)
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, map_add,
      hf.map_d] at e₁ e₂ e₃
    simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, hp, hq]
    refine Finsupp.ext fun x => ?_
    have := DFunLike.congr_fun e₁ x
    have := DFunLike.congr_fun e₂ x
    have := DFunLike.congr_fun e₃ x
    simp only [Finsupp.add_apply] at *
    grind

/-- **The degenerate case.**  If `a ∘ p` and `b ∘ q` are homotopic by `K`, the class of `T` does
not go to a boundary and that of `T'` does, then a functional vanishing on boundaries vanishes on
the image under `p` of each cycle killed by `U`. -/
theorem functional_eq_zero_of_sweep (hc : T.IsSphereClass c) (hr : T'.IsSphereClass r)
    (ha : ∀ v, a (T.d v) = T''.d (a v)) (hne : ∀ v, T''.d v ≠ a c)
    (hb : ∀ v, b (T'.d v) = T''.d (b v)) (hbr : ∃ v, T''.d v = b r) {z : A →₀ ZMod 2}
    (hzd : dA z = 0) (hpU : T.U (p z) = 0) (hpd : T.d (p z) = 0) (hqU : T'.U (q z) = 0)
    (hqd : T'.d (q z) = 0) (hK : a (p z) + b (q z) = K (dA z) + T''.d (K z))
    (φ : (B →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) (hφ : ∀ v, φ (T.d v) = 0) : φ (p z) = 0 := by
  obtain ⟨s, w, -, hw⟩ := hc.span _ hpU hpd
  obtain ⟨s', w', -, hw'⟩ := hr.span _ hqU hqd
  obtain ⟨v, hv⟩ := hbr
  rcases (by decide : ∀ s : ZMod 2, s = 0 ∨ s = 1) s with rfl | rfl
  · rw [hw, zero_smul, zero_add, hφ]
  · refine absurd ?_ (hne (a w + s' • v + b w' + K z))
    rw [hzd, map_zero, zero_add, hw, hw', one_smul, map_add, map_add, map_smul, ha, hb, ← hv] at hK
    rw [map_add, map_add, map_add, map_smul]
    refine Finsupp.ext fun x => ?_
    have := DFunLike.congr_fun hK x
    simp only [Finsupp.add_apply] at *
    grind

end Tower

section Flip

variable {G B'' A : Type*} {C : KnotComplex G} {T'' : Tower B''} {c : (bComplex C).Chain}
  {r : (bComplex' C).Chain} {c'' : B'' →₀ ZMod 2} {dA UA : Module.End (ZMod 2) (A →₀ ZMod 2)}
  {a : (bComplex C).Chain →ₗ[ZMod 2] (B'' →₀ ZMod 2)}
  {b : (bComplex' C).Chain →ₗ[ZMod 2] (B'' →₀ ZMod 2)}
  {p : (A →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain}
  {q : (A →₀ ZMod 2) →ₗ[ZMod 2] (bComplex' C).Chain}
  {K : (A →₀ ZMod 2) →ₗ[ZMod 2] (B'' →₀ ZMod 2)}

/-- **The map `h` from a sweep.**  If `a ∘ p` and `b ∘ q` are homotopic, with `a`, `b` chain maps
from `B⁺` and `C{j ≥ 0}` to one tower that see the classes, then `p` is the chosen flip after `q`
up to homotopy. -/
theorem exists_flip_homotopy_of_sweep (hC : HasFlipEquivalence C)
    (hc : (columnTower C).IsSphereClass c) (hr : (rowTower C).IsSphereClass r)
    (hc'' : T''.IsSphereClass c'') (ha : (columnTower C).IsChainMap T'' 0 a)
    (hne : ∀ v, T''.d v ≠ a c) (hb : (rowTower C).IsChainMap T'' 0 b)
    (hne' : ∀ v, T''.d v ≠ b r) {gr : A → ℤ} {k : ℤ}
    (hp : ∀ u, p (dA u) = (bComplex C).differential (p u))
    (hpU : ∀ u, p (UA u) = (bComplex C).U (p u))
    (hph : IsHomogeneous gr (bComplex C).grading k p)
    (hq : ∀ u, q (dA u) = (bComplex' C).differential (q u))
    (hqU : ∀ u, q (UA u) = (bComplex' C).U (q u))
    (hqh : IsHomogeneous gr (bComplex' C).grading k q)
    (hKU : ∀ u, K (UA u) = T''.U (K u)) (hKh : IsHomogeneous gr T''.gr (k + 1) K)
    (hK : ∀ u, a (p u) + b (q u) = K (dA u) + T''.d (K u)) :
    ∃ H : (A →₀ ZMod 2) →ₗ[ZMod 2] (bComplex C).Chain,
      (∀ u, H (UA u) = (bComplex C).U (H u)) ∧ IsHomogeneous gr (bComplex C).grading (k + 1) H ∧
      ∀ u, (flipEquivalence C hC).1 (q u) + p u =
        H (dA u) + (bComplex C).differential (H u) := by
  obtain ⟨he, e', he', -, h⟩ := (flipEquivalence C hC).2.1
  exact Tower.exists_homotopy_comp_of_sweep hc hr hc'' ha hne hb hne'
    (towerMap_of_isGradedChainMap he)
    (Tower.isSphereClass_eq hr hc (towerMap_of_isGradedChainMap he)
      ⟨LinearMap.congr_fun he'.1, LinearMap.congr_fun he'.2.1, he'.2.2⟩ h)
    hp hpU hph hq hqU hqh hKU hKh hK

end Flip

end KnotFloer.SurgeryFormula

end
