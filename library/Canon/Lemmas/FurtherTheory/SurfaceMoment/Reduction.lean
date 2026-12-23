/-
Reduction in stages of the holonomies on a surface.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian.Moduli
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Reduction in stages of the holonomies on a surface

A flat connection on a surface of genus `g` with `r + 1` boundary circles, framed at a point of
each circle, is given by holonomies `aᵢ`, `bᵢ` along the handles, `uⱼ` from the other circles to
the first and `vⱼ` round them. Fixing the conjugacy classes of all boundary holonomies, the values
of `LieGroup.surfaceMomentMap`, and dividing by all changes of framing gives the moduli space. It is
also the fibre at `1` of the map `∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ` on handles and classes, divided by conjugation:
the frames on the other circles are divided out first, which leaves `cⱼ = uⱼ vⱼ uⱼ⁻¹`.

## Main results

* `FurtherTheory.SurfaceMoment.exists_homeomorph_quotient`: a continuous map with a continuous
  section that carries one equivalence relation to another identifies the quotients.
* `FurtherTheory.SurfaceMoment.surfaceMomentMap_changeFraming`: equivariance.
* `FurtherTheory.SurfaceMoment.exists_homeomorph_reducedSpace`: the reduction in stages.
-/

open scoped commutatorElement

noncomputable section

namespace FurtherTheory.SurfaceMoment

open LieGroup

/-- A continuous map `f` with a continuous section, such that two points are related exactly when
their images are, induces a homeomorphism of the quotients. -/
theorem exists_homeomorph_quotient {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (s : Setoid X) (t : Setoid Y) {f : X → Y} {σ : Y → X} (hf : Continuous f) (hσ : Continuous σ)
    (hfσ : ∀ y, f (σ y) = y) (h : ∀ x x', s x x' ↔ t (f x) (f x')) :
    ∃ e : Quotient s ≃ₜ Quotient t, ∀ x, e (Quotient.mk _ x) = Quotient.mk _ (f x) :=
  ⟨{ toFun := Quotient.map f fun x x' hx => (h x x').1 hx
     invFun := Quotient.map σ fun y y' hy => (h _ _).2 (by rwa [hfσ, hfσ])
     left_inv := fun q => Quotient.inductionOn q fun x =>
       Quotient.sound ((h _ _).2 (by rw [hfσ]))
     right_inv := fun q => Quotient.inductionOn q fun y => congrArg (Quotient.mk t) (hfσ y)
     continuous_toFun := hf.quotient_map' _
     continuous_invFun := hσ.quotient_map' _ }, fun _ => rfl⟩

variable {G : Type*} [Group G] {g r : ℕ}

/-- Conjugation of all letters conjugates the product of the commutators. -/
theorem prod_commutators_conj (k : G) (a : Fin g → G × G) :
    (List.ofFn fun i => ⁅k * (a i).1 * k⁻¹, k * (a i).2 * k⁻¹⁆).prod =
      k * (List.ofFn fun i => ⁅(a i).1, (a i).2⁆).prod * k⁻¹ := by
  rw [← MulAut.conj_apply, map_list_prod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp only [Function.comp_apply, MulAut.conj_apply, commutatorElement_def]
  group

/-- Conjugation of all factors conjugates a product. -/
theorem prod_conj (k : G) (c : Fin r → G) :
    (List.ofFn fun j => k * c j * k⁻¹).prod = k * (List.ofFn c).prod * k⁻¹ := by
  rw [← MulAut.conj_apply, map_list_prod, List.map_ofFn]
  rfl

/-- **Equivariance.** A change `k` of the framings conjugates the `j`-th component of
`surfaceMomentMap` by `k j`. -/
theorem surfaceMomentMap_changeFraming (k : Fin (r + 1) → G)
    (q : (Fin g → G × G) × (Fin r → G × G)) (j : Fin (r + 1)) :
    surfaceMomentMap
        (fun i => (k 0 * (q.1 i).1 * (k 0)⁻¹, k 0 * (q.1 i).2 * (k 0)⁻¹),
          fun j => (k 0 * (q.2 j).1 * (k j.succ)⁻¹, k j.succ * (q.2 j).2 * (k j.succ)⁻¹)) j =
      k j * surfaceMomentMap q j * (k j)⁻¹ := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [surfaceMomentMap, Fin.cons_zero]
    rw [prod_commutators_conj, show (fun j => k 0 * (q.2 j).1 * (k j.succ)⁻¹ *
        (k j.succ * (q.2 j).2 * (k j.succ)⁻¹) * (k 0 * (q.2 j).1 * (k j.succ)⁻¹)⁻¹) =
        fun j => k 0 * ((q.2 j).1 * (q.2 j).2 * (q.2 j).1⁻¹) * (k 0)⁻¹ from
      funext fun j => by group, prod_conj]
    group
  · simp only [surfaceMomentMap, Fin.cons_succ]
    group

/-- **Reduction in stages.** Let `G^{r+1}` act on the holonomies `(aᵢ, bᵢ)`, `(uⱼ, vⱼ)` by changes
of framing. The quotient of the set where the `j`-th component of `surfaceMomentMap` is conjugate
to `(κ j)⁻¹` for every `j` is homeomorphic to the reduced space at `1` of the map
`∏ ⁅aᵢ, bᵢ⁆ ∏ cⱼ` on the handles and the classes of the `κ j`, by `c₀ = μ₀⁻¹` and
`cⱼ = uⱼ vⱼ uⱼ⁻¹`. -/
theorem exists_homeomorph_reducedSpace [TopologicalSpace G] [IsTopologicalGroup G]
    (κ : Fin (r + 1) → G) [MulAction (Fin (r + 1) → G) ((Fin g → G × G) × (Fin r → G × G))]
    (hact : ∀ (k : Fin (r + 1) → G) (q : (Fin g → G × G) × (Fin r → G × G)), k • q =
      (fun i => (k 0 * (q.1 i).1 * (k 0)⁻¹, k 0 * (q.1 i).2 * (k 0)⁻¹),
        fun j => (k 0 * (q.2 j).1 * (k j.succ)⁻¹, k j.succ * (q.2 j).2 * (k j.succ)⁻¹))) :
    let P := (Fin g → G × G) × ((j : Fin (r + 1)) → MulAction.orbit (ConjAct G) (κ j))
    letI : MulAction G P := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
    ∃ e : Quotient ((MulAction.orbitRel (Fin (r + 1) → G) _).comap
        (Subtype.val : {q : (Fin g → G × G) × (Fin r → G × G) //
            ∀ j, IsConj (κ j)⁻¹ (surfaceMomentMap q j)} →
          (Fin g → G × G) × (Fin r → G × G))) ≃ₜ
        reducedSpace (fun p : P => (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod *
          (List.ofFn fun j => (p.2 j).1).prod) 1,
      ∀ q p, p.1.1 = q.1.1 →
        (∀ j, (p.1.2 j.succ).1 = (q.1.2 j).1 * (q.1.2 j).2 * (q.1.2 j).1⁻¹) →
        e (Quotient.mk _ q) = Quotient.mk _ p := by
  intro P
  let M := (Fin g → G × G) × (Fin r → G × G)
  let μ : M → Fin (r + 1) → G := surfaceMomentMap
  have hμ₀ : ∀ q, μ q 0 = (List.ofFn fun j => (q.2 j).1 * (q.2 j).2 * (q.2 j).1⁻¹).prod *
    (List.ofFn fun i => ⁅(q.1 i).1, (q.1 i).2⁆).prod := fun _ => rfl
  have hμ : ∀ q j, μ q j.succ = (q.2 j).2⁻¹ := fun _ _ => rfl
  let Φ : P → G := fun p =>
    (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod * (List.ofFn fun j => (p.2 j).1).prod
  let _ : MulAction G P := MulAction.compHom _ (ConjAct.toConjAct (G := G)).toMonoidHom
  have hsmul : ∀ (k : G) (p : P), (∀ i, (k • p).1 i = (k * (p.1 i).1 * k⁻¹, k * (p.1 i).2 * k⁻¹)) ∧
      ∀ j, ((k • p).2 j).1 = k * (p.2 j).1 * k⁻¹ := fun k p => ⟨fun i => rfl, fun j => rfl⟩
  have hval : ∀ p : P, Φ p = (List.ofFn fun i => ⁅(p.1 i).1, (p.1 i).2⁆).prod *
      ((p.2 0).1 * (List.ofFn fun j : Fin r => (p.2 j.succ).1).prod) := fun p => by
    simp only [Φ]
    rw [List.ofFn_succ (f := fun j => (p.2 j).1), List.prod_cons]
  let c : M → Fin (r + 1) → G := fun q =>
    Fin.cons (μ q 0)⁻¹ fun j => (q.2 j).1 * (q.2 j).2 * (q.2 j).1⁻¹
  have hmem : ∀ q : {q : M // ∀ j, IsConj (κ j)⁻¹ (μ q j)}, ∀ j,
      c q.1 j ∈ MulAction.orbit (ConjAct G) (κ j) := by
    intro q j
    rw [ConjAct.mem_orbit_conjAct]
    have hinv : ∀ {x y : G}, IsConj x⁻¹ y → IsConj y⁻¹ x := fun {x y} h => by
      obtain ⟨k, hk⟩ := isConj_iff.1 h.symm
      exact isConj_iff.2 ⟨k, by rw [← inv_inv x, ← hk]; group⟩
    refine Fin.cases ?_ (fun j => ?_) j
    · exact hinv (q.2 0)
    · have h := hinv (q.2 j.succ)
      rw [hμ, inv_inv] at h
      exact (isConj_iff.2 ⟨(q.1.2 j).1⁻¹, by simp [c, mul_assoc]⟩ : IsConj _ _).trans h
  let f : {q : M // ∀ j, IsConj (κ j)⁻¹ (μ q j)} → {p : P // Φ p = 1} := fun q =>
    ⟨(q.1.1, fun j => ⟨c q.1 j, hmem q j⟩), by
      rw [hval]
      show _ * ((μ q.1 0)⁻¹ * _) = 1
      rw [hμ₀]
      simp [c]⟩
  let σ : {p : P // Φ p = 1} → {q : M // ∀ j, IsConj (κ j)⁻¹ (μ q j)} := fun p =>
    ⟨(p.1.1, fun j => (1, (p.1.2 j.succ).1)), fun j => by
      have hκ : ∀ j, IsConj (κ j)⁻¹ (p.1.2 j).1⁻¹ := fun j => by
        obtain ⟨k, hk⟩ := isConj_iff.1 (ConjAct.mem_orbit_conjAct.1 (p.1.2 j).2).symm
        exact isConj_iff.2 ⟨k, by rw [← hk]; group⟩
      refine Fin.cases ?_ (fun j => ?_) j
      · have h := (hval p.1).symm.trans p.2
        have h0 : μ (p.1.1, fun j => (1, (p.1.2 j.succ).1)) 0 = (p.1.2 0).1⁻¹ := by
          rw [hμ₀, eq_inv_iff_mul_eq_one]
          simpa [mul_assoc] using mul_eq_one_comm.1 ((mul_assoc _ _ _).trans h)
        rw [h0]
        exact hκ 0
      · rw [hμ]
        exact hκ j.succ⟩
  have hfσ : ∀ p, f (σ p) = p := fun p => by
    refine Subtype.ext (Prod.ext rfl (funext fun j => Subtype.ext ?_))
    refine Fin.cases ?_ (fun j => ?_) j
    · have h := (hval p.1).symm.trans p.2
      show (μ (p.1.1, fun j => (1, (p.1.2 j.succ).1)) 0)⁻¹ = (p.1.2 0).1
      rw [hμ₀, inv_eq_iff_mul_eq_one]
      simpa [mul_assoc] using mul_eq_one_comm.1 ((mul_assoc _ _ _).trans h)
    · show 1 * (p.1.2 j.succ).1 * 1⁻¹ = _
      simp
  have hc : Continuous c := continuous_pi fun j => by
    refine Fin.cases (Continuous.inv ?_) (fun j => ?_) j
    · show Continuous fun q : (Fin g → G × G) × (Fin r → G × G) => μ q 0
      simp only [hμ₀, List.ofFn_eq_map]
      refine (continuous_list_prod _ fun j _ => ?_).mul (continuous_list_prod _ fun i _ => ?_)
      · fun_prop
      · simp only [commutatorElement_def]
        fun_prop
    · show Continuous fun q : (Fin g → G × G) × (Fin r → G × G) =>
        (q.2 j).1 * (q.2 j).2 * (q.2 j).1⁻¹
      fun_prop
  have hf : Continuous f := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      (continuous_pi fun j => Continuous.subtype_mk ?_ _)) _
    exact (continuous_apply j).comp (hc.comp continuous_subtype_val)
  have hσ : Continuous σ := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_fst.comp continuous_subtype_val)
      (continuous_pi fun j => continuous_const.prodMk ?_)) _
    exact continuous_subtype_val.comp ((continuous_apply j.succ).comp
      (continuous_snd.comp continuous_subtype_val))
  have hdet : ∀ p p' : {p : P // Φ p = 1}, p.1.1 = p'.1.1 →
      (∀ j : Fin r, (p.1.2 j.succ).1 = (p'.1.2 j.succ).1) → p = p' := fun p p' h₁ h₂ => by
    refine Subtype.ext (Prod.ext h₁ (funext fun j => Subtype.ext (Fin.cases ?_ h₂ j)))
    have h := (hval p.1).symm.trans (p.2.trans (p'.2.symm.trans (hval p'.1)))
    rw [h₁] at h
    simp only [h₂] at h
    exact mul_right_cancel (mul_left_cancel h)
  have hrel : ∀ q q' : {q : M // ∀ j, IsConj (κ j)⁻¹ (μ q j)},
      (∃ k : Fin (r + 1) → G, k • q'.1 = q.1) ↔
        ∃ k : Subgroup.centralizer ({1} : Set G), k • (f q').1 = (f q).1 := by
    intro q q'
    constructor
    · rintro ⟨k, hk⟩
      rw [hact] at hk
      have h1 : Φ (k 0 • (f q').1) = 1 := by
        refine Eq.trans (congrArg₂ (· * ·) (prod_commutators_conj (k 0) (f q').1.1)
          (prod_conj (k 0) fun j => ((f q').1.2 j).1)) ?_
        have h : (List.ofFn fun i => ⁅((f q').1.1 i).1, ((f q').1.1 i).2⁆).prod *
          (List.ofFn fun j => ((f q').1.2 j).1).prod = 1 := (f q').2
        rw [eq_inv_of_mul_eq_one_left h]
        group
      refine ⟨⟨k 0, Subgroup.mem_centralizer_singleton_iff.2 (by simp)⟩, ?_⟩
      refine congrArg Subtype.val (hdet ⟨k 0 • (f q').1, h1⟩ (f q) ?_ fun j => ?_)
      · exact (congrArg Prod.fst hk :)
      · have hj := congrFun (congrArg Prod.snd hk) j
        show k 0 * ((q'.1.2 j).1 * (q'.1.2 j).2 * (q'.1.2 j).1⁻¹) * (k 0)⁻¹ =
          (q.1.2 j).1 * (q.1.2 j).2 * (q.1.2 j).1⁻¹
        rw [← hj]
        group
    · rintro ⟨k, hk⟩
      refine ⟨Fin.cons k.1 fun j => (q.1.2 j).1⁻¹ * k.1 * (q'.1.2 j).1, ?_⟩
      rw [hact]
      refine Prod.ext (congrArg Prod.fst hk :) (funext fun j => ?_)
      have hj : k.1 * ((q'.1.2 j).1 * (q'.1.2 j).2 * (q'.1.2 j).1⁻¹) * k.1⁻¹ =
          (q.1.2 j).1 * (q.1.2 j).2 * (q.1.2 j).1⁻¹ :=
        congrArg Subtype.val (congrFun (congrArg Prod.snd hk) j.succ)
      refine Prod.ext ?_ ?_
      · simp only [Fin.cons_zero, Fin.cons_succ]
        group
      · simp only [Fin.cons_succ]
        calc _ = (q.1.2 j).1⁻¹ * (k.1 * ((q'.1.2 j).1 * (q'.1.2 j).2 * (q'.1.2 j).1⁻¹) *
              k.1⁻¹) * (q.1.2 j).1 := by group
          _ = (q.1.2 j).2 := by rw [hj]; group
  obtain ⟨e, he⟩ := exists_homeomorph_quotient
    ((MulAction.orbitRel (Fin (r + 1) → G) M).comap Subtype.val)
    ((MulAction.orbitRel (Subgroup.centralizer ({1} : Set G)) P).comap Subtype.val) hf hσ hfσ hrel
  exact ⟨e, fun q p h₁ h₂ => (he q).trans
    (congrArg (Quotient.mk _) (hdet (f q) p h₁.symm fun j => (h₂ j).symm))⟩

end FurtherTheory.SurfaceMoment

end
