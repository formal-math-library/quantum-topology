/-
The volume polyvector of a finitely generated abelian group.
-/
import Canon.Lemmas.FurtherTheory.OddTheory.Polyvector
import Canon.Lemmas.FurtherTheory.OddTheory.RationalBasis
import Mathlib.Algebra.Category.Grp.Injective

/-!
# The volume polyvector

The homomorphisms of a finitely generated abelian group `G` to the complex numbers form a complex
vector space of finite dimension.  The product of the pairs of a dual basis of a rational basis,
times the square of the index of the subgroup it generates, does not depend on the rational basis.

## Main definitions

* `FurtherTheory.OddTheory.eval u`: the values of homomorphisms at `u`.
* `FurtherTheory.OddTheory.restrict f`: composition of homomorphisms with `f`.
* `FurtherTheory.OddTheory.volume G`: the volume polyvector.

## Main results

* `FurtherTheory.OddTheory.contract_volume`: the volume polyvector of the last group of an exact
  triangle.
* `FurtherTheory.OddTheory.volume_prod`: the volume polyvector of a product.
-/

open Module

noncomputable section

namespace FurtherTheory.OddTheory

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K] {κ κ' : Type*}

/-- The values of homomorphisms at an element. -/
def eval (u : G) : Dual ℂ (G →+ ℂ) where
  toFun φ := φ u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Composition of homomorphisms to the complex numbers with a homomorphism. -/
def restrict (f : G →+ H) : (H →+ ℂ) →ₗ[ℂ] (G →+ ℂ) where
  toFun φ := φ.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_comp_restrict (f : G →+ H) (u : G) : eval u ∘ₗ restrict f = eval (f u) :=
  rfl

theorem restrict_comp (g : H →+ K) (f : G →+ H) : restrict (g.comp f) = restrict f ∘ₗ restrict g :=
  rfl

section Dual

variable {g : κ → G}

/-- The basis dual to a rational basis. -/
def dualBasis [Finite κ] (hg : Function.Bijective fun (φ : G →+ ℂ) k => φ (g k)) :
    Basis κ ℂ (G →+ ℂ) :=
  .ofEquivFun (.ofBijective (LinearMap.pi fun k => eval (g k)) hg)

variable [Fintype κ] (hg : Function.Bijective fun (φ : G →+ ℂ) k => φ (g k))

/-- The coordinates of a homomorphism are its values. -/
theorem sum_dualBasis (φ : G →+ ℂ) : ∑ k, φ (g k) • dualBasis hg k = φ :=
  (dualBasis hg).sum_equivFun φ

theorem dualBasis_apply [DecidableEq κ] (i j : κ) :
    dualBasis hg i (g j) = if i = j then 1 else 0 := by
  have h : dualBasis hg i (g j) = (dualBasis hg).equivFun (dualBasis hg i) j := rfl
  rw [h, Basis.equivFun_self]

theorem eq_dualBasis [DecidableEq κ] {c : κ → G →+ ℂ}
    (hc : ∀ i j, c i (g j) = if i = j then 1 else 0) : c = dualBasis hg :=
  funext fun i => hg.1 (funext fun j => (hc i j).trans (dualBasis_apply hg i j).symm)

end Dual

instance [Module.Finite ℤ G] : FiniteDimensional ℂ (G →+ ℂ) := by
  obtain ⟨n, g, hg⟩ := exists_rationalBasis G
  exact .of_basis (dualBasis hg)

variable [Module.Finite ℤ G] [Module.Finite ℤ H] [Module.Finite ℤ K]

/-- The product of the pairs of the dual basis, times the square of the index, is the same for all
rational bases. -/
theorem index_sq_smul_boxes_eq [Fintype κ] [Fintype κ'] {g : κ → G} {g₀ : κ' → G}
    (hg : Function.Bijective fun (φ : G →+ ℂ) k => φ (g k))
    (hg₀ : Function.Bijective fun (φ : G →+ ℂ) k => φ (g₀ k)) :
    ((AddSubgroup.closure (Set.range g₀)).index : ℂ) ^ 2 • boxes (dualBasis hg₀) =
      ((AddSubgroup.closure (Set.range g)).index : ℂ) ^ 2 • boxes (dualBasis hg) := by
  classical
  let e := (dualBasis hg).indexEquiv (dualBasis hg₀)
  have hg' : Function.Bijective fun (φ : G →+ ℂ) k => φ ((g₀ ∘ e) k) :=
    (Equiv.arrowCongr e.symm (Equiv.refl ℂ)).bijective.comp hg₀
  have e₀ : dualBasis hg₀ ∘ e = dualBasis hg' := eq_dualBasis hg' fun i j => by
    rw [Function.comp_apply, Function.comp_apply, dualBasis_apply]
    simp
  rw [← boxes_comp_equiv e, ← e.surjective.range_comp g₀, e₀]
  have h := index_sq_eq hg' hg (a := .of fun k j => dualBasis hg' j (g k)) fun φ k => by
    have h := congrArg (eval (g k)) (sum_dualBasis hg' φ)
    rw [map_sum] at h
    refine h.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  have h' : ⇑(dualBasis hg') = fun j => ∑ k, (Matrix.of fun k j =>
      dualBasis hg' j (g k)).transpose j k • dualBasis hg k :=
    funext fun j => (sum_dualBasis hg _).symm
  rw [h, mul_smul]
  conv_lhs => rw [h', boxes_sum_smul, Matrix.det_transpose]

/-- The **volume polyvector**: the product of the pairs of the dual basis of a rational basis, times
the square of the index of the subgroup it generates. -/
def volume (G : Type*) [AddCommGroup G] [Module.Finite ℤ G] :
    Subalgebra.center ℂ (Polyvector (G →+ ℂ)) :=
  ((AddSubgroup.closure (Set.range (exists_rationalBasis G).choose_spec.choose)).index : ℂ) ^ 2 •
    boxes (dualBasis (exists_rationalBasis G).choose_spec.choose_spec)

/-- The volume polyvector may be read off from every rational basis. -/
theorem volume_eq [Fintype κ] {g : κ → G}
    (hg : Function.Bijective fun (φ : G →+ ℂ) k => φ (g k)) :
    volume G = ((AddSubgroup.closure (Set.range g)).index : ℂ) ^ 2 • boxes (dualBasis hg) :=
  index_sq_smul_boxes_eq hg _

theorem push_volume [Fintype κ] {g : κ → G}
    (hg : Function.Bijective fun (φ : G →+ ℂ) k => φ (g k)) {V : Type*} [AddCommGroup V]
    [Module ℂ V] (r : (G →+ ℂ) →ₗ[ℂ] V) : push r (volume G) =
      ((AddSubgroup.closure (Set.range g)).index : ℂ) ^ 2 •
        (boxes (r ∘ dualBasis hg) : Polyvector V) := by
  rw [volume_eq hg, ← push_boxes, ← map_smul]
  rfl

/-- After multiplication with the volume polyvector, linear maps may be changed by vectors of its
space. -/
theorem push_volume_mul_push {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (r : (G →+ ℂ) →ₗ[ℂ] W) {f g : V →ₗ[ℂ] W}
    (h : ∀ x, f x - g x ∈ LinearMap.range r) (x : Polyvector V) :
    push r (volume G) * push f x = push r (volume G) * push g x := by
  obtain ⟨n, b, hb⟩ := exists_rationalBasis G
  rw [push_volume hb, smul_mul_assoc, smul_mul_assoc, boxes_mul_push (g := g) fun x => ?_]
  rw [Set.range_comp, ← Submodule.map_span, (dualBasis hb).span_eq, Submodule.map_top]
  exact h x

/-- The volume polyvector of a product. -/
theorem volume_prod : (volume (G × H) : Polyvector (G × H →+ ℂ)) =
    push (restrict (.fst G H)) (volume G) * push (restrict (.snd G H)) (volume H) := by
  classical
  obtain ⟨m, g, hg⟩ := exists_rationalBasis G
  obtain ⟨n, h, hh⟩ := exists_rationalBasis H
  let w : Fin m ⊕ Fin n → G × H := Sum.elim (fun i => (g i, 0)) fun j => (0, h j)
  have hw : Function.Bijective fun (φ : G × H →+ ℂ) k => φ (w k) := by
    refine ⟨fun φ ψ e => ?_, fun v => ?_⟩
    · have e₁ : φ.comp (.inl G H) = ψ.comp (.inl G H) := hg.1 (funext fun i => congrFun e (.inl i))
      have e₂ : φ.comp (.inr G H) = ψ.comp (.inr G H) := hh.1 (funext fun i => congrFun e (.inr i))
      rw [← AddMonoidHom.coprod_unique φ, e₁, e₂, AddMonoidHom.coprod_unique]
    · obtain ⟨α, hα⟩ := hg.2 (v ∘ Sum.inl)
      obtain ⟨β, hβ⟩ := hh.2 (v ∘ Sum.inr)
      refine ⟨α.coprod β, funext fun k => ?_⟩
      rcases k with i | j
      · simpa [w] using congrFun hα i
      · simpa [w] using congrFun hβ j
  have hi : (AddSubgroup.closure (Set.range w)).index =
      (AddSubgroup.closure (Set.range g)).index * (AddSubgroup.closure (Set.range h)).index := by
    rw [← AddSubgroup.index_prod]
    congr 1
    refine le_antisymm (AddSubgroup.closure_le _ |>.2 ?_) (AddSubgroup.prod_le_iff.2 ⟨?_, ?_⟩)
    · rintro _ ⟨i | j, rfl⟩
      · exact ⟨AddSubgroup.subset_closure ⟨i, rfl⟩, zero_mem _⟩
      · exact ⟨zero_mem _, AddSubgroup.subset_closure ⟨j, rfl⟩⟩
    · rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact AddSubgroup.subset_closure ⟨.inl i, rfl⟩
    · rw [AddMonoidHom.map_closure, AddSubgroup.closure_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact AddSubgroup.subset_closure ⟨.inr j, rfl⟩
  have hd : Sum.elim (restrict (.fst G H) ∘ dualBasis hg) (restrict (.snd G H) ∘ dualBasis hh) =
      dualBasis hw := by
    refine eq_dualBasis hw fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [w, restrict, dualBasis_apply]
  rw [volume_eq hw, push_volume hg, push_volume hh, hi, ← hd, boxes_sumElim]
  rw [smul_mul_smul_comm, Nat.cast_mul, mul_pow]
  rfl

section Triangle

variable {M U Q : Type*} [AddCommGroup M] [AddCommGroup U] [AddCommGroup Q] [Module.Finite ℤ U]
  [Module.Finite ℤ Q] [Fintype κ]

/-- The volume polyvector of the last group of an exact triangle `M → U → Q` with `M` free. -/
theorem contract_volume (b : Basis κ ℤ M) {f : M →+ U} {p : U →+ Q}
    (h : ∀ u, p u = 0 ↔ ∃ z, f z = u) (h₁ : Function.Injective f → Function.Surjective p)
    (h₂ : ¬ Function.Injective f → ∃ φ : Q →+ ℂ, φ ≠ 0 ∧ φ.comp p = 0) :
    contract (boxes fun k => eval (f (b k))) (volume U : Polyvector (U →+ ℂ)) =
      push (restrict p) (volume Q) := by
  classical
  obtain ⟨n, q, hq⟩ := exists_rationalBasis Q
  by_cases hf : Function.Injective f
  · choose u hu using fun l => h₁ hf (q l)
    have hpf : ∀ z, p (f z) = 0 := fun z => (h _).2 ⟨z, rfl⟩
    have hw : Function.Bijective fun (φ : U →+ ℂ) k => φ (Sum.elim (fun i => f (b i)) u k) := by
      refine ⟨(injective_iff_map_eq_zero (⟨⟨fun (φ : U →+ ℂ) k =>
        φ (Sum.elim (fun i => f (b i)) u k), rfl⟩, fun _ _ => rfl⟩ :
          (U →+ ℂ) →+ κ ⊕ Fin n → ℂ)).2 fun φ hφ => ?_, fun v => ?_⟩
      · have h₀ : φ.comp f = 0 := by
          have := b.ext (f₁ := (φ.comp f).toIntLinearMap) (f₂ := 0) fun i => congrFun hφ (.inl i)
          exact AddMonoidHom.ext fun z => LinearMap.congr_fun this z
        let ψ := AddMonoidHom.liftOfSurjective p (h₁ hf) ⟨φ, fun x hx => by
          obtain ⟨z, rfl⟩ := (h x).1 hx
          exact DFunLike.congr_fun h₀ z⟩
        have hψ : ∀ x, ψ (p x) = φ x := fun x =>
          AddMonoidHom.liftOfRightInverse_comp_apply p _ _ _ x
        have : ψ = 0 := hq.1 (funext fun l => by
          show ψ (q l) = 0
          rw [← hu, hψ]
          exact congrFun hφ (.inr l))
        exact AddMonoidHom.ext fun x => by rw [← hψ, this]; rfl
      · obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible ℂ).extension_property_addMonoidHom f hf
          (b.constr ℤ (v ∘ Sum.inl)).toAddMonoidHom
        obtain ⟨ψ, hψ⟩ := hq.2 fun l => v (.inr l) - φ (u l)
        refine ⟨φ + ψ.comp p, funext fun k => ?_⟩
        rcases k with i | l
        · have := DFunLike.congr_fun hφ (b i)
          simpa [hpf] using this
        · simpa [hu] using congrArg (φ (u l) + ·) (congrFun hψ l)
    have hi : (AddSubgroup.closure (Set.range (Sum.elim (fun i => f (b i)) u))).index =
        (AddSubgroup.closure (Set.range q)).index := by
      have hk : p.ker ≤ AddSubgroup.closure (Set.range (Sum.elim (fun i => f (b i)) u)) := by
        intro x hx
        obtain ⟨z, rfl⟩ := (h x).1 hx
        rw [← b.sum_repr z, map_sum]
        refine AddSubgroup.sum_mem _ fun i _ => ?_
        have hi : f (b i) ∈ AddSubgroup.closure (Set.range (Sum.elim (fun i => f (b i)) u)) :=
          AddSubgroup.subset_closure ⟨.inl i, rfl⟩
        rw [map_zsmul]
        exact AddSubgroup.zsmul_mem _ hi _
      rw [← AddSubgroup.index_comap_of_surjective _ (h₁ hf), ← AddSubgroup.comap_map_eq_self hk]
      congr 2
      rw [AddMonoidHom.map_closure]
      refine le_antisymm ((AddSubgroup.closure_le _).2 ?_) (AddSubgroup.closure_mono ?_)
      · rintro _ ⟨_, ⟨i | l, rfl⟩, rfl⟩
        · rw [Sum.elim_inl, hpf]
          exact zero_mem _
        · rw [Sum.elim_inr, hu]
          exact AddSubgroup.subset_closure ⟨l, rfl⟩
      · rintro _ ⟨l, rfl⟩
        exact ⟨_, ⟨.inr l, rfl⟩, hu l⟩
    have hd : dualBasis hw ∘ Sum.inr = restrict p ∘ dualBasis hq := by
      refine funext fun l => hw.1 (funext fun k => ?_)
      have hl := dualBasis_apply hw (.inr l) k
      refine hl.trans ?_
      rcases k with i | j
      · simp [restrict, hpf]
      · simp [restrict, hu, dualBasis_apply]
    have e : ⇑(dualBasis hw) = Sum.elim (dualBasis hw ∘ Sum.inl) (restrict p ∘ dualBasis hq) := by
      rw [← hd, Sum.elim_comp_inl_inr]
    have hc : contract (boxes fun k => eval (f (b k)))
        ((boxes (dualBasis hw ∘ Sum.inl) : Polyvector (U →+ ℂ)) *
          (boxes (restrict p ∘ dualBasis hq) : Polyvector (U →+ ℂ))) =
        (boxes (restrict p ∘ dualBasis hq) : Polyvector (U →+ ℂ)) := by
      refine contract_boxes_boxes_mul _ _ (fun i => ?_) (fun i j hij => ?_) fun k => ?_
      · exact (dualBasis_apply hw (.inl i) (.inl i)).trans (if_pos rfl)
      · exact (dualBasis_apply hw (.inl j) (.inl i)).trans
          (if_neg fun e => hij (Sum.inl.inj e).symm)
      · rw [← push_boxes]
        refine push_mem_flat (LinearMap.ext fun φ => ?_) _
        exact (congrArg φ (hpf (b k))).trans (map_zero φ)
    rw [volume_eq hw, push_volume hq, hi, e, boxes_sumElim]
    refine (map_smul _ _ _).trans (congrArg _ hc)
  · obtain ⟨φ, hφ, hφp⟩ := h₂ hf
    have e₁ : boxes (fun k => eval (f (b k))) = 0 := by
      refine boxes_eq_zero fun hl => hf ((injective_iff_map_eq_zero f).2 fun z hz => ?_)
      have hs : ∑ k, (b.repr z k : ℂ) • eval (f (b k)) = 0 := by
        refine LinearMap.ext fun φ => ?_
        have := congrArg (φ.comp f) (b.sum_repr z)
        rw [map_sum, AddMonoidHom.comp_apply, hz, map_zero] at this
        simpa [eval] using this
      refine b.ext_elem fun k => ?_
      simpa using Fintype.linearIndependent_iff.1 hl _ hs k
    have e₂ : boxes (restrict p ∘ dualBasis hq) = 0 := by
      refine boxes_eq_zero fun hl => hφ (hq.1 (funext fun k => ?_))
      refine Fintype.linearIndependent_iff.1 hl (fun k => φ (q k)) ?_ k
      have := congrArg (restrict p) (sum_dualBasis hq φ)
      rw [map_sum] at this
      simpa [restrict, hφp] using this
    rw [push_volume hq, e₁, e₂, map_zero, ZeroMemClass.coe_zero, smul_zero, LinearMap.zero_apply]

end Triangle

end FurtherTheory.OddTheory

end
