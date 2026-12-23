/-
The labelling basis of a cyclic module over the variables of points.
-/
import Canon.Lemmas.Khovanov.EdgeRigidity
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Cyclic modules over the variables of points have the basis of the labellings

Let commuting operators of square zero, one for each point, be equal at points of the same circle,
let one vector generate the space under them and let the dimension be two to the number of
circles.  Then the space has a basis indexed by the labellings of the circles on which the
operator of a point is the marking of its circle.  This is how the flat kernels of Cautis and
Kamnitzer become the vertices of Khovanov's cube.

## Main results

* `KhovanovB.CubeCommutes.exists_labelling_basis`: the basis.
* `KhovanovB.CubeCommutes.markCommutes_repr`: the matrix of an intertwiner commutes with the
  markings.
* `KhovanovB.CubeCommutes.labelling_mem`: the degrees of the basis.
* `KhovanovB.CubeCommutes.exists_repr_ne_zero_of_ker_le`,
  `KhovanovB.CubeCommutes.exists_repr_ne_zero_of_range_le`: the maps along the edges are not zero.
-/

namespace KhovanovB.CubeCommutes

open Finset Function

variable {K V W X A B : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [DecidableEq A] [DecidableEq B]

/-- The vectors of a basis on which the operators `x` are the markings along `f`. -/
def ActsByMarking (f : X → A) (x : X → Module.End K V) (b : (A → Bool) → V) : Prop :=
  ∀ e ℓ, x e (b ℓ) = if ℓ (f e) = true then 0 else b (update ℓ (f e) true)

/-- **A cyclic space of the dimension of the labellings has their basis.** -/
theorem exists_labelling_basis [Fintype A] {f : X → A} (hf : Surjective f)
    (x : X → Module.End K V) (hsq : ∀ e, x e * x e = 0) (hcomm : ∀ e e', Commute (x e) (x e'))
    (hcircle : ∀ e e', f e = f e' → x e = x e') (v : V)
    (hgen : ∀ S : Submodule K V, v ∈ S → (∀ e, ∀ u ∈ S, x e u ∈ S) → S = ⊤)
    (hdim : Module.finrank K V = 2 ^ Fintype.card A) :
    ∃ b : Module.Basis (A → Bool) K V, b (fun _ => false) = v ∧ ActsByMarking f x b := by
  obtain ⟨σ, hσ⟩ := hf.hasRightInverse
  have hc : ∀ S : Finset A, (S : Set A).Pairwise (Commute on fun a => x (σ a)) :=
    fun _ a _ a' _ _ => hcomm _ _
  let P : Finset A → Module.End K V := fun S => S.noncommProd (fun a => x (σ a)) (hc S)
  have hins : ∀ S a, a ∉ S → P (insert a S) = x (σ a) * P S := fun S a h =>
    Finset.noncommProd_insert_of_notMem S a _ _ h
  let m : (A → Bool) → V := fun ℓ => P (univ.filter fun a => ℓ a = true) v
  have hm0 : m (fun _ => false) = v := by
    show P (univ.filter fun _ : A => false = true) v = v
    rw [show (univ.filter fun _ : A => false = true) = ∅ by simp,
      show P ∅ = 1 from Finset.noncommProd_empty _ _, Module.End.one_apply]
  have hxe : ∀ e, x e = x (σ (f e)) := fun e => hcircle _ _ (hσ (f e)).symm
  have hact : ActsByMarking f x m := fun e ℓ => by
    set a := f e with ha
    set S := univ.filter fun c => ℓ c = true with hS
    rw [hxe e]
    split_ifs with h
    · have hmem : a ∈ S := by simpa [hS] using h
      show x (σ a) (P S v) = 0
      have hP : x (σ a) * P S = 0 := by
        rw [← Finset.insert_erase hmem, hins _ _ (Finset.notMem_erase a S), ← mul_assoc, hsq,
          zero_mul]
      exact congrArg (fun T : Module.End K V => T v) hP
    · have hmem : a ∉ S := by simpa [hS] using h
      have hup : (univ.filter fun c => update ℓ a true c = true) = insert a S := by
        ext c
        by_cases hc : c = a <;> simp [hS, hc]
      show x (σ a) (P S v) = P (univ.filter fun c => update ℓ a true c = true) v
      rw [hup, hins _ _ hmem, Module.End.mul_apply]
  have hspan : Submodule.span K (Set.range m) = ⊤ := by
    refine hgen _ (Submodule.subset_span ⟨fun _ => false, hm0⟩) fun e u hu => ?_
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨ℓ, rfl⟩ := hu
      rw [hact e ℓ]
      split_ifs
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add u u' _ _ h h' => rw [map_add]; exact Submodule.add_mem _ h h'
    | smul r u _ h => rw [map_smul]; exact Submodule.smul_mem _ r h
  have hcard : Fintype.card (A → Bool) = Module.finrank K V := by simp [hdim]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank m hspan.ge hcard, ?_, fun e ℓ => ?_⟩
  · rw [coe_basisOfTopLeSpanOfCardEqFinrank]
    exact hm0
  · simp only [coe_basisOfTopLeSpanOfCardEqFinrank]
    exact hact e ℓ

/-- **The coordinates of a marked vector.** -/
theorem ActsByMarking.repr_apply [Fintype A] {f : X → A} {x : X → Module.End K V}
    {b : Module.Basis (A → Bool) K V} (hb : ActsByMarking f x b) (e : X) (v : V) (ℓ : A → Bool) :
    b.repr (x e v) ℓ = if ℓ (f e) = true then b.repr v (update ℓ (f e) false) else 0 := by
  have hlin : (Finsupp.lapply ℓ) ∘ₗ b.repr.toLinearMap ∘ₗ x e =
      if ℓ (f e) = true then (Finsupp.lapply (update ℓ (f e) false)) ∘ₗ b.repr.toLinearMap
      else 0 := by
    refine b.ext fun k => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, hb e k]
    split_ifs with hk h h
    · have : k ≠ update ℓ (f e) false := fun hk' => by simp [hk'] at hk
      simp [Finsupp.single_eq_of_ne this.symm]
    · simp
    · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
        Module.Basis.repr_self]
      by_cases hk' : k = update ℓ (f e) false
      · subst hk'
        simp [← h]
      · rw [Finsupp.single_eq_of_ne (Ne.symm hk'), Finsupp.single_eq_of_ne]
        rintro rfl
        refine hk' (funext fun z => ?_)
        by_cases hz : z = f e
        · subst hz; simpa using hk
        · simp [hz]
    · simp only [Module.Basis.repr_self, LinearMap.zero_apply]
      rw [Finsupp.single_eq_of_ne]
      rintro rfl
      simp at h
  have h := LinearMap.congr_fun hlin v
  split_ifs with h' <;> simpa [h'] using h

/-- **The matrix of an intertwiner commutes with the markings.** -/
theorem markCommutes_repr [Fintype A] [Fintype B] {f : X → A} {g : X → B}
    {x : X → Module.End K V} {y : X → Module.End K W} {b : Module.Basis (A → Bool) K V}
    {c : Module.Basis (B → Bool) K W} (hb : ActsByMarking f x b) (hc : ActsByMarking g y c)
    (φ : V →ₗ[K] W) (hφ : ∀ e u, φ (x e u) = y e (φ u)) (e : X) :
    MarkCommutes f g (fun ℓ ℓ' => c.repr (φ (b ℓ)) ℓ') e := by
  intro ℓ ℓ'
  have h := congrArg (fun w => c.repr w ℓ') (hφ e (b ℓ))
  rw [hc.repr_apply, hb e ℓ] at h
  rw [← h]
  cases ℓ (f e) <;> simp

omit [DecidableEq A] [DecidableEq B] in
/-- **Neighbouring variables have one square**: a map on which they agree kills only what their
sum kills. -/
theorem sq_eq_sq_of_ker_le (a b : Module.End K V) (hab : Commute a b) (u : V →ₗ[K] W)
    (hu : LinearMap.ker u ≤ LinearMap.ker (a + b)) (h : u ∘ₗ a = u ∘ₗ b) : a * a = b * b := by
  refine sub_eq_zero.1 (LinearMap.ext fun v => ?_)
  rw [hab.mul_self_sub_mul_self_eq]
  refine LinearMap.mem_ker.1 (hu (show (a - b) v ∈ LinearMap.ker u from ?_))
  rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub]
  exact sub_eq_zero.2 (LinearMap.congr_fun h v)

/-- **The sum of two variables is not zero.** -/
theorem ActsByMarking.add_ne_zero [CharZero K] {f : X → A} {x : X → Module.End K V}
    {b : Module.Basis (A → Bool) K V} (hb : ActsByMarking f x b) (e e' : X) :
    x e + x e' ≠ 0 := by
  intro h
  have h := congrArg (fun y : Module.End K V => b.repr (y (b fun _ => false))
    (update (fun _ => false) (f e) true)) h
  simp only [LinearMap.add_apply, hb _ (fun _ => false), Bool.false_eq_true, if_false, map_add,
    Finsupp.add_apply, Module.Basis.repr_self, LinearMap.zero_apply, map_zero,
    Finsupp.zero_apply] at h
  by_cases he : f e' = f e
  · rw [he, Finsupp.single_eq_same] at h
    norm_num at h
  · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne] at h
    · norm_num at h
    · intro h'
      have := congrFun h' (f e)
      simp [Ne.symm he] at this

omit [DecidableEq A] [DecidableEq B] in
/-- A linear map that is not zero has an entry that is not. -/
theorem exists_repr_ne_zero_of_ne_zero [Fintype A] [Fintype B]
    (b : Module.Basis (A → Bool) K V) (c : Module.Basis (B → Bool) K W) {u : V →ₗ[K] W}
    (hu : u ≠ 0) : ∃ ℓ ℓ', c.repr (u (b ℓ)) ℓ' ≠ 0 := by
  by_contra hc
  push Not at hc
  exact hu (b.ext fun ℓ => c.ext_elem fun ℓ' => by simpa using hc ℓ ℓ')

omit [DecidableEq B] in
/-- **A map along an edge is not zero** if it kills only what the sum of the variables at the two
points of the crossing kills. -/
theorem exists_repr_ne_zero_of_ker_le [CharZero K] [Fintype A] [Fintype B] {f : X → A}
    {x : X → Module.End K V} {b : Module.Basis (A → Bool) K V} (c : Module.Basis (B → Bool) K W)
    (hb : ActsByMarking f x b) (e e' : X) (u : V →ₗ[K] W)
    (hu : LinearMap.ker u ≤ LinearMap.ker (x e + x e')) : ∃ ℓ ℓ', c.repr (u (b ℓ)) ℓ' ≠ 0 :=
  exists_repr_ne_zero_of_ne_zero b c fun h => hb.add_ne_zero e e' <|
    LinearMap.ker_eq_top.1 <| top_le_iff.1 <| (LinearMap.ker_eq_top.2 h).symm.le.trans hu

omit [DecidableEq B] in
/-- **A map along an edge is not zero** if it reaches all that the sum of the variables at the two
points of the crossing reaches. -/
theorem exists_repr_ne_zero_of_range_le [CharZero K] [Fintype A] [Fintype B] {f : X → A}
    {x : X → Module.End K V} {b : Module.Basis (A → Bool) K V} (c : Module.Basis (B → Bool) K W)
    (hb : ActsByMarking f x b) (e e' : X) (v : W →ₗ[K] V)
    (hv : LinearMap.range (x e + x e') ≤ LinearMap.range v) :
    ∃ ℓ' ℓ, b.repr (v (c ℓ')) ℓ ≠ 0 :=
  exists_repr_ne_zero_of_ne_zero c b fun h => hb.add_ne_zero e e' <|
    LinearMap.range_eq_bot.1 <| le_bot_iff.1 <| hv.trans (LinearMap.range_eq_bot.2 h).le

/-- **The degrees of the labellings**: a label `true` shifts the degree of the generator by `δ`. -/
theorem labelling_mem {G : Type*} [AddCommMonoid G] [Fintype A] {f : X → A} (hf : Surjective f)
    {x : X → Module.End K V} {b : (A → Bool) → V} (hb : ActsByMarking f x b)
    (deg : G → Submodule K V) (δ d : G) (hv : b (fun _ => false) ∈ deg d)
    (hx : ∀ e n, ∀ u ∈ deg n, x e u ∈ deg (n + δ)) (ℓ : A → Bool) :
    b ℓ ∈ deg (d + (univ.filter fun a => ℓ a = true).card • δ) := by
  suffices key : ∀ S : Finset A, b (fun a => decide (a ∈ S)) ∈ deg (d + S.card • δ) by
    simpa using key (univ.filter fun a => ℓ a = true)
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using hv
  | insert a S ha ih =>
    obtain ⟨e, rfl⟩ := hf a
    have hup : update (fun c => decide (c ∈ S)) (f e) true =
        fun c => decide (c ∈ insert (f e) S) := by
      funext c
      by_cases hc : c = f e <;> simp [hc]
    have h := hx e _ _ ih
    rw [hb e, if_neg (by simpa using ha), hup, add_assoc] at h
    rwa [card_insert_of_notMem ha, succ_nsmul]

end KhovanovB.CubeCommutes
