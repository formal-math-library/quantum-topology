/-
Faces on which the integral of the form vanishes by a reflection.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceVanish
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Faces with a reflection

A trivalent vertex of a collision with two edges inside it can be reflected in the middle of the
other ends of these edges.  The reflection reverses the orientation of the face and changes the
form by an exchange of the two edges, so the integral of the form against a weight of the legs
vanishes.

## Main definitions

* `Jacobi.Invariance.Face.reflect`: the reflection.

## Main results

* `Jacobi.Invariance.Face.density_reflect`
* `Jacobi.Invariance.exists_face_integral_eq_zero`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Convergence

variable {H : Type*} [Fintype H] [DecidableEq H] {M : Type*} [AddCommGroup M] [Module ℝ M]
  {p : H → H} {T : Finset H}

/-- Signs on the differences and their motions come out as the product over the tails. -/
theorem pairForm_signs (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) {e : H → ℝ}
    (he : ∀ h, e h = 1 ∨ e h = -1) (y : H → Space) (L : H → M →ₗ[ℝ] Space) (w : H → M) :
    pairForm hp hT (fun h => e h • y h) (fun h => e h • L h) w =
      (∏ h ∈ T, e h) * pairForm hp hT y L w := by
  simp only [pairForm_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun h _ => ?_)
  rcases he h with h1 | h1
  · simp [h1]
  · simp only [h1, LinearMap.neg_apply, neg_smul, one_smul, neg_one_mul]
    rw [← solidAngleForm_neg]
    simp only [neg_neg]
    have e : (![L h (w (σ (p h))), L h (w (σ h))] : Fin 2 → Space) =
        ![L h (w (σ h)), L h (w (σ (p h)))] ∘ Equiv.swap 0 1 := by
      ext i; fin_cases i <;> simp
    rw [e]
    exact (Manifold.solidAngleForm (y h)).toAlternatingMap.map_swap _ (by decide)

end Jacobi.Convergence

namespace Jacobi.Invariance

open Convergence (Space Config configBasis pairForm)

variable {t s : ℕ} {Γ : CurveFamily} {u₀ : ℝ}

/-- The entry of a trivalent vertex among the configurations. -/
def slotMap (i : Fin t) : Space →L[ℝ] Config t s :=
  (ContinuousLinearMap.inr ℝ (Fin s → ℝ) (Fin t → Space)).comp
    (ContinuousLinearMap.single ℝ (fun _ : Fin t => Space) i)

theorem slotMap_apply (i : Fin t) (X : Space) :
    slotMap (s := s) i X = ((0 : Fin s → ℝ), Pi.single i X) := rfl

/-- A reflection of the entry of one vertex, moved along the others, reverses the orientation. -/
theorem det_reflection (i : Fin t) (Λ : Config t s →ₗ[ℝ] Space)
    (hΛ : ∀ X, Λ (slotMap i X) = 0) :
    LinearMap.det (LinearMap.id + (slotMap (s := s) i : Space →ₗ[ℝ] Config t s).comp
      (Λ - (2 : ℝ) • ((LinearMap.proj i).comp (LinearMap.snd ℝ (Fin s → ℝ) (Fin t → Space))))) =
      -1 := by
  set E : Space →ₗ[ℝ] Config t s := (slotMap (s := s) i : Space →ₗ[ℝ] Config t s)
  set P : Config t s →ₗ[ℝ] Space :=
    (LinearMap.proj i).comp (LinearMap.snd ℝ (Fin s → ℝ) (Fin t → Space))
  have hPE : ∀ X, P (E X) = X := fun X => by simp [P, E, slotMap_apply]
  have hΛE : ∀ X, Λ (E X) = 0 := hΛ
  set M : ℝ → (Config t s →ₗ[ℝ] Config t s) := fun a => LinearMap.id + (a - 1) • E.comp P
  set U : ℝ → (Config t s →ₗ[ℝ] Config t s) := fun a => LinearMap.id + a • E.comp Λ
  have hM : ∀ a, LinearMap.det (M a) = a ^ 3 := fun a => by
    have hb : M a ∘ configBasis = fun b => (if Diagram.vertexOf b = Sum.inl i then a else 1) •
        configBasis b := by
      funext b
      rcases b with ⟨k, j⟩ | l
      · rcases eq_or_ne k i with rfl | hk
        · simp [M, E, P, slotMap_apply, configBasis, Diagram.vertexOf, sub_smul]
        · simp [M, E, P, slotMap_apply, configBasis, Diagram.vertexOf, hk]
      · simp [M, E, P, slotMap_apply, configBasis, Diagram.vertexOf]
    have h := configBasis.det_comp (M a) configBasis
    rw [configBasis.det_self, mul_one, hb, AlternatingMap.map_smul_univ, configBasis.det_self,
      smul_eq_mul, mul_one] at h
    rw [← h, Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp [Diagram.vertexOf, Finset.prod_ite_eq', pow_three]
  have hU : ∀ a b, LinearMap.det (U a) * LinearMap.det (U b) = LinearMap.det (U (a + b)) :=
    fun a b => by
      rw [← LinearMap.det_comp]
      refine congrArg LinearMap.det (LinearMap.ext fun x => ?_)
      simp [U, hΛE, add_smul]
      module
  have hc : LinearMap.det (U 2) = LinearMap.det (U 1) := by
    have h : (M 2).comp (U 1) = (U 2).comp (M 2) := LinearMap.ext fun x => by
      simp [U, M, hPE, hΛE]
      module
    have h' := congrArg LinearMap.det h
    rw [LinearMap.det_comp, LinearMap.det_comp, hM] at h'
    linarith
  have hne : LinearMap.det (U 1) ≠ 0 := left_ne_zero_of_mul (b := LinearMap.det (U (-1)))
    (by rw [hU, add_neg_cancel]; simp [U])
  have h1 : LinearMap.det (U 1) = 1 := by
    refine mul_left_cancel₀ hne ?_
    rw [hU, one_add_one_eq_two, hc, mul_one]
  have hf : LinearMap.id + E.comp (Λ - (2 : ℝ) • P) = (U 1).comp (M (-1)) :=
    LinearMap.ext fun x => by
      simp [U, M, hΛE]
      module
  rw [hf, LinearMap.det_comp, h1, hM]
  norm_num

/-- A graph over the entries of the other vertices has measure zero. -/
theorem volume_slot_eq_zero (i : Fin t) {g : Config t s → Space} (hg : Differentiable ℝ g)
    (hi : ∀ c X, g (c + slotMap i X) = g c) : volume {c : Config t s | c.2 i = g c} = 0 := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  set K : Submodule ℝ (Config t s) := LinearMap.ker
    ((LinearMap.proj i).comp (LinearMap.snd ℝ (Fin s → ℝ) (Fin t → Space)))
  have hK : volume (K : Set (Config t s)) = 0 := by
    refine Measure.addHaar_submodule _ K fun h => ?_
    obtain ⟨X, hX⟩ := exists_ne (0 : Space)
    have h' : slotMap (s := s) i X ∈ K := h ▸ Submodule.mem_top
    simp [K, slotMap_apply, hX] at h'
  refine measure_mono_null (fun c hc => ?_)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume (f := fun c => c + slotMap i (g c))
    (differentiableOn_id.add ((slotMap i).differentiable.comp hg).differentiableOn) hK)
  refine ⟨c + slotMap i (-(c.2 i)), by simp [K, slotMap_apply], ?_⟩
  show c + slotMap i (-(c.2 i)) + slotMap i (g (c + slotMap i (-(c.2 i)))) = c
  rw [hi, ← (hc : c.2 i = g c)]
  simp

namespace Face

variable (F : Face t s) {i : Fin t}

/-- The reflection of a vertex in the middle of two others. -/
def reflect (γ : ℝ → Space) (i : Fin t) (p q : Fin t ⊕ Fin s) (c : Config t s) : Config t s :=
  c + slotMap i (F.screen γ c p + F.screen γ c q - (2 : ℝ) • c.2 i)

theorem screen_add_slot (γ : ℝ → Space) (c : Config t s) (X : Space) {x : Fin t ⊕ Fin s}
    (hx : x ≠ Sum.inl i) : F.screen γ (c + slotMap i X) x = F.screen γ c x := by
  have hb : F.baseParam (c + slotMap i X) = F.baseParam c := by
    simp [baseParam, slotMap_apply]
  simp only [screen, hb]
  rcases x with k | l
  · simp [slotMap_apply, show k ≠ i from fun e => hx (e ▸ rfl)]
  · simp [slotMap_apply]

theorem position_add_slot (γ : ℝ → Space) (c : Config t s) (X : Space) {x : Fin t ⊕ Fin s}
    (hx : x ≠ Sum.inl i) :
    Diagram.knotPosition γ (c + slotMap i X) x = Diagram.knotPosition γ c x := by
  rcases x with k | l
  · simp [Diagram.knotPosition, slotMap_apply, show k ≠ i from fun e => hx (e ▸ rfl)]
  · simp [Diagram.knotPosition, slotMap_apply]

variable {F} {p q : Fin t ⊕ Fin s} (hv : Sum.inl i ∈ F.moving) (hp : p ≠ Sum.inl i)
  (hq : q ≠ Sum.inl i)

theorem reflect_fst (γ : ℝ → Space) (c : Config t s) : (F.reflect γ i p q c).1 = c.1 := by
  simp [reflect, slotMap_apply]

theorem screen_reflect_of_ne (γ : ℝ → Space) (c : Config t s) {x : Fin t ⊕ Fin s}
    (hx : x ≠ Sum.inl i) : F.screen γ (F.reflect γ i p q c) x = F.screen γ c x :=
  F.screen_add_slot γ c _ hx

include hv in
theorem screen_reflect (γ : ℝ → Space) (c : Config t s) :
    F.screen γ (F.reflect γ i p q c) (Sum.inl i) =
      F.screen γ c p + F.screen γ c q - F.screen γ c (Sum.inl i) := by
  have h : ∀ c : Config t s, F.screen γ c (Sum.inl i) = c.2 i := fun c => by simp [screen, hv]
  simp only [h, reflect, slotMap_apply, Prod.snd_add, Pi.add_apply, Pi.single_eq_same]
  module

include hv in
theorem collapsed_reflect (γ : ℝ → Space) (c : Config t s) (x : Fin t ⊕ Fin s) :
    F.collapsed γ (F.reflect γ i p q c) x = F.collapsed γ c x := by
  by_cases hx : x ∈ F.A
  · simp only [collapsed, if_pos hx, basePoint]
    exact position_add_slot γ c _ (Ne.symm (F.mem_moving.1 hv).2)
  · simp only [collapsed, if_neg hx]
    exact position_add_slot γ c _ fun e => hx (e ▸ (F.mem_moving.1 hv).1)

include hp hq in
theorem reflect_reflect (γ : ℝ → Space) (c : Config t s) :
    F.reflect γ i p q (F.reflect γ i p q c) = c := by
  conv_lhs => rw [reflect]
  rw [screen_reflect_of_ne γ c hp, screen_reflect_of_ne γ c hq]
  simp only [reflect, slotMap_apply, Prod.snd_add, Pi.add_apply, Pi.single_eq_same]
  rw [add_assoc, add_eq_left, Prod.mk_add_mk, add_zero, ← Pi.single_add, Prod.mk_eq_zero,
    Pi.single_eq_zero_iff]
  exact ⟨rfl, by module⟩

theorem contDiff_reflect : ContDiff ℝ ∞ (F.reflect (Γ.curve u₀) i p q) :=
  contDiff_id.add ((slotMap i).contDiff.comp (((F.contDiff_screen Γ u₀ p).add
    (F.contDiff_screen Γ u₀ q)).sub (((contDiff_apply ℝ Space i).comp contDiff_snd).const_smul 2)))

include hp hq in
theorem det_reflect (c : Config t s) :
    LinearMap.det (fderiv ℝ (F.reflect (Γ.curve u₀) i p q) c : Config t s →ₗ[ℝ] Config t s) =
      -1 := by
  set g := fun c => F.screen (Γ.curve u₀) c p + F.screen (Γ.curve u₀) c q with hg
  have hgd : DifferentiableAt ℝ g c :=
    ((F.contDiff_screen Γ u₀ p).add (F.contDiff_screen Γ u₀ q)).differentiable (by simp) c
  set P : Config t s →L[ℝ] Space := (ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ (Fin s → ℝ) (Fin t → Space))
  have hσ : HasFDerivAt (F.reflect (Γ.curve u₀) i p q)
      (ContinuousLinearMap.id ℝ _ + (slotMap i).comp (fderiv ℝ g c - (2 : ℝ) • P)) c :=
    (hasFDerivAt_id c).add ((slotMap i).hasFDerivAt.comp c
      (hgd.hasFDerivAt.sub (P.hasFDerivAt.const_smul (2 : ℝ))))
  have hΛ : ∀ X, fderiv ℝ g c (slotMap i X) = 0 := fun X => by
    have h1 : HasDerivAt (fun r : ℝ => c + r • slotMap i X) (slotMap i X) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (slotMap (s := s) i X)).const_add c
    have h2 := hgd.hasFDerivAt.comp_hasDerivAt_of_eq
      (f := fun r : ℝ => c + r • slotMap i X) (0 : ℝ) h1 (by simp)
    refine h2.unique ((hasDerivAt_const (0 : ℝ) (g c)).congr_of_eventuallyEq
      (Eventually.of_forall fun r => ?_))
    simp only [Function.comp_apply, hg, ← map_smul, F.screen_add_slot _ c _ hp,
      F.screen_add_slot _ c _ hq]
  rw [hσ.fderiv]
  exact det_reflection i (fderiv ℝ g c : Config t s →ₗ[ℝ] Space) hΛ

variable {D : Diagram (Fin t) (Fin s)} {T : Finset (HalfEdge (Fin t) (Fin s))}
  (hT : D.IsEdgeDirection T) (V : Variation Γ u₀)

/-- **The reflection changes the sign of the form.** -/
theorem density_reflect (hD : D.IsLoopFree) (hv : Sum.inl i ∈ F.moving) {j₀ j₁ j₂ : Fin 3}
    (hj : ∀ j, j = j₀ ∨ j = j₁ ∨ j = j₂) (hj12 : j₁ ≠ j₂)
    (h0 : Diagram.vertexOf (D.pair (Sum.inl (i, j₀))) ∉ F.A)
    (hp' : Diagram.vertexOf (D.pair (Sum.inl (i, j₁))) = p)
    (hq' : Diagram.vertexOf (D.pair (Sum.inl (i, j₂))) = q) (h1 : p ∈ F.A) (h2 : q ∈ F.A)
    {ρ : Config t s → ℝ} (c : Config t s)
    (hinv : ∀ c, ρ (F.reflect (Γ.curve u₀) i p q c) = ρ c)
    (hρ : DifferentiableAt ℝ ρ (F.reflect (Γ.curve u₀) i p q c)) :
    F.density V D hT ρ (F.reflect (Γ.curve u₀) i p q c) = -F.density V D hT ρ c := by
  set hb : HalfEdge (Fin t) (Fin s) := Sum.inl (i, j₁) with hbdef
  set hk : HalfEdge (Fin t) (Fin s) := Sum.inl (i, j₂) with hkdef
  have hp : p ≠ Sum.inl i := hp' ▸ hD hb
  have hq : q ≠ Sum.inl i := hq' ▸ hD hk
  set σ := F.reflect (Γ.curve u₀) i p q with hσdef
  have hvb : Diagram.vertexOf hb = Sum.inl i := rfl
  have hvk : Diagram.vertexOf hk = Sum.inl i := rfl
  have hviA : Sum.inl i ∈ F.A := (F.mem_moving.1 hv).1
  have hbk : hb ≠ hk := by simp [hbdef, hkdef, hj12]
  have hbk' : D.pair hb ≠ D.pair hk := D.pair.injective.ne hbk
  have hbpk : hb ≠ D.pair hk := fun e => hq (hq'.symm.trans (congrArg Diagram.vertexOf e).symm)
  have hkpb : hk ≠ D.pair hb := fun e => hp (hp'.symm.trans (congrArg Diagram.vertexOf e).symm)
  set π : Equiv.Perm (HalfEdge (Fin t) (Fin s)) :=
    Equiv.swap hb hk * Equiv.swap (D.pair hb) (D.pair hk) with hπ
  set S : Finset (HalfEdge (Fin t) (Fin s)) := {hb, hk, D.pair hb, D.pair hk} with hS
  set e : HalfEdge (Fin t) (Fin s) → ℝ := fun h => if h ∈ S then -1 else 1 with he
  have hfix : ∀ h, h ∉ S → π h = h := fun h hh => by
    simp only [hS, Finset.mem_insert, Finset.mem_singleton, not_or] at hh
    simp [hπ, Equiv.swap_apply_of_ne_of_ne, hh]
  have hπb : π hb = hk := by
    simp [hπ, Equiv.swap_apply_of_ne_of_ne (D.pair_ne hb).symm hbpk]
  have hπk : π hk = hb := by
    simp [hπ, Equiv.swap_apply_of_ne_of_ne hkpb (D.pair_ne hk).symm]
  have hπpb : π (D.pair hb) = D.pair hk := by
    simp [hπ, Equiv.swap_apply_of_ne_of_ne hbpk.symm (D.pair_ne hk)]
  have hπpk : π (D.pair hk) = D.pair hb := by
    simp [hπ, Equiv.swap_apply_of_ne_of_ne (D.pair_ne hb) hkpb.symm]
  have hSpair : ∀ h, D.pair h ∈ S ↔ h ∈ S := fun h => by
    simp only [hS, Finset.mem_insert, Finset.mem_singleton, D.pair_eq_iff, D.pair_pair]
    tauto
  have hπpair : ∀ h, D.pair (π h) = π (D.pair h) := fun h => by
    by_cases hh : h ∈ S
    · simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl <;> simp [hπb, hπk, hπpb, hπpk]
    · rw [hfix h hh, hfix _ (mt (hSpair h).1 hh)]
  have hrel : ∀ h u x, F.edgeDiff V D h (u, σ x) = e h • F.edgeDiff V D (π h) (u, x) := by
    have hat : ∀ h : HalfEdge (Fin t) (Fin s), Diagram.vertexOf h = Sum.inl i →
        h ∈ S ∨ Diagram.vertexOf (D.pair h) ∉ F.A := by
      rintro (⟨k, j⟩ | l) hh
      · obtain rfl : k = i := by simpa [Diagram.vertexOf] using hh
        rcases hj j with rfl | rfl | rfl
        · exact Or.inr h0
        · exact Or.inl (by simp [hS, hbdef])
        · exact Or.inl (by simp [hS, hkdef])
      · simp [Diagram.vertexOf] at hh
    have hB : ∀ x, F.basePoint (Γ.curve u₀) (F.reflect (Γ.curve u₀) i p q x) =
        F.basePoint (Γ.curve u₀) x := fun x => by
      have := collapsed_reflect hv (p := p) (q := q) (Γ.curve u₀) x (Sum.inl i)
      simpa [collapsed, hviA] using this
    have hfour : ∀ u x, F.edgeDiff V D hb (u, σ x) = -F.edgeDiff V D hk (u, x) ∧
        F.edgeDiff V D hk (u, σ x) = -F.edgeDiff V D hb (u, x) := fun u x => by
      simp only [edgeDiff, hvb, hvk, hp', hq', if_pos (And.intro hviA h1),
        if_pos (And.intro hviA h2), hB,
        hσdef, screen_reflect hv, screen_reflect_of_ne _ _ hp, screen_reflect_of_ne _ _ hq,
        ← map_neg]
      exact ⟨congrArg _ (by module), congrArg _ (by module)⟩
    intro h u x
    by_cases hh : h ∈ S
    · simp only [he, if_pos hh]
      simp only [hS, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl <;>
        simp [hπb, hπk, hπpb, hπpk, edgeDiff_pair, hfour]
    · simp only [he, if_neg hh, one_smul, hfix h hh]
      by_cases hA : Diagram.vertexOf h ∈ F.A ∧ Diagram.vertexOf (D.pair h) ∈ F.A
      · have n1 : Diagram.vertexOf h ≠ Sum.inl i := fun e1 =>
          (hat h e1).elim hh (· hA.2)
        have n2 : Diagram.vertexOf (D.pair h) ≠ Sum.inl i := fun e2 =>
          (hat _ e2).elim (mt (hSpair h).1 hh) fun h3 => h3 (by rw [D.pair_pair]; exact hA.1)
        simp only [edgeDiff, if_pos hA, hB, hσdef, screen_reflect_of_ne _ _ n1,
          screen_reflect_of_ne _ _ n2]
      · simp only [edgeDiff, if_neg hA, hσdef, collapsed_reflect hv]
  set y := fun h => F.edgeDiff V D h (u₀, c)
  set L := fun h => (fderiv ℝ (F.edgeDiff V D h) (u₀, c) : ℝ × Config t s →ₗ[ℝ] Space) with hL
  set Φ : Config t s → (Config t s →ₗ[ℝ] ℝ × Config t s) := fun x =>
    (fderiv ℝ ρ x : Config t s →ₗ[ℝ] ℝ).prod LinearMap.id
  set w := fun b => (fderiv ℝ ρ c (configBasis b), configBasis b)
  set A' := fderiv ℝ σ c with hA'
  have hσd : HasFDerivAt σ A' c :=
    ((contDiff_reflect (F := F) (i := i) (p := p) (q := q)).differentiable (by simp)
      c).hasFDerivAt
  have hρσ : ∀ x, fderiv ℝ ρ (σ c) (A' x) = fderiv ℝ ρ c x := fun x => by
    have h := hρ.hasFDerivAt.comp c hσd
    rw [show ρ ∘ σ = ρ from funext hinv] at h
    rw [h.fderiv]
    rfl
  have hLσ : ∀ h x, fderiv ℝ (F.edgeDiff V D h) (u₀, σ c)
      (fderiv ℝ ρ (σ c) (A' x), A' x) = e h • L (π h) (fderiv ℝ ρ c x, x) := fun h x => by
    have h3 : HasFDerivAt (fun z : ℝ × Config t s => (z.1, σ z.2))
        ((ContinuousLinearMap.fst ℝ ℝ (Config t s)).prod
          (A'.comp (ContinuousLinearMap.snd ℝ ℝ (Config t s)))) (u₀, c) :=
      hasFDerivAt_fst.prodMk (HasFDerivAt.comp (f := fun z : ℝ × Config t s => z.2) (u₀, c) hσd
        hasFDerivAt_snd)
    have h4 := HasFDerivAt.comp (f := fun z : ℝ × Config t s => (z.1, σ z.2)) (u₀, c)
      ((F.contDiff_edgeDiff (V := V) (D := D) h).differentiable (by simp) (u₀, σ c)).hasFDerivAt h3
    have h5 := ((F.contDiff_edgeDiff (V := V) (D := D) (π h)).differentiable (by simp)
      (u₀, c)).hasFDerivAt.const_smul (e h)
    have := DFunLike.congr_fun (h4.unique (h5.congr_of_eventuallyEq
      (Eventually.of_forall fun z => hrel h z.1 z.2))) (fderiv ℝ ρ c x, x)
    simpa [hρσ, hL] using this
  have hpI := Convergence.pair_involutive D
  have hT' := Convergence.mem_iff_pair_notMem hT
  have hTπ : ∀ h, h ∈ T.map π.toEmbedding ↔ D.pair h ∉ T.map π.toEmbedding := fun h => by
    obtain ⟨h, rfl⟩ := π.surjective h
    simp [hπpair, hT' h]
  have hy : ∀ h, y (D.pair h) = -y h := fun h => F.edgeDiff_pair V D h _
  have hLp : ∀ h, L (D.pair h) = -L h := fun h => by
    simp [hL, F.fderiv_edgeDiff_pair V D h]
  have hsign : Equiv.Perm.sign π = 1 := by
    simp [hπ, Equiv.Perm.sign_swap hbk, Equiv.Perm.sign_swap hbk']
  have hperm : pairForm hpI hT' (y ∘ π) (L ∘ π) w = pairForm hpI hT' y L w := by
    have h := Convergence.pairForm_rename hpI hT' hpI hTπ π hπpair rfl y L (w ∘ π.symm)
    rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at h
    rw [← h, AlternatingMap.map_perm, Equiv.Perm.sign_symm, hsign, one_smul,
      Convergence.pairForm_tails hpI hT' hTπ hy hLp]
  have hprod : ∏ h ∈ T, e h = 1 := by
    simp only [he, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
    have : T.filter (· ∈ S) = S.filter (· ∈ T) := by ext; simp [and_comm]
    rw [this]
    have eb : D.pair hb ∈ T ↔ hb ∉ T := by simp [hT' (D.pair hb)]
    have ek : D.pair hk ∈ T ↔ hk ∉ T := by simp [hT' (D.pair hk)]
    by_cases b1 : hb ∈ T <;> by_cases k1 : hk ∈ T <;>
      simp [hS, Finset.filter_insert, Finset.filter_singleton, b1, k1, eb, ek, hbk, hbk', hbpk,
        Finset.card_pair hkpb]
  have hkey : pairForm hpI hT' (fun h => F.edgeDiff V D h (u₀, σ c))
        (fun h => (fderiv ℝ (F.edgeDiff V D h) (u₀, σ c) : ℝ × Config t s →ₗ[ℝ] Space))
        (fun b => (fderiv ℝ ρ (σ c) (configBasis b), configBasis b)) =
      -pairForm hpI hT' y L w := by
    have hd := Convergence.pairForm_comp hpI hT' (fun h => F.edgeDiff V D h (u₀, σ c))
      (fun h => (fderiv ℝ (F.edgeDiff V D h) (u₀, σ c) : ℝ × Config t s →ₗ[ℝ] Space).comp
        (Φ (σ c))) configBasis (A' : Config t s →ₗ[ℝ] Config t s)
    rw [hA', det_reflect hp hq, neg_one_mul, ← hA', Convergence.pairForm_congr hpI hT'
      (L' := fun h => (e h • L (π h)).comp (Φ c)) configBasis
      (y' := fun h => e h • y (π h)) (fun h _ => hrel h u₀ c) fun h _ b => hLσ h _] at hd
    rw [← hperm, ← one_mul (pairForm hpI hT' (y ∘ π) _ _), ← hprod, ← Convergence.pairForm_signs
      hpI hT' (fun h => by simp only [he]; split_ifs <;> simp), eq_neg_iff_add_eq_zero,
      ← eq_neg_iff_add_eq_zero, ← neg_eq_iff_eq_neg]
    simp only [Convergence.pairForm_apply, LinearMap.comp_apply] at hd ⊢
    simpa [Φ, w] using hd.symm
  exact (congrArg (((2 : ℝ) ^ T.card)⁻¹ * ·) hkey).trans (mul_neg _ _)

theorem isGauge_screen {w : Fin t ⊕ Fin s} (hw : w ∈ F.moving) :
    F.IsGauge (Γ.curve u₀) fun c => Real.log ‖F.screen (Γ.curve u₀) c w‖ where
  smooth c hc := ((F.contDiff_screen Γ u₀ w).contDiffAt.norm ℝ (screen_ne_zero hc hw)).log
    (norm_ne_zero_iff.2 (screen_ne_zero hc hw))
  scale c hc μ hμ := by
    rw [screen_scale, norm_smul, Real.norm_of_nonneg hμ.le,
      Real.log_mul hμ.ne' (norm_ne_zero_iff.2 (screen_ne_zero hc hw)), add_comm]

theorem measurableSet_window_screen (w : Fin t ⊕ Fin s) :
    MeasurableSet (F.window (Γ.curve u₀) fun c => Real.log ‖F.screen (Γ.curve u₀) c w‖) := by
  refine (F.isOpen_domain Γ u₀).measurableSet.inter (MeasurableSet.inter ?_ ?_)
  · have he : {c : Config t s | ∀ l, Sum.inr l ∉ F.moving → c.1 l ∈ Ico 0 (2 * Real.pi)} =
        ⋂ l, ⋂ _ : Sum.inr l ∉ F.moving, (fun c : Config t s => c.1 l) ⁻¹' Ico 0 (2 * Real.pi) := by
      ext; simp
    refine (congrArg MeasurableSet he).mpr
      (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => ?_)
    exact ((continuous_apply l).comp continuous_fst).measurable measurableSet_Ico
  · exact (Real.measurable_log.comp (F.contDiff_screen Γ u₀ w).continuous.norm.measurable)
      measurableSet_Ioo

end Face

/-- **The integral on a face vanishes when a trivalent vertex of a collision of at least three
meets exactly two edges inside it**, for a suitable anchor and gauge. -/
theorem exists_face_integral_eq_zero (V : Variation Γ u₀) {D : Diagram (Fin t) (Fin s)}
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) (hD : D.IsLoopFree)
    {A : Finset (Fin t ⊕ Fin s)} (h3 : 3 ≤ A.card) {i : Fin t} (hi : Sum.inl i ∈ A)
    (hout : (Finset.univ.filter fun j : Fin 3 =>
      Diagram.vertexOf (D.pair (Sum.inl (i, j))) ∉ A).card = 1) :
    ∃ F : Face t s, F.A = A ∧ ∃ ρ, F.IsGauge (Γ.curve u₀) ρ ∧
      ∀ qA : Config t s → ℝ, (∀ c c' : Config t s, c.1 = c'.1 → qA c = qA c') →
        ∫ c in F.window (Γ.curve u₀) ρ, qA c * F.density V D hT ρ c = 0 := by
  obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.1 hout
  have hmem : ∀ j, Diagram.vertexOf (D.pair (Sum.inl (i, j))) ∉ A ↔ j = j₀ := fun j => by
    simpa using Finset.ext_iff.1 hj₀ j
  obtain ⟨h0, h1, h2, hj, hj12⟩ : Diagram.vertexOf (D.pair (Sum.inl (i, j₀))) ∉ A ∧
      Diagram.vertexOf (D.pair (Sum.inl (i, j₀ + 1))) ∈ A ∧
      Diagram.vertexOf (D.pair (Sum.inl (i, j₀ + 2))) ∈ A ∧
      (∀ j, j = j₀ ∨ j = j₀ + 1 ∨ j = j₀ + 2) ∧ j₀ + 1 ≠ j₀ + 2 := by
    have hne : ∀ a : Fin 3, a + 1 ≠ a ∧ a + 2 ≠ a ∧ a + 1 ≠ a + 2 ∧
        ∀ b, b = a ∨ b = a + 1 ∨ b = a + 2 := by decide
    exact ⟨(hmem _).2 rfl, by_contra fun h => (hne j₀).1 ((hmem _).1 h),
      by_contra fun h => (hne j₀).2.1 ((hmem _).1 h), (hne j₀).2.2.2, (hne j₀).2.2.1⟩
  set p := Diagram.vertexOf (D.pair (Sum.inl (i, j₀ + 1)))
  set q := Diagram.vertexOf (D.pair (Sum.inl (i, j₀ + 2)))
  have hp : p ≠ Sum.inl i := hD _
  have hq : q ≠ Sum.inl i := hD _
  obtain ⟨a, ha, hai, hleg⟩ : ∃ a ∈ A, a ≠ Sum.inl i ∧
      ∀ l, Sum.inr l ∈ A → ∃ l', a = Sum.inr l' := by
    by_cases hl : ∃ l, Sum.inr l ∈ A
    · obtain ⟨l, hl⟩ := hl
      exact ⟨Sum.inr l, hl, by simp, fun _ _ => ⟨l, rfl⟩⟩
    · exact ⟨p, h1, hp, fun l h => absurd ⟨l, h⟩ hl⟩
  set F : Face t s := ⟨A, a, ha, by omega, hleg⟩ with hF
  have hv : Sum.inl i ∈ F.moving := F.mem_moving.2 ⟨hi, hai.symm⟩
  obtain ⟨w, hw, hwi⟩ : ∃ w ∈ F.moving, w ≠ Sum.inl i := by
    refine Finset.exists_mem_ne ?_ _
    rw [Face.moving, Finset.card_erase_of_mem F.a_mem]
    show 1 < A.card - 1
    omega
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  set γ := Γ.curve u₀
  set ρ : Config t s → ℝ := fun c => Real.log ‖F.screen γ c w‖
  refine ⟨F, rfl, ρ, Face.isGauge_screen hw, fun qA hqA => ?_⟩
  set σ := F.reflect γ i p q
  have hinv : ∀ c, ρ (σ c) = ρ c := fun c => by
    simp only [ρ, σ, Face.screen_reflect_of_ne γ c hwi]
  set W := F.window γ ρ
  set W' := W ∩ σ ⁻¹' W
  have hWm : MeasurableSet W := Face.measurableSet_window_screen w
  have hσc : ContDiff ℝ ∞ σ := Face.contDiff_reflect
  have hW'm : MeasurableSet W' := hWm.inter (hσc.continuous.measurable hWm)
  have hnull : volume (W \ W') = 0 := by
    refine measure_mono_null (t := ⋃ x ∈ F.A.erase (Sum.inl i),
      {c : Config t s | c.2 i = F.screen γ c p + F.screen γ c q - F.screen γ c x})
      (fun c hc => ?_) ((measure_biUnion_null_iff (F.A.erase _).countable_toSet).2 fun x hx =>
        volume_slot_eq_zero i ((((F.contDiff_screen Γ u₀ p).add (F.contDiff_screen Γ u₀ q)).sub
          (F.contDiff_screen Γ u₀ x)).differentiable (by simp)) fun c X => by
            rw [F.screen_add_slot γ c X hp, F.screen_add_slot γ c X hq,
              F.screen_add_slot γ c X (Finset.mem_erase.1 hx).1])
    obtain ⟨hcW, hcn⟩ := hc
    by_contra hnot
    simp only [mem_iUnion, not_exists] at hnot
    refine hcn ⟨hcW, ⟨fun x hx y hy hxy => ?_, fun x y hxy => ?_⟩, fun l hl => ?_, ?_⟩
    · have hS : F.screen γ c (Sum.inl i) = c.2 i := by simp [Face.screen, hv]
      rcases eq_or_ne x (Sum.inl i) with rfl | nx <;> rcases eq_or_ne y (Sum.inl i) with rfl | ny
      · rfl
      · rw [Face.screen_reflect hv, Face.screen_reflect_of_ne γ c ny, hS] at hxy
        refine absurd ?_ (hnot y (Finset.mem_erase.2 ⟨ny, hy⟩))
        show c.2 i = _
        linear_combination (norm := module) -hxy
      · rw [Face.screen_reflect hv, Face.screen_reflect_of_ne γ c nx, hS] at hxy
        refine absurd ?_ (hnot x (Finset.mem_erase.2 ⟨nx, hx⟩))
        show c.2 i = _
        linear_combination (norm := module) hxy
      · rw [Face.screen_reflect_of_ne γ c nx, Face.screen_reflect_of_ne γ c ny] at hxy
        exact hcW.1.1 hx hy hxy
    · rw [Face.collapsed_reflect hv, Face.collapsed_reflect hv] at hxy
      exact hcW.1.2 x y hxy
    · rw [Face.reflect_fst]
      exact hcW.2.1 l hl
    · rw [hinv]
      exact hcW.2.2
  have hWW' : W =ᵐ[volume] W' :=
    ae_eq_set.2 ⟨hnull, by simp [W', Set.sdiff_eq_empty.2 (inter_subset_left (s := W))]⟩
  rw [setIntegral_congr_set hWW']
  set f := fun c => qA c * F.density V D hT ρ c
  have hinvol : ∀ c, σ (σ c) = c := Face.reflect_reflect hp hq γ
  have himage : σ '' W' = W' := by
    ext c
    refine ⟨?_, fun hc => ⟨σ c, ⟨hc.2, ?_⟩, hinvol c⟩⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨hc.2, by simpa [hinvol] using hc.1⟩
    · simpa [hinvol] using hc.1
  have hsub := integral_image_eq_integral_abs_det_fderiv_smul volume hW'm (f' := fderiv ℝ σ)
    (fun c _ => (hσc.differentiable (by simp) c).hasFDerivAt.hasFDerivWithinAt)
    (Function.Involutive.injective hinvol).injOn f
  rw [himage] at hsub
  have hneg : ∫ c in W', |(fderiv ℝ σ c).det| • f (σ c) = -∫ c in W', f c := by
    rw [← integral_neg]
    refine setIntegral_congr_fun hW'm fun c hc => ?_
    rw [ContinuousLinearMap.det, show LinearMap.det (fderiv ℝ σ c : Config t s →ₗ[ℝ] Config t s) =
      -1 from Face.det_reflect hp hq c, abs_neg, abs_one, one_smul]
    simp only [f]
    rw [hqA (σ c) c (Face.reflect_fst γ c), Face.density_reflect (F := F) hT V hD hv hj hj12 h0
      rfl rfl h1 h2 c hinv (((Face.isGauge_screen hw).smooth _ hc.2.1).differentiableAt (by simp)),
      mul_neg]
  linarith

end Jacobi.Invariance
