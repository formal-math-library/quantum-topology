/-
Vanishing, splitting and renaming of antisymmetrised products of direction forms.
-/
import Canon.Lemmas.Jacobi.Convergence.Form
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Rules for the products of direction forms

A product of direction forms vanishes when some of its factors depend on fewer directions than
they have half-edges, and splits when the factors outside a part do not see the vectors of that
part.  It does not depend on the choice of tails, and follows a renaming of the half-edges.

## Main results

* `Jacobi.Convergence.pairForm_eq_zero_of_rank`
* `Jacobi.Convergence.pairForm_split`
* `Jacobi.Convergence.pairForm_tails`
* `Jacobi.Convergence.pairForm_rename`

This file contains lemmas and auxiliary definitions only.
-/

open Manifold

noncomputable section

namespace Jacobi.Convergence

variable {H : Type*} [Fintype H] [DecidableEq H] {M : Type*} [AddCommGroup M] [Module ℝ M]
  {p : H → H} {T : Finset H}

/-- Only the values at the chosen half-edges matter. -/
theorem pairForm_congr (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) {y y' : H → Space}
    {L L' : H → M →ₗ[ℝ] Space} (w : H → M) (hy : ∀ h ∈ T, y h = y' h)
    (hL : ∀ h ∈ T, ∀ a, L h (w a) = L' h (w a)) :
    pairForm hp hT y L w = pairForm hp hT y' L' w := by
  simp only [pairForm_apply]
  refine Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) (Finset.prod_congr rfl fun h hh => ?_)
  rw [hy h hh, hL h hh, hL h hh]

/-- The solid angle form at opposite points, on opposite vectors in the opposite order. -/
theorem solidAngleForm_neg (G A B : Space) :
    solidAngleForm (-G) ![-B, -A] = solidAngleForm G ![A, B] := by
  have h0 : ∀ X Y Z : Space, spaceVolume ![-X, -Y, -Z] = -spaceVolume ![X, Y, Z] := fun X Y Z => by
    have e : (![-X, -Y, -Z] : Fin 3 → Space) = fun i => (-1 : ℝ) • ![X, Y, Z] i := by
      ext i j; fin_cases i <;> simp
    rw [e, spaceVolume.map_smul_univ fun _ => (-1 : ℝ)]
    simp only [Fin.prod_const, smul_eq_mul]
    ring
  have hsw : spaceVolume ![G, B, A] = -spaceVolume ![G, A, B] := by
    have e : (![G, B, A] : Fin 3 → Space) = ![G, A, B] ∘ Equiv.swap 1 2 := by
      ext i j; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
    rw [e]
    exact spaceVolume.toAlternatingMap.map_swap _ (by decide)
  rw [solidAngleForm_apply, solidAngleForm_apply, h0, hsw, norm_neg, neg_neg]

/-- The product does not depend on the choice of tails. -/
theorem pairForm_tails (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) {T' : Finset H}
    (hT' : ∀ h, h ∈ T' ↔ p h ∉ T') {y : H → Space} {L : H → M →ₗ[ℝ] Space}
    (hy : ∀ h, y (p h) = -y h) (hL : ∀ h, L (p h) = -L h) (w : H → M) :
    pairForm hp hT y L w = pairForm hp hT' y L w := by
  simp only [pairForm_apply]
  refine Finset.sum_congr rfl fun σ _ => congrArg (_ * ·) ?_
  refine Finset.prod_bij' (fun h _ => if h ∈ T' then h else p h)
    (fun h _ => if h ∈ T then h else p h) ?_ ?_ ?_ ?_ ?_
  · intro h _
    split_ifs with h'
    · exact h'
    · exact (hT' _).2 (by rwa [hp h])
  · intro h _
    split_ifs with h'
    · exact h'
    · exact (hT _).2 (by rwa [hp h])
  · intro h hh
    by_cases h' : h ∈ T'
    · simp [h', hh]
    · simp [h', hp h, (hT h).1 hh]
  · intro h hh
    by_cases h' : h ∈ T
    · simp [h', hh]
    · simp [h', hp h, (hT' h).1 hh]
  · intro h _
    split_ifs with h'
    · rfl
    · rw [hp h, hy, hL, LinearMap.neg_apply, LinearMap.neg_apply]
      exact (solidAngleForm_neg _ _ _).symm

/-- A renaming of the half-edges renames the vectors. -/
theorem pairForm_rename {H' : Type*} [Fintype H'] [DecidableEq H'] {p' : H' → H'} {T' : Finset H'}
    (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T) (hp' : Function.Involutive p')
    (hT' : ∀ h, h ∈ T' ↔ p' h ∉ T') (g : H ≃ H') (hg : ∀ h, p' (g h) = g (p h))
    (hgT : T' = T.map g.toEmbedding) (y : H' → Space) (L : H' → M →ₗ[ℝ] Space) (w : H' → M) :
    pairForm hp' hT' y L w = pairForm hp hT (y ∘ g) (L ∘ g) (w ∘ g) := by
  simp only [pairForm_apply]
  refine Fintype.sum_equiv g.permCongr.symm _ _ fun σ => ?_
  rw [hgT, Finset.prod_map]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun h _ => ?_)
  · simp [Equiv.Perm.sign_permCongr]
  · simp [hg, Equiv.permCongr_def]

/-- The solid angle form kills the radial direction. -/
theorem solidAngleForm_radial (G : Space) (κ : ℝ) {v : Fin 2 → Space} {i : Fin 2}
    (hv : v i = κ • G) : solidAngleForm G v = 0 := by
  have hcurry : spaceVolume.curryLeft G v = 0 := by
    have hself : spaceVolume (Matrix.vecCons G v) =
        κ • spaceVolume (Function.update (Matrix.vecCons G v) i.succ G) := by
      rw [← spaceVolume.map_update_smul, ← hv,
        show v i = Matrix.vecCons G v i.succ from rfl, Function.update_eq_self]
    refine hself.trans (smul_eq_zero_of_right κ ?_)
    exact spaceVolume.map_eq_zero_of_eq _ (i := 0) (j := i.succ)
      (by simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]) (Fin.succ_ne_zero i).symm
  simp [solidAngleForm, hcurry]

/-- The product vanishes when a combination of the vectors only moves the differences along
themselves. -/
theorem pairForm_eq_zero_of_radial (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (y : H → Space) (L : H → M →ₗ[ℝ] Space) (w : H → M) (c : H → ℝ) {a : H} (ha : c a ≠ 0)
    (hs : ∀ h ∈ T, ∃ κ : ℝ, L h (∑ b, c b • w b) = κ • y h) : pairForm hp hT y L w = 0 := by
  have h0 : pairForm hp hT y L (Function.update w a (∑ b, c b • w b)) = 0 := by
    rw [pairForm_apply]
    refine Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
    by_cases hmem : σ⁻¹ a ∈ T
    · obtain ⟨κ, hκ⟩ := hs _ hmem
      refine Finset.prod_eq_zero hmem (solidAngleForm_radial _ κ (i := 0) ?_)
      simpa using hκ
    · have hmem' : p (σ⁻¹ a) ∈ T := (hT _).2 (by rwa [hp])
      obtain ⟨κ, hκ⟩ := hs _ hmem'
      refine Finset.prod_eq_zero hmem' (solidAngleForm_radial _ κ (i := 1) ?_)
      show L _ (Function.update w a _ (σ (p (p (σ⁻¹ a))))) = _
      rw [hp, Equiv.Perm.inv_def, Equiv.apply_symm_apply, Function.update_self]
      exact hκ
  rw [AlternatingMap.map_update_sum, Finset.sum_eq_single a,
    AlternatingMap.map_update_smul, Function.update_eq_self, smul_eq_mul] at h0
  · exact (mul_eq_zero.1 h0).resolve_left ha
  · intro b _ hb
    rw [AlternatingMap.map_update_smul, (pairForm hp hT y L).map_update_self _ (Ne.symm hb),
      smul_zero]
  · exact fun h => absurd (Finset.mem_univ a) h

/-- The product vanishes when a combination of the vectors is killed by all the maps. -/
theorem pairForm_eq_zero_of_comb (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (y : H → Space) (L : H → M →ₗ[ℝ] Space) (w : H → M) (c : H → ℝ) {a : H} (ha : c a ≠ 0)
    (hs : ∀ h ∈ T, L h (∑ b, c b • w b) = 0) : pairForm hp hT y L w = 0 :=
  pairForm_eq_zero_of_radial hp hT y L w c ha fun h hh => ⟨0, by rw [hs h hh, zero_smul]⟩

/-- An alternating map on vectors each moved by a multiple of one vector. -/
theorem alternatingMap_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Type*}
    [AddCommGroup M] [Module ℝ M] (f : M [⋀^ι]→ₗ[ℝ] ℝ) (v : ι → M) (r : ι → ℝ) (U : M) :
    f (fun i => v i + r i • U) = f v + ∑ j, r j * f (Function.update v j U) := by
  let g : Finset ι → ι → M := fun S i => if i ∈ S then v i + r i • U else v i
  have hupd : ∀ S a, a ∉ S → f (Function.update (g S) a U) = f (Function.update v a U) := by
    intro S a ha
    induction S using Finset.induction_on with
    | empty => simp [g]
    | @insert b S hb ih =>
      have hab : b ≠ a := fun e => ha (e ▸ Finset.mem_insert_self b S)
      have e : Function.update (g (insert b S)) a U =
          Function.update (Function.update (g S) a U) b (v b + r b • U) := by
        funext i
        rcases eq_or_ne i b with rfl | hib
        · simp [g, hab]
        · rcases eq_or_ne i a with rfl | hia <;> simp [g, *]
      have hz : f (Function.update (Function.update (g S) a U) b U) = 0 :=
        f.map_eq_zero_of_eq _ (i := b) (j := a) (by simp [hab.symm]) hab
      have hself : Function.update (Function.update (g S) a U) b (v b) =
          Function.update (g S) a U := by
        rw [Function.update_eq_self_iff]
        simp [g, hb, hab]
      rw [e, AlternatingMap.map_update_add, AlternatingMap.map_update_smul, hz, smul_zero,
        add_zero, hself]
      exact ih fun h => ha (Finset.mem_insert_of_mem h)
  have hmain : ∀ S : Finset ι,
      f (g S) = f v + ∑ j ∈ S, r j * f (Function.update v j U) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [g]
    | @insert a S ha ih =>
      have e : g (insert a S) = Function.update (g S) a (v a + r a • U) := by
        funext i
        rcases eq_or_ne i a with rfl | hia <;> simp [g, *]
      have hself : Function.update (g S) a (v a) = g S := by
        rw [Function.update_eq_self_iff]
        simp [g, ha]
      rw [e, AlternatingMap.map_update_add, AlternatingMap.map_update_smul, hself, hupd S a ha,
        ih, Finset.sum_insert ha, smul_eq_mul]
      ring
  simpa [g] using hmain Finset.univ

section Part

variable (Q : H → Prop) [DecidablePred Q]

/-- The pairing inside a part. -/
def partPair (hQ : ∀ h, Q h → Q (p h)) (h : {h // Q h}) : {h // Q h} := ⟨p h.1, hQ _ h.2⟩

variable {Q}

omit [Fintype H] [DecidableEq H] [DecidablePred Q] in
theorem partPair_involutive (hp : Function.Involutive p) (hQ : ∀ h, Q h → Q (p h)) :
    Function.Involutive (partPair Q hQ) :=
  fun h => Subtype.ext (hp h.1)

omit [Fintype H] [DecidableEq H] in
theorem partPair_tails (hT : ∀ h, h ∈ T ↔ p h ∉ T) (hQ : ∀ h, Q h → Q (p h)) (h : {h // Q h}) :
    h ∈ T.subtype Q ↔ partPair Q hQ h ∉ T.subtype Q := by
  simpa [partPair] using hT h.1

omit [Fintype H] [DecidableEq H] in
/-- A product over the tails splits over a part. -/
theorem prod_tails_split (f : H → ℝ) :
    ∏ h ∈ T, f h = (∏ h ∈ T.subtype Q, f h) * ∏ h ∈ T.subtype (fun h => ¬Q h), f h := by
  rw [Finset.prod_subtype_eq_prod_filter, Finset.prod_subtype_eq_prod_filter,
    Finset.prod_filter_mul_prod_filter_not]

/-- The product vanishes when the factors of a part see fewer dimensions than the part has
half-edges. -/
theorem pairForm_eq_zero_of_rank (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (y : H → Space) (L : H → M →ₗ[ℝ] Space) (w : H → M) (hQ : ∀ h, Q h → Q (p h))
    {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] (Λ : M →ₗ[ℝ] V)
    (hdim : Module.finrank ℝ V < Fintype.card {h // Q h})
    (hker : ∀ h ∈ T, Q h → ∀ x, Λ x = 0 → L h x = 0) : pairForm hp hT y L w = 0 := by
  have hinner : ∀ v : {h // Q h} → M, pairForm (partPair_involutive hp hQ) (partPair_tails hT hQ)
      (fun h => y h.1) (fun h => L h.1) v = 0 := fun v => by
    have hdep : ¬LinearIndependent ℝ (Λ ∘ v) := fun hli =>
      absurd hli.fintype_card_le_finrank (not_le.2 hdim)
    obtain ⟨c, hc, a, ha⟩ := Fintype.not_linearIndependent_iff.1 hdep
    refine pairForm_eq_zero_of_comb _ _ _ _ _ c ha fun h hh => ?_
    refine hker _ (Finset.mem_subtype.1 hh) h.2 _ ?_
    simpa [map_sum] using hc
  set f : Equiv.Perm H → ℝ := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
    ∏ h ∈ T, solidAngleForm (y h) ![L h (w (σ h)), L h (w (σ (p h)))] with hf
  have hzero : ∀ σ : Equiv.Perm H, ∑ π : Equiv.Perm {h // Q h},
      f (σ * π.subtypeCongr (Equiv.refl _)) = 0 := fun σ => by
    have hterm : ∀ π : Equiv.Perm {h // Q h}, f (σ * π.subtypeCongr (Equiv.refl _)) =
        (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ h ∈ T.subtype (fun h => ¬Q h),
            solidAngleForm (y h) ![L h (w (σ h)), L h (w (σ (p h)))]) *
          (((Equiv.Perm.sign π : ℤ) : ℝ) * ∏ h ∈ T.subtype Q,
            solidAngleForm (y h) ![L h (w (σ (π h))), L h (w (σ (π (partPair Q hQ h))))]) := by
      intro π
      simp only [hf]
      rw [prod_tails_split (Q := Q)]
      have e1 : ∏ h ∈ T.subtype Q, solidAngleForm (y h)
            ![L h (w ((σ * π.subtypeCongr (Equiv.refl _)) h)),
              L h (w ((σ * π.subtypeCongr (Equiv.refl _)) (p h)))] =
          ∏ h ∈ T.subtype Q, solidAngleForm (y h)
            ![L h (w (σ (π h))), L h (w (σ (π (partPair Q hQ h))))] :=
        Finset.prod_congr rfl fun h _ => by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.Perm.subtypeCongr.left_apply_subtype,
            Equiv.Perm.subtypeCongr.left_apply _ _ (hQ _ h.2)]
          rfl
      have e2 : ∏ h ∈ T.subtype (fun h => ¬Q h), solidAngleForm (y h)
            ![L h (w ((σ * π.subtypeCongr (Equiv.refl _)) h)),
              L h (w ((σ * π.subtypeCongr (Equiv.refl _)) (p h)))] =
          ∏ h ∈ T.subtype (fun h => ¬Q h), solidAngleForm (y h)
            ![L h (w (σ h)), L h (w (σ (p h)))] :=
        Finset.prod_congr rfl fun h _ => by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.Perm.subtypeCongr.right_apply _ _ h.2,
            Equiv.Perm.subtypeCongr.right_apply _ _ (fun e => h.2 (hp h.1 ▸ hQ _ e))]
          rfl
      rw [e1, e2]
      simp [Equiv.Perm.sign_subtypeCongr]
      ring
    rw [Finset.sum_congr rfl fun π _ => hterm π, ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    have h := hinner fun b => w (σ b)
    rw [pairForm_apply] at h
    exact h
  have htotal : (Fintype.card (Equiv.Perm {h // Q h}) : ℝ) * ∑ σ, f σ = 0 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    have hshift : ∀ π : Equiv.Perm {h // Q h},
        ∑ σ, f σ = ∑ σ, f (σ * π.subtypeCongr (Equiv.refl _)) := fun π =>
      (Fintype.sum_equiv (Equiv.mulRight (π.subtypeCongr (Equiv.refl _))) _ _ fun _ => rfl).symm
    rw [Finset.sum_congr rfl fun π _ => hshift π, Finset.sum_comm]
    exact Finset.sum_eq_zero fun σ _ => hzero σ
  rw [pairForm_apply]
  exact (mul_eq_zero.1 htotal).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

/-- The product splits when the factors outside a part do not see the vectors of the part. -/
theorem pairForm_split (hp : Function.Involutive p) (hT : ∀ h, h ∈ T ↔ p h ∉ T)
    (y : H → Space) (L : H → M →ₗ[ℝ] Space) (w : H → M) (hQ : ∀ h, Q h → Q (p h))
    (hsee : ∀ h ∈ T, ¬Q h → ∀ b, Q b → L h (w b) = 0) :
    pairForm hp hT y L w =
      pairForm (partPair_involutive hp hQ) (partPair_tails hT hQ) (fun h => y h.1)
          (fun h => L h.1) (fun b => w b.1) *
        pairForm (partPair_involutive hp fun h hn e => hn (hp h ▸ hQ _ e))
          (partPair_tails hT fun h hn e => hn (hp h ▸ hQ _ e)) (fun h => y h.1)
          (fun h => L h.1) (fun b : {h // ¬Q h} => w b.1) := by
  have hQn : ∀ h, ¬Q h → ¬Q (p h) := fun h hn e => hn (hp h ▸ hQ _ e)
  simp only [pairForm_apply]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  symm
  refine Eq.trans (Finset.sum_bij' (t := Finset.univ.filter fun σ : Equiv.Perm H =>
      ∀ h, Q (σ h) ↔ Q h) (g := fun σ => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ h ∈ T, solidAngleForm (y h) ![L h (w (σ h)), L h (w (σ (p h)))])
      (fun π _ => π.1.subtypeCongr π.2)
      (fun σ hσ => (σ.subtypePerm (Finset.mem_filter.1 hσ).2,
        σ.subtypePerm fun h => not_congr ((Finset.mem_filter.1 hσ).2 h))) ?_ ?_ ?_ ?_ ?_) ?_
  · refine fun π _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩
    by_cases hh : Q h
    · rw [Equiv.Perm.subtypeCongr.left_apply _ _ hh]
      exact iff_of_true (π.1 _).2 hh
    · rw [Equiv.Perm.subtypeCongr.right_apply _ _ hh]
      exact iff_of_false (π.2 _).2 hh
  · exact fun _ _ => Finset.mem_univ _
  · intro π _
    refine Prod.ext (Equiv.ext fun h => Subtype.ext ?_) (Equiv.ext fun h => Subtype.ext ?_) <;>
      simp [Equiv.Perm.subtypePerm_apply]
  · intro σ hσ
    ext h
    by_cases hh : Q h
    · simp [Equiv.Perm.subtypeCongr.left_apply _ _ hh]
    · simp [Equiv.Perm.subtypeCongr.right_apply _ _ hh]
  · intro π _
    rw [prod_tails_split (T := T) (Q := Q), Equiv.Perm.sign_subtypeCongr]
    have e1 : ∀ h : {h // Q h}, π.1.subtypeCongr π.2 (p h.1) = (π.1 (partPair Q hQ h)).1 :=
      fun h => Equiv.Perm.subtypeCongr.left_apply _ _ (hQ _ h.2)
    have e2 : ∀ h : {h // ¬Q h}, π.1.subtypeCongr π.2 (p h.1) =
        (π.2 (partPair (fun h => ¬Q h) hQn h)).1 :=
      fun h => Equiv.Perm.subtypeCongr.right_apply _ _ (hQn _ h.2)
    simp only [e1, e2, Equiv.Perm.subtypeCongr.left_apply_subtype,
      Equiv.Perm.subtypeCongr.right_apply_subtype]
    push_cast
    ring
  · refine Finset.sum_filter_of_ne fun σ _ hne h => ?_
    have hkey : ∀ b, ¬Q b → ¬Q (σ b) := fun b hb e => hne (mul_eq_zero_of_right _ (by
      by_cases hbT : b ∈ T
      · exact Finset.prod_eq_zero hbT ((solidAngleForm _).map_coord_zero 0
          (hsee _ hbT hb _ e))
      · have hbT' : p b ∈ T := (hT _).2 (by rwa [hp b])
        refine Finset.prod_eq_zero hbT' ((solidAngleForm _).map_coord_zero 1 ?_)
        show L (p b) (w (σ (p (p b)))) = 0
        rw [hp b]
        exact hsee _ hbT' (hQn _ hb) _ e))
    refine ⟨fun e => ?_, fun e => ?_⟩
    · by_contra hh
      exact hkey h hh e
    · by_contra hh
      have hinj : Set.InjOn σ {b | ¬Q b} := σ.injective.injOn
      have hb : Set.BijOn σ {b | ¬Q b} {b | ¬Q b} :=
        (Set.toFinite {b | ¬Q b}).injOn_iff_bijOn_of_mapsTo hkey |>.1 hinj
      obtain ⟨b, hb', hbe⟩ := hb.surjOn hh
      exact hb' (σ.injective hbe ▸ e)

end Part

end Jacobi.Convergence
