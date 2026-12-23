/-
Collars in a space: squeezing the rest of the space away from the outer side.
-/
import Canon.Lemmas.Manifold3.GlueCollar
import Canon.Lemmas.TopManifold.Corner

/-!
# Squeezing along a collar

A collar of a compact set is a product of it with an interval, embedded in the space so that it is
open except at the inner side.  An isotopy which keeps the outer side moves everything off that side
into the complement of the outer half of the collar, and this complement is homeomorphic to the
whole space.

## Main results

* `FurtherTheory.exists_isotopy_collar`.
* `FurtherTheory.exists_injective_compl_collar`.
-/

open Set Topology TopManifold
open scoped unitInterval

namespace FurtherTheory

theorem moebius_pos {c : ℝ} (hc : 0 ≤ c) (r : I) : 0 < 1 + c * r ∧ 0 < 1 + c * (1 - r) := by
  have h1 := mul_nonneg hc r.2.1
  have h2 := mul_nonneg hc (sub_nonneg.2 r.2.2)
  constructor <;> linarith

/-- A homeomorphism of the interval that keeps its ends and pushes the rest towards `1`. -/
theorem moebius_mem {c : ℝ} (hc : 0 ≤ c) (r : I) : r * (1 + c) / (1 + c * r) ∈ Icc (0 : ℝ) 1 := by
  have h := (moebius_pos hc r).1
  refine ⟨div_nonneg (mul_nonneg r.2.1 (by linarith)) h.le, (div_le_one h).2 ?_⟩
  nlinarith [r.2.2]

/-- Its inverse. -/
theorem moebius_symm_mem {c : ℝ} (hc : 0 ≤ c) (r : I) : r / (1 + c * (1 - r)) ∈ Icc (0 : ℝ) 1 := by
  have h := (moebius_pos hc r).2
  refine ⟨div_nonneg r.2.1 h.le, (div_le_one h).2 ?_⟩
  nlinarith [r.2.2, mul_nonneg hc (sub_nonneg.2 r.2.2)]

/-- The isotopy of the product with an interval that pushes it towards the end `1`. -/
noncomputable def pushCollar (S : Type*) [TopologicalSpace S] {k : ℝ} (hk : 0 ≤ k) :
    I × (S × I) ≃ₜ I × (S × I) where
  toFun p := (p.1, p.2.1, ⟨_, moebius_mem (mul_nonneg hk p.1.2.1) p.2.2⟩)
  invFun p := (p.1, p.2.1, ⟨_, moebius_symm_mem (mul_nonneg hk p.1.2.1) p.2.2⟩)
  left_inv p := by
    refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
    have h := (moebius_pos (mul_nonneg hk p.1.2.1) p.2.2).1
    have h' : 0 < 1 + k * (p.1 : ℝ) := by linarith [mul_nonneg hk p.1.2.1]
    show p.2.2 * (1 + k * p.1) / (1 + k * p.1 * p.2.2) /
      (1 + k * p.1 * (1 - p.2.2 * (1 + k * p.1) / (1 + k * p.1 * p.2.2))) = (p.2.2 : ℝ)
    have e : 1 + k * p.1 * (1 - p.2.2 * (1 + k * p.1) / (1 + k * p.1 * p.2.2)) =
        (1 + k * p.1) / (1 + k * p.1 * (p.2.2 : ℝ)) := by
      field_simp
      ring
    rw [e, div_div_div_cancel_right₀ h.ne', mul_div_cancel_right₀ _ h'.ne']
  right_inv p := by
    refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
    have h := (moebius_pos (mul_nonneg hk p.1.2.1) p.2.2).2
    have h' : 0 < 1 + k * (p.1 : ℝ) := by linarith [mul_nonneg hk p.1.2.1]
    show p.2.2 / (1 + k * p.1 * (1 - p.2.2)) * (1 + k * p.1) /
      (1 + k * p.1 * (p.2.2 / (1 + k * p.1 * (1 - p.2.2)))) = (p.2.2 : ℝ)
    have e : 1 + k * p.1 * (p.2.2 / (1 + k * p.1 * (1 - p.2.2))) =
        (1 + k * p.1) / (1 + k * p.1 * (1 - (p.2.2 : ℝ))) := by
      field_simp
      ring
    rw [e, div_mul_eq_mul_div, div_div_div_cancel_right₀ h.ne', mul_div_cancel_right₀ _ h'.ne']
  continuous_toFun := by
    refine continuous_fst.prodMk ((by fun_prop : Continuous fun p : I × (S × I) => p.2.1).prodMk
      (Continuous.subtype_mk (Continuous.div₀ (by fun_prop) (by fun_prop) fun p => ?_) _))
    exact (moebius_pos (mul_nonneg hk p.1.2.1) p.2.2).1.ne'
  continuous_invFun := by
    refine continuous_fst.prodMk ((by fun_prop : Continuous fun p : I × (S × I) => p.2.1).prodMk
      (Continuous.subtype_mk (Continuous.div₀ (by fun_prop) (by fun_prop) fun p => ?_) _))
    exact (moebius_pos (mul_nonneg hk p.1.2.1) p.2.2).2.ne'

variable {S F : Type*} [TopologicalSpace S] [CompactSpace S] [TopologicalSpace F] [T2Space F]
  {κ : S × I → F}

/-- **Squeezing along a collar.**  An isotopy that fixes the outer side of the collar moves
everything off a neighbourhood of that side out of the outer half of the collar. -/
theorem exists_isotopy_collar (hκ : Continuous κ) (hinj : Function.Injective κ)
    (hopen : IsOpen (κ '' {q | q.2 ≠ 1})) {δ : I} (hδ : 0 < δ) :
    ∃ g : I → F ≃ₜ F, Continuous (fun p : I × F => g p.1 p.2) ∧ g 0 = Homeomorph.refl F ∧
      (∀ t s, g t (κ (s, 0)) = κ (s, 0)) ∧
      ∀ x, x ∉ κ '' {q | q.2 < δ} → g 1 x ∉ κ '' {q | (q.2 : ℝ) < 1 / 2} := by
  have hδ' : (0 : ℝ) < δ := hδ
  have hk : (0 : ℝ) ≤ 1 / δ := by positivity
  have hcl : IsClosedEmbedding (Prod.map id κ : I × (S × I) → I × F) :=
    IsClosedEmbedding.id.prodMap (hκ.isClosedEmbedding hinj)
  obtain ⟨T, hT, hT'⟩ := Manifold3.GluePieces.exists_homeomorph_extend_fixing hcl
    (V := {p | p.2.2 ≠ 1}) (by
      have e : (Prod.map id κ : I × (S × I) → I × F) '' {p | p.2.2 ≠ 1} =
          univ ×ˢ (κ '' {q | q.2 ≠ 1}) := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨trivial, q.2, hq, rfl⟩
        · rintro ⟨-, q, hq, h⟩
          exact ⟨(p.1, q), hq, Prod.ext rfl h⟩
      exact e ▸ isOpen_univ.prod hopen) (pushCollar S hk) (fun p hp => by
      obtain hp : p.2.2 = 1 := not_not.1 hp
      refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
      have h' : 0 < 1 + 1 / (δ : ℝ) * (p.1 : ℝ) := by linarith [mul_nonneg hk p.1.2.1]
      show (p.2.2 : ℝ) * (1 + 1 / δ * p.1) / (1 + 1 / δ * p.1 * p.2.2) = p.2.2
      rw [hp, Icc.coe_one, one_mul, mul_one, div_self h'.ne'])
  have h1 : ∀ p, (T p).1 = p.1 := fun p => by
    by_cases hp : p ∈ range (Prod.map id κ : I × (S × I) → I × F)
    · obtain ⟨q, rfl⟩ := hp
      rw [hT]
      rfl
    · rw [hT' p hp]
  have h2 : ∀ p, (T.symm p).1 = p.1 := fun p => by rw [← h1, T.apply_symm_apply]
  let g : I → F ≃ₜ F := fun t =>
    { toFun := fun x => (T (t, x)).2
      invFun := fun x => (T.symm (t, x)).2
      left_inv := fun x => by
        dsimp only
        rw [show (t, (T (t, x)).2) = T (t, x) from Prod.ext (h1 (t, x)).symm rfl,
          T.symm_apply_apply]
      right_inv := fun x => by
        dsimp only
        rw [show (t, (T.symm (t, x)).2) = T.symm (t, x) from Prod.ext (h2 (t, x)).symm rfl,
          T.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hg : ∀ t q, g t (κ q) = κ (pushCollar S hk (t, q)).2 := fun t q =>
    congrArg Prod.snd (hT (t, q))
  have hg' : ∀ t x, x ∉ range κ → g t x = x := fun t x hx =>
    congrArg Prod.snd (hT' (t, x) fun ⟨q, hq⟩ => hx ⟨q.2, congrArg Prod.snd hq⟩)
  refine ⟨g, continuous_snd.comp T.continuous, Homeomorph.ext fun x => ?_, fun t s => ?_,
    fun x hx => ?_⟩
  · by_cases hx : x ∈ range κ
    · obtain ⟨q, rfl⟩ := hx
      rw [hg]
      refine congrArg κ (Prod.ext rfl (Subtype.ext ?_))
      show (q.2 : ℝ) * (1 + 1 / δ * (0 : I)) / (1 + 1 / δ * (0 : I) * q.2) = q.2
      simp
    · exact hg' 0 x hx
  · rw [hg]
    refine congrArg κ (Prod.ext rfl (Subtype.ext ?_))
    show ((0 : I) : ℝ) * _ / _ = 0
    simp
  · rintro ⟨q, hq, h⟩
    by_cases hxr : x ∈ range κ
    · obtain ⟨r, rfl⟩ := hxr
      rw [hg] at h
      obtain rfl := hinj h
      have hr : (δ : ℝ) ≤ r.2 := not_lt.1 fun h => hx ⟨r, h, rfl⟩
      have hq' : (r.2 : ℝ) * (1 + 1 / δ * (1 : I)) / (1 + 1 / δ * (1 : I) * r.2) < 1 / 2 := hq
      have h0 : 0 < 1 + 1 / (δ : ℝ) * r.2 := by
        have := mul_nonneg hk r.2.2.1
        linarith
      rw [Icc.coe_one, mul_one, div_lt_iff₀ h0] at hq'
      have h3 : 1 ≤ 1 / (δ : ℝ) * r.2 := by
        rw [one_div, ← div_eq_inv_mul, one_le_div hδ']
        exact hr
      nlinarith [r.2.2.1]
    · rw [hg' 1 x hxr] at h
      exact hxr ⟨q, h⟩

/-- A continuous map of a closed part of a space into the space extends by the identity, if it fixes
the points outside a subset that is open in the space. -/
theorem exists_continuous_extend {K Q : Type*} [TopologicalSpace K] [TopologicalSpace Q]
    {κ : K → Q} (hκ : IsClosedEmbedding κ) {V : Set K} (hV : IsOpen (κ '' V)) {f : K → Q}
    (hf : Continuous f) (hfV : ∀ z, z ∉ V → f z = κ z) :
    ∃ T : Q → Q, Continuous T ∧ (∀ z, T (κ z) = f z) ∧ ∀ q, q ∉ range κ → T q = q := by
  classical
  let T : Q → Q := fun q => if h : q ∈ range κ then f h.choose else q
  have hT : ∀ z, T (κ z) = f z := fun z => by
    have h : κ z ∈ range κ := mem_range_self z
    rw [show T (κ z) = f h.choose from dif_pos h, hκ.injective h.choose_spec]
  have hT' : ∀ q, q ∉ range κ → T q = q := fun q hq => dif_neg hq
  refine ⟨T, ?_, hT, hT'⟩
  have hcover : range κ ∪ (κ '' V)ᶜ = univ := eq_univ_of_forall fun q => by
    by_cases hq : q ∈ κ '' V
    exacts [Or.inl (image_subset_range κ V hq), Or.inr hq]
  rw [← continuousOn_univ, ← hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hκ.isClosed_range hV.isClosed_compl
  · rw [← image_univ]
    exact hκ.isInducing.continuousOn_image_iff.2 (hf.congr fun z => (hT z).symm).continuousOn
  · refine continuousOn_id.congr fun q hq => ?_
    by_cases h : q ∈ range κ
    · obtain ⟨z, rfl⟩ := h
      exact (hT z).trans (hfV z fun hz => hq ⟨z, hz, rfl⟩)
    · exact hT' q h

/-- **What is left beside the outer half of a collar** is a copy of the whole space, made by moving
points along the lines of the collar. -/
theorem exists_injective_compl_collar (hκ : Continuous κ) (hinj : Function.Injective κ)
    (hopen : IsOpen (κ '' {q | q.2 ≠ 1})) :
    ∃ G : F → F, Continuous G ∧ Function.Injective G ∧
      range G = (κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ ∧ (∀ q, ∃ r, G (κ q) = κ (q.1, r)) ∧
      ∀ x, x ∉ range κ → G x = x := by
  have hmem : ∀ r : I, (1 + (r : ℝ)) / 2 ∈ Icc (0 : ℝ) 1 := fun r =>
    ⟨by linarith [r.2.1], by linarith [r.2.2]⟩
  obtain ⟨G, hG, h1, h2⟩ := exists_continuous_extend (hκ.isClosedEmbedding hinj) hopen
    (f := fun q => κ (q.1, ⟨_, hmem q.2⟩)) (by fun_prop) fun q hq => by
      obtain hq : q.2 = 1 := not_not.1 hq
      refine congrArg κ (Prod.ext rfl (Subtype.ext ?_))
      show (1 + (q.2 : ℝ)) / 2 = q.2
      rw [hq, Icc.coe_one]
      norm_num
  have h3 : ∀ x, G x ∈ range κ ↔ x ∈ range κ := fun x => by
    by_cases hx : x ∈ range κ
    · obtain ⟨q, rfl⟩ := hx
      simp [h1]
    · rw [h2 x hx]
  refine ⟨G, hG, fun x y h => ?_, Subset.antisymm ?_ fun x hx => ?_, fun q => ⟨_, h1 q⟩, h2⟩
  · by_cases hx : x ∈ range κ
    · obtain ⟨r, rfl⟩ := (h3 y).1 (h ▸ (h3 x).2 hx)
      obtain ⟨q, rfl⟩ := hx
      rw [h1, h1] at h
      have h' := hinj h
      have h4 : (1 + (q.2 : ℝ)) / 2 = (1 + (r.2 : ℝ)) / 2 :=
        congrArg (fun p : S × I => (p.2 : ℝ)) h'
      exact congrArg κ (Prod.ext (Prod.mk.inj h').1 (Subtype.ext (by linarith)))
    · have hy : y ∉ range κ := fun hy => hx ((h3 x).1 (by rw [h]; exact (h3 y).2 hy))
      rwa [h2 x hx, h2 y hy] at h
  · rintro _ ⟨x, rfl⟩ ⟨q, hq, h⟩
    obtain ⟨r, rfl⟩ := (h3 x).1 ⟨q, h⟩
    rw [h1] at h
    have h4 : (q.2 : ℝ) = (1 + (r.2 : ℝ)) / 2 := congrArg (fun p : S × I => (p.2 : ℝ)) (hinj h)
    have hq' : (q.2 : ℝ) < 1 / 2 := hq
    linarith [r.2.2.1]
  · by_cases hxr : x ∈ range κ
    · obtain ⟨q, rfl⟩ := hxr
      have hq : 1 / 2 ≤ (q.2 : ℝ) := not_lt.1 fun h => hx ⟨q, h, rfl⟩
      refine ⟨κ (q.1, ⟨2 * q.2 - 1, by linarith, by linarith [q.2.2.2]⟩), ?_⟩
      rw [h1]
      refine congrArg κ (Prod.ext rfl (Subtype.ext ?_))
      show (1 + (2 * (q.2 : ℝ) - 1)) / 2 = q.2
      ring
    · exact ⟨x, h2 x hxr⟩

/-! ### The outer half of a collar -/

/-- A collar is open except at its inner side. -/
theorem isOpen_image_collar (hκ : Continuous κ) (hinj : Function.Injective κ)
    (hopen : IsOpen (κ '' {q | q.2 ≠ 1})) {U : Set (S × I)} (hU : IsOpen U)
    (h1 : ∀ q ∈ U, q.2 ≠ 1) : IsOpen (κ '' U) := by
  have e : κ '' U = κ '' {q | q.2 ≠ 1} \ κ '' Uᶜ := by
    rw [← image_sdiff hinj]
    congr 1
    ext q
    exact ⟨fun h => ⟨h1 q h, fun h' => h' h⟩, fun h => not_not.1 h.2⟩
  exact e ▸ hopen.sdiff ((hκ.isClosedEmbedding hinj).isClosedMap _ hU.isClosed_compl)

theorem closure_half (S : Type*) [TopologicalSpace S] :
    closure {q : S × I | (q.2 : ℝ) < 1 / 2} = {q | (q.2 : ℝ) ≤ 1 / 2} := by
  let h : I := ⟨1 / 2, by norm_num⟩
  have e : {q : S × I | (q.2 : ℝ) < 1 / 2} = univ ×ˢ Iio h := by
    ext q
    exact ⟨fun hq => ⟨trivial, hq⟩, fun hq => hq.2⟩
  rw [e, closure_prod_eq, closure_univ,
    closure_Iio' ⟨0, show ((0 : I) : ℝ) < 1 / 2 by norm_num⟩]
  ext q
  exact ⟨fun hq => hq.2, fun hq => ⟨trivial, hq⟩⟩

theorem interior_half (S : Type*) [TopologicalSpace S] :
    interior {q : S × I | (q.2 : ℝ) ≤ 1 / 2} = {q | (q.2 : ℝ) < 1 / 2} := by
  let h : I := ⟨1 / 2, by norm_num⟩
  have e : {q : S × I | (q.2 : ℝ) ≤ 1 / 2} = univ ×ˢ Iic h := by
    ext q
    exact ⟨fun hq => ⟨trivial, hq⟩, fun hq => hq.2⟩
  rw [e, interior_prod_eq, interior_univ,
    interior_Iic' ⟨1, show 1 / 2 < ((1 : I) : ℝ) by norm_num⟩]
  ext q
  exact ⟨fun hq => hq.2, fun hq => ⟨trivial, hq⟩⟩

theorem isOpen_collar (hκ : Continuous κ) (hinj : Function.Injective κ)
    (hopen : IsOpen (κ '' {q | q.2 ≠ 1})) : IsOpen (κ '' {q | (q.2 : ℝ) < 1 / 2}) := by
  refine isOpen_image_collar hκ hinj hopen (interior_half S ▸ isOpen_interior) fun q hq h => ?_
  have hq' : (q.2 : ℝ) < 1 / 2 := hq
  rw [h] at hq'
  norm_num at hq'

theorem closure_collar (hκ : Continuous κ) (hinj : Function.Injective κ) :
    closure (κ '' {q | (q.2 : ℝ) < 1 / 2}) = κ '' {q | (q.2 : ℝ) ≤ 1 / 2} := by
  rw [(hκ.isClosedEmbedding hinj).closure_image_eq, closure_half]

/-- What is left beside the outer half of a collar is the closure of its interior. -/
theorem closure_interior_compl_collar (hκ : Continuous κ) (hinj : Function.Injective κ)
    (hopen : IsOpen (κ '' {q | q.2 ≠ 1})) :
    closure (interior (κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ) = (κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ := by
  rw [interior_compl, closure_compl, closure_collar hκ hinj]
  congr 1
  refine Subset.antisymm (fun x hx => ?_) (interior_maximal
    (image_mono fun q (hq : (q.2 : ℝ) < 1 / 2) => hq.le) (isOpen_collar hκ hinj hopen))
  obtain ⟨q, hq, rfl⟩ := interior_subset hx
  refine ⟨q, ?_, rfl⟩
  have h := preimage_interior_subset_interior_preimage hκ hx
  rwa [hinj.preimage_image, interior_half] at h

theorem frontier_collar (hκ : Continuous κ) (hinj : Function.Injective κ)
    (hopen : IsOpen (κ '' {q | q.2 ≠ 1})) :
    frontier (κ '' {q | (q.2 : ℝ) < 1 / 2})ᶜ = κ '' {q | (q.2 : ℝ) = 1 / 2} := by
  rw [frontier_compl, (isOpen_collar hκ hinj hopen).frontier_eq, closure_collar hκ hinj,
    ← image_sdiff hinj]
  congr 1
  ext q
  exact ⟨fun h => h.1.antisymm (not_lt.1 h.2), fun h => ⟨h.le, h.not_lt⟩⟩

/-- The outer side of a collar of a circle lies in the boundary of the surface. -/
theorem mem_boundary_collar {κ : Circle × I → F} (hκ : Continuous κ) (hinj : Function.Injective κ)
    (hopen : IsOpen (κ '' {q | q.2 ≠ 1})) (z : Circle) : κ (z, 0) ∈ boundary 2 F := by
  have hV : IsOpen {q : Circle × I | q.2 ≠ 1} := isOpen_ne_fun continuous_snd continuous_const
  have hf : IsOpenEmbedding fun q : {q : Circle × I | q.2 ≠ 1} => κ q :=
    ⟨(hκ.isClosedEmbedding hinj).isEmbedding.comp .subtypeVal, by
      rwa [show (fun q : {q : Circle × I | q.2 ≠ 1} => κ q) = κ ∘ Subtype.val from rfl, range_comp,
        Subtype.range_val]⟩
  refine (mem_boundary_iff_of_isOpenEmbedding hf ⟨(z, 0), zero_ne_one⟩).2 ?_
  rw [boundary_subtype_of_isOpen hV, mem_preimage, boundary_circle_prod_unitInterval]
  exact Or.inl rfl

end FurtherTheory
