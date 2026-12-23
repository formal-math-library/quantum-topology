import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Abelian.Refinements
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith

/-!
# The total complex of several letters

Objects with degrees and maps between them form a complex, if the squares of the maps vanish. Here
this is applied to objects for all levels of several letters, with maps that change the level of one
letter.

## Main definitions

* `FurtherNotions.WebsterWilliamson.totalComplex`
* `FurtherNotions.WebsterWilliamson.IsLetterFamily ε l f`: the maps `f t` change the level of the letter
  `t`, and those of different letters commute.
* `FurtherNotions.WebsterWilliamson.IsExactFamily H f`: the functor `H` takes the maps `f` to exact
  sequences.

## Main results

* `FurtherNotions.WebsterWilliamson.acyclic_totalComplex`: the complex is exact, if it has a filtration
  with exact steps.
* `FurtherNotions.WebsterWilliamson.IsLetterFamily.acyclic`: the complex of several letters is exact, if
  the maps of one letter are exact.
-/

open CategoryTheory Limits

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {C : Type*} [Category* C] [Preadditive C] {Λ : Type} [Fintype Λ] {X : Λ → C}

section Total

variable [HasFiniteBiproducts C] {deg : Λ → ℤ} {d : ∀ I J, X I ⟶ X J}

/-- The complex of a finite family of objects with degrees. -/
@[simps]
def totalComplex (h : ∀ I J, deg I + 1 ≠ deg J → d I J = 0)
    (h' : ∀ I J, ∑ L, d I L ≫ d L J = 0) : CochainComplex C ℤ where
  X p := ⨁ fun I : {I : Λ // deg I = p} ↦ X I
  d p q := biproduct.matrix fun I J ↦ d I J
  shape p q hpq := by
    ext J I
    simp [h I.1 J.1 (fun e ↦ hpq (by simpa [I.2, J.2] using e))]
  d_comp_d' p q r hp _ := by
    obtain rfl : p + 1 = q := hp
    ext J I
    have h₁ := h' I J
    rw [← Fintype.sum_subtype_add_sum_subtype (fun L ↦ deg L = p + 1),
      Finset.sum_eq_zero (s := (Finset.univ : Finset {L // ¬ deg L = p + 1})) fun L _ ↦ by
        rw [h _ _ fun h ↦ L.2 (h.symm.trans (by rw [I.2])), zero_comp], add_zero] at h₁
    simp [biproduct.lift_desc, h₁]

/-- A map to the value of an additive functor at a finite sum is the sum of its components. -/
theorem eq_sum_map_biproduct {A : Type*} [Category* A] [Preadditive A] (H : C ⥤ A) [H.Additive]
    {ι : Type} [Fintype ι] (Y : ι → C) {T : A} (x : T ⟶ H.obj (⨁ Y)) :
    x = ∑ i, (x ≫ H.map (biproduct.π Y i)) ≫ H.map (biproduct.ι Y i) := by
  simp only [Category.assoc, ← H.map_comp, ← Preadditive.comp_sum, ← H.map_sum, biproduct.total,
    H.map_id, Category.comp_id]

variable {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A) [H.Additive]

/-- Let the objects of a total complex be filtered, and let an additive functor take the maps
between the objects of each step to an exact sequence. Then it takes the total complex to an exact
complex. -/
theorem acyclic_totalComplex (h : ∀ I J, deg I + 1 ≠ deg J → d I J = 0)
    (h' : ∀ I J, ∑ L, d I L ≫ d L J = 0) (e : Λ → ℤ) (he : ∀ I J, e J < e I → d I J = 0)
    (hi : ∀ I J, deg I = deg J → e I = e J → I = J)
    (hd : ∀ J ⦃T : A⦄ (x : T ⟶ H.obj (X J)), (∀ L, e L = e J → x ≫ H.map (d J L) = 0) →
      ∃ (T' : A) (π : T' ⟶ T) (_ : Epi π) (I : Λ) (_ : e I = e J) (y : T' ⟶ H.obj (X I)),
        π ≫ x = y ≫ H.map (d I J)) :
    ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj (totalComplex h h')).Acyclic := fun p ↦ by
  rw [HomologicalComplex.exactAt_iff' _ (p - 1) p (p + 1) (by simp) (by simp),
    ShortComplex.exact_iff_exact_up_to_refinements]
  let Y (p : ℤ) (I : {I : Λ // deg I = p}) := X I
  let D (p q : ℤ) : ⨁ Y p ⟶ ⨁ Y q := biproduct.matrix fun I J ↦ d I J
  obtain ⟨a, ha⟩ := (Set.finite_range e).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range e).bddAbove
  suffices ∀ c ≤ b + 1, ∀ ⦃T : A⦄ (x : T ⟶ H.obj (⨁ Y p)), x ≫ H.map (D p (p + 1)) = 0 →
      (∀ I, e I.1 < c → x ≫ H.map (biproduct.π (Y p) I) = 0) →
        ∃ (T' : A) (π : T' ⟶ T) (_ : Epi π) (y : T' ⟶ H.obj (⨁ Y (p - 1))),
          π ≫ x = y ≫ H.map (D (p - 1) p) from fun T x hx ↦
    this (min a (b + 1)) (min_le_right _ _) x hx fun I hI ↦
      ((hI.trans_le (min_le_left _ _)).not_ge (ha ⟨I, rfl⟩)).elim
  intro c hc
  induction c, hc using Int.leInductionDown with
  | base =>
    intro T x hx h₀
    refine ⟨T, 𝟙 T, inferInstance, 0, ?_⟩
    rw [eq_sum_map_biproduct H (Y p) x, Category.id_comp, zero_comp]
    exact Finset.sum_eq_zero fun I _ ↦ by
      rw [h₀ I (Int.lt_add_one_of_le (hb ⟨I, rfl⟩)), zero_comp]
  | pred c hc ih =>
    intro T x hx h₀
    by_cases hJ : ∃ J : {I // deg I = p}, e J = c - 1
    · obtain ⟨J, hJ⟩ := hJ
      obtain ⟨T', π, _, I, hI, y, hy⟩ := hd J.1 (x ≫ H.map (biproduct.π (Y p) J)) fun L hL ↦ by
        by_cases hL' : deg L = p + 1
        · have h₁ := hx =≫ H.map (biproduct.π (Y (p + 1)) ⟨L, hL'⟩)
          rw [zero_comp, Category.assoc, ← H.map_comp, biproduct.matrix_π, biproduct.desc_eq,
            H.map_sum, Preadditive.comp_sum, Finset.sum_eq_single J (fun I _ hI ↦ ?_) (by simp)]
              at h₁
          · simpa using h₁
          · rw [H.map_comp, ← Category.assoc]
            obtain hI' | hI' | hI' := lt_trichotomy (e I) (c - 1)
            · rw [h₀ I hI', zero_comp]
            · exact (hI (Subtype.ext (hi _ _ (I.2.trans J.2.symm) (hI'.trans hJ.symm)))).elim
            · rw [he I L (by rwa [hL, hJ]), H.map_zero, comp_zero]
        · rw [h _ _ fun h ↦ hL' (h.symm.trans (by rw [J.2])), H.map_zero, comp_zero]
      obtain ⟨z, hz⟩ : ∃ z : T' ⟶ H.obj (⨁ Y (p - 1)), ∀ L,
          (z ≫ H.map (D (p - 1) p)) ≫ H.map (biproduct.π (Y p) L) = y ≫ H.map (d I L) := by
        by_cases hI' : deg I = p - 1
        · exact ⟨y ≫ H.map (biproduct.ι (Y (p - 1)) ⟨I, hI'⟩), fun L ↦ by simp [D, ← H.map_comp]⟩
        · exact ⟨0, fun L ↦ by
            rw [h I L (by rw [L.2]; lia), H.map_zero, zero_comp, zero_comp, comp_zero]⟩
      have h₁ : D (p - 1) p ≫ D p (p + 1) = 0 := (totalComplex h h').d_comp_d _ _ _
      obtain ⟨T'', π', _, y', hy'⟩ := ih (π ≫ x - z ≫ H.map (D (p - 1) p)) (by
        rw [Preadditive.sub_comp, Category.assoc, hx, comp_zero, Category.assoc, ← H.map_comp, h₁,
          H.map_zero, comp_zero, sub_zero]) fun L hL ↦ by
        rw [Preadditive.sub_comp, hz, Category.assoc]
        obtain hL' | hL' := (Int.le_sub_one_of_lt hL).lt_or_eq
        · rw [h₀ L hL', comp_zero, he I L (by rwa [hI, hJ]), H.map_zero, comp_zero, sub_zero]
        · obtain rfl : L = J := Subtype.ext (hi _ _ (L.2.trans J.2.symm) (hL'.trans hJ.symm))
          rw [hy, sub_self]
      exact ⟨T'', π' ≫ π, inferInstance, y' + π' ≫ z, by
        rw [Preadditive.add_comp, ← hy', Preadditive.comp_sub, Category.assoc, Category.assoc,
          sub_add_cancel]⟩
    · exact ih x hx fun I hI ↦ h₀ I (lt_of_le_of_ne (by lia) fun h ↦ hJ ⟨I, h⟩)

end Total

section Letters

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ε : ι → ℤˣ} {l : Λ → ι → ℤ}
  {f : ι → ∀ I J, X I ⟶ X J}

variable (l f) in
/-- The sum of the maps of all letters, with signs. -/
def letterSum (I J : Λ) : X I ⟶ X J :=
  ∑ t, Int.negOnePow (∑ s with s < t, l I s) • f t I J

/-- The maps of several letters. The map of a letter changes its level by one, up or down. -/
structure IsLetterFamily (ε : ι → ℤˣ) (l : Λ → ι → ℤ) (f : ι → ∀ I J, X I ⟶ X J) : Prop where
  eq_zero (t I J) : l J ≠ l I + Pi.single t (ε t : ℤ) → f t I J = 0
  comp_eq_zero (t I J L) : f t I L ≫ f t L J = 0
  comm (t s I J) : ∑ L, f t I L ≫ f s L J = ∑ L, f s I L ≫ f t L J

/-- A functor takes maps between several objects to exact sequences: what the maps from an object
kill comes locally from one of the maps to it. This is exactness at each object if only one map to
it is not zero, as for the maps of one letter. Otherwise it asks for more: the inclusions of two
objects in their sum are exact there, but are no exact family. -/
def IsExactFamily {A : Type*} [Category* A] [Abelian A] (H : C ⥤ A) (f : ∀ I J, X I ⟶ X J) : Prop :=
  ∀ J ⦃T : A⦄ (x : T ⟶ H.obj (X J)), (∀ L, x ≫ H.map (f J L) = 0) →
    ∃ (T' : A) (π : T' ⟶ T) (_ : Epi π) (I : Λ) (y : T' ⟶ H.obj (X I)), π ≫ x = y ≫ H.map (f I J)

omit [Preadditive C] [Fintype Λ] in
/-- The image of an exact family under isomorphisms. -/
theorem IsExactFamily.of_iso {A : Type*} [Category* A] [Abelian A] {H : C ⥤ A}
    {f : ∀ I J, X I ⟶ X J} (h : IsExactFamily H f) {D : Type*} [Category* D] {Y : Λ → D}
    {H' : D ⥤ A} {g : ∀ I J, Y I ⟶ Y J} (e : ∀ I, H.obj (X I) ≅ H'.obj (Y I))
    (he : ∀ I J, H.map (f I J) ≫ (e J).hom = (e I).hom ≫ H'.map (g I J)) : IsExactFamily H' g :=
  fun J T x hx ↦ by
    obtain ⟨T', π, _, I, y, hy⟩ := h J (x ≫ (e J).inv) fun L ↦ by
      rw [← cancel_mono (e L).hom, Category.assoc, Category.assoc, he, Iso.inv_hom_id_assoc, hx,
        zero_comp]
    refine ⟨T', π, inferInstance, I, y ≫ (e I).hom, ?_⟩
    rw [Category.assoc, ← he, ← Category.assoc, ← hy, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]

omit [Preadditive C] in
/-- An exact functor takes exact families to exact families. -/
theorem IsExactFamily.comp {A B : Type*} [Category* A] [Abelian A] [Category* B] [Abelian B]
    {H : C ⥤ A} {f : ∀ I J, X I ⟶ X J} (h : IsExactFamily H f) (G : A ⥤ B) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] : IsExactFamily (H ⋙ G) f :=
  fun J T x hx ↦ by
    have : HasFiniteBiproducts A := Abelian.hasFiniteBiproducts
    let φ : H.obj (X J) ⟶ ⨁ fun L ↦ H.obj (X L) := biproduct.lift fun L ↦ H.map (f J L)
    obtain ⟨Z, π, _, I, y, hy⟩ := h J (kernel.ι φ) fun L ↦ by
      have h₁ := kernel.condition φ =≫ biproduct.π _ L
      rwa [zero_comp, Category.assoc, biproduct.lift_π] at h₁
    have hφ : x ≫ G.map φ = 0 := by
      rw [eq_sum_map_biproduct G _ (x ≫ G.map φ)]
      refine Finset.sum_eq_zero fun L _ ↦ ?_
      rw [Category.assoc x, ← G.map_comp, biproduct.lift_π]
      exact (congrArg (· ≫ _) (hx L)).trans zero_comp
    let i := KernelFork.mapIsLimit _ (kernelIsKernel φ) G
    obtain ⟨(z : T ⟶ G.obj (kernel φ)), (hz : z ≫ G.map (kernel.ι φ) = x)⟩ :=
      KernelFork.IsLimit.lift' i x hφ
    have : Epi (G.map π) := inferInstance
    refine ⟨pullback z (G.map π), pullback.fst _ _, inferInstance, I,
      pullback.snd _ _ ≫ G.map y, ?_⟩
    have h₁ : G.map π ≫ G.map (kernel.ι φ) = G.map y ≫ G.map (H.map (f I J)) := by
      rw [← G.map_comp, hy, G.map_comp]
    rw [← hz, Category.assoc]
    exact (pullback.condition_assoc _).trans (congrArg (_ ≫ ·) h₁)

namespace IsLetterFamily

section

variable {D : Type*} [Category* D] [Preadditive D] (G : C ⥤ D) [G.Additive]

omit [Fintype ι] in
theorem map (h : IsLetterFamily ε l f) {Y : Λ → D} (e : ∀ I, G.obj (X I) ≅ Y I) :
    IsLetterFamily ε l fun t I J ↦ (e I).inv ≫ G.map (f t I J) ≫ (e J).hom where
  eq_zero t I J hIJ := by rw [h.eq_zero t I J hIJ, G.map_zero, zero_comp, comp_zero]
  comp_eq_zero t I J L := by simp [← G.map_comp_assoc, h.comp_eq_zero]
  comm t s I J := by
    have := h.comm t s I J
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← G.map_comp_assoc, ← Preadditive.comp_sum,
      ← Preadditive.sum_comp, ← G.map_sum, this]

omit [Fintype ι] in
theorem of_map (hG : ∀ I J, Function.Injective fun f : X I ⟶ X J ↦ G.map f)
    (h : IsLetterFamily ε l fun t I J ↦ G.map (f t I J)) : IsLetterFamily ε l f where
  eq_zero t I J hIJ := hG I J ((h.eq_zero t I J hIJ).trans (G.map_zero _ _).symm)
  comp_eq_zero t I J L := hG I J (by simpa using h.comp_eq_zero t I J L)
  comm t s I J := hG I J (by simpa using h.comm t s I J)

end

variable (h : IsLetterFamily ε l f)

include h

theorem letterSum_eq_zero (I J : Λ) (hIJ : ∑ t, ε t * l I t + 1 ≠ ∑ t, ε t * l J t) :
    letterSum l f I J = 0 := by
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  rw [h.eq_zero t I J fun e ↦ hIJ ?_, smul_zero]
  have h₁ : (ε t : ℤ) * ε t = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  simp [e, mul_add, Finset.sum_add_distrib, Pi.single_apply, h₁]

theorem sum_letterSum_comp (I J : Λ) : ∑ L, letterSum l f I L ≫ letterSum l f L J = 0 := by
  let c (p : ι × ι) := ∑ L, f p.1 I L ≫ f p.2 L J
  let σ (t : ι) := Int.negOnePow (∑ s with s < t, l I s)
  let τ (p : ι × ι) : ℤˣ := if p.1 < p.2 then -1 else 1
  have h₁ (L : Λ) (t s : ι) : f t I L ≫ (Int.negOnePow (∑ r with r < s, l L r) • f s L J) =
      (σ s * τ (t, s)) • f t I L ≫ f s L J := by
    by_cases hL : l L = l I + Pi.single t (ε t : ℤ)
    · rw [Linear.comp_units_smul]
      congr 1
      simp only [hL, Pi.add_apply, Finset.sum_add_distrib, Int.negOnePow_add, σ, τ, Pi.single_apply,
        Finset.sum_ite_eq', Finset.mem_filter_univ]
      congr 1
      split_ifs
      · obtain h | h := Int.units_eq_one_or (ε t) <;> simp [h]
      · simp
    · rw [h.eq_zero t I L hL, zero_comp, zero_comp, smul_zero]
  have h₂ : ∑ L, letterSum l f I L ≫ letterSum l f L J =
      ∑ p : ι × ι, (σ p.1 * σ p.2 * τ p) • c p := by
    simp only [letterSum, Preadditive.sum_comp, Preadditive.comp_sum, c, Linear.units_smul_comp, h₁,
      Fintype.sum_prod_type, Finset.smul_sum, smul_smul, mul_assoc]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm))
  have h₃ (t : ι) : c (t, t) = 0 := Finset.sum_eq_zero fun L _ ↦ h.comp_eq_zero t I J L
  rw [h₂]
  refine Finset.sum_involution (fun p _ ↦ p.swap) (fun ⟨t, s⟩ _ ↦ ?_) (fun ⟨t, s⟩ _ hp e ↦ hp ?_)
    (fun _ _ ↦ Finset.mem_univ _) fun _ _ ↦ rfl
  · obtain hts | rfl | hts := lt_trichotomy t s
    · simp [τ, hts, hts.not_gt, show c (s, t) = c (t, s) from h.comm s t I J, mul_comm (σ s)]
    · simp [h₃]
    · simp [τ, hts, hts.not_gt, show c (s, t) = c (t, s) from h.comm s t I J, mul_comm (σ s)]
  · obtain rfl : s = t := congrArg Prod.fst e
    rw [h₃, smul_zero]

variable [HasFiniteBiproducts C] {A : Type*} [Category* A] [Abelian A] {H : C ⥤ A} [H.Additive]

/-- An additive functor takes the total complex of several letters to an exact complex, if it takes
the maps of one letter to exact sequences. -/
theorem acyclic (hl : Function.Injective l) {t : ι} (ht : IsExactFamily H (f t)) :
    ((H.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (totalComplex h.letterSum_eq_zero h.sum_letterSum_comp)).Acyclic := by
  let o (I : Λ) : ι → ℤ := Function.update (l I) t 0
  obtain ⟨N, ⟨φ⟩⟩ := Finite.exists_equiv_fin (Set.range o)
  let r (I : Λ) : ℤ := φ ⟨o I, I, rfl⟩
  let g (I : Λ) : ℤ := ∑ s, ε s * o I s
  let e (I : Λ) : ℤ := N * g I + r I
  have hr (I : Λ) : 0 ≤ r I ∧ r I < N := ⟨Int.natCast_nonneg _, Int.ofNat_lt.2 (φ _).2⟩
  have ho {I J : Λ} (h : o I = o J) : g I = g J ∧ r I = r J := by
    have h' : (⟨o I, I, rfl⟩ : Set.range o) = ⟨o J, J, rfl⟩ := Subtype.ext h
    exact ⟨by simp only [g, h], by simp only [r, h']⟩
  have hf {s : ι} {I J : Λ} (hs : f s I J ≠ 0) : s = t ∧ e I = e J ∨ s ≠ t ∧ e I < e J := by
    have h₁ := not_not.1 (mt (h.eq_zero s I J) hs)
    obtain rfl | hst := eq_or_ne s t
    · have := ho (I := I) (J := J) (funext fun r ↦ by
        obtain rfl | hr := eq_or_ne r s <;> simp [o, *])
      exact .inl ⟨rfl, by simp only [e, this]⟩
    · have h₂ : o J = o I + Pi.single s (ε s : ℤ) := funext fun r ↦ by
        obtain rfl | hr := eq_or_ne r t <;> simp [o, hst.symm, *]
      have h₃ : (ε s : ℤ) * ε s = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
      have h₄ : g J = g I + 1 := by
        simp [g, h₂, mul_add, Finset.sum_add_distrib, Pi.single_apply, h₃]
      refine .inr ⟨hst, ?_⟩
      have := hr I
      have := hr J
      simp only [e, h₄]
      linarith
  have hf' {I J : Λ} (he : e I = e J) :
      letterSum l f I J = Int.negOnePow (∑ s with s < t, l I s) • f t I J :=
    Finset.sum_eq_single _ (fun s _ hs ↦ by
      rw [not_not.1 fun h ↦ ((hf h).elim (fun h ↦ hs h.1) fun h ↦ h.2.ne he), smul_zero]) (by simp)
  refine acyclic_totalComplex H _ _ e (fun I J hIJ ↦ ?_) (fun I J hIJ he ↦ ?_) fun J T x hx ↦ ?_
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [not_not.1 fun h ↦ ((hf h).elim (fun h ↦ h.2.not_gt hIJ) fun h ↦ h.2.not_gt hIJ), smul_zero]
  · have h₁ (I : Λ) : r I = e I % N := by
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt (hr I).1 (hr I).2]
    have h₂ : o I = o J :=
      congrArg Subtype.val (φ.injective (Fin.ext (Int.ofNat.inj ((h₁ I).trans (he ▸ (h₁ J).symm)))))
    have h₃ (I : Λ) : ∑ s, ε s * l I s = g I + ε t * l I t := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t)]
      refine congrArg (· + _) (.trans (Finset.sum_congr rfl fun s hs ↦ ?_)
        (Finset.sum_erase Finset.univ (f := fun s ↦ ε s * o I s) (a := t) (by simp [o])))
      simp [o, Finset.ne_of_mem_erase hs]
    have h₄ : l I t = l J t := by
      rw [h₃, h₃, (ho h₂).1, add_right_inj] at hIJ
      exact mul_left_cancel₀ (ε t).ne_zero hIJ
    refine hl (funext fun s ↦ ?_)
    obtain rfl | hs := eq_or_ne s t
    · exact h₄
    · simpa [o, hs] using congrFun h₂ s
  · obtain ⟨T', π, _, I, y, hy⟩ := ht J x fun L ↦ by
      by_cases hI : f t J L = 0
      · rw [hI, H.map_zero, comp_zero]
      · have he := ((hf hI).resolve_right fun h ↦ h.1 rfl).2
        have h₁ := hx L he.symm
        rwa [hf' he, Functor.map_units_smul, Linear.comp_units_smul, smul_eq_zero_iff_eq] at h₁
    by_cases hI : f t I J = 0
    · exact ⟨T', π, inferInstance, J, rfl, 0, by rw [hy, hI, H.map_zero, comp_zero, zero_comp]⟩
    · have he := ((hf hI).resolve_right fun h ↦ h.1 rfl).2
      refine ⟨T', π, inferInstance, I, he, Int.negOnePow (∑ s with s < t, l I s) • y, ?_⟩
      rw [hy, hf' he, Functor.map_units_smul, Linear.comp_units_smul, Linear.units_smul_comp,
        smul_smul, Int.units_mul_self, one_smul]

end IsLetterFamily

end Letters
end FurtherNotions.WebsterWilliamson
