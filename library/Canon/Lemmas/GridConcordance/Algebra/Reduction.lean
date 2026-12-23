/-
The splitting of a filtered complex over a field into a reduced complex and a contractible one.
-/
import Canon.Lemmas.GridConcordance.Algebra.GradedFiltered
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Finsupp.SMul

/-!
# Reduced models of filtered complexes over a field

Every graded complex over a field with a filtration that is exhaustive and bounded below in each
degree is the sum of a contractible filtered complex and a reduced one, that is, one whose
differential strictly lowers the filtration.  The reduced complex has a basis by representatives
of a basis of the homology of the associated graded complex.

## Main results

* `GridConcordance.GradedFiltered.exists_reduced`: the reduced model with its filtered homotopy
  equivalence.
* `GridConcordance.GradedFiltered.exists_finite_reduced`: the same with finitely many generators,
  when the homology of the associated graded complex is finite-dimensional.
* `GridConcordance.GradedFiltered.exists_contraction`: a complex with acyclic associated graded
  complex has a contracting homotopy of degree one that respects the levels.
-/

namespace GridConcordance

variable {k M : Type*} [Field k] [AddCommGroup M] [Module k M]

/-- A submodule contained in another has a complement in it. -/
theorem exists_complement_le {A B : Submodule k M} (h : A ≤ B) :
    ∃ C ≤ B, Disjoint A C ∧ A ⊔ C = B := by
  obtain ⟨C, hC⟩ := exists_isCompl A
  exact ⟨C ⊓ B, inf_le_right, hC.disjoint.mono_right inf_le_left, by
    rw [← sup_inf_assoc_of_le C h, hC.sup_eq_top, top_inf_eq]⟩

/-- A subspace that meets `B` trivially and lies in the sum of `B` and a finite-dimensional
subspace is finite-dimensional. -/
theorem finite_of_le_sup {W B S : Submodule k M} [Module.Finite k S] (hd : Disjoint B W)
    (hle : W ≤ B ⊔ S) : Module.Finite k W := by
  have hmap : (W.map B.mkQ) ≤ S.map B.mkQ := by
    refine (Submodule.map_mono hle).trans ?_
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  have := Submodule.finiteDimensional_of_le hmap
  refine Module.Finite.of_injective ((B.mkQ.domRestrict W).codRestrict (W.map B.mkQ)
    fun w => Submodule.mem_map_of_mem w.2) ?_
  intro x y hxy
  have h0 : (x : M) - y ∈ B := (Submodule.Quotient.eq B).1 (congrArg Subtype.val hxy)
  exact Subtype.ext (sub_eq_zero.1 (Submodule.disjoint_def.1 hd _ h0 (sub_mem x.2 y.2)))

variable {P F : ℤ → Submodule k M} {d : M →ₗ[k] M}

/-- Complements which split every piece of the associated graded complex: `U` complements the
graded cycles and `W` the graded boundaries in the graded cycles. -/
theorem GradedFiltered.exists_splitting (h : GradedFiltered P F d) :
    ∃ U W : ℤ × ℤ → Submodule k M,
      (∀ e m, U (e, m) ≤ F m ⊓ P e ∧ Disjoint (F m ⊓ P e ⊓ (F (m - 1)).comap d) (U (e, m)) ∧
        (F m ⊓ P e ⊓ (F (m - 1)).comap d) ⊔ U (e, m) = F m ⊓ P e) ∧
      ∀ e m, W (e, m) ≤ F m ⊓ P e ⊓ (F (m - 1)).comap d ∧
        Disjoint (F (m - 1) ⊓ P e ⊔ (F m ⊓ P (e + 1)).map d) (W (e, m)) ∧
        (F (m - 1) ⊓ P e ⊔ (F m ⊓ P (e + 1)).map d) ⊔ W (e, m) =
          F m ⊓ P e ⊓ (F (m - 1)).comap d := by
  have hBZ : ∀ p : ℤ × ℤ, F (p.2 - 1) ⊓ P p.1 ⊔ (F p.2 ⊓ P (p.1 + 1)).map d ≤
      F p.2 ⊓ P p.1 ⊓ (F (p.2 - 1)).comap d := by
    intro p
    refine sup_le (fun x hx => ⟨⟨h.mono (by omega) hx.1, hx.2⟩, h.d_level _ x hx.1⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨h.d_level _ x hx.1, h.d_mem_grade_of_succ hx.2⟩, by simp [h.d_d]⟩
  choose U hU using fun p : ℤ × ℤ => exists_complement_le
    (inf_le_left : F p.2 ⊓ P p.1 ⊓ (F (p.2 - 1)).comap d ≤ F p.2 ⊓ P p.1)
  choose W hW using fun p => exists_complement_le (hBZ p)
  exact ⟨U, W, fun e m => hU (e, m), fun e m => hW (e, m)⟩

/-- The indices of a basis adapted to a splitting. -/
private abbrev Index (ιU ιW : ℤ × ℤ → Type*) :=
  Σ p : ℤ × ℤ, ιU p ⊕ ιW p ⊕ ιU (p.1 + 1, p.2)

/-- **Reduced models.**  A graded complex over a field, with a filtration exhaustive and bounded
below in each degree, is filtered homotopy equivalent to a complex on generators with a degree
and a level whose differential strictly lowers the level: the composite of the two maps is the
identity on the model, and homotopic to the identity by a filtered homotopy of degree one on the
complex.  There is no generator of a bidegree in which the associated graded complex is exact,
and finitely many where its homology is finite-dimensional. -/
theorem GradedFiltered.exists_reduced.{v} {M : Type v} [AddCommGroup M] [Module k M]
    {P F : ℤ → Submodule k M} {d : M →ₗ[k] M} (h : GradedFiltered P F d) :
    ∃ (ι : Type v) (deg lev : ι → ℤ) (D : (ι →₀ k) →ₗ[k] ι →₀ k) (f : M →ₗ[k] ι →₀ k)
      (g : (ι →₀ k) →ₗ[k] M) (K : M →ₗ[k] M),
      (∀ i, D (Finsupp.single i 1) ∈
        Finsupp.supported k k {j | deg j = deg i - 1 ∧ lev j < lev i}) ∧
      D ∘ₗ D = 0 ∧
      (∀ e m, ∀ x ∈ F m ⊓ P e, f x ∈ Finsupp.supported k k {j | deg j = e ∧ lev j ≤ m}) ∧
      (∀ i, g (Finsupp.single i 1) ∈ F (lev i) ⊓ P (deg i)) ∧
      (∀ e m, ∀ x ∈ F m ⊓ P e, K x ∈ F m ⊓ P (e + 1)) ∧
      (∀ x, f (d x) = D (f x)) ∧ (∀ y, g (D y) = d (g y)) ∧ (∀ y, f (g y) = y) ∧
      (∀ x, g (f x) = x - d (K x) - K (d x)) ∧
      ∀ e m,
        (F m ⊓ P e ⊓ (F (m - 1)).comap d ≤ F (m - 1) ⊓ P e ⊔ (F m ⊓ P (e + 1)).map d →
          ∀ i, ¬ (deg i = e ∧ lev i = m)) ∧
        ((∃ S : Submodule k M, Module.Finite k S ∧ F m ⊓ P e ⊓ (F (m - 1)).comap d ≤
            (F (m - 1) ⊓ P e ⊔ (F m ⊓ P (e + 1)).map d) ⊔ S) →
          {i | deg i = e ∧ lev i = m}.Finite) := by
  classical
  obtain ⟨U, W, hU, hW⟩ := h.exists_splitting
  let ιU : ℤ × ℤ → Type v := fun p => Module.Basis.ofVectorSpaceIndex k (U p)
  let ιW : ℤ × ℤ → Type v := fun p => Module.Basis.ofVectorSpaceIndex k (W p)
  let bU : ∀ p, Module.Basis (ιU p) k (U p) := fun p => Module.Basis.ofVectorSpace k (U p)
  let bW : ∀ p, Module.Basis (ιW p) k (W p) := fun p => Module.Basis.ofVectorSpace k (W p)
  let v : Index ιU ιW → M := fun j => match j with
    | ⟨p, Sum.inl u⟩ => (bU p u : M)
    | ⟨p, Sum.inr (Sum.inl w)⟩ => (bW p w : M)
    | ⟨p, Sum.inr (Sum.inr u)⟩ => d (bU (p.1 + 1, p.2) u : M)
  let degJ : Index ιU ιW → ℤ := fun j => j.1.1
  let levJ : Index ιU ιW → ℤ := fun j => j.1.2
  have hUle : ∀ e m, ∀ x ∈ U (e, m), x ∈ F m ⊓ P e := fun e m x hx => (hU e m).1 hx
  have hWle : ∀ e m, ∀ x ∈ W (e, m), x ∈ F m ⊓ P e ⊓ (F (m - 1)).comap d :=
    fun e m x hx => (hW e m).1 hx
  have hmem : ∀ j, v j ∈ F (levJ j) ⊓ P (degJ j) := by
    rintro ⟨⟨e, m⟩, u | w | u⟩
    · exact hUle e m _ (bU (e, m) u).2
    · exact (hWle e m _ (bW (e, m) w).2).1
    · obtain ⟨h1, h2⟩ := hUle (e + 1) m _ (bU (e + 1, m) u).2
      exact ⟨h.d_level m _ h1, h.d_mem_grade_of_succ h2⟩
  have hUspan : ∀ p, U p = Submodule.span k (Set.range fun u => (bU p u : M)) := fun p => by
    have h2 := congrArg (Submodule.map (U p).subtype) (bU p).span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at h2
    exact h2.symm
  have hWspan : ∀ p, W p = Submodule.span k (Set.range fun w => (bW p w : M)) := fun p => by
    have h2 := congrArg (Submodule.map (W p).subtype) (bW p).span_eq
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at h2
    exact h2.symm
  have hspan : ∀ e m, F m ⊓ P e ≤
      Submodule.span k (v '' {j | degJ j = e ∧ levJ j = m}) ⊔ (F (m - 1) ⊓ P e) := by
    intro e m
    set S := Submodule.span k (v '' {j | degJ j = e ∧ levJ j = m}) with hS
    have hin : ∀ κ, v ⟨(e, m), κ⟩ ∈ S := fun κ =>
      Submodule.subset_span ⟨_, ⟨rfl, rfl⟩, rfl⟩
    have h1 : U (e, m) ≤ S := by
      rw [hUspan, Submodule.span_le]
      rintro _ ⟨u, rfl⟩
      exact hin (Sum.inl u)
    have h2 : W (e, m) ≤ S := by
      rw [hWspan, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      exact hin (Sum.inr (Sum.inl w))
    have h3 : (U (e + 1, m)).map d ≤ S := by
      rw [hUspan, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact hin (Sum.inr (Sum.inr u))
    have h4 : ((F m ⊓ P (e + 1)).map d) ≤ S ⊔ (F (m - 1) ⊓ P e) := by
      rw [← (hU (e + 1) m).2.2, Submodule.map_sup]
      refine sup_le ?_ (h3.trans le_sup_left)
      rintro _ ⟨x, hx, rfl⟩
      exact Submodule.mem_sup_right ⟨hx.2, h.d_mem_grade_of_succ hx.1.2⟩
    rw [← (hU e m).2.2, ← (hW e m).2.2]
    exact sup_le (sup_le (sup_le le_sup_right h4) (h2.trans le_sup_left)) (h1.trans le_sup_left)
  have hind : ∀ e m, ∀ (s : Finset (Index ιU ιW)) (c : Index ιU ιW → k),
      (∀ j ∈ s, degJ j = e ∧ levJ j = m) → ∑ j ∈ s, c j • v j ∈ F (m - 1) →
      ∀ j ∈ s, c j = 0 := by
    intro e m s c hs hsum
    set t := s.preimage (Sigma.mk (e, m)) sigma_mk_injective.injOn with ht
    have hst : ∑ j ∈ s, c j • v j = ∑ κ ∈ t, c ⟨(e, m), κ⟩ • v ⟨(e, m), κ⟩ := by
      rw [ht, Finset.sum_preimage (Sigma.mk (e, m)) s sigma_mk_injective.injOn
        (fun j => c j • v j)]
      rintro ⟨⟨e', m'⟩, κ⟩ hj hr
      obtain ⟨rfl, rfl⟩ := hs _ hj
      exact absurd ⟨κ, rfl⟩ hr
    rw [hst] at hsum
    rw [← Finset.toLeft_disjSum_toRight (u := t), Finset.sum_disjSum,
      ← Finset.toLeft_disjSum_toRight (u := t.toRight), Finset.sum_disjSum] at hsum
    set x := ∑ u ∈ t.toLeft, c ⟨(e, m), Sum.inl u⟩ • bU (e, m) u with hx
    set y := ∑ w ∈ t.toRight.toLeft, c ⟨(e, m), Sum.inr (Sum.inl w)⟩ • bW (e, m) w with hy
    set z := ∑ u ∈ t.toRight.toRight, c ⟨(e, m), Sum.inr (Sum.inr u)⟩ • bU (e + 1, m) u with hz
    have hsum' : (x : M) + ((y : M) + d (z : M)) ∈ F (m - 1) := by
      simpa only [v, hx, hy, hz, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul, map_sum,
        map_smul] using hsum
    have hdz : d (z : M) ∈ (F m ⊓ P (e + 1)).map d :=
      Submodule.mem_map_of_mem (hUle (e + 1) m _ z.2)
    obtain ⟨hzF, hzP⟩ := hUle (e + 1) m _ z.2
    obtain ⟨hxF, hxP⟩ := hUle e m _ x.2
    obtain ⟨⟨hyF, hyP⟩, hdy⟩ := hWle e m _ y.2
    have hx0 : x = 0 := by
      refine Subtype.ext (Submodule.disjoint_def.1 (hU e m).2.1 _ ⟨⟨hxF, hxP⟩, ?_⟩ x.2)
      have h1 : d ((x : M) + ((y : M) + d (z : M))) ∈ F (m - 1) := h.d_level _ _ hsum'
      simp only [map_add, h.d_d, add_zero] at h1
      simpa using sub_mem h1 hdy
    rw [hx0, ZeroMemClass.coe_zero, zero_add] at hsum'
    have hy0 : y = 0 := by
      refine Subtype.ext (Submodule.disjoint_def.1 (hW e m).2.1 _ ?_ y.2)
      have h1 : (y : M) + d (z : M) ∈ F (m - 1) ⊓ P e :=
        ⟨hsum', add_mem hyP (h.d_mem_grade_of_succ hzP)⟩
      simpa using sub_mem (Submodule.mem_sup_left
        (T := (F m ⊓ P (e + 1)).map d) h1) (Submodule.mem_sup_right hdz)
    rw [hy0, ZeroMemClass.coe_zero, zero_add] at hsum'
    have hz0 : z = 0 :=
      Subtype.ext (Submodule.disjoint_def.1 (hU (e + 1) m).2.1 _ ⟨⟨hzF, hzP⟩, hsum'⟩ z.2)
    rintro ⟨⟨e', m'⟩, κ⟩ hj
    obtain ⟨rfl, rfl⟩ := hs _ hj
    have hκ : κ ∈ t := Finset.mem_preimage.2 hj
    rcases κ with u | w | u
    · exact linearIndependent_iff'.1 (bU _).linearIndependent _ _ (hx.symm.trans hx0) u
        (Finset.mem_toLeft.2 hκ)
    · exact linearIndependent_iff'.1 (bW _).linearIndependent _ _ (hy.symm.trans hy0) w
        (Finset.mem_toLeft.2 (Finset.mem_toRight.2 hκ))
    · exact linearIndependent_iff'.1 (bU _).linearIndependent _ _ (hz.symm.trans hz0) u
        (Finset.mem_toRight.2 (Finset.mem_toRight.2 hκ))
  have hlin := linearIndependent_of_adapted v degJ levJ h hmem hind
  have hlevel := level_eq_span v degJ levJ h hmem hspan
  have hgrade := grade_eq_span v degJ levJ h hmem hspan
  have hpiece : ∀ e m, F m ⊓ P e = Submodule.span k (v '' {j | degJ j = e ∧ levJ j ≤ m}) :=
    fun e m => le_antisymm (level_inf_grade_le_span v degJ levJ h hspan e m)
      (le_inf ((hlevel m).symm ▸ Submodule.span_mono (Set.image_mono fun _ hj => hj.2))
        ((hgrade e).symm ▸ Submodule.span_mono (Set.image_mono fun _ hj => hj.1)))
  let b : Module.Basis (Index ιU ιW) k M := Module.Basis.mk hlin (by
    rw [← h.isInternal.submodule_iSup_eq_top]
    refine iSup_le fun e => ?_
    rw [hgrade e]
    exact Submodule.span_mono (Set.image_subset_range _ _))
  have hb : ∀ j, b j = v j := fun j => Module.Basis.mk_apply _ _ j
  -- the homotopy and the projection to the generators of `W`
  let onK : Index ιU ιW → M := fun j => match j with
    | ⟨_, Sum.inl _⟩ => 0
    | ⟨_, Sum.inr (Sum.inl _)⟩ => 0
    | ⟨p, Sum.inr (Sum.inr u)⟩ => (bU (p.1 + 1, p.2) u : M)
  let onW : Index ιU ιW → (Σ p, ιW p) →₀ k := fun j => match j with
    | ⟨p, Sum.inr (Sum.inl w)⟩ => Finsupp.single ⟨p, w⟩ 1
    | _ => 0
  let K : M →ₗ[k] M := b.constr k onK
  let pr : M →ₗ[k] (Σ p, ιW p) →₀ k := b.constr k onW
  have hKv : ∀ j, K (v j) = onK j := fun j => by rw [← hb j]; exact b.constr_basis k _ j
  have hprv : ∀ j, pr (v j) = onW j := fun j => by rw [← hb j]; exact b.constr_basis k _ j
  have hKU : ∀ p u, K (bU p u : M) = 0 := fun p u => hKv ⟨p, Sum.inl u⟩
  have hprU : ∀ p u, pr (bU p u : M) = 0 := fun p u => hprv ⟨p, Sum.inl u⟩
  have hprW : ∀ p w, pr (bW p w : M) = Finsupp.single ⟨p, w⟩ 1 :=
    fun p w => hprv ⟨p, Sum.inr (Sum.inl w)⟩
  have hKK : ∀ x, K (K x) = 0 := by
    have : K ∘ₗ K = 0 := b.ext fun j => by
      rw [LinearMap.comp_apply, hb, hKv, LinearMap.zero_apply]
      rcases j with ⟨p, u | w | u⟩
      · exact map_zero _
      · exact map_zero _
      · exact hKU _ u
    exact fun x => LinearMap.congr_fun this x
  have hprK : ∀ x, pr (K x) = 0 := by
    have : pr ∘ₗ K = 0 := b.ext fun j => by
      rw [LinearMap.comp_apply, hb, hKv, LinearMap.zero_apply]
      rcases j with ⟨p, u | w | u⟩
      · exact map_zero _
      · exact map_zero _
      · exact hprU _ u
    exact fun x => LinearMap.congr_fun this x
  have hKdK : ∀ x, K (d (K x)) = K x := by
    have : K ∘ₗ d ∘ₗ K = K := b.ext fun j => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hb, hKv]
      rcases j with ⟨p, u | w | u⟩
      · change K (d 0) = 0; rw [map_zero, map_zero]
      · change K (d 0) = 0; rw [map_zero, map_zero]
      · exact hKv ⟨p, Sum.inr (Sum.inr u)⟩
    exact fun x => LinearMap.congr_fun this x
  -- the projection `π`
  let π : M →ₗ[k] M := LinearMap.id - d ∘ₗ K - K ∘ₗ d
  have hπ : ∀ x, π x = x - d (K x) - K (d x) := fun x => rfl
  have hπd : ∀ x, π (d x) = d (π x) := fun x => by
    rw [hπ, hπ, map_sub, map_sub, h.d_d, h.d_d, map_zero]
    abel
  have hπK : ∀ x, π (K x) = 0 := fun x => by
    rw [hπ, hKK, map_zero, sub_zero, hKdK, sub_self]
  have hπU : ∀ p u, π (bU p u : M) = 0 := by
    rintro ⟨e, m⟩ u
    obtain ⟨e, rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by ring⟩
    have h1 : K (d (bU (e + 1, m) u : M)) = (bU (e + 1, m) u : M) :=
      hKv ⟨(e, m), Sum.inr (Sum.inr u)⟩
    rw [← h1]
    exact hπK _
  let incl : ((Σ p, ιW p) →₀ k) →ₗ[k] M :=
    Finsupp.linearCombination k fun i : Σ p, ιW p => π (bW i.1 i.2 : M)
  have hincl : ∀ i, incl (Finsupp.single i 1) = π (bW i.1 i.2 : M) := fun i => by
    simp [incl]
  have hip : ∀ x, incl (pr x) = π x := by
    have : incl ∘ₗ pr = π := b.ext fun j => by
      rw [LinearMap.comp_apply, hb, hprv]
      rcases j with ⟨p, u | w | u⟩
      · rw [map_zero]
        exact (hπU p u).symm
      · exact hincl ⟨p, w⟩
      · rw [map_zero]
        change (0 : M) = π (d _)
        rw [hπd, hπU, map_zero]
    exact fun x => LinearMap.congr_fun this x
  have hprd : ∀ x, pr (d (K x)) = 0 := by
    have : pr ∘ₗ d ∘ₗ K = 0 := b.ext fun j => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hb, hKv, LinearMap.zero_apply]
      rcases j with ⟨p, u | w | u⟩
      · change pr (d 0) = 0; rw [map_zero, map_zero]
      · change pr (d 0) = 0; rw [map_zero, map_zero]
      · exact hprv ⟨p, Sum.inr (Sum.inr u)⟩
    exact fun x => LinearMap.congr_fun this x
  have hprπ : ∀ x, pr (π x) = pr x := fun x => by
    rw [hπ, map_sub, map_sub, hprd, hprK, sub_zero, sub_zero]
  have hpi : ∀ y, pr (incl y) = y := by
    have : pr ∘ₗ incl = LinearMap.id := by
      refine Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_
      change pr (incl (Finsupp.single i 1)) = Finsupp.single i 1
      rw [hincl, hprπ, hprW]
    exact fun y => LinearMap.congr_fun this y
  have hfixed : ∀ y, π (incl y) = incl y := fun y => by rw [← hip, hpi]
  have hKlev : ∀ e m, ∀ x ∈ F m ⊓ P e, K x ∈ F m ⊓ P (e + 1) := by
    intro e m
    have : F m ⊓ P e ≤ (F m ⊓ P (e + 1)).comap K := by
      rw [hpiece e m, Submodule.span_le]
      rintro _ ⟨⟨⟨e', m'⟩, κ⟩, ⟨rfl, hm⟩, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, hKv]
      rcases κ with u | w | u
      · exact zero_mem _
      · exact zero_mem _
      · obtain ⟨h1, h2⟩ := hUle (e' + 1) m' _ (bU (e' + 1, m') u).2
        exact ⟨h.mono hm h1, h2⟩
    exact fun x hx => this hx
  have hπlev : ∀ e m, ∀ x ∈ F m ⊓ P e, π x ∈ F m ⊓ P e := by
    intro e m x hx
    rw [hπ]
    have h2 := hKlev e m x hx
    have h3 : d x ∈ F m ⊓ P (e - 1) := ⟨h.d_level m x hx.1, h.d_grade e x hx.2⟩
    have h4 := hKlev (e - 1) m _ h3
    rw [sub_add_cancel] at h4
    exact sub_mem (sub_mem hx ⟨h.d_level m _ h2.1, h.d_mem_grade_of_succ h2.2⟩) h4
  have hprlev : ∀ e m, ∀ x ∈ F m ⊓ P e,
      pr x ∈ Finsupp.supported k k {i : Σ p, ιW p | i.1.1 = e ∧ i.1.2 ≤ m} := by
    intro e m
    have : F m ⊓ P e ≤
        (Finsupp.supported k k {i : Σ p, ιW p | i.1.1 = e ∧ i.1.2 ≤ m}).comap pr := by
      rw [hpiece e m, Submodule.span_le]
      rintro _ ⟨⟨p, κ⟩, hj, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, hprv]
      rcases κ with u | w | u
      · exact zero_mem _
      · exact Finsupp.single_mem_supported k 1 hj
      · exact zero_mem _
    exact fun x hx => this hx
  refine ⟨Σ p, ιW p, fun i => i.1.1, fun i => i.1.2, pr ∘ₗ d ∘ₗ incl, pr, incl, K, ?_, ?_, hprlev,
    fun i => ?_, hKlev, fun x => ?_, fun y => ?_, hpi, fun x => ?_, fun e m => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨e, m⟩, w⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hincl, ← hπd, hprπ]
    obtain ⟨⟨-, hP⟩, hd⟩ := hWle e m _ (bW (e, m) w).2
    have h1 := hprlev (e - 1) (m - 1) _ ⟨hd, h.d_grade e _ hP⟩
    refine Finsupp.supported_mono (fun i hi => ?_) h1
    exact ⟨hi.1, lt_of_le_of_lt hi.2 (show m - 1 < m by omega)⟩
  · refine LinearMap.ext fun y => ?_
    change pr (d (incl (pr (d (incl y))))) = 0
    rw [hip, hπd, hfixed, h.d_d, map_zero]
  · rw [hincl]
    exact hπlev _ _ _ (hWle i.1.1 i.1.2 _ (bW i.1 i.2).2).1
  · change pr (d x) = pr (d (incl (pr x)))
    rw [hip, ← hπd, hprπ]
  · change incl (pr (d (incl y))) = d (incl y)
    rw [hip, hπd, hfixed]
  · rw [hip, hπ]
  · rintro hle ⟨p, w⟩ ⟨rfl, rfl⟩
    have hw := Submodule.disjoint_def.1 (hW p.1 p.2).2.1 _
      (hle (hWle p.1 p.2 _ (bW p w).2)) (bW p w).2
    exact (bW p).ne_zero w (Subtype.ext hw)
  · rintro ⟨S, hS, hle⟩
    have := finite_of_le_sup (S := S) (hW e m).2.1 ((hW e m).1.trans hle)
    have : Finite (ιW (e, m)) := Module.Finite.finite_basis (bW (e, m))
    refine (Set.finite_range fun w => (⟨(e, m), w⟩ : Σ p, ιW p)).subset ?_
    rintro ⟨⟨e', m'⟩, w⟩ ⟨rfl, rfl⟩
    exact ⟨w, rfl⟩

/-- **Finite reduced models.**  If the homology of the associated graded complex is
finite-dimensional, that is, finite-dimensional in each bidegree and zero in all but finitely
many, the complex is filtered homotopy equivalent to a reduced complex on finitely many
generators. -/
theorem GradedFiltered.exists_finite_reduced.{v} {M : Type v} [AddCommGroup M] [Module k M]
    {P F : ℤ → Submodule k M} {d : M →ₗ[k] M} (h : GradedFiltered P F d)
    (hfin : {p : ℤ × ℤ | ¬ F p.2 ⊓ P p.1 ⊓ (F (p.2 - 1)).comap d ≤
      F (p.2 - 1) ⊓ P p.1 ⊔ (F p.2 ⊓ P (p.1 + 1)).map d}.Finite)
    (hdim : ∀ e m, ∃ S : Submodule k M, Module.Finite k S ∧
      F m ⊓ P e ⊓ (F (m - 1)).comap d ≤
        (F (m - 1) ⊓ P e ⊔ (F m ⊓ P (e + 1)).map d) ⊔ S) :
    ∃ (N : ℕ) (deg lev : Fin N → ℤ) (D : (Fin N →₀ k) →ₗ[k] Fin N →₀ k)
      (f : M →ₗ[k] Fin N →₀ k) (g : (Fin N →₀ k) →ₗ[k] M) (K : M →ₗ[k] M),
      (∀ i, D (Finsupp.single i 1) ∈
        Finsupp.supported k k {j | deg j = deg i - 1 ∧ lev j < lev i}) ∧
      D ∘ₗ D = 0 ∧
      (∀ e m, ∀ x ∈ F m ⊓ P e, f x ∈ Finsupp.supported k k {j | deg j = e ∧ lev j ≤ m}) ∧
      (∀ i, g (Finsupp.single i 1) ∈ F (lev i) ⊓ P (deg i)) ∧
      (∀ e m, ∀ x ∈ F m ⊓ P e, K x ∈ F m ⊓ P (e + 1)) ∧
      (∀ x, f (d x) = D (f x)) ∧ (∀ y, g (D y) = d (g y)) ∧ (∀ y, f (g y) = y) ∧
      ∀ x, g (f x) = x - d (K x) - K (d x) := by
  classical
  obtain ⟨ι, deg, lev, D, f, g, K, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h.exists_reduced
  have : Finite ι := by
    refine Set.finite_univ_iff.1 ((hfin.biUnion
      fun p _ => (h10 p.1 p.2).2 (hdim p.1 p.2)).subset fun i _ => ?_)
    exact Set.mem_biUnion (x := (deg i, lev i))
      (fun hle => (h10 _ _).1 hle i ⟨rfl, rfl⟩) ⟨rfl, rfl⟩
  let eqv := Finite.equivFin ι
  let T := Finsupp.domLCongr (R := k) (M := k) eqv
  have hsingle : ∀ i, T.symm (Finsupp.single i 1) = Finsupp.single (eqv.symm i) 1 := fun i => by
    rw [LinearEquiv.symm_apply_eq]
    simp [T]
  have hsupp : ∀ (p : ι → Prop) (x : ι →₀ k), x ∈ Finsupp.supported k k {j | p j} →
      T x ∈ Finsupp.supported k k {j | p (eqv.symm j)} := by
    intro p x hx
    rw [Finsupp.mem_supported'] at hx ⊢
    intro j hj
    simpa [T] using hx _ hj
  refine ⟨Nat.card ι, fun i => deg (eqv.symm i), fun i => lev (eqv.symm i),
    T.toLinearMap ∘ₗ D ∘ₗ T.symm.toLinearMap, T.toLinearMap ∘ₗ f, g ∘ₗ T.symm.toLinearMap, K,
    fun i => ?_, ?_, fun e m x hx => hsupp _ _ (h3 e m x hx), fun i => ?_, h5, fun x => ?_,
    fun y => ?_, fun y => ?_, fun x => ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsingle]
    exact hsupp _ _ (h1 _)
  · refine LinearMap.ext fun y => ?_
    simpa using LinearMap.congr_fun h2 (T.symm y)
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hsingle]
    exact h4 _
  · simp [h6]
  · simp [h7]
  · simp [h8]
  · simp [h9]

/-- A complex with acyclic associated graded complex is contractible by a homotopy of degree one
that respects the levels. -/
theorem GradedFiltered.exists_contraction (h : GradedFiltered P F d)
    (hac : ∀ e m, F m ⊓ P e ⊓ (F (m - 1)).comap d ≤
      F (m - 1) ⊓ P e ⊔ (F m ⊓ P (e + 1)).map d) :
    ∃ K : M →ₗ[k] M, (∀ x, d (K x) + K (d x) = x) ∧ (∀ e, ∀ x ∈ P e, K x ∈ P (e + 1)) ∧
      ∀ m, ∀ x ∈ F m, K x ∈ F m := by
  obtain ⟨ι, deg, lev, D, f, g, K, -, -, -, -, hK, -, -, -, hgf, hno⟩ := h.exists_reduced
  have hι : IsEmpty ι := ⟨fun i => (hno (deg i) (lev i)).1 (hac _ _) i ⟨rfl, rfl⟩⟩
  refine ⟨K, fun x => ?_, fun e x hx => ?_, fun m => ?_⟩
  · have h1 := hgf x
    rw [Subsingleton.elim (f x) 0, map_zero, sub_sub, eq_comm, sub_eq_zero] at h1
    exact h1.symm
  · obtain ⟨m, hm⟩ := h.exists_mem e x hx
    exact (hK e m x ⟨hm, hx⟩).2
  · have : F m ≤ (F m).comap K :=
      (h.homogeneous m).trans (iSup_le fun e x hx => (hK e m x hx).1)
    exact fun x hx => this hx

end GridConcordance
