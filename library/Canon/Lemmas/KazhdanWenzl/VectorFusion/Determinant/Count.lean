/-
Morphisms out of the unit object counted by tangles.
-/
import Canon.Lemmas.KazhdanWenzl.VectorFusion.Determinant.TwoTowers
import Canon.Lemmas.TensorCat.UnitPairing
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counting morphisms by tangles

Let `X` be an object with a power tower, and `V` an object of a reference category with a power
tower of the same parameters that the tangles span. The morphisms `𝟙 ⟶ X ^ m` given by tangles are
at least as many as the morphisms `𝟙 ⟶ V ^ m`. If tangles keep the line of a morphism `f : 𝟙 ⟶ X ^
N` that no tangle closes, with the character of the line of `i : D ⟶ V ^ N`, then the tangles after
`f` are at least as many as the morphisms `D ⟶ V ^ m`.

* `TubaWenzl.Tower.IsPowerTower.orth`: the morphisms that no tangle closes.
* `TubaWenzl.Tower.IsPowerTower.finrank_orth_add_le`: the first count.
* `TubaWenzl.Tower.IsPowerTower.range_act_sup_range_act`: if there are no more morphisms than in
  both counts, all of them are sums of tangles and of tangles after `f`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory KazhdanWenzl TensorCat Module

namespace TubaWenzl

universe w v u v' u'

section LinearAlgebra

variable {k M H H₀ : Type*} [Field k] [AddCommGroup M] [Module k M] [AddCommGroup H] [Module k H]
  [AddCommGroup H₀] [Module k H₀] [Module.Finite k H] {f : M →ₗ[k] H} {g : M →ₗ[k] H₀}

/-- A map with a smaller kernel than a surjective one has a larger image. -/
theorem finrank_le_of_ker_le (hg : Function.Surjective g) (h : ∀ a, f a = 0 → g a = 0) :
    finrank k H₀ ≤ finrank k (LinearMap.range f) := by
  let φ : LinearMap.range f →ₗ[k] H₀ :=
    ((LinearMap.ker f).liftQ g fun a ha => h a ha) ∘ₗ f.quotKerEquivRange.symm.toLinearMap
  refine LinearMap.finrank_le_finrank_of_surjective (f := φ) fun x => ?_
  obtain ⟨a, rfl⟩ := hg x
  exact ⟨f.quotKerEquivRange (Submodule.Quotient.mk a), by simp [φ]; rfl⟩

/-- The image of `f` and a subspace `S`, when `g` kills what `f` sends to `S`. -/
theorem finrank_add_le (hg : Function.Surjective g) (S : Submodule k H)
    (h : ∀ a, f a ∈ S → g a = 0) : finrank k S + finrank k H₀ ≤ finrank k H ∧
      (finrank k H ≤ finrank k S + finrank k H₀ → LinearMap.range f ⊔ S = ⊤) := by
  have h1 := finrank_le_of_ker_le (f := S.mkQ ∘ₗ f) hg fun a ha =>
    h a ((Submodule.Quotient.mk_eq_zero S).1 ha)
  have h2 := Submodule.finrank_quotient_add_finrank S
  have h3 := Submodule.finrank_le (LinearMap.range (S.mkQ ∘ₗ f))
  refine ⟨by omega, fun h4 => ?_⟩
  have h5 : LinearMap.range (S.mkQ ∘ₗ f) = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨a, ha⟩ := LinearMap.range_eq_top.1 h5 (S.mkQ x)
  have h6 : x - f a ∈ S := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact ha.symm
  exact Submodule.mem_sup.2 ⟨f a, ⟨a, rfl⟩, x - f a, h6, by abel⟩

end LinearAlgebra

section Semisimple

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasKernels C] [IsSemisimple C]

/-- A non-zero morphism out of a simple object has a retraction. -/
theorem exists_retraction {S Y : C} [Simple S] {f : S ⟶ Y} (hf : f ≠ 0) :
    ∃ r : Y ⟶ S, f ≫ r = 𝟙 S :=
  IsSemisimpleObject.exists_comp_eq_id (IsSemisimple.isSemisimpleObject Y) hf

/-- A non-zero morphism to a simple object has a section. -/
theorem exists_section {S Y : C} [Simple S] {f : Y ⟶ S} (hf : f ≠ 0) :
    ∃ s : S ⟶ Y, s ≫ f = 𝟙 S := by
  obtain ⟨n, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject Y
  have h : ∃ i, b.ι i ≫ e.inv ≫ f ≠ 0 := by
    by_contra! h
    refine hf ?_
    rw [← cancel_epi e.inv, comp_zero]
    exact hb.isColimit.hom_ext fun ⟨j⟩ => by simpa using h j
  obtain ⟨i, hi⟩ := h
  have := hT i
  have := isIso_of_hom_simple hi
  exact ⟨inv (b.ι i ≫ e.inv ≫ f) ≫ b.ι i ≫ e.inv, by simp⟩

end Semisimple

namespace Tower

variable {k : Type w} [Field k] {P : Param k} {γ : k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {X : C} (T : Tower P fun n => End (lpow X n))

/-- The action of the tangles on the morphisms into a power. -/
def act {S : C} {m : ℕ} (f : S ⟶ lpow X m) :
    BWMAlgebra k P.r P.d (-P.eta) m →ₗ[k] (S ⟶ lpow X m) :=
  Linear.leftComp k (lpow X m) f ∘ₗ (T.genHom m).toLinearMap

/-- The action is the composition. -/
theorem act_apply {S : C} {m : ℕ} (f : S ⟶ lpow X m) (a : BWMAlgebra k P.r P.d (-P.eta) m) :
    T.act f a = f ≫ T.genHom m a :=
  rfl

/-- Tangles act one after the other. -/
theorem act_comp {S : C} {m : ℕ} (f : S ⟶ lpow X m) (a b : BWMAlgebra k P.r P.d (-P.eta) m) :
    T.act f a ≫ T.genHom m b = T.act f (b * a) := by
  rw [act_apply, act_apply, map_mul, Category.assoc]
  rfl

section Generated

variable [HasKernels C] [IsSemisimple C] (hgen : ∀ n, Function.Surjective (T.genHom n))

include hgen in
/-- In a tower reached by its generators, a morphism from a simple object into a power generates
all of them. -/
theorem act_surjective {S : C} [Simple S] {m : ℕ} {f : S ⟶ lpow X m} (hf : f ≠ 0) :
    Function.Surjective (T.act f) := fun h => by
  obtain ⟨r, hr⟩ := exists_retraction hf
  obtain ⟨a, ha⟩ := hgen m (r ≫ h)
  exact ⟨a, by rw [act_apply, ha, reassoc_of% hr]⟩

include hgen in
/-- In a tower reached by its generators, a morphism from a simple object into a power is detected
by one map back. -/
theorem eq_zero_of_act {S : C} [Simple S] {m : ℕ} {g : lpow X m ⟶ S} (hg : g ≠ 0)
    {h : S ⟶ lpow X m} (hh : ∀ a, h ≫ T.genHom m a ≫ g = 0) : h = 0 := by
  by_contra hne
  obtain ⟨r, hr⟩ := exists_retraction hne
  obtain ⟨s, hs⟩ := exists_section hg
  obtain ⟨a, ha⟩ := hgen m (r ≫ s)
  have := hh a
  rw [ha, Category.assoc, hs, Category.comp_id, hr] at this
  exact id_nonzero S this

end Generated

end Tower

namespace Tower.IsPowerTower

variable {k : Type w} [Field k] {P : Param k} {γ : k}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] {X : C} {p : ExactPairing X X}
  {T : Tower P fun n => End (lpow X n)}
  {O : Type u'} [Category.{v'} O] [Preadditive O] [Linear k O] [MonoidalCategory O]
  [MonoidalPreadditive O] [MonoidalLinear k O] [BraidedCategory O] {V : O} {p' : ExactPairing V V}
  {T' : Tower P fun n => End (lpow V n)}

/-- Caps are padded. -/
theorem isPadded_caps (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {L n : ℕ}
    {c : lpow X L ⟶ lpow X n} (hc : IsCaps p L n c) : IsPadded T p c := by
  induction hc with
  | refl n => exact isPadded_of_mem_range (one_mem _)
  | @step L n c _ ih =>
    refine hT.isPadded_comp hγ ⟨L + 2, _, _, .refl _, (IsCups.refl L).step, ?_⟩ ih
    simpa using hT.lastCap_comp_lastCup_mem hγ L

/-- Cups are padded. -/
theorem isPadded_cups (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {L n : ℕ}
    {c : lpow X n ⟶ lpow X L} (hc : IsCups p L n c) : IsPadded T p c := by
  induction hc with
  | refl n => exact isPadded_of_mem_range (one_mem _)
  | @step L n c _ ih =>
    refine hT.isPadded_comp hγ ih ⟨L + 2, _, _, (IsCaps.refl L).step, .refl _, ?_⟩
    simpa using hT.lastCap_comp_lastCup_mem hγ L

/-- The cap on the last two strands is padded. -/
theorem isPadded_lastCap (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) (n : ℕ) :
    IsPadded T p (lastCap p n) := by
  simpa using hT.isPadded_caps hγ (IsCaps.refl n).step

/-- The cup on the last two strands is padded. -/
theorem isPadded_lastCup (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) (n : ℕ) :
    IsPadded T p (lastCup p n) := by
  simpa using hT.isPadded_cups hγ (IsCups.refl n).step

/-- A padded morphism to fewer strands is an element of the image followed by caps. -/
theorem exists_genHom_comp_caps (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {L n : ℕ}
    {c : lpow X L ⟶ lpow X n} (hc : IsCaps p L n c) {g : lpow X L ⟶ lpow X n}
    (hg : IsPadded T p g) : ∃ x, g = T.genHom L x ≫ c := by
  obtain ⟨c', d, hc', hd⟩ := exists_isCaps (p := p) (n := n) ((L - n) / 2)
  have := hc.le
  generalize e : n + 2 * ((L - n) / 2) = L' at c' d hc' hd
  obtain rfl : L' = L := by omega
  obtain ⟨s, hs, hds⟩ := hT.cups_comp_caps hγ hc hd
  obtain ⟨x, hx⟩ := hT.mem_range_of_isPadded hγ (hT.isPadded_comp hγ hg (hT.isPadded_cups hγ hd))
  refine ⟨s⁻¹ • x, ?_⟩
  have hx' : T.genHom L' x = g ≫ d := hx
  rw [map_smul, Linear.smul_comp, hx', Category.assoc, hds, Linear.comp_smul, Category.comp_id,
    inv_smul_smul₀ hs]

/-- The morphisms from the unit object into a power which no tangle closes. -/
def orth (T : Tower P fun n => End (lpow X n)) (p : ExactPairing X X) (m : ℕ) :
    Submodule k (𝟙_ C ⟶ lpow X m) where
  carrier := {f | ∀ g : lpow X m ⟶ lpow X 0, IsPadded T p g → f ≫ g = 0}
  add_mem' hf hf' g hg := by rw [Preadditive.add_comp, hf g hg, hf' g hg, add_zero]
  zero_mem' _ _ := zero_comp
  smul_mem' c f hf g hg := by rw [Linear.smul_comp, hf g hg, smul_zero]

/-- Tangles keep the morphisms that no tangle closes. -/
theorem comp_mem_orth (hT : T.IsPowerTower p γ) (hγ : γ ≠ 0) {m l : ℕ} {f : 𝟙_ C ⟶ lpow X m}
    (hf : f ∈ orth T p m) {g : lpow X m ⟶ lpow X l} (hg : IsPadded T p g) :
    f ≫ g ∈ orth T p l := fun h hh => by
  rw [Category.assoc]
  exact hf _ (hT.isPadded_comp hγ hg hh)

variable [HasKernels O] [IsSemisimple O] [Simple (𝟙_ O)]

/-- If no tangle closes a combination of tangles, it vanishes in the reference category. -/
theorem act_eq_zero_of_mem_orth (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ) (hγ : γ ≠ 0)
    (hgen : ∀ n, Function.Surjective (T'.genHom n)) (h1 : 𝟙 (𝟙_ C) ≠ 0) {m : ℕ}
    {v : 𝟙_ C ⟶ lpow X m} (hv : IsCups p m 0 v) {v' : 𝟙_ O ⟶ lpow V m} (hv' : IsCups p' m 0 v')
    {a : BWMAlgebra k P.r P.d (-P.eta) m} (ha : T.act v a ∈ orth T p m) : T'.act v' a = 0 := by
  obtain ⟨c, -, hc, -⟩ := exists_isCaps (p := p) (n := 0) (m / 2)
  obtain ⟨c', -, hc', -⟩ := exists_isCaps (p := p') (n := 0) (m / 2)
  have := hv.le
  generalize e : 0 + 2 * (m / 2) = m' at c c' hc hc'
  obtain rfl : m' = m := by omega
  obtain ⟨s, hs, hvc⟩ := hT'.cups_comp_caps hγ hc' hv'
  refine T'.eq_zero_of_act hgen (g := c') (fun h0 => ?_) fun b => ?_
  · rw [h0, comp_zero] at hvc
    exact smul_ne_zero hs (id_nonzero (𝟙_ O)) hvc.symm
  · obtain ⟨z, hz, hz'⟩ := exists_cups_genHom_caps hT hT' hγ hc hv hc' hv' (b * a)
    obtain ⟨t, rfl⟩ := BWMAlgebra.algebraMap_surjective_of_le_one P.r P.d (-P.eta) zero_le_one z
    have h0 : T.act v a ≫ T.genHom m' b ≫ c = 0 :=
      ha _ (hT.isPadded_comp hγ (isPadded_of_mem_range ⟨b, rfl⟩) (hT.isPadded_caps hγ hc))
    rw [← Category.assoc, act_comp, act_apply, Category.assoc, hz, AlgHom.commutes,
      Algebra.algebraMap_eq_smul_one] at h0
    have ht : t = 0 := (smul_eq_zero.1 h0).resolve_right h1
    rw [← Category.assoc, act_comp, act_apply, Category.assoc, hz', ht, map_zero, map_zero]

/-- The tangles between two powers are at least as many as in the reference category. -/
theorem finrank_orth_add_le (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ) (hγ : γ ≠ 0)
    (hgen : ∀ n, Function.Surjective (T'.genHom n)) (h1 : 𝟙 (𝟙_ C) ≠ 0) {m : ℕ} (hm : Even m)
    [Module.Finite k (𝟙_ C ⟶ lpow X m)] :
    finrank k (orth T p m) + finrank k (𝟙_ O ⟶ lpow V m) ≤ finrank k (𝟙_ C ⟶ lpow X m) := by
  obtain ⟨-, v, -, hv⟩ := exists_isCaps (p := p) (n := 0) (m / 2)
  obtain ⟨c', v', hc', hv'⟩ := exists_isCaps (p := p') (n := 0) (m / 2)
  have := Nat.even_iff.1 hm
  generalize e : 0 + 2 * (m / 2) = m' at v c' v' hv hc' hv'
  obtain rfl : m' = m := by omega
  obtain ⟨s, hs, hvc⟩ := hT'.cups_comp_caps hγ hc' hv'
  have hne : v' ≠ 0 := fun h0 => by
    rw [h0, zero_comp] at hvc
    exact smul_ne_zero hs (id_nonzero (𝟙_ O)) hvc.symm
  exact (finrank_add_le (T'.act_surjective hgen hne) (orth T p _)
    fun a ha => hT.act_eq_zero_of_mem_orth hT' hγ hgen h1 hv hv' ha).1

variable {D : O} [Simple D] {N : ℕ} {f : 𝟙_ C ⟶ lpow X N} {i : D ⟶ lpow V N}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [Simple (𝟙_ O)] in
/-- The tangles after `f` are at least as many as those after `i` in the reference category. -/
theorem act_eq_zero_of_act (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ) (hγ : γ ≠ 0)
    (hgen : ∀ n, Function.Surjective (T'.genHom n)) (hf : f ≠ 0) (hi : i ≠ 0)
    (hχ : ∀ x, ∃ c : k, f ≫ T.genHom N x = c • f ∧ i ≫ T'.genHom N x = c • i) {m : ℕ}
    {d : lpow X N ⟶ lpow X m} (hd : IsCups p m N d) {d' : lpow V N ⟶ lpow V m}
    (hd' : IsCups p' m N d') {a : BWMAlgebra k P.r P.d (-P.eta) m} (ha : T.act (f ≫ d) a = 0) :
    T'.act (i ≫ d') a = 0 := by
  obtain ⟨c, -, hc, -⟩ := exists_isCaps (p := p) (n := N) ((m - N) / 2)
  obtain ⟨c', -, hc', -⟩ := exists_isCaps (p := p') (n := N) ((m - N) / 2)
  have := hd.le
  generalize e : N + 2 * ((m - N) / 2) = m' at c c' hc hc'
  obtain rfl : m' = m := by omega
  obtain ⟨s, hs, hdc⟩ := hT'.cups_comp_caps hγ hc' hd'
  obtain ⟨r, hr⟩ := exists_retraction hi
  refine T'.eq_zero_of_act hgen (g := c' ≫ r) (fun h0 => ?_) fun b => ?_
  · have h : i ≫ (d' ≫ c') ≫ r = s • 𝟙 D := by
      rw [hdc, Linear.smul_comp, Category.id_comp, Linear.comp_smul, hr]
    rw [Category.assoc, h0, comp_zero, comp_zero] at h
    exact smul_ne_zero hs (id_nonzero D) h.symm
  · obtain ⟨z, hz, hz'⟩ := exists_cups_genHom_caps hT hT' hγ hc hd hc' hd' (b * a)
    obtain ⟨t, ht, ht'⟩ := hχ z
    have h0 : (T.act (f ≫ d) a ≫ T.genHom m' b) ≫ c = 0 := by rw [ha, zero_comp, zero_comp]
    rw [act_comp, act_apply, Category.assoc, Category.assoc, hz, ht] at h0
    have ht0 : t = 0 := (smul_eq_zero.1 h0).resolve_right hf
    have h : (T'.act (i ≫ d') a ≫ T'.genHom m' b) ≫ c' = 0 := by
      rw [act_comp, act_apply, Category.assoc, Category.assoc, hz', ht', ht0, zero_smul]
    rw [← Category.assoc, ← Category.assoc, h, zero_comp]

/-- **All morphisms are tangles and tangles after `f`.** -/
theorem range_act_sup_range_act (hT : T.IsPowerTower p γ) (hT' : T'.IsPowerTower p' γ) (hγ : γ ≠ 0)
    (hgen : ∀ n, Function.Surjective (T'.genHom n)) (h1 : 𝟙 (𝟙_ C) ≠ 0) (hf : f ≠ 0) (hi : i ≠ 0)
    (hfo : f ∈ orth T p N)
    (hχ : ∀ x, ∃ c : k, f ≫ T.genHom N x = c • f ∧ i ≫ T'.genHom N x = c • i) {m : ℕ}
    [Module.Finite k (𝟙_ C ⟶ lpow X m)]
    (hdim : finrank k (𝟙_ C ⟶ lpow X m) ≤
      finrank k (𝟙_ O ⟶ lpow V m) + finrank k (D ⟶ lpow V m))
    {v : 𝟙_ C ⟶ lpow X m} (hv : IsCups p m 0 v) {d : lpow X N ⟶ lpow X m} (hd : IsCups p m N d) :
    LinearMap.range (T.act v) ⊔ LinearMap.range (T.act (f ≫ d)) = ⊤ := by
  obtain ⟨c', v', hc', hv'⟩ := exists_isCaps (p := p') (n := 0) (m / 2)
  obtain ⟨e', d', he', hd'⟩ := exists_isCaps (p := p') (n := N) ((m - N) / 2)
  have h2 := hv.le
  have h3 := hd.le
  generalize e₁ : 0 + 2 * (m / 2) = m₁ at c' v' hc' hv'
  generalize e₂ : N + 2 * ((m - N) / 2) = m₂ at e' d' he' hd'
  obtain rfl : m₁ = m := by omega
  obtain rfl : m₂ = m₁ := by omega
  obtain ⟨s, hs, hvc⟩ := hT'.cups_comp_caps hγ hc' hv'
  obtain ⟨t, ht, hdc⟩ := hT'.cups_comp_caps hγ he' hd'
  have hv0 : v' ≠ 0 := fun h0 => by
    rw [h0, zero_comp] at hvc
    exact smul_ne_zero hs (id_nonzero (𝟙_ O)) hvc.symm
  have hd0 : i ≫ d' ≠ 0 := fun h0 => by
    have h : i ≫ d' ≫ e' = t • i := by rw [hdc, Linear.comp_smul, Category.comp_id]
    rw [← Category.assoc, h0, zero_comp] at h
    exact smul_ne_zero ht hi h.symm
  have h4 := finrank_le_of_ker_le (T'.act_surjective hgen hd0)
    fun a ha => hT.act_eq_zero_of_act hT' hγ hgen hf hi hχ hd hd' ha
  have h5 : finrank k (lpow V 0 ⟶ lpow V m₂) = finrank k (𝟙_ O ⟶ lpow V m₂) := rfl
  refine (finrank_add_le (T'.act_surjective hgen hv0) (LinearMap.range (T.act (f ≫ d)))
    fun a ha => hT.act_eq_zero_of_mem_orth hT' hγ hgen h1 hv hv' ?_).2 (by omega)
  obtain ⟨b, hb⟩ := ha
  rw [← hb]
  exact hT.comp_mem_orth hγ (hT.comp_mem_orth hγ hfo (hT.isPadded_cups hγ hd))
    (isPadded_of_mem_range ⟨b, rfl⟩)

end Tower.IsPowerTower

end TubaWenzl
