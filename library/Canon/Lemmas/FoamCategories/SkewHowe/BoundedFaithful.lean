/-
Elements that kill a module with all highest weights kill every module with bounded weights.
-/
import Canon.Lemmas.FoamCategories.SkewHowe.BoundedModules

/-!
# Comparison of modules with bounded weights

If a module with bounded weights has a highest weight vector at every bounded dominant weight,
then a combination of words in `e` and `f` that kills its weight space at `lam` kills the weight
space at `lam` of every module with bounded weights, finite-dimensional or not.

* `FoamCat.letterEval`: the operator of a combination of words.
* `FoamCat.IsBoundedModule.letterEval_eq_zero`: the comparison.
-/

open QuantumGroup QuantumGroup.Triangular QuantumGroup.Words

noncomputable section

namespace FoamCat

variable {m : ℕ} {k : Type*} [Field k] {q : kˣ} {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module k V] {e f : Fin (m - 1) → Module.End k V}
  {g : ((Fin m → ℤ) →+ ℤ) → Module.End k V} {W : (Fin m → ℤ) → Submodule k V}
  {V' : Type*} [AddCommGroup V'] [Module k V'] {e' f' : Fin (m - 1) → Module.End k V'}
  {g' : ((Fin m → ℤ) →+ ℤ) → Module.End k V'} {W' : (Fin m → ℤ) → Submodule k V'}

/-- The operator of a combination of words in the letters `E_i` and `F_i`. -/
def letterEval (e f : Fin (m - 1) → Module.End k V) :
    FreeAlgebra k (ℤˣ × Fin (m - 1)) →ₐ[k] Module.End k V :=
  FreeAlgebra.lift k fun s => if s.1 = 1 then e s.2 else f s.2

/-- A linear map that commutes with the letters commutes with their combinations. -/
theorem letterEval_map (φ : V →ₗ[k] V') (he : ∀ i x, φ (e i x) = e' i (φ x))
    (hf : ∀ i x, φ (f i x) = f' i (φ x)) (a : FreeAlgebra k (ℤˣ × Fin (m - 1))) (x : V) :
    φ (letterEval e f a x) = letterEval e' f' a (φ x) := by
  induction a using FreeAlgebra.induction generalizing x with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 s =>
    simp only [letterEval, FreeAlgebra.lift_ι_apply]
    split_ifs
    · exact he _ x
    · exact hf _ x
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]

/-- A stable subspace is stable under the combinations. -/
theorem letterEval_mem {S : Submodule k V} (he : ∀ i, ∀ x ∈ S, e i x ∈ S)
    (hf : ∀ i, ∀ x ∈ S, f i x ∈ S) (a : FreeAlgebra k (ℤˣ × Fin (m - 1))) :
    ∀ x ∈ S, letterEval e f a x ∈ S := by
  induction a using FreeAlgebra.induction with
  | grade0 r => intro x hx; simpa [Algebra.algebraMap_eq_smul_one] using S.smul_mem r hx
  | grade1 s =>
    intro x hx
    simp only [letterEval, FreeAlgebra.lift_ι_apply]
    split_ifs
    · exact he _ x hx
    · exact hf _ x hx
  | mul a b ha hb =>
    intro x hx
    rw [map_mul, Module.End.mul_apply]
    exact ha _ (hb x hx)
  | add a b ha hb =>
    intro x hx
    rw [map_add, LinearMap.add_apply]
    exact S.add_mem (ha x hx) (hb x hx)

/-- The operators of two modules acting on pairs. -/
def pairOp (T : Module.End k V) (T' : Module.End k V') : Module.End k (V × V') :=
  T.prodMap T'

namespace IsBoundedModule

variable (h : IsBoundedModule n q e f g W) (hq : ∀ j : ℕ, j ≠ 0 → q ^ j ≠ 1)

include h

/-- The pairs of vectors of two modules with bounded weights form one. -/
theorem prod (h' : IsBoundedModule n q e' f' g' W') :
    IsBoundedModule n q (fun i => pairOp (e i) (e' i)) (fun i => pairOp (f i) (f' i))
      (fun μ => pairOp (g μ) (g' μ)) fun ν => (W ν).prod (W' ν) where
  preRep :=
    { g_zero := by rw [h.preRep.g_zero, h'.preRep.g_zero]; exact LinearMap.prodMap_one
      g_add := fun μ ν => by
        rw [h.preRep.g_add, h'.preRep.g_add]; exact (LinearMap.prodMap_mul _ _ _ _).symm
      g_e := fun μ i => LinearMap.ext fun x => Prod.ext
        (LinearMap.congr_fun (h.preRep.g_e μ i) x.1)
        (LinearMap.congr_fun (h'.preRep.g_e μ i) x.2)
      g_f := fun μ i => LinearMap.ext fun x => Prod.ext
        (LinearMap.congr_fun (h.preRep.g_f μ i) x.1)
        (LinearMap.congr_fun (h'.preRep.g_f μ i) x.2)
      e_f := fun i => LinearMap.ext fun x => Prod.ext
        (LinearMap.congr_fun (h.preRep.e_f i) x.1) (LinearMap.congr_fun (h'.preRep.e_f i) x.2)
      e_f_ne := fun i j hij => LinearMap.ext fun x => Prod.ext
        (LinearMap.congr_fun (h.preRep.e_f_ne i j hij) x.1)
        (LinearMap.congr_fun (h'.preRep.e_f_ne i j hij) x.2) }
  g_apply μ ν v hv := Prod.ext (h.g_apply μ ν _ hv.1) (h'.g_apply μ ν _ hv.2)
  e_mem i ν v hv := ⟨h.e_mem i ν _ hv.1, h'.e_mem i ν _ hv.2⟩
  f_mem i ν v hv := ⟨h.f_mem i ν _ hv.1, h'.f_mem i ν _ hv.2⟩
  eq_bot ν hν := by rw [h.eq_bot ν hν, h'.eq_bot ν hν, Submodule.prod_bot]
  iSup_eq_top := by
    refine eq_top_iff.2 fun x _ => ?_
    have h1 : (x.1, (0 : V')) ∈ ⨆ ν, (W ν).prod (W' ν) := by
      refine Submodule.iSup_induction W
        (motive := fun a => (a, (0 : V')) ∈ ⨆ ν, (W ν).prod (W' ν))
        (by rw [h.iSup_eq_top]; exact Submodule.mem_top)
        (fun ν a ha => Submodule.mem_iSup_of_mem ν ⟨ha, Submodule.zero_mem _⟩)
        (Submodule.zero_mem _) fun a b ha hb => by simpa using Submodule.add_mem _ ha hb
    have h2 : ((0 : V), x.2) ∈ ⨆ ν, (W ν).prod (W' ν) := by
      refine Submodule.iSup_induction W'
        (motive := fun a => ((0 : V), a) ∈ ⨆ ν, (W ν).prod (W' ν))
        (by rw [h'.iSup_eq_top]; exact Submodule.mem_top)
        (fun ν a ha => Submodule.mem_iSup_of_mem ν ⟨Submodule.zero_mem _, ha⟩)
        (Submodule.zero_mem _) fun a b ha hb => by simpa using Submodule.add_mem _ ha hb
    simpa using Submodule.add_mem _ h1 h2

include hq in
/-- A vector killed by all the projections is zero. -/
theorem eq_zero_of_weightProj {x : V} (hx : ∀ ν, weightProj n q g ν x = 0) : x = 0 := by
  classical
  have htop : x ∈ ⨆ ν, W ν := by rw [h.iSup_eq_top]; exact Submodule.mem_top
  obtain ⟨c, hc, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 htop
  refine Finset.sum_eq_zero fun ν _ => ?_
  have h1 := hx ν
  rw [Finsupp.sum, map_sum, Finset.sum_eq_single ν
    (fun ν' _ hne => h.weightProj_apply_of_ne hne (hc ν'))
    (fun hν => by rw [Finsupp.notMem_support_iff.1 hν, map_zero]),
    h.weightProj_apply_self hq (hc ν)] at h1
  exact h1

omit h in
/-- The projection maps a subspace stable under the torus to itself. -/
theorem weightProj_mem {S : Submodule k V} (hg : ∀ μ, ∀ x ∈ S, g μ x ∈ S) (ν : Fin m → ℤ)
    {x : V} (hx : x ∈ S) : weightProj n q g ν x ∈ S := by
  refine prod_apply_mem (fun T hT y hy => ?_) hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hT
  rw [weightFactor]
  split_ifs
  · exact hy
  · rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact S.smul_mem _ (S.sub_mem (hg _ y hy) (S.smul_mem _ hy))

include hq in
/-- In finite dimension, a module with a highest weight vector at every bounded dominant weight
detects the combinations that act as zero. -/
theorem letterEval_eq_zero_of_finite [FiniteDimensional k V] [FiniteDimensional k V']
    (h' : IsBoundedModule n q e' f' g' W')
    (hprim : ∀ ν, IsBounded n ν → (∀ i, 0 ≤ (ReductiveDatum.gl m).coroot i ν) →
      ∃ p, p ≠ 0 ∧ IsHighest e' W' ν p)
    {lam : Fin m → ℤ} (a : FreeAlgebra k (ℤˣ × Fin (m - 1)))
    (ha : ∀ z ∈ W' lam, letterEval e' f' a z = 0) {z : V} (hz : z ∈ W lam) :
    letterEval e f a z = 0 := by
  classical
  let gen : {b : (Fin m → ℤ) × V × List (Fin (m - 1)) // IsHighest e W b.1 b.2.1} → V :=
    fun b => (b.1.2.2.map f).prod b.1.2.1
  have hzs : z ∈ Submodule.span k (Set.range gen) := by
    have h1 : z ∈ primitiveSpan e f W := by
      rw [h.primitiveSpan_eq_top hq]; exact Submodule.mem_top
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨ν, p, l, hp, rfl⟩
    exact Submodule.subset_span ⟨⟨(ν, p, l), hp⟩, rfl⟩
  have hzs' := h.mem_span_of_weight hq (fun b => h.prod_f_highest_mem b.2 _) hz hzs
  suffices hgen : ∀ b, b.1.1 - wordWeight b.1.2.2 = lam → letterEval e f a (gen b) = 0 by
    have hle : Submodule.span k (gen '' {b | b.1.1 - wordWeight b.1.2.2 = lam}) ≤
        LinearMap.ker (letterEval e f a) :=
      Submodule.span_le.2 (by rintro _ ⟨b, hb, rfl⟩; exact hgen b hb)
    exact hle hzs'
  rintro ⟨⟨ν, p, l⟩, hp⟩ hlam
  by_cases hp0 : p = 0
  · simp [gen, hp0]
  obtain ⟨p', hp'0, hp'⟩ := hprim ν (h.bounded_of_ne hp.1 hp0)
    (h.highest_coroot_nonneg hq hp hp0)
  have hP := h.prod h'
  set eP := fun i => pairOp (e i) (e' i) with heP
  set fP := fun i => pairOp (f i) (f' i) with hfP
  set gP := fun μ => pairOp (g μ) (g' μ) with hgP
  set WP := fun ν => (W ν).prod (W' ν) with hWP
  have hPP : IsHighest eP WP ν (p, p') :=
    ⟨⟨hp.1, hp'.1⟩, fun i => Prod.ext (hp.2 i) (hp'.2 i)⟩
  have hP0 : (p, p') ≠ (0 : V × V') := fun h0 => hp0 (congrArg Prod.fst h0)
  set D := Submodule.span k
    (Set.range fun w : List (Fin (m - 1)) => (w.map fP).prod (p, p')) with hD
  have hDe : ∀ i, ∀ x ∈ D, eP i x ∈ D := by
    intro i x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      exact e_apply_prod_f_mem hP.preRep (fun j => hP.g_root_apply hPP.1 j) hPP.2 i w
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y y' _ _ hy hy' => rw [map_add]; exact Submodule.add_mem _ hy hy'
    | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
  have hDf : ∀ i, ∀ x ∈ D, fP i x ∈ D := by
    intro i x hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨w, rfl⟩ := hy; exact Submodule.subset_span ⟨i :: w, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y y' _ _ hy hy' => rw [map_add]; exact Submodule.add_mem _ hy hy'
    | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
  have hDg : ∀ μ, ∀ x ∈ D, gP μ x ∈ D := by
    intro μ x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      rw [hP.g_apply μ _ _ (hP.prod_f_highest_mem hPP w)]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y y' _ _ hy hy' => rw [map_add]; exact Submodule.add_mem _ hy hy'
    | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
  -- the part of `D` over zero in the second module vanishes
  have hK : ∀ x ∈ D, x.2 = 0 → x = 0 := by
    set K := D ⊓ LinearMap.ker (LinearMap.snd k V V') with hKdef
    have hKe : ∀ i, ∀ x ∈ K, eP i x ∈ K := fun i x hx =>
      ⟨hDe i x hx.1, by
        have h2 : x.2 = 0 := hx.2
        show e' i x.2 = 0
        rw [h2, map_zero]⟩
    have hKg : ∀ μ, ∀ x ∈ K, gP μ x ∈ K := fun μ x hx =>
      ⟨hDg μ x hx.1, by
        have h2 : x.2 = 0 := hx.2
        show g' μ x.2 = 0
        rw [h2, map_zero]⟩
    intro x hxD hx2
    by_contra hx0
    obtain ⟨ν₁, hν₁⟩ : ∃ ν₁, ∃ y ∈ K, y ∈ WP ν₁ ∧ y ≠ 0 := by
      by_contra hall
      refine hx0 (hP.eq_zero_of_weightProj hq fun ν₁ => ?_)
      by_contra hne
      refine hall ⟨ν₁, _, weightProj_mem hKg ν₁ ⟨hxD, hx2⟩, ?_, hne⟩
      have htop : x ∈ ⨆ ν', WP ν' := by rw [hP.iSup_eq_top]; exact Submodule.mem_top
      refine Submodule.iSup_induction WP
        (motive := fun y => weightProj n q gP ν₁ y ∈ WP ν₁) htop (fun ν' y hy => ?_)
        (by rw [map_zero]; exact Submodule.zero_mem _)
        fun y y' hy hy' => by rw [map_add]; exact Submodule.add_mem _ hy hy'
      by_cases he : ν' = ν₁
      · subst he
        rwa [hP.weightProj_apply_self hq hy]
      · rw [hP.weightProj_apply_of_ne he hy]
        exact Submodule.zero_mem _
    obtain ⟨ν₀, ⟨y, hyK, hyW, hy0⟩, hmax⟩ := exists_top_weight (n := n)
      (P := fun ν' => ∃ y ∈ K, y ∈ WP ν' ∧ y ≠ 0)
      (fun ν' ⟨y, _, hy, hy0⟩ => hP.bounded_of_ne hy hy0) ⟨ν₁, hν₁⟩
    have hye : ∀ i, eP i y = 0 := fun i => by_contra fun hne =>
      hmax i ⟨_, hKe i y hyK, hP.e_mem i _ _ hyW, hne⟩
    obtain ⟨-, hys⟩ := hP.mem_span_of_highest hq hPP hP0 ⟨hyW, hye⟩ hy0 hyK.1
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hys
    have h2 : c • p' = 0 := hyK.2
    rcases smul_eq_zero.1 h2 with hc | hc
    · exact hy0 (by rw [hc, zero_smul])
    · exact hp'0 hc
  have hmem : letterEval eP fP a ((l.map fP).prod (p, p')) ∈ D :=
    letterEval_mem hDe hDf a _ (Submodule.subset_span ⟨l, rfl⟩)
  have hfst : ((l.map fP).prod (p, p')).1 = (l.map f).prod p := by
    clear hmem hlam hp
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      exact congrArg (f j) ih
  have hsnd : ((l.map fP).prod (p, p')).2 = (l.map f').prod p' := by
    clear hmem hlam hp hfst
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      exact congrArg (f' j) ih
  have h2 : (letterEval eP fP a ((l.map fP).prod (p, p'))).2 = 0 := by
    have := letterEval_map (e := eP) (f := fP) (e' := e') (f' := f') (LinearMap.snd k V V')
      (fun _ _ => rfl) (fun _ _ => rfl) a ((l.map fP).prod (p, p'))
    refine this.trans (ha _ ?_)
    show ((l.map fP).prod (p, p')).2 ∈ _
    rw [hsnd, ← (hlam : ν - wordWeight l = lam)]
    exact h'.prod_f_mem l hp'.1
  have h1 := letterEval_map (e := eP) (f := fP) (e' := e) (f' := f) (LinearMap.fst k V V')
    (fun _ _ => rfl) (fun _ _ => rfl) a ((l.map fP).prod (p, p'))
  rw [hK _ hmem h2] at h1
  simp only [LinearMap.fst_apply, Prod.fst_zero] at h1
  rw [hfst] at h1
  exact h1.symm

/-- All long words of lowering or raising operators kill the weight vectors. -/
theorem exists_word_bound :
    ∃ L : ℕ, ∀ (ν : Fin m → ℤ) (x : V), x ∈ W ν → ∀ u : List (Fin (m - 1)), L ≤ u.length →
      (u.map e).prod x = 0 ∧ (u.map f).prod x = 0 := by
  have hfin : {ν : Fin m → ℤ | IsBounded n ν}.Finite :=
    (Set.Finite.pi fun _ => Set.finite_Icc (0 : ℤ) n).subset fun ν hν a _ =>
      ⟨(hν a).1, (hν a).2⟩
  obtain ⟨B, hB⟩ := (hfin.image fun ν => (glHeight m ν).natAbs).bddAbove
  refine ⟨2 * B + 1, fun ν x hx u hu => ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  have hb : (glHeight m ν).natAbs ≤ B := hB ⟨ν, h.bounded_of_ne hx hx0, rfl⟩
  constructor <;> by_contra hne
  · have h2 : (glHeight m (ν + wordWeight u)).natAbs ≤ B :=
      hB ⟨_, h.bounded_of_ne (h.prod_e_mem u hx) hne, rfl⟩
    rw [map_add, glHeight_wordWeight] at h2
    omega
  · have h2 : (glHeight m (ν - wordWeight u)).natAbs ≤ B :=
      hB ⟨_, h.bounded_of_ne (h.prod_f_mem u hx) hne, rfl⟩
    rw [map_sub, glHeight_wordWeight] at h2
    omega

include hq in
/-- A module with a highest weight vector at every bounded dominant weight detects the
combinations that act as zero on the modules with bounded weights. -/
theorem letterEval_eq_zero [FiniteDimensional k V'] (h' : IsBoundedModule n q e' f' g' W')
    (hprim : ∀ ν, IsBounded n ν → (∀ i, 0 ≤ (ReductiveDatum.gl m).coroot i ν) →
      ∃ p, p ≠ 0 ∧ IsHighest e' W' ν p)
    {lam : Fin m → ℤ} (a : FreeAlgebra k (ℤˣ × Fin (m - 1)))
    (ha : ∀ z ∈ W' lam, letterEval e' f' a z = 0) {z : V} (hz : z ∈ W lam) :
    letterEval e f a z = 0 := by
  classical
  obtain ⟨L, hL⟩ := h.exists_word_bound
  let gen : List (Fin (m - 1)) × List (Fin (m - 1)) → V :=
    fun b => (b.1.map f).prod ((b.2.map e).prod z)
  let short : Set (List (Fin (m - 1)) × List (Fin (m - 1))) :=
    {u | u.length < L} ×ˢ {u | u.length < L}
  set S := Submodule.span k (gen '' short) with hS
  have hwt : ∀ b, gen b ∈ W (lam + wordWeight b.2 - wordWeight b.1) := fun b =>
    h.prod_f_mem _ (h.prod_e_mem _ hz)
  have hgenS : ∀ b, gen b ∈ S := fun b => by
    by_cases h1 : b.1.length < L
    · by_cases h2 : b.2.length < L
      · exact Submodule.subset_span ⟨b, ⟨h1, h2⟩, rfl⟩
      · simp only [gen, (hL _ _ hz b.2 (by omega)).1, map_zero]
        exact Submodule.zero_mem _
    · simp only [gen, (hL _ _ (h.prod_e_mem b.2 hz) b.1 (by omega)).2]
      exact Submodule.zero_mem _
  have hstab : ∀ T : Module.End k V, (∀ b, T (gen b) ∈ S) → ∀ x ∈ S, T x ∈ S :=
    fun T hT x hx => by
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨b, -, rfl⟩ := hy; exact hT b
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y y' _ _ hy hy' => rw [map_add]; exact Submodule.add_mem _ hy hy'
    | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
  have hSf : ∀ i, ∀ x ∈ S, f i x ∈ S := fun i =>
    hstab _ fun b => hgenS (i :: b.1, b.2)
  have hSg : ∀ μ, ∀ x ∈ S, g μ x ∈ S := fun μ =>
    hstab _ fun b => by
      rw [h.g_apply μ _ _ (hwt b)]
      exact Submodule.smul_mem _ _ (hgenS b)
  have hSe : ∀ i, ∀ x ∈ S, e i x ∈ S := fun i => hstab _ fun b => by
    obtain ⟨u, w⟩ := b
    induction u with
    | nil => exact hgenS ([], i :: w)
    | cons j u ih =>
      have h1 : e i (gen (j :: u, w)) =
          f j (e i (gen (u, w))) + (e i * f j - f j * e i) (gen (u, w)) := by
        simp only [gen, List.map_cons, List.prod_cons, Module.End.mul_apply, LinearMap.sub_apply]
        abel
      rw [h1]
      refine S.add_mem (hSf j _ ih) ?_
      rw [e_mul_f_sub_ite h.preRep]
      split_ifs
      · rw [LinearMap.smul_apply, LinearMap.sub_apply]
        exact S.smul_mem _ (S.sub_mem (hSg _ _ (hgenS _)) (hSg _ _ (hgenS _)))
      · exact S.zero_mem
  have : FiniteDimensional k S := FiniteDimensional.span_of_finite k
    (((List.finite_length_lt _ L).prod (List.finite_length_lt _ L)).image gen)
  let eS := fun i => (e i).restrict (hSe i)
  let fS := fun i => (f i).restrict (hSf i)
  let gS := fun μ => (g μ).restrict (hSg μ)
  have hres : IsBoundedModule n q eS fS gS fun ν => (W ν).comap S.subtype :=
    { preRep :=
        { g_zero := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h.preRep.g_zero x.1)
          g_add := fun μ ν =>
            LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h.preRep.g_add μ ν) x.1)
          g_e := fun μ i =>
            LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h.preRep.g_e μ i) x.1)
          g_f := fun μ i =>
            LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h.preRep.g_f μ i) x.1)
          e_f := fun i =>
            LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h.preRep.e_f i) x.1)
          e_f_ne := fun i j hij =>
            LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (h.preRep.e_f_ne i j hij) x.1) }
      g_apply := fun μ ν v hv => Subtype.ext (h.g_apply μ ν v.1 hv)
      e_mem := fun i ν v hv => h.e_mem i ν v.1 hv
      f_mem := fun i ν v hv => h.f_mem i ν v.1 hv
      eq_bot := fun ν hν => by
        rw [h.eq_bot ν hν, Submodule.comap_bot, Submodule.ker_subtype]
      iSup_eq_top := eq_top_iff.2 fun x _ => by
        have key : ∀ y (hy : y ∈ S), (⟨y, hy⟩ : S) ∈ ⨆ ν, (W ν).comap S.subtype := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨b, -, rfl⟩ := hy
            exact Submodule.mem_iSup_of_mem _ (hwt b)
          | zero => exact Submodule.zero_mem _
          | add y y' _ _ hy hy' => exact Submodule.add_mem _ hy hy'
          | smul r y _ hy => exact Submodule.smul_mem _ r hy
        exact key x.1 x.2 }
  have hzS : z ∈ S := hgenS ([], [])
  have h0 := hres.letterEval_eq_zero_of_finite hq h' hprim a ha (z := ⟨z, hzS⟩) hz
  have h1 := letterEval_map (e := eS) (f := fS) (e' := e) (f' := f) S.subtype
    (fun _ _ => rfl) (fun _ _ => rfl) a ⟨z, hzS⟩
  rw [h0] at h1
  simpa using h1.symm

end IsBoundedModule

end FoamCat
