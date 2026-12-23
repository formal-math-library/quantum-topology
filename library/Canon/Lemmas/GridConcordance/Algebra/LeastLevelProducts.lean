/-
The least levels of tensor products and duals of complexes with one-dimensional homology.
-/
import Canon.GridConcordance.FilteredComplex
import Canon.Lemmas.Filtration.NonzeroLevel
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The least levels of tensor products and duals

Let the homology of a finitely generated filtered complex over the field with two elements be
one-dimensional, and let `n` be the least level with a cycle `z` that is not a boundary.  Then a
functional `φ` vanishes on the boundaries and below the level `n` and is `1` on `z`, and the
identity is homotopic, without regard to levels, to `x ↦ φ(x) z`.  So the least level of the dual
is `-n`, and least levels add over tensor products.

## Main results

* `GridConcordance.FilteredComplex.isLeast_dual`: the least level of the dual.
* `GridConcordance.FilteredComplex.isLeast_tensor`: the least level of a tensor product.
-/

namespace GridConcordance.FilteredComplex

variable {C C' : FilteredComplex}

/-- A least cycle `z`, a functional that detects it and vanishes on the boundaries and below the
level, and a homotopy of the identity to their composite, levels disregarded. -/
theorem exists_detecting_functional {n : ℤ}
    (h : Module.finrank (ZMod 2) (LinearMap.ker C.d) =
      Module.finrank (ZMod 2) (LinearMap.range C.d) + 1)
    (hn : IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} n) :
    ∃ (z : C.Generator →₀ ZMod 2) (φ : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
      (k : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.Generator →₀ ZMod 2)),
      z ∈ C.filtration n ∧ C.d z = 0 ∧ φ z = 1 ∧ (∀ x, φ (C.d x) = 0) ∧
        (∀ x ∈ C.filtration (n - 1), φ x = 0) ∧
        ∀ x, x = C.d (k x) + k (C.d x) + φ x • z := by
  rw [_root_.FilteredComplex.isLeast_inducedFiltration_ne_bot_iff _
    (monotone_filtration C)] at hn
  obtain ⟨⟨z, hz, hdz, hzr⟩, hlow⟩ := hn
  have hzn : z ∉ C.filtration (n - 1) ⊔ LinearMap.range C.d := by
    intro hmem
    obtain ⟨a, ha, b, ⟨c, rfl⟩, hab⟩ := Submodule.mem_sup.1 hmem
    have hda : C.d a = 0 := by
      rw [← hab, map_add, show C.d (C.d c) = 0 from LinearMap.congr_fun C.d_comp_d c,
        add_zero] at hdz
      exact hdz
    obtain ⟨e, he⟩ := hlow a ha hda
    exact hzr ⟨e + c, by rw [map_add, he, hab]⟩
  obtain ⟨φ₀, hφ₀, hker⟩ := Submodule.exists_le_ker_of_notMem (K := ZMod 2) hzn
  set φ := (φ₀ z)⁻¹ • φ₀ with hφ
  have hφz : φ z = 1 := by simp [hφ, hφ₀]
  have hφ0 : ∀ x ∈ C.filtration (n - 1) ⊔ LinearMap.range C.d, φ x = 0 := fun x hx => by
    have := LinearMap.mem_ker.1 (hker hx)
    simp [hφ, this]
  have hφd : ∀ x, φ (C.d x) = 0 := fun x => hφ0 _ (Submodule.mem_sup_right ⟨x, rfl⟩)
  have : Module.Projective (ZMod 2) (LinearMap.range C.d) := inferInstance
  obtain ⟨s₀, hs₀⟩ := C.d.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict C.d)
  obtain ⟨s₁, hs₁⟩ := LinearMap.exists_extend s₀
  set s := s₁ - (φ ∘ₗ s₁).smulRight z with hs
  have hds : ∀ y ∈ LinearMap.range C.d, C.d (s y) = y := fun y hy => by
    have h1 : s₁ y = s₀ ⟨y, hy⟩ := LinearMap.congr_fun hs₁ ⟨y, hy⟩
    have h2 : C.d (s₀ ⟨y, hy⟩) = y := congrArg Subtype.val (LinearMap.congr_fun hs₀ ⟨y, hy⟩)
    simp [hs, h1, h2, hdz]
  have hφs : ∀ y, φ (s y) = 0 := fun y => by simp [hs, hφz]
  have hle : LinearMap.ker C.d = LinearMap.range C.d ⊔ Submodule.span (ZMod 2) {z} := by
    refine (Submodule.eq_of_le_of_finrank_le (sup_le ?_ ?_) ?_).symm
    · exact LinearMap.range_le_ker_iff.2 C.d_comp_d
    · rwa [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    · rw [h]
      exact Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne le_sup_left fun e => hzr (by
          rw [e]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self z)))
  have hcyc : ∀ x, x - s (C.d x) - φ x • z ∈ LinearMap.range C.d := fun x => by
    have hx : x - s (C.d x) ∈ LinearMap.ker C.d := by
      rw [LinearMap.mem_ker, map_sub, hds _ ⟨x, rfl⟩, sub_self]
    rw [hle] at hx
    obtain ⟨b, ⟨c, rfl⟩, w, hw, hb⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have := congrArg φ hb
    simp only [map_add, map_sub, map_smul, hφd, hφz, hφs, zero_add, smul_eq_mul, mul_one,
      sub_zero] at this
    rw [← hb, this, add_sub_cancel_right]
    exact ⟨c, rfl⟩
  refine ⟨z, φ, s ∘ₗ (LinearMap.id - s ∘ₗ C.d - φ.smulRight z), hz, hdz, hφz, hφd,
    fun x hx => hφ0 x (Submodule.mem_sup_left hx), fun x => ?_⟩
  have h1 : C.d (C.d x) = 0 := LinearMap.congr_fun C.d_comp_d x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smulRight_apply, h1, map_zero, hφd, zero_smul, sub_zero]
  rw [hds _ (hcyc x)]
  abel

/-- The transposed differential composes a functional with the differential. -/
private theorem dualD_equivFun (f : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2)
    (x : C.Generator) :
    C.dualD (Finsupp.equivFunOnFinite.symm fun y => f (Finsupp.single y 1)) x =
      f (C.d (Finsupp.single x 1)) := by
  have := Fintype.ofFinite C.Generator
  rw [C.dualD_apply, Finsupp.sum_fintype _ _ (by simp)]
  conv_rhs => rw [← Finsupp.univ_sum_single (C.d (Finsupp.single x 1))]
  simp only [map_sum, Finsupp.coe_equivFunOnFinite_symm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [← Finsupp.smul_single_one, map_smul]
  simp [mul_comm]

/-- **The least level of the dual**, for one-dimensional homology. -/
theorem isLeast_dual {n : ℤ}
    (h : Module.finrank (ZMod 2) (LinearMap.ker C.d) =
      Module.finrank (ZMod 2) (LinearMap.range C.d) + 1)
    (hn : IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} n) :
    IsLeast {k | _root_.FilteredComplex.inducedFiltration C.dual.d C.dual.filtration k ≠ ⊥}
      (-n) := by
  obtain ⟨z, φ, k, hz, hdz, hφz, hφd, hφlow, hhom⟩ := exists_detecting_functional h hn
  let of (f : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2) : C.Generator →₀ ZMod 2 :=
    Finsupp.equivFunOnFinite.symm fun y => f (Finsupp.single y 1)
  let toMap (v : C.Generator →₀ ZMod 2) : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    Finsupp.linearCombination (ZMod 2) v
  have hof : ∀ v, of (toMap v) = v := fun v => Finsupp.ext fun y => by simp [of, toMap]
  have hD : ∀ v, C.dualD v = of (toMap v ∘ₗ C.d) := fun v => Finsupp.ext fun x => by
    conv_lhs => rw [← hof v]
    rw [dualD_equivFun]
    simp [of]
  rw [_root_.FilteredComplex.isLeast_inducedFiltration_ne_bot_iff _ (monotone_filtration _)]
  refine ⟨⟨of φ, fun y hy => ?_, Finsupp.ext fun x => ?_, ?_⟩, fun v hv hdv => ?_⟩
  · change -C.level y ≤ -n
    by_contra hlt
    exact Finsupp.mem_support_iff.1 hy (hφlow _
      (Finsupp.single_mem_supported _ 1 (show C.level y ≤ n - 1 by omega)))
  · exact (dualD_equivFun φ x).trans (hφd _)
  · rintro ⟨v, hv⟩
    have he : φ = toMap v ∘ₗ C.d := Finsupp.lhom_ext' fun y => LinearMap.ext_ring <| by
      have := DFunLike.congr_fun ((hD v).symm.trans hv) y
      simpa [of] using this.symm
    rw [he, LinearMap.comp_apply, hdz, map_zero] at hφz
    exact zero_ne_one hφz
  · have h1 : toMap v ∘ₗ C.d = 0 := Finsupp.lhom_ext' fun y => LinearMap.ext_ring <| by
      have := DFunLike.congr_fun ((hD v).symm.trans hdv) y
      simpa [of, Finsupp.zero_apply] using this.trans (Finsupp.zero_apply (a := y))
    have h2 : toMap v z = 0 := by
      simp only [toMap, Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero fun y hy => ?_
      by_contra hne
      have hy1 : C.level y ≤ n := hz hy
      have hy2 : -C.level y ≤ -n - 1 :=
        hv (Finsupp.mem_support_iff.2 fun e => hne (mul_eq_zero_of_right _ e))
      omega
    refine ⟨of (toMap v ∘ₗ k), Finsupp.ext fun (x : C.Generator) => ?_⟩
    change C.dualD (Finsupp.equivFunOnFinite.symm fun y =>
      (toMap v ∘ₗ k) (Finsupp.single y 1)) x = (v : C.Generator →₀ ZMod 2) x
    rw [dualD_equivFun, LinearMap.comp_apply]
    have h3 := congrArg (toMap v) (hhom (Finsupp.single x 1))
    simp only [map_add, map_smul, h2, smul_eq_mul, mul_zero, add_zero] at h3
    have h4 : toMap v (C.d (k (Finsupp.single x 1))) = 0 :=
      LinearMap.congr_fun h1 (k (Finsupp.single x 1))
    rw [h4, zero_add] at h3
    refine h3.symm.trans ?_
    exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

variable (C C') in
/-- The bilinear map that takes a pair of chains to their product chain. -/
private noncomputable def pair :
    (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C'.Generator →₀ ZMod 2) →ₗ[ZMod 2]
      (C.Generator × C'.Generator →₀ ZMod 2) :=
  Finsupp.linearCombination (ZMod 2) fun x =>
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) fun y => (x, y)

/-- The product of two generators. -/
private theorem pair_single (x : C.Generator) (y : C'.Generator) :
    pair C C' (Finsupp.single x 1) (Finsupp.single y 1) = Finsupp.single (x, y) 1 := by
  simp [pair]

/-- A linear map defined on pairs of generators by a bilinear map agrees with it on all pairs of
chains. -/
private theorem linearCombination_pair {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (B : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C'.Generator →₀ ZMod 2) →ₗ[ZMod 2] V)
    (u : C.Generator →₀ ZMod 2) (w : C'.Generator →₀ ZMod 2) :
    Finsupp.linearCombination (ZMod 2)
        (fun p => B (Finsupp.single p.1 1) (Finsupp.single p.2 1)) (pair C C' u w) = B u w := by
  have : (pair C C').compr₂ (Finsupp.linearCombination (ZMod 2)
      fun p => B (Finsupp.single p.1 1) (Finsupp.single p.2 1)) = B :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.lhom_ext' fun y =>
      LinearMap.ext_ring <| by simp [pair_single]
  exact LinearMap.congr_fun (LinearMap.congr_fun this u) w

/-- The differential of a product of chains. -/
private theorem tensorD_pair (u : C.Generator →₀ ZMod 2) (w : C'.Generator →₀ ZMod 2) :
    tensorD C C' (pair C C' u w) = pair C C' (C.d u) w + pair C C' u (C'.d w) := by
  have : (pair C C').compr₂ (tensorD C C') =
      (pair C C') ∘ₗ C.d + (pair C C').compl₂ C'.d :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| Finsupp.lhom_ext' fun y =>
      LinearMap.ext_ring <| by
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.compr₂_apply,
          LinearMap.add_apply, LinearMap.compl₂_apply, pair_single, tensorD_single]
        refine congrArg₂ (· + ·) ?_ (by simp [pair])
        simp [pair, Finsupp.linearCombination_apply, Finsupp.mapDomain, LinearMap.finsupp_sum_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun this u) w

/-- The product of chains of the levels `a` and `b` has level `a + b`. -/
private theorem pair_mem_filtration {u : C.Generator →₀ ZMod 2} {w : C'.Generator →₀ ZMod 2}
    {a b : ℤ} (hu : u ∈ C.filtration a) (hw : w ∈ C'.filtration b) :
    (pair C C' u w : C.Generator × C'.Generator →₀ ZMod 2) ∈
      (C.tensor C').filtration (a + b) := by
  classical
  intro p hp
  rw [pair, Finsupp.linearCombination_apply, LinearMap.finsupp_sum_apply] at hp
  obtain ⟨x, hx, hp⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hp)
  obtain ⟨y, hy, rfl⟩ :=
    Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.support_smul hp))
  exact add_le_add (α := ℤ) (hu hx) (hw hy)

/-- **Least levels add over tensor products**, for one-dimensional homology. -/
theorem isLeast_tensor {n n' : ℤ}
    (h : Module.finrank (ZMod 2) (LinearMap.ker C.d) =
      Module.finrank (ZMod 2) (LinearMap.range C.d) + 1)
    (h' : Module.finrank (ZMod 2) (LinearMap.ker C'.d) =
      Module.finrank (ZMod 2) (LinearMap.range C'.d) + 1)
    (hn : IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} n)
    (hn' : IsLeast {k | _root_.FilteredComplex.inducedFiltration C'.d C'.filtration k ≠ ⊥} n') :
    IsLeast {k | _root_.FilteredComplex.inducedFiltration (C.tensor C').d
      (C.tensor C').filtration k ≠ ⊥} (n + n') := by
  obtain ⟨z, φ, k, hz, hdz, hφz, hφd, hφlow, hhom⟩ := exists_detecting_functional h hn
  obtain ⟨z', φ', k', hz', hdz', hφz', hφd', hφlow', hhom'⟩ := exists_detecting_functional h' hn'
  -- the product functional, the homotopy and the slice
  let Φ := Finsupp.linearCombination (ZMod 2) fun p : C.Generator × C'.Generator =>
    φ (Finsupp.single p.1 1) * φ' (Finsupp.single p.2 1)
  let H := Finsupp.linearCombination (ZMod 2) fun p : C.Generator × C'.Generator =>
    pair C C' (k (Finsupp.single p.1 1)) (Finsupp.single p.2 1)
  let W := Finsupp.linearCombination (ZMod 2) fun p : C.Generator × C'.Generator =>
    φ (Finsupp.single p.1 1) • Finsupp.single p.2 (1 : ZMod 2)
  have hΦ : ∀ u w, Φ (pair C C' u w) = φ u * φ' w :=
    linearCombination_pair ((LinearMap.mul (ZMod 2) (ZMod 2)).compl₁₂ φ φ')
  have hH : ∀ u w, H (pair C C' u w) = pair C C' (k u) w :=
    linearCombination_pair ((pair C C') ∘ₗ k)
  have hW : ∀ u w, W (pair C C' u w) = φ u • w :=
    linearCombination_pair (φ.smulRight LinearMap.id)
  have hΦd : Φ ∘ₗ tensorD C C' = 0 :=
    Finsupp.lhom_ext' fun ⟨x, y⟩ => LinearMap.ext_ring <| by
      simp [← pair_single, tensorD_pair, hΦ, hφd, hφd']
  have hWd : W ∘ₗ tensorD C C' = C'.d ∘ₗ W :=
    Finsupp.lhom_ext' fun ⟨x, y⟩ => LinearMap.ext_ring <| by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        Finsupp.lsingle_apply, ← pair_single, tensorD_pair]
      simp only [map_add, hW, hφd, zero_smul, zero_add, map_smul]
  have hid : LinearMap.id = tensorD C C' ∘ₗ H + H ∘ₗ tensorD C C' + (pair C C' z) ∘ₗ W :=
    Finsupp.lhom_ext' fun ⟨x, y⟩ => LinearMap.ext_ring <| by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply,
        LinearMap.add_apply, ← pair_single, tensorD_pair, map_add, hH, hW, map_smul]
      conv_lhs => rw [hhom (Finsupp.single x 1)]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
      rw [← add_assoc (pair C C' (C.d (k _)) _ + _), add_right_comm (pair C C' (C.d (k _)) _)
        (pair C C' (k _) (C'.d _)), add_assoc (_ + pair C C' (k (C.d _)) _) (pair C C' _ _),
        ZModModule.add_self, add_zero]
  rw [_root_.FilteredComplex.isLeast_inducedFiltration_ne_bot_iff _ (monotone_filtration _)]
  refine ⟨⟨pair C C' z z', pair_mem_filtration hz hz', ?_, ?_⟩,
    fun (v : C.Generator × C'.Generator →₀ ZMod 2) hv hdv => ?_⟩
  · refine (tensorD_pair z z').trans ?_
    simp [hdz, hdz']
    rfl
  · rintro ⟨v, hv⟩
    have := congrArg Φ hv
    rw [show Φ ((C.tensor C').d v) = 0 from LinearMap.congr_fun hΦd v, hΦ, hφz, hφz'] at this
    simp at this
  · have hΦv : Φ v = 0 := by
      simp only [Φ, Finsupp.linearCombination_apply]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hlev : C.level p.1 + C'.level p.2 ≤ n + n' - 1 := hv hp
      by_cases h1 : C.level p.1 ≤ n - 1
      · simp [hφlow _ (Finsupp.single_mem_supported _ 1 h1)]
      · simp [hφlow' _ (Finsupp.single_mem_supported _ 1
          (show C'.level p.2 ≤ n' - 1 by omega))]
    have hv0 : tensorD C C' v = 0 := hdv
    have hvd : v = tensorD C C' (H v) + pair C C' z (W v) := by
      have := LinearMap.congr_fun hid v
      simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.comp_apply, hv0, map_zero,
        add_zero] at this
      exact this
    have hWv : C'.d (W v) = 0 :=
      (LinearMap.congr_fun hWd v).symm.trans ((congrArg W hv0).trans (map_zero W))
    have hw : W v = C'.d (k' (W v)) + φ' (W v) • z' := by
      have := hhom' (W v)
      rwa [hWv, map_zero, add_zero] at this
    have hφW : φ' (W v) = 0 := by
      rw [hvd, map_add, hΦ, hφz, one_mul,
        show Φ (tensorD C C' (H v)) = 0 from LinearMap.congr_fun hΦd _, zero_add] at hΦv
      exact hΦv
    rw [hφW, zero_smul, add_zero] at hw
    refine ⟨H v + pair C C' z (k' (W v)), ?_⟩
    change tensorD C C' _ = v
    rw [map_add, tensorD_pair, hdz, map_zero, LinearMap.zero_apply, zero_add, ← hw, ← hvd]

end GridConcordance.FilteredComplex
