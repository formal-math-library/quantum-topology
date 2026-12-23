import Canon.Lemmas.LinearAlgebra.TriangularSpectrum

/-!
# Joint spectra on finite-dimensional stable subspaces

For a commuting family of maps of a space of any dimension, a finite-dimensional stable subspace
is the sum of its intersections with the joint generalised eigenspaces, and the dimensions of
these intersections are additive in exact sequences of intertwining maps.

## Main statements

* `GarsideBaxter.QChar.iSup_inf_iInf_maxGenEigenspace`.
* `GarsideBaxter.QChar.finrank_inf_iInf_maxGenEigenspace_of_exact`.
* `GarsideBaxter.QChar.maxGenEigenspace_eq_of_iSup_eq_top`.
-/

open Module Module.End

namespace GarsideBaxter.QChar

variable {K X A B C : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B]
  [Module K B] [AddCommGroup C] [Module K C]

section Stable

variable {f : X → End K A} {U : Submodule K A}

/-- The joint generalised eigenspaces of a commuting family decompose each finite-dimensional
stable subspace. -/
theorem iSup_inf_iInf_maxGenEigenspace [IsAlgClosed K] [FiniteDimensional K U]
    (hf : ∀ x y, Commute (f x) (f y)) (hU : ∀ x, ∀ v ∈ U, f x v ∈ U) :
    ⨆ p : X → K, U ⊓ ⨅ x, (f x).maxGenEigenspace (p x) = U := by
  simp only [U.inf_iInf_maxGenEigenspace_of_forall_mapsTo f hU, ← Submodule.map_iSup,
    iSup_iInf_maxGenEigenspace_eq_top_of_commute
      (fun x y => LinearMap.restrict_commute (hf x y) (hU x) (hU y)),
    Submodule.map_top, Submodule.range_subtype]

/-- Inside a finite-dimensional stable subspace one power works for all the operators. -/
theorem pow_finrank_apply_eq_zero [FiniteDimensional K U] (hU : ∀ x, ∀ v ∈ U, f x v ∈ U)
    {p : X → K} {v : A} (hvU : v ∈ U) (hv : v ∈ ⨅ x, (f x).maxGenEigenspace (p x)) (x : X) :
    ((f x - p x • 1) ^ finrank K U) v = 0 := by
  have h : v ∈ U ⊓ (f x).maxGenEigenspace (p x) := ⟨hvU, (Submodule.mem_iInf _).1 hv x⟩
  rw [Module.End.maxGenEigenspace, U.inf_genEigenspace _ (hU x)] at h
  obtain ⟨w, hw, rfl⟩ := h
  have hw' := genEigenspace_le_genEigenspace_finrank _ _ ⊤ hw
  rw [genEigenspace_restrict, Submodule.mem_comap, mem_genEigenspace_nat] at hw'
  simpa using hw'

/-- A finite-dimensional stable subspace meets only finitely many joint generalised
eigenspaces. -/
theorem finite_setOf_inf_iInf_maxGenEigenspace_ne_bot [FiniteDimensional K U]
    (hf : ∀ x y, Commute (f x) (f y)) (hU : ∀ x, ∀ v ∈ U, f x v ∈ U) :
    {p : X → K | U ⊓ ⨅ x, (f x).maxGenEigenspace (p x) ≠ ⊥}.Finite := by
  refine (finite_setOf_iInf_maxGenEigenspace_ne_bot fun x y =>
    LinearMap.restrict_commute (hf x y) (hU x) (hU y)).subset fun p hp h0 => hp ?_
  rw [U.inf_iInf_maxGenEigenspace_of_forall_mapsTo f hU, h0, Submodule.map_bot]

end Stable

section Exact

variable {fA : X → End K A} {fB : X → End K B} {fC : X → End K C}

/-- The dimensions of the joint generalised eigenspaces of commuting families on
finite-dimensional spaces are additive in exact sequences. -/
theorem finrank_iInf_maxGenEigenspace_of_exact [IsAlgClosed K] [FiniteDimensional K B]
    (hA : ∀ x y, Commute (fA x) (fA y)) (hB : ∀ x y, Commute (fB x) (fB y))
    (hC : ∀ x y, Commute (fC x) (fC y)) (i : A →ₗ[K] B) (π : B →ₗ[K] C)
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π)
    (hiA : ∀ x v, i (fA x v) = fB x (i v)) (hπB : ∀ x v, π (fB x v) = fC x (π v)) (p : X → K) :
    finrank K ↥(⨅ x, (fB x).maxGenEigenspace (p x)) =
      finrank K ↥(⨅ x, (fA x).maxGenEigenspace (p x)) +
        finrank K ↥(⨅ x, (fC x).maxGenEigenspace (p x)) := by
  classical
  have := FiniteDimensional.of_injective i hi
  have : FiniteDimensional K C := Module.Finite.of_surjective π hπ
  set LA := fun r : X → K => ⨅ x, (fA x).maxGenEigenspace (r x) with hLA
  set LB := fun r : X → K => ⨅ x, (fB x).maxGenEigenspace (r x) with hLB
  set LC := fun r : X → K => ⨅ x, (fC x).maxGenEigenspace (r x) with hLC
  -- each space has at most the sum of the two dimensions
  have hle : ∀ r, finrank K (LB r) ≤ finrank K (LA r) + finrank K (LC r) := fun r => by
    have hrk := LinearMap.finrank_range_add_finrank_ker (π ∘ₗ (LB r).subtype)
    have h1 : LinearMap.range (π ∘ₗ (LB r).subtype) ≤ LC r := by
      rintro _ ⟨v, rfl⟩
      exact apply_mem_iInf_maxGenEigenspace (S := ⊤) π (fun _ _ _ => Submodule.mem_top)
        (fun x v _ => hπB x v) ⟨v.2, Submodule.mem_top⟩
    have h2 : (LinearMap.ker (π ∘ₗ (LB r).subtype)).map (LB r).subtype ≤ (LA r).map i := by
      rintro _ ⟨⟨v, hv⟩, hk, rfl⟩
      obtain ⟨a, ha⟩ := (hex v).1 hk
      refine ⟨a, ?_, ha⟩
      rw [SetLike.mem_coe, mem_iInf_maxGenEigenspace_iff]
      intro x
      obtain ⟨k, hk'⟩ := (mem_iInf_maxGenEigenspace_iff _ _ _).1 hv x
      refine ⟨k, hi ?_⟩
      have hpow : ∀ (n : ℕ) (w : A), i (((fA x - r x • 1) ^ n) w) =
          ((fB x - r x • 1) ^ n) (i w) := fun n => by
        induction n with
        | zero => intro w; rfl
        | succ n ih =>
          intro w
          rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
          simp [hiA]
      rw [hpow, ha, hk', map_zero]
    have h3 := Submodule.finrank_mono h1
    have h4 := (Submodule.finrank_mono h2).trans (Submodule.finrank_map_le i (LA r))
    rw [Submodule.finrank_map_subtype_eq] at h4
    omega
  have htot : finrank K B = finrank K A + finrank K C := by
    have h := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.2 hπ, finrank_top, LinearMap.exact_iff.1 hex,
      LinearMap.finrank_range_of_inj hi] at h
    omega
  by_contra hne
  set P := insert p ((finite_setOf_iInf_maxGenEigenspace_ne_bot hA).toFinset ∪
    (finite_setOf_iInf_maxGenEigenspace_ne_bot hB).toFinset ∪
    (finite_setOf_iInf_maxGenEigenspace_ne_bot hC).toFinset) with hP
  have hlt := Finset.sum_lt_sum (s := P) (fun r _ => hle r)
    ⟨p, Finset.mem_insert_self p _, lt_of_le_of_ne (hle p) hne⟩
  rw [Finset.sum_add_distrib,
    sum_finrank_iInf_maxGenEigenspace hA fun r hr => Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).2 hr))),
    sum_finrank_iInf_maxGenEigenspace hB fun r hr => Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hr))),
    sum_finrank_iInf_maxGenEigenspace hC fun r hr => Finset.mem_insert_of_mem
      (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).2 hr)), htot] at hlt
  exact lt_irrefl _ hlt

/-- The dimensions of the intersections of finite-dimensional stable subspaces with the joint
generalised eigenspaces are additive along intertwining maps that are exact on these subspaces. -/
theorem finrank_inf_iInf_maxGenEigenspace_of_exact [IsAlgClosed K]
    (hA : ∀ x y, Commute (fA x) (fA y)) (hB : ∀ x y, Commute (fB x) (fB y))
    (hC : ∀ x y, Commute (fC x) (fC y)) (i : A →ₗ[K] B) (π : B →ₗ[K] C)
    (hi : Function.Injective i) (hex : Function.Exact i π)
    (hiA : ∀ x v, i (fA x v) = fB x (i v)) (hπB : ∀ x v, π (fB x v) = fC x (π v))
    {UA : Submodule K A} {UB : Submodule K B} {UC : Submodule K C} [FiniteDimensional K UB]
    (hUB : ∀ x, ∀ v ∈ UB, fB x v ∈ UB) (hUA : UB.comap i = UA) (hUC : UB.map π = UC)
    (p : X → K) :
    finrank K ↥(UB ⊓ ⨅ x, (fB x).maxGenEigenspace (p x)) =
      finrank K ↥(UA ⊓ ⨅ x, (fA x).maxGenEigenspace (p x)) +
        finrank K ↥(UC ⊓ ⨅ x, (fC x).maxGenEigenspace (p x)) := by
  subst hUA hUC
  have hUA : ∀ x, ∀ v ∈ UB.comap i, fA x v ∈ UB.comap i := fun x v hv => by
    rw [Submodule.mem_comap, hiA]; exact hUB x _ hv
  have hUC : ∀ x, ∀ v ∈ UB.map π, fC x v ∈ UB.map π := by
    rintro x _ ⟨v, hv, rfl⟩
    exact ⟨fB x v, hUB x v hv, hπB x v⟩
  rw [UB.inf_iInf_maxGenEigenspace_of_forall_mapsTo fB hUB,
    (UB.comap i).inf_iInf_maxGenEigenspace_of_forall_mapsTo fA hUA,
    (UB.map π).inf_iInf_maxGenEigenspace_of_forall_mapsTo fC hUC,
    Submodule.finrank_map_subtype_eq, Submodule.finrank_map_subtype_eq,
    Submodule.finrank_map_subtype_eq]
  refine finrank_iInf_maxGenEigenspace_of_exact
    (fun x y => LinearMap.restrict_commute (hA x y) (hUA x) (hUA y))
    (fun x y => LinearMap.restrict_commute (hB x y) (hUB x) (hUB y))
    (fun x y => LinearMap.restrict_commute (hC x y) (hUC x) (hUC y)) (i.restrict fun v hv => hv)
    (π.restrict fun v hv => Submodule.mem_map_of_mem hv) (fun a b h => ?_) ?_ (fun v => ?_)
    (fun x v => Subtype.ext (hiA x v)) (fun x v => Subtype.ext (hπB x v)) p
  · exact Subtype.ext (hi (congrArg Subtype.val h))
  · rintro ⟨_, v, hv, rfl⟩
    exact ⟨⟨v, hv⟩, rfl⟩
  · refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨a, ha⟩ := (hex (v : B)).1 (congrArg Subtype.val h)
      exact ⟨⟨a, by rw [Submodule.mem_comap, ha]; exact v.2⟩, Subtype.ext ha⟩
    · rintro ⟨a, rfl⟩
      exact Subtype.ext ((hex (i a)).2 ⟨(a : A), rfl⟩)

end Exact

/-- When spaces spanning everything lie in the generalised eigenspaces of their labels, each
generalised eigenspace is the sum of those with its label. -/
theorem maxGenEigenspace_eq_of_iSup_eq_top {ι : Type*} (g : End K A) {N : ι → Submodule K A}
    {c : ι → K} (htop : ⨆ i, N i = ⊤) (hN : ∀ i, N i ≤ g.maxGenEigenspace (c i)) (r : K) :
    g.maxGenEigenspace r = ⨆ (i : ι) (_ : c i = r), N i := by
  refine le_antisymm (fun v hv => ?_) (iSup₂_le fun i hi => hi ▸ hN i)
  have hsplit : (⨆ i, N i) ≤ (⨆ (i : ι) (_ : c i = r), N i) ⊔
      ⨆ (s : K) (_ : s ≠ r), g.maxGenEigenspace s := by
    refine iSup_le fun i => ?_
    rcases eq_or_ne (c i) r with h | h
    · exact le_trans (le_iSup₂_of_le i h le_rfl) le_sup_left
    · exact le_trans ((hN i).trans (le_iSup₂_of_le (c i) h le_rfl)) le_sup_right
  have hv' : v ∈ ⨆ i, N i := htop.symm ▸ Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hsplit hv')
  have haM : a ∈ g.maxGenEigenspace r := (iSup₂_le fun i hi => hi ▸ hN i :
    (⨆ (i : ι) (_ : c i = r), N i) ≤ g.maxGenEigenspace r) ha
  rw [Submodule.disjoint_def.1 ((independent_maxGenEigenspace g) r) b
    ((Submodule.add_mem_iff_right _ haM).1 hv) hb, add_zero]
  exact ha

end GarsideBaxter.QChar
