/-
Framings of a linear map have one index.
-/
import Canon.Lemmas.InstantonFloer.TransportUnique
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Framings of a linear map have one index

* `SingularInstanton.Border.IsFraming.index_eq`: all framings of a linear map have one index.
* `SingularInstanton.TransportSign.subsingleton`, `SingularInstanton.TransportSign.eq_sign`: a
  family has one sign for two borders.
* `SingularInstanton.Border.IsFraming.finrank_eq`: the extended equation of a framing, with
  right-hand side in a finite-dimensional space `S` of admitted ones that holds its vectors, counts
  the dimension of the preimage of `S`.
* `SingularInstanton.isUnit_relSign`: the relative sign of two framings of a linear map is `1` or
  `-1`.
* `SingularInstanton.mem_Icc_of_subdivision`: the points of a subdivision of the unit interval lie
  in it.
* `SingularInstanton.TransportSign.isUnit`: along a family of linear maps two framings differ by the
  sign `1` or `-1`.
* `SingularInstanton.TransportSign.eq_zero_left`: a family carries a border that is no framing of
  its first map to any other by `0` alone.
-/

namespace SingularInstanton

universe u v

variable {U : Type u} {T : Type v} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}

/-- The extended equation of a framing, with right-hand side in a finite-dimensional space `S`
of admitted ones that holds its vectors, counts the dimension of the preimage of `S`. -/
theorem Border.IsFraming.finrank_eq {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u)
    {b : Border U T} (hb : b.IsFraming D U0 T0 Q0) (S : Submodule ℝ T) [FiniteDimensional ℝ S]
    (hS : S ≤ T0) (hψ : ∀ j, b.ψ j ∈ S) :
    Module.finrank ℝ (S.comap (IsLinearMap.mk' _ hD)) + b.m = Module.finrank ℝ S + b.n := by
  obtain ⟨-, -, hadd, hsmul, hsol⟩ := hb
  set K := S.comap (IsLinearMap.mk' _ hD) with hK
  have hmem : ∀ x : K × (Fin b.m → ℝ), D ((x.1 : U0) : U) + ∑ j, x.2 j • b.ψ j ∈ S := fun x =>
    S.add_mem x.1.2 (S.sum_mem fun j _ => S.smul_mem _ (hψ j))
  let E : K × (Fin b.m → ℝ) →ₗ[ℝ] S × (Fin b.n → ℝ) :=
    { toFun := fun x => (⟨_, hmem x⟩, b.Q ((x.1 : U0) : U) + b.M.mulVec x.2)
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · have h := hD.map_add (x.1 : U0) (y.1 : U0)
          change D (((x.1 : U0) + (y.1 : U0) : U0) : U) + _ = _
          rw [h]
          change _ = (D ((x.1 : U0) : U) + ∑ j, x.2 j • b.ψ j) +
            (D ((y.1 : U0) : U) + ∑ j, y.2 j • b.ψ j)
          simp only [Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
          abel
        · change b.Q (((x.1 : U0) : U) + ((y.1 : U0) : U)) + b.M.mulVec (x.2 + y.2) = _
          rw [hadd _ (x.1 : U0).2 _ (y.1 : U0).2, Matrix.mulVec_add]
          change _ = (b.Q _ + _) + (b.Q _ + _)
          abel
      map_smul' := fun c x => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · have h := hD.map_smul c (x.1 : U0)
          change D ((c • (x.1 : U0) : U0) : U) + _ = _
          rw [h]
          simp [smul_add, Finset.smul_sum, smul_smul]
        · change b.Q (c • ((x.1 : U0) : U)) + b.M.mulVec (c • x.2) = _
          rw [hsmul c _ (x.1 : U0).2, Matrix.mulVec_smul]
          change _ = c • (b.Q _ + _)
          rw [smul_add] }
  have hbij : Function.Bijective E := by
    constructor
    · intro x y h
      have h1 := congrArg (fun w => ((w.1 : S) : T)) h
      have h2 := congrArg Prod.snd h
      obtain ⟨z, -, hz⟩ := hsol _ (hS (hmem y)) (E y).2
      have hx := hz (((x.1 : U0) : U), x.2) ⟨(x.1 : U0).2, Prod.ext h1 h2⟩
      have hy := hz (((y.1 : U0) : U), y.2) ⟨(y.1 : U0).2, rfl⟩
      have e := Prod.mk.inj (hx.trans hy.symm)
      exact Prod.ext (Subtype.ext (Subtype.ext e.1)) e.2
    · rintro ⟨w, y⟩
      obtain ⟨⟨u, p⟩, ⟨hu, hx⟩, -⟩ := hsol w (hS w.2) y
      have h1 : D u + ∑ j, p j • b.ψ j = w := congrArg Prod.fst hx
      have hk : (⟨u, hu⟩ : U0) ∈ K := by
        show D u ∈ S
        rw [eq_sub_of_add_eq h1]
        exact S.sub_mem w.2 (S.sum_mem fun j _ => S.smul_mem _ (hψ j))
      have h2 : b.Q u + b.M.mulVec p = y := congrArg Prod.snd hx
      exact ⟨(⟨⟨u, hu⟩, hk⟩, p), Prod.ext (Subtype.ext h1) h2⟩
  let e := LinearEquiv.ofBijective E hbij
  have : FiniteDimensional ℝ (K × (Fin b.m → ℝ)) := e.symm.finiteDimensional
  have : FiniteDimensional ℝ K :=
    FiniteDimensional.of_injective (LinearMap.inl ℝ K (Fin b.m → ℝ)) LinearMap.inl_injective
  simpa [Module.finrank_prod] using e.finrank_eq

/-- All framings of a linear map have the same index. -/
theorem Border.IsFraming.index_eq {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u)
    {f g : Border U T} (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) :
    f.n + g.m = g.n + f.m := by
  let S : Submodule ℝ T := Submodule.span ℝ (Set.range f.ψ ∪ Set.range g.ψ)
  have : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_range _).union (Set.finite_range _))
  have hS : S ≤ T0 := Submodule.span_le.2 (Set.union_subset
    (Set.range_subset_iff.2 hf.1) (Set.range_subset_iff.2 hg.1))
  have h1 := hf.finrank_eq hD S hS fun j => Submodule.subset_span (Or.inl ⟨j, rfl⟩)
  have h2 := hg.finrank_eq hD S hS fun j => Submodule.subset_span (Or.inr ⟨j, rfl⟩)
  omega

/-- The relative sign of two framings of a linear map is `1` or `-1`. -/
theorem isUnit_relSign {D : U → T} (hD : IsLinearMap ℝ fun u : U0 => D u) {f g : Border U T}
    (hf : f.IsFraming D U0 T0 Q0) (hg : g.IsFraming D U0 T0 Q0) :
    IsUnit (relSign D (U0 : Set U) T0 Q0 f g) := by
  have h := hf.index_eq hD hg
  have h0 := relSign_ne_zero hD hf hg h
  rw [relSign, if_pos ⟨hf, hg, h⟩] at h0 ⊢
  rcases SignType.trichotomy (SignType.sign (Border.compMatrix D (U0 : Set U)
    (f.padψ (f.m + g.m)) (g.padψ (f.m + g.m)) (f.padQ (f.n + g.m)) (g.padQ (f.n + g.m))
    (f.padM (f.m + g.m) (f.n + g.m)) (g.padM (f.m + g.m) (f.n + g.m))).det) with hs | hs | hs <;>
    simp [hs] at h0 ⊢

/-- The points of a subdivision of the unit interval lie in it. -/
theorem mem_Icc_of_subdivision {N : ℕ} {r : Fin (N + 2) → ℝ} (h0 : r 0 = 0)
    (h1 : r (Fin.last (N + 1)) = 1) (hm : StrictMono r) (i : Fin (N + 2)) :
    r i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨h0 ▸ hm.monotone (Fin.zero_le i), h1 ▸ hm.monotone (Fin.le_last i)⟩

variable {D : ℝ → U → T} {f0 f1 f2 : Border U T} {s s' : ℤ}

/-- Along a family of linear maps two framings differ by the sign `1` or `-1`. -/
theorem TransportSign.isUnit (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
    (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s) (hf0 : f0.IsFraming (D 0) U0 T0 Q0)
    (hf1 : f1.IsFraming (D 1) U0 T0 Q0) : IsUnit s := by
  obtain ⟨-, N, r, g, h0, h1, hm, hfr, -, rfl⟩ := h
  have hr := mem_Icc_of_subdivision h0 h1 hm
  refine ((isUnit_relSign (hD 0 ⟨le_rfl, zero_le_one⟩) hf0 (hfr 0 0 ⟨?_, ?_⟩)).mul
    (IsUnit.prod_iff.2 fun i _ => isUnit_relSign (hD _ (hr _))
      (hfr _ _ ⟨hm.monotone (by simp [Fin.le_def]), le_of_eq rfl⟩)
      (hfr _ _ ⟨le_rfl, hm.monotone (by simp [Fin.le_def])⟩))).mul
    (isUnit_relSign (hD 1 ⟨zero_le_one, le_rfl⟩) (hfr _ 1 ⟨?_, ?_⟩) hf1)
  · simp [h0]
  · exact (hr _).1
  · exact (hr _).2
  · rw [Fin.succ_last, h1]

/-- A family carries a border that is no framing of its first map to any other by `0` alone. -/
theorem TransportSign.eq_zero_left (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s)
    (hf0 : ¬ f0.IsFraming (D 0) U0 T0 Q0) : s = 0 := by
  obtain ⟨-, N, r, g, -, -, -, -, -, rfl⟩ := h
  have : relSign (D 0) (U0 : Set U) T0 Q0 f0 (g 0) = 0 := by
    rw [relSign, if_neg fun hc => hf0 hc.1]
  simp [this]

/-- A family carries every border to one that is no framing of its last map by `0` alone. -/
theorem TransportSign.eq_zero_right (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s)
    (hf1 : ¬ f1.IsFraming (D 1) U0 T0 Q0) : s = 0 := by
  obtain ⟨-, N, r, g, -, -, -, -, -, rfl⟩ := h
  have : relSign (D 1) (U0 : Set U) T0 Q0 (g (Fin.last N)) f1 = 0 := by
    rw [relSign, if_neg fun hc => hf1 hc.2.1]
  simp [this]

/-- Every subdivision and every choice of intermediate borders gives the same sign: along a
family of linear maps the relation holds for at most one integer. -/
theorem TransportSign.subsingleton
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsLinearMap ℝ fun u : U0 => D t u)
    (h : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s)
    (h' : TransportSign D (U0 : Set U) T0 Q0 f0 f1 s') : s = s' := by
  by_cases hf0 : f0.IsFraming (D 0) U0 T0 Q0
  · by_cases hf1 : f1.IsFraming (D 1) U0 T0 Q0
    · exact h.unique hD h' (h.isUnit hD hf0 hf1).ne_zero (h'.isUnit hD hf0 hf1).ne_zero
    · rw [h.eq_zero_right hf1, h'.eq_zero_right hf1]
  · rw [h.eq_zero_left hf0, h'.eq_zero_left hf0]

/-- A linear operator on a submodule is linear there. -/
theorem IsLinearOn.isLinearMap {D : U → T} {R : Set T} (h : IsLinearOn D (U0 : Set U) R) :
    IsLinearMap ℝ fun u : U0 => D u := by
  obtain ⟨⟨E, hE, hD⟩, -⟩ := h
  obtain rfl := SetLike.coe_injective hE
  exact hD

/-- Along a path of operators two borders differ by at most one sign: it depends on no subdivision
and on no intermediate border. -/
theorem TransportSign.eq_sign {U0 : Set U} {T0 : Set T}
    (h : TransportSign D U0 T0 Q0 f0 f1 s) (h' : TransportSign D U0 T0 Q0 f0 f1 s') : s = s' := by
  obtain ⟨⟨E, rfl, -⟩, F, rfl⟩ := h.1 0 ⟨le_rfl, zero_le_one⟩
  exact h.subsingleton (fun t ht => (h.1 t ht).isLinearMap) h'

end SingularInstanton
