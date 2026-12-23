/-
A linear operator has a framing of a given level exactly when it has the index of that level.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingFromIndex
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Framings and the index of Fredholm operators

Let `D` be linear on the subspace `E` and let the admitted forms separate the points of `E`.  The
operator `D`, from the part of `E` that it carries into the subspace `F`, to `F`, has a framing with
`d` more equations than unknowns exactly when its kernel and cokernel are finite dimensional and the
difference of their dimensions is `d`.

* `SingularInstanton.Border.exists_isFraming_iff_index`: framings and the index.
* `SingularInstanton.Border.exists_isFraming_iff_kernel`: the same with the kernel and a complement
  of the image.
-/

open Module FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace SingularInstanton.Border

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {D : U → T}
  {E : Submodule ℝ U} {F : Submodule ℝ T} {Q0 : Set (U → ℝ)} {d : ℤ}

/-- A subspace of finite dimension whose points are separated by linear forms has coordinates among
these forms. -/
theorem exists_coordinates (N : Submodule ℝ U) [FiniteDimensional ℝ N]
    (hQ : ∀ q ∈ Q0, IsLinearMap ℝ fun u : N => q u)
    (hsep : ∀ u ∈ N, (∀ q ∈ Q0, q u = 0) → u = 0) :
    ∃ q : Fin (finrank ℝ N) → U → ℝ, (∀ i, q i ∈ Q0) ∧ ∀ u ∈ N, (∀ i, q i u = 0) → u = 0 := by
  let s : Set (Dual ℝ N) := {f | ∃ q ∈ Q0, ∀ u : N, f u = q u}
  have hs : ⊤ ≤ Submodule.span ℝ s := by
    rw [top_le_iff, ← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ s)]
    have h : (Submodule.span ℝ s).dualCoannihilator = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun u hu => Subtype.ext (hsep u u.2 fun q hq => ?_)
      exact (Submodule.mem_dualCoannihilator _).1 hu ((hQ q hq).mk' _)
        (Submodule.subset_span ⟨q, hq, fun _ => rfl⟩)
    rw [h, Submodule.dualAnnihilator_bot]
  let b := Basis.ofSpan hs
  choose q hq hqb using fun i => Basis.ofSpan_subset hs ⟨i, rfl⟩
  let e := (finBasisOfFinrankEq ℝ (Dual ℝ N) Subspace.dual_finrank_eq).indexEquiv b
  refine ⟨fun i => q (e i), fun i => hq _, fun u hu h => ?_⟩
  have h0 : Dual.eval ℝ N ⟨u, hu⟩ = 0 := b.ext fun i =>
    (hqb i ⟨u, hu⟩).trans (by simpa using h (e.symm i))
  exact congrArg Subtype.val ((eval_apply_eq_zero_iff ℝ _).1 h0)

/-- The operator as a linear map to `F` from the part of `E` that it carries into `F`. -/
theorem exists_linearMap (hD : IsLinearMap ℝ fun u : E => D u) (F : Submodule ℝ T) :
    ∃ (K : Submodule ℝ U) (L : K →ₗ[ℝ] F), (∀ u, u ∈ K ↔ u ∈ E ∧ D u ∈ F) ∧
      ∀ u, (L u : T) = D u := by
  let K : Submodule ℝ U := (F.comap (hD.mk' fun u : E => D u)).map E.subtype
  have hK : ∀ u, u ∈ K ↔ u ∈ E ∧ D u ∈ F := fun u =>
    ⟨fun ⟨v, hv, e⟩ => e ▸ ⟨v.2, hv⟩, fun h => ⟨⟨u, h.1⟩, h.2, rfl⟩⟩
  have hDK : IsLinearMap ℝ fun u : K => D u :=
    ⟨fun u v => hD.1 ⟨u, ((hK _).1 u.2).1⟩ ⟨v, ((hK _).1 v.2).1⟩,
      fun c u => hD.2 c ⟨u, ((hK _).1 u.2).1⟩⟩
  exact ⟨K, restrictMap hDK fun u hu => ((hK u).1 hu).2, hK, fun _ => rfl⟩

/-- **A framing is the same as an index.**  Let `D` be linear on `E` and let the forms of `Q0` be
linear on `E` and separate its points.  There is a framing of `D` with `d` more equations than
unknowns exactly when `D`, as a linear map to `F` from the part `K` of `E` that it carries into `F`,
has a kernel and a cokernel of finite dimension and the index `d`. -/
theorem exists_isFraming_iff_index (hD : IsLinearMap ℝ fun u : E => D u)
    (hQ : ∀ q ∈ Q0, IsLinearMap ℝ fun u : E => q u)
    (hsep : ∀ u ∈ E, (∀ q ∈ Q0, q u = 0) → u = 0) :
    (∃ b : Border U T, (b.n : ℤ) - b.m = d ∧ b.IsFraming D E F Q0) ↔
      ∃ (K : Submodule ℝ U) (L : K →ₗ[ℝ] F), (K : Set U) = (E : Set U) ∩ D ⁻¹' F ∧
        (∀ u, (L u : T) = D u) ∧
        FiniteDimensional ℝ L.ker ∧ FiniteDimensional ℝ (F ⧸ L.range) ∧ L.index = d := by
  constructor
  · rintro ⟨b, rfl, hψ, hb, hadd, hsmul, hsol⟩
    obtain ⟨K, L, hK', hL⟩ := exists_linearMap hD F
    have hK {u} : u ∈ K ↔ u ∈ E ∧ D u ∈ F := hK' u
    have hDK : IsLinearMap ℝ fun u : K => D u :=
      ⟨fun u v => hD.1 ⟨u, (hK.1 u.2).1⟩ ⟨v, (hK.1 v.2).1⟩,
        fun c u => hD.2 c ⟨u, (hK.1 u.2).1⟩⟩
    obtain rfl : restrictMap hDK (fun u hu => (hK.1 hu).2) = L :=
      LinearMap.ext fun u => Subtype.ext (hL u).symm
    refine ⟨K, _, Set.ext hK', hL,
      index_eq_of_isFraming hDK _ (Q0 := Q0) (b := b) ⟨hψ, hb,
        fun u hu v hv => hadd u (hK.1 hu).1 v (hK.1 hv).1, fun c u hu => hsmul c u (hK.1 hu).1,
        fun f hf y => ?_⟩⟩
    obtain ⟨x, ⟨hx, hxf⟩, hu⟩ := hsol f hf y
    refine ⟨x, ⟨hK.2 ⟨hx, ?_⟩, hxf⟩, fun w hw => hu w ⟨(hK.1 hw.1).1, hw.2⟩⟩
    rw [show D x.1 = f - ∑ j, x.2 j • b.ψ j from eq_sub_of_add_eq (congrArg Prod.fst hxf)]
    exact F.sub_mem hf (F.sum_mem fun j _ => F.smul_mem _ (hψ j))
  · rintro ⟨K, L, hK, hL, h1, h2, rfl⟩
    replace hK : ∀ {u}, u ∈ K ↔ u ∈ E ∧ D u ∈ F := fun {u} => Set.ext_iff.1 hK u
    have hDK : IsLinearMap ℝ fun u : K => D u :=
      ⟨fun u v => hD.1 ⟨u, (hK.1 u.2).1⟩ ⟨v, (hK.1 v.2).1⟩,
        fun c u => hD.2 c ⟨u, (hK.1 u.2).1⟩⟩
    have hmaps : ∀ u ∈ K, D u ∈ F := fun u hu => (hK.1 hu).2
    obtain rfl : restrictMap hDK hmaps = L := LinearMap.ext fun u => Subtype.ext (hL u).symm
    -- coordinates on the kernel, and vectors for a basis of the cokernel
    let N : Submodule ℝ U := (restrictMap hDK hmaps).ker.map K.subtype
    have hNE : N ≤ E := Submodule.map_le_iff_le_comap.2 fun u _ => (hK.1 u.2).1
    obtain ⟨q, hq, hq0⟩ := exists_coordinates N (Q0 := Q0)
      (fun q hq => ⟨fun u v => (hQ q hq).1 ⟨u, hNE u.2⟩ ⟨v, hNE v.2⟩,
        fun c u => (hQ q hq).2 c ⟨u, hNE u.2⟩⟩) fun u hu => hsep u (hNE hu)
    let β := finBasis ℝ (F ⧸ (restrictMap hDK hmaps).range)
    choose ψ hψ using fun j => (restrictMap hDK hmaps).range.mkQ_surjective (β j)
    let b : Border U T := ⟨_, _, fun j => ψ j, fun u i => q i u, 0⟩
    have hadd : ∀ u ∈ E, ∀ v ∈ E, b.Q (u + v) = b.Q u + b.Q v := fun u hu v hv =>
      funext fun i => (hQ _ (hq i)).1 ⟨u, hu⟩ ⟨v, hv⟩
    have hsmul : ∀ c : ℝ, ∀ u ∈ E, b.Q (c • u) = c • b.Q u := fun c u hu =>
      funext fun i => (hQ _ (hq i)).2 c ⟨u, hu⟩
    have hidx : (restrictMap hDK hmaps).index = (b.n : ℤ) - b.m := by
      rw [LinearMap.index_eq_finrank_sub]
      change _ = ((finrank ℝ N : ℕ) : ℤ) - _
      rw [(Submodule.equivMapOfInjective _ K.injective_subtype _).finrank_eq]
    have hbK : b.IsFraming D K F Q0 := isFraming_of_injective hDK hmaps (fun j => (ψ j).2) hq
      (fun u hu v hv => hadd u (hK.1 hu).1 v (hK.1 hv).1)
      (fun c u hu => hsmul c u (hK.1 hu).1) hidx fun u hu p h => by
        have h3 : restrictMap hDK hmaps ⟨u, hu⟩ + ∑ j, p j • ψ j = 0 :=
          Subtype.ext (by simpa [b, Border.ψ, Border.extend] using congrArg Prod.fst h)
        have h0 : (restrictMap hDK hmaps).range.mkQ (restrictMap hDK hmaps ⟨u, hu⟩) = 0 :=
          (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ _)
        have h4 : ∑ j, p j • β j = 0 := by
          have := congrArg (restrictMap hDK hmaps).range.mkQ h3
          rw [map_add, map_sum, map_zero, h0, zero_add] at this
          exact (Finset.sum_congr rfl fun j _ => by rw [map_smul, hψ]).trans this
        have h5 : p = 0 := funext (Fintype.linearIndependent_iff.1 β.linearIndependent p h4)
        subst h5
        refine ⟨hq0 u ⟨⟨u, hu⟩, by simpa using h3, rfl⟩ fun i => ?_, rfl⟩
        simpa [b, Border.Q, Border.M, Border.extend] using congrFun (congrArg Prod.snd h) i
    refine ⟨b, hidx.symm, hbK.1, hbK.2.1, hadd, hsmul, fun f hf y => ?_⟩
    obtain ⟨x, ⟨hx, hxf⟩, hu⟩ := hbK.2.2.2.2 f hf y
    refine ⟨x, ⟨(hK.1 hx).1, hxf⟩, fun w hw => hu w ⟨hK.2 ⟨hw.1, ?_⟩, hw.2⟩⟩
    rw [show D w.1 = f - ∑ j, w.2 j • b.ψ j from eq_sub_of_add_eq (congrArg Prod.fst hw.2)]
    exact F.sub_mem hf (F.sum_mem fun j _ => F.smul_mem _ (hbK.1 j))

/-- **A framing by kernel and cokernel.**  There is a framing of `D` with `d` more equations than
unknowns exactly when the kernel `N` of `D` on `E` and a complement `C` of the image of `D` in `F`
have finite dimensions whose difference is `d`. -/
theorem exists_isFraming_iff_kernel (hD : IsLinearMap ℝ fun u : E => D u)
    (hQ : ∀ q ∈ Q0, IsLinearMap ℝ fun u : E => q u)
    (hsep : ∀ u ∈ E, (∀ q ∈ Q0, q u = 0) → u = 0) :
    (∃ b : Border U T, (b.n : ℤ) - b.m = d ∧ b.IsFraming D E F Q0) ↔
      ∃ (N : Submodule ℝ U) (C : Submodule ℝ T), (∀ u, u ∈ N ↔ u ∈ E ∧ D u = 0) ∧ C ≤ F ∧
        (∀ v ∈ F, ∃! w, w ∈ C ∧ ∃ u ∈ E, D u + w = v) ∧ FiniteDimensional ℝ N ∧
        FiniteDimensional ℝ C ∧ (finrank ℝ N : ℤ) - finrank ℝ C = d := by
  refine (exists_isFraming_iff_index hD hQ hsep).trans ⟨?_, ?_⟩
  · rintro ⟨K, L, hK, hL, h1, h2, rfl⟩
    replace hK : ∀ {u}, u ∈ K ↔ u ∈ E ∧ D u ∈ F := fun {u} => Set.ext_iff.1 hK u
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl L.range
    have e := Submodule.quotientEquivOfIsCompl _ C hC
    have := e.finiteDimensional
    have eN := Submodule.equivMapOfInjective _ K.injective_subtype L.ker
    have eC := Submodule.equivMapOfInjective _ F.injective_subtype C
    refine ⟨L.ker.map K.subtype, C.map F.subtype, fun u => ⟨?_, fun h => ?_⟩,
      Submodule.map_subtype_le _ _, fun v hv => ?_, eN.finiteDimensional, eC.finiteDimensional, ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(hK.1 u.2).1, (hL u).symm.trans (congrArg Subtype.val hu)⟩
    · have hu : u ∈ K := hK.2 ⟨h.1, h.2 ▸ F.zero_mem⟩
      exact ⟨⟨u, hu⟩, Subtype.ext ((hL _).trans h.2), rfl⟩
    · obtain ⟨_, ⟨u, rfl⟩, w, hw, hv'⟩ := Submodule.mem_sup.1
        (hC.sup_eq_top ▸ Submodule.mem_top (x := (⟨v, hv⟩ : F)))
      refine ⟨w, ⟨⟨w, hw, rfl⟩, u, (hK.1 u.2).1, by rw [← hL]; exact congrArg Subtype.val hv'⟩, ?_⟩
      rintro _ ⟨⟨w', hw', rfl⟩, u', hu', h'⟩
      have hu'' : u' ∈ K := hK.2 ⟨hu', by
        rw [eq_sub_of_add_eq h']; exact F.sub_mem hv w'.2⟩
      have h3 : L ⟨u', hu''⟩ + w' = L u + w := Subtype.ext (by
        rw [hv']; exact (congrArg (· + (w' : T)) (hL _)).trans h')
      have h4 : w' - w ∈ L.range ⊓ C := ⟨⟨u - ⟨u', hu''⟩, by
        rw [map_sub, sub_eq_sub_iff_add_eq_add, ← h3, add_comm]⟩, C.sub_mem hw' hw⟩
      rw [hC.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at h4
      exact congrArg Subtype.val h4
    · rw [LinearMap.index_eq_finrank_sub, ← eN.finrank_eq, ← eC.finrank_eq, e.finrank_eq]
  · rintro ⟨N, C, hN, hCF, hC, h1, h2, rfl⟩
    obtain ⟨K, L, hK, hL⟩ := exists_linearMap hD F
    have eN := Submodule.equivMapOfInjective _ K.injective_subtype L.ker
    have hN' : L.ker.map K.subtype = N := by
      ext u
      refine ⟨?_, fun h => ?_⟩
      · rintro ⟨u, hu, rfl⟩
        exact (hN _).2 ⟨((hK u).1 u.2).1, (hL u).symm.trans (congrArg Subtype.val hu)⟩
      · obtain ⟨h3, h4⟩ := (hN u).1 h
        exact ⟨⟨u, (hK u).2 ⟨h3, h4 ▸ F.zero_mem⟩⟩, Subtype.ext ((hL _).trans h4), rfl⟩
    let C' : Submodule ℝ F := C.comap F.subtype
    have eC : C' ≃ₗ[ℝ] C := Submodule.comapSubtypeEquivOfLe hCF
    have hcompl : IsCompl L.range C' := by
      refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
      · rintro _ ⟨u, rfl⟩ hu
        exact Subtype.ext ((hC _ (L u).2).unique ⟨hu, 0, E.zero_mem, by
          rw [show D 0 = 0 from hD.mk'.map_zero, zero_add]⟩
          ⟨C.zero_mem, u, ((hK u).1 u.2).1, (add_zero _).trans (hL u).symm⟩)
      · obtain ⟨w, ⟨hw, u, hu, hv⟩, -⟩ := hC v v.2
        have hu' : u ∈ K := (hK u).2 ⟨hu, by
          rw [eq_sub_of_add_eq hv]; exact F.sub_mem v.2 (hCF hw)⟩
        exact Submodule.mem_sup.2 ⟨_, ⟨⟨u, hu'⟩, rfl⟩, ⟨w, hCF hw⟩, hw,
          Subtype.ext ((congrArg (· + w) (hL _)).trans hv)⟩
    have e := Submodule.quotientEquivOfIsCompl _ C' hcompl
    subst hN'
    refine ⟨K, L, Set.ext hK, hL, eN.symm.finiteDimensional,
      (eC.symm.trans e.symm).finiteDimensional, ?_⟩
    rw [LinearMap.index_eq_finrank_sub, eN.finrank_eq, e.finrank_eq, eC.finrank_eq]

end SingularInstanton.Border
