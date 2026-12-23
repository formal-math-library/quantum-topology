/-
The normal form of a diffeomorphism of a compact surface: permuted curves and irreducible returns.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.NormalFormMotion
import Canon.Lemmas.FurtherTheorems.FibredClass.Proofs.NormalFormSystem

/-!
# Cutting a surface along a largest permuted system of curves

Let `h` be a diffeomorphism of a compact oriented surface of negative Euler characteristic, which
may have a boundary.  Among the systems of curves whose free homotopy classes are permuted by `h`
take one with as many curves as possible.  An isotopy makes the permutation exact, and then the
first return to each piece between the curves is irreducible: a family of disjoint curves of the
piece, essential there, whose classes are permuted by the first return would give a larger system.

## Main definitions and results

* `FurtherTheorems.FibredClass.IsReduced`: the normal form.
* `FurtherTheorems.FibredClass.exists_isReduced`: every diffeomorphism is isotopic to one in normal
  form.
-/

open scoped Manifold ContDiff unitInterval
open Set Function Topology Surface BordismPresentation.Markings

noncomputable section

namespace FurtherTheorems.FibredClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The homeomorphism `p` permutes the smooth curves `γ i`, which form a system, and its first
return to each piece `R` between the curves is irreducible: no family of disjoint curves of `R`,
essential there and not isotopic to each other, is permuted by it up to isotopy. -/
structure IsReduced {m : ℕ} (γ : Fin m → ℝ → S) (p : S → S) : Prop where
  /-- The curves are smooth and disjoint. -/
  isCurveSystem : IsCurveSystem γ
  /-- The curves are essential and not parallel. -/
  isPantsSystem : IsPantsSystem (range fun i => range (γ i))
  /-- The curves are permuted. -/
  exists_perm : ∃ r : Equiv.Perm (Fin m), ∀ i, p '' range (γ i) = range (γ (r i))
  /-- The first returns are irreducible. -/
  irreducible : ∀ R, IsCutComponent (𝓡∂ 2) (range fun i => range (γ i)) R → ∀ k, 0 < k →
    p^[k] '' R = R → (∀ j, 0 < j → j < k → p^[j] '' R ≠ R) →
      ∀ 𝒟 : Set (Set R), IsEssentialMulticurve 𝒟 → ∃ D ∈ 𝒟, ∀ E ∈ 𝒟,
        ¬ IsotopicB (Subtype.val ⁻¹' (p^[k] '' (Subtype.val '' D)) : Set R) E

/-- The classes of the curves of the system `𝒞` are permuted by `h`. -/
def IsPermuted (h : S → S) (𝒞 : Set (Set S)) : Prop :=
  IsPantsSystem 𝒞 ∧ ∃ t : Set S → Set S, MapsTo t 𝒞 𝒞 ∧ InjOn t 𝒞 ∧
    ∀ C ∈ 𝒞, CurveHomotopic (h '' C) (t C)

variable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] {g n : ℕ}

/-- There is a permuted system with as many curves as possible. -/
theorem exists_isPermuted_max (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g n 0)
    (hgn : 2 < 2 * g + n) (h : S → S) :
    ∃ 𝒞, IsPermuted h 𝒞 ∧ ∀ 𝒟, IsPermuted h 𝒟 → 𝒟.ncard ≤ 𝒞.ncard := by
  let A : Set ℕ := {k | ∃ 𝒞, IsPermuted h 𝒞 ∧ 𝒞.ncard = k}
  have hA : BddAbove A := ⟨3 * g + n, by
    rintro _ ⟨𝒞, h𝒞, rfl⟩
    exact h𝒞.1.ncard_le o hS hgn⟩
  have h0 : A.Nonempty := ⟨0, ∅, ⟨⟨finite_empty, by simp, by simp⟩, id, by simp, by simp, by simp⟩,
    by simp⟩
  obtain ⟨𝒞, h𝒞, hk⟩ := Nat.sSup_mem h0 hA
  exact ⟨𝒞, h𝒞, fun 𝒟 h𝒟 => hk ▸ le_csSup hA ⟨𝒟, h𝒟, rfl⟩⟩

/-- There is a permuted system of smooth curves with as many curves as possible. -/
theorem exists_isPermuted_smooth (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g n 0)
    (hgn : 2 < 2 * g + n) (h : S ≃ₜ S) :
    ∃ (m : ℕ) (γ : Fin m → ℝ → S), IsCurveSystem γ ∧ IsPermuted h (range fun i => range (γ i)) ∧
      ∀ 𝒟, IsPermuted h 𝒟 → 𝒟.ncard ≤ (range fun i => range (γ i)).ncard := by
  obtain ⟨𝒞, h𝒞, hmax⟩ := exists_isPermuted_max o hS hgn h
  have := h𝒞.1.finite.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin 𝒞
  have hin := fun i => h𝒞.1.isInnerCurve _ (e.symm i).2
  obtain ⟨f, γ, hγ, hf⟩ := exists_homeomorph_curveSystem o (c := fun i => (e.symm i : Set S))
    (fun i => (hin i).isSimpleClosedCurve)
    (fun i j hij => (h𝒞.1.compat (e.symm i).2 (e.symm j).2
      (Subtype.coe_injective.ne (e.symm.injective.ne hij))).1) fun i => (hin i).1
  have hr : (range fun i => range (γ i)) = image f '' 𝒞 := by
    rw [← Subtype.range_coe (s := 𝒞), ← range_comp, ← e.symm.surjective.range_comp]
    exact congrArg range (funext fun i => (hf i).1.symm)
  have hD : ∀ D ∈ 𝒞, CurveHomotopic D (f '' D) := fun D hD => by
    obtain ⟨i, hi⟩ := e.symm.surjective ⟨D, hD⟩
    have h1 := hf i
    rw [hi] at h1
    exact h1.1 ▸ h1.2
  have hinv : ∀ D : Set S, f.symm '' (f '' D) = D := fun D => by
    rw [← image_comp, f.symm_comp_self, image_id]
  obtain ⟨hsys, t, ht, hti, hh⟩ := h𝒞
  refine ⟨m, γ, hγ, hr ▸ ⟨hsys.image_homeomorph f, fun C => f '' t (f.symm '' C), ?_, ?_, ?_⟩,
    fun 𝒟 h𝒟 => (hmax 𝒟 h𝒟).trans_eq ?_⟩
  · rintro _ ⟨D, hD, rfl⟩
    exact ⟨_, ht hD, by dsimp only; rw [hinv]⟩
  · rintro _ ⟨D, hD, rfl⟩ _ ⟨D', hD', rfl⟩ hDD'
    simp only [hinv] at hDD'
    rw [hti hD hD' (image_injective.2 f.injective hDD')]
  · rintro _ ⟨D, hDm, rfl⟩
    dsimp only
    rw [hinv]
    exact ((hD D hDm).symm.image h.isEmbedding).trans ((hh D hDm).trans (hD _ (ht hDm)))
  · rw [hr, ncard_image_of_injective _ (image_injective.2 f.injective)]

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Parallel curves of a set are isotopic in it. -/
theorem isotopicB_of_isParallelIn [T2Space S] {R c d : Set S} (h : IsParallelIn R c d) :
    IsotopicB (Subtype.val ⁻¹' c : Set R) (Subtype.val ⁻¹' d) := by
  obtain ⟨φ, hφ⟩ := h
  have hmem : ∀ q, φ q ∈ R := fun q => hφ.range_subset (mem_range_self q)
  have h1 := Checks.isotopicB_range (K := Circle) (X := R)
    (H := fun q => ⟨φ (q.2, q.1), hmem _⟩)
    ((hφ.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _) fun t z w hzw =>
      congrArg Prod.fst (hφ.isOpenEmbedding.injective (congrArg Subtype.val hzw))
  have hr : ∀ t : I, (range fun z : Circle => (⟨φ (z, t), hmem _⟩ : R)) =
      Subtype.val ⁻¹' (φ '' (univ ×ˢ {(t : ℝ)})) := fun t => by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(z, t), ⟨mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨⟨z, u⟩, ⟨-, hu⟩, hy⟩
      obtain rfl : u = t := hu
      exact ⟨z, Subtype.ext hy⟩
  rw [hr, hr, Icc.coe_zero, Icc.coe_one, hφ.image_zero, hφ.image_one] at h1
  exact h1

/-- **Irreducible returns.**  If a homeomorphism isotopic to `h` permutes the curves of a largest
permuted system, then its first returns to the pieces are irreducible. -/
theorem exists_not_isotopicB (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g n 0)
    (hgn : 2 < 2 * g + n) {h p : S ≃ₜ S} {𝒞 : Set (Set S)} (h𝒞 : IsPantsSystem 𝒞)
    (hmax : ∀ 𝒟, IsPermuted h 𝒟 → 𝒟.ncard ≤ 𝒞.ncard)
    (hhp : ∀ C, IsSimpleClosedCurve C → CurveHomotopic (h '' C) (p '' C))
    (hp : image p '' 𝒞 = 𝒞) {R : Set S} (hR : IsCutComponent (𝓡∂ 2) 𝒞 R) {k : ℕ} (hk : 0 < k)
    (hkR : p^[k] '' R = R) (hmin : ∀ j, 0 < j → j < k → p^[j] '' R ≠ R) {𝒟 : Set (Set R)}
    (h𝒟 : IsEssentialMulticurve 𝒟) :
    ∃ D ∈ 𝒟, ∀ E ∈ 𝒟, ¬ IsotopicB (Subtype.val ⁻¹' (p^[k] '' (Subtype.val '' D)) : Set R) E := by
  classical
  by_contra! hred
  choose! e he hiso using hred
  -- the pieces of the cycle
  have hcut : ∀ i, IsCutComponent (𝓡∂ 2) 𝒞 (p^[i] '' R) := fun i => by
    induction i with
    | zero => simpa using hR
    | succ i ih =>
      rw [iterate_succ', image_comp]
      exact isCutComponent_image_homeomorph p hp ih
  have hper : ∀ i < k, ∀ j < k, p^[i] '' R = p^[j] '' R → i = j := by
    have key : ∀ i j, i < j → j < k → p^[i] '' R ≠ p^[j] '' R := fun i j hij hj h => by
      refine hmin (j - i) (by omega) (by omega) (image_injective.2 (p.injective.iterate i) ?_)
      rw [← image_comp, ← iterate_add, Nat.add_sub_cancel' hij.le, h]
    intro i hi j hj h
    rcases lt_trichotomy i j with hij | hij | hij
    exacts [(key i j hij hj h).elim, hij, (key j i hij hi h.symm).elim]
  have hdis : ∀ i < k, ∀ j < k, i ≠ j → Disjoint (p^[i] '' R) (p^[j] '' R) := fun i hi j hj hij =>
    (eq_or_disjoint (hcut j) (hcut i)).resolve_left fun h => hij (hper i hi j hj h)
  have hoff : ∀ i, ∀ C ∈ 𝒞, Disjoint C (p^[i] '' R) := fun i C hC =>
    disjoint_left.2 fun x hx hxR => (mem_region.1 (subset_region (hcut i) hxR)).2 C hC hx
  have hloc : ∀ i (D : Set R), p^[i] '' (Subtype.val '' D) ⊆ p^[i] '' R := fun i D =>
    image_mono (Subtype.coe_image_subset R D)
  have hne : ∀ i, ∀ D ∈ 𝒟, (p^[i] '' (Subtype.val '' D)).Nonempty := fun i D hD =>
    ((h𝒟.2.2.1 D hD).1.isConnected.nonempty.image _).image _
  -- the larger system
  set 𝒟' : Set (Set S) := image Subtype.val '' 𝒟 with h𝒟'
  have hsys := h𝒞.union_iterate o hS hgn p hp hR hper (𝒟 := 𝒟') (h𝒟.2.1.image _)
    (by
      rintro _ ⟨D, hD, rfl⟩
      exact isInnerCurve_image_val (h𝒟.2.2.1 D hD))
    (by
      rintro _ ⟨D, hD, rfl⟩ _ ⟨D', hD', rfl⟩ hne
      obtain ⟨h1, h2⟩ := h𝒟.2.2.2 hD hD' fun h => hne (h ▸ rfl)
      refine ⟨(disjoint_image_iff Subtype.val_injective).2 h1, fun h => h2 ?_⟩
      simpa only [preimage_image_eq _ Subtype.val_injective] using isotopicB_of_isParallelIn h)
  set 𝒞' := 𝒞 ∪ ⋃ i < k, image p^[i] '' 𝒟' with h𝒞'
  have hmem : ∀ i < k, ∀ D ∈ 𝒟, p^[i] '' (Subtype.val '' D) ∈ 𝒞' := fun i hi D hD =>
    .inr (mem_biUnion (s := {i | i < k}) hi (mem_image_of_mem _ (mem_image_of_mem _ hD)))
  have hsimple : ∀ C ∈ 𝒞', IsSimpleClosedCurve C := fun C hC =>
    (hsys.isInnerCurve C hC).isSimpleClosedCurve
  -- the first return
  obtain ⟨P, hP⟩ : ∃ P : S ≃ₜ S, ⇑P = p^[k] := by
    have key : ∀ i, ∃ P : S ≃ₜ S, ⇑P = p^[i] := fun i => by
      induction i with
      | zero => exact ⟨.refl S, rfl⟩
      | succ i ih =>
        obtain ⟨P, hP⟩ := ih
        exact ⟨P.trans p, by rw [iterate_succ', ← hP]; rfl⟩
    exact key k
  let ψ : R ≃ₜ R := restrictHomeo P (hP ▸ hkR)
  have hψ : ∀ D : Set R, Subtype.val '' (ψ '' D) = p^[k] '' (Subtype.val '' D) := fun D =>
    (image_restrictHomeo P (hP ▸ hkR) D).trans (by rw [hP])
  have hiso' : ∀ D ∈ 𝒟, IsotopicB (ψ '' D) (e D) := fun D hD => by
    have := hiso D hD
    rwa [← hψ, preimage_image_eq _ Subtype.val_injective] at this
  have heinj : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, e D = e D' → D = D' := fun D hD D' hD' h => by
    by_contra hne
    have h1 := ((hiso' D hD).trans (h ▸ (hiso' D' hD').symm)).image ψ.symm
    simp only [← image_comp, ψ.symm_comp_self, image_id] at h1
    exact (h𝒟.2.2.2 hD hD' hne).2 h1
  -- its permutation
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  let L : 𝒟 → Set S := fun D => p^[l] '' (Subtype.val '' D.1)
  have hL : Injective L := fun D D' h => Subtype.ext (image_injective.2 Subtype.val_injective
    (image_injective.2 (p.injective.iterate l) h))
  let t : Set S → Set S := extend L (fun D => Subtype.val '' e D.1) (image p)
  have hR0 : p^[0] '' R = R := by simp
  have hcl : ∀ C ∈ 𝒞', (∃ D ∈ 𝒟, C = p^[l] '' (Subtype.val '' D) ∧ t C = Subtype.val '' e D) ∨
      (t C = p '' C ∧ p '' C ∈ 𝒞' ∧ Disjoint (p '' C) R) := by
    have hout : ∀ C, Disjoint C (p^[l] '' R) → t C = p '' C := fun C hC =>
      extend_apply' _ _ _ fun ⟨D, hD⟩ => by
        obtain ⟨x, hx⟩ := hne l D.1 D.2
        exact disjoint_left.1 hC (hD ▸ hx) (hloc l D.1 hx)
    rintro C (hC | hC)
    · have hpC : p '' C ∈ 𝒞 := hp ▸ mem_image_of_mem _ hC
      exact .inr ⟨hout C (hoff l C hC), .inl hpC, hR0 ▸ hoff 0 _ hpC⟩
    · obtain ⟨i, hi, hC⟩ := mem_iUnion₂.1 hC
      obtain ⟨_, ⟨D, hD, rfl⟩, rfl⟩ := hC
      have hil : i < l + 1 := hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hil with hi' | rfl
      · have e1 : p '' (p^[i] '' (Subtype.val '' D)) = p^[i + 1] '' (Subtype.val '' D) := by
          rw [iterate_succ', image_comp]
        refine .inr ⟨hout _ ((hdis i hil l (by omega) hi'.ne).mono_left (hloc i D)),
          e1 ▸ hmem (i + 1) (by omega) D hD, e1 ▸ ?_⟩
        exact ((hdis (i + 1) (by omega) 0 (by omega) (by omega)).mono_left (hloc _ D)).mono_right
          hR0.symm.subset
      · exact .inl ⟨D, hD, rfl, hL.extend_apply (fun D => Subtype.val '' e D.1) _ ⟨D, hD⟩⟩
  have heR : ∀ D ∈ 𝒟, Subtype.val '' e D ∈ 𝒞' := fun D hD => by
    simpa using hmem 0 (by omega) (e D) (he D hD)
  have hlt : 𝒞.ncard < 𝒞'.ncard := by
    refine ncard_lt_ncard ⟨subset_union_left, fun hsub => ?_⟩ hsys.finite
    obtain ⟨D, hD⟩ := h𝒟.1
    obtain ⟨x, hx⟩ := hne 0 D hD
    exact disjoint_left.1 (hoff 0 _ (hsub (hmem 0 (by omega) D hD))) hx (hloc 0 D hx)
  refine hlt.not_ge (hmax 𝒞' ⟨hsys, t, fun C hC => ?_, fun C hC C' hC' h => ?_, fun C hC => ?_⟩)
  · rcases hcl C hC with ⟨D, hD, -, h⟩ | ⟨h, h', -⟩
    · exact h ▸ heR D hD
    · exact h ▸ h'
  · have hmix : ∀ D ∈ 𝒟, ∀ C, Disjoint (p '' C) R → Subtype.val '' e D ≠ p '' C :=
      fun D hD C hC h => by
        obtain ⟨x, hx⟩ := (h𝒟.2.2.1 _ (he D hD)).1.isConnected.nonempty
        exact disjoint_left.1 hC (h.subset (mem_image_of_mem _ hx)) x.2
    rcases hcl C hC with ⟨D, hD, rfl, h1⟩ | ⟨h1, -, h1'⟩ <;>
      rcases hcl C' hC' with ⟨D', hD', rfl, h2⟩ | ⟨h2, -, h2'⟩ <;> rw [h1, h2] at h
    · rw [heinj D hD D' hD' (image_injective.2 Subtype.val_injective h)]
    · exact (hmix D hD C' h2' h).elim
    · exact (hmix D' hD' C h1' h.symm).elim
    · exact image_injective.2 p.injective h
  · refine (hhp C (hsimple C hC)).trans ?_
    rcases hcl C hC with ⟨D, hD, rfl, h⟩ | ⟨h, h', -⟩
    · have h1 := (CurveHomotopic.of_isotopicB ((h𝒟.2.2.1 D hD).image ψ).1 (hiso' D hD)).image
        (f := Subtype.val) IsEmbedding.subtypeVal
      rwa [hψ, iterate_succ', image_comp, ← h] at h1
    · rw [h]
      exact .refl (hsimple _ h')

/-- **The normal form.**  Every diffeomorphism of a compact oriented surface of negative Euler
characteristic is isotopic to a diffeomorphism which permutes the curves of a system and whose first
returns to the pieces between them are irreducible. -/
theorem exists_isReduced (o : Manifold.Orientation (𝓡∂ 2) S) (hS : IsOfType S g n 0)
    (hgn : 2 < 2 * g + n) (h : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) :
    ∃ (p : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S) (G : I → S ≃ₜ S) (m : ℕ) (γ : Fin m → ℝ → S),
      Continuous (fun q : I × S => G q.1 q.2) ∧ G 0 = Homeomorph.refl S ∧
        (∀ x, p x = G 1 (h x)) ∧ IsReduced γ p := by
  obtain ⟨m, γ, hγ, ⟨hsys, t, ht, hti, hh⟩, hmax⟩ :=
    exists_isPermuted_smooth o hS hgn h.toHomeomorph
  have hmem : ∀ i, range (γ i) ∈ range fun i => range (γ i) := fun i => ⟨i, rfl⟩
  choose s hs using fun i => ht (hmem i)
  have hinj : Injective s := fun i j hij => by
    have h1 : range (γ i) = range (γ j) :=
      hti (hmem i) (hmem j) ((hs i).symm.trans ((congrArg (fun i => range (γ i)) hij).trans (hs j)))
    exact (hγ.eq_imp i j 0 _ (h1.subset (mem_range_self 0)).choose_spec.symm).1
  obtain ⟨p, G, hG, hG0, hp, r, hr⟩ := exists_diffeomorph_permuting o hγ
    (fun i => hsys.not_isContractibleCurve (hmem i)) h hinj fun i =>
      (show range (γ (s i)) = _ from hs i) ▸ hh _ (hmem i)
  refine ⟨p, G, m, γ, hG, hG0, hp, hγ, hsys, ⟨r, hr⟩, fun R hR k hk hkR hmin 𝒟 h𝒟 =>
    exists_not_isotopicB o hS hgn (h := h.toHomeomorph) (p := p.toHomeomorph) hsys hmax
      (fun C hC => ?_) ?_ hR hk hkR hmin h𝒟⟩
  · have h1 := CurveHomotopic.of_isotopy hG hG0 (hC.image h.toHomeomorph.isEmbedding)
    rwa [← image_comp, show ⇑(G 1) ∘ ⇑h.toHomeomorph = p.toHomeomorph from
      funext fun x => (hp x).symm] at h1
  · rw [← range_comp]
    exact (congrArg range (funext hr)).trans (r.surjective.range_comp fun i => range (γ i))

end FurtherTheorems.FibredClass
