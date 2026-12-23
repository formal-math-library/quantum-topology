/-
Parts of halves of twisted spaces.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumHalf

/-!
# Parts of halves

If the slices of a half of a twisted space fall into parts, and the components of the half with
them, then the half is a disjoint union of halves.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.exists_part`: an open and closed part of a half.
* `FurtherProofs.PropertyP.TwistedHalf.exists_isSum_of_isOpen`: the union of the parts.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Function TopologicalSpace
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} (L : TwistedHalf f A c)

/-- **An open and closed part of a half** is a half if it contains slices. -/
theorem exists_part {K : Type} [TopologicalSpace K] [ChartedSpace H' K] [MulAction (Fin 2 → ℤˣ) K]
    [Nonempty K] {e : Fin 3 → (y : K) → TangentSpace J y} {φ : K → N}
    (hφ : IsFrameEmbedding J J (Fin 2 → ℤˣ) e f φ) {B : K → Matrix (Fin 4) (Fin 4) ℝ} {b : K → ℍ[ℝ]}
    (hB : ∀ y, A (φ y) = B y) (hb : ∀ y, c (φ y) = b y) {U : Set L.toPiece} (hU : IsClopen U)
    (hUG : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U) (hφU : ∀ y, L.neck (1, y) ∈ U ↔ y ∈ range φ) :
    ∃ (M : TwistedHalf e B b) (j : M.toPiece → L.toPiece), Piece.IsEmbedding j ∧ range j = U ∧
      (∀ x, L.time (j x) = M.time x) ∧ (∀ x, L.neckTime (j x) = M.neckTime x) ∧
      (∀ x, L.complexField (j x) = M.complexField x) ∧
      ∀ t y, 0 < t → L.neck (t, φ y) = j (M.neck (t, y)) := by
  classical
  let X := L.toPiece
  let V : Opens X := ⟨U, hU.isOpen⟩
  let Y := X.restrict V hUG
  let j : Y → X := Subtype.val (p := (· ∈ V))
  have hj : Piece.IsEmbedding j := Piece.isEmbedding_val V hUG
  -- the slices
  have hneck : ∀ t y, 0 < t → (L.neck (t, y) ∈ U ↔ y ∈ range φ) := fun t y ht => by
    have h1 : IsPreconnected (L.neck '' (Ioi 0 ×ˢ {y})) :=
      ((isPreconnected_Ioi.prod isPreconnected_singleton).image _
        (L.isProductEnd.contMDiffOn.continuousOn.mono (by
          rw [L.isProductEnd.source_eq]
          exact prod_mono_right (subset_univ _))))
    have h2 : ∀ s, 0 < s → L.neck (s, y) ∈ L.neck '' (Ioi 0 ×ˢ {y}) := fun s hs =>
      mem_image_of_mem _ ⟨hs, rfl⟩
    rw [← hφU y]
    exact ⟨fun h => h1.subset_isClopen hU ⟨_, h2 t ht, h⟩ (h2 1 one_pos),
      fun h => h1.subset_isClopen hU ⟨_, h2 1 one_pos, h⟩ (h2 t ht)⟩
  obtain ⟨y₀⟩ := ‹Nonempty K›
  have : Nonempty Y := ⟨⟨L.neck (1, φ y₀), (hφU _).2 ⟨y₀, rfl⟩⟩⟩
  obtain ⟨a, ha, ha1, ha2, ha3⟩ := hj.exists_identification
  have haU : a.target = U := ha2.trans Subtype.range_coe
  have haj : ∀ x, a.symm (j x) = x := fun x => by
    have h1 := a.left_inv (x := x) (ha1.superset trivial)
    rwa [ha] at h1
  have hja : ∀ x ∈ U, j (a.symm x) = x := fun x hx => by
    have h1 := a.right_inv (x := x) (haU.superset hx)
    rwa [ha] at h1
  -- the neck
  let Φ : ℝ × K → Y := fun p => a.symm (L.neck (p.1, φ p.2))
  have hjΦ : ∀ t y, 0 < t → j (Φ (t, y)) = L.neck (t, φ y) := fun t y ht =>
    hja _ ((hneck t _ ht).2 ⟨y, rfl⟩)
  have hid : ∀ t y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) ∞
      (Prod.map id φ) (t, y) := fun t y => IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph t) (hφ.isLocalDiffeomorph y)
  have hsource : ∀ t y, 0 < t → (t, y) ∈ L.neck.source := fun t y ht =>
    L.isProductEnd.isProductPart.mem_source (p := (t, y)) ht
  have hΦl : ∀ p : ℝ × K, 0 < p.1 → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod J) (𝓡 4) ∞ Φ p := by
    rintro ⟨t, y⟩ ht
    have h1 := isLocalDiffeomorphAt_of_symm_contMDiffOn _ L.isProductEnd.contMDiffOn
      L.isProductEnd.contMDiffOn_symm (hsource t (φ y) ht)
    have h2 := isLocalDiffeomorphAt_of_symm_contMDiffOn _ ha3.symm.contMDiffOn
      ha3.symm.contMDiffOn_symm (x := L.neck (t, φ y))
      (haU.superset ((hneck t _ ht).2 ⟨y, rfl⟩))
    exact ((hid t y).comp _ _ h1).comp _ _ h2
  have hinj : InjOn Φ {p | 0 < p.1} := by
    rintro ⟨t, y⟩ ht ⟨t', y'⟩ ht' h1
    have h2 := congrArg j h1
    rw [hjΦ t y ht, hjΦ t' y' ht'] at h2
    have h3 := L.neck.injOn (hsource _ _ ht) (hsource _ _ ht') h2
    rw [Prod.mk.injEq] at h3 ⊢
    exact ⟨h3.1, hφ.injective h3.2⟩
  obtain ⟨k, hk1, hk2, hk3, hk4, hk5⟩ := exists_openPartialHomeomorph_of_injOn
    (I := 𝓘(ℝ, ℝ).prod J) (J := 𝓡 4) (n := ∞) (isOpen_lt continuous_const continuous_fst) hinj hΦl
  have hkj : ∀ t y, 0 < t → j (k (t, y)) = L.neck (t, φ y) := fun t y ht => by rw [hk3, hjΦ t y ht]
  have hkp : IsProductEnd (Fin 2 → ℤˣ) e Y.frame (fun x => L.neckTime (j x)) B k := by
    refine ⟨hk1.trans ?_, hk2.trans ?_, hk4, hk5, fun i l y => ?_,
      fun y => hB y ▸ L.isProductEnd.turn_mem _, fun ⟨t, y⟩ i ht => ?_, fun ⟨t, y⟩ ht => ?_,
        fun g t y ht => hj.injective ?_⟩
    · ext p
      simp
    · ext x
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨⟨t, y⟩, ht, rfl⟩
        show 0 < L.neckTime (j (Φ (t, y)))
        rw [hjΦ t y ht, L.isProductEnd.height (t, φ y) ht]
        exact ht
      · obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq (j x) hx
        obtain ⟨z, rfl⟩ := (hneck _ y hx).1 (hy.symm ▸ x.2)
        exact ⟨(L.neckTime (j x), z), hx, hj.injective ((hjΦ _ z hx).trans hy)⟩
    · exact (L.isProductEnd.contMDiff_turn i l).comp (fun y =>
        (hφ.isLocalDiffeomorph y).contMDiffAt) |>.congr
          (fun y => congrFun (congrFun (hB y).symm i) l) y
    · have hL := L.isProductEnd.isProductPart.contMDiffAt (p := (t, φ y)) ht
      have h1 := mfderiv_comp_apply (t, y) (I := 𝓘(ℝ, ℝ).prod J) (I' := 𝓘(ℝ, ℝ).prod J) (I'' := 𝓡 4)
        (g := L.neck) (f := Prod.map id φ) (hL.mdifferentiableAt (by simp))
        ((hid t y).contMDiffAt.mdifferentiableAt (by simp)) (cylinderFrame e i (t, y))
      have h2 : mfderiv (𝓘(ℝ, ℝ).prod J) (𝓘(ℝ, ℝ).prod J) (Prod.map id φ) (t, y)
          (cylinderFrame e i (t, y)) = cylinderFrame f i (t, φ y) := by
        rw [mfderiv_prodMap mdifferentiableAt_id
          ((hφ.isLocalDiffeomorph y).contMDiffAt.mdifferentiableAt (by simp)), mfderiv_id]
        refine Fin.cases ?_ (fun i => ?_) i
        · exact Prod.ext rfl (map_zero (mfderiv J J φ y))
        · exact Prod.ext rfl (hφ.mfderiv_eq i y)
      have hs : L.neck (t, φ y) ∈ a.symm.source := haU.superset ((hneck t _ ht).2 ⟨y, rfl⟩)
      rw [hk3]
      refine (mfderiv_comp_apply (t, y) (I := 𝓘(ℝ, ℝ).prod J) (I' := 𝓡 4) (I'' := 𝓡 4)
        (g := a.symm) (f := L.neck ∘ Prod.map id φ) (ha3.symm.mdifferentiableAt hs)
        (((hid t y).comp _ _ (isLocalDiffeomorphAt_of_symm_contMDiffOn _
          L.isProductEnd.contMDiffOn L.isProductEnd.contMDiffOn_symm
            (hsource t (φ y) ht))).contMDiffAt.mdifferentiableAt (by simp)) _).trans ?_
      rw [h1, h2]
      refine (congrArg _ (L.isProductEnd.mfderiv_eq (t, φ y) i ht)).trans ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_smul, hB]
      exact congrArg _ (ha3.symm.mfderiv_eq _ hs l)
    · exact (congrArg L.neckTime (hkj t y ht)).trans (L.isProductEnd.height (t, φ y) ht)
    · rw [hkj t _ ht, hj.map_smul, hkj t y ht, hφ.map_smul, L.isProductEnd.smul g t _ ht]
  -- the torus ends
  have hends : ∀ m t x, 0 < t → ((L.ends m).toFun (t, x) ∈ U ↔ (L.ends m).toFun (1, 0) ∈ U) :=
    fun m t x ht => by
      have h1 : IsPreconnected ((L.ends m).toFun '' (Ioi 0 ×ˢ univ)) :=
        (isPreconnected_Ioi.prod isPreconnected_univ).image _
          ((L.ends m).contMDiffOn_toFun.continuousOn.mono fun p hp => hp.1)
      have h2 : ∀ s z, 0 < s → (L.ends m).toFun (s, z) ∈ (L.ends m).toFun '' (Ioi 0 ×ˢ univ) :=
        fun s z hs => mem_image_of_mem _ ⟨hs, trivial⟩
      exact ⟨fun h => h1.subset_isClopen hU ⟨_, h2 t x ht, h⟩ (h2 1 0 one_pos),
        fun h => h1.subset_isClopen hU ⟨_, h2 1 0 one_pos, h⟩ (h2 t x ht)⟩
  let E := Fintype.equivFin {m : Fin L.card // (L.ends m).toFun (1, 0) ∈ U}
  have hm : ∀ m : {m : Fin L.card // (L.ends m).toFun (1, 0) ∈ U}, ∀ t x, 0 < t →
      (L.ends m).toFun (t, x) ∈ U := fun m t x ht => (hends m t x ht).2 m.2
  let Ψ (m : {m : Fin L.card // (L.ends m).toFun (1, 0) ∈ U}) : TorusEnd Y.frame (Fin 2 → ℤˣ) :=
    (L.ends m).map ha3.symm (fun g x hx => hj.injective (by
      rw [hja _ (hUG g x (haU.subset hx)), hj.map_smul, hja x (haU.subset hx)]))
      fun t x ht => haU.superset (hm m t x ht)
  have hΨ : ∀ m t x, 0 < t → j ((Ψ m).toFun (t, x)) = (L.ends m).toFun (t, x) := fun m t x ht =>
    hja _ (hm m t x ht)
  let M : TwistedHalf e B b :=
    { toPiece := Y
      time := fun x => L.time (j x)
      card := _
      ends := fun m => Ψ (E.symm m)
      neckTime := fun x => L.neckTime (j x)
      neck := k
      complexField := fun x => L.complexField (j x)
      isProductEnd := hkp
      isNeckTimeFunction := ⟨L.isNeckTimeFunction.contMDiff.comp hj.contMDiff, fun g x => by
          rw [hj.map_smul, L.isNeckTimeFunction.smul], fun i x => by
          rw [← hj.frameDeriv_comp L.isNeckTimeFunction.contMDiff]
          exact L.isNeckTimeFunction.abs_frameDeriv_le i (j x)⟩
      contMDiff_time := L.contMDiff_time.comp hj.contMDiff
      time_smul := fun g x => by rw [hj.map_smul, L.time_smul]
      time_toFun := fun m t x ht => by rw [hΨ _ t x ht, L.time_toFun _ _ _ ht]
      exists_toFun_eq := fun x hx => by
        obtain ⟨m, y, hy⟩ := L.exists_toFun_eq (j x) hx
        have h1 : (L.ends m).toFun (1, 0) ∈ U := (hends m _ y hx).1 (hy.symm ▸ x.2)
        refine ⟨E ⟨m, h1⟩, y, hj.injective ?_⟩
        rw [E.symm_apply_apply, hΨ _ _ _ hx, hy]
      eq_of_toFun_eq := fun m n t x y ht h1 => by
        have h2 := congrArg j h1
        rw [hΨ _ _ _ ht, hΨ _ _ _ ht] at h2
        exact E.symm.injective (Subtype.ext (L.eq_of_toFun_eq _ _ t x y ht h2))
      time_eq_of_neckTime := fun x hx => L.time_eq_of_neckTime _ hx
      neckTime_eq_of_time := fun x hx => L.neckTime_eq_of_time _ hx
      isCompact_le := fun r => hU.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage
        (L.isCompact_le r)
      contMDiff_complexField := L.contMDiff_complexField.comp hj.contMDiff
      complexField_mul_self := fun x => L.complexField_mul_self _
      complexField_smul := fun g x => by rw [hj.map_smul, L.complexField_smul]
      complexField_neck := fun t y ht => by rw [hkj t y ht, L.complexField_neck t _ ht, hb]
      exists_bound := L.exists_bound.imp fun C hC i x => by
        rw [← hj.frameDeriv_comp L.contMDiff_complexField]
        exact hC i (j x)
      exists_leftCommutator_eq_zero := L.exists_leftCommutator_eq_zero.imp fun r hr x hx => by
        have h1 := leftCommutator_comp (he := X.isLocalFrameOn) (he' := Y.isLocalFrameOn) ha3
          L.contMDiff_complexField (s' := fun x => L.complexField (j x)) (fun x _ => by rw [ha])
          (x := x) (ha1.superset trivial)
        rw [← h1, ha]
        exact hr (j x) hx }
  exact ⟨M, j, hj, Subtype.range_coe, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun t y ht =>
    (hkj t y ht).symm⟩

/-- **A half is the disjoint union of its parts** if every part contains slices. -/
theorem exists_isSum_of_isOpen {α : Type*} {K : α → Type} [∀ a, TopologicalSpace (K a)]
    [∀ a, ChartedSpace H' (K a)] [∀ a, MulAction (Fin 2 → ℤˣ) (K a)] [∀ a, Nonempty (K a)]
    {e : ∀ a, Fin 3 → (y : K a) → TangentSpace J y} {φ : ∀ a, K a → N}
    (hφ : ∀ a, IsFrameEmbedding J J (Fin 2 → ℤˣ) (e a) f (φ a))
    (hφs : ∀ y, ∃ a z, φ a z = y) {B : ∀ a, K a → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ a, K a → ℍ[ℝ]}
    (hB : ∀ a y, A (φ a y) = B a y) (hb : ∀ a y, c (φ a y) = b a y) {U : α → Set L.toPiece}
    (hU : ∀ a, IsOpen (U a)) (hUG : ∀ a (g : Fin 2 → ℤˣ), ∀ x ∈ U a, g • x ∈ U a)
    (hUe : ∀ x, ∃! a, x ∈ U a) (hφU : ∀ a y, L.neck (1, φ a y) ∈ U a) :
    ∃ (M : ∀ a, TwistedHalf (e a) (B a) (b a)) (j : ∀ a, (M a).toPiece → L.toPiece),
      L.IsSum M φ j ∧ ∀ a, range (j a) = U a := by
  have hUc : ∀ a, IsClopen (U a) := fun a => by
    refine ⟨⟨?_⟩, hU a⟩
    have h1 : (U a)ᶜ = ⋃ (a') (_ : a' ≠ a), U a' := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, exists_prop]
      obtain ⟨a', h1, h2⟩ := hUe x
      exact ⟨fun h => ⟨a', fun h3 => h (h3 ▸ h1), h1⟩, fun ⟨a₁, h3, h4⟩ h5 =>
        h3 ((h2 _ h4).trans (h2 _ h5).symm)⟩
    rw [h1]
    exact isOpen_iUnion fun a' => isOpen_iUnion fun _ => hU a'
  choose M j hj hjU h1 h2 h3 h4 using fun a => L.exists_part (hφ a) (hB a) (hb a) (hUc a) (hUG a)
    fun y => ⟨fun h => by
      obtain ⟨a', z, rfl⟩ := hφs y
      obtain rfl := (hUe _).unique h (hφU a' z)
      exact ⟨z, rfl⟩, by
      rintro ⟨z, rfl⟩
      exact hφU a z⟩
  refine ⟨M, j, ⟨hφ, hj, ⟨?_, fun x => ?_⟩, h1, h2, h3, h4⟩, hjU⟩
  · rintro ⟨a, x⟩ ⟨a', x'⟩ h
    have h5 : ∀ a x, j a x ∈ U a := fun a x => hjU a ▸ mem_range_self x
    obtain rfl := (hUe _).unique (h5 a x) ((congrArg (· ∈ U a') h).mpr (h5 a' x'))
    exact congrArg _ ((hj a).injective h)
  · obtain ⟨a, ha, -⟩ := hUe x
    obtain ⟨z, hz⟩ := (hjU a).superset ha
    exact ⟨⟨a, z⟩, hz⟩

end FurtherProofs.PropertyP.TwistedHalf
