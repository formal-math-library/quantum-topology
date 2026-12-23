/-
Moves carried by injective local diffeomorphisms and put together.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.FurtherProofs.SurgeryHQFT.Exact.SmallMoves

/-!
# Transport of moves

A move in an open set on which a map is an injective local diffeomorphism is carried by the map to
a move in the image.  Finitely many moves, each at rest on the sets of the others, act on their
own sets as one move.

## Main results

* `FieldTheoryResults.SurgeryHQFT.Exact.IsMoveIn.exists_transport`: the carried move.
* `FieldTheoryResults.SurgeryHQFT.Exact.exists_isMoveIn_together`: several moves as one.
-/

open Set Function Filter IsotopyExtension
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.SurgeryHQFT.Exact

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- An injective smooth map between spaces of the same finite dimension with injective
differentials has an open image and a smooth inverse. -/
theorem exists_inverse_of_injective_fderiv [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) {D : E → F} {U : Set E} (hU : IsOpen U)
    (hD : ContDiffOn ℝ ∞ D U) (hi : InjOn D U) (hd : ∀ x ∈ U, Injective (fderiv ℝ D x)) :
    IsOpen (D '' U) ∧ ∃ g : F → E, ContDiffOn ℝ ∞ g (D '' U) ∧ ∀ x ∈ U, g (D x) = x := by
  obtain ⟨L⟩ : Nonempty (F ≃L[ℝ] E) := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq hEF.symm
  set V := L ⁻¹' U with hV
  have hVo : IsOpen V := hU.preimage L.continuous
  have hf : ContDiffOn ℝ ∞ (D ∘ L) V := hD.comp L.contDiff.contDiffOn fun _ hx => hx
  have hfi : InjOn (D ∘ L) V := fun x hx y hy e => L.injective (hi hx hy e)
  have hfd : ∀ x ∈ V, Bijective (fderiv ℝ (D ∘ L) x) := fun x hx => by
    have hinj : Injective (fderiv ℝ (D ∘ L) x) := by
      rw [fderiv_comp x ((hD.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
        L.differentiableAt, L.fderiv]
      exact (hd _ hx).comp L.injective
    exact ⟨hinj, LinearMap.injective_iff_surjective
      (f := (fderiv ℝ (D ∘ L) x : F →ₗ[ℝ] F)).1 hinj⟩
  obtain ⟨ho, hg⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hVo hf hfi hfd
  have himg : (D ∘ L) '' V = D '' U := by
    rw [image_comp, hV, image_preimage_eq _ L.surjective]
  rw [himg] at ho hg
  refine ⟨ho, fun y => L (invFunOn (D ∘ L) V y), L.contDiff.comp_contDiffOn hg, fun x hx => ?_⟩
  have h : D x ∈ (D ∘ L) '' V := himg ▸ mem_image_of_mem D hx
  exact hi (show L (invFunOn (D ∘ L) V (D x)) ∈ U from invFunOn_mem h) hx (invFunOn_eq h)

/-- **Transport.**  An injective local diffeomorphism carries a move to one in the image. -/
theorem IsMoveIn.exists_transport [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) {O U : Set E} {Φ : ℝ → E → E}
    (h : IsMoveIn O Φ) (hOU : O ⊆ U) {D : E → F} (hU : IsOpen U) (hD : ContDiffOn ℝ ∞ D U)
    (hi : InjOn D U) (hd : ∀ x ∈ U, Injective (fderiv ℝ D x)) :
    ∃ H : ℝ → F → F, IsMoveIn (D '' O) H ∧ ∀ u, ∀ x ∈ U, H u (D x) = D (Φ u x) := by
  classical
  obtain ⟨ho, g, hg, hgD⟩ := exists_inverse_of_injective_fderiv hEF hU hD hi hd
  have hDg : ∀ y ∈ D '' U, g y ∈ U ∧ D (g y) = y := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hgD x hx]
    exact ⟨hx, rfl⟩
  obtain ⟨hiso, K, hK, hKO, hKx⟩ := h
  have hKU : K ⊆ U := hKO.trans hOU
  have hKc : IsClosed (D '' K) := (hK.image_of_continuousOn (hD.continuousOn.mono hKU)).isClosed
  let conj : (E → E) → F → F := fun T y => if y ∈ D '' U then D (T (g y)) else y
  have hin : ∀ T x, x ∈ U → conj T (D x) = D (T x) := fun T x hx => by
    simp only [conj, if_pos (mem_image_of_mem D hx), hgD x hx]
  have hout : ∀ T : E → E, (∀ x ∉ K, T x = x) → ∀ y ∉ D '' K, conj T y = y := fun T hT y hy => by
    by_cases hyU : y ∈ D '' U
    · obtain ⟨x, hx, rfl⟩ := hyU
      rw [hin T x hx, hT x fun hxK => hy (mem_image_of_mem D hxK)]
    · exact if_neg hyU
  have hmaps : ∀ (T T' : E → E), (∀ x ∉ K, T x = x) → (∀ x, T' (T x) = x) → ∀ x ∈ U, T x ∈ U :=
    fun T T' hT hl x hx => by
      by_contra hne
      have : T x ∉ K := fun hK' => hne (hKU hK')
      exact hne (by rwa [(LeftInverse.injective hl) (hT _ this)])
  have hsm : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (T : A → E → E),
      ContDiff ℝ ∞ (fun p : A × E => T p.1 p.2) → (∀ a, ∀ x ∉ K, T a x = x) →
      (∀ a, ∀ x ∈ U, T a x ∈ U) → ContDiff ℝ ∞ fun p : A × F => conj (T p.1) p.2 := by
    intro A _ _ T hT hTK hTU
    refine contDiff_iff_contDiffAt.2 fun p => ?_
    by_cases hp : p.2 ∈ D '' U
    · have hgp : ContDiffAt ℝ ∞ (fun q : A × F => g q.2) p :=
        (hg.contDiffAt (ho.mem_nhds hp)).comp p contDiffAt_snd
      have hT' : ContDiffAt ℝ ∞ (fun q : A × F => T q.1 (g q.2)) p :=
        hT.contDiffAt.comp p (contDiffAt_fst.prodMk hgp)
      refine ((hD.contDiffAt (hU.mem_nhds (hTU p.1 _ (hDg _ hp).1))).comp p hT').congr_of_eventuallyEq
        (eventually_of_mem ((ho.preimage continuous_snd).mem_nhds hp) fun q hq => ?_)
      simp only [conj, if_pos (show q.2 ∈ D '' U from hq), Function.comp]
    · exact contDiffAt_snd.congr_of_eventuallyEq (eventually_of_mem
        ((hKc.isOpen_compl.preimage continuous_snd).mem_nhds fun h => hp (image_mono hKU h))
        fun q hq => hout _ (hTK q.1) _ hq)
  have hcancel : ∀ T T' : E → E, (∀ x ∉ K, T x = x) → (∀ x, T' (T x) = x) → ∀ y,
      conj T' (conj T y) = y := fun T T' hT hl y => by
    by_cases hy : y ∈ D '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [hin T x hx, hin T' _ (hmaps T T' hT hl x hx), hl]
    · simp only [conj, if_neg hy]
  have hMU : ∀ u, ∀ x ∈ U, Φ u x ∈ U := fun u => by
    obtain ⟨T', -, hl, -⟩ := (hiso.2.2 u).1
    exact hmaps _ _ (hKx u) hl
  refine ⟨fun u => conj (Φ u), ⟨⟨hsm Φ hiso.1 hKx hMU, fun y => ?_, fun u => ⟨?_,
    fun y hy => by simp at hy, fun y hy => hy.elim, fun y _ => notMem_empty _⟩⟩,
    D '' K, hK.image_of_continuousOn (hD.continuousOn.mono hKU), image_mono hKO,
    fun u => hout _ (hKx u)⟩, fun u x hx => hin _ x hx⟩
  · by_cases hy : y ∈ D '' U
    · simp only [conj, if_pos hy, hiso.2.1, (hDg y hy).2]
    · exact if_neg hy
  · obtain ⟨T', hT's, hl, hr⟩ := (hiso.2.2 u).1
    have hT'K : ∀ x ∉ K, T' x = x := fun x hx => by
      conv_lhs => rw [← hKx u x hx]
      exact hl x
    have hT'U := hmaps T' (Φ u) hT'K hr
    exact ⟨conj T', (hsm (A := ℝ) (fun _ => T') (hT's.comp contDiff_snd) (fun _ => hT'K)
      fun _ => hT'U).comp (contDiff_prodMk_right 0), hcancel _ _ (hKx u) hl,
      hcancel _ _ hT'K hr⟩

/-- **Moves together.**  Moves that rest on the start and end sets of the others act on their own
sets as one move, which rests where all of them do. -/
theorem exists_isMoveIn_together {ι : Type*} [Fintype ι] {O : Set E} {Φ : ι → ℝ → E → E}
    (hΦ : ∀ i, IsMoveIn O (Φ i)) {X : ι → Set E}
    (hX : ∀ i j, i ≠ j → ∀ x ∈ X i, Φ j 1 x = x ∧ Φ j 1 (Φ i 1 x) = Φ i 1 x) :
    ∃ H, IsMoveIn O H ∧ (∀ i, ∀ x ∈ X i, H 1 x = Φ i 1 x) ∧
      ∀ u x, (∀ i, Φ i u x = x) → H u x = x := by
  classical
  suffices key : ∀ s : Finset ι, ∃ H, IsMoveIn O H ∧
      (∀ i, ∀ x ∈ X i, H 1 x = if i ∈ s then Φ i 1 x else x) ∧
      ∀ u x, (∀ i, Φ i u x = x) → H u x = x by
    obtain ⟨H, h, h1, h2⟩ := key Finset.univ
    exact ⟨H, h, fun i x hx => by simpa using h1 i x hx, h2⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨_, IsMoveIn.refl O, fun i x _ => by simp, fun _ _ _ => rfl⟩
  | insert j s hj ih =>
    obtain ⟨H, hH, h1, h2⟩ := ih
    refine ⟨_, hH.comp (hΦ j), fun i x hx => ?_, fun u x hx => ?_⟩
    · simp only [h1 i x hx]
      by_cases hij : i = j
      · subst hij
        simp [hj]
      · obtain ⟨e1, e2⟩ := hX i j hij x hx
        by_cases his : i ∈ s
        · simp [his, e2]
        · simp [his, hij, e1]
    · simp only [h2 u x hx, hx j]

end FieldTheoryResults.SurgeryHQFT.Exact

end
