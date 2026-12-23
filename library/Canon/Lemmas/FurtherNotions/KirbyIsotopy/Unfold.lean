/-
Ambient isotopies with support in the image of an open set of a vector space, read in this space.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.SupportedFamily

/-!
# Isotopies read in a vector space

Let `p : V → M` be a map of a vector space to a manifold which embeds an open subset `U` as an open
subset of `M`.  An isotopy of `M` with compact support in `p '' U` is an isotopy of `V` with compact
support in `U`.

## Main results

* `FurtherNotions.KirbyIsotopy.exists_isSupportedFamily_unfold`.
-/

open scoped Manifold ContDiff Topology

open Set Function Manifold

noncomputable section

namespace FurtherNotions.KirbyIsotopy

section Defs

variable {M V : Type*} [Nonempty V] {p : V → M} {U : Set V} {f : M → M} {v : V}

open Classical in
variable (p U) in
/-- The map of `V` which in the set `U` reads as the map `f` of `M`, and is the identity
elsewhere. -/
def unfoldOn (f : M → M) (v : V) : V :=
  if v ∈ U then invFunOn p U (f (p v)) else v

/-- Outside `U` the map of the vector space is the identity. -/
theorem unfoldOn_of_notMem (f : M → M) (hv : v ∉ U) : unfoldOn p U f v = v :=
  if_neg hv

/-- If `f` preserves the image of `U`, the map of the vector space preserves `U`. -/
theorem unfoldOn_mem (hf : MapsTo f (p '' U) (p '' U)) (hv : v ∈ U) : unfoldOn p U f v ∈ U := by
  rw [unfoldOn, if_pos hv]
  exact invFunOn_mem (hf (mem_image_of_mem p hv))

/-- In `U` the map of the vector space reads as `f`. -/
theorem apply_unfoldOn (hf : MapsTo f (p '' U) (p '' U)) (hv : v ∈ U) :
    p (unfoldOn p U f v) = f (p v) := by
  rw [unfoldOn, if_pos hv]
  exact invFunOn_eq (hf (mem_image_of_mem p hv))

/-- Where the map of `M` fixes a point, the map of `V` fixes its preimage. -/
theorem unfoldOn_eq_self (hinj : InjOn p U) (hf : f (p v) = p v) : unfoldOn p U f v = v := by
  by_cases hv : v ∈ U
  · rw [unfoldOn, if_pos hv, hf, hinj.leftInvOn_invFunOn hv]
  · exact unfoldOn_of_notMem f hv

/-- Inverse maps of `M` which preserve the image of `U` give inverse maps of `V`. -/
theorem unfoldOn_unfoldOn (hinj : InjOn p U) {g : M → M} (hf : MapsTo f (p '' U) (p '' U))
    (hgf : ∀ x, g (f x) = x) (v : V) : unfoldOn p U g (unfoldOn p U f v) = v := by
  by_cases hv : v ∈ U
  · rw [unfoldOn, if_pos (unfoldOn_mem hf hv), apply_unfoldOn hf hv, hgf,
      hinj.leftInvOn_invFunOn hv]
  · rw [unfoldOn_of_notMem f hv, unfoldOn_of_notMem g hv]

end Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : V → M} {U : Set V}

/-- A smooth family of maps which are the identity outside a compact subset of the image of an open
set `U` is smooth when it is read in `U`. -/
theorem contDiff_unfoldOn (hU : IsOpen U) (hp : ∀ v ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ p v)
    (hinj : InjOn p U) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ p '' U)
    {f : ℝ → M → M} (hf : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun x : ℝ × M => f x.1 x.2)
    (hid : ∀ t, ∀ x ∉ K, f t x = x) (hmaps : ∀ t, MapsTo (f t) (p '' U) (p '' U)) :
    IsCompact (invFunOn p U '' K) ∧ ContDiff ℝ ∞ fun x : ℝ × V => unfoldOn p U (f x.1) x.2 := by
  have hg : ∀ y ∈ p '' U, ContMDiffAt I 𝓘(ℝ, V) ∞ (invFunOn p U) y := by
    rintro _ ⟨v, hv, rfl⟩
    exact (isLocalDiffeomorphAt_invFunOn hU hinj hv (hp v hv)).contMDiffAt
  have hC : IsCompact (invFunOn p U '' K) := hK.image_of_continuousOn fun y hy =>
    (hg y (hKU hy)).continuousAt.continuousWithinAt
  refine ⟨hC, contDiff_iff_contDiffAt.2 fun x => ?_⟩
  by_cases hx : x.2 ∈ U
  · have h1 : ContMDiffAt 𝓘(ℝ, ℝ × V) (𝓘(ℝ, ℝ).prod I) ∞ (fun x : ℝ × V => (x.1, p x.2)) x :=
      contDiff_fst.contMDiff.contMDiffAt.prodMk
        ((hp x.2 hx).contMDiffAt.comp x contDiff_snd.contMDiff.contMDiffAt)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × V) 𝓘(ℝ, V) ∞
        (fun x : ℝ × V => invFunOn p U (f x.1 (p x.2))) x :=
      ContMDiffAt.comp x (hg _ (hmaps x.1 (mem_image_of_mem p hx)))
        (ContMDiffAt.comp x (hf (x.1, p x.2)) h1)
    refine h2.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(hU.preimage continuous_snd).mem_nhds hx] with y hy
    exact if_pos hy
  · have hx' : x.2 ∉ invFunOn p U '' K := by
      rintro ⟨y, hy, e⟩
      exact hx (e ▸ invFunOn_mem (hKU hy))
    refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [(hC.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hx'] with y hy
    by_cases hyU : y.2 ∈ U
    · exact unfoldOn_eq_self hinj (hid y.1 _ fun h => hy ⟨p y.2, h, hinj.leftInvOn_invFunOn hyU⟩)
    · exact unfoldOn_of_notMem _ hyU

/-- **An isotopy read in a vector space.**  The map `p` embeds the open subset `U` of a vector space
as an open subset of a manifold.  An isotopy of the manifold with compact support in the image of
`U` reads as an isotopy of the vector space with compact support in `U`. -/
theorem exists_isSupportedFamily_unfold (hU : IsOpen U)
    (hp : ∀ v ∈ U, IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ p v) (hinj : InjOn p U)
    {Φ : (ℝ × M) ≃ₘ⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ (ℝ × M)} (h1 : ∀ q, (Φ q).1 = q.1)
    (h0 : ∀ x, Φ (0, x) = (0, x)) {K : Set M} (hK : IsCompact K) (hKU : K ⊆ p '' U)
    (hKΦ : ∀ t, ∀ x ∉ K, Φ (t, x) = (t, x)) :
    ∃ Θ : ℝ → V → V, IsSupportedFamily U Θ ∧ ∀ t, ∀ v ∈ U, p (Θ t v) = (Φ (t, p v)).2 := by
  have h1' : ∀ q, (Φ.symm q).1 = q.1 := fun q => by
    have := h1 (Φ.symm q)
    rw [Φ.apply_symm_apply] at this
    exact this.symm
  have hKΦ' : ∀ t, ∀ x ∉ K, Φ.symm (t, x) = (t, x) := fun t x hx => by
    rw [← hKΦ t x hx, Φ.symm_apply_apply, hKΦ t x hx]
  have key : ∀ t x, (Φ.symm (t, (Φ (t, x)).2)).2 = x := fun t x => by
    rw [show (t, (Φ (t, x)).2) = Φ (t, x) from Prod.ext (h1 (t, x)).symm rfl, Φ.symm_apply_apply]
  have key' : ∀ t x, (Φ (t, (Φ.symm (t, x)).2)).2 = x := fun t x => by
    rw [show (t, (Φ.symm (t, x)).2) = Φ.symm (t, x) from Prod.ext (h1' (t, x)).symm rfl,
      Φ.apply_symm_apply]
  have hm : ∀ {f g : M → M}, (∀ x, g (f x) = x) → (∀ x ∉ K, g x = x) →
      MapsTo f (p '' U) (p '' U) := fun {f g} hgf hg x hx => by
    by_contra hy
    have e := hg (f x) fun hy' => hy (hKU hy')
    rw [hgf] at e
    exact hy (e ▸ hx)
  have hmaps : ∀ t, MapsTo (fun x => (Φ (t, x)).2) (p '' U) (p '' U) := fun t =>
    hm (g := fun x => (Φ.symm (t, x)).2) (key t) fun x hx => congrArg Prod.snd (hKΦ' t x hx)
  have hmaps' : ∀ t, MapsTo (fun x => (Φ.symm (t, x)).2) (p '' U) (p '' U) := fun t =>
    hm (g := fun x => (Φ (t, x)).2) (key' t) fun x hx => congrArg Prod.snd (hKΦ t x hx)
  obtain ⟨hC, hΘ⟩ := contDiff_unfoldOn hU hp hinj hK hKU (f := fun t x => (Φ (t, x)).2)
    (contMDiff_snd.comp Φ.contMDiff) (fun t x hx => congrArg Prod.snd (hKΦ t x hx)) hmaps
  obtain ⟨-, hΘ'⟩ := contDiff_unfoldOn hU hp hinj hK hKU (f := fun t x => (Φ.symm (t, x)).2)
    (contMDiff_snd.comp Φ.symm.contMDiff) (fun t x hx => congrArg Prod.snd (hKΦ' t x hx)) hmaps'
  refine ⟨fun t => unfoldOn p U fun x => (Φ (t, x)).2, ⟨hΘ, fun v => unfoldOn_eq_self hinj
    (congrArg Prod.snd (h0 (p v))), ⟨fun t => unfoldOn p U fun x => (Φ.symm (t, x)).2, hΘ',
      fun t v => ⟨unfoldOn_unfoldOn hinj (hmaps t) (key t) v,
        unfoldOn_unfoldOn hinj (hmaps' t) (key' t) v⟩⟩, invFunOn p U '' K, hC, ?_,
      fun t v hv => ?_⟩, fun t v hv => apply_unfoldOn (hmaps t) hv⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact invFunOn_mem (hKU hy)
  · by_cases hvU : v ∈ U
    · exact unfoldOn_eq_self hinj (congrArg Prod.snd
        (hKΦ t _ fun h => hv ⟨p v, h, hinj.leftInvOn_invFunOn hvU⟩))
    · exact unfoldOn_of_notMem _ hvU

end FurtherNotions.KirbyIsotopy

end
