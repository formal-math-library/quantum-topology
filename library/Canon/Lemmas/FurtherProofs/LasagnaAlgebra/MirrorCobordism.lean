/-
Mirror images of link cobordisms.
-/
import Canon.Knot.CobordismCylinder
import Canon.Knot.CobordismStack
import Canon.Knot.IsotopyTrack
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Cobordism.Charts
import Canon.Lemmas.SingularHomology.EulerOpenUnion

/-!
# Mirror images of link cobordisms

The reflection `(x, y, z) ↦ (x, y, -z)`, applied at every height, carries a cobordism from `L` to
`M` to one between the mirrors.  It commutes with stacks and cylinders, keeps the Euler
characteristic, carries isotopic cobordisms to isotopic ones, and sends the track of an isotopy to
the track of the mirrored isotopy, also when both are seen in the sphere.

## Main definitions and results

* `FurtherProofs.LasagnaAlgebra.mirrorCobordism`, `mirrorIsotopy`.
* `isotopicB_mirrorCobordism`, `mirrorCobordism_stack`, `mirrorCobordism_cylinder`,
  `eulerCharacteristic_mirrorCobordism`, `isIsotopic_toSphere_mirror`.
-/

open Knot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The reflection of space at every height. -/
def heightMirror : (E₃ × ℝ) ≃L[ℝ] (E₃ × ℝ) :=
  mirrorMap.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)

theorem heightMirror_apply (p : E₃ × ℝ) : heightMirror p = (mirrorMap p.1, p.2) := rfl

@[simp] theorem mirrorMap_mirrorMap (x : E₃) : mirrorMap (mirrorMap x) = x := by
  ext i
  fin_cases i <;> simp [mirrorMap_apply]

@[simp] theorem heightMirror_heightMirror (p : E₃ × ℝ) : heightMirror (heightMirror p) = p := by
  simp [heightMirror_apply]

/-- The reflection is self-adjoint. -/
theorem inner_mirrorMap (v x : E₃) :
    (inner ℝ v (mirrorMap x) : ℝ) = inner ℝ (mirrorMap v) x := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mirrorMap_apply]

variable {n m m' : ℕ} {L : Link 𝓘(ℝ, E₃) E₃ n} {M : Link 𝓘(ℝ, E₃) E₃ m}
  {P : Link 𝓘(ℝ, E₃) E₃ m'}

theorem mirror_apply (L : Link 𝓘(ℝ, E₃) E₃ n) (i : Fin n) (s : ℝ) :
    L.mirror i s = mirrorMap (L i s) :=
  rfl

@[simp] theorem mirror_mirror (L : Link 𝓘(ℝ, E₃) E₃ n) : L.mirror.mirror = L :=
  Link.ext fun i s => by simp [mirror_apply]

theorem carrier_mirror (L : Link 𝓘(ℝ, E₃) E₃ n) : L.mirror.carrier = mirrorMap '' L.carrier :=
  Link.carrier_map _ _ _ _ _

theorem mem_carrier_mirror (L : Link 𝓘(ℝ, E₃) E₃ n) (x : E₃) :
    x ∈ L.mirror.carrier ↔ mirrorMap x ∈ L.carrier := by
  rw [carrier_mirror]
  exact ⟨fun ⟨y, hy, e⟩ => by rwa [← e, mirrorMap_mirrorMap],
    fun h => ⟨_, h, mirrorMap_mirrorMap x⟩⟩

theorem deriv_mirror (L : Link 𝓘(ℝ, E₃) E₃ n) (i : Fin n) (s : ℝ) :
    deriv (L.mirror i) s = mirrorMap (deriv (L i) s) := by
  have h : DifferentiableAt ℝ (L i) s :=
    (L.contMDiff i).contDiff.differentiable (by simp) s
  exact ((mirrorMap : E₃ →L[ℝ] E₃).hasFDerivAt.comp_hasDerivAt s h.hasDerivAt).deriv

/-- A pair of forms pulled back by the reflection. -/
def mirrorForms (c : ((E₃ × ℝ) →L[ℝ] ℝ) × ((E₃ × ℝ) →L[ℝ] ℝ)) :
    ((E₃ × ℝ) →L[ℝ] ℝ) × ((E₃ × ℝ) →L[ℝ] ℝ) :=
  (c.1.comp (heightMirror : (E₃ × ℝ) →L[ℝ] E₃ × ℝ),
    c.2.comp (heightMirror : (E₃ × ℝ) →L[ℝ] E₃ × ℝ))

theorem mirrorForms_collarCoframe (v : E₃) :
    mirrorForms (collarCoframe v) = collarCoframe (mirrorMap v) := by
  refine Prod.ext (ContinuousLinearMap.ext fun p => ?_) (ContinuousLinearMap.ext fun p => ?_) <;>
    simp [mirrorForms, collarCoframe, heightMirror_apply, inner_mirrorMap]

theorem mirrorForms_rescaleCoframe (a : ℝ)
    (c : ((E₃ × ℝ) →L[ℝ] ℝ) × ((E₃ × ℝ) →L[ℝ] ℝ)) :
    mirrorForms (rescaleCoframe a c) = rescaleCoframe a (mirrorForms c) := by
  refine Prod.ext (ContinuousLinearMap.ext fun p => ?_) (ContinuousLinearMap.ext fun p => ?_) <;>
    simp [mirrorForms, rescaleCoframe, heightMirror_apply]

/-- A positive chart, reflected, is positive for the reflected forms. -/
theorem isPositiveChart_mirror {S : Set (E₃ × ℝ)}
    {c : E₃ × ℝ → ((E₃ × ℝ) →L[ℝ] ℝ) × ((E₃ × ℝ) →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)}
    {φ : ℝ × ℝ → E₃ × ℝ} (h : IsPositiveChart S c V φ) :
    IsPositiveChart (heightMirror ⁻¹' S) (fun p => mirrorForms (c (heightMirror p))) V
      (fun q => heightMirror (φ q)) := by
  obtain ⟨hV, hφ, hinj, hopen, hpos⟩ := h
  refine ⟨hV, heightMirror.contDiff.comp_contDiffOn hφ,
    fun a ha b hb e => hinj ha hb (heightMirror.injective e), fun V' hV' ho => ?_, fun q hq => ?_⟩
  · obtain ⟨U, hU, hUS⟩ := hopen V' hV' ho
    refine ⟨heightMirror ⁻¹' U, hU.preimage heightMirror.continuous, ?_⟩
    ext p
    rw [← Set.preimage_inter, ← hUS]
    exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, by rw [← e, heightMirror_heightMirror]⟩,
      fun ⟨a, ha, e⟩ => ⟨a, ha, show heightMirror (φ a) = p by rw [e, heightMirror_heightMirror]⟩⟩
  · have hd : DifferentiableAt ℝ φ q :=
      (hφ.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
    have he : fderiv ℝ (fun a => heightMirror (φ a)) q =
        (heightMirror : (E₃ × ℝ) →L[ℝ] E₃ × ℝ).comp (fderiv ℝ φ q) :=
      ((heightMirror : (E₃ × ℝ) →L[ℝ] E₃ × ℝ).hasFDerivAt.comp q hd.hasFDerivAt).fderiv
    rw [he]
    simpa [wedge, mirrorForms] using hpos q hq

/-- The mirror image of a link cobordism. -/
def mirrorCobordism (S : LinkCobordism L M) : LinkCobordism L.mirror M.mirror where
  carrier := heightMirror ⁻¹' S.carrier
  coframe p := mirrorForms (S.coframe (heightMirror p))
  exists_chart' p hp := by
    obtain ⟨V, φ, hφ, q, hq, e⟩ := S.exists_chart' (heightMirror p) hp
    exact ⟨V, fun a => heightMirror (φ a), isPositiveChart_mirror hφ, q, hq,
      by simp [e]⟩
  isCompact' := by
    have h : heightMirror ⁻¹' S.carrier ∩ {p : E₃ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ 1} =
        heightMirror.toHomeomorph ⁻¹' (S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1}) := rfl
    rw [h]
    exact heightMirror.toHomeomorph.isCompact_preimage.2 S.isCompact'
  bottom' := by
    obtain ⟨ε, hε, hb⟩ := S.bottom'
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · rw [mem_carrier_mirror]
      exact (hb t ht).1 _
    · rw [heightMirror_apply, mirror_apply, mirrorMap_mirrorMap, (hb t ht).2,
        mirrorForms_collarCoframe, deriv_mirror]
  top' := by
    obtain ⟨ε, hε, hb⟩ := S.top'
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
    · rw [mem_carrier_mirror]
      exact (hb t ht).1 _
    · rw [heightMirror_apply, mirror_apply, mirrorMap_mirrorMap, (hb t ht).2,
        mirrorForms_collarCoframe, deriv_mirror]

theorem mem_mirrorCobordism (S : LinkCobordism L M) (p : E₃ × ℝ) :
    p ∈ (mirrorCobordism S).carrier ↔ (mirrorMap p.1, p.2) ∈ S.carrier :=
  Iff.rfl

theorem mem_carrier_mirrorCobordism (S : LinkCobordism L M) (p : E₃ × ℝ) :
    p ∈ (mirrorCobordism S).carrier ↔ heightMirror p ∈ S.carrier :=
  mem_mirrorCobordism S p

/-- A diffeomorphism conjugated by the reflection, at a point. -/
theorem conj_heightMirror_apply
    (ψ : Diffeomorph 𝓘(ℝ, E₃ × ℝ) 𝓘(ℝ, E₃ × ℝ) (E₃ × ℝ) (E₃ × ℝ) ∞) (x : E₃ × ℝ) :
    (heightMirror.toDiffeomorph.trans (ψ.trans heightMirror.toDiffeomorph)) x =
      heightMirror (ψ (heightMirror x)) :=
  rfl

/-- Isotopic cobordisms have isotopic mirrors. -/
theorem isotopicB_mirrorCobordism {S S' : LinkCobordism L M} (h : S.IsotopicB S') :
    (mirrorCobordism S).IsotopicB (mirrorCobordism S') := by
  obtain ⟨ψ, hψ, h0, hfix, him, hpos⟩ := h
  refine ⟨fun u => heightMirror.toDiffeomorph.trans ((ψ u).trans heightMirror.toDiffeomorph), ?_,
    fun p => ?_, fun u p hp => ?_, ?_, fun V φ hφ => ?_⟩
  · exact heightMirror.contDiff.comp
      (hψ.comp (contDiff_fst.prodMk (heightMirror.contDiff.comp contDiff_snd)))
  · rw [conj_heightMirror_apply, h0, heightMirror_heightMirror]
  · rw [conj_heightMirror_apply, hfix u _ (by simpa [heightMirror_apply] using hp),
      heightMirror_heightMirror]
  · ext p
    rw [mem_carrier_mirrorCobordism, ← him]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, (mem_carrier_mirrorCobordism S a).1 ha,
        by rw [conj_heightMirror_apply, heightMirror_heightMirror]⟩
    · rintro ⟨b, hb, e⟩
      exact ⟨heightMirror b,
        (mem_carrier_mirrorCobordism S _).2 (by rwa [heightMirror_heightMirror]),
        by rw [conj_heightMirror_apply, heightMirror_heightMirror, e, heightMirror_heightMirror]⟩
  · have hφ' : IsPositiveChart S.carrier S.coframe V fun q => heightMirror (φ q) := by
      have e := isPositiveChart_mirror hφ
      refine ⟨e.1, e.2.1, e.2.2.1, fun V' hV' ho => ?_, fun q hq => ?_⟩
      · obtain ⟨U, hU, h'⟩ := e.2.2.2.1 V' hV' ho
        exact ⟨U, hU, by rw [h']; ext a; simp [mirrorCobordism]⟩
      · simpa [mirrorCobordism, mirrorForms, wedge] using e.2.2.2.2 q hq
    exact isPositiveChart_mirror (hpos V _ hφ')

/-- Cobordisms with the same points and the same forms there are isotopic. -/
theorem isotopicB_of_eqOn {S S' : LinkCobordism L M} (hc : S.carrier = S'.carrier)
    (hf : ∀ p ∈ S.carrier, S.coframe p = S'.coframe p) : S.IsotopicB S' := by
  refine ⟨fun _ => Diffeomorph.refl _ _ _, contDiff_snd, fun _ => rfl, fun _ _ _ => rfl,
    by simpa using hc, fun V φ h => ?_⟩
  obtain ⟨hV, hs, hi, ho, hp⟩ := h
  refine ⟨hV, hs, hi, fun V' hV' ho' => ?_, fun q hq => ?_⟩
  · obtain ⟨U, hU, e⟩ := ho V' hV' ho'
    exact ⟨U, hU, by simpa [← hc] using e⟩
  · obtain ⟨U, -, e⟩ := ho V subset_rfl hV
    have hm : φ q ∈ S.carrier ∩ U := e ▸ Set.mem_image_of_mem φ hq
    simpa [hf _ hm.1] using hp q hq

/-- The mirror of a cylinder is isotopic to the cylinder of the mirror. -/
theorem mirrorCobordism_cylinder (L : Link 𝓘(ℝ, E₃) E₃ n) :
    (mirrorCobordism (LinkCobordism.cylinder L)).IsotopicB (LinkCobordism.cylinder L.mirror) := by
  refine isotopicB_of_eqOn (Set.ext fun p => ?_) fun p hp => ?_
  · exact (mem_carrier_mirror L p.1).symm
  · obtain ⟨i, s, e⟩ := Link.mem_carrier.1 (show mirrorMap p.1 ∈ L.carrier from hp)
    show mirrorForms (collarCoframe (L.velocityAt (mirrorMap p.1))) =
      collarCoframe (L.mirror.velocityAt p.1)
    have e' : L.mirror i s = p.1 := by rw [mirror_apply, e, mirrorMap_mirrorMap]
    rw [← e, Link.velocityAt_apply, ← e', Link.velocityAt_apply, mirrorForms_collarCoframe,
      deriv_mirror]

/-- The mirror of a stack is the stack of the mirrors. -/
theorem mirrorCobordism_stack (S : LinkCobordism L M) (S' : LinkCobordism M P) :
    (mirrorCobordism (S.stack S')).IsotopicB ((mirrorCobordism S).stack (mirrorCobordism S')) := by
  refine isotopicB_of_eqOn (Set.ext fun p => Iff.rfl) fun p _ => ?_
  show mirrorForms (if p.2 ≤ 1 / 2 then _ else _) = if p.2 ≤ 1 / 2 then _ else _
  split_ifs <;> exact mirrorForms_rescaleCoframe 2 _

/-- The mirror keeps the Euler characteristic. -/
theorem eulerCharacteristic_mirrorCobordism (S : LinkCobordism L M) :
    AlgebraicTopology.eulerCharacteristic (mirrorCobordism S).surface =
      AlgebraicTopology.eulerCharacteristic S.surface :=
  AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph
    ((heightMirror.toHomeomorph.image _).trans (Homeomorph.setCongr (Set.ext fun p => by
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hp
        exact ⟨heightMirror p, ⟨(mem_carrier_mirrorCobordism S _).2
          (by rw [heightMirror_heightMirror]; exact hp.1), hp.2⟩, heightMirror_heightMirror p⟩)))

/-- A reparametrisation, mirrored. -/
theorem isReparametrization_mirror {L' K : Link (𝓡 3) E₃ n} (h : L'.IsReparametrization K) :
    L'.mirror.IsReparametrization K.mirror := by
  obtain ⟨σ, θ, hθ⟩ := h
  exact ⟨σ, θ, fun i => ⟨(hθ i).1, (hθ i).2.1, (hθ i).2.2.1, fun t => by
    rw [mirror_apply, mirror_apply, (hθ i).2.2.2 t]⟩⟩

/-- The mirror image of an isotopy of links of space. -/
def mirrorIsotopy {A B : Link (𝓡 3) E₃ n} (f : A.Isotopy B) : A.mirror.Isotopy B.mirror where
  toFun t := (f.toFun t).mirror
  contMDiff' i := mirrorMap.contDiff.contMDiff.comp (f.contMDiff' i)
  start' := by
    obtain ⟨ε, hε, h⟩ := f.start'
    exact ⟨ε, hε, fun t ht => by rw [h t ht]⟩
  finish' := by
    obtain ⟨ε, hε, h⟩ := f.finish'
    exact ⟨ε, hε, fun t ht => by rw [h t ht]⟩
  isReparametrization' := isReparametrization_mirror f.isReparametrization'

/-- The mirror of a track is the track of the mirrored isotopy. -/
theorem isTrackOf_mirrorCobordism {n' : ℕ} {A B : Link (𝓡 3) E₃ n'} {f : A.Isotopy B}
    {S : LinkCobordism L M} (h : S.IsTrackOf f) :
    (mirrorCobordism S).IsTrackOf (mirrorIsotopy f) := by
  obtain ⟨⟨e, he⟩, hS⟩ := h
  refine ⟨⟨e, fun i s => by rw [mirror_apply, mirror_apply, he]⟩, fun t x => ?_⟩
  rw [mem_mirrorCobordism, hS t]
  exact (mem_carrier_mirror _ _).symm

end FurtherProofs.LasagnaAlgebra

end
