/-
Framed links given by curves with a vector field and framed links swept out by annuli.
-/
import Canon.Bridge.Proofs.Skein.ClassEquiv
import Canon.Lemmas.Skein.BandCoreKnot
import Canon.Skein.ThreadUnion

/-!
# Two notions of a framed link

A `Canon.FramedLink` is a family of disjoint embedded closed curves with a vector field along them
that is nowhere tangent to them.  A `Skein.FramedLink` is the union of finitely many disjoint
embedded annuli.  The second *thickens* the first when its annuli have the curves as their cores
and leave them with the velocity given by the vector field.

In a Hausdorff manifold without boundary every link of the one kind is related to one of the other
kind, and in an oriented three-manifold links of the first kind are isotopic exactly when the
links that thicken them are.  So both notions have the same isotopy classes.  One step of isotopy
of the first notion is an isotopy of framed links in the sense of `Skein.IsFramedLinkIsotopy`.

## Main definitions and results

* `Published2.Links.FramedLink.Thickens`: the relation of the two notions.
* `Published2.Links.FramedLink.exists_thickens_iff`, `Published2.Links.FramedLink.exists_thickened`:
  what is related to what.
* `Published2.Links.FramedLink.isotopicB_iff_isIsotopic`: isotopy.
* `Published2.Links.FramedLink.classEquiv`: the isotopy classes.
* `Published2.Links.FramedLink.isotopyStep_iff`: one step of isotopy.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FramedLink

open _root_.Skein _root_.Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The squash of the width has positive derivative. -/
private theorem exists_hasDerivAt_squash (δ a : ℝ) : ∃ d : ℝ, 0 < d ∧ HasDerivAt (squash δ) d a := by
  have hpos : 0 < 1 + (a / δ) ^ 2 := add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)
  have hs : 0 < √(1 + (a / δ) ^ 2) := Real.sqrt_pos.2 hpos
  have h1 : HasDerivAt (fun a : ℝ => √(1 + (a / δ) ^ 2))
      ((2 * (a / δ) * (1 / δ)) / (2 * √(1 + (a / δ) ^ 2))) a := by
    have := ((((hasDerivAt_id a).div_const δ).pow 2).const_add 1).sqrt hpos.ne'
    simpa using this
  refine ⟨_, ?_, (hasDerivAt_id a).fun_div h1 hs.ne'⟩
  have h2 : √(1 + (a / δ) ^ 2) ^ 2 = 1 + (a / δ) ^ 2 := Real.sq_sqrt hpos.le
  refine div_pos ?_ (by positivity)
  have h3 : 1 * √(1 + (a / δ) ^ 2) - id a * ((2 * (a / δ) * (1 / δ)) / (2 * √(1 + (a / δ) ^ 2))) =
      (√(1 + (a / δ) ^ 2) ^ 2 - (a / δ) ^ 2) / √(1 + (a / δ) ^ 2) := by
    rw [id]
    field_simp
  rw [h3, h2, add_sub_cancel_right]
  positivity

/-- If thin bands form a family of bands, so do the bands with their widths squashed. -/
theorem isBandFamily_squashBand {n : ℕ} {b : Fin n → ℝ × ℝ → M} {ε : ℝ} (hε : 0 < ε)
    (hb : IsBandFamily I (thinBand ε b)) : IsBandFamily I (squashBand ε b) := by
  have hd : ∀ a, ∃ d : ℝ, 0 < d ∧ HasDerivAt (squash ε) d a := exists_hasDerivAt_squash ε
  have hmono : StrictMono (squash ε) := strictMono_of_deriv_pos fun a => by
    obtain ⟨d, hd, h⟩ := hd a
    rwa [h.deriv]
  have key := hb.comp_fibre_of_injOn (ψ := fun _ p => squash ε p.2 / ε)
    (fun _ => ((contDiff_squash ε).comp contDiff_snd).div_const ε) (fun _ _ _ => rfl)
    (fun _ _ t _ => by
      rw [abs_div, abs_of_pos hε, div_le_one hε]
      exact abs_squash_le hε t)
    (fun _ s t _ => by
      obtain ⟨d, hd, h⟩ := hd t
      have h1 : HasFDerivAt ((fun a => squash ε a / ε) ∘ (Prod.snd : ℝ × ℝ → ℝ))
          ((d / ε) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
        HasDerivAt.comp_hasFDerivAt (s, t) (h.div_const ε) hasFDerivAt_snd
      show fderiv ℝ ((fun a => squash ε a / ε) ∘ (Prod.snd : ℝ × ℝ → ℝ)) (s, t) (0, 1) ≠ 0
      rw [h1.fderiv]
      simpa using ⟨hd.ne', hε.ne'⟩)
    (fun _ _ => fun t _ t' _ h => hmono.injective ((div_left_inj' hε.ne').1 h))
  convert key using 3 with i p
  simp only [squashBand, thinBand_apply]
  rw [mul_div_cancel₀ _ hε.ne']

variable [IsManifold I ∞ M]

/-- The framed link `K`, a union of disjoint embedded annuli, **thickens** the framed link `L`, a
family of closed curves with a vector field along them: `K` is swept out by a family of bands, one
for each curve of `L`, whose cores are the curves, parametrised as in `L`, and whose derivatives
across the cores are the vectors of the field. -/
def Thickens (K : _root_.Skein.FramedLink I M) (L : Canon.FramedLink I M) : Prop :=
  ∃ b : Fin L.numComponents → ℝ × ℝ → M, IsBandFamily I b ∧ (K : Set M) = bandSet b ∧
    ∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = L.band i t

/-- Every union of disjoint embedded annuli thickens a family of curves with a vector field. -/
theorem exists_thickened (K : _root_.Skein.FramedLink I M) :
    ∃ L : Canon.FramedLink I M, Thickens K L := by
  obtain ⟨n, b, hb, hK⟩ := K.exists_bands
  exact ⟨bandLink hb.isBandGerm, b, hb, hK, fun _ _ => rfl⟩

/-- The framed core points of a smooth family of bands depend smoothly on time and point. -/
theorem contMDiff_tangentMap_family {n : ℕ} {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ fun p : ℝ × ℝ =>
      tangentMap 𝓘(ℝ, ℝ × ℝ) I (G (τ p.1) i) ⟨(p.2, 0), ((0 : ℝ), (1 : ℝ))⟩ := by
  let Ψ : ℝ × ℝ × ℝ → M := fun p => G p.1 i p.2
  let v : ℝ × ℝ × ℝ := (0, 0, 1)
  have hd : ∀ v' (q : ℝ × ℝ), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Ψ (v', q) v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (G v' i) q ((0 : ℝ), (1 : ℝ)) := by
    intro v' q
    have hι : HasFDerivAt (fun z : ℝ × ℝ => (v', z))
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) q :=
      (hasFDerivAt_const v' q).prodMk (hasFDerivAt_id q)
    have h := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I Ψ (v', q) from
      (hG i).mdifferentiableAt (by simp)).hasMFDerivAt.comp q hι.hasMFDerivAt).mfderiv
    exact (DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ))).symm
  have hsec : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ fun p : ℝ × ℝ =>
      (⟨(τ p.1, p.2, 0), v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
    contMDiff_tangentBundle_mk ((hτ.comp contDiff_fst).prodMk
      (contDiff_snd.prodMk contDiff_const)) contDiff_const
  refine (((hG i).contMDiff_tangentMap (by simp)).comp hsec).congr fun p => ?_
  exact Bundle.TotalSpace.ext rfl (heq_of_eq (hd _ _).symm)

variable [T2Space M] [FiniteDimensional ℝ E]

/-- A family of curves with a vector field is thickened by some union of annuli exactly when the
curves do not meet the boundary of the manifold. -/
theorem exists_thickens_iff {L : Canon.FramedLink I M} :
    (∃ K : _root_.Skein.FramedLink I M, Thickens K L) ↔ ∀ x ∈ L.image, I.IsInteriorPoint x := by
  constructor
  · rintro ⟨K, b, hb, -, hL⟩
    exact IsGermOf.isInterior (b := b) ⟨hb.isBandGerm, hL⟩
  · intro h
    obtain ⟨b, hb, hL⟩ := exists_isGermOf (L := L) h
    obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily hb
    have hs := isBandFamily_squashBand hε (hfam ε hε le_rfl)
    refine ⟨⟨_, _, _, hs, rfl⟩, _, hs, rfl, fun i t => ?_⟩
    rw [← hL]
    refine (tangentMap_core_eq_iff _ i t _).2 ⟨?_, mfderiv_squashBand i (hb.1 i) ε t _⟩
    simp [squashBand, tangentMap]

/-- In a manifold without boundary every family of curves with a vector field is thickened by some
union of annuli. -/
theorem exists_thickens [BoundarylessManifold I M] (L : Canon.FramedLink I M) :
    ∃ K : _root_.Skein.FramedLink I M, Thickens K L :=
  exists_thickens_iff.2 fun _ _ => BoundarylessManifold.isInteriorPoint

/-- The isotopy class of a union of annuli that thickens `L` is the class of `L`. -/
theorem Thickens.linkClass_eq {K : _root_.Skein.FramedLink I M} {L : Canon.FramedLink I M}
    (h : Thickens K L) : linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) K := by
  obtain ⟨b, hb, hK, hL⟩ := h
  rw [linkClass_eq_germClass (b := b) ⟨hb.isBandGerm, hL⟩, germClass_eq_of_isBandFamily hb K hK]

variable [BoundarylessManifold I M]

/-- **The isotopy classes of the two notions of a framed link** in an oriented three-manifold
without boundary correspond to each other. -/
def classEquiv (o : Canon.ManifoldOrientation I M) (hE : Module.finrank ℝ E = 3) :
    Canon.LinkClass I M ≃ _root_.Skein.LinkClass I M :=
  OtherBridge.classEquiv o hE

/-- The class of a family of curves with a vector field corresponds to the class of any union of
annuli that thickens it. -/
theorem classEquiv_mk (o : Canon.ManifoldOrientation I M) (hE : Module.finrank ℝ E = 3)
    {K : _root_.Skein.FramedLink I M} {L : Canon.FramedLink I M} (h : Thickens K L) :
    classEquiv o hE (Canon.LinkClass.mk L) = Quotient.mk (FramedLink.isotopySetoid I M) K :=
  h.linkClass_eq

/-- **The two notions of isotopy agree.**  In an oriented three-manifold without boundary, two
families of curves with vector fields are isotopic exactly when unions of annuli that thicken them
are isotopic. -/
theorem isotopicB_iff_isIsotopic (o : Canon.ManifoldOrientation I M)
    (hE : Module.finrank ℝ E = 3) {K K' : _root_.Skein.FramedLink I M}
    {L L' : Canon.FramedLink I M} (h : Thickens K L) (h' : Thickens K' L') :
    K.IsotopicB K' ↔ L.IsIsotopic L' := by
  constructor
  · intro hK
    refine isIsotopic_of_linkClass_eq o hE ?_
    rw [h.linkClass_eq, h'.linkClass_eq]
    exact Quotient.sound hK
  · intro hL
    have := linkClass_eq_of_isIsotopic hL
    rw [h.linkClass_eq, h'.linkClass_eq] at this
    exact Quotient.exact this

/-- **One step of isotopy.**  A smooth family of curves with vector fields joins `L` to `L'`, up to
the numbering and the directions of the curves, exactly when an isotopy of bands in the sense of
`Skein.IsFramedLinkIsotopy` begins with bands along `L` and ends with bands along `L'`. -/
theorem isotopyStep_iff {L L' : Canon.FramedLink I M} :
    L.IsotopyStep L' ↔ ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents)
      (r : Fin L.numComponents → Bool) (G : ℝ → Fin L.numComponents → ℝ × ℝ → M),
      IsFramedLinkIsotopy I G ∧
      (∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ) I (G 1 i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = L.band i t) ∧
      ∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ) I (G 2 i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ =
        L'.band (e i) (if r i then -t else t) := by
  constructor
  · rintro ⟨e, r, Φ, hs, hb, h0, h1⟩
    obtain ⟨B, hB, hBg⟩ := exists_germ_family Φ hs (fun v _ => hb v)
      fun _ _ _ _ => BoundarylessManifold.isInteriorPoint
    obtain ⟨ε, hε, hfam⟩ := exists_pos_forall_isBandFamily_thinBand hB fun u _ => (hBg u).1
    have hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ =>
        squashBand ε (B (p.1 - 1)) i p.2 := fun i => by
      have := contDiff_squash ε
      exact (hB i).comp (f := fun p : ℝ × ℝ × ℝ => (p.1 - 1, p.2.1, squash ε p.2.2))
        (ContDiff.contMDiff (by fun_prop))
    have hfam' : ∀ t ∈ Icc (1 : ℝ) 2, IsBandFamily I (squashBand ε (B (t - 1))) := fun t ht =>
      isBandFamily_squashBand hε
        (hfam (t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩ ε hε le_rfl)
    have htan : ∀ u i t, tangentMap 𝓘(ℝ, ℝ × ℝ) I (squashBand ε (B u) i)
        ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = Φ i (Real.smoothTransition u, t) := fun u i t => by
      rw [← (hBg u).2 i t]
      refine (tangentMap_core_eq_iff _ i t _).2 ⟨?_, mfderiv_squashBand i ((hBg u).1.1 i) ε t _⟩
      simp [squashBand, tangentMap]
    refine ⟨e, r, fun t => squashBand ε (B (t - 1)), ⟨hG, hfam', fun j => ⟨_, _, ?_, fun t ht => ?_,
      rfl, rfl⟩⟩, fun i t => ?_, fun i t => ?_⟩
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      have hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2, q.1 / (2 * Real.pi), (0 : ℝ)) :=
        contDiff_snd.prodMk ((contDiff_fst.div_const _).prodMk contDiff_const)
      exact ((hG j).comp hf.contMDiff).contMDiffOn
    · obtain ⟨K, hK⟩ := (hfam' t ht).exists_coreKnot j
      exact ⟨K, funext hK⟩
    · rw [htan, sub_self, Real.smoothTransition.zero, h0]
    · rw [htan, show (2 : ℝ) - 1 = 1 by norm_num, Real.smoothTransition.one, h1]
  · rintro ⟨e, r, G, hG, h1, h2⟩
    have hT : ∀ u, 1 + Real.smoothTransition u ∈ Icc (1 : ℝ) 2 := fun u =>
      ⟨by linarith [Real.smoothTransition.nonneg u], by linarith [Real.smoothTransition.le_one u]⟩
    refine ⟨e, r, fun i p => tangentMap 𝓘(ℝ, ℝ × ℝ) I (G (1 + Real.smoothTransition p.1) i)
      ⟨(p.2, 0), ((0 : ℝ), (1 : ℝ))⟩,
      contMDiff_tangentMap_family hG.1 (contDiff_const.add Real.smoothTransition.contDiff),
      fun u => (exists_isGermOf_of_isBandGerm (hG.2.1 _ (hT u)).isBandGerm).1, fun i t => ?_,
      fun i t => ?_⟩
    · simp only [Real.smoothTransition.zero, add_zero, h1]
    · simp only [Real.smoothTransition.one, show (1 : ℝ) + 1 = 2 by norm_num, h2]

end Published2.Links.FramedLink
