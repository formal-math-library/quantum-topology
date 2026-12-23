/-
The relative skein module of a region with a 2-handle attached, from the modules of directed bands.
-/
import Canon.Lemmas.FurtherNotions.LinkDirections.Turn
import Canon.Lemmas.FurtherNotions.TransverseEnds.Inclusion
import Canon.Lemmas.FurtherNotions.TransverseEnds.ModuleMap
import Canon.Lemmas.FurtherNotions.TransverseEnds.Signs
import Canon.Lemmas.FurtherNotions.TransverseEnds.Slides
import Canon.Lemmas.Skein.Relative.SlideMap

/-!
# The slides over a 2-handle are the only relations which it adds

Let a 2-handle `h` be attached to the region `N`.  Suppose that for every choice of directions of
the framed points the skein module of directed bands in `N ∪ h` is the quotient of that of `N` by
the slides over the handle.  Then the same holds for the relative skein modules, whose links are
transverse to the boundary and whose bands run through the framed points in either direction.

## Main results

* `FurtherNotions.TransverseEnds.exists_linearEquiv_slideQuotient`: the isomorphism.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein LinkDirections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N N' K h γ : Set W} {P : ℝ × W → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {δ δ' : Fin k → ℝ}

/-- A link in the region `N` which respects the directions `δ'` as a link of a larger region does so
as a link of `N`. -/
theorem isRelLink_of_subset (hNN' : N ⊆ N') (hξ : IsFramedPoints I N ξ)
    (hξ' : IsFramedPoints I N' ξ)
    (hδ : ∀ i, |δ i| = 1) (hδ' : ∀ i, |δ' i| = 1) {L : Set W}
    (hL : Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) L)
    (hL' : Directed.IsRelLink I N' (fun i t => ξ i (δ' i * t)) L) :
    Directed.IsRelLink I N (fun i t => ξ i (δ' i * t)) L := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  obtain ⟨σ, hσ, hj⟩ := exists_turn hξ' hδ hδ' (hp.of_subset hNN' (isFramedPoints_turn hξ' hδ)) hL'
  exact ⟨n, m, b, _, isRelLinkParam_turn hξ hδ hp hσ hj, by rw [arcSet_turn _ hσ]⟩

/-- A link of directed bands in a pushable region is isotopic to a relative framed link. -/
theorem IsPushable.exists_relBandIsotopic [FiniteDimensional ℝ E] (hN : IsPushable I N K)
    (hξ : IsFramedPoints I N ξ) (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) (hδ : ∀ i, |δ i| = 1)
    {L : Set W} (hL : Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) L) :
    ∃ L', IsRelLink I N ξ L' ∧ Directed.RelBandIsotopic I N (fun i t => ξ i (δ i * t)) L L' := by
  obtain ⟨n, m, b, a, hp, rfl⟩ := hL
  obtain ⟨Q, hQ⟩ := hN.exists_makesTransverse (B := ∅) hξ hK hδ (fun _ : Unit => ⟨n, m, b, a⟩)
    (fun _ => hp) isClosed_empty (fun _ _ _ => notMem_empty _) (fun _ => rfl)
  exact ⟨_, (hQ ()).isRelLink hδ, (hQ ()).relBandIsotopic⟩

variable {o : Manifold.Orientation I W} {R : Type*} [CommRing R] {A : Rˣ}

/-- Links of directed bands joined by a chain of isotopies have the same class. -/
theorem mk_eq_mk_of_reflTransGen {L L' : Set W}
    (h : Relation.ReflTransGen (Directed.RelBandIsotopic I N ξ) L L') :
    Directed.RelSkeinModule.mk o N ξ R A L = Directed.RelSkeinModule.mk o N ξ R A L' := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ h)

/-- A chain of isotopies for the directions `δ` is one for all directions which its first link
respects. -/
theorem reflTransGen_of_isRelLink (hξ : IsFramedPoints I N ξ) (hδ : ∀ i, |δ i| = 1)
    (hδ' : ∀ i, |δ' i| = 1) {L L' : Set W}
    (h : Relation.ReflTransGen (Directed.RelBandIsotopic I N fun i t => ξ i (δ i * t)) L L')
    (hL : Directed.IsRelLink I N (fun i t => ξ i (δ' i * t)) L) :
    Relation.ReflTransGen (Directed.RelBandIsotopic I N fun i t => ξ i (δ' i * t)) L L' ∧
      Directed.IsRelLink I N (fun i t => ξ i (δ' i * t)) L' := by
  induction h with
  | refl => exact ⟨.refl, hL⟩
  | tail _ h ih =>
    have h1 := relBandIsotopic_of_isRelLink hξ hδ hδ' h ih.2
    exact ⟨ih.1.tail h1, h1.isRelLink_snd⟩

/-- **A 2-handle adds the slides only.**  Let the regions `N` and `N ∪ h` be pushed inwards near the
framed points by the same maps.  Suppose that for every choice of directions of the framed points
the skein module of directed bands in `N ∪ h` is the quotient of that of `N` by the slides over `h`,
and that the links in `N ∪ h` can be moved into `N`.  Then the relative skein module of `N ∪ h` is
the quotient of that of `N` by the slides over `h`. -/
theorem exists_linearEquiv_slideQuotient [FiniteDimensional ℝ E] (hP : IsInwardPush I N K P)
    (hP' : IsInwardPush I (N ∪ h) K P) (hN : IsPushable I N K) (hN' : IsPushable I (N ∪ h) K)
    (hξ : IsFramedPoints I N ξ) (hM : IsEnlargement I N (N ∪ h) ξ)
    (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K)
    (hf : ∀ δ : Fin k → ℝ, (∀ i, |δ i| = 1) →
      ∃ f : (Directed.RelSkeinModule o N (fun i t => ξ i (δ i * t)) R A ⧸
          Directed.arcSlideIdeal o N h γ (fun i t => ξ i (δ i * t)) R A) ≃ₗ[R]
        Directed.RelSkeinModule o (N ∪ h) (fun i t => ξ i (δ i * t)) R A,
        ∀ L, Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) L →
          f (Submodule.Quotient.mk (Directed.RelSkeinModule.mk o N _ R A L)) =
            Directed.RelSkeinModule.mk o (N ∪ h) _ R A L)
    (hoff : ∀ δ : Fin k → ℝ, (∀ i, |δ i| = 1) → ∀ Z,
      Directed.IsRelLink I (N ∪ h) (fun i t => ξ i (δ i * t)) Z →
      ∃ X, Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) X ∧
        Relation.ReflTransGen (Directed.RelBandIsotopic I (N ∪ h) fun i t => ξ i (δ i * t)) Z X) :
    ∃ e : (RelSkeinModule o N ξ R A ⧸ Submodule.span R {x | ∃ L L', IsArcSlide o N h γ ξ L L' ∧
          x = RelSkeinModule.mk o N ξ R A L - RelSkeinModule.mk o N ξ R A L'}) ≃ₗ[R]
        RelSkeinModule o (N ∪ h) ξ R A,
      ∀ L, IsRelLink I N ξ L →
        e (Submodule.Quotient.mk (RelSkeinModule.mk o N ξ R A L)) =
          RelSkeinModule.mk o (N ∪ h) ξ R A L := by
  classical
  set S : Submodule R (RelSkeinModule o N ξ R A) := Submodule.span R {x | ∃ L L',
    IsArcSlide o N h γ ξ L L' ∧ x = RelSkeinModule.mk o N ξ R A L - RelSkeinModule.mk o N ξ R A L'}
  have hξ' := hM.isFramedPoints
  -- every link of the larger region is joined to a relative framed link of the smaller one
  have hmove : ∀ δ : Fin k → ℝ, (∀ i, |δ i| = 1) → ∀ Z,
      Directed.IsRelLink I (N ∪ h) (fun i t => ξ i (δ i * t)) Z →
      ∃ X, Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) X ∧ IsRelLink I N ξ X ∧
        Relation.ReflTransGen
          (Directed.RelBandIsotopic I (N ∪ h) fun i t => ξ i (δ i * t)) Z X := by
    intro δ hδ Z hZ
    obtain ⟨Y, hY, hZY⟩ := hoff δ hδ Z hZ
    obtain ⟨X, hX, hYX⟩ := hN.exists_relBandIsotopic hξ hK hδ hY
    exact ⟨X, hYX.isRelLink_snd, hX,
      hZY.tail (hYX.of_subset subset_union_left (isFramedPoints_turn hξ' hδ))⟩
  -- the values on the links which respect given directions
  have hG : ∀ δ : Fin k → ℝ, (∀ i, |δ i| = 1) →
      ∃ G : Directed.RelSkeinModule o (N ∪ h) (fun i t => ξ i (δ i * t)) R A →ₗ[R]
          RelSkeinModule o N ξ R A ⧸ S,
        ∀ L, Directed.IsRelLink I N (fun i t => ξ i (δ i * t)) L → IsRelLink I N ξ L →
          G (Directed.RelSkeinModule.mk o (N ∪ h) _ R A L) =
            Submodule.Quotient.mk (RelSkeinModule.mk o N ξ R A L) := by
    intro δ hδ
    obtain ⟨f, hf⟩ := hf δ hδ
    obtain ⟨φ, hφ⟩ := hN.exists_linearMap hξ hK hδ o R A
    have hle : Directed.arcSlideIdeal o N h γ (fun i t => ξ i (δ i * t)) R A ≤ S.comap φ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨L, L', hs, rfl⟩
      obtain ⟨Q, hQ, h1, h2⟩ := exists_isArcSlide hP hP' hN hN' hξ hξ' hK hδ hs
      refine Submodule.subset_span ⟨_, _, hQ, ?_⟩
      rw [map_sub, Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ h1,
        Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ h2,
        hφ _ h1.isRelLink_snd hQ.2.1, hφ _ h2.isRelLink_snd hQ.2.2.1]
    refine ⟨(Submodule.mapQ _ S φ hle).comp f.symm.toLinearMap, fun L hd hL => ?_⟩
    rw [← hf L hd]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.symm_apply_apply, Submodule.mapQ_apply, hφ L hd hL]
  choose! G hG using hG
  obtain ⟨g, hg⟩ := RelSkeinModule.exists_linearMap_of_signs hξ' G
    fun δ δ' hδ hδ' L _ hL hL' => by
      obtain ⟨X, hXd, hX, hLX⟩ := hmove δ hδ L hL
      obtain ⟨hLX', hX'⟩ := reflTransGen_of_isRelLink hξ' hδ hδ' hLX hL'
      rw [mk_eq_mk_of_reflTransGen hLX, mk_eq_mk_of_reflTransGen hLX', hG δ hδ X hXd hX,
        hG δ' hδ' X (isRelLink_of_subset subset_union_left hξ hξ' hδ hδ' hXd hX') hX]
  have hSle : S ≤ LinearMap.ker (hM.inclusion o R A) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨L, L', hs, rfl⟩
    obtain ⟨-, hL, hL', -, -, n, m, b, a, hb, ha, hp, h1, h2, -⟩ := hs
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hM.inclusion_mk _ _ _ hL,
      hM.inclusion_mk _ _ _ hL', RelSkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _
        ⟨n, m, b, a, hb, ha, hp, h1, h2⟩, sub_self]
  have hgf : g.comp (S.liftQ _ hSle) = LinearMap.id := by
    refine RelSkeinModule.quotient_hom_ext fun L hL => ?_
    obtain ⟨δ, hδ, hd⟩ := hL.exists_sign
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.liftQ_apply, LinearMap.id_apply]
    rw [hM.inclusion_mk _ _ _ hL, hg δ hδ L (hL.of_isEnlargement hM)
      (hd.of_subset subset_union_left (isFramedPoints_turn hξ' hδ)), hG δ hδ L hd hL]
  have hfg : (S.liftQ _ hSle).comp g = LinearMap.id := by
    refine RelSkeinModule.hom_ext fun L hL => ?_
    obtain ⟨δ, hδ, hd⟩ := hL.exists_sign
    obtain ⟨X, hXd, hX, hLX⟩ := hmove δ hδ L hd
    obtain ⟨φ, hφ⟩ := hN'.exists_linearMap hξ' hK hδ o R A
    have h1 := congrArg φ (mk_eq_mk_of_reflTransGen (o := o) (R := R) (A := A) hLX)
    rw [hφ L hd hL, hφ X (hXd.of_subset subset_union_left (isFramedPoints_turn hξ' hδ))
      (hX.of_isEnlargement hM)] at h1
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply]
    rw [hg δ hδ L hL hd, mk_eq_mk_of_reflTransGen hLX, hG δ hδ X hXd hX, Submodule.liftQ_apply,
      hM.inclusion_mk _ _ _ hX, h1]
  refine ⟨LinearEquiv.ofLinearMap (S.liftQ _ hSle) g hfg hgf, fun L hL => ?_⟩
  rw [LinearEquiv.coe_ofLinearMap, Submodule.liftQ_apply, hM.inclusion_mk _ _ _ hL]

end FurtherNotions.TransverseEnds
