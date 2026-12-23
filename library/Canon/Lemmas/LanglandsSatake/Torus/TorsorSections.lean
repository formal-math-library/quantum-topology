import Canon.Lemmas.ClassicalLanglands.TorusTorsor.ClassOrder

/-!
# Torsors with sections whose rational translations differ by units

Two torsors of a split torus with sections on one open subset of an integral scheme are the same
class when, near every other point, the rational translations to these sections from local ones
differ by units.  Unlike the criterion by orders this asks nothing of the local rings.  If this
holds near the points of the image of a map, the inverse images along the map are the same class.

## Main results

* `LanglandsSatake.framesAgree_of_ratTranslation_eq`: frames with equal translations.
* `LanglandsSatake.exists_iso_pullback_of_framesAgree`: inverse images of torsors with frames.
* `LanglandsSatake.pullbackOpen_eq_of_isRationalUnit`: the criterion for inverse images.
* `LanglandsSatake.toClass_eq_of_isRationalUnit`: the criterion.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.SplitTorus
open scoped MonObj

namespace LanglandsSatake

/-- A finitely generated group of rational functions, each a unit near a point, consists of units
on one neighbourhood of it. -/
theorem exists_nhds_forall_isRationalUnit {S : Scheme.{u}} [IsIntegral S] {A : Type*}
    [AddCommGroup A] [Module.Finite ℤ A] {y : S} (χ : Multiplicative A →* S.functionFieldˣ)
    (h : ∀ m, ∃ W : S.Opens, y ∈ W ∧ IsRationalUnit W (χ m)) :
    ∃ W : S.Opens, y ∈ W ∧ ∀ m, IsRationalUnit W (χ m) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := A)
  choose O hyO hO using fun a : A => h (Multiplicative.ofAdd a)
  let W : S.Opens := s.inf O
  have hyW : y ∈ W := Finset.inf_induction (p := fun V : S.Opens => y ∈ V)
    (show y ∈ (⊤ : S.Opens) from trivial) (fun _ h₁ _ h₂ => ⟨h₁, h₂⟩) fun a _ => hyO a
  have : Nonempty W := ⟨⟨y, hyW⟩⟩
  refine ⟨W, hyW, fun m => isRationalUnit_iff_mem_range.2 ?_⟩
  let G := ((Units.map (S.germToFunctionField W).hom.toMonoidHom).range.comap χ).toAddSubgroup'
  have hle : (s : Set A) ⊆ G := fun a ha =>
    isRationalUnit_iff_mem_range.1 (IsRationalUnit.mono (Finset.inf_le ha) (@hO a))
  exact (Submodule.span_le (p := G.toIntSubmodule)).2 hle
    (hs.symm ▸ Submodule.mem_top : Multiplicative.toAdd m ∈ Submodule.span ℤ (s : Set A))

section Pullback

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]
  {Y Y' : Over (Spec (CommRingCat.of k))}

/-- **Inverse images of torsors with frames**: along a map whose image lies in the opens of
frames with equal transition functions the inverse images are isomorphic, matching the frames. -/
theorem exists_iso_pullback_of_framesAgree {P P' : SchemeTorsor (scheme k M) Y} {I : Type*}
    {A : I → Y.left.Opens} {s : ∀ i, openOver (A i) ⟶ P.tot} {s' : ∀ i, openOver (A i) ⟶ P'.tot}
    (hs : ∀ i, s i ≫ P.proj = openι (A i)) (hs' : ∀ i, s' i ≫ P'.proj = openι (A i))
    (h : letI := torsorActObj P; letI := torsorActObj P'
      FramesAgree (G := scheme k M) s s')
    (f : Y' ⟶ Y) (hf : ∀ y, ∃ i, f.left y ∈ A i) :
    ∃ e : P.pullback f ≅ P'.pullback f, ∀ (i) (Z : Over (Spec (CommRingCat.of k)))
      (z : Z ⟶ (P.pullback f).tot) (w : Z ⟶ openOver (A i)), z ≫ P.pullbackFst f = w ≫ s i →
        z ≫ e.hom.hom ≫ P'.pullbackFst f = w ≫ s' i := by
  let := torsorActObj P
  let := torsorActObj P'
  let := torsorActObj (P.pullback f)
  let := torsorActObj (P'.pullback f)
  let O : I → Y'.left.Opens := fun i => f.left ⁻¹ᵁ A i
  have hO : IsOpenCover O := eq_top_iff.2 fun y _ => Opens.mem_iSup.2 (hf y)
  choose r hr _ using fun i => openOver_lift (A i) (openι (O i) ≫ f) (by
    rintro _ ⟨z, rfl⟩
    exact z.2)
  have hw : ∀ i, (r i ≫ s i) ≫ P.proj = openι (O i) ≫ f := fun i => by
    rw [Category.assoc, hs, hr]
  have hw' : ∀ i, (r i ≫ s' i) ≫ P'.proj = openι (O i) ≫ f := fun i => by
    rw [Category.assoc, hs', hr]
  let t : ∀ i, openOver (O i) ⟶ (P.pullback f).tot := fun i =>
    (P.isPullback_pullbackFst f).lift (r i ≫ s i) (openι (O i)) (hw i)
  let t' : ∀ i, openOver (O i) ⟶ (P'.pullback f).tot := fun i =>
    (P'.isPullback_pullbackFst f).lift (r i ≫ s' i) (openι (O i)) (hw' i)
  have ht : ∀ i, t i ≫ P.pullbackFst f = r i ≫ s i := fun i => IsPullback.lift_fst _ _ _ _
  have ht' : ∀ i, t' i ≫ P'.pullbackFst f = r i ≫ s' i := fun i => IsPullback.lift_fst _ _ _ _
  have htp : ∀ i, t i ≫ (P.pullback f).proj = openι (O i) := fun i => IsPullback.lift_snd _ _ _ _
  have htp' : ∀ i, t' i ≫ (P'.pullback f).proj = openι (O i) := fun i => IsPullback.lift_snd _ _ _ _
  have hagree : FramesAgree (G := scheme k M) t t' := by
    intro i j Z a b hab g hg
    have hg' := congrArg (· ≫ P.pullbackFst f) hg
    rw [Category.assoc, show RightActObj.act ≫ P.pullbackFst f = _ from P.act_pullbackFst f,
      comp_lift_assoc, Category.assoc, ht] at hg'
    have key : lift ((a ≫ r i) ≫ s' i) g ≫ P'.act = (b ≫ r j) ≫ s' j :=
      h i j Z (a ≫ r i) (b ≫ r j) (by rw [Category.assoc, hr, Category.assoc, hr,
        reassoc_of% hab]) g
        (show lift ((a ≫ r i) ≫ s i) g ≫ P.act = (b ≫ r j) ≫ s j by simpa [ht] using hg')
    apply (P'.isPullback_pullbackFst f).hom_ext
    · rw [Category.assoc, show RightActObj.act ≫ P'.pullbackFst f = _ from P'.act_pullbackFst f,
        comp_lift_assoc, Category.assoc, ht']
      simpa [ht'] using key
    · rw [Category.assoc, show RightActObj.act ≫ (P'.pullback f).proj = _ from
        (P'.pullback f).act_proj, lift_fst_assoc, Category.assoc, Category.assoc, htp', htp', hab]
  obtain ⟨e, he, hact, het⟩ := exists_iso_of_frames (P.pullback f).isPullback
    (P'.pullback f).isPullback hO htp htp' hagree
  refine ⟨SchemeTorsor.isoMk e he hact, fun i Z z w hz => ?_⟩
  obtain ⟨q, hq, -⟩ := openOver_lift (O i) (z ≫ (P.pullback f).proj) (by
    rintro _ ⟨x, rfl⟩
    have hx : z ≫ (P.pullback f).proj ≫ f = w ≫ openι (A i) := by
      rw [← P.pullbackFst_proj, reassoc_of% hz, hs]
    change f.left ((z ≫ (P.pullback f).proj).left x) ∈ A i
    have hx' : f.left ((z ≫ (P.pullback f).proj).left x) = (A i).ι (w.left x) := by
      rw [← Category.assoc] at hx
      exact congrArg (fun φ : Z ⟶ Y => φ.left x) hx
    exact hx' ▸ (w.left x).2)
  have hqr : q ≫ r i = w := openι_cancel (by
    rw [Category.assoc, hr, reassoc_of% hq, ← P.pullbackFst_proj, reassoc_of% hz, hs])
  have hqt : q ≫ t i = z := by
    apply (P.isPullback_pullbackFst f).hom_ext
    · rw [Category.assoc, ht, reassoc_of% hqr, hz]
    · rw [Category.assoc, htp, hq]
  change z ≫ e.hom ≫ P'.pullbackFst f = w ≫ s' i
  rw [← hqt, Category.assoc, reassoc_of% (het i), ht', reassoc_of% hqr]

end Pullback

variable {k : Type u} [CommRing k] {M : Type u} [AddCommGroup M]
  {Y : Over (Spec (CommRingCat.of k))} [IsIntegral Y.left] {U : Y.left.Opens} [Nonempty U]

section Frames

variable {P P' : Over (Spec (CommRingCat.of k))} [RightActObj (scheme k M) P]
  [RightActObj (scheme k M) P'] {π : P ⟶ Y} {π' : P' ⟶ Y}
  (hP : IsPullback (RightActObj.act (M := scheme k M) (X := P)) (fst P (scheme k M)) π π)
  (hP' : IsPullback (RightActObj.act (M := scheme k M) (X := P')) (fst P' (scheme k M)) π' π')
  {β : openOver U ⟶ P} (hβ : β ≫ π = openι U) {β' : openOver U ⟶ P'} (hβ' : β' ≫ π' = openι U)

/-- **Frames with equal rational translations** to the sections have equal transition
functions. -/
theorem framesAgree_of_ratTranslation_eq {I : Type*} {A : I → Y.left.Opens} [∀ i, Nonempty (A i)]
    {s : ∀ i, openOver (A i) ⟶ P} {s' : ∀ i, openOver (A i) ⟶ P'}
    (hs : ∀ i, s i ≫ π = openι (A i)) (hs' : ∀ i, s' i ≫ π' = openι (A i))
    (hr : ∀ i, ratTranslation hP (hs i) hβ = ratTranslation hP' (hs' i) hβ') :
    FramesAgree (G := scheme k M) s s' := by
  intro i j Z a b hab g hg
  have := nonempty_inf (A i) (A j)
  obtain ⟨c, hc, hcg⟩ := exists_ratTranslation_eq hP (hs i) (hs j)
    (inf_le_left : A i ⊓ A j ≤ A i) inf_le_right
  obtain ⟨c', hc', hcg'⟩ := exists_ratTranslation_eq hP' (hs' i) (hs' j)
    (inf_le_left : A i ⊓ A j ≤ A i) inf_le_right
  have hcc : c = c' := genericChar_injective _ (by
    rw [hcg, hcg', ← ratTranslation_mul hP (hs i) hβ (hs j),
      ← ratTranslation_mul hP' (hs' i) hβ' (hs' j), hr i, ← ratTranslation_inv hP (hs j) hβ,
      hr j, ratTranslation_inv hP' (hs' j) hβ'])
  obtain ⟨q, hq, -⟩ := openOver_lift (A i ⊓ A j) (a ≫ openι (A i)) (by
    rintro _ ⟨z, rfl⟩
    exact ⟨(a.left z).2, hab ▸ (b.left z).2⟩)
  have ha : q ≫ openIncl inf_le_left = a := openι_cancel (by rw [Category.assoc, openIncl_ι, hq])
  have hb : q ≫ openIncl inf_le_right = b :=
    openι_cancel (by rw [Category.assoc, openIncl_ι, hq, hab])
  have hgq : g = q ≫ c := by
    refine (RightActObj.existsUnique_translation hP (a ≫ s i) (b ≫ s j) ?_).unique hg ?_
    · rw [Category.assoc, hs, Category.assoc, hs, hab]
    · have h := congrArg (q ≫ ·) hc
      simpa [comp_lift_assoc, reassoc_of% ha, reassoc_of% hb] using h
  have h := congrArg (q ≫ ·) hc'
  rw [hgq, hcc]
  simpa [comp_lift_assoc, reassoc_of% ha, reassoc_of% hb] using h

/-- A frame can be moved by any point of the torus whose characters are given units. -/
theorem exists_frame_ratTranslation_eq {A A' : Y.left.Opens} [Nonempty A] [Nonempty A']
    {σ : openOver A ⟶ P} (hσ : σ ≫ π = openι A) {σ' : openOver A' ⟶ P'}
    (hσ' : σ' ≫ π' = openι A') {W : Y.left.Opens} [Nonempty W] (h : W ≤ A) (h' : W ≤ A')
    (hu : ∀ m, IsRationalUnit W
      ((ratTranslation hP' hσ' hβ' * (ratTranslation hP hσ hβ)⁻¹) m)) :
    ∃ (τ : openOver W ⟶ P) (τ' : openOver W ⟶ P') (hτ : τ ≫ π = openι W)
      (hτ' : τ' ≫ π' = openι W), ratTranslation hP hτ hβ = ratTranslation hP' hτ' hβ' := by
  obtain ⟨g, hg⟩ := exists_genericChar_eq (M := M) W
    (ratTranslation hP' hσ' hβ' * (ratTranslation hP hσ hβ)⁻¹) hu
  let τ := openIncl h ≫ σ
  let τ₀ := openIncl h' ≫ σ'
  have hτ : τ ≫ π = openι W := by rw [Category.assoc, hσ, openIncl_ι]
  have hτ₀ : τ₀ ≫ π' = openι W := by rw [Category.assoc, hσ', openIncl_ι]
  have hτ' : (lift τ₀ g ≫ RightActObj.act) ≫ π' = openι W := by
    rw [Category.assoc, hP'.w, lift_fst_assoc, hτ₀]
  have r₁ : ratTranslation hP hτ hσ = 1 := by
    rw [ratTranslation_eq hP hτ hσ le_rfl h 1, map_one]
    rw [RightActObj.act_one, ← Category.assoc, openIncl_comp]
  have r₂ : ratTranslation hP' hτ₀ hσ' = 1 := by
    rw [ratTranslation_eq hP' hτ₀ hσ' le_rfl h' 1, map_one]
    rw [RightActObj.act_one, ← Category.assoc, openIncl_comp]
  refine ⟨τ, _, hτ, hτ', ?_⟩
  rw [← ratTranslation_mul hP' hτ' hτ₀ hβ', ← ratTranslation_inv hP' hτ₀ hτ',
    ratTranslation_act hP' hτ₀ g hτ', hg, ← ratTranslation_mul hP' hτ₀ hσ' hβ', r₂,
    ← ratTranslation_mul hP hτ hσ hβ, r₁]
  refine MonoidHom.ext fun m => ?_
  simp

end Frames

variable [Module.Free ℤ M] [Module.Finite ℤ M] [IsLocallyNoetherian Y.left]

/-- **The criterion by units for inverse images**: two classes of torsors trivialised on `U` have
equal inverse images along a map when, for all local sections near each point of the image outside
`U`, the rational translations to the trivialisations differ by units near the point. -/
theorem pullbackOpen_eq_of_isRationalUnit (a b : TrivialisedTorsor (scheme k M) (openInclusion U))
    {Y' : Over (Spec (CommRingCat.of k))} (f : Y' ⟶ Y) {U' : Y'.left.Opens}
    (hU' : U' ≤ f.left ⁻¹ᵁ U)
    (h : letI := torsorActObj a.torsor; letI := torsorActObj b.torsor
      ∀ y ∈ Set.range f.left, y ∉ U → ∀ (A A' : Y.left.Opens) [Nonempty A] [Nonempty A'],
        y ∈ A → y ∈ A' → ∀ (σ : openOver A ⟶ a.torsor.tot) (hσ : σ ≫ a.torsor.proj = openι A)
          (σ' : openOver A' ⟶ b.torsor.tot) (hσ' : σ' ≫ b.torsor.proj = openι A') (m : M),
          ∃ W : Y.left.Opens, y ∈ W ∧ IsRationalUnit W
            ((ratTranslation (M := M) b.torsor.isPullback hσ' b.triv_proj *
              (ratTranslation (M := M) a.torsor.isPullback hσ a.triv_proj)⁻¹)
                (Multiplicative.ofAdd m))) :
    a.toClass.pullbackOpen f hU' = b.toClass.pullbackOpen f hU' := by
  have := a.torsor.flat
  have := a.torsor.surjective
  have := a.torsor.locallyOfFinitePresentation
  have := b.torsor.flat
  have := b.torsor.surjective
  have := b.torsor.locallyOfFinitePresentation
  let := torsorActObj a.torsor
  let := torsorActObj b.torsor
  have key : ∀ y : {y : Y.left // y ∈ Set.range f.left ∧ y ∉ U},
      ∃ (W : Y.left.Opens) (_ : Nonempty W) (σ : openOver W ⟶ a.torsor.tot)
        (σ' : openOver W ⟶ b.torsor.tot) (hσ : σ ≫ a.torsor.proj = openι W)
        (hσ' : σ' ≫ b.torsor.proj = openι W), y.1 ∈ W ∧
          ratTranslation (M := M) a.torsor.isPullback hσ a.triv_proj =
            ratTranslation (M := M) b.torsor.isPullback hσ' b.triv_proj := by
    rintro ⟨y, hyf, hy⟩
    obtain ⟨A, hyA, σ, hσ⟩ := exists_section_nhds (M := M) a.torsor.proj a.torsor.isPullback y
    obtain ⟨A', hyA', σ', hσ'⟩ := exists_section_nhds (M := M) b.torsor.proj b.torsor.isPullback y
    have : Nonempty A := ⟨⟨y, hyA⟩⟩
    have : Nonempty A' := ⟨⟨y, hyA'⟩⟩
    obtain ⟨O, hyO, hO⟩ := exists_nhds_forall_isRationalUnit
      (ratTranslation b.torsor.isPullback hσ' b.triv_proj *
        (ratTranslation a.torsor.isPullback hσ a.triv_proj)⁻¹)
      fun m => h y hyf hy A A' hyA hyA' σ hσ σ' hσ' (Multiplicative.toAdd m)
    have : Nonempty (O ⊓ (A ⊓ A') : Y.left.Opens) := ⟨⟨y, hyO, hyA, hyA'⟩⟩
    obtain ⟨τ, τ', hτ, hτ', hr⟩ := exists_frame_ratTranslation_eq a.torsor.isPullback
      b.torsor.isPullback a.triv_proj b.triv_proj hσ hσ' (W := O ⊓ (A ⊓ A'))
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
      fun m => IsRationalUnit.mono inf_le_left (@hO m)
    exact ⟨_, inferInstance, τ, τ', hτ, hτ', ⟨hyO, hyA, hyA'⟩, hr⟩
  choose W hW σ σ' hσ hσ' hmem hr using key
  let A : Option {y : Y.left // y ∈ Set.range f.left ∧ y ∉ U} → Y.left.Opens :=
    fun i => i.elim U W
  have hA : ∀ i, Nonempty (A i) := fun i => by cases i; exacts [‹Nonempty U›, hW _]
  let s : ∀ i, openOver (A i) ⟶ a.torsor.tot := fun | none => a.triv | some i => σ i
  let s' : ∀ i, openOver (A i) ⟶ b.torsor.tot := fun | none => b.triv | some i => σ' i
  have hs : ∀ i, s i ≫ a.torsor.proj = openι (A i) := fun | none => a.triv_proj | some i => hσ i
  have hs' : ∀ i, s' i ≫ b.torsor.proj = openι (A i) := fun | none => b.triv_proj | some i => hσ' i
  obtain ⟨e, he⟩ := exists_iso_pullback_of_framesAgree hs hs'
    (framesAgree_of_ratTranslation_eq a.torsor.isPullback b.torsor.isPullback a.triv_proj
      b.triv_proj hs hs' fun
        | none => (ratTranslation_self a.torsor.isPullback a.triv_proj).trans
            (ratTranslation_self b.torsor.isPullback b.triv_proj).symm
        | some i => hr i) f fun y => by
      by_cases hy : f.left y ∈ U
      exacts [⟨none, hy⟩, ⟨some ⟨_, ⟨y, rfl⟩, hy⟩, hmem _⟩]
  refine TrivialisedTorsor.toClass_eq_iff.2 ⟨e, ?_⟩
  apply (b.torsor.isPullback_pullbackFst f).hom_ext
  · exact (Category.assoc _ _ _).trans ((he none _ _ (openRestriction f hU')
      (a.pullback_triv_fst f _ _)).trans (b.pullback_triv_fst f _ _).symm)
  · rw [Category.assoc, e.hom.hom_proj]
    exact (a.pullback f _ _).triv_proj.trans (b.pullback f _ _).triv_proj.symm

/-- **The criterion by units**: two classes of torsors trivialised on `U` are equal when, for all
local sections near each point outside `U`, the rational translations to the trivialisations
differ by units near the point. -/
theorem toClass_eq_of_isRationalUnit (a b : TrivialisedTorsor (scheme k M) (openInclusion U))
    (h : letI := torsorActObj a.torsor; letI := torsorActObj b.torsor
      ∀ y ∉ U, ∀ (A A' : Y.left.Opens) [Nonempty A] [Nonempty A'], y ∈ A → y ∈ A' →
        ∀ (σ : openOver A ⟶ a.torsor.tot) (hσ : σ ≫ a.torsor.proj = openι A)
          (σ' : openOver A' ⟶ b.torsor.tot) (hσ' : σ' ≫ b.torsor.proj = openι A') (m : M),
          ∃ W : Y.left.Opens, y ∈ W ∧ IsRationalUnit W
            ((ratTranslation (M := M) b.torsor.isPullback hσ' b.triv_proj *
              (ratTranslation (M := M) a.torsor.isPullback hσ a.triv_proj)⁻¹)
                (Multiplicative.ofAdd m))) :
    a.toClass = b.toClass := by
  rw [← a.toClass.pullbackOpen_id le_rfl, ← b.toClass.pullbackOpen_id le_rfl]
  exact pullbackOpen_eq_of_isRationalUnit a b (𝟙 Y) le_rfl fun y _ => h y

end LanglandsSatake
