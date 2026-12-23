/-
An atlas of a stack with primitive coordinates of sections.
-/
import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.CommonMember
import Canon.Lemmas.FurtherProofs.BasicBundle.WordValueUnit
import Canon.Lemmas.FurtherProofs.BundleProducts.Points
import Canon.Lemmas.FurtherProofs.LineExtension.Coordinates

/-!
# An atlas with primitive coordinates

On a smooth stack with a dense open part the sections of a line bundle over this part have
coordinates without common divisors on a suitable atlas.

## Main results

* `LineExtension.exists_atlas`
-/

universe u w

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FrameCocycle StatementNotions
open AlgebraicGeometry.Scheme.Modules hiding pullback

namespace LineExtension

variable {k : Type u} [Field k] {Y : Type w} [Category.{u} Y]
  {p : Y ⥤ Over (Spec (CommRingCat.of k))} {P : ObjectProperty Y}
  {U : ∀ y, (p.obj y).left.Opens} (hU : ∀ {z y} (f : z ⟶ y), P z ↔ (p.map f).left ⁻¹ᵁ U y = ⊤)
  {N : StackModule (P.ι ⋙ p)} (hN : N.IsLineBundle) {ι : Type*} {t : ι → ∀ z, Γ(N.obj z, ⊤)}
  (ht : ∀ i, t i ∈ N.sections)

include hU ht in
/-- Functions are coordinates if they are so on an open cover. -/
theorem isCoordinates_of_openCover [p.IsFiberedInGroupoids] {a : Y}
    {b : ι → Γ((p.obj a).left, ⊤)} (h : ∀ q : (p.obj a).left, ∃ (v : Y) (n : v ⟶ a),
      IsOpenImmersion (p.map n).left ∧ q ∈ Set.range (p.map n).left ∧
        IsCoordinates t fun i ↦ (p.map n).left.appTop (b i)) : IsCoordinates t b := by
  refine fun z f i j ↦ StackModule.eq_of_openCover fun q ↦ ?_
  obtain ⟨v, n, _, hq, hv⟩ := h ((p.map f).left q)
  obtain ⟨c, l, -, hl, hql, hlr⟩ := exists_isAffine_mem (p := p) z.obj
    (U := (p.map f).left ⁻¹ᵁ (p.map n).left.opensRange) hq
  obtain ⟨m, hm⟩ := Functor.exists_lift_of_range_subset (p := p) n (l ≫ f) (by
    rintro _ ⟨r, rfl⟩
    rw [p.map_comp]
    exact hlr ⟨r, rfl⟩)
  let w : P.FullSubcategory := ⟨c, property_of_hom hU l z.property⟩
  let g : w ⟶ z := ObjectProperty.homMk l
  have hg (i : ι) : restrictSection N g (t i z) = t i w := StackModule.mem_sections_iff.1 (ht i) g
  refine ⟨w, g, hl, hql, ?_⟩
  refine (restrictSection_smul _ _ _).trans (Eq.trans ?_ (restrictSection_smul _ _ _).symm)
  have h₁ (i : ι) : (p.map l).left.appTop ((p.map f).left.appTop (b i)) =
      (p.map m).left.appTop ((p.map n).left.appTop (b i)) := by
    rw [← appTop_map_comp, ← appTop_map_comp, hm]
  have h₂ := hv w m i j
  rw [← h₁, ← h₁] at h₂
  rw [hg, hg]
  exact h₂

include hU hN ht in
/-- **An atlas with primitive coordinates.** -/
theorem exists_atlas [p.IsStackInGroupoids (Scheme.etaleTopology.over _)] [Finite ι] {I : Type u}
    {x : I → Y} (hx : IsSmoothCover p x)
    (hgen : ∀ z (q : ((P.ι ⋙ p).obj z).left), ∃ i, q ∈ nonvanishingLocus (N.obj z) (t i z))
    (hd : ∀ i, Dense (U (x i) : Set (p.obj (x i)).left)) :
    ∃ (a : Y) (b : ι → Γ((p.obj a).left, ⊤)), p.IsSchematicAt (@Smooth ⊓ @Surjective) a ∧
      Smooth (p.obj a).hom ∧ Dense (U a : Set (p.obj a).left) ∧ IsPrimitiveFamily b ∧
        IsCoordinates t b := by
  have h (j : Σ i, (p.obj (x i)).left) : ∃ (v : Y) (m : v ⟶ x j.1) (b : ι → Γ((p.obj v).left, ⊤)),
      IsOpenImmersion (p.map m).left ∧ j.2 ∈ Set.range (p.map m).left ∧ IsPrimitiveFamily b ∧
        IsCoordinates t b :=
    have := hx.smooth j.1
    exists_isCoordinates hU hN ht hgen (hd j.1) j.2
  choose v m b _ hj hb hb' using h
  have hv : IsSmoothCover p v := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun y s ↦ ?_⟩
    · have : IsZariskiLocalAtSource @Smooth :=
        HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
      exact ClassicalLanglands.isSchematicAt_of_isOpenImmersion (hx.isSchematicAt j.1) (m j)
    · have := hx.smooth j.1
      exact Over.w (p.map (m j)) ▸ inferInstance
    · obtain ⟨i, c, f, g, r, rfl⟩ := hx.exists_hom y s
      let j : Σ i, (p.obj (x i)).left := ⟨i, (p.map f).left r⟩
      obtain ⟨c', l, -, -, ⟨r, rfl⟩, hl⟩ := exists_isAffine_mem (p := p) c
        (U := (p.map f).left ⁻¹ᵁ (p.map (m j)).left.opensRange) (hj j)
      obtain ⟨l', -⟩ := Functor.exists_lift_of_range_subset (p := p) (m j) (l ≫ f) (by
        rintro _ ⟨r, rfl⟩
        rw [p.map_comp]
        exact hl ⟨r, rfl⟩)
      exact ⟨j, c', l', l ≫ g, r, by rw [p.map_comp]; rfl⟩
  obtain ⟨a, n, hn, ha, ha'⟩ := hv.exists_atlas
  choose b₀ hb₀ using fun i ↦ hn.exists_appTop_eq fun j ↦ b j i
  refine ⟨a, b₀, ha, ha', dense_iff_inter_open.2 fun O hO ⟨q, hq⟩ ↦ ?_,
    isPrimitiveFamily_of_exists fun q ↦ ?_, isCoordinates_of_openCover hU ht fun q ↦ ?_⟩
  all_goals obtain ⟨j, r, rfl⟩ := hn.exists_mem q
  · have h : Dense (U (v j) : Set (p.obj (v j)).left) := by
      rw [← preimage_part hU (m j)]
      exact (hd j.1).preimage (p.map (m j)).left.isOpenEmbedding.isOpenMap
    obtain ⟨r', hr', hr''⟩ := h.inter_open_nonempty _ (hO.preimage (p.map (n j)).left.continuous)
      ⟨r, hq⟩
    rw [← preimage_part hU (n j)] at hr''
    exact ⟨_, hr', hr''⟩
  · exact ⟨_, (p.map (n j)).left, hn.isOpenImmersion j, ⟨r, rfl⟩, by simpa only [hb₀] using hb j⟩
  · exact ⟨v j, n j, hn.isOpenImmersion j, ⟨r, rfl⟩, by simpa only [hb₀] using hb' j⟩

end LineExtension
