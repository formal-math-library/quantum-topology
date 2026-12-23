/-
Diffeomorphisms that reverse the orientation act on the transitive systems of families of circles.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.MirroredHoms
import Canon.Lemmas.FurtherProofs.FloerNaturality.MovedSystems.Proofs.MovedSystem

/-!
# Mirrors and transitive systems

Let a diffeomorphism of the surface of a diagram, which reverses the orientation and preserves the
basepoints, carry the families of circles of one transitive system to those of another one, the
lower circles to upper ones and conversely.  Then the relabelling of the generators commutes with
the identifications of the two systems.  So the diffeomorphism gives an isomorphism of the complex
of every vertex of the first system with that of every vertex of the second one.

## Main definitions

* `FurtherProofs.FloerNaturality.SurfaceMirror.Carries`: one system is carried to another one.
* `FurtherProofs.FloerNaturality.MirroredPath`: a path for a vertex and its conjugate for the
  image.
* `FurtherProofs.FloerNaturality.mirrorIso`: the isomorphisms.

## Main results

* `FurtherProofs.FloerNaturality.mirrorIso_source`: the generators are carried to their images.
* `FurtherProofs.FloerNaturality.vertexIso_mirrorIso`,
  `FurtherProofs.FloerNaturality.mirrorIso_vertexIso`: the isomorphisms are natural.
* `FurtherProofs.FloerNaturality.mirrorIso_moveIso`,
  `FurtherProofs.FloerNaturality.moveIso_mirrorIso`: mirrors and diffeomorphisms that preserve the
  orientation.
-/

open CategoryTheory Set Function HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
  FurtherTheory.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open FloerAnalysis.SymFamily (symmetricHomeomorph)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The conjugate of the conjugate of a surface is the surface. -/
theorem chartedSpace_conjSurface_conjSurface (S : Type) [TopologicalSpace S]
    [A : ChartedSpace ℂ S] :
    (inferInstanceAs (ChartedSpace ℂ (ConjSurface (ConjSurface S))) : ChartedSpace ℂ S) = A := by
  have h : ∀ c : OpenPartialHomeomorph S ℂ, (c ≫ₕ conjChart) ≫ₕ conjChart = c := fun c =>
    OpenPartialHomeomorph.ext _ _ (fun x => Complex.conj_conj _)
      (fun z => congrArg c.symm (Complex.conj_conj z)) (by ext x; simp [conjChart])
  have key : ∀ {a a' : Set (OpenPartialHomeomorph S ℂ)} {f f' : S → OpenPartialHomeomorph S ℂ}
      (h₁ h₂ h₁' h₂'), a = a' → f = f' →
        (⟨a, f, h₁, h₂⟩ : ChartedSpace ℂ S) = ⟨a', f', h₁', h₂'⟩ := by
    rintro a _ f _ _ _ _ _ rfl rfl
    rfl
  exact key _ _ A.mem_chart_source A.chart_mem_atlas ((image_image _ _ _).trans
    ((image_congr fun c _ => h c).trans (image_id' _))) (funext fun p => h _)

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {ρ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'}

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- The inverse reverses the orientation. -/
theorem det_mfderiv_symm_neg
    (hρ : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ p : ℂ →L[ℝ] ℂ).det < 0) (q : S') :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ.symm q : ℂ →L[ℝ] ℂ).det < 0 := by
  have h := det_mfderiv_comp (g := ρ) (f := ρ.symm) (x := q)
    ((ρ.contMDiff _).mdifferentiableAt (by simp)) ((ρ.symm.contMDiff _).mdifferentiableAt (by simp))
  have hid : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ρ ∘ ρ.symm) q : ℂ →L[ℝ] ℂ).det = 1 := by
    rw [show ρ ∘ ρ.symm = id from funext ρ.apply_symm_apply, mfderiv_id]
    exact LinearMap.det_id
  exact neg_of_mul_pos_right (one_pos.trans_eq (hid.symm.trans h)) (hρ _).le

omit [RiemannSurface S] [Nonempty S] [RiemannSurface S'] [Nonempty S'] in
/-- A marked surface, mirrored twice. -/
theorem mirrorMarked_mirrorMarked
    (hρ : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ p : ℂ →L[ℝ] ℂ).det < 0) (Y : MarkedSurface S') :
    mirrorMarked ρ.symm (det_mfderiv_symm_neg hρ) (mirrorMarked ρ hρ Y) = Y := by
  have key : ∀ (A : ChartedSpace ℂ Y.Carrier) (_ : A = Y.chartedSpace)
      (R : @RiemannSurface Y.Carrier _ A)
      (μ : @Diffeomorph ℝ _ ℂ _ _ ℂ _ _ ℂ _ ℂ _ 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) S' _ _ Y.Carrier _ A ∞)
      (_ : ∀ p, μ p = Y.map p) (h),
      (@MarkedSurface.mk S' _ _ Y.Carrier _ A R μ h : MarkedSurface S') = Y := by
    rintro _ rfl _ μ hμ _
    obtain rfl : μ = Y.map := Diffeomorph.ext hμ
    rfl
  exact key _ (chartedSpace_conjSurface_conjSurface Y.Carrier) _ _
    (fun p => congrArg Y.map (ρ.apply_symm_apply p)) _

/-- The generators of the image of a diagram. -/
def mirrorPoint (D : PointedDiagram) (ρ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (hρ : ∀ p, (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ρ p : ℂ →L[ℝ] ℂ).det < 0) :
    D.Generator ≃ (mirrorDiagram D ρ hρ).Generator :=
  (symmetricHomeomorph ρ).toEquiv.subtypeEquiv fun x => by
    show _ ↔ symmetricHomeomorph ρ x ∈ torus (range ∘ fun k => ρ ∘ D.upper k) ∩
      torus (range ∘ fun k => ρ ∘ D.lower k)
    rw [torus_image_symmetricHomeomorph, torus_image_symmetricHomeomorph,
      ← image_inter (symmetricHomeomorph ρ).injective,
      (symmetricHomeomorph ρ).injective.mem_set_image]
    exact and_comm

namespace SurfaceMirror

variable {E : PointedDiagram} (X : SurfaceMirror E)

/-- The image of circles of a diagram. -/
theorem isDiagramFamily {c : CircleFamily E} (h : IsDiagramFamily E c) :
    IsDiagramFamily E (X.family c) where
  isSmoothEmbedding i := isSmoothEmbedding_comp_surfaceDiffeomorph X.map (h.isSmoothEmbedding i)
  disjoint i j hij := by
    simpa only [range_comp] using (disjoint_image_iff (f := ⇑X.map) X.map.injective).2
      (h.disjoint hij)
  w_notMem k hk := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hk
    obtain ⟨t, ht⟩ := hi
    exact h.w_notMem k (mem_iUnion.2 ⟨i, t, X.map.injective (ht.trans (congrFun X.comp_w k).symm)⟩)
  component p hp := by
    have := E.existsUnique_pushforward X.map h.component p hp
    rwa [X.comp_w] at this

/-- The images of two families that cross. -/
theorem crosses {a b : CircleFamily E} (ha : IsDiagramFamily E a) (hb : IsDiagramFamily E b)
    (hx : CurveFamily.Crosses a b) : CurveFamily.Crosses (X.family b) (X.family a) :=
  (mirrorDiagram (withCircles ha hb hx) X.map X.det_neg).transverse

/-- Each marked surface is, with the opposite complex structure, marked by the diffeomorphism first,
in one way. -/
theorem bijective_marked : Bijective X.marked :=
  bijective_iff_has_inverse.2 ⟨_, mirrorMarked_mirrorMarked X.det_neg,
    mirrorMarked_mirrorMarked (ρ := X.map.symm) (det_mfderiv_symm_neg X.det_neg)⟩

variable (m : Fin E.k) (S : TupleSystem E)
  (Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop)
  (a₀ b₀ : CircleFamily E) (S' : TupleSystem E)
  (Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop)
  (a₀' b₀' : CircleFamily E)

/-- The diffeomorphism carries the families related to `a₀` and `b₀`, their settings and their
tuples to those for `b₀'` and `a₀'`. -/
structure Carries : Prop where
  /-- The lower circles. -/
  lower : ∀ {a}, AreEquivalentFamilies (E.w m) a₀ a → AreEquivalentFamilies (E.w m) b₀' (X.family a)
  /-- The upper circles. -/
  upper : ∀ {b}, AreEquivalentFamilies (E.w m) b₀ b → AreEquivalentFamilies (E.w m) a₀' (X.family b)
  /-- The settings. -/
  setting : ∀ {N f} {c : Fin N → CircleFamily E} {T T'}, Q f c T T' →
    Q' f (fun i => X.family (c i)) T' T
  /-- The tuples of points. -/
  mem_iff : ∀ {a b}, IsDiagramFamily E a → IsDiagramFamily E b → CurveFamily.Crosses a b →
    AreEquivalentFamilies (E.w m) a₀ a → AreEquivalentFamilies (E.w m) b₀ b →
      ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b),
        symmetricHomeomorph X.map x ∈ S' (X.family b) (X.family a) ↔ x ∈ S a b

end SurfaceMirror

variable {E : PointedDiagram} {X : SurfaceMirror E} {m : Fin E.k} {f : Flavour} {S : TupleSystem E}
  {Q : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀ b₀ : CircleFamily E} {S' : TupleSystem E}
  {Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀' b₀' : CircleFamily E} [Fact (1 ≤ (3 : ℝ≥0∞))]

variable (hX : X.Carries m S Q a₀ b₀ S' Q' a₀' b₀') (hQ' : IsSidedClass m S' Q')
  (v : CircleVertex m f S Q a₀ b₀)

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hX hQ' in
/-- The images of the two families of a setting. -/
theorem SurfaceMirror.Carries.setting_pair {a b : CircleFamily E} (h : Q f ![a, b] {0} {1}) :
    Q' f ![X.family b, X.family a] {0} {1} := by
  have h := hQ'.comp (e := ![1, 0]) (T₁ := {0}) (T₁' := {1}) (hX.setting h) (by decide) le_rfl
    (by simp) (by simp)
  rwa [show (fun i => X.family (![a, b] i)) ∘ ![1, 0] = ![X.family b, X.family a]
    from funext fun i => by fin_cases i <;> rfl] at h

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
include hX hQ' in
/-- The images of the three families of a setting. -/
theorem SurfaceMirror.Carries.setting_triple {a b c : CircleFamily E} {T T' T₁ T₁'}
    (h : Q f ![a, b, c] T T') (h₁ : ∀ i ∈ T₁, ![2, 1, 0] i ∈ T')
    (h₁' : ∀ i ∈ T₁', ![2, 1, 0] i ∈ T) :
    Q' f ![X.family c, X.family b, X.family a] T₁ T₁' := by
  have h := hQ'.comp (e := ![2, 1, 0]) (hX.setting h) (by decide) (by decide) h₁ h₁'
  rwa [show (fun i => X.family (![a, b, c] i)) ∘ ![2, 1, 0] = ![X.family c, X.family b, X.family a]
    from funext fun i => by fin_cases i <;> rfl] at h

/-- The generators of a vertex and those of its image. -/
def SurfaceMirror.Carries.equiv :
    {x : (withCircles v.isLower v.isUpper v.crosses).Generator | x.1 ∈ S v.lower v.upper} ≃
    {x : (withCircles (X.isDiagramFamily v.isUpper) (X.isDiagramFamily v.isLower)
      (X.crosses v.isLower v.isUpper v.crosses)).Generator |
        x.1 ∈ S' (X.family v.upper) (X.family v.lower)} :=
  (mirrorPoint (withCircles v.isLower v.isUpper v.crosses) X.map X.det_neg).subtypeEquiv fun x =>
    (hX.mem_iff v.isLower v.isUpper v.crosses v.related_lower v.related_upper x.1 x.2).symm

/-- A path over a marked surface for the images of the circles of the vertex `v`, and its conjugate
for these circles. -/
structure MirroredPath (X : SurfaceMirror E) (S' : TupleSystem E)
    (v : CircleVertex m f S Q a₀ b₀) where
  /-- The marked surface. -/
  surface : MarkedSurface E.Surface
  /-- The path for the images. -/
  image : CirclePath S' (X.isDiagramFamily v.isUpper) (X.isDiagramFamily v.isLower)
    (X.crosses v.isLower v.isUpper v.crosses) surface
  /-- The path. -/
  path : CirclePath S v.isLower v.isUpper v.crosses (X.marked surface)
  path_eq : path.2.1 = (conjStructures image.2.1 :)

namespace MirroredPath

variable {v} (M : MirroredPath X S' v)

/-- The vertex with this path. -/
abbrev source : CircleVertex m f S Q a₀ b₀ :=
  { v with surface := X.marked M.surface, path := M.path }

/-- The image vertex. -/
abbrev target : CircleVertex m f S' Q' a₀' b₀' where
  lower := X.family v.upper
  upper := X.family v.lower
  isLower := X.isDiagramFamily v.isUpper
  isUpper := X.isDiagramFamily v.isLower
  crosses := X.crosses v.isLower v.isUpper v.crosses
  related_lower := hX.upper v.related_upper
  related_upper := hX.lower v.related_lower
  isSetting := hX.setting_pair hQ' v.isSetting
  surface := M.surface
  path := M.image

/-- The morphism from the complex of the vertex to that of its image. -/
def hom : M.source.complex ⟶ (M.target hX hQ').complex :=
  mirrorHom (S' := S') (e := hX.equiv v) X.det_neg rfl X.comp_w m f (fun _ => rfl) M.path_eq

include hX in
variable (v) in
/-- There are paths over all marked surfaces. -/
theorem exists_surface_eq (Y : MarkedSurface E.Surface) :
    ∃ M : MirroredPath X S' v, X.marked M.surface = Y := by
  obtain ⟨Y, rfl⟩ := X.bijective_marked.2 Y
  obtain ⟨r'⟩ : Nonempty (CirclePath S' (X.isDiagramFamily v.isUpper) (X.isDiagramFamily v.isLower)
    (X.crosses v.isLower v.isUpper v.crosses) Y) := nonempty_pathDatum _ _
  obtain ⟨r, hr⟩ := exists_circlePath_conj (S' := S') X.det_neg rfl X.comp_w (e := hX.equiv v)
    (fun _ => rfl) r'
  exact ⟨⟨Y, r', r, hr⟩, rfl⟩

end MirroredPath

section Naturality

variable (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀) (hR' : HasReferences m Q' a₀' b₀')

section Squares

omit [Fact (1 ≤ (3 : ℝ≥0∞))]

variable {C : Type*} [Category C] {A A' A'' B B' B'' V V' V'' : C}

/-- A product of morphisms, with other brackets. -/
private theorem assoc_three (a : A ⟶ B) (b : B ⟶ V) (c : V ⟶ A') (d : A' ⟶ B') :
    a ≫ b ≫ c ≫ d = (a ≫ b ≫ c) ≫ d := by
  rw [Category.assoc, Category.assoc]

/-- One naturality square after another. -/
private theorem mirrored_comp {i : A ⟶ V} {g : V ⟶ V'} {j : V' ⟶ A'} {j' : A' ⟶ V'}
    (hj : j ≫ j' = 𝟙 _) {h : V' ⟶ V''} {l : V'' ⟶ A''} {x : A ⟶ B} {x' : A' ⟶ B'} {x'' : A'' ⟶ B''}
    {t : B ⟶ B'} {t' : B' ⟶ B''} (h₁ : i ≫ g ≫ j ≫ x' = x ≫ t)
    (h₂ : j' ≫ h ≫ l ≫ x'' = x' ≫ t') : i ≫ (g ≫ h) ≫ l ≫ x'' = x ≫ t ≫ t' := by
  rw [← reassoc_of% h₁, ← h₂, reassoc_of% hj, Category.assoc]

/-- A naturality square, run backwards. -/
private theorem mirrored_inv {i : A ⟶ V} {g : V ≅ V'} {j : V' ⟶ A'} {i' : V ⟶ A} {j' : A' ⟶ V'}
    (hi : i' ≫ i = 𝟙 _) (hj : j' ≫ j = 𝟙 _) {x : A ⟶ B} {x' : A' ⟶ B'} {t : B ⟶ B'} {t' : B' ⟶ B}
    (ht : t ≫ t' = 𝟙 _) (h : i ≫ g.hom ≫ j ≫ x' = x ≫ t) : j' ≫ g.inv ≫ i' ≫ x = x' ≫ t' := by
  have hx : x = i ≫ g.hom ≫ j ≫ x' ≫ t' := by
    rw [← Category.comp_id x, ← ht, ← reassoc_of% h]
  rw [hx, reassoc_of% hi, g.inv_hom_id_assoc, reassoc_of% hj]

end Squares

/-- The morphisms that the diffeomorphism carries to the identifications. -/
theorem isEdgeRelation_mirrored : IsEdgeRelation fun v v' : CircleVertex m f S Q a₀ b₀ =>
    fun g : v.complex ⟶ v'.complex => ∀ (M : MirroredPath X S' v) (M' : MirroredPath X S' v'),
      X.marked M.surface = v.surface → X.marked M'.surface = v'.surface →
        (vertexIso hQ hR M.source v).hom ≫ g ≫ (vertexIso hQ hR v' M'.source).hom ≫
            M'.hom hX hQ' =
          M.hom hX hQ' ≫ (vertexIso hQ' hR' (M.target hX hQ') (M'.target hX hQ')).hom where
  upper := by
    rintro ⟨a, b, ha, hb, hx₀, ra, rb, hab, Y, r⟩ c hc hx hc₀ hs q h h' ⟨Y₁, r₁', r₁, e₁⟩
      ⟨Y₂, q₁', q₁, e₂⟩ hM hM'
    obtain rfl : X.marked Y₁ = Y := hM
    obtain rfl : Y₂ = Y₁ := X.bijective_marked.1 hM'
    let v : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hx₀, ra, rb, hab, X.marked Y₂, r⟩
    let w : CircleVertex m f S Q a₀ b₀ := ⟨a, c, ha, hc, hx, ra, hc₀, hs, X.marked Y₂, q⟩
    let M : MirroredPath X S' v := ⟨Y₂, r₁', r₁, e₁⟩
    let M' : MirroredPath X S' w := ⟨Y₂, q₁', q₁, e₂⟩
    have hs' := hX.setting_triple hQ' (T₁ := {0, 1}) (T₁' := {2}) h' (by simp) (by simp)
    have h₁ := vertexIso_eq_pathIso hQ hR M.source r (hk := h.choose_spec.one)
      (hS := h.isDiscSetting (i := 0) (j := 1) (ha := ha) (hb := hb) (by simp) (by simp))
    have h₂ := vertexIso_eq_pathIso hQ hR w q₁ (hk := h.choose_spec.one)
      (hS := h.isDiscSetting (i := 0) (j := 2) (ha := ha) (hb := hc) (by simp) (by simp))
    have h₃ := (isEdgeRelation_vertexIso hQ' hR').lower (M.target hX hQ')
      (hs := (M'.target hX hQ').isSetting) (hc := X.isDiagramFamily hc)
      (hc₀ := hX.upper hc₀) q₁' (hQ'.isSided hs') hs'
    have key := upperHom_comp_mirrorHom X.det_neg rfl X.comp_w
      (e' := hX.equiv w) (fun _ => rfl) e₂ h (hQ'.isSided hs') (e := hX.equiv v) (fun _ => rfl) e₁
    refine (congrArg₂ (fun s t => s ≫ upperHom h r q ≫ t ≫ M'.hom hX hQ') h₁ h₂).trans
      (Eq.trans ?_ (key.trans (congrArg (M.hom hX hQ' ≫ ·) h₃.symm)))
    rw [← upperHom_comp_pathIso h r₁ q q₁, ← pathIso_comp_upperHom h r₁ r q]
    exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
  lower := by
    rintro ⟨a, b, ha, hb, hx₀, ra, rb, hab, Y, r⟩ c hc hx hc₀ hs q h h' ⟨Y₁, r₁', r₁, e₁⟩
      ⟨Y₂, q₁', q₁, e₂⟩ hM hM'
    obtain rfl : X.marked Y₁ = Y := hM
    obtain rfl : Y₂ = Y₁ := X.bijective_marked.1 hM'
    let v : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hx₀, ra, rb, hab, X.marked Y₂, r⟩
    let w : CircleVertex m f S Q a₀ b₀ := ⟨c, b, hc, hb, hx, hc₀, rb, hs, X.marked Y₂, q⟩
    let M : MirroredPath X S' v := ⟨Y₂, r₁', r₁, e₁⟩
    let M' : MirroredPath X S' w := ⟨Y₂, q₁', q₁, e₂⟩
    have hs' := hX.setting_triple hQ' (T₁ := {0}) (T₁' := {1, 2}) h' (by simp) (by simp)
    have h₁ := vertexIso_eq_pathIso hQ hR M.source r (hk := h.choose_spec.one)
      (hS := h.isDiscSetting (i := 1) (j := 2) (ha := ha) (hb := hb) (by simp) (by simp))
    have h₂ := vertexIso_eq_pathIso hQ hR w q₁ (hk := h.choose_spec.one)
      (hS := h.isDiscSetting (i := 0) (j := 2) (ha := hc) (hb := hb) (by simp) (by simp))
    have h₃ := (isEdgeRelation_vertexIso hQ' hR').upper (M.target hX hQ')
      (hs := (M'.target hX hQ').isSetting) (hc := X.isDiagramFamily hc)
      (hc₀ := hX.lower hc₀) q₁' (hQ'.isSided hs') hs'
    have key := lowerHom_comp_mirrorHom X.det_neg rfl X.comp_w
      (e' := hX.equiv w) (fun _ => rfl) e₂ h (hQ'.isSided hs') (e := hX.equiv v) (fun _ => rfl) e₁
    refine (congrArg₂ (fun s t => s ≫ lowerHom h r q ≫ t ≫ M'.hom hX hQ') h₁ h₂).trans
      (Eq.trans ?_ (key.trans (congrArg (M.hom hX hQ' ≫ ·) h₃.symm)))
    rw [← lowerHom_comp_pathIso h r₁ q q₁, ← pathIso_comp_lowerHom h r₁ r q]
    exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm
  transport := by
    rintro ⟨a, b, ha, hb, hx₀, ra, rb, hab, Y, r⟩ Z q hk hS hord h ⟨Y₁, r₁', r₁, e₁⟩
      ⟨Y₂, q₁', q₁, e₂⟩ hM hM'
    obtain rfl : X.marked Y₁ = Y := hM
    obtain rfl : X.marked Y₂ = Z := hM'
    let v : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hx₀, ra, rb, hab, X.marked Y₁, r⟩
    let w : CircleVertex m f S Q a₀ b₀ := ⟨a, b, ha, hb, hx₀, ra, rb, hab, X.marked Y₂, q⟩
    let M : MirroredPath X S' v := ⟨Y₁, r₁', r₁, e₁⟩
    let M' : MirroredPath X S' w := ⟨Y₂, q₁', q₁, e₂⟩
    have hs' := hX.setting_pair hQ' h
    have H := (hQ'.isSided hs').isStrong (i := 0) (j := 1) (ha := X.isDiagramFamily hb)
      (hb := X.isDiagramFamily ha) (hx := X.crosses ha hb hx₀) (by simp) (by simp)
    have h₁ := (isEdgeRelation_vertexIso hQ hR).transport M.source r (hk := hk) (hS := hS)
      (hord := hord) h
    have h₂ := (isEdgeRelation_vertexIso hQ hR).transport w q₁ (hk := hk) (hS := hS)
      (hord := hord) h
    have h₃ := (isEdgeRelation_vertexIso hQ' hR').transport (M.target hX hQ') q₁' (hk := hk)
      (hS := H.1) (hord := H.2) hs'
    have key := transport_comp_mirrorHom X.det_neg rfl X.comp_w (m := m) (f := f)
      (e := hX.equiv v) (fun _ => rfl) e₁ e₂ (hk := hk) (hS := hS) (hord := hord) (hS' := H.1)
      (hord' := H.2)
    refine (congrArg₂ (fun s t => s ≫
      (transport (D := withCircles ha hb hx₀) m f hk hS hord r q).hom ≫ t ≫ M'.hom hX hQ')
      h₁ h₂).trans (Eq.trans ?_ (key.trans (congrArg (M.hom hX hQ' ≫ ·) h₃.symm)))
    rw [← transport_trans (D := withCircles ha hb hx₀) m f hk hS hord r₁ r q₁,
      ← transport_trans (D := withCircles ha hb hx₀) m f hk hS hord r q q₁]
    exact assoc_three _ _ _ _
  comp {v v' v''} g h hg hh M M'' hM hM'' := by
    obtain ⟨M', hM'⟩ := MirroredPath.exists_surface_eq hX (v := v') v'.surface
    have e : (vertexIso hQ hR v' M'.source).hom ≫ (vertexIso hQ hR M'.source v').hom = 𝟙 _ :=
      (vertexIso_comp hQ hR _ _ _).trans (congrArg Iso.hom (vertexIso_self hQ hR v'))
    rw [← vertexIso_comp hQ' hR' (M.target hX hQ') (M'.target hX hQ') (M''.target hX hQ')]
    exact mirrored_comp e (hg M M' hM hM') (hh M' M'' hM' hM'')
  inv {v v'} g hg M M' hM hM' := by
    have h := hg M' M hM' hM
    have e : (vertexIso hQ hR v M'.source).hom ≫ (vertexIso hQ hR M'.source v).hom = 𝟙 _ :=
      (vertexIso_comp hQ hR _ _ _).trans (congrArg Iso.hom (vertexIso_self hQ hR v))
    have e' : (vertexIso hQ hR M.source v').hom ≫ (vertexIso hQ hR v' M.source).hom = 𝟙 _ :=
      (vertexIso_comp hQ hR _ _ _).trans (congrArg Iso.hom (vertexIso_self hQ hR M.source))
    have e'' : (vertexIso hQ' hR' (M'.target hX hQ') (M.target hX hQ')).hom ≫
        (vertexIso hQ' hR' (M.target hX hQ') (M'.target hX hQ')).hom = 𝟙 _ :=
      (vertexIso_comp hQ' hR' _ _ _).trans
        (congrArg Iso.hom (vertexIso_self hQ' hR' (M'.target hX hQ')))
    exact mirrored_inv e e' e'' h

/-- **The identifications are natural.** -/
theorem vertexIso_comp_mirrored {v v' : CircleVertex m f S Q a₀ b₀} (M : MirroredPath X S' v)
    (M' : MirroredPath X S' v') :
    (vertexIso hQ hR M.source M'.source).hom ≫ M'.hom hX hQ' =
      M.hom hX hQ' ≫ (vertexIso hQ' hR' (M.target hX hQ') (M'.target hX hQ')).hom := by
  have h := (isEdgeRelation_mirrored hX hQ' hQ hR hR').vertexIso hQ hR M.source M'.source
    ⟨M.surface, M.image, M.path, M.path_eq⟩ ⟨M'.surface, M'.image, M'.path, M'.path_eq⟩ rfl rfl
  have e : ∀ v : CircleVertex m f S Q a₀ b₀, (vertexIso hQ hR v v).hom = 𝟙 _ := fun v =>
    congrArg Iso.hom (vertexIso_self hQ hR v)
  refine Eq.trans ?_ h
  refine Eq.trans ?_ (congrArg₂ (fun s t => s ≫ (vertexIso hQ hR M.source M'.source).hom ≫ t ≫
    M'.hom hX hQ') (e M.source) (e M'.source)).symm
  exact (congrArg ((vertexIso hQ hR M.source M'.source).hom ≫ ·) (Category.id_comp _).symm).trans
    (Category.id_comp _).symm

/-- The isomorphism of the complex of the vertex with that of its image. -/
def MirroredPath.iso (M : MirroredPath X S' v) : M.source.complex ≅ (M.target hX hQ').complex :=
  VariableComplex.isoOfBijective (isEquivariantChainMap_mirrorHom X.det_neg rfl
    X.comp_w (e := hX.equiv v) (fun _ => rfl) M.path_eq) (bijective_relabel _)

/-- **The isomorphism of a mirror**, from the complex of a vertex of a system to that of a vertex of
the system to which the diffeomorphism carries it. -/
def mirrorIso (v : CircleVertex m f S Q a₀ b₀) (v' : CircleVertex m f S' Q' a₀' b₀') :
    v.complex ≅ v'.complex :=
  let M := (MirroredPath.exists_surface_eq hX (v := v) v.surface).choose
  vertexIso hQ hR v M.source ≪≫ M.iso hX hQ' ≪≫ vertexIso hQ' hR' (M.target hX hQ') v'

/-- **The isomorphism of a mirror** can be read with every vertex. -/
theorem mirrorIso_eq (v : CircleVertex m f S Q a₀ b₀) (v' : CircleVertex m f S' Q' a₀' b₀')
    {u : CircleVertex m f S Q a₀ b₀} (M : MirroredPath X S' u) : mirrorIso hX hQ' hQ hR hR' v v' =
      vertexIso hQ hR v M.source ≪≫ M.iso hX hQ' ≪≫ vertexIso hQ' hR' (M.target hX hQ') v' := by
  let M' := (MirroredPath.exists_surface_eq hX (v := v) v.surface).choose
  have h := vertexIso_comp_mirrored hX hQ' hQ hR hR' M' M
  refine Iso.ext ?_
  change (vertexIso hQ hR v M'.source).hom ≫ M'.hom hX hQ' ≫
      (vertexIso hQ' hR' (M'.target hX hQ') v').hom =
    (vertexIso hQ hR v M.source).hom ≫ M.hom hX hQ' ≫ (vertexIso hQ' hR' (M.target hX hQ') v').hom
  rw [← vertexIso_comp hQ hR v M'.source M.source, ← vertexIso_comp hQ' hR' (M'.target hX hQ')
    (M.target hX hQ') v', Category.assoc, ← reassoc_of% h]

/-- **The isomorphism of a mirror** carries the generators of a path to their images. -/
theorem mirrorIso_source (M : MirroredPath X S' v) :
    mirrorIso hX hQ' hQ hR hR' M.source (M.target hX hQ') = M.iso hX hQ' := by
  rw [mirrorIso_eq hX hQ' hQ hR hR' _ _ M, vertexIso_self, vertexIso_self]
  exact (Iso.refl_trans _).trans (Iso.trans_refl _)

/-- The isomorphisms are natural. -/
theorem vertexIso_mirrorIso (u v : CircleVertex m f S Q a₀ b₀)
    (v' : CircleVertex m f S' Q' a₀' b₀') :
    vertexIso hQ hR u v ≪≫ mirrorIso hX hQ' hQ hR hR' v v' = mirrorIso hX hQ' hQ hR hR' u v' := by
  obtain ⟨M, -⟩ := MirroredPath.exists_surface_eq hX (v := v) v.surface
  rw [mirrorIso_eq hX hQ' hQ hR hR' v v' M, mirrorIso_eq hX hQ' hQ hR hR' u v' M, ← Iso.trans_assoc,
    vertexIso_trans]

/-- The isomorphisms are natural. -/
theorem mirrorIso_vertexIso (v : CircleVertex m f S Q a₀ b₀)
    (v' u' : CircleVertex m f S' Q' a₀' b₀') :
    mirrorIso hX hQ' hQ hR hR' v v' ≪≫ vertexIso hQ' hR' v' u' =
      mirrorIso hX hQ' hQ hR hR' v u' := by
  obtain ⟨M, -⟩ := MirroredPath.exists_surface_eq hX (v := v) v.surface
  rw [mirrorIso_eq hX hQ' hQ hR hR' v v' M, mirrorIso_eq hX hQ' hQ hR hR' v u' M, Iso.trans_assoc,
    Iso.trans_assoc, vertexIso_trans]

end Naturality

section Product

omit [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The tuples of points are carried one after the other. -/
theorem symmetricHomeomorph_comp (g h : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface)
    (x : SymmetricProductSpace E.Surface E.d) :
    symmetricHomeomorph (g.trans h) x = symmetricHomeomorph h (symmetricHomeomorph g x) := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact (SymFamily.symmetricMap_mk _ p).trans ((congrArg (SymFamily.symmetricMap h)
    (SymFamily.symmetricMap_mk g p)).trans (SymFamily.symmetricMap_mk h _)).symm

/-- A mirror, followed by a diffeomorphism that preserves the orientation. -/
def SurfaceMirror.trans (X : SurfaceMirror E) (Y : SurfaceMotion E) : SurfaceMirror E where
  map := X.map.trans Y.map
  det_neg p := (det_mfderiv_comp (g := Y.map) (f := X.map) (x := p)
    ((Y.map.contMDiff _).mdifferentiableAt (by simp))
    ((X.map.contMDiff _).mdifferentiableAt (by simp))).trans_lt
      (mul_neg_of_pos_of_neg (Y.isOrientationPreservingOn _ (mem_univ _)) (X.det_neg p))
  comp_w := (congrArg (Y.map ∘ ·) X.comp_w).trans Y.comp_w

/-- A diffeomorphism that preserves the orientation, followed by a mirror. -/
def SurfaceMotion.transMirror (Y : SurfaceMotion E) (X : SurfaceMirror E) : SurfaceMirror E where
  map := Y.map.trans X.map
  det_neg p := (det_mfderiv_comp (g := X.map) (f := Y.map) (x := p)
    ((X.map.contMDiff _).mdifferentiableAt (by simp))
    ((Y.map.contMDiff _).mdifferentiableAt (by simp))).trans_lt
      (mul_neg_of_neg_of_pos (X.det_neg _) (Y.isOrientationPreservingOn p (mem_univ _)))
  comp_w := (congrArg (X.map ∘ ·) Y.comp_w).trans X.comp_w

variable {Y : SurfaceMotion E} {S'' : TupleSystem E}
  {Q'' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
  {a₀'' b₀'' : CircleFamily E}

/-- A mirror, followed by a diffeomorphism, carries the first system to the third. -/
theorem SurfaceMirror.Carries.trans (hX : X.Carries m S Q a₀ b₀ S' Q' a₀' b₀')
    (hY : Y.Carries m S' Q' a₀' b₀' S'' Q'' a₀'' b₀'') :
    (X.trans Y).Carries m S Q a₀ b₀ S'' Q'' a₀'' b₀'' where
  lower h := hY.upper (hX.lower h)
  upper h := hY.lower (hX.upper h)
  setting h := hY.setting (hX.setting h)
  mem_iff {a b} h₁ h₂ h₃ ha hb x hx := by
    refine Iff.trans (iff_of_eq (congrArg (· ∈ S'' _ _) (symmetricHomeomorph_comp _ _ x))) ?_
    exact (hY.mem_iff (X.isDiagramFamily h₂) (X.isDiagramFamily h₁) (X.crosses h₁ h₂ h₃)
      (hX.upper hb) (hX.lower ha) _ ⟨symmetricHomeomorph_mem_torus X.map hx.2,
        symmetricHomeomorph_mem_torus X.map hx.1⟩).trans (hX.mem_iff h₁ h₂ h₃ ha hb x hx)

/-- A diffeomorphism, followed by a mirror, carries the first system to the third. -/
theorem SurfaceMotion.Carries.transMirror (hY : Y.Carries m S Q a₀ b₀ S' Q' a₀' b₀')
    (hX : X.Carries m S' Q' a₀' b₀' S'' Q'' a₀'' b₀'') :
    (Y.transMirror X).Carries m S Q a₀ b₀ S'' Q'' a₀'' b₀'' where
  lower h := hX.lower (hY.lower h)
  upper h := hX.upper (hY.upper h)
  setting h := hX.setting (hY.setting h)
  mem_iff {a b} h₁ h₂ h₃ ha hb x hx := by
    refine Iff.trans (iff_of_eq (congrArg (· ∈ S'' _ _) (symmetricHomeomorph_comp _ _ x))) ?_
    exact (hX.mem_iff (Y.isDiagramFamily h₁) (Y.isDiagramFamily h₂) (Y.crosses h₁ h₂ h₃)
      (hY.lower ha) (hY.upper hb) _ ⟨symmetricHomeomorph_mem_torus Y.map hx.1,
        symmetricHomeomorph_mem_torus Y.map hx.2⟩).trans (hY.mem_iff h₁ h₂ h₃ ha hb x hx)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The composite of two maps that are read with other objects. -/
private theorem mirrored_trans {C : Type*} [Category C] {A B B' B'' V V' : C} {i : A ⟶ B}
    {x : B ⟶ B'} {j : B' ⟶ V} {j' : V ⟶ B'} {x' : B' ⟶ B''} {k : B'' ⟶ V'} (hj : j ≫ j' = 𝟙 _)
    {y : B ⟶ B''} (hy : x ≫ x' = y) : (i ≫ x ≫ j) ≫ j' ≫ x' ≫ k = i ≫ y ≫ k := by
  rw [← hy, Category.assoc, Category.assoc, Category.assoc, reassoc_of% hj]

/-- **A mirror, followed by a diffeomorphism** that preserves the orientation. -/
theorem mirrorIso_moveIso (hX : X.Carries m S Q a₀ b₀ S' Q' a₀' b₀')
    (hY : Y.Carries m S' Q' a₀' b₀' S'' Q'' a₀'' b₀'')
    (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
    (hQ' : IsSidedClass m S' Q') (hR' : HasReferences m Q' a₀' b₀') (hQ'' : IsSidedClass m S'' Q'')
    (hR'' : HasReferences m Q'' a₀'' b₀'') (v : CircleVertex m f S Q a₀ b₀)
    (v' : CircleVertex m f S' Q' a₀' b₀') (v'' : CircleVertex m f S'' Q'' a₀'' b₀'') :
    mirrorIso hX hQ' hQ hR hR' v v' ≪≫ moveIso hY hQ' hR' hQ'' hR'' v' v'' =
      mirrorIso (hX.trans hY) hQ'' hQ hR hR'' v v'' := by
  obtain ⟨M₁, -⟩ := MirroredPath.exists_surface_eq hX (v := v) v.surface
  obtain ⟨L, -⟩ := MovedPath.exists_surface_eq hY (v := M₁.target hX hQ') v.surface
  obtain ⟨r, hr⟩ := exists_circlePath_conj (S' := S') X.det_neg rfl X.comp_w
    (e := hX.equiv v) (fun _ => rfl) L.path
  let M : MirroredPath X S' v := ⟨Y.marked L.surface, L.path, r, hr⟩
  let K : MirroredPath (X.trans Y) S'' v := ⟨L.surface, L.image, r,
    hr.trans (congrArg (conjStructures (S := L.surface.Carrier)) L.path_eq :)⟩
  have e : relabel (ZMod 2) f.levels (hY.equiv (M₁.target hX hQ')) ∘ₗ
      relabel (ZMod 2) f.levels (hX.equiv v) =
        relabel (ZMod 2) f.levels ((hX.trans hY).equiv v) :=
    (relabel_trans _ _ _).symm.trans (congrArg _ (Equiv.ext fun x =>
      Subtype.ext (Subtype.ext (symmetricHomeomorph_comp X.map Y.map x.1.1).symm)))
  have key : M.hom hX hQ' ≫ L.hom hY = K.hom (hX.trans hY) hQ'' := by
    refine (VariableComplex.homMk_comp _ _).trans ?_
    unfold MirroredPath.hom mirrorHom
    congr 1
  rw [mirrorIso_eq hX hQ' hQ hR hR' v v' M, moveIso_eq hY hQ' hR' hQ'' hR'' v' v'' L,
    mirrorIso_eq (hX.trans hY) hQ'' hQ hR hR'' v v'' K]
  exact Iso.ext (mirrored_trans ((vertexIso_comp hQ' hR' _ _ _).trans
    (congrArg Iso.hom (vertexIso_self hQ' hR' L.source))) key)

/-- **A diffeomorphism** that preserves the orientation, **followed by a mirror**. -/
theorem moveIso_mirrorIso (hY : Y.Carries m S Q a₀ b₀ S' Q' a₀' b₀')
    (hX : X.Carries m S' Q' a₀' b₀' S'' Q'' a₀'' b₀'')
    (hQ : IsSidedClass m S Q) (hR : HasReferences m Q a₀ b₀)
    (hQ' : IsSidedClass m S' Q') (hR' : HasReferences m Q' a₀' b₀') (hQ'' : IsSidedClass m S'' Q'')
    (hR'' : HasReferences m Q'' a₀'' b₀'') (v : CircleVertex m f S Q a₀ b₀)
    (v' : CircleVertex m f S' Q' a₀' b₀') (v'' : CircleVertex m f S'' Q'' a₀'' b₀'') :
    moveIso hY hQ hR hQ' hR' v v' ≪≫ mirrorIso hX hQ'' hQ' hR' hR'' v' v'' =
      mirrorIso (hY.transMirror hX) hQ'' hQ hR hR'' v v'' := by
  obtain ⟨M₁, -⟩ := MovedPath.exists_surface_eq hY (v := v) v.surface
  obtain ⟨L, -⟩ := MirroredPath.exists_surface_eq hX (v := M₁.target hY) v.surface
  obtain ⟨r, hr⟩ := exists_circlePath_eq (S' := S') Y.isOrientationPreservingOn rfl Y.comp_w
    (e := hY.equiv v) (fun _ => rfl) L.path
  let M : MovedPath Y S' v := ⟨X.marked L.surface, L.path, r, hr⟩
  let K : MirroredPath (Y.transMirror X) S'' v := ⟨L.surface, L.image, r, hr.trans L.path_eq⟩
  have e : relabel (ZMod 2) f.levels (hX.equiv (M₁.target hY)) ∘ₗ
      relabel (ZMod 2) f.levels (hY.equiv v) =
        relabel (ZMod 2) f.levels ((hY.transMirror hX).equiv v) :=
    (relabel_trans _ _ _).symm.trans (congrArg _ (Equiv.ext fun x =>
      Subtype.ext (Subtype.ext (symmetricHomeomorph_comp Y.map X.map x.1.1).symm)))
  have key : M.hom hY ≫ L.hom hX hQ'' = K.hom (hY.transMirror hX) hQ'' := by
    refine (VariableComplex.homMk_comp _ _).trans ?_
    unfold MirroredPath.hom mirrorHom
    congr 1
  rw [moveIso_eq hY hQ hR hQ' hR' v v' M, mirrorIso_eq hX hQ'' hQ' hR' hR'' v' v'' L,
    mirrorIso_eq (hY.transMirror hX) hQ'' hQ hR hR'' v v'' K]
  exact Iso.ext (mirrored_trans ((vertexIso_comp hQ' hR' _ _ _).trans
    (congrArg Iso.hom (vertexIso_self hQ' hR' L.source))) key)

end Product

end FurtherProofs.FloerNaturality

