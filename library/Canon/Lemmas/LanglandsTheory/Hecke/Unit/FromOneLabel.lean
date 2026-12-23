import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.InfinityCat.LocallyCoCartesianSections
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.ColourTransport
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Operations

/-!
# The unit clause of a Hecke action from one label

In a coCartesian family over the operad of Hecke actions with colours, suppose that the objects
over a tuple are detected by their colours and by their value with all colours forgotten, and
that the units are the values of a section of the colours whose edges are all coCartesian, so
that each is the convolution of a unit with one label and a unit with one label fewer.  If the Hecke functor of every unit with one label is
pullback along the projection, then so is that of every unit: the colour acts by acting in turn,
and each of the two acts as the projection does.

## Main definitions

* `LanglandsTheory.ActsAsProjection`: the Hecke map and the projection have the same values on the
  objects with a given colour.
* `LanglandsTheory.DetectsBy`, `LanglandsTheory.LiftsAlong`: detection and existence of objects with
  a given colour and a given value along an operation.

## Main results

* `LanglandsTheory.ActsAsProjection.convolve`: the inductive step.
* `LanglandsTheory.isUnitalAt_of_actsAsProjection`: the unit clause from one label.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
  LanglandsStatement LanglandsStatement.HeckeActionOperad

namespace LanglandsTheory

variable {A R : SSet.{u + 1}} {q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {qR : R ⟶ nerve FactorisationOperad.{u + 1}} {colours : A ⟶ R}
  (hcol : colours ≫ qR = q ≫ nerveMap algebraPart)

/-- The fibre of colours over the factorisation part of a tuple. -/
noncomputable abbrev colourFibre (qR : R ⟶ nerve FactorisationOperad.{u + 1}) (X : HeckeActionOperad.{u + 1}) :
    SSet.{u + 1} :=
  fibre qR ((nerveMap algebraPart).app _ (nerveEquiv.symm X))

/-- The objects over `X` are detected by their colours and their value along `f`. -/
def DetectsBy {X Y : HeckeActionOperad.{u + 1}} (f : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{u + 1}) (g g' : K ⟶ fibre q (nerveEquiv.symm X))
    (F : (fibre q (nerveEquiv.symm X) : SSet.{u + 1}) ⟶ fibre q (nerveEquiv.symm Y)),
    IsAssociatedFunctor q (nerve.edgeMk f) F →
    AreNaturallyEquivalent (g ≫ colourMap hcol _) (g' ≫ colourMap hcol _) →
    AreNaturallyEquivalent (g ≫ F) (g' ≫ F) → AreNaturallyEquivalent g g'

/-- Every colour over `X` and every value along `f` come from an object over `X`. -/
def LiftsAlong {X Y : HeckeActionOperad.{u + 1}} (f : X ⟶ Y) : Prop :=
  ∀ (K : SSet.{u + 1}) (m : K ⟶ fibre q (nerveEquiv.symm Y)) (c : (colourFibre qR X) _⦋0⦌)
    (F : (fibre q (nerveEquiv.symm X) : SSet.{u + 1}) ⟶ fibre q (nerveEquiv.symm Y)),
    IsAssociatedFunctor q (nerve.edgeMk f) F →
    ∃ h : K ⟶ fibre q (nerveEquiv.symm X),
      AreNaturallyEquivalent (h ≫ colourMap hcol _) (SSet.const c) ∧
        AreNaturallyEquivalent (h ≫ F) m

/-- The Hecke map and the projection have naturally equivalent values on every family of objects
with colour `v`. -/
def ActsAsProjection (n : ℕ) (v : (colourFibre qR (heckeObject n)) _⦋0⦌) : Prop :=
  ∀ (K : SSet.{u + 1}) (g : K ⟶ fibre q (nerveEquiv.symm (heckeObject n)))
    (H P : (fibre q (nerveEquiv.symm (heckeObject n)) : SSet.{u + 1}) ⟶
      fibre q (nerveEquiv.symm (moduleObject (n + 1)))),
    IsAssociatedFunctor q (nerve.edgeMk (heckeMap n)) H →
    IsAssociatedFunctor q (nerve.edgeMk (projectionMap n)) P →
    AreNaturallyEquivalent (g ≫ colourMap hcol _) (SSet.const v) →
    AreNaturallyEquivalent (g ≫ H) (g ≫ P)

variable {hcol}

/-- The image on colours of an operation. -/
theorem nerveMap_edgeMk {X Y : HeckeActionOperad.{u + 1}} (φ : X ⟶ Y) :
    (nerveMap algebraPart).app _ (nerve.edgeMk φ).edge = ComposableArrows.mk₁ (Hom.points φ) :=
  ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Transports along the two sides of a commutative square agree. -/
theorem areNaturallyEquivalent_square (hq : IsCoCartesianFibration q)
    {x y y' z : HeckeActionOperad.{u + 1}} {a : x ⟶ y} {b : y ⟶ z} {a' : x ⟶ y'} {b' : y' ⟶ z}
    (hsq : a ≫ b = a' ≫ b')
    {Fa : (fibre q (nerveEquiv.symm x) : SSet.{u + 1}) ⟶ fibre q (nerveEquiv.symm y)}
    {Fb : (fibre q (nerveEquiv.symm y) : SSet.{u + 1}) ⟶ fibre q (nerveEquiv.symm z)}
    {Fa' : (fibre q (nerveEquiv.symm x) : SSet.{u + 1}) ⟶ fibre q (nerveEquiv.symm y')}
    {Fb' : (fibre q (nerveEquiv.symm y') : SSet.{u + 1}) ⟶ fibre q (nerveEquiv.symm z)}
    (ha : IsAssociatedFunctor q (nerve.edgeMk a) Fa)
    (hb : IsAssociatedFunctor q (nerve.edgeMk b) Fb)
    (ha' : IsAssociatedFunctor q (nerve.edgeMk a') Fa')
    (hb' : IsAssociatedFunctor q (nerve.edgeMk b') Fb') :
    AreNaturallyEquivalent (Fa ≫ Fb) (Fa' ≫ Fb') := by
  have := hq.1
  have := InfinityCat.quasicategory_fibre q (nerveEquiv.symm z)
  obtain ⟨G, hG⟩ :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (nerve.edgeMk (a ≫ b))
  exact (ha.areNaturallyEquivalent_comp hq rfl hb hG).trans
    (ha'.areNaturallyEquivalent_comp hq hsq.symm hb' hG).symm

/-- A functor associated to an edge carries any family of objects along it. -/
theorem isTransportAlong_comp (hq : IsCoCartesianFibration q)
    {s t : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌} {f : Edge s t}
    {F : (fibre q s : SSet.{u + 1}) ⟶ fibre q t} (hF : IsAssociatedFunctor q f F)
    {D : SSet.{u + 1}} (j : D ⟶ fibre q s) :
    IsTransportAlong q (j ≫ (fibre q s).ι) f.edge (j ≫ F) := by
  obtain ⟨h, ⟨hp, he⟩, h₀, h₁⟩ := hF
  refine ⟨j ▷ Δ[1] ≫ h, ?_, fun x => ?_, ?_, ?_⟩
  · rw [Category.assoc, hp, whiskerRight_snd_assoc]
  · rw [lift_whiskerRight_assoc, const_comp]
    exact (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).1 (he _)
  · rw [ι₀_comp_assoc, h₀]
  · rw [ι₁_comp_assoc, h₁, Category.assoc]

/-- A unit that is the convolution of a unit with one label and one with `n + 1` labels acts as
the projection. -/
theorem ActsAsProjection.convolve (hq : IsCoCartesianFibration q)
    (hqR : IsCoCartesianFibration qR)
    (hc : ∀ e : A _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge qR (colours.app _ e))
    {n : ℕ} {w : (colourFibre qR (pairObject 0 n)) _⦋0⦌}
    {v : (colourFibre qR (heckeObject (0 + n + 1))) _⦋0⦌}
    {v₀ : (colourFibre qR (heckeObject 0)) _⦋0⦌} {vₙ : (colourFibre qR (heckeObject n)) _⦋0⦌}
    {e e₀ eₙ : R _⦋1⦌}
    (he : IsCoCartesianEdge qR e)
    (hef : qR.app _ e = ComposableArrows.mk₁ (convolveMap 0 n).points)
    (hew : R.δ 1 e = w.1) (hev : R.δ 0 e = v.1)
    (he₀ : IsCoCartesianEdge qR e₀) (hef₀ : qR.app _ e₀ = ComposableArrows.mk₁ (keepFirst 0 n))
    (hew₀ : R.δ 1 e₀ = w.1) (hev₀ : R.δ 0 e₀ = v₀.1)
    (heₙ : IsCoCartesianEdge qR eₙ)
    (hefₙ : qR.app _ eₙ = ComposableArrows.mk₁ (actFirstMap 0 n).points)
    (hewₙ : R.δ 1 eₙ = w.1) (hevₙ : R.δ 0 eₙ = vₙ.1)
    (hdet : DetectsBy hcol
      (forgetHecke.{u + 1} (0 + n + 1)))
    (hdet' : DetectsBy hcol (forgetLater.{u + 1} 0 n))
    (hlift : LiftsAlong hcol
      (forgetFirst 0 n ≫ (forgetHecke.{u + 1} n)))
    (h₀ : ActsAsProjection hcol 0 v₀) (hₙ : ActsAsProjection hcol n vₙ) :
    ActsAsProjection hcol (0 + n + 1) v := by
  intro K g H P hH hP hg
  have hi := hq.1
  have hiR := hqR.1
  have hQ : ∀ X : HeckeActionOperad.{u + 1},
      Quasicategory (fibre q (nerveEquiv.symm X) : SSet.{u + 1}) := fun X =>
    InfinityCat.quasicategory_fibre _ _
  have hQR : ∀ X : HeckeActionOperad.{u + 1}, Quasicategory (colourFibre qR X) := fun X =>
    InfinityCat.quasicategory_fibre _ _
  have hex := fun {a b : HeckeActionOperad.{u + 1}} (φ : a ⟶ b) =>
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (nerve.edgeMk φ)
  obtain ⟨C, hC⟩ := hex (convolveMap 0 n)
  obtain ⟨AF, hAF⟩ := hex (actFirstMap 0 n)
  obtain ⟨AS, hAS⟩ := hex (actSecondMap 0 n)
  obtain ⟨M, hM⟩ := hex (forgetFirstAddLabel.{u + 1} 0 n)
  obtain ⟨F₁, hF₁⟩ := hex (forgetFirst.{u + 1} 0 n)
  obtain ⟨F₂, hF₂⟩ := hex (forgetSecond.{u + 1} 0 n)
  obtain ⟨E, hE⟩ := hex (forgetHecke.{u + 1} (0 + n + 1))
  obtain ⟨En, hEn⟩ := hex (forgetHecke.{u + 1} n)
  obtain ⟨E₁, hE₁⟩ := hex (forgetLater.{u + 1} 0 n)
  obtain ⟨Ep, hEp⟩ :=
    hex (forgetFirst 0 n ≫ (forgetHecke.{u + 1} n))
  obtain ⟨H₀, hH₀⟩ := hex (heckeMap.{u + 1} 0)
  obtain ⟨P₀, hP₀⟩ := hex (projectionMap.{u + 1} 0)
  obtain ⟨Hₙ, hHₙ⟩ := hex (heckeMap.{u + 1} n)
  obtain ⟨Pₙ, hPₙ⟩ := hex (projectionMap.{u + 1} n)
  obtain ⟨D, hD⟩ := hex (moduleDiagonal.{u + 1} (rightLabel 0 n))
  obtain ⟨HD, hHD⟩ := hex (heckeMap.{u + 1} n ≫ moduleDiagonal (rightLabel 0 n))
  obtain ⟨PD, hPD⟩ := hex (projectionMap.{u + 1} n ≫ moduleDiagonal (rightLabel 0 n))
  obtain ⟨h, hhw, hhm⟩ := hlift K (g ≫ E) w Ep hEp
  have hcolour : ∀ {t : HeckeActionOperad.{u + 1}} (φ : pairObject 0 n ⟶ t)
      {F : (fibre q (nerveEquiv.symm (pairObject 0 n)) : SSet.{u + 1}) ⟶
        fibre q (nerveEquiv.symm t)}, IsAssociatedFunctor q (nerve.edgeMk φ) F →
      ∀ {c : (colourFibre qR t) _⦋0⦌} {a : R _⦋1⦌}, IsCoCartesianEdge qR a →
        qR.app _ a = ComposableArrows.mk₁ (Hom.points φ) → R.δ 1 a = w.1 → R.δ 0 a = c.1 →
        AreNaturallyEquivalent (h ≫ F ≫ colourMap hcol _) (SSet.const c) :=
    fun φ _ hF _ _ ha hφ h₁ h₂ => areNaturallyEquivalent_colourMap_transport hqR hcol hc hF hhw ha
      (hφ.trans (nerveMap_edgeMk φ).symm) h₁ h₂
  -- `g` is the convolution of `h`.
  have hgh : AreNaturallyEquivalent g (h ≫ C) := by
    refine hdet K g (h ≫ C) E hE (hg.trans ?_) ?_
    · rw [Category.assoc]
      exact (hcolour _ hC he hef hew hev).symm
    · rw [Category.assoc]
      exact hhm.symm.trans (((areNaturallyEquivalent_square hq (convolveMap_comp_forgetHecke n)
        hC hE hF₁ hEn).trans
          (hF₁.areNaturallyEquivalent_comp hq rfl hEn hEp)).symm.comp_left h)
  -- the first colour acting is adding its label.
  have hfirst : AreNaturallyEquivalent (h ≫ AF) (h ≫ M) := by
    refine hdet' K _ _ E₁ hE₁ ?_ ?_
    · rw [Category.assoc, Category.assoc]
      exact (hcolour _ hAF heₙ hefₙ hewₙ hevₙ).trans
        (hcolour _ hM heₙ hefₙ hewₙ hevₙ).symm
    · rw [Category.assoc, Category.assoc]
      refine ((areNaturallyEquivalent_square hq (forgetSecond_comp_heckeMap n) hF₂ hH₀ hAF
        hE₁).comp_left h).symm.trans ?_
      have h₂ := h₀ K (h ≫ F₂) H₀ P₀ hH₀ hP₀ (by
        rw [Category.assoc]
        exact hcolour _ hF₂ he₀ hef₀ hew₀
          hev₀)
      rw [Category.assoc, Category.assoc] at h₂
      exact h₂.trans ((areNaturallyEquivalent_square hq (forgetSecond_comp_projectionMap n) hF₂
        hP₀ hM hE₁).comp_left h)
  have hlast : AreNaturallyEquivalent ((h ≫ F₁) ≫ Hₙ) ((h ≫ F₁) ≫ Pₙ) :=
    hₙ K (h ≫ F₁) Hₙ Pₙ hHₙ hPₙ (by
      rw [Category.assoc]
      exact hcolour _ hF₁ heₙ hefₙ hewₙ hevₙ)
  refine (hgh.comp_right H).trans ?_
  rw [Category.assoc]
  refine ((areNaturallyEquivalent_square hq (LanglandsSpectral.convolveMap_comp_heckeMap 0 n) hC hH hAF
    hAS).comp_left h).trans ?_
  rw [← Category.assoc]
  refine (hfirst.comp_right AS).trans ?_
  rw [Category.assoc]
  refine ((areNaturallyEquivalent_square hq (forgetFirstAddLabel_comp_actSecondMap n) hM hAS hF₁
    hHD).comp_left h).trans ?_
  refine (((hHₙ.areNaturallyEquivalent_comp hq rfl hD hHD).symm.comp_left F₁).comp_left h).trans ?_
  have h₃ := hlast.comp_right D
  simp only [Category.assoc] at h₃
  refine h₃.trans ?_
  refine (((hPₙ.areNaturallyEquivalent_comp hq rfl hD hPD).comp_left F₁).comp_left h).trans ?_
  refine ((areNaturallyEquivalent_square hq (convolveMap_comp_projectionMap n) hC hP hF₁
    hPD).symm.comp_left h).trans ?_
  rw [← Category.assoc]
  exact hgh.symm.comp_right P

/-- The value of a section of the colours at the tuple of an object of the operad. -/
noncomputable def sectionColour (Θ : nerve FactorisationOperad.{u + 1} ⟶ R)
    (hΘ : Θ ≫ qR = 𝟙 _) (X : HeckeActionOperad.{u + 1}) : (colourFibre qR X) _⦋0⦌ :=
  ⟨Θ.app _ ((nerveMap algebraPart).app _ (nerveEquiv.symm X)),
    (vertex_mem_fibre_iff qR _ _).2 (ConcreteCategory.congr_hom (NatTrans.congr_app hΘ _) _)⟩

/-- A section carries an operation to an edge between its values at the tuples. -/
theorem δ_sectionColour (Θ : nerve FactorisationOperad.{u + 1} ⟶ R) (hΘ : Θ ≫ qR = 𝟙 _)
    {X Y : HeckeActionOperad.{u + 1}} (f : X.points ⟶ Y.points) :
    R.δ 1 (Θ.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f)) = (sectionColour Θ hΘ X).1 ∧
      R.δ 0 (Θ.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f)) = (sectionColour Θ hΘ Y).1 :=
  ⟨(δ_naturality_apply Θ 1 _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl)),
    (δ_naturality_apply Θ 0 _).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))⟩

/-- **The unit clause from one label**: if the colours have a section whose edges are all
coCartesian, the units are equivalent to its values and its value with one label acts as the
projection, then every unit acts as the projection. -/
theorem isUnitalAt_of_actsAsProjection (hq : IsCoCartesianFibration q)
    (hqR : IsCoCartesianFibration qR)
    (hc : ∀ e : A _⦋1⦌, IsCoCartesianEdge q e → IsCoCartesianEdge qR (colours.app _ e))
    (Θ : nerve FactorisationOperad.{u + 1} ⟶ R) (hΘ : Θ ≫ qR = 𝟙 _)
    (hΘc : ∀ e, IsCoCartesianEdge qR (Θ.app _ e)) {U : ℕ → R _⦋0⦌ → Prop}
    (hU : ∀ n v, U n v → ∃ v' : (colourFibre qR (heckeObject n)) _⦋0⦌, v'.1 = v ∧
      AreNaturallyEquivalent (SSet.const v' : Δ[0] ⟶ _)
        (SSet.const (sectionColour Θ hΘ (heckeObject n))))
    (hdet : ∀ n, DetectsBy hcol (forgetHecke.{u + 1} n))
    (hdet' : ∀ n, DetectsBy hcol (forgetLater.{u + 1} 0 n))
    (hlift : ∀ n, LiftsAlong hcol (forgetFirst 0 n ≫ forgetHecke.{u + 1} n))
    (hone : ActsAsProjection hcol 0 (sectionColour Θ hΘ (heckeObject 0))) :
    IsUnitalAt q colours U := by
  have hqΘ : ∀ {X Y : HeckeActionOperad.{u + 1}} (f : X.points ⟶ Y.points),
      qR.app (Opposite.op ⦋1⦌) (Θ.app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        ComposableArrows.mk₁ f := fun f =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hΘ _) _
  have hall : ∀ n, ActsAsProjection hcol n (sectionColour Θ hΘ (heckeObject n)) := by
    intro n
    induction n with
    | zero => exact hone
    | succ n ih =>
      suffices H : ∀ m, 0 + n + 1 = m →
          ActsAsProjection hcol m (sectionColour Θ hΘ (heckeObject m)) from H (n + 1) (by omega)
      rintro _ rfl
      have h := δ_sectionColour Θ hΘ (X := pairObject 0 n) (Y := heckeObject (0 + n + 1))
        (convolveMap 0 n).points
      have h₀ := δ_sectionColour Θ hΘ (X := pairObject 0 n) (Y := heckeObject 0) (keepFirst 0 n)
      have hₙ := δ_sectionColour Θ hΘ (X := pairObject 0 n) (Y := heckeObject n)
        (actFirstMap 0 n).points
      exact ActsAsProjection.convolve hq hqR hc (hΘc _) (hqΘ _) h.1 h.2 (hΘc _)
        (hqΘ (X := pairObject 0 n) (Y := heckeObject 0) _) h₀.1 h₀.2 (hΘc _) (hqΘ _) hₙ.1 hₙ.2
        (hdet _) (hdet' n) (hlift n) hone ih
  intro n v hv s i
  let D := fibre ((fibre q s).ι ≫ colours) v
  obtain ⟨H, hH⟩ :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hq (nerve.edgeMk (heckeMap.{u + 1} n))
  obtain ⟨P, hP⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hq
    (nerve.edgeMk (projectionMap.{u + 1} n))
  obtain ⟨v', rfl, hv'⟩ := hU n v hv
  have hD : D.ι ≫ colourMap hcol s = (SSet.const v' : (D : SSet.{u + 1}) ⟶ _) := by
    refine (cancel_mono (fibre qR _).ι).1 ?_
    rw [Category.assoc, colourMap_ι, fibre_ι_comp]
    rfl
  refine ⟨D.ι ≫ H, D.ι ≫ P, isTransportAlong_comp hq hH D.ι,
    isTransportAlong_comp hq hP D.ι, hall n _ D.ι H P hH hP ?_⟩
  have := hqR.1
  have : Quasicategory (colourFibre qR (heckeObject n)) := InfinityCat.quasicategory_fibre _ _
  have h := hv'.comp_left (SSet.stdSimplex.isTerminalObj₀.from (D : SSet.{u + 1}))
  rw [comp_const, comp_const] at h
  exact hD ▸ h

end LanglandsTheory
