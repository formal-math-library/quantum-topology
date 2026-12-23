import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.SectionColimitFull

/-!
# Sections on a fibre and colimits with further conditions

Families of sections restrict to families of maps between the fibres over a vertex.  A colimit
cocone of sections whose apex satisfies a further condition is one among the sections that
satisfy it, and a cocone whose values at the vertices are colimits relative to the projection
is a colimit cocone.  Colimits computed vertex by vertex of maps that preserve small colimits
after a given map preserve them after it.

## Main definitions and results

* `InfinityCat.restrictToFibre`: the restriction to the fibres.
* `InfinityCat.fibre_ihom_map_comp_mono`: sections over a map followed by a monomorphism.
* `InfinityCat.exists_isColimitCocone_of_le`: colimits in a full part.
* `InfinityCat.isColimitCocone_of_isInitialOver`: colimit cocones of sections with conditions.
* `InfinityCat.preservesSmallColimits_comp_homOfVertex`: colimits of colimit-preserving maps.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A B K L S X : SSet.{u}} {σ : X ⟶ S} {τ : K ⟶ S}

/-- Following both by a monomorphism of the bases does not change the sections. -/
theorem fibre_ihom_map_comp_mono (r : X ⟶ A) (j : A ⟶ B) [Mono j] (u : K ⟶ A) :
    fibre ((ihom K).map (r ≫ j)) (homVertexEquiv K B (u ≫ j)) = sections r u := by
  have hu : homVertexEquiv K B (u ≫ j) = ((ihom K).map j).app _ (homVertexEquiv K A u) := rfl
  have : Mono ((ihom K).map j) := inferInstance
  rw [(ihom K).map_comp, hu]
  refine le_antisymm (fun m y hy => range_le_fibre _ _ (fibre _ _).ι
      ((cancel_mono ((ihom K).map j)).1 ?_) m ⟨⟨y, hy⟩, rfl⟩)
    fun m y hy => range_le_fibre _ _ (sections r u).ι ?_ m ⟨⟨y, hy⟩, rfl⟩
  · rw [Category.assoc, fibre_ι_comp, const_comp]
  · rw [← Category.assoc, fibre_ι_comp, const_comp]

/-- A family of sections, restricted to the fibres over a vertex. -/
noncomputable def restrictToFibre (Z : ((ihom K).obj X).Subcomplex)
    (hZ : MonoidalClosed.uncurry Z.ι ≫ σ = fst _ _ ≫ τ) (v : S _⦋0⦌) :
    (Z : SSet.{u}) ⟶ (ihom (fibre τ v : SSet.{u})).obj (fibre σ v : SSet.{u}) :=
  MonoidalClosed.curry (Subcomplex.lift ((fibre τ v).ι ▷ _ ≫ MonoidalClosed.uncurry Z.ι)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, hZ, whiskerRight_fst_assoc, fibre_ι_comp, comp_const])))

variable {Z : ((ihom K).obj X).Subcomplex} {hZ : MonoidalClosed.uncurry Z.ι ≫ σ = fst _ _ ≫ τ}
  {v : S _⦋0⦌}

/-- The values of the restriction are the values. -/
theorem restrictToFibre_evalAt (d : (fibre τ v : SSet.{u}) _⦋0⦌) :
    (restrictToFibre Z hZ v ≫ SSet.evalAt _ d) ≫ (fibre σ v).ι =
      lift (SSet.const d.1) (𝟙 _) ≫ MonoidalClosed.uncurry Z.ι := by
  rw [comp_evalAt, restrictToFibre, MonoidalClosed.uncurry_curry, Category.assoc,
    Subcomplex.lift_ι, lift_whiskerRight_assoc, const_comp]
  rfl

/-- The map of fibres at a member of the family. -/
theorem homOfVertex_restrictToFibre (z : (Z : SSet.{u}) _⦋0⦌) :
    homOfVertex ((restrictToFibre Z hZ v).app _ z) ≫ (fibre σ v).ι =
      (fibre τ v).ι ≫ (homVertexEquiv K X).symm z.1 := by
  rw [homOfVertex_app_eq, restrictToFibre, MonoidalClosed.uncurry_curry, Category.assoc,
    Subcomplex.lift_ι, lift_whiskerRight_assoc, Category.id_comp,
    show z.1 = Z.ι.app _ z from rfl, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
    comp_lift_assoc, comp_const, Category.comp_id]

/-- **A colimit cocone whose apex lies in a full part** is one in that part. -/
theorem exists_isColimitCocone_of_le {W : SSet.{u}} {C C' : W.Subcomplex} {Q : Set (W _⦋0⦌)}
    (hC : C' = C ⊓ fullSubcomplex W Q) (d : L ⟶ (C' : SSet.{u})) {h : L ⊗ Δ[1] ⟶ (C : SSet.{u})}
    {x : (C : SSet.{u}) _⦋0⦌} (hd : ι₀ ≫ h ≫ C.ι = d ≫ C'.ι) (hh : IsColimitCocone h x)
    (hx : x.1 ∈ Q) :
    ∃ (h' : L ⊗ Δ[1] ⟶ (C' : SSet.{u})) (x' : (C' : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h' = d ∧ h' ≫ C'.ι = h ≫ C.ι ∧ x'.1 = x.1 ∧ IsColimitCocone h' x' := by
  subst hC
  let P : Set ((C : SSet.{u}) _⦋0⦌) := Subtype.val ⁻¹' Q
  let iso : (fullSubcomplex (C : SSet.{u}) P : SSet.{u}) ≅
      ((C ⊓ fullSubcomplex W Q : W.Subcomplex) : SSet.{u}) :=
    { hom := Subcomplex.lift ((fullSubcomplex _ P).ι ≫ C.ι) (by
        rintro m _ ⟨y, rfl⟩
        exact ⟨y.1.2, fun f => y.2 f⟩)
      inv := Subcomplex.lift (Subcomplex.homOfLE inf_le_left) (by
        rintro m _ ⟨y, rfl⟩
        exact fun f => y.2.2 f) }
  have hh₁ := hh.1
  have hP : ∀ b, h.app _ b ∈ P := by
    rintro ⟨l, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine (congrArg (fun φ : L ⟶ W => φ.app _ l ∈ Q) hd).mpr ?_
      exact (vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2
    · refine (congrArg (fun φ : L ⟶ (C : SSet.{u}) => (φ.app _ l).1 ∈ Q) hh₁).mpr ?_
      rw [const_app_vertex]
      exact hx
  let hP' : L ⊗ Δ[1] ⟶ (fullSubcomplex (C : SSet.{u}) P : SSet.{u}) :=
    Subcomplex.lift h (range_le_fullSubcomplex h hP)
  let xP : (fullSubcomplex (C : SSet.{u}) P : SSet.{u}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
  refine ⟨hP' ≫ iso.hom, iso.hom.app _ xP, ?_, rfl, rfl,
    (isColimitCocone_of_comp_fullSubcomplex_ι hP' xP hh).comp_iso iso⟩
  rw [← cancel_mono (Subcomplex.ι _)]
  exact hd

open relativeCones in
/-- **A cocone of sections with conditions whose values are colimits relative to the
projection** is a colimit cocone. -/
theorem isColimitCocone_of_isInitialOver {M : SSet.{u}} {r : M ⟶ A} [InnerFibration r]
    {u : K ⟶ A} {P : Set (((ihom K).obj M) _⦋0⦌)} {C : ((ihom K).obj M).Subcomplex}
    (hC : C = fullSections r u P) {h : L ⊗ Δ[1] ⟶ (C : SSet.{u})} {x : (C : SSet.{u}) _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x)
    (hk : ∀ (k : K _⦋0⦌) (z : (relativeCones r L) _⦋0⦌),
      coneAt z = lift (SSet.const k) (𝟙 _) ≫ MonoidalClosed.uncurry (h ≫ C.ι) →
      apexAt z = ((homVertexEquiv K M).symm x.1).app _ k →
        IsInitialOver (toDiagrams r L) z) :
    IsColimitCocone h x := by
  subst hC
  let inc : (fullSections r u P : SSet.{u}) ⟶ (sections r u : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  have h₁ : ι₁ ≫ h ≫ inc = SSet.const (inc.app _ x) := ι₁_comp_comp_eq_const inc hx
  obtain ⟨h', x', hd, hh, hx', hh'⟩ := exists_isColimitCocone_of_le (C' := fullSections r u P)
    rfl (ι₀ ≫ h) (C := sections r u) (h := h ≫ inc) (x := inc.app _ x) rfl
    (isColimitCocone_sections h₁ hk) ((vertex_mem_fullSubcomplex_iff _).1 x.2.2)
  obtain rfl : h' = h := (cancel_mono (fullSections r u P).ι).1 hh
  exact (Subtype.ext hx' : x' = x) ▸ hh'

variable {D D' E : SSet.{u}}

/-- **Colimits computed vertex by vertex of maps that preserve small colimits after `g`**
preserve them after `g`. -/
theorem preservesSmallColimits_comp_homOfVertex [Quasicategory D'] [Quasicategory E]
    (hE : ∀ (T : SSet.{u}) (_ : ∀ n, Small.{w} (T.obj n)), HasColimitsOfShape T E)
    (hL : ∀ n, Small.{w} (L.obj n)) (g : D' ⟶ D) {h : L ⊗ Δ[1] ⟶ (ihom D).obj E}
    {x : ((ihom D).obj E) _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hk : ∀ d : D _⦋0⦌, IsColimitCocone (h ≫ SSet.evalAt E d) ((SSet.evalAt E d).app _ x))
    (hl : ∀ l : L _⦋0⦌,
      SSet.PreservesSmallColimits.{w} (g ≫ homOfVertex ((ι₀ ≫ h).app _ l))) :
    SSet.PreservesSmallColimits.{w} (g ≫ homOfVertex x) := by
  rw [← homOfVertex_pre g x]
  refine preservesSmallColimits_of_isColimitCocone hE hL
    (isColimitCocone_comp_pre (hE L hL) g (isColimitCocone_of_evalAt hx hk)) fun l => ?_
  rw [← Category.assoc]
  exact (congrArg SSet.PreservesSmallColimits.{w} (homOfVertex_pre g ((ι₀ ≫ h).app _ l))).mpr
    (hl l)

end InfinityCat
