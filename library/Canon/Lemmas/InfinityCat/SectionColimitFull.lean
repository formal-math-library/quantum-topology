import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.RelativeColimitEdge
import Canon.Lemmas.InfinityCat.SectionColimit

/-!
# Colimits in full subcategories of sections cut out by coCartesian edges

For a coCartesian fibration `q` over a quasicategory whose transports keep colimit
cocones of a shape, the sections that carry given edges to coCartesian edges have colimits of
that shape, computed vertex by vertex, so evaluation at a vertex preserves them (Lurie, *Higher
algebra*, Propositions 3.2.3.1 and 4.2.3.4).

## Main results

* `InfinityCat.isColimitCocone_comp_of_eq`, `InfinityCat.preservesColimitsOfShape_of_exists`: one
  good colimit cocone on a diagram is enough for preservation.
* `InfinityCat.exists_isColimitCocone_fullSections`,
  `InfinityCat.preservesColimitsOfShape_fullSectionsValue`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A colimit cocone goes to a colimit cocone as soon as some colimit cocone on the same diagram
does. -/
theorem isColimitCocone_comp_of_eq {K C C' : SSet.{u}} [Quasicategory C'] (F : C ⟶ C')
    {h c : K ⊗ Δ[1] ⟶ C} {a b : C _⦋0⦌} (hd : ι₀ ≫ h = ι₀ ≫ c) (hh : IsColimitCocone h a)
    (hhF : IsColimitCocone (h ≫ F) (F.app _ a)) (hc : IsColimitCocone c b) :
    IsColimitCocone (c ≫ F) (F.app _ b) := by
  obtain ⟨hb, hsc⟩ := id hc
  obtain ⟨ha, ⟨e⟩⟩ := hh.exists_edge_coconeVertexOf (c := c) hd.symm hb
  obtain ⟨_, hsh⟩ := id hh
  have hinv := (hsh.isInvertibleEdge
    ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf c b hd.symm hb).1 hc) e).map
      (altSlice.forget _)
  have hhF₁ : ι₁ ≫ h ≫ F = SSet.const (F.app _ a) := ι₁_comp_comp_eq_const F ha
  have hcF₁ : ι₁ ≫ c ≫ F = SSet.const (F.app _ b) := ι₁_comp_comp_eq_const F hb
  have hcF₀ : ι₀ ≫ c ≫ F = ι₀ ≫ h ≫ F := by rw [← Category.assoc, ← hd, Category.assoc]
  let J := altSlice.postcomp F (Category.assoc ι₀ h F)
  have e₁ : J.app _ (altSlice.coconeVertex h a ha) =
      altSlice.coconeVertex (h ≫ F) (F.app _ a) hhF₁ :=
    altSlice.postcomp_app_coconeVertex F h a ha hhF₁
  have e₂ : J.app _ (altSlice.coconeVertexOf c b hd.symm hb) =
      altSlice.coconeVertexOf (c ≫ F) (F.app _ b) hcF₀ hcF₁ := by
    refine altSlice.obj_ext ?_ ?_
    · exact Category.assoc _ _ _
    · exact const_comp b F
  let e' := Edge.mk (e.map J).edge ((e.map J).src_eq.trans e₁) ((e.map J).tgt_eq.trans e₂)
  refine (hhF.iff_isInvertibleEdge hhF₁ hcF₀ hcF₁ e').2 ?_
  exact isInvertibleEdge_of_edge_eq (SSet.yonedaEquiv_comp _ F).symm (hinv.map F)

/-- A map to a quasicategory preserves colimits of a shape as soon as it carries one colimit
cocone on each diagram to a colimit cocone. -/
theorem preservesColimitsOfShape_of_exists {K C C' : SSet.{u}} [Quasicategory C'] (F : C ⟶ C')
    (hex : ∀ d : K ⟶ C, ∃ (h : K ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
      IsColimitCocone (h ≫ F) (F.app _ x)) :
    PreservesColimitsOfShape K F := fun c b hc => by
  obtain ⟨h, a, hd, hh, hhF⟩ := hex (ι₀ ≫ c)
  exact isColimitCocone_comp_of_eq F hd hh hhF hc

variable {K L X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S} {u : K ⟶ S}

/-- The value of a section at a vertex. -/
noncomputable def sectionValue (q : X ⟶ S) (u : K ⟶ S) (k : K _⦋0⦌) :
    (sections q u : SSet.{u}) ⟶ (fibre q (u.app _ k) : SSet.{u}) :=
  Subcomplex.lift (lift (const k) (𝟙 _) ≫ MonoidalClosed.uncurry (sections q u).ι)
    (range_le_fibre _ _ _ (by
      have h := uncurry_sections_comp (π := q) (u := u) (𝟙 (sections q u : SSet.{u}))
      rw [Category.id_comp] at h
      rw [Category.assoc, h, lift_fst_assoc, const_comp]))

open relativeCones

/-- Sections that send given edges to coCartesian edges. -/
noncomputable abbrev fullSections (q : X ⟶ S) (u : K ⟶ S)
    (P : Set (((ihom K).obj X) _⦋0⦌)) : ((ihom K).obj X).Subcomplex :=
  sections q u ⊓ fullSubcomplex ((ihom K).obj X) P

omit [Quasicategory S] in
/-- A cone that is initial over its diagram is a colimit cocone in its fibre. -/
theorem relativeCones.IsColimitInFibre.of_isInitialOver {z : (relativeCones q L) _⦋0⦌}
    (hz : IsInitialOver (toDiagrams q L) z) : IsColimitInFibre z := by
  intro s h x hh hx
  have hapz : (coneAt z : L ⊗ Δ[1] ⟶ X) = lift (𝟙 L) (const z) ▷ Δ[1] ≫ cone (𝟙 _) := rfl
  have hx₁ : ι₁ ≫ h = const x := by
    rw [← cancel_mono (fibre q s).ι, Category.assoc, hh, hapz, ι₁_comp_assoc, ι₁_cone, const_comp,
      lift_snd_assoc, apex, Category.id_comp, const_comp]
    exact congrArg const hx.symm
  refine ⟨hx₁, fun n σ hσ => ?_⟩
  obtain ⟨G, v, h₀, h₁, rfl⟩ := altSlice.exists_lift_eq σ
  obtain ⟨c, hcone, hapex⟩ := relativeCones.exists_hom (p := q) (L := L) (G ≫ (fibre q s).ι)
    (v ≫ (fibre q s).ι)
    (by rw [← Category.assoc, h₁, Category.assoc])
    (by simp only [Category.assoc, fibre_ι_comp, comp_const])
  obtain ⟨τ, hτd, hτb⟩ := relativeDiagrams.exists_hom (p := q) (L := L)
    (fst L Δ[n + 1] ≫ ι₀ ≫ h ≫ (fibre q s).ι) (SSet.const s)
    (by simp only [Category.assoc, fibre_ι_comp, comp_const])
  have hcτ : c ≫ toDiagrams q L = ∂Δ[n + 1].ι ≫ τ := by
    refine relativeDiagrams.hom_ext ?_ ?_
    · rw [diagram_comp_toDiagrams, hcone, relativeDiagrams.diagram_natural, hτd, ← Category.assoc,
        h₀, whiskerLeft_fst_assoc]
      simp only [Category.assoc]
    · rw [base_comp_toDiagrams, hapex]
      refine Eq.trans ?_ ((congrArg (∂Δ[n + 1].ι ≫ ·) hτb).symm.trans (Category.assoc _ _ _).symm)
      simp only [Category.assoc, fibre_ι_comp, comp_const]
  obtain ⟨F, hFc, hFτ⟩ := hz n c τ hcτ (by
    have hG := congrArg (fun w => w.1.1) hσ
    have hv := congrArg (fun w => w.1.2) hσ
    have hpt : (SSet.yonedaEquiv.symm (boundaryVertex n 0) : Δ[0] ⟶ _) =
        const (boundaryVertex n 0) :=
      SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans
        (SSet.yonedaEquiv_const _).symm)
    refine vertex_ext ?_ ?_
    · rw [coneAt_app, hcone, ← hh]
      ext m ⟨l, t⟩
      have e := congrArg (fun φ : (L ⊗ Δ[0]) ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}) =>
        (φ.app m ((l, (const (stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[0]).app m l), t)).1) hG
      refine Eq.trans ?_ e
      exact congrArg (fun w => (G.app m ((l, w), t)).1) (congrArg
        (fun φ : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) => φ.app m
          ((const (stdSimplex.obj₀Equiv.symm 0) : L ⟶ Δ[0]).app m l)) hpt).symm
    · have e : v.app _ (boundaryVertex n 0) = x := by
        refine Eq.trans ?_ ((congrArg SSet.yonedaEquiv hv).trans (SSet.yonedaEquiv_const x))
        exact ((SSet.yonedaEquiv_comp _ _).trans
          (congrArg (v.app _) (Equiv.apply_symm_apply _ _))).symm
      exact (congrArg (fun φ : (∂Δ[n + 1] : SSet.{u}) ⟶ X => φ.app _ (boundaryVertex n 0))
        hapex).trans ((congrArg Subtype.val e).trans hx))
  have hFs : apex F ≫ q = const s := by rw [← base_comp_toDiagrams, hFτ, hτb]
  refine ⟨altSlice.lift
    (Subcomplex.lift (cone F) (range_le_fibre q s _ (by rw [cone_comp, hFs, comp_const, comp_const])))
    (Subcomplex.lift (apex F) (range_le_fibre q s _ hFs)) ?_ ?_, ?_⟩
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι,
      ← diagram_comp_toDiagrams, hFτ, hτd]
    simp only [Category.assoc]
  · rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι, Category.assoc,
      Subcomplex.lift_ι, ι₁_cone]
  · rw [altSlice.comp_lift]
    congr 1
    · rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι, ← cone_natural, hFc,
        hcone]
    · rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι, ← hapex, ← hFc, apex,
        apex, Category.assoc]

variable {P : Set (((ihom K).obj X) _⦋0⦌)} {E : Set (K _⦋1⦌)}

/-- The value at a vertex of a section in a full subcategory. -/
noncomputable abbrev fullSectionsValue (q : X ⟶ S) (u : K ⟶ S)
    (P : Set (((ihom K).obj X) _⦋0⦌)) (k : K _⦋0⦌) :
    (fullSections q u P : SSet.{u}) ⟶ (fibre q (u.app _ k) : SSet.{u}) :=
  Subcomplex.homOfLE inf_le_left ≫ sectionValue q u k

/-- **Colimits of sections sending given edges to coCartesian edges** exist and are computed
vertex by vertex. -/
theorem exists_isColimitCocone_fullSections (hq : IsCoCartesianFibration q)
    (hT : ∀ c : Δ[1] ⟶ relativeCones q L, IsCoCartesianPath c →
      IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hw : ∀ w : (relativeDiagrams q L) _⦋0⦌,
      ∃ z, (toDiagrams q L).app _ z = w ∧ IsColimitInFibre z)
    (hP : ∀ v ∈ (sections q u).obj (op ⦋0⦌), (v ∈ P ↔
      ∀ e ∈ E, IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e)))
    (d : L ⟶ (fullSections q u P : SSet.{u})) :
    ∃ (h : L ⊗ Δ[1] ⟶ (fullSections q u P : SSet.{u}))
      (x : (fullSections q u P : SSet.{u}) _⦋0⦌),
      ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
        ∀ k, IsColimitCocone (h ≫ fullSectionsValue q u P k)
          ((fullSectionsValue q u P k).app _ x) := by
  have hinit : ∀ z, IsColimitInFibre z → IsInitialOver (toDiagrams q L) z := fun z hz =>
    isInitialOver_toDiagrams hq z fun a ha hpath => hT a hpath (ha ▸ hz)
  let inc : (fullSections q u P : SSet.{u}) ⟶ (sections q u : SSet.{u}) :=
    Subcomplex.homOfLE inf_le_left
  obtain ⟨h, x, hd, hh, hk⟩ := exists_isColimitCocone_sections (d ≫ inc) fun d' _ _ k => by
    obtain ⟨z, hz, hzc⟩ := hw (d'.app _ k)
    exact ⟨z, hz, hinit z hzc⟩
  -- the cones found are colimit cocones in their fibres
  have hk' : ∀ (k : K _⦋0⦌) (z : (relativeCones q L) _⦋0⦌),
      coneAt z = lift (const k) (𝟙 _) ≫ MonoidalClosed.uncurry (h ≫ (sections q u).ι) →
      apexAt z = ((homVertexEquiv K X).symm x.1).app _ k → IsColimitInFibre z := fun k z hz hza => by
    obtain ⟨z', hz', hza', hi'⟩ := hk k
    obtain rfl := vertex_ext (hz.trans hz'.symm) (hza.trans hza'.symm)
    exact IsColimitInFibre.of_isInitialOver hi'
  obtain ⟨hx, -⟩ := id hh
  have hx' : MonoidalClosed.uncurry (const (X := L) x ≫ (sections q u).ι) =
      fst K L ≫ (homVertexEquiv K X).symm x.1 := by
    refine MonoidalClosed.curry_injective ?_
    rw [MonoidalClosed.curry_uncurry, const_comp]
    conv_lhs => rw [show (sections q u).ι.app _ x = x.1 from rfl,
      ← (homVertexEquiv K X).apply_symm_apply x.1]
    ext m t
    apply Functor.functorHom_ext
    intro Y f
    rfl
  have hbase : ((homVertexEquiv K X).symm x.1) ≫ q = u := by
    have hxm := (vertex_mem_fibre_iff _ _ _).1 x.2
    exact (homVertexEquiv K S).injective ((congrArg (((ihom K).map q).app _)
      ((homVertexEquiv K X).apply_symm_apply x.1)).trans hxm)
  let H := MonoidalClosed.uncurry (h ≫ (sections q u).ι)
  obtain ⟨c, hcone, hapex⟩ := relativeCones.exists_hom (p := q) (L := L) (T := K)
    (lift (fst _ _ ≫ snd L K) (lift (fst _ _ ≫ fst L K) (snd _ _)) ≫ H)
    ((homVertexEquiv K X).symm x.1) (by
      have e : K ◁ ι₁ ≫ H = fst K L ≫ (homVertexEquiv K X).symm x.1 := by
        rw [← MonoidalClosed.uncurry_natural_left, ← Category.assoc, hx]
        exact hx'
      ext m ⟨l, k⟩
      exact congrArg (fun φ : K ⊗ L ⟶ X => φ.app m (k, l)) e)
    (by rw [Category.assoc, uncurry_sections_comp, hbase]; rfl)
  have hcv : ∀ k, IsColimitInFibre (c.app _ k) := fun k => hk' k _
    (by
      rw [coneAt_app, hcone]
      ext m ⟨l, t⟩
      rfl)
    (congrArg (fun φ : K ⟶ X => φ.app _ k) hapex)
  have hxP : x.1 ∈ P := by
    refine (hP x.1 x.2).2 fun e he => ?_
    have hedge := isCoCartesianEdge_apex (G := {z | IsColimitInFibre z}) hq (fun _ hz => hz) hT
      (SSet.yonedaEquiv.symm e ≫ c) (hcv _) (hcv _)
      fun l => by
      have hdl : (d.app _ l).1 ∈ P := (vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2
      have hl := (hP _ (d.app _ l).2.1).1 hdl e he
      rw [show (d.app _ l).1 = (d ≫ inc ≫ (sections q u).ι).app _ l from rfl,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← SSet.yonedaEquiv.apply_symm_apply e,
        ← SSet.yonedaEquiv_comp] at hl
      convert hl using 2
      rw [diagram_comp_toDiagrams]
      have e₀ : MonoidalClosed.uncurry (d ≫ inc ≫ (sections q u).ι) = K ◁ ι₀ ≫ H := by
        rw [← Category.assoc, ← hd, Category.assoc, MonoidalClosed.uncurry_natural_left]
      rw [e₀, cone_natural, hcone]
      ext m t
      rfl
    rw [← SSet.yonedaEquiv.apply_symm_apply e, ← SSet.yonedaEquiv_comp, ← hapex]
    rwa [apex, Category.assoc] at hedge
  have hhP : ∀ b, h.app _ b ∈ Subtype.val ⁻¹' P := by
    rintro ⟨l, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · exact (congrArg (fun φ : L ⟶ (sections q u : SSet.{u}) => (φ.app _ l).1 ∈ P) hd).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 (d.app _ l).2.2)
    · refine (congrArg (fun φ : L ⟶ (sections q u : SSet.{u}) => (φ.app _ l).1 ∈ P) hx).mpr ?_
      rw [const_app_vertex]
      exact hxP
  let Q : Set ((sections q u : SSet.{u}) _⦋0⦌) := Subtype.val ⁻¹' P
  let iso : (fullSubcomplex (sections q u : SSet.{u}) Q : SSet.{u}) ≅ fullSections q u P :=
    { hom := Subcomplex.lift ((fullSubcomplex _ Q).ι ≫ (sections q u).ι) (by
        rintro m _ ⟨y, rfl⟩
        exact ⟨y.1.2, fun f => y.2 f⟩)
      inv := Subcomplex.lift inc (by
        rintro m _ ⟨y, rfl⟩
        exact fun f => y.2.2 f) }
  let hQ : L ⊗ Δ[1] ⟶ (fullSubcomplex (sections q u : SSet.{u}) Q : SSet.{u}) :=
    Subcomplex.lift h (range_le_fullSubcomplex h hhP)
  let xQ : (fullSubcomplex (sections q u : SSet.{u}) Q : SSet.{u}) _⦋0⦌ :=
    ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hxP⟩
  refine ⟨hQ ≫ iso.hom, iso.hom.app _ xQ, ?_,
    (isColimitCocone_of_comp_fullSubcomplex_ι hQ xQ hh).comp_iso iso, fun k => ?_⟩
  · ext m l
    exact Subtype.ext (congrArg (fun φ : L ⟶ (sections q u : SSet.{u}) => (φ.app m l).1) hd)
  · refine hcv k _ _ _ ?_ ?_
    · rw [coneAt_app, hcone]
      ext m ⟨l, t⟩
      rfl
    · refine Eq.trans ?_ (congrArg (fun φ : K ⟶ X => φ.app _ k) hapex).symm
      rw [show x.1 = (sections q u).ι.app _ x from rfl,
        homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact congrArg ((MonoidalClosed.uncurry (sections q u).ι).app (op ⦋0⦌))
        (Prod.ext (const_app_vertex k x) (const_app_vertex x k).symm)

/-- **Evaluation at a vertex preserves these colimits.** -/
theorem preservesColimitsOfShape_fullSectionsValue (hq : IsCoCartesianFibration q)
    (hT : ∀ c : Δ[1] ⟶ relativeCones q L, IsCoCartesianPath c →
      IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 0)) →
      IsColimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hw : ∀ w : (relativeDiagrams q L) _⦋0⦌,
      ∃ z, (toDiagrams q L).app _ z = w ∧ IsColimitInFibre z)
    (hP : ∀ v ∈ (sections q u).obj (op ⦋0⦌), (v ∈ P ↔
      ∀ e ∈ E, IsCoCartesianEdge q (((homVertexEquiv K X).symm v).app _ e)))
    (k : K _⦋0⦌) : PreservesColimitsOfShape L (fullSectionsValue q u P k) :=
  have := hq.1
  preservesColimitsOfShape_of_exists _ fun d => by
    obtain ⟨h, x, hd, hh, hk⟩ := exists_isColimitCocone_fullSections hq hT hw hP d
    exact ⟨h, x, hd, hh, hk k⟩

end InfinityCat
