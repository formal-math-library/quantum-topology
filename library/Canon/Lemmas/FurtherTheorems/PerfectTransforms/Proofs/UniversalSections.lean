import Canon.Lemmas.InfinityCat.Proofs.UniversalAlongTransports
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowModels
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowStable
import Canon.Lemmas.InfinityCat.SectionsUniversalArrow.Universal
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.SectionsOverMap

/-!
# Gluing universal arrows of coCartesian sections

Let `U : M ⟶ N` be a map over `K` of coCartesian fibrations that preserves coCartesian edges and
`F` a coCartesian section of `N` over `w : L ⟶ K`.  Suppose that over every edge of `L` there is an
arrow from the restriction of `F` to the image of a section of `M` that is universal at both ends.
Then `F` has a universal arrow to the map of sections that `U` induces, and an arrow out of `F` is
universal exactly when it is universal at every vertex of `L`.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_isUniversalArrow_sectionsOverMap`: existence.
* `FurtherTheorems.PerfectTransforms.isUniversalArrow_sectionsOverMap_iff`: the pointwise criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace FurtherTheorems.PerfectTransforms

variable {M N K L T : SSet.{u}} {p : M ⟶ K} {q : N ⟶ K} {U : M ⟶ N} {hp' : U ≫ q = p}
  {hU : MapsCoCartesianEdges p q U} {w : L ⟶ K}

/-- The map that a section over `w` is. -/
abbrev mapOf (q : N ⟶ K) (w : L ⟶ K) (F : (sectionsOver q w) _⦋0⦌) : L ⟶ N :=
  InfinityCat.sectionsAt.value q (fst L Δ[0] ≫ w) (stdSimplex.obj₀Equiv.symm 0) F

/-- A section over `w` lies over `w`. -/
theorem mapOf_comp (F : (sectionsOver q w) _⦋0⦌) : mapOf q w F ≫ q = w :=
  (InfinityCat.sectionsAt.value_comp F).trans (baseAt_fst w)

/-- The image of a section is its composite with the map. -/
theorem mapOf_sectionsOverMap (A : (sectionsOver p w) _⦋0⦌) :
    mapOf q w ((sectionsOverMap hp' hU w).app _ A) = mapOf p w A ≫ U := by
  have h := congrArg (lift (𝟙 L) (SSet.const A) ≫ ·) (whiskerLeft_sectionsOverMap hp' hU w)
  refine Eq.trans ?_ (h.trans (Category.assoc _ _ _).symm)
  beta_reduce
  rw [lift_whiskerLeft_assoc, const_comp]

/-- The two forms of the family of a map to the sections agree. -/
theorem fibreSections_family_eq {Z : SSet.{u}} (φ : Z ⟶ sectionsOver q w) :
    fibreSections.family φ = L ◁ φ ≫ InfinityCat.sectionsAt.family q _ _ := by
  rw [fibreSections.family, Category.assoc, MonoidalClosed.uncurry_natural_left]
  exact congrArg (L ◁ φ ≫ ·) (sectionFamily_eq_family q _ _)

/-- The families of a constant map to the sections. -/
theorem family_const (F : (sectionsOver q w) _⦋0⦌) (Z : SSet.{u}) :
    fibreSections.family (SSet.const F : Z ⟶ sectionsOver q w) = fst L Z ≫ mapOf q w F :=
  (fibreSections_family_eq _).trans (InfinityCat.sectionsAt.whiskerLeft_const_family F Z)

/-- Universality of an arrow depends only on its edge and its target. -/
theorem isUniversalArrow_congr {C D : SSet.{u}} {G : D ⟶ C} {x x' : D _⦋0⦌} {b b' : C _⦋0⦌}
    {a : Edge b (G.app _ x)} (ha : IsUniversalArrow G a)
    (a' : Edge b' (G.app _ x')) (hx : x = x') (he : a.edge = a'.edge) :
    IsUniversalArrow G a' := by
  subst hx
  exact ha.of_edge_eq_of_eq (a.src_eq.symm.trans ((congrArg _ he).trans a'.src_eq)) he.symm

section

variable {F : (sectionsOver q w) _⦋0⦌} {A : (sectionsOver p w) _⦋0⦌}

/-- Universality at a vertex, read on an arrow of the fibre with the same underlying edge. -/
theorem isUniversalAt_iff {l : L _⦋0⦌} (e : Edge F ((sectionsOverMap hp' hU w).app _ A))
    {s : K _⦋0⦌} (hs : w.app _ l = s) {x : (fibre p s : SSet.{u}) _⦋0⦌}
    {b : (fibre q s : SSet.{u}) _⦋0⦌} (a : Edge b ((fibreMap U hp' s).app _ x))
    (hx : x.1 = (mapOf p w A).app _ l)
    (ha : a.edge.1 = SSet.yonedaEquiv (lift (SSet.const l) (𝟙 Δ[1]) ≫
      InfinityCat.sectionsAt.cylinder e)) :
    IsUniversalAt hp' hU w l e ↔ IsUniversalArrow (fibreMap U hp' s) a := by
  subst hs
  have hv : (sectionsOverValue p w l).app _ A = x := Subtype.ext
    ((sectionsOverValue_app_val (q := p) (v := w) l A).trans hx.symm)
  have he : (sectionsOverValue q w l).app _ e.edge = a.edge := Subtype.ext
    ((sectionsOverValue_app_edge e l).trans ha.symm)
  constructor
  · rintro ⟨e', he', hu⟩
    exact isUniversalArrow_congr hu a hv (he'.trans he)
  · intro hu
    have hsq := ConcreteCategory.congr_hom
      (NatTrans.congr_app (sectionsOverMap_comp_sectionsOverValue hp' hU w l) (op ⦋0⦌)) A
    exact ⟨(e.map (sectionsOverValue q w l)).ofEq rfl hsq, rfl,
      isUniversalArrow_congr hu _ hv.symm he.symm⟩

/-- Universality at a vertex gives a universal arrow out of the value there. -/
theorem exists_isUniversalArrow_of_isUniversalAt {l : L _⦋0⦌}
    {e : Edge F ((sectionsOverMap hp' hU w).app _ A)} (h : IsUniversalAt hp' hU w l e) {s : K _⦋0⦌}
    (hs : w.app _ l = s) {b : (fibre q s : SSet.{u}) _⦋0⦌} (hb : b.1 = (mapOf q w F).app _ l) :
    ∃ (x : (fibre p s : SSet.{u}) _⦋0⦌) (a : Edge b ((fibreMap U hp' s).app _ x)),
      IsUniversalArrow (fibreMap U hp' s) a := by
  subst hs
  obtain ⟨e', -, he'⟩ := h
  obtain rfl : (sectionsOverValue q w l).app _ F = b :=
    Subtype.ext ((sectionsOverValue_app_val _ _).trans hb.symm)
  exact ⟨_, e', he'⟩

end

section

variable {y : L ⟶ N} {m : T ⟶ vertArrows q y U} {w' : T ⟶ K} {F' : (sectionsOver q w') _⦋0⦌}
  {B : (sectionsOver p w') _⦋0⦌}

/-- The family of vertical arrows `m` is the arrow `e` from a section to the image of a section. -/
def IsFamilyOf (m : T ⟶ vertArrows q y U) (e : Edge F' ((sectionsOverMap hp' hU w').app _ B)) :
    Prop :=
  m ≫ vertArrows.π₁ q y U = mapOf p w' B ∧
    vertArrows.arrow m = (β_ Δ[1] T).hom ≫ InfinityCat.sectionsAt.cylinder e

/-- A family of vertical arrows whose targets move along coCartesian edges is an arrow from a
section to the image of a section. -/
theorem exists_isFamilyOf (hF' : mapOf q w' F' = m ≫ vertArrows.π₀ q y U ≫ y)
    (hm : ∀ e, IsCoCartesianEdge p ((m ≫ vertArrows.π₁ q y U).app _ e)) :
    ∃ (B : (sectionsOver p w') _⦋0⦌) (e : Edge F' ((sectionsOverMap hp' hU w').app _ B)),
      IsFamilyOf m e := by
  have hw : m ≫ vertArrows.π₀ q y U ≫ y ≫ q = w' := by
    rw [← Category.assoc (vertArrows.π₀ q y U), ← Category.assoc m, ← hF']
    exact mapOf_comp F'
  obtain ⟨B, hB⟩ := exists_section_of_value (q := p) (v := w') (m ≫ vertArrows.π₁ q y U)
    (by rw [← hp', Category.assoc, vertArrows.π₁_comp_proj, hw]) hm
  obtain ⟨e, he⟩ := exists_edge_of_cylinder (q := q) (v := w')
    ((β_ _ _).hom ≫ vertArrows.arrow m)
    (by rw [Category.assoc, vertArrows.arrow_comp_proj, braiding_hom_snd_assoc, hw])
    (a := F') (b := (sectionsOverMap hp' hU w').app _ B) (by
      rw [SSet.ι₀, ← Category.assoc, lift_braiding_hom]
      exact (vertArrows.endIncl_zero_arrow m).trans hF'.symm) (by
      rw [SSet.ι₁, ← Category.assoc, lift_braiding_hom]
      refine (vertArrows.endIncl_one_arrow m).trans (Eq.trans ?_ (mapOf_sectionsOverMap B).symm)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ U) hB.symm))
  exact ⟨B, e, hB.symm, by rw [he, SymmetricCategory.symmetry_assoc]⟩

/-- Universality at a vertex, read on the family of vertical arrows. -/
theorem IsFamilyOf.isUniversalAt_iff {e : Edge F' ((sectionsOverMap hp' hU w').app _ B)}
    (he : IsFamilyOf m e) (hF' : mapOf q w' F' = m ≫ vertArrows.π₀ q y U ≫ y) (hy : y ≫ q = w)
    (c : T _⦋0⦌) : IsUniversalAt hp' hU w' c e ↔
      IsUniversalArrow (fibreMap U hp' _) (vertArrows.fibreArrow hp' hy (m.app _ c)) := by
  have hw : w' = m ≫ vertArrows.π₀ q y U ≫ w := by
    rw [← hy, ← Category.assoc (vertArrows.π₀ q y U), ← Category.assoc m, ← hF']
    exact (mapOf_comp F').symm
  refine PerfectTransforms.isUniversalAt_iff e (congrArg (fun f : T ⟶ K => f.app _ c) hw) _ ?_ ?_
  · exact congrArg (fun f : T ⟶ M => f.app _ c) he.1
  · refine (vertArrows.cylinderEdge_whiskerLeft_app (σ := m) _).symm.trans ?_
    rw [he.2, InfinityCat.cylinderEdge, ← Category.assoc, lift_braiding_hom]

end

variable (hp' hU w) in
/-- Over every edge of `L` the section `F` has an arrow to the image of a section that is universal
at both ends. -/
def HasUniversalArrowsOverEdges (F : (sectionsOver q w) _⦋0⦌) : Prop :=
  ∀ d : (Δ[1] : SSet.{u}) ⟶ L, ∃ (B : (sectionsOver p (d ≫ w)) _⦋0⦌)
    (e : Edge ((restriction q d rfl).app _ F) ((sectionsOverMap hp' hU (d ≫ w)).app _ B)),
    IsUniversalAt hp' hU (d ≫ w) (stdSimplex.obj₀Equiv.symm 0) e ∧
      IsUniversalAt hp' hU (d ≫ w) (stdSimplex.obj₀Equiv.symm 1) e

/-- Universality of a restricted arrow at a vertex is universality at the image of the vertex. -/
theorem isUniversalAt_restriction_iff {F : (sectionsOver q w) _⦋0⦌} {A : (sectionsOver p w) _⦋0⦌}
    {e : Edge F ((sectionsOverMap hp' hU w).app _ A)} {w' : T ⟶ K} (r : T ⟶ L) (h : r ≫ w = w')
    {F' : (sectionsOver q w') _⦋0⦌} {A' : (sectionsOver p w') _⦋0⦌}
    (hA' : (restriction p r h).app _ A = A') (e' : Edge F' ((sectionsOverMap hp' hU w').app _ A'))
    (he' : e'.edge = (restriction q r h).app _ e.edge) {c : T _⦋0⦌} :
    IsUniversalAt hp' hU w' c e' ↔ IsUniversalAt hp' hU w (r.app _ c) e := by
  subst h hA'
  have hsq {Z : SSet.{u}} (v : Z ⟶ K) (z : Z _⦋0⦌) (B : (sectionsOver p v) _⦋0⦌) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app
      (sectionsOverMap_comp_sectionsOverValue hp' hU v z) (op ⦋0⦌)) B
  have hv : (sectionsOverValue p w (r.app _ c)).app _ A =
      (sectionsOverValue p (r ≫ w) c).app _ ((restriction p r rfl).app _ A) :=
    Subtype.ext (sectionsOverValue_restriction r rfl c A).symm
  have he : (sectionsOverValue q w (r.app _ c)).app _ e.edge =
      (sectionsOverValue q (r ≫ w) c).app _ e'.edge :=
    Subtype.ext ((sectionsOverValue_restriction r rfl c e.edge).symm.trans
      (congrArg (fun z => ((sectionsOverValue q (r ≫ w) c).app _ z).1) he'.symm))
  constructor
  · rintro ⟨e₁, he₁, hu⟩
    exact ⟨(e.map (sectionsOverValue q w (r.app _ c))).ofEq rfl (hsq w _ A), rfl,
      isUniversalArrow_congr hu _ hv.symm (he₁.trans he.symm)⟩
  · rintro ⟨e₁, he₁, hu⟩
    exact ⟨(e'.map (sectionsOverValue q (r ≫ w) c)).ofEq rfl (hsq (r ≫ w) c _), rfl,
      isUniversalArrow_congr hu _ hv (he₁.trans he)⟩

/-- Arrows over edges of `L` may be found over simplicial sets that map to `L`. -/
theorem hasUniversalArrowsOverEdges_of_local {F : (sectionsOver q w) _⦋0⦌}
    (h : ∀ d : (Δ[1] : SSet.{u}) ⟶ L, ∃ (T : SSet.{u}) (r : T ⟶ L) (w' : T ⟶ K) (hr : r ≫ w = w')
      (d' : Δ[1] ⟶ T) (F' : (sectionsOver q w') _⦋0⦌) (A : (sectionsOver p w') _⦋0⦌)
      (e : Edge F' ((sectionsOverMap hp' hU w').app _ A)), d' ≫ r = d ∧
        (restriction q r hr).app _ F = F' ∧
        ∀ i, IsUniversalAt hp' hU w' (d'.app _ (stdSimplex.obj₀Equiv.symm i)) e) :
    HasUniversalArrowsOverEdges hp' hU w F := by
  intro d
  obtain ⟨T, r, w', hr, d', F', A, e, rfl, hF, hu⟩ := h d
  have hd : d' ≫ w' = (d' ≫ r) ≫ w := by rw [Category.assoc, hr]
  have h₀ : (restriction q d' hd).app _ F' = (restriction q (d' ≫ r) rfl).app _ F := by
    rw [← hF, ← NatTrans.comp_app_apply, restriction_comp hr hd]
  have h₁ : (restriction q d' hd).app _ ((sectionsOverMap hp' hU w').app _ A) =
      (sectionsOverMap hp' hU _).app _ ((restriction p d' hd).app _ A) := by
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, restriction_comp_sectionsOverMap]
  have key (i) := (isUniversalAt_restriction_iff d' hd rfl
    ((e.map (restriction q d' hd)).ofEq h₀ h₁) rfl).2 (hu i)
  exact ⟨_, _, key 0, key 1⟩

variable [Quasicategory K] {F : (sectionsOver q w) _⦋0⦌} {A : (sectionsOver p w) _⦋0⦌}
  (hq : IsCoCartesianFibration q) (hp : IsCoCartesianFibration p)
  (hloc : HasUniversalArrowsOverEdges hp' hU w F)
include hq hp hloc

/-- Universal arrows of fibres stay universal along the edges of vertical arrows out of `F`. -/
theorem isUniversalArrow_fibreArrow_of_edge {y : L ⟶ N} (hF : mapOf q w F = y) (hy : y ≫ q = w)
    {z z' : (vertArrows q y U) _⦋0⦌} (ee : Edge z z')
    (hee : IsCoCartesianEdge p ((vertArrows.π₁ q y U).app _ ee.edge))
    (hz : IsUniversalArrow (fibreMap U hp' _) (vertArrows.fibreArrow hp' hy z)) :
    IsUniversalArrow (fibreMap U hp' _) (vertArrows.fibreArrow hp' hy z') := by
  let m : (Δ[1] : SSet.{u}) ⟶ vertArrows q y U := SSet.yonedaEquiv.symm ee.edge
  obtain ⟨d, hd⟩ : ∃ d, m ≫ vertArrows.π₀ q y U = d := ⟨_, rfl⟩
  have hF' : mapOf q (d ≫ w) ((restriction q d rfl).app _ F) = m ≫ vertArrows.π₀ q y U ≫ y :=
    (value_restriction _ _ _).trans ((congrArg (d ≫ ·) hF).trans (by
      rw [← hd, Category.assoc]))
  obtain ⟨B, e, he⟩ := exists_isFamilyOf (hp' := hp') (hU := hU) hF' (fun j => by
    obtain rfl | ⟨i, rfl⟩ : j = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) ∨ ∃ i,
        j = (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm i) := by
      obtain ⟨j, rfl⟩ := stdSimplex.objMk₁_surjective j
      fin_cases j
      · exact Or.inr ⟨1, SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl⟩
      · exact Or.inl (SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl)
      · exact Or.inr ⟨0, SSet.stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl⟩
    · rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hee
    · rw [σ_naturality_apply]
      exact isCoCartesianEdge_σ hp.1 _)
  obtain ⟨B', e', h₀, h₁⟩ := hloc d
  have := quasicategory_sectionsOver hq.1 (d ≫ w)
  have := quasicategory_sectionsOver hp.1 (d ≫ w)
  have := hq.1
  have := hp.1
  have key : ∀ (c : (Δ[1] : SSet.{u}) _⦋0⦌) {z₀ : (vertArrows q y U) _⦋0⦌}, m.app _ c = z₀ →
      (IsUniversalAt hp' hU _ c e ↔
        IsUniversalArrow (fibreMap U hp' _) (vertArrows.fibreArrow hp' hy z₀)) := by
    rintro c _ rfl
    exact he.isUniversalAt_iff hF' hy c
  exact (key _ ((yonedaEquiv_symm_app_vertex_one _).trans ee.tgt_eq)).1 (IsUniversalAlong.of_model
    (isEquivalence_sectionsOverValue_start hp _) (isEquivalence_sectionsOverValue_start hq _)
    (sectionsOverMap_comp_sectionsOverValue _ _ _ _)
    (sectionsOverMap_comp_sectionsOverValue _ _ _ _) h₀ h₁
    ((key _ ((yonedaEquiv_symm_app_vertex_zero _).trans ee.src_eq)).2 hz) (Iso.refl _))

variable [Quasicategory L]

/-- An arrow that is universal at all vertices is universal. -/
theorem isUniversalArrow_of_forall_isUniversalAt
    (e : Edge F ((sectionsOverMap hp' hU w).app _ A)) (h : ∀ l, IsUniversalAt hp' hU w l e) :
    IsUniversalArrow (sectionsOverMap hp' hU w) e := by
  obtain ⟨y, hF⟩ : ∃ y, mapOf q w F = y := ⟨_, rfl⟩
  have hy : y ≫ q = w := hF ▸ mapOf_comp F
  have hyc : ∀ e, IsCoCartesianEdge q (y.app _ e) :=
    hF ▸ InfinityCat.sectionsAt.isCoCartesianEdge_value F
  have := hq.1
  have := hp.1
  have : InnerFibration (coCartesianSectionsProj p (fst L (Δ[0] : SSet.{u}) ≫ w)) :=
    innerFibration_familiesProj hp.1
  have : InnerFibration (coCartesianSectionsProj q (fst L (Δ[0] : SSet.{u}) ≫ w)) :=
    innerFibration_familiesProj hq.1
  obtain ⟨σ, hσ₀, hσ₁, hσa⟩ : ∃ σ : L ⟶ vertArrows q y U, σ ≫ vertArrows.π₀ q y U = 𝟙 L ∧
      IsFamilyOf σ e := by
    refine vertArrows.exists_lift (q := q) (f₀ := y) (f₁ := U) (𝟙 L) (mapOf p w A) _ ?_ ?_ ?_
    · rw [← Category.assoc, InfinityCat.sectionsAt.endIncl_braiding, Category.id_comp]
      exact (InfinityCat.sectionsAt.ι₀_cylinder e).trans hF
    · rw [← Category.assoc, InfinityCat.sectionsAt.endIncl_braiding]
      exact (InfinityCat.sectionsAt.ι₁_cylinder e).trans (mapOf_sectionsOverMap A)
    · rw [Category.assoc, InfinityCat.sectionsAt.cylinder_comp, braiding_hom_fst_assoc,
        Category.id_comp, ← hF, InfinityCat.sectionsAt.value_comp]
  have hF' : mapOf q w F = σ ≫ vertArrows.π₀ q y U ≫ y := by rw [reassoc_of% hσ₀, hF]
  refine underObjects.isUniversalArrow_of_isStronglyInitial (isStronglyInitial_ofEdge_of_section
    hp' hU (hy.trans (baseAt_fst w).symm) hyc (fun Z => hF ▸ family_const F Z) σ hσ₀
    (fun l => ?_) (fun Z => ?_) e ?_)
  · exact vertArrows.isInitialOver_of_isUniversalArrow hp' hq hp hU hy hyc
      (isUniversalArrow_fibreArrow_of_edge hq hp hloc hF hy) _
      ((IsFamilyOf.isUniversalAt_iff ⟨hσ₁, hσa⟩ hF' hy l).1 (h l))
  · rw [hσ₁]
    exact family_const A Z
  · rw [hσa, ← Category.assoc, lift_braiding_hom, lift_fst_snd, Category.id_comp]
    exact fibreSections_family_eq _

/-- **Gluing universal arrows of sections.** -/
theorem exists_isUniversalArrow_sectionsOverMap :
    ∃ (A : (sectionsOver p w) _⦋0⦌) (e : Edge F ((sectionsOverMap hp' hU w).app _ A)),
      IsUniversalArrow (sectionsOverMap hp' hU w) e ∧ ∀ l, IsUniversalAt hp' hU w l e := by
  obtain ⟨y, hF⟩ : ∃ y, mapOf q w F = y := ⟨_, rfl⟩
  have hy : y ≫ q = w := hF ▸ mapOf_comp F
  obtain ⟨σ, hσ₀, -, hσu, hσc⟩ := vertArrows.exists_section_isUniversalArrow hp' hq hp hU hy
    (hF ▸ InfinityCat.sectionsAt.isCoCartesianEdge_value F)
    (isUniversalArrow_fibreArrow_of_edge hq hp hloc hF hy) (fun l => by
      let d : (Δ[1] : SSet.{u}) ⟶ L := SSet.const l
      obtain ⟨B, e, h₀, -⟩ := hloc d
      have hl : d.app _ (stdSimplex.obj₀Equiv.symm 0) = l := SSet.const_app_vertex _ _
      have hr : mapOf q (d ≫ w) ((restriction q d rfl).app _ F) = d ≫ y :=
        (value_restriction _ _ _).trans (congrArg (d ≫ ·) hF)
      exact exists_isUniversalArrow_of_isUniversalAt h₀ (congrArg (w.app _) hl)
        ((congrArg (y.app _) hl.symm).trans
          (congrArg (fun f : Δ[1] ⟶ N => f.app _ (stdSimplex.obj₀Equiv.symm 0)) hr.symm)))
  have hF' : mapOf q w F = σ ≫ vertArrows.π₀ q y U ≫ y := by rw [reassoc_of% hσ₀, hF]
  obtain ⟨A, e, he⟩ := exists_isFamilyOf (hp' := hp') (hU := hU) hF' hσc
  have h := fun l => (he.isUniversalAt_iff hF' hy l).2 (hσu l)
  exact ⟨A, e, isUniversalArrow_of_forall_isUniversalAt hq hp hloc e h, h⟩

/-- **The pointwise criterion.**  An arrow from `F` to the image of a section is universal exactly
when it is universal at every vertex. -/
theorem isUniversalArrow_sectionsOverMap_iff (e : Edge F ((sectionsOverMap hp' hU w).app _ A)) :
    IsUniversalArrow (sectionsOverMap hp' hU w) e ↔ ∀ l, IsUniversalAt hp' hU w l e := by
  refine ⟨fun he l => ?_, isUniversalArrow_of_forall_isUniversalAt hq hp hloc e⟩
  obtain ⟨A₀, e₀, he₀, h₀⟩ := exists_isUniversalArrow_sectionsOverMap hq hp hloc
  obtain ⟨e₁, he₁, hu⟩ := h₀ l
  have := quasicategory_sectionsOver hq.1 w
  have := quasicategory_sectionsOver hp.1 w
  have := hq.1
  have := hp.1
  have hsq := sectionsOverMap_comp_sectionsOverValue hp' hU w l
  exact ⟨carriedEdge hsq e, rfl, keepsUniversalArrows_of_exists hsq he₀ he₁ hu A e _ rfl he⟩

end FurtherTheorems.PerfectTransforms
