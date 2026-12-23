import Canon.LanglandsStatement.LanglandsFunctor
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Global sections of a map of families from those of its target

The objects without points are those over a set of tuples, so the part without points is stable
under pullback along maps of families and sees the same locally coCartesian edges.  Hence a right
adjoint of pullback from the point on the part without points of a family gives the sections
clause of a Langlands functor for every map of families into it.

## Main results

* `LanglandsSpectral.hasSections_of_sections`: the sections clause from those of the target.
* `LanglandsSpectral.hasSections_of_intertwinesHecke`: the same under the Hecke clause.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsStatement

noncomputable section

namespace LanglandsSpectral

section FullSubfamily

variable {A S : SSet.{u}} (q : A ⟶ S) (P : Set (S _⦋0⦌))

/-- In a part of a family that consists of all the simplices over some vertices of the base an
edge is locally coCartesian exactly when it is so in the whole family. -/
theorem isLocallyCoCartesianEdge_subfamily_iff (U : A.Subcomplex)
    (hU₁ : ∀ x : (U : SSet.{u}) _⦋0⦌, q.app _ x.1 ∈ P)
    (hU₂ : ∀ {T : SSet.{u}} (g : T ⟶ A), (∀ t : T _⦋0⦌, q.app _ (g.app _ t) ∈ P) →
      SSet.Subcomplex.range g ≤ U)
    (e : (U : SSet.{u}) _⦋1⦌) :
    IsLocallyCoCartesianEdge (U.ι ≫ q) e ↔ IsLocallyCoCartesianEdge q (U.ι.app _ e) := by
  let f : Δ[1] ⟶ S := SSet.yonedaEquiv.symm (q.app _ (U.ι.app _ e))
  have hf : SSet.yonedaEquiv.symm e ≫ U.ι ≫ q = f := by
    rw [SSet.yonedaEquiv_symm_comp]; rfl
  have hends : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, f.app _ t ∈ P := fun t => by
    rw [← hf]
    exact hU₁ ((SSet.yonedaEquiv.symm e).app _ t)
  let j : pullback (U.ι ≫ q) f ⟶ pullback q f :=
    pullback.lift (pullback.fst _ _ ≫ U.ι) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
  have hedge : j.app _ (edgeOverImage (U.ι ≫ q) e) = edgeOverImage q (U.ι.app _ e) := by
    refine (SSet.yonedaEquiv_comp _ j).symm.trans (congrArg _ (pullback.hom_ext ?_ ?_))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ U.ι) (pullback.lift_fst _ _ _))).trans ?_
      exact (SSet.yonedaEquiv_symm_comp _ _).trans (pullback.lift_fst _ _ _).symm
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))
  have hjsnd : ∀ {T : SSet.{u}} (g : T ⟶ pullback (U.ι ≫ q) f),
      (g ≫ j) ≫ pullback.snd q f = g ≫ pullback.snd (U.ι ≫ q) f := fun g => by
    rw [Category.assoc, pullback.lift_snd]
  have hjfst : ∀ {T : SSet.{u}} (g : T ⟶ pullback (U.ι ≫ q) f),
      (g ≫ j) ≫ pullback.fst q f = (g ≫ pullback.fst (U.ι ≫ q) f) ≫ U.ι := fun g => by
    rw [Category.assoc, pullback.lift_fst, Category.assoc]
  have hmem : ∀ {T : SSet.{u}} (g : T ⟶ pullback q f),
      SSet.Subcomplex.range (g ≫ pullback.fst q f) ≤ U := fun g =>
    hU₂ _ fun t => by
      have := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (g ≫ ·) (pullback.condition (f := q) (g := f))) (op ⦋0⦌)) t
      exact this ▸ hends _
  let lift' : ∀ {T : SSet.{u}}, (T ⟶ pullback q f) → (T ⟶ pullback (U.ι ≫ q) f) := fun g =>
    pullback.lift (SSet.Subcomplex.lift _ (hmem g)) (g ≫ pullback.snd q f)
      (by rw [SSet.Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, pullback.condition])
  have hlift : ∀ {T : SSet.{u}} (g : T ⟶ pullback q f), lift' g ≫ j = g := fun g =>
    pullback.hom_ext
      ((hjfst _).trans ((congrArg (· ≫ U.ι) (pullback.lift_fst _ _ _)).trans
        (SSet.Subcomplex.lift_ι _ _)))
      ((hjsnd _).trans (pullback.lift_snd _ _ _))
  have hcancel : ∀ {T : SSet.{u}} (a b : T ⟶ pullback (U.ι ≫ q) f), a ≫ j = b ≫ j → a = b :=
    fun a b h => pullback.hom_ext
      ((cancel_mono U.ι).1 (((hjfst a).symm.trans (congrArg (· ≫ pullback.fst q f) h)).trans
        (hjfst b)))
      (((hjsnd a).symm.trans (congrArg (· ≫ pullback.snd q f) h)).trans (hjsnd b))
  refine ⟨fun h n σ₀ τ hτ hσ => ?_, fun h n σ₀ τ hτ hσ => ?_⟩
  · have he : (lift' σ₀).app _ (hornInitialEdge n) = edgeOverImage (U.ι ≫ q) e := by
      refine SSet.yonedaEquiv.symm.injective (hcancel _ _ ?_)
      refine (SSet.yonedaEquiv_symm_comp _ j).trans (Eq.trans ?_
        (SSet.yonedaEquiv_symm_comp _ j).symm)
      refine congrArg _ (Eq.trans ?_ hedge.symm)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hlift σ₀) _) _).trans hσ
    obtain ⟨σ, h₁, h₂⟩ := h n (lift' σ₀) τ ((pullback.lift_snd _ _ _).trans hτ) he
    exact ⟨σ ≫ j, ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) h₁)).trans (hlift σ₀),
      (hjsnd σ).trans h₂⟩
  · obtain ⟨σ, h₁, h₂⟩ := h n (σ₀ ≫ j) τ ((hjsnd σ₀).trans hτ)
      ((congrArg (j.app _) hσ).trans hedge)
    refine ⟨lift' σ, hcancel _ _ ?_, (pullback.lift_snd _ _ _).trans h₂⟩
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hlift σ)).trans h₁)

end FullSubfamily

variable {A B C Γ : SSet.{u + 1}} {qM : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {qB : B ⟶ nerve HeckeActionOperad.{u + 1}} (Φ : A ⟶ B) (h : Φ ≫ qB = qM)

/-- In the part without points of a family an edge is locally coCartesian exactly when it is so in
the whole family. -/
theorem isLocallyCoCartesianEdge_withoutPoints_iff (q : A ⟶ nerve HeckeActionOperad.{u + 1})
    (e : (withoutPoints q : SSet.{u + 1}) _⦋1⦌) :
    IsLocallyCoCartesianEdge ((withoutPoints q).ι ≫ q) e ↔
      IsLocallyCoCartesianEdge q ((withoutPoints q).ι.app _ e) :=
  isLocallyCoCartesianEdge_subfamily_iff q {s | IsWithoutPoints s} _
    (fun x => (vertex_mem_fullSubcomplex_iff (P := {a | IsWithoutPoints (q.app _ a)}) x.1).1 x.2)
    (fun g hg => range_le_fullSubcomplex g hg) e

include h in
/-- A map of families takes objects without points to objects without points. -/
theorem range_withoutPoints_le :
    SSet.Subcomplex.range ((withoutPoints qM).ι ≫ Φ) ≤ withoutPoints qB :=
  range_le_fullSubcomplex _ fun x => by
    subst h
    exact (vertex_mem_fullSubcomplex_iff (P := {a | IsWithoutPoints ((Φ ≫ qB).app _ a)}) x.1).1 x.2

/-- The restriction of a map of families to the parts without points. -/
def withoutPointsMap : (withoutPoints qM : SSet.{u + 1}) ⟶ withoutPoints qB :=
  SSet.Subcomplex.lift _ (range_withoutPoints_le Φ h)

@[reassoc (attr := simp)]
theorem withoutPointsMap_ι :
    withoutPointsMap Φ h ≫ (withoutPoints qB).ι = (withoutPoints qM).ι ≫ Φ :=
  SSet.Subcomplex.lift_ι _ _

/-- A map of families that preserves locally coCartesian edges does so on the parts without
points. -/
theorem preservesLocallyCoCartesianEdges_withoutPointsMap
    (hΦ : PreservesLocallyCoCartesianEdges qM qB Φ) :
    PreservesLocallyCoCartesianEdges ((withoutPoints qM).ι ≫ qM) ((withoutPoints qB).ι ≫ qB)
      (withoutPointsMap Φ h) := fun x hx =>
  (isLocallyCoCartesianEdge_withoutPoints_iff qB _).2
    (hΦ _ ((isLocallyCoCartesianEdge_withoutPoints_iff qM x).1 hx))

variable (qM) in
/-- The objects over the module without labels have no points. -/
theorem range_fibre_module_le :
    SSet.Subcomplex.range (fibre qM moduleVertex).ι ≤ withoutPoints qM :=
  range_le_fullSubcomplex _ fun x => by
    change IsWithoutPoints (qM.app _ x.1)
    rw [(vertex_mem_fibre_iff qM moduleVertex x.1).1 x.2]
    exact ⟨rfl, rfl⟩

variable (qM) in
/-- The fibre over the module without labels, in the part without points. -/
def moduleLift :
    (fibre qM moduleVertex : SSet.{u + 1}) ⟶ fibre ((withoutPoints qM).ι ≫ qM) moduleVertex :=
  SSet.Subcomplex.lift (SSet.Subcomplex.lift _ (range_fibre_module_le qM))
    (range_le_fibre _ _ _ (by rw [SSet.Subcomplex.lift_ι_assoc, fibre_ι_comp]))

@[reassoc (attr := simp)]
theorem moduleLift_ι :
    moduleLift qM ≫ (fibre _ moduleVertex).ι ≫ (withoutPoints qM).ι =
      (fibre qM moduleVertex).ι := by
  rw [moduleLift, SSet.Subcomplex.lift_ι_assoc, SSet.Subcomplex.lift_ι]

variable {qP : Γ ⟶ nerve HeckeActionOperad.{u + 1}} {toB : Γ ⟶ B} {scalarsB : B ⟶ C}
  {scalarsM : A ⟶ C} {P L : SSet.{u + 1}} {e : P ⟶ fibre qM moduleVertex}
  {includeP : L ⟶ fibre qP moduleVertex} {d : P ⟶ L}

/-- **The sections clause from sections on the target**: a right adjoint of `toB` on the part
without points of `B`, linear and the identity on scalars, gives by composition one after any map
of families to `B`. -/
theorem hasSections_of_sections (hΦ : PreservesLocallyCoCartesianEdges qM qB Φ)
    (hs : Φ ≫ scalarsB = scalarsM) (R : (withoutPoints qB : SSet.{u + 1}) ⟶ Γ)
    (hR : R ≫ qP = (withoutPoints qB).ι ≫ qB)
    (hRe : PreservesLocallyCoCartesianEdges ((withoutPoints qB).ι ≫ qB) qP R)
    (hRs : R ≫ toB ≫ scalarsB = (withoutPoints qB).ι ≫ scalarsB)
    (hadj : IsRightAdjointOn toB (withoutPoints qB).ι R)
    (hd : AreNaturallyEquivalent
      (e ≫ fibreMap Φ h moduleVertex ≫ moduleLift qB ≫ fibreMap R hR moduleVertex)
      (d ≫ includeP)) :
    HasSections qP toB scalarsB qM scalarsM Φ e includeP d := by
  refine ⟨withoutPointsMap Φ h ≫ R, ?_, e ≫ moduleLift qM,
    fun x hx => hRe _ (preservesLocallyCoCartesianEdges_withoutPointsMap Φ h hΦ x hx), ?_, ?_, ?_,
    ?_⟩
  · rw [Category.assoc, hR, withoutPointsMap_ι_assoc, h]
  · rw [Category.assoc, hRs, withoutPointsMap_ι_assoc, hs]
  · obtain ⟨ε, ε₀, ε₁, hε⟩ := hadj
    refine ⟨withoutPointsMap Φ h ▷ Δ[1] ≫ ε, ?_, ?_, fun x => ?_⟩
    · rw [SSet.ι₀_comp_assoc, ε₀, Category.assoc]
    · rw [SSet.ι₁_comp_assoc, ε₁, withoutPointsMap_ι]
    · obtain ⟨v, hv, hbase, hhom⟩ := hε ((withoutPointsMap Φ h).app _ x)
      have hT : (withoutPoints qB).ι.app _ ((withoutPointsMap Φ h).app _ x) =
          ((withoutPoints qM).ι ≫ Φ).app _ x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (withoutPointsMap_ι Φ h) _) x
      refine ⟨v, hv, hbase, hhom.trans ?_⟩
      rw [← SSet.const_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]
  · rw [Category.assoc, moduleLift_ι]
  · convert hd using 1
    refine (cancel_mono (fibre qP moduleVertex).ι).1 ?_
    simp only [fibreMap, Category.assoc, SSet.Subcomplex.lift_ι]
    refine congrArg (e ≫ ·) ?_
    simp only [← Category.assoc]
    refine congrArg (· ≫ R) ((cancel_mono (withoutPoints qB).ι).1 ?_)
    simp only [Category.assoc, withoutPointsMap_ι, moduleLift_ι, moduleLift_ι_assoc,
      SSet.Subcomplex.lift_ι]

/-- The sections clause under the Hecke clause: it is enough that the sections on `B`, read on the
values of `c`, are `d`. -/
theorem hasSections_of_intertwinesHecke [SSet.Quasicategory (fibre qP moduleVertex : SSet.{u + 1})]
    {Q : SSet.{u + 1}} {includeB : Q ⟶ fibre qB moduleVertex} {c : P ⟶ Q}
    (hΦ : PreservesLocallyCoCartesianEdges qM qB Φ) (hs : Φ ≫ scalarsB = scalarsM)
    (hc : AreNaturallyEquivalent (e ≫ fibreMap Φ h moduleVertex) (c ≫ includeB))
    (R : (withoutPoints qB : SSet.{u + 1}) ⟶ Γ) (hR : R ≫ qP = (withoutPoints qB).ι ≫ qB)
    (hRe : PreservesLocallyCoCartesianEdges ((withoutPoints qB).ι ≫ qB) qP R)
    (hRs : R ≫ toB ≫ scalarsB = (withoutPoints qB).ι ≫ scalarsB)
    (hadj : IsRightAdjointOn toB (withoutPoints qB).ι R)
    (hd : AreNaturallyEquivalent
      (c ≫ includeB ≫ moduleLift qB ≫ fibreMap R hR moduleVertex) (d ≫ includeP)) :
    HasSections qP toB scalarsB qM scalarsM Φ e includeP d :=
  hasSections_of_sections Φ h hΦ hs R hR hRe hRs hadj (by
    have hl := hc.comp_right (moduleLift qB ≫ fibreMap R hR moduleVertex)
    simp only [Category.assoc] at hl
    exact hl.trans hd)

end LanglandsSpectral

end
